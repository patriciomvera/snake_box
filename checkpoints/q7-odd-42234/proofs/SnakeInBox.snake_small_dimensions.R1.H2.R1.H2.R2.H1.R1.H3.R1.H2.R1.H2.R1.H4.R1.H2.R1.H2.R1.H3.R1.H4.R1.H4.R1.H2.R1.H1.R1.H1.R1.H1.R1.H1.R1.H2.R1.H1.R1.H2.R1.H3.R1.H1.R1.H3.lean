import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2314263 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3293455) (lf 155653) (lf 155653)) (node (lf 125905692565667) (lf 17046757502) (lf 125905692565667) (lf 125905692565667)) (lf 8412670172896167501956) (lf 13134568224772871192612)) (node (node (lf 647175) (lf 3309887) (lf 647175) (lf 647175)) (node (lf 12550774955) (lf 139650191573046) (lf 12550774955) (lf 12550774955)) (lf 981897982156300482) (lf 16040960203)) (node (node (lf 47832447049751) (lf 3391845) (lf 47832447049751) (lf 47832447049751)) (lf 12550856883) (lf 5704818709) (lf 16040911055)) (node (node (lf 237589) (lf 1089543) (lf 237589) (lf 237589)) (lf 138551150198940) (lf 696349) (lf 13946306041455445753914))) (node (node (node (lf 1089541) (lf 3473689) (lf 1089541) (lf 1089541)) (node (lf 88858040197222780681601030) (lf 14630920282) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 127007486189767) (lf 56631493189671)) (node (node (lf 270353) (lf 3342661) (lf 270353) (lf 270353)) (node (lf 12684992683) (lf 131954818023496) (lf 12684992683) (lf 12684992683)) (lf 1695823) (lf 62129722662989)) (node (node (lf 7896026205551489900678) (lf 3211631) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 3691307031) (lf 1540282755446259734) (lf 132507192107241)) (node (node (lf 6375596055) (lf 14227767301) (lf 6375596055) (lf 6375596055)) (lf 8523276335) (lf 52232909938767) (lf 8523735135))) (node (node (node (lf 1368199) (lf 3227943) (lf 1368199) (lf 1368199)) (node (lf 1384489) (lf 109961363914776) (lf 1384489) (lf 1384489)) (lf 12101424440460528091144) (lf 1071984270166999206)) (node (node (lf 10134659219) (lf 3211601) (lf 10134659219) (lf 10134659219)) (node (lf 11879702699) (lf 136353804124246) (lf 11879702699) (lf 11879702699)) (lf 14966972619) (lf 16980484301)) (node (node (lf 119309428007061) (lf 3539315) (lf 119309428007061) (lf 119309428007061)) (lf 136351858475176) (lf 136903762043033) (lf 9445818463007429755056)) (node (node (lf 88521357631641) (lf 17046683653) (lf 88521357631641) (lf 88521357631641)) (lf 97322144410151951708749891) (lf 1144036915530088606) (lf 3162371))) (node (node (node (lf 630813) (lf 3375413) (lf 630813) (lf 630813)) (node (lf 101716705222821) (lf 125355600674856) (lf 101716705222821) (lf 101716705222821)) (lf 7969930299079227113608) (lf 132506789388489)) (node (node (lf 86321931657363) (lf 3391835) (lf 86321931657363) (lf 86321931657363)) (node (lf 97318524526761) (lf 138553901154406) (lf 97318524526761) (lf 97318524526761)) (lf 941365585509941392) (lf 69826438291535)) (node (node (lf 120407194837147) (lf 3375485) (lf 120407194837147) (lf 120407194837147)) (lf 8389107771) (lf 122610245001371) (lf 141303956185305)) (node (node (lf 12013854883) (lf 14228185172) (lf 12013854883) (lf 12013854883)) (lf 97926090784102505085681668) (lf 1876195) (lf 3178761)))) (node (node (node (node (lf 548899) (lf 3490067) (lf 548899) (lf 548899)) (node (lf 1026915284114751620) (lf 11275477032) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 47834058006599) (lf 130307497681093)) (node (node (lf 1302673) (lf 3408193) (lf 1302673) (lf 1302673)) (node (lf 12550758563) (lf 119859250413626) (lf 12550758563) (lf 12550758563)) (lf 663629) (lf 15906463915)) (node (node (lf 100615582834835) (lf 3539301) (lf 100615582834835) (lf 100615582834835)) (lf 12550824083) (lf 118761551593620) (lf 140203773452495)) (node (node (lf 12684861595) (lf 1089553) (lf 12684861595) (lf 12684861595)) (lf 483359) (lf 8389304349) (lf 8389500989))) (node (node (node (lf 565253) (lf 3195163) (lf 565253) (lf 565253)) (node (lf 100616656707747) (lf 15436226662) (lf 100616656707747) (lf 100616656707747)) (lf 127008023044291) (lf 13208364209366475784230)) (node (node (lf 1319057) (lf 3342663) (lf 1319057) (lf 1319057)) (node (lf 12684992677) (lf 117661971955796) (lf 12684992677) (lf 12684992677)) (lf 7449747535) (lf 68726792429645)) (node (node (lf 18143619768329) (lf 3375473) (lf 18143619768329) (lf 18143619768329)) (lf 101717107859607) (lf 119311441649815) (lf 132507192074449)) (node (node (lf 14966595743) (lf 14630469637) (lf 14966595743) (lf 14966595743)) (lf 499745) (lf 69825364418639) (lf 17181958382))) (node (node (node (lf 79790579942186610048679940) (lf 3424553) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1333091880732508196) (lf 125354526933016) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 114912455614661) (lf 1071983720075411622)) (node (node (lf 12013723795) (lf 3375445) (lf 12013723795) (lf 12013723795)) (node (lf 16040452267) (lf 126458467762266) (lf 16040452267) (lf 16040452267)) (lf 16040845519) (lf 132507057823917)) (node (node (lf 7969822190145161576596) (lf 3424633) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 94905178115550791936065562) (lf 136903761928345) (lf 811091)) (node (node (lf 1335331) (lf 1187975) (lf 1335331) (lf 1335331)) (lf 13624729795) (lf 778273) (lf 3227907))) (node (node (node (lf 1679505) (lf 3506485) (lf 1679505) (lf 1679505)) (node (lf 8560118009301034123428) (lf 138549740404776) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 8560262142083443753096) (lf 128108474212521)) (node (node (lf 702645114753925252) (lf 3211615) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 797232803100295312) (lf 139654083887216) (lf 797232803100295312) (lf 797232803100295312)) (lf 6107603027) (lf 13503584177088541343790)) (node (node (lf 102815008776339) (lf 3473789) (lf 102815008776339) (lf 102815008776339)) (lf 68723570860077) (lf 14698496154) (lf 140754200363224)) (node (node (lf 8338730055520019054755) (lf 14630838362) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 125907571876035) (lf 15504007363) (lf 3293449)))) (node (node (node (node (lf 1597573) (lf 3277077) (lf 1597573) (lf 1597573)) (node (lf 30239321546787) (lf 12483436602) (lf 30239321546787) (lf 30239321546787)) (lf 56630687883331) (lf 130307497435301)) (node (node (lf 1433735) (lf 3522881) (lf 1433735) (lf 1433735)) (node (lf 3288703013) (lf 136351925076026) (lf 3288703013) (lf 3288703013)) (lf 893005) (lf 15235375275)) (node (node (lf 118209782161559) (lf 3457383) (lf 118209782161559) (lf 118209782161559)) (lf 4093943829) (lf 118761551593620) (lf 62129856946257)) (node (node (lf 846764701413228692) (lf 11274616837) (lf 846764701413228692) (lf 846764701413228692)) (lf 1040439) (lf 6376087631) (lf 140754468831420))) (node (node (node (lf 1613957) (lf 3522851) (lf 1613957) (lf 1613957)) (node (lf 127005875314855) (lf 16644186232) (lf 127005875314855) (lf 127005875314855)) (lf 8486466154191170060422) (lf 128108608643271)) (node (node (lf 1543675923) (lf 3457353) (lf 1543675923) (lf 1543675923)) (node (lf 1433647) (lf 131955623329876) (lf 1433647) (lf 1433647)) (lf 7449731143) (lf 13429788191944442740780)) (node (node (lf 1261021641035644936) (lf 3482023) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 828762948696850582) (lf 118761685827734) (lf 141303419347121)) (node (node (lf 999887088878043286) (lf 15435874309) (lf 999887088878043286) (lf 999887088878043286)) (lf 4765294659) (lf 140202699612375) (lf 141304359002361))) (node (node (node (lf 6198790635083801870468) (lf 3162411) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318121824421) (lf 138548666662936) (lf 97318121824421) (lf 97318121824421)) (lf 128107668906183) (lf 128108608659625)) (node (node (lf 1677893651) (lf 3490133) (lf 1677893651) (lf 1677893651)) (node (lf 3288719401) (lf 139652607492186) (lf 3288719401) (lf 3288719401)) (lf 7583965263) (lf 139104127590573)) (node (node (lf 1269787) (lf 3539321) (lf 1269787) (lf 1269787)) (lf 102816351084699) (lf 1117012018962432152) (lf 1859763)) (node (node (lf 6644080675) (lf 11275395112) (lf 6644080675) (lf 6644080675)) (lf 1613893) (lf 1859683) (lf 3326211))) (node (node (node (lf 1417373) (lf 3424567) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034107016) (lf 116560447045686) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13893214411) (lf 136904835670185)) (node (node (lf 30238247673875) (lf 3440993) (lf 30238247673875) (lf 30238247673875)) (lf 450611) (lf 5839151171) (lf 16175194319)) (node (node (lf 837756402579759250) (lf 3383707) (lf 837756402579759250) (lf 837756402579759250)) (lf 8389107757) (lf 1024091) (lf 1153058409375531192)) (node (node (lf 6778298403) (lf 15436144742) (lf 6778298403) (lf 6778298403)) (lf 117111747322053) (lf 1876069) (lf 3244301)))) (node (node (node (node (lf 1335443) (lf 3277079) (lf 1335443) (lf 1335443)) (node (lf 56628540153895) (lf 14228267092) (lf 56628540153895) (lf 56628540153895)) (lf 98531217821735768159698950) (lf 1062975421309026468)) (node (node (lf 1695919) (lf 3490115) (lf 1695919) (lf 1695919)) (node (lf 7315234853) (lf 117661166649416) (lf 7315234853) (lf 7315234853)) (lf 14027432133) (lf 129757540335786)) (node (node (lf 118209782210711) (lf 3195245) (lf 118209782210711) (lf 118209782210711)) (lf 1387141673934684180) (lf 1540282755446358086) (lf 1657386792662171728)) (node (node (lf 6375612447) (lf 12482723845) (lf 6375612447) (lf 6375612447)) (lf 3959873567) (lf 8523604055) (lf 2089087))) (node (node (node (lf 319495) (lf 3309861) (lf 319495) (lf 319495)) (node (lf 127005875364007) (lf 17046839422) (lf 127005875364007) (lf 127005875364007)) (lf 44535120453701) (lf 128108608413863)) (node (node (lf 3422740499) (lf 3195211) (lf 3422740499) (lf 3422740499)) (node (lf 385067) (lf 119861129461846) (lf 385067) (lf 385067)) (lf 14027448519) (lf 16175177901)) (node (node (lf 119307817394327) (lf 3391859) (lf 119307817394327) (lf 119307817394327)) (lf 136901614297257) (lf 136903762043093) (lf 9445818464107210014896)) (node (node (lf 270367) (lf 16643981317) (lf 270367) (lf 270367)) (lf 5033746499) (lf 140202699579599) (lf 141304291885304))) (node (node (node (lf 368657) (lf 3178801) (lf 368657) (lf 368657)) (node (lf 101716705222823) (lf 109962437656616) (lf 101716705222823) (lf 101716705222823)) (lf 128107668906181) (lf 136904835915977)) (node (node (lf 1946361877) (lf 3424599) (lf 1946361877) (lf 1946361877)) (node (lf 62125695672361) (lf 138553766936676) (lf 62125695672361) (lf 62125695672361)) (lf 7583965257) (lf 62129856897103)) (node (node (lf 10404368998033204142098) (lf 3219847) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846779546229620890) (lf 8255168603) (lf 3080313)) (node (node (lf 11476967587) (lf 12483354682) (lf 11476967587) (lf 11476967587)) (lf 46734412161093) (lf 6913024067) (lf 3482023))) (node (node (node (lf 253969) (lf 3359035) (lf 253969) (lf 253969)) (node (lf 1342104577880981547) (lf 126456051843126) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 120410416439491) (lf 9150634525732254580904)) (node (node (lf 47832447000599) (lf 3539297) (lf 47832447000599) (lf 47832447000599)) (lf 3959873587) (lf 102157552558725185994768402) (lf 132507192058031)) (node (node (lf 237595) (lf 3506559) (lf 237595) (lf 237595)) (lf 139100906021037) (lf 8389353549) (lf 8389615675)) (node (node (lf 6778363941) (lf 16644104312) (lf 6778363941) (lf 6778363941)) (lf 7822338331541218279556) (lf 59930162274341) (lf 3162383))))) (node (node (node (node (node (lf 286725) (lf 3326223) (lf 286725) (lf 286725)) (node (lf 125905692598437) (lf 10200743953) (lf 125905692598437) (lf 125905692598437)) (lf 1630279) (lf 1603340847750348836)) (node (node (lf 385055) (lf 3326271) (lf 385055) (lf 385055)) (node (lf 102816082649251) (lf 109963645616186) (lf 102816082649251) (lf 102816082649251)) (lf 1679437) (lf 16040960171)) (node (node (lf 84022336846697872777953286) (lf 3424613) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12282388643) (lf 1531270608053633044) (lf 16040911023)) (node (node (lf 499741) (lf 1106053) (lf 499741) (lf 499741)) (lf 138551150084252) (lf 1024077) (lf 2072701))) (node (node (node (lf 73733) (lf 3490073) (lf 73733) (lf 73733)) (node (lf 88859811120685952419553286) (lf 15301640209) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 127008023060679) (lf 61029808136231)) (node (node (lf 401425) (lf 3162439) (lf 401425) (lf 401425)) (node (lf 15906218155) (lf 136352864600136) (lf 15906218155) (lf 15906218155)) (lf 5436465227) (lf 62129722662957)) (node (node (lf 7896026205551422750854) (lf 3285391) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1396146124410372118) (lf 12617996332616565440534) (lf 141303419363565)) (node (node (lf 778271) (lf 14228168788) (lf 778271) (lf 778271)) (lf 8523276319) (lf 69825364451415) (lf 1720444884832075870))) (node (node (node (lf 1630343) (lf 3309863) (lf 1630343) (lf 1630343)) (node (lf 26940786663433) (lf 116558433779736) (lf 26940786663433) (lf 26940786663433)) (lf 1477220814650114056) (lf 8781695141208057757862)) (node (node (lf 10403094675) (lf 3342673) (lf 10403094675) (lf 10403094675)) (node (lf 11879702695) (lf 138552827412566) (lf 11879702695) (lf 11879702695)) (lf 16040714443) (lf 16980484269)) (node (node (lf 119309428072601) (lf 3252619) (lf 119309428072601) (lf 119309428072601)) (lf 136351858475160) (lf 136903762026697) (lf 1007715)) (node (node (lf 88521290514576) (lf 17046741118) (lf 88521290514576) (lf 88521290514576)) (lf 13356277955) (lf 1144036915530023070) (lf 3187075))) (node (node (node (lf 9887797121271134814212) (lf 3391797) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716168319113) (lf 126455112319016) (lf 101716168319113) (lf 101716168319113)) (lf 8560226109437932765320) (lf 132506789388457)) (node (node (lf 117108257235091) (lf 3178845) (lf 117108257235091) (lf 117108257235091)) (node (lf 132503030849709) (lf 139653412798566) (lf 132503030849709) (lf 132503030849709)) (lf 1080978823360118928) (lf 69826438291503)) (node (node (lf 102814874558611) (lf 3391869) (lf 102814874558611) (lf 102814874558611)) (lf 4094124077) (lf 14899962058) (lf 141303956185273)) (node (node (lf 15235080355) (lf 14362001415) (lf 15235080355) (lf 15235080355)) (lf 97926681079912863791333380) (lf 15369789635) (lf 3211529)))) (node (node (node (node (lf 9518817198302440767492) (lf 3178773) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1026915284316102788) (lf 12214255633) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 56630151028807) (lf 125909316706469)) (node (node (lf 1433745) (lf 3440961) (lf 1433745) (lf 1433745)) (node (lf 837765199746654370) (lf 125356808634426) (lf 837765199746654370) (lf 837765199746654370)) (lf 7315529805) (lf 16040878283)) (node (node (lf 118207768879251) (lf 3359079) (lf 118207768879251) (lf 118207768879251)) (lf 837769598262853778) (lf 14497259668) (lf 140203773452463)) (node (node (lf 10805813397) (lf 1187973) (lf 10805813397) (lf 10805813397)) (lf 1040443) (lf 12839492371139302883356) (lf 1711436586065690684))) (node (node (node (lf 1122437) (lf 3277083) (lf 1122437) (lf 1122437)) (node (lf 127004935774371) (lf 16107044881) (lf 127004935774371) (lf 127004935774371)) (lf 127008023109831) (lf 1612345298024710182)) (node (node (lf 1450129) (lf 3375433) (lf 1450129) (lf 1450129)) (node (lf 15906218149) (lf 119860995244116) (lf 15906218149) (lf 15906218149)) (lf 5302214727) (lf 68726792429613)) (node (node (lf 18143619751945) (lf 3408241) (lf 18143619751945) (lf 18143619751945)) (lf 100617327796375) (lf 122609976533143) (lf 132507192074417)) (node (node (lf 10671579287) (lf 14630821978) (lf 10671579287) (lf 10671579287)) (lf 401441) (lf 69825364418591) (lf 17181958366))) (node (node (node (lf 79791760533807327459983364) (lf 3457321) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1333088032240467976) (lf 126454038577176) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 119310502125765) (lf 132506789404901)) (node (node (lf 12013756563) (lf 3391829) (lf 12013756563) (lf 12013756563)) (node (lf 16040452263) (lf 131956025983066) (lf 16040452263) (lf 16040452263)) (lf 8781650092566125297862) (lf 139104396091597)) (node (node (lf 7969822186296669536392) (lf 3449251) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103916399648939) (lf 1117012018962530504) (lf 811059)) (node (node (lf 2617548835) (lf 10200743943) (lf 2617548835) (lf 2617548835)) (lf 15235342531) (lf 6376005665) (lf 3252619))) (node (node (node (lf 1286277) (lf 3522869) (lf 1286277) (lf 1286277)) (node (lf 8560081976655523119240) (lf 139649252048936) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1663051) (lf 136905372803273)) (node (node (lf 954848892909928580) (lf 3318163) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1080961229026328720) (lf 138555109113976) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 5704933443) (lf 13503584176538181550126)) (node (node (lf 120407194820755) (lf 3506557) (lf 120407194820755) (lf 120407194820755)) (lf 499757) (lf 122060489179290) (lf 140754200363192)) (node (node (lf 1351717) (lf 15301640199) (lf 1351717) (lf 1351717)) (lf 117111747289283) (lf 15504007331) (lf 3326217)))) (node (node (node (node (lf 1204359) (lf 3162391) (lf 1204359) (lf 1204359)) (node (lf 56627600613411) (lf 13422362641) (lf 56627600613411) (lf 56627600613411)) (lf 56630687948871) (lf 1062977070778040516)) (node (node (lf 1695879) (lf 3547567) (lf 1695879) (lf 1695879)) (node (lf 4094042157) (lf 138550948364346) (lf 4094042157) (lf 4094042157)) (lf 14027432139) (lf 130857723248842)) (node (node (lf 100615985488019) (lf 3506535) (lf 100615985488019) (lf 100615985488019)) (lf 169328817618980) (lf 1761367) (lf 62129856946225)) (node (node (lf 1302559) (lf 11275378728) (lf 1302559) (lf 1302559)) (lf 1040431) (lf 8523604059) (lf 17181941948))) (node (node (node (lf 1105927) (lf 3178789) (lf 1105927) (lf 1105927)) (node (lf 100617059360931) (lf 16912449553) (lf 100617059360931) (lf 100617059360931)) (lf 8486466157489772093574) (lf 128108608643239)) (node (node (lf 1812111379) (lf 3490121) (lf 1812111379) (lf 1812111379)) (node (lf 3288719399) (lf 136353669906516) (lf 3288719399) (lf 3288719399)) (lf 7449862223) (lf 16175177957)) (node (node (lf 1261025489527685128) (lf 3506545) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 101167352037526) (lf 999917878962077846) (lf 141303419314385)) (node (node (lf 1318945) (lf 15436128358) (lf 1318945) (lf 1318945)) (lf 5033730115) (lf 122610245099679) (lf 141304359002353))) (node (node (node (lf 7379382255801213173892) (lf 3195179) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 101716168335525) (lf 139648178307096) (lf 101716168335525) (lf 101716168335525)) (lf 119310502125705) (lf 136905372803303)) (node (node (lf 46730922074131) (lf 3539285) (lf 46730922074131) (lf 46730922074131)) (node (lf 62125695688745) (lf 126459138850916) (lf 62125695688745) (lf 62125695688745)) (lf 5436448841) (lf 9298240007367613317292)) (node (node (lf 50031738724379) (lf 3162491) (lf 50031738724379) (lf 50031738724379)) (lf 103366643826858) (lf 1117012018828214424) (lf 1851570)) (node (node (lf 3422871587) (lf 12214255623) (lf 3422871587) (lf 3422871587)) (lf 55530236715075) (lf 6913040483) (lf 3350935))) (node (node (node (lf 1679517) (lf 3473719) (lf 1679517) (lf 1679517)) (node (lf 1400875) (lf 117659958689846) (lf 1400875) (lf 1400875)) (lf 120410282221763) (lf 9150666052579048063176)) (node (node (lf 47830433718291) (lf 3473761) (lf 47830433718291) (lf 47830433718291)) (lf 483379) (lf 5839151123) (lf 16175194287)) (node (node (lf 981871590655615122) (lf 3408255) (lf 981871590655615122) (lf 981871590655615122)) (lf 8389107741) (lf 745501) (lf 1153058409375531192)) (node (node (lf 3020234789) (lf 16107044871) (lf 3020234789) (lf 3020234789)) (lf 125907840344261) (lf 59930162520133) (lf 3260685)))) (node (node (node (node (lf 1597587) (lf 3375385) (lf 1597587) (lf 1597587)) (node (lf 56628003266595) (lf 14362001425) (lf 56628003266595) (lf 56628003266595)) (lf 118210990497987) (lf 1062977070777794724)) (node (node (lf 927837191354318982) (lf 3178821) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315365933) (lf 119860189937736) (lf 7315365933) (lf 7315365933)) (lf 15906513101) (lf 130857051963562)) (node (node (lf 6715326495144419672198) (lf 3309933) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 169328817504276) (lf 12617996332616565440534) (lf 1657386792662171696)) (node (node (lf 2080595991) (lf 12483338298) (lf 2080595991) (lf 2080595991)) (lf 8523309111) (lf 6376054815) (lf 69827243663455))) (node (node (node (lf 581639) (lf 3326245) (lf 581639) (lf 581639)) (node (lf 6715398561535624495238) (lf 92369177608216) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 40136939708425) (lf 127008828350631)) (node (node (lf 5570224147) (lf 3342667) (lf 5570224147) (lf 5570224147)) (node (lf 385063) (lf 125358687682646) (lf 385063) (lf 385063)) (lf 14966989007) (lf 16980484325)) (node (node (lf 101715094462601) (lf 3424627) (lf 101715094462601) (lf 101715094462601)) (lf 136901614297241) (lf 119311441764505) (lf 8892402629997261095088)) (node (node (lf 2214830105) (lf 16644087928) (lf 2214830105) (lf 2214830105)) (lf 5570617411) (lf 140202699579551) (lf 141304291885296))) (node (node (node (lf 630801) (lf 3211569) (lf 630801) (lf 630801)) (node (lf 101716168335497) (lf 116559507521576) (lf 101716168335497) (lf 101716168335497)) (lf 119310502109321) (lf 136904835915945)) (node (node (lf 5704458261) (lf 3473751) (lf 5704458261) (lf 5704458261)) (node (lf 7583703085) (lf 139653278580836) (lf 7583703085) (lf 7583703085)) (lf 101553901283135817486237712) (lf 62129856897071)) (node (node (lf 10404369013426501156891) (lf 3277179) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 102816283967642) (lf 6107586635) (lf 3080313)) (node (node (lf 12013838499) (lf 13422362631) (lf 12013838499) (lf 12013838499)) (lf 55530505183301) (lf 6913024035) (lf 3514795))) (node (node (node (lf 385041) (lf 3391803) (lf 385041) (lf 385041)) (node (lf 102816082665643) (lf 131953610063926) (lf 102816082665643) (lf 102816082665643)) (lf 13893198019) (lf 9150666052579047833768)) (node (node (lf 30238650327059) (lf 3228003) (lf 30238650327059) (lf 30238650327059)) (lf 3691405347) (lf 1744981) (lf 140203907735759)) (node (node (lf 2214830101) (lf 3539327) (lf 2214830101) (lf 2214830101)) (lf 139100906021021) (lf 8389353501) (lf 8523833435)) (node (node (lf 88255274378863047984037892) (lf 16912449543) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 8412634141899923931268) (lf 1603340847750594628) (lf 3211535))))) (node (node (node (node (node (lf 286739) (lf 3391763) (lf 286739) (lf 286739)) (node (lf 774711505958748292) (lf 10201735192) (lf 774711505958748292) (lf 774711505958748292)) (lf 47833655337027) (lf 130307766132963)) (node (node (lf 647199) (lf 3350935) (lf 647199) (lf 647199)) (node (lf 11745452195) (lf 116560715481146) (lf 11745452195) (lf 11745452195)) (lf 5167996997) (lf 15906660555)) (node (node (lf 84023517546408279781031942) (lf 3457381) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12282388627) (lf 119311307415701) (lf 17114718415)) (node (node (lf 10805813403) (lf 139269) (lf 10805813403) (lf 10805813403)) (lf 483383) (lf 1024029) (lf 8389615725))) (node (node (node (lf 172037) (lf 3522841) (lf 172037) (lf 172037)) (node (lf 88859811120685952352403462) (lf 15302008932) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 118211393151171) (lf 1612349146651181126)) (node (node (lf 663569) (lf 3211591) (lf 663569) (lf 663569)) (node (lf 11879686309) (lf 138551887888456) (lf 11879686309) (lf 11879686309)) (lf 5436465223) (lf 68727060930637)) (node (node (lf 1253401) (lf 3309935) (lf 1253401) (lf 1253401)) (lf 101717107957927) (lf 122610110881991) (lf 132507192107185)) (node (node (lf 10805829787) (lf 14362001413) (lf 10805829787) (lf 10805829787)) (lf 11732696716321784971294) (lf 52232909938719) (lf 141304358887647))) (node (node (node (lf 1122313) (lf 3375401) (lf 1122313) (lf 1122313)) (node (lf 26940786647049) (lf 117657945423896) (lf 26940786647049) (lf 26940786647049)) (lf 1477224663142154248) (lf 1044962122311188646)) (node (node (lf 12013707411) (lf 3195219) (lf 12013707411) (lf 12013707411)) (node (lf 16040468655) (lf 139652339056726) (lf 16040468655) (lf 16040468655)) (lf 14966972615) (lf 139104396091621)) (node (node (lf 6789122479188201341064) (lf 3375481) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136351858360472) (lf 119311307448473) (lf 1007699)) (node (node (lf 88521290481808) (lf 1187847) (lf 88521290481808) (lf 88521290481808)) (lf 13624713411) (lf 1144036915261587614) (lf 3195139))) (node (node (node (lf 1286289) (lf 3424565) (lf 1286289) (lf 1286289)) (node (lf 128105521160357) (lf 131952670539816) (lf 128105521160357) (lf 128105521160357)) (lf 8560262138234951729288) (lf 136904835899593)) (node (node (lf 117108525670547) (lf 3277149) (lf 117108525670547) (lf 117108525670547)) (node (lf 132503030849705) (lf 136355548954736) (lf 132503030849705) (lf 132503030849705)) (lf 1080978823360086160) (lf 13503584177088541540398)) (node (node (lf 120407060603027) (lf 3416479) (lf 120407060603027) (lf 120407060603027)) (lf 4094124061) (lf 14899962010) (lf 141303956054201)) (node (node (lf 12013887651) (lf 14362402902) (lf 12013887651) (lf 12013887651)) (lf 97926681115943859833552900) (lf 15369789603) (lf 3227913)))) (node (node (node (node (lf 1204357) (lf 3195157) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 12215001142) (lf 1368103) (lf 1368103)) (lf 56630687899719) (lf 130307766132933)) (node (node (lf 1695889) (lf 3473729) (lf 1695889) (lf 1695889)) (node (lf 1417261) (lf 126456320278586) (lf 1417261) (lf 1417261)) (lf 630853) (lf 16040878251)) (node (node (lf 100615985504407) (lf 3408231) (lf 100615985504407) (lf 100615985504407)) (lf 4094058533) (lf 118761551593620) (lf 9372026984762097385646)) (node (node (lf 12684894365) (lf 10200743941) (lf 12684894365) (lf 12684894365)) (lf 450607) (lf 1826911) (lf 141304224653501))) (node (node (node (lf 1220741) (lf 3359011) (lf 1220741) (lf 1220741)) (node (lf 100617059377319) (lf 16107315312) (lf 100617059377319) (lf 100617059377319)) (lf 7896134315035445444742) (lf 1612349146650951718)) (node (node (lf 1712273) (lf 3408201) (lf 1712273) (lf 1712273)) (node (lf 15906349229) (lf 125358553464916) (lf 15906349229) (lf 15906349229)) (lf 7449731147) (lf 13429734148748914294828)) (node (node (lf 10330320810210796666888) (lf 3441009) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 101167352135846) (lf 122060287959238) (lf 141303419347177)) (node (node (lf 14966579355) (lf 15301640197) (lf 14966579355) (lf 14966579355)) (lf 175925887369248) (lf 105785658223678075989245982) (lf 140754603065566))) (node (node (node (lf 79791760605864921497911300) (lf 3506473) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1333091880732508168) (lf 131951596797976) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 128106595147973) (lf 136904835916005)) (node (node (lf 801725406134829203) (lf 3424597) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 1071953480082866342) (lf 136354072559706) (lf 1071953480082866342) (lf 1071953480082866342)) (lf 1712209) (lf 139104396091565)) (node (node (lf 7969822190145161576584) (lf 3473785) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103916399648923) (lf 977398781112287384) (lf 679987)) (node (node (lf 2885984291) (lf 10201653272) (lf 2885984291) (lf 2885984291)) (lf 15235375299) (lf 663585) (lf 3260675))) (node (node (node (lf 1417349) (lf 3359031) (lf 1417349) (lf 1417349)) (node (lf 8560118005452542083208) (lf 102266795671606) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1486237360290627659) (lf 136905372803241)) (node (node (lf 954848893111279748) (lf 3375457) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 1080961229026295952) (lf 139654620758136) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 5704933395) (lf 16175194343)) (node (node (lf 120409073901723) (lf 3539325) (lf 120409073901723) (lf 120409073901723)) (lf 499741) (lf 745557) (lf 140754200232120)) (node (node (lf 2751766563) (lf 15301927012) (lf 2751766563) (lf 2751766563)) (lf 125907840311491) (lf 1859779) (lf 3178765)))) (node (node (node (node (lf 1335431) (lf 3211543) (lf 1335431) (lf 1335431)) (node (lf 30239724216359) (lf 13422960712) (lf 30239724216359) (lf 30239724216359)) (lf 98530627489893313900199942) (lf 1062977070778040484)) (node (node (lf 1433759) (lf 3359043) (lf 1433759) (lf 1433759)) (node (lf 7315267629) (lf 139650460008506) (lf 7315267629) (lf 7315267629)) (lf 13758980293) (lf 130857723248810)) (node (node (lf 118208171532435) (lf 3539303) (lf 118208171532435) (lf 118208171532435)) (lf 169328817618964) (lf 52232641470535) (lf 62129856716849)) (node (node (lf 2214846487) (lf 12214255621) (lf 2214846487) (lf 2214846487)) (lf 1040415) (lf 6376087583) (lf 16980476092))) (node (node (node (lf 73735) (lf 3195173) (lf 73735) (lf 73735)) (node (lf 127005338427555) (lf 16912621692) (lf 127005338427555) (lf 127005338427555)) (lf 8486466157489704943750) (lf 131407277777095)) (node (node (lf 5570207763) (lf 3539273) (lf 5570207763) (lf 5570207763)) (node (lf 401455) (lf 138552693194836) (lf 401455) (lf 401455)) (lf 100949364644900102929465414) (lf 16980517101)) (node (node (lf 1261025489527668744) (lf 3539313) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 100617260679318) (lf 122060220711062) (lf 141303419314353)) (node (node (lf 2214846489) (lf 16107044869) (lf 2214846489) (lf 2214846489)) (lf 5570601027) (lf 140202699612367) (lf 141304358969585))) (node (node (node (lf 7379454313395251101828) (lf 3244331) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 92919941079177) (lf 100066832859176) (lf 92919941079177) (lf 92919941079177)) (lf 119311039013061) (lf 132506789404873)) (node (node (lf 1946329107) (lf 3359063) (lf 1946329107) (lf 1946329107)) (node (lf 7583703087) (lf 131956697071716) (lf 7583703087) (lf 7583703087)) (lf 62127843418185) (lf 1957999)) (node (node (lf 50031738707987) (lf 3187075) (lf 50031738707987) (lf 50031738707987)) (lf 103366643826842) (lf 1794139) (lf 2039929)) (node (node (lf 87650737709102135901454371) (lf 12214919222) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 55530505150531) (lf 6778806339) (lf 3416479))) (node (node (node (lf 1679533) (lf 3506487) (lf 1679533) (lf 1679533)) (node (lf 25841543503907) (lf 119858981978166) (lf 25841543503907) (lf 25841543503907)) (lf 13758980291) (lf 9150666052579048063144)) (node (node (lf 30238650343447) (lf 3490145) (lf 30238650343447) (lf 30238650343447)) (lf 417827) (lf 6107586627) (lf 140203907735783)) (node (node (lf 1286173) (lf 3441023) (lf 1286173) (lf 1286173)) (lf 8389107757) (lf 8389353557) (lf 8523849851)) (node (node (lf 55528357437477) (lf 16107233392) (lf 55528357437477) (lf 55528357437477)) (lf 125908377215173) (lf 59930162520101) (lf 3293453)))) (node (node (node (node (lf 1597603) (lf 3408153) (lf 1597603) (lf 1597603)) (node (lf 56628540137507) (lf 14362484822) (lf 56628540137507) (lf 56628540137507)) (lf 127007083520195) (lf 1892455)) (node (node (lf 1187857) (lf 3195205) (lf 1187857) (lf 1187857)) (node (lf 11879686315) (lf 125357748158536) (lf 11879686315) (lf 11879686315)) (lf 15906480325) (lf 1941613)) (node (node (lf 7895918115861830975622) (lf 3342701) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1499191) (lf 1540282755446358038) (lf 1657386792661942320)) (node (node (lf 253979) (lf 13422362629) (lf 253979) (lf 253979)) (lf 8523309103) (lf 8523604047) (lf 8523833455))) (node (node (node (lf 1122439) (lf 3162407) (lf 1122439) (lf 1122439)) (node (lf 8486285992611741450374) (lf 100065759117336) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 44535120437257) (lf 131407143297191)) (node (node (lf 5570256915) (lf 3440975) (lf 5570256915) (lf 5570256915)) (node (lf 7449468967) (lf 126458199326806) (lf 7449468967) (lf 7449468967)) (lf 16040730831) (lf 15906676941)) (node (node (lf 119309428007063) (lf 3473779) (lf 119309428007063) (lf 119309428007063)) (lf 136901614182553) (lf 136903762043081) (lf 9445818464107209818288)) (node (node (lf 270365) (lf 16912449541) (lf 270365) (lf 270365)) (lf 6644359235) (lf 1144036915530088654) (lf 141304291852528))) (node (node (node (lf 368645) (lf 3244337) (lf 368645) (lf 368645)) (node (lf 128105521160359) (lf 117659019165736) (lf 128105521160359) (lf 128105521160359)) (lf 128106595131529) (lf 128108608430249)) (node (node (lf 5704491029) (lf 3490135) (lf 5704491029) (lf 5704491029)) (node (lf 7583703081) (lf 131956831289446) (lf 7583703081) (lf 7583703081)) (lf 132505178595529) (lf 69826572574799)) (node (node (lf 87421711769747) (lf 3309947) (lf 87421711769747) (lf 87421711769747)) (lf 1548349) (lf 6107586587) (lf 3080313)) (node (node (lf 15235063971) (lf 13422878792) (lf 15235063971) (lf 15235063971)) (lf 55531042054213) (lf 13060754226330580041762) (lf 3547567))) (node (node (node (lf 647185) (lf 3440955) (lf 647185) (lf 647185)) (node (lf 11745468587) (lf 136351656640566) (lf 11745468587) (lf 11745468587)) (lf 14698537163) (lf 9150666052578913616040)) (node (node (lf 47830836371475) (lf 3309923) (lf 47830836371475) (lf 47830836371475)) (lf 3691405331) (lf 5704933397) (lf 140203907735727)) (node (node (lf 270365) (lf 57349) (lf 270365) (lf 270365)) (lf 103916332482716) (lf 696397) (lf 8523833403)) (node (node (lf 95119098552483) (lf 16912539772) (lf 95119098552483) (lf 95119098552483)) (lf 8412670170696942895236) (lf 1603340847750594596) (lf 3244303))))) (node (node (node (node (node (lf 548883) (lf 3424531) (lf 548883) (lf 548883)) (node (lf 1026913085091496068) (lf 11274616849) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 56629748359235) (lf 128108474425541)) (node (node (lf 9961593105864873607174) (lf 3375425) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12550791339) (lf 117660227125306) (lf 12550791339) (lf 12550791339)) (lf 7315497035) (lf 15906660523)) (node (node (lf 87421443301523) (lf 3506533) (lf 87421443301523) (lf 87421443301523)) (lf 12550824099) (lf 14497259716) (lf 17114718383)) (node (node (lf 10537361557) (lf 1187845) (lf 10537361557) (lf 10537361557)) (lf 483375) (lf 8389304397) (lf 8389615677))) (node (node (node (lf 303109) (lf 3162395) (lf 303109) (lf 303109)) (node (lf 96218610196643) (lf 15435874321) (lf 96218610196643) (lf 96218610196643)) (lf 127007486173379) (lf 1612349146651181094)) (node (node (lf 1187977) (lf 3227975) (lf 1187977) (lf 1187977)) (node (lf 12685025453) (lf 139651399532616) (lf 12685025453) (lf 12685025453)) (lf 6376005711) (lf 68727060930605)) (node (node (lf 13745439023113) (lf 3342703) (lf 13745439023113) (lf 13745439023113)) (lf 101717107957911) (lf 122610110881943) (lf 141303419363561)) (node (node (lf 10805829783) (lf 14362386518) (lf 10805829783) (lf 10805829783)) (lf 499761) (lf 69825364451407) (lf 140754603065566))) (node (node (node (lf 40134926082057) (lf 3408169) (lf 40134926082057) (lf 40134926082057)) (node (lf 10920688686960707141640) (lf 119856968712216) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1477224663142137864) (lf 1071984270166769830)) (node (node (lf 10403111059) (lf 3342675) (lf 10403111059) (lf 10403111059)) (node (lf 11745452199) (lf 125358956118106) (lf 11745452199) (lf 11745452199)) (lf 16040714439) (lf 132507057823949)) (node (node (lf 7969714099905612644488) (lf 3408249) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1531963) (lf 136903762026649) (lf 1007667)) (node (node (lf 88521156264080) (lf 1105937) (lf 88521156264080) (lf 88521156264080)) (lf 15235326147) (lf 778321) (lf 3219847))) (node (node (node (lf 1417361) (lf 3473717) (lf 1417361) (lf 1417361)) (node (lf 6789194545579406164104) (lf 136350717116456) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8560262142083443769480) (lf 136904835899561)) (node (node (lf 117108525703317) (lf 3342685) (lf 117108525703317) (lf 117108525703317)) (node (lf 132503030833321) (lf 138554572243056) (lf 132503030833321) (lf 132503030833321)) (lf 5839167571) (lf 13503521126143398363182)) (node (node (lf 120409073885339) (lf 3441021) (lf 120409073885339) (lf 120409073885339)) (lf 8389107771) (lf 122060489179290) (lf 136904835801273)) (node (node (lf 15235113123) (lf 14630469639) (lf 15235113123) (lf 15235113123)) (lf 117111478853827) (lf 1892579) (lf 3260681)))) (node (node (node (node (lf 1335429) (lf 3227925) (lf 1335429) (lf 1335429)) (node (lf 25841275035683) (lf 12482723857) (lf 25841275035683) (lf 25841275035683)) (lf 56630151012419) (lf 128108474179749)) (node (node (lf 1302663) (lf 3506497) (lf 1302663) (lf 1302663)) (node (lf 3020251173) (lf 131953878499386) (lf 3020251173) (lf 3020251173)) (lf 7315497029) (lf 16040681643)) (node (node (lf 118208171548823) (lf 3424615) (lf 118208171548823) (lf 118208171548823)) (lf 3422855189) (lf 14295793812) (lf 1974385)) (node (node (lf 12684861589) (lf 10201636888) (lf 12684861589) (lf 12684861589)) (lf 450591) (lf 6376087639) (lf 17181941996))) (node (node (node (lf 1351813) (lf 3391779) (lf 1351813) (lf 1351813)) (node (lf 127005338443943) (lf 16643981329) (lf 127005338443943) (lf 127005338443943)) (lf 8486430125394151096454) (lf 131407277777123)) (node (node (lf 1204243) (lf 3424585) (lf 1204243) (lf 1204243)) (node (lf 8707709976289488486564) (lf 126458065109076) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 6375989319) (lf 13429788193594314162220)) (node (node (lf 1261025489527685140) (lf 3457393) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 101167352135830) (lf 122060287959190) (lf 141303419347153)) (node (node (lf 14966579351) (lf 15301910628) (lf 14966579351) (lf 14966579351)) (lf 1597507) (lf 122610245099727) (lf 17114710238))) (node (node (node (lf 110512261243017) (lf 3522857) (lf 110512261243017) (lf 110512261243017)) (node (lf 1333091880732491784) (lf 136349643374616) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 110514274869385) (lf 128108608659657)) (node (node (lf 1220629) (lf 3473749) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 138553095848026) (lf 1450033) (lf 1450033)) (lf 5436465225) (lf 139104127590605)) (node (node (lf 7969822190145161560200) (lf 3506553) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103916399583387) (lf 1117012018962530456) (lf 1666398938913718322)) (node (node (lf 3422855203) (lf 11274616839) (lf 3422855203) (lf 3422855203)) (lf 1017924579749298371) (lf 193520355377184) (lf 3293443))) (node (node (node (lf 1679493) (lf 3408183) (lf 1679493) (lf 1679493)) (node (lf 8560118009301034123400) (lf 109963377180726) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 113813212455107) (lf 132506789159081)) (node (node (lf 1237015) (lf 3408225) (lf 1237015) (lf 1237015)) (node (lf 1466419) (lf 139654889193596) (lf 1466419) (lf 1466419)) (lf 6107619411) (lf 17114734831)) (node (node (lf 120409073868947) (lf 3359103) (lf 120409073868947) (lf 120409073868947)) (lf 1024061) (lf 745549) (lf 136904768684216)) (node (node (lf 55528088969251) (lf 15435874311) (lf 55528088969251) (lf 55528088969251)) (lf 125908377182403) (lf 1859747) (lf 3195149)))) (node (node (node (node (lf 1597575) (lf 3227927) (lf 1597575) (lf 1597575)) (node (lf 56628003282983) (lf 14227767313) (lf 56628003282983) (lf 56628003282983)) (lf 98531217785703672605851654) (lf 1044961022799544484)) (node (node (lf 1695903) (lf 3391811) (lf 1695903) (lf 1695903)) (node (lf 4094009381) (lf 116561655005256) (lf 4094009381) (lf 4094009381)) (lf 15906480331) (lf 130857723052202)) (node (node (lf 118209782145171) (lf 3178861) (lf 118209782145171) (lf 118209782145171)) (lf 169328146415636) (lf 47834326425623) (lf 62129722499121)) (node (node (lf 270367) (lf 12214902838) (lf 270367) (lf 270367)) (lf 3959873583) (lf 6376054863) (lf 140754468831420))) (node (node (node (lf 188423) (lf 3227941) (lf 188423) (lf 188423)) (node (lf 127005875298467) (lf 17046683665) (lf 127005875298467) (lf 127005875298467)) (lf 1646665) (lf 131407277777063)) (node (node (lf 1812127763) (lf 3162443) (lf 1812127763) (lf 1812127763)) (node (lf 7449485359) (lf 139652204838996) (lf 7449485359) (lf 7449485359)) (lf 14027448523) (lf 16175177933)) (node (node (lf 101715094462613) (lf 3359091) (lf 101715094462613) (lf 101715094462613)) (lf 101717107875993) (lf 119311441764553) (lf 9445818464107210014928)) (node (node (lf 2214846489) (lf 16107217008) (lf 2214846489) (lf 2214846489)) (lf 6644342851) (lf 140202699612319) (lf 141304224751857))) (node (node (node (lf 237585) (lf 3309867) (lf 237585) (lf 237585)) (node (lf 128104447402149) (lf 102265856147496) (lf 128104447402149) (lf 128104447402149)) (lf 128107132035269) (lf 132506789404841)) (node (node (lf 5704425491) (lf 3408215) (lf 5704425491) (lf 5704425491)) (node (lf 3288703017) (lf 136354743648356) (lf 3288703017) (lf 3288703017)) (lf 7583965261) (lf 69826572574823)) (node (node (lf 10404224882845128286226) (lf 3195259) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103366643761306) (lf 6376087635) (lf 3080313)) (node (node (lf 11208532131) (lf 12482723847) (lf 11208532131) (lf 11208532131)) (lf 55531042021443) (lf 6778806307) (lf 3449251))) (node (node (node (lf 918828892453732484) (lf 3522871) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1342097980676988962) (lf 125356540198966) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 14698520779) (lf 8855486620552901755048)) (node (node (lf 47830836387863) (lf 3514795) (lf 47830836387863) (lf 47830836387863)) (lf 417811) (lf 6107586579) (lf 132507192058063)) (node (node (lf 1946378261) (lf 3473791) (lf 1946378261) (lf 1946378261)) (lf 8389107741) (lf 6107602973) (lf 8389615707)) (node (node (lf 6778331173) (lf 16643981319) (lf 6778331173) (lf 6778331173)) (lf 125908377247941) (lf 55531981545509) (lf 3326221)))) (node (node (node (node (lf 873787397950718084) (lf 3424537) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628540203047) (lf 14630469649) (lf 56628540203047) (lf 56628540203047)) (lf 118211393167559) (lf 61029808365639)) (node (node (lf 139273) (lf 3227973) (lf 139273) (lf 139273)) (node (lf 11611234469) (lf 126457259802696) (lf 11611234469) (lf 11611234469)) (lf 1062963875027697860) (lf 68727060930661)) (node (node (lf 7896026202252887867526) (lf 3162479) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 3691405335) (lf 1540278906820018198) (lf 1657386792527724592)) (node (node (lf 253975) (lf 13422862408) (lf 253975) (lf 253975)) (lf 8523309087) (lf 8523603999) (lf 8523833439))) (node (node (node (lf 1237127) (lf 3211559) (lf 1237127) (lf 1237127)) (node (lf 8486322024707295297670) (lf 102264782405656) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1477224663142154308) (lf 1071984270166999238)) (node (node (lf 82814444134824463330082835) (lf 3178833) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 909359) (lf 131955757547606) (lf 909359) (lf 909359)) (lf 13893198023) (lf 15906676909)) (node (node (lf 119307280490633) (lf 3506547) (lf 119307280490633) (lf 119307280490633)) (lf 101717040758936) (lf 119311441666201) (lf 9445818464106941382832)) (node (node (lf 270361) (lf 16912523388) (lf 270361) (lf 270361)) (lf 6644392003) (lf 1004422578034032798) (lf 141304157634800))) (node (node (node (lf 368669) (lf 3309873) (lf 368669) (lf 368669)) (node (lf 128104447402121) (lf 119858042454056) (lf 128104447402121) (lf 128104447402121)) (lf 8560262142083443769540) (lf 136905372803301)) (node (node (lf 83418980732527781374738436) (lf 3539287) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 91882494582086001678942224) (lf 136354877866086) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 132505178579145) (lf 69826572574767)) (node (node (lf 102815008792731) (lf 3342715) (lf 102815008792731) (lf 102815008792731)) (lf 499771) (lf 104576584825607806998102042) (lf 3080313)) (node (node (lf 11476983971) (lf 14227767303) (lf 11476983971) (lf 11476983971)) (lf 55531042086981) (lf 15504023779) (lf 3383707))) (node (node (node (lf 385031) (lf 3244351) (lf 385031) (lf 385031)) (node (lf 11611234467) (lf 138550679928886) (lf 11611234467) (lf 11611234467)) (lf 14698504387) (lf 16040960227)) (node (node (lf 47832446984211) (lf 3375461) (lf 47832446984211) (lf 47832446984211)) (lf 3959840803) (lf 46734814781461) (lf 17114718439)) (node (node (lf 4093878293) (lf 1105925) (lf 4093878293) (lf 4093878293)) (lf 138551150198956) (lf 1024085) (lf 8255135803)) (node (node (lf 125905424130211) (lf 17046683655) (lf 125905424130211) (lf 125905424130211)) (lf 8412670172895966150788) (lf 1603336999258325028) (lf 3260687))))))
set_option maxRecDepth 524288 in
private def p2314263 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xbbc4338316983f31bc60f4c7d804e009418b82ef065d31ee0138025137a1eec1b78c6f18f32ed418d47cb800226342a080ef06762654297839113821ec42d887cb137931de5bd851891b3252c46c4c7592e22352605cc0b049531ce013802318e30b741274c3996ce23fa5fec6650cb230e45fe4c6f8ca6197c61f4c39936230e44d64c6d8cda1eea635c20d0c5931a635a878e98cf10343124c658bc21a52631c5e10ea5314e0138025184b0bc45e34bc58d661852411c4a71849200e014802318bd000600089b9004a008c3ad894f0fb6208c62e47d3810e1f4c4014001978a0002608c4d90b9d2e5e485897111550006077800101f203dc5cb81bf186a30441b78c34972f06fc5cb4c018ea21a525cbc023004a04d441087d91096207c3eb88f110361f7c4b78995004e30d41b7835f137a26643db87b1060226d44e085990b9e1e8c1c983a709a21b5c1978b97180100060008bc58e8e009c0128023037e04d45e2881c987f26c462889ac800326940008539134200a40138025004606fc09a881d0faa30ee43188cb062e2f6e3a68502800303bc4d2800117b530461ae8c3e97b700940118bdb0fb2208462e4bdb8ed214c420180290046212c4588443133a30ec5fe8c11132926161e1842e8003269407780010a721d944d0857f137a1ec44e0838b072226645ff899480032694077800113821ec44de898516c215fc4d049858b621f2e2b889a88003067c4d280ef130a00044be838b07220e4c4cc8995020a0c041978817066a0ce43e5820d13221ff462980870fbe2f6c4b78c55136214c431dc63b0ea53186178831698bf13642234c5d837e04d261ccc3918a1316e0b7835a98b31b1c03b484f8fba213a62bc6b30e75315637087a29093252c4244c53804e0094011884510c2091c1d3831a98a300a40138ba0989f0fd430946cd8d961b32626cafb10c9312e36b8c498ba61892623c5d30c5531165fd89a09887174c36b8626988308c43204c3f8f2626f261ec30106a930ee014802700461db43b483390cd619643328991136a26c44d682dd0ba6093c2ff8c399202211a61bc4230c7d30d60138025004604d418d8c3398462072618c7d711e130be3298768985b308c4444c2b904630a63ed894f0eb5309e2ce85cf184b12a43d14bfd804e008c3388bfc984725944314c2197921e8a60fc4d91369304629e8c109203259448046cd8d9a01da60ecb111089306e47b882298332d9c4764c1787e2141a608c76916df2dbc6084c158fae2522413c955104d304e4a4894b111530464d8867104322642607c35d0f2530362d88564905325644144c0b804e008c10c824f13620b7432989b498131a7c5b14c0788fe15a2602c51909621e8a601c6dd0f45300619c824713212ffe180832e97fb092c4c84bfb805200945fa4bf98e0a1e9a5fbc94d167a189a5fac4e70a052fce28189a097e31f644254bef8e9e21844b8893697db16bc5f5c47d0ad52fa61f5850697cf1b4403b4be5928e2f8e4b2896297c314e43b74bdf8a721db25eecb1110c12f6e2c6852e97072e0c1254b9d973a212a5ecc5b30a692e4e5c9886c97af1b543204bd596e20c4a5e9c6ef0f4d21ae3ee886a97a30dec3ca4bcf8a06232c5e6c7d51797251c3ad4bc997661d6a5e3c75d128e2f164b28863062d2f0e3ed88d097831f5448085fe977f140c5dec9051262233a5ddc8d111ee21a25dcc96511952ede2ff8bb5965e219a5d9c945176325c44b74baf8c4a2eb65b38944975717fc5d4cb430eb92e9e4a4894b12592e962d885349747102c3124ba18ba617fa5cfc8b1173b24c44a64b9b92fe00845ccc3050606007a5cbc985000625f404382250ffa21064a18840972b1bb432048798fbe21e25c9c7df172325143ae4b8f85e62e360138025062d2e2e2118b7497072e0c4254b8987ea11a25c3c8b310992e16326876891671f6c4594b838fb225343ae4b818d761e425bfc5430ed12df62098519096618925bdc8d9129625d25bcc4230c892dde3fe88a79286229a2d0c4ef0b42104c28c4b758a6e14c25b9c6f50e7d2dc63ae8b419682218a5b7c4230a7a14c25b6c2f306ce0c4a5b5c2f104320c5c3158b6990c22d9e4b8890a96cb0f742ff4b638ba617f25b0c5390a5d2d7e30b8615093a1b2403b4b5d8c2e185424e83f896b71c2c263809a96b30a2434d4b578456196c3224b558dda1a6a5a9c7b50f4d2d462f5801e969f125c2b44b4d84922d2e485897110892d2624b878e968f0d342b24b458bca1d4a5a1c901168325944a34b3f820203fc5804b3d9262244259dc313167307ac30c4b3781921d4a59ac5bb0f5d2cce0b78564966325342fd8b2f8fb22412596c7d510c60c52595c5e70ea52ca63d98b278dde1ea2592c6190c26199c1024b2390c21f7c46a85189627002c0fc8b1296430dec5864b1f8d2a1a6c156849700ed1fee3fd87ef80c61f1e3e387ee963b1f0c06b8b1b8f82002a58cc5ed08fe1a6258bc5ed0bde007a58ac00b1627018c3e089550fd92c464b8886c961f242c3124b0d8d861b0403b4b0b88fa16d42b14b098ea22bca583c69f160b0dbc3c54b03884614b223cc479079d2c0610e821f15ff002c04387c512b21fea57ec7fb010d2bee3eb896695f324dc4b8894495ef0f1c1e2869295eb04442984af384621912578c02d0186061c0b8808900ed) (ReplayFast.packedGroup 6 0x313a6c3c6c5015a02ac3db865f0e81361636b840d18ee1e8a6c1c6510c251ff63fe80869b03103428f4d7f975e1d5a6bec64b0c252f4e3d98bd29af7198c50448f591ee23d26bcc461142935de144835a9aeb1a7c2fd4b179392262c58b4d738dde1eba6b8c6ef0f7d35be06783149adb100c07785209ad71d1428e4d698e8618aa6b3c69d0c29359663a88ec9ac719bc5044bcd979a258a6b0c69d0dde1cf26afc6d70f4535762e98cc49ab7136436b87a30e3225be4b78d5992e224a26abc70d0d2535563ad8a309aa71ee439e4d5186c228426a7c6d7184135365f188ee9a971eec3b44d49867605326a3c65b14112d662f78b589a8b328c5084d4385e20c4a679c40319e535060678d388fb31f6434e892f19a534fe38d8d3d8daa1ea267bc7b319ed34ee0888c7c9a730f442864d3783ee2d8a69ac1f70bfd34ce346835a9a63284461e8a0c9a5f194c39f4d2d9a4e1cf2695c6d50f4534a62f38a289a4f1a742fd4b7796ee021a692c0ad014e108c32c853d08cd348e29e876e9a43036c18b4d1f8432189a438c94b10e134764ba890f9296243a68dc1f706262ed45b24d198bce1a4a68bc6b50f213456088814c9a27019c4c581db0409344646e88f710e9343e46b89651271343605680a7011a2724034898b086a0ffc2314b519392262c2f48b509a17177c3a94c3198622522684c1f70635341e16e824c9a0b139c6804d038dfe1ea2680c75d0a3a33fe63a894499fb0d7c5084cfb81f21472614cc2911b91f7e3ef88d50a3933b6676831499f30f342404cf7815a02ac37786b50e7933d616e871a99e71b543124cf18156029c677c339192133b663a886099d70ce41984ce986ba1e52673c1b70b9d33965d485fc95f31d3c57c875c99c708dc3244ce1837e304266fc7b30f2122463d9878e8fbb1f744484cdd86ba033c18d4cdb8b321e8a66cc1bf1909335e1ee8c5e95f72bec4814cd589b21c62669c4d90e3d3346206862a999f02ac053823104cd33361ed85fa99970f4c2028442999313c43e14cc78d3a1e52662c2190c55330e2818581198313ac2768b14997f194c3db876a90db21b44b8881a997b14f429c8a1507ba286265dc1bb01b204ba65cc00b107e1f164ac87c4996f06fc1d647fb8ff6021a65ac0f90a3d32ce14b8291075932c607c8322961f103426c8719125225c45874caf89ce2872656c0d906292fd606d8bf4995706fc2e74ca9938a261c04e80f101ea2c02653c26b0daa3296106862699470bcc1af831296e702b405587b316e5328632e863e993f1fb40314c9d84d6282264dc3dd0bf52c6e17b87c38f862c6a64cc40d0a31325e06d8314992b2ed42fe48b792aa22da1c0c3c5092a0ffa1bfc38100e20dfa649c0c902353246118826e991f126c24c8612991b1be4645c2350c81212e215884a99130074214863f0c8a1be411d4c878bbe185a642c0470269320e5628539156d31fe210863e90c731fc4314c7d8a7614c2639c6ed0c7d31be211853098a7195432047db8fb626825f9cc5313292dbe113826c920b30543ab48b1926222c2425c6f70c7d1f563ea87cb18a626545b880ef18f91f563e58c53132a00044c6833713221f2c0778027004a008c3ac8947129a1f543ec886310960c5c12582ef05e2083419a899491a31a7430948cb8786141a3edc75b17f62ee44a347d787ea14323e5c7cb137200044c689050e8e009c01287db11960c5c43187d50eda211c19d833d132a1f5c4c847db8e8e1d140148027004a0c5c43487db0ed223445f9490593721f2c3a387430052009c0128b6f062e218c43387d50fb2211c4828c6f0bfe26d44d6866718e626425b7c7cb0e8e1d144dc8001131a00a4013802516de0c5c43487db11a21dbc5f9c54717e531c62f3863e96df26e43e5874700022634013802500460cec19e899513220c5c43187d5108e2dbc4e08775137a1edc63889b4990318ac622c20d0661232e01480230a8e15242a089a1133a26944658bfa983f2ec44b04c0b8a821dba3e5c9b90f9600044c68c0b134a320401480230ed61db42a48c45133a232e46588cf0faa1f644568905183e111a640c027004a0cec19e899513220bc418b886310d21f543ed884711a21f5c3b48c458a8e311261dc6ef16a5302e000898d0a821db4000898d0a82009c012833b067a26544c882f1062e218c3ea88470ed21f5e013802318151f2e4dc87d70f952ff63ea886316d91f5e000898d004e00943eb85470a9226844ce8bfb17fa15fc46887d5137a1f6c47787b70f6221a44da89c1063613642cc83a90b9d1f5e61d8027004a32044ca87d713422fec46887db10d20c5c1778c7a8faf32044ca8c3b0ede1f5c3d889c118f60c041c5899898f703bc19747d7804e00944de8c7b06de1ed418d89b510ca1f5c4b38b070a0e26b41f7860717361d4a640cc3b004e0094178831710c621943ea87d7108e259c1c889c10f621ed45b789bd136a1dbc4c88b070cce26b263fc965108d30ee000898d004e009419d833d132a2644178831710c61f544238b6f072227025b7c02700461ed44da82dd0642091a3e5c9b90002263407789a50a821f2c5b74bfd8052009c0128c3a96df00a40138025004614c43b7840316de267422188ad0faa218c18b8c7d05e226525b7c027004a199432c8bfd135a26c41068b6f18a2265448283310fb2)) (q (ReplayFast.packedGroup 6 0x231427c482d918e13e225ac8bd09690f0644b83c0901322641e04807912a0f020eac82f03a9201641881d4900320b40ea40bf900a02fa3ffc807017d1fde40480be810f200404347f38ffe021a031c7f700c51fc63f880628fa31fcc031400b8fa2002a3e7c7cf00151f363e6800a8f931f240054c89802e322259fc037167d2c0601c8b009b83005c6e04ec3804e3b0a70cc5d31c313a962f08ea49bd3150c6f44ecb8f621e3a3b8c33d0ee138a61818e289ccf0cf47334c8d8bd632325adc04316b52d562f38b5485bf028c16f40df804a037a0fdc02703f5041601b8104820700dc081422180720882111c0390445089601c8224882b00ec20a44198076106220bc03b082d0f8e01483e287c300a41f04b578bd62d5a025c02300950126011804889b7029426d404d80460132764c77516093b1e3328d229cef0a7c73b4ec181563b0262bc64b18ad2616021898499e3196c6784c93807e324a272c0ad09c910d60218434885b010c2164431808610c2219c043086510be021842e87fb00c41fe4055807a0152270c0ad09c1138e05684e281d300b407440eb805a03aa174c0ab05d10bb605582ec838b02a40e24051807a01420e3c0a9038d014e01e8052823700fc08d411d807e0472090c03f0241047e01f811e8477010411d4123807e048a1fcc03107f103b601680ec85d702ac175420b805e082a0e1c0a9038508fe020823e847b010411e43ff80620ffa1fdc03107f510060188400841300bc1044207805e081a102c02f040939e60168e78870300c41c04ec58cce1dba761c5d30bb2176c3e0c00b03f61f044aa88329d830a741754ebf860238aa75ec07507053aee23e85629d7316bc2b14eb788fa1a4a25ec739097a1d0275ac4390e313ace23e85e70e021a4a758c5e70c913abe23e84ca9d5b0f0c3224ea39d461d6a755c20d08061912754cbc919b521964a588649d4f1e8c2778c769d4b1af434984950c253a8e4b189469d4306b41aa4e9f8d6e1ae403b4e9d85020d4a3fcc7f9010d3a6e20689489d33163426685ce9d2f0a6418943e5888a111c1d883e49d2b03641bb83149d27060418a4e91998e1c7a3fac06311d61fd2747c5a3126313bc28c492f925e24c44794e8d85e203e41918d110a4122be4a588af088938ee71d87189d17083407783229d131dd43c54e878ba62ab2742c4230cba31c2741c7e30f8b1f140054e81850e0b323e3c0630f8e216a600cc0106a5227e4a1889e9cff0a1c1a94e7d86ba0d4a73dc35d1add22764ac889c8ee319c42a487709cf3030c0c380ea9cef07641044e75809e0512739c6ff0c8139c60f081df06a539be34e8e6d8bc21852735c4030c7d39a62e6871e9ccf013c2a4814c97bb2f74191496392ca258c3c54e658a921dba731c6ff0f5d398636a87ae9cbf23543ab4e5d843a176c3134e5b8ce214f43b84dad8b2636b272cc28906a5395e20d85309cab0f442ff4db3861236ca729c5b10f5d3946167820d04cd393e1e88e4988063922726c1b30b9d392e0b681b0929325243124e49899a1182723c6670ed5391634f8e3c9ab31c64485cd591215390e3388d229c8319c43b74e3f88f60f3a488c9310daa24443164d6b89de2aaa4a4c7490a3d23564a2897111aa25244a589751ad61e8a71ec71b1c771e2c5f1892a9c730fcc3094e3786b60d4c0c48b1e9c6b021c3fc87e09c671a7438f4e318d3a1a5262cc6c918b1228e4aa88a29c5f1bfc5574e2d8bfa180c2ea83e09c5708c41964e29846e0cd2713c7931c4b15942b182ad03122d2403b4e23881a38863ab8cff0a41387e3a38bd49c3b165c2e784a50a31386e039807506f938663ac8bad0c552d765ae8e178062185a70ac2ef0ea524e649c874e9c2707fc30a4e118b621eaa707c7b5164d383637e87a89c1700b4018850c9c130a9c1be4e0785e60bc45364e058a72142a701c5bb0f5537f60fb8dfd1a6d38064fc809a9bff06242b447f992aa1fe26fecbb5062537ee5668543153537e6016818f0d99343e3a78d0f0a3137de01680310a1d247e3df87a68fdb018c37387ed12aa247a6fac1f306d60bd41894df3810e040c3ff8923103137c617983129bdf369c28c4ded8f621e9a6f5c7b50ed137a63358da499b71dd466d4de785ba1c7a6bcc0ad014e100c2068d789bcb24a46f1c2dd0e39378635987409207252c1e889030bf5377e180833498af02b405586ed18ad364e2a18d92919b252c4664ddd86a21d4a6edc94b1205207e4a5881e9ba337444bb4dd98d2215aa6ebc5d31a6937564a588ae9ba714dc5814877912621da5d7c7570ba62eba6e8cb3d0c49373e348835a9b9b1b5c6944dcb872228e26e4c08900ca371e06581709b8b2e643a94b9f973e10fa5ccc98b13922e626e1c08900ca0c0418281709b83006c214811b0a6936fe1b783149b7b174c34f8c9a9b770c043a94db98daa1c626dbc2ef165536d61c88a0c9b67031c1aa4db183ee0c5a6d7c7b30dea1e9a6d6c77b184136ae2068da98a3218946d3cb3d11b5369605680a713920234233846907ce10d25d9cbb30f45368e6c7888c9b43282433884669b3f12043494d9d828e28126cdc0ad01561a74376873a9b3308ac3204d978602318a6cac64d0c81364e3328b889a630e441c58d30971302b40538b889b2325dc38e8d8f926224ba6c6c40d1b17136421f4d898cc2) (ReplayFast.packedGroup 6 0x3f6e2ff8afd091e1fba7ecc6af00c624727ebc5390ed13f5651389ef0ff53f4e0fb8fca9fa3011c7e7c1bf02653f3665b838514a60cec5404fcb9202308c2ff8d41062d3f2629d8fc7822214ba7e2c4f511c13f0e10b821315fd3f061af83149f7f1fe444d4fbd8a76141a7ddc1eb19453ee630b86131f6f0aac1024fb5991e13827d9c111065d0d8e1b18fb183e60c4a7d7c24f049a072c1124fad9146226a7d5c2dd196d3ea626c89771b1e378a7d3cab51f4b15b45674fa387a207ac6434fa1803a075c5ae4b7b96f61e8a7cfc56d155d257e4af8f9b1ed93e766c28aa49f371aec3c74f9992e61e8a7cbc80b01bd3e56263842c9f2733ec53d4f918d76184a7c7c5df0c9a18fa7c6c3f5154d3e2e30a86170d3a1b141fa8ae91f132a9c16e8cd29f0f039c2884f8587de0f3a7c1c5df0c253e0625c84e092bf257c1c58ada9eff0e7c1ce87fa9efb1d441974f7b96e227427bcc0df0f9a20427bbc6530ed53dd62a38f7386761db27b8c1551629257e4af838b14d53dbe40787f092bf257c7b6c38b15dd3d2e2488c9e92bf3d2c4af4f6b89b211127b4c38515013d9e2a18f658cb21da27b1c0a50142173a4afc38b0f1e1e4c34e86b506ba2ba416e895e9ec30cec2a4876c9443288400b8013002a24627afc3e31ebb002c4504e2f8ba638ba7adc5d30dfe2b227acc2f311c13d5e3ad8acc9e7f3cfc0ab4f5586761daa7a9c5d30bae12aa7a8c38b156d3d3e34e878e9e9b0bcc3a7886b13a13d2e61189d0895700ec2558417001622a27a4c7c30afa327a7a3caab0b1e2aa27a2ca850ada2a227a1cab71e8315b45684f3f90522bf279ec4ef0a393cee613857d0ff527461af89d09e731df43bd8a889e6f3cdc2c9859915713cde562858f15a13cd613e86969e6714341e185309e6315c45664f2f8b7216ec00b4f2d897613142334f2b851238da794c4d709a21fea793c45508b21cea792c0f90a413c8e0d681729e43011c1274f1f8ae22b4278ec08d0112170a78dcc5900ee0fdc30c4f1985920b2c0f44f17846a192278ac2891d3e1a52789ce9f0d253c4604c84c11e1f1a6c151828a9e1b195431f4f0b898a13041e74f09811e024c2df4f07808600fc2984f05949a379c51d4f03898a10d2780c38b1df93bfe0d681709dfb0e445364e17805e385a77dc4d9008e11126aecadb14d62b8c6ae8a808c6b16f426485c3012a06bc38686350a613be6264870d0b8302542e245bd8b82025c2de4ef78126023c2e24ef58e4e1cb43494ef38ef21dd454a4ef18bda1d4a777c1af02393bb63a287470a3a3bae68883229dd30f9c2304ee7835e048a772c5e90c7d3b8e05380549dc326ec518807695e317841f7847f0a1e1a4c15185690d7a2bc276fc571158d3b764f48a769db7291c07c8a749db300740f284810d353b5e2f685ef003d3b5608b832e9da70d9c3c54ed18eee1de45444ecf853a1a52766c57112313b061e283eb13e939de320864908a219f2734c3670ef21a7c4f48c4d0f15367e185803f00820cca644c07302e1280602180410c9127f62e9821911c218ac4fcc517064527d634982a30da527c634a89ed8c32260e0ec898293d307dc5b649e594ee0cec52449e188fe11dc4eec3fb0a0d27662a189d58cb21dba4e8c2f3139b07dc18949c994de0c0c182893e938f17841f789bf88fe0f3a4d5c543131719943b742a38d260a8c34d4983853e08124bfcaf70bc20fdc6cf49718ae22a224b2c1f516c5257e444892b1cd20eb24aec5e91911007e4db801e92af269c4ab4955934625524a9c99712a5252e4df894a928726ec4a149419386250249fc99f127d24f64c7893c927726cc49d4939935e24e249bc993126d248e4cd8922923326ac48c409b9316026a47ec98b11f923ae4c488ea807b00ac01e4033930200ca442c0211109256e0178e7692b30b04760405580560152028c02b00a1014e01580528097027c0254049813e0122026c09f0099012e01a804a809300d4024404d806a013204dc9830135005e00b809a802b005404d40138026026a00fc9f5003d255e4f2801e92ab278400f495393aa007a4a5c9fd003d250e4fc801e9283280400f493f93ba007a49ec9cd003d24ee4f8801e927327b400f493793a2007a491c9d9003d24664f4801e91fb272400f48eb938e007a048c091003d023e047801e8087010c00f40418082007a01ec03d003d00ce019801e910b25fc00f40938126007a01fc03f003d018e4428062801722140054883910a220a41dc88510751fae44287ea810f23ac04347cf91d61f3a3f4c8eb0fd11fce49187f28fa3248c3e847cd92461f323f3c9230fcd17764a185dc8f93250c3e44837928620da40bc943102d203e4a1880e8fcb250c3f248fb92b223ea27cc95909f123de4ac89189173256445c485392b2214a41ac959106920364ac880c918f2554463485192aa214241ec9551079204e4aa8812912f252c44b47ff92961ffa470c96512710f064b283c083ab25940ea40bf92ca02fa44ac96511c121ee4b2887a912725c444a480792e2201a400c971100120164498804904b224c412480991ee20223fbc8f70fed237647b88dc8f03256c3c048fb92ae1e02463c9530f0123164af8780917b25743c0474f92821d3a44cc93f0e9d225e49d874e912b24dc3a74831927a1d3a2eec8fb0bb920be47e85dc89f3))) (q (q (ReplayFast.packedGroup 6 0x914540813301de42e42898105065e205481283af0f8942e62c68f372172143c1fa85509f1b0e2c5358aed1f1a44c289bc2f320b544d6067850aa263294c1af82f3226214ec2859133819e422a898c35f05e6294c27d89ff13822b143ad8947128a308c63a8ca3062a07b406790790a161514553818101be202c3e19059880a444a7c6c35f1fe22b6c51b89ff13820bcc3ad81bf20b2251c4a68945129e254461188b118ea306c47a87dd19460c5465685cf196e033c0688489070a0e1c1c482451f1a419c87b813309ea205457e8e1d020944be1ae90b2a25b0fd4894512b819e143a894c5370a0d449e2ef867aa1e70f441fa90f3154d44962e98ae2a24714ec2855121856a09327c6c4fb146e27047f5848d0912143c7fd8f8ca23f12347f6511d8a6e142a4c5c5491315446e03b84950ad1446630a86190cca0fe288bcc4d062944562bf8a169ba31b842058dd118a9444e2788518a223134c21f510f881a1482886c8d90a45442e0528f28a213246c356510798ea22aa882c3670b0a1e2c2c186ab193d440e326876ea2030cec60550ff89ce146287ec659186d43ee558856d159543e60888541029927562a489d49a9304442a08d48960714f458150f7995a0d8c3f750f588d2184c232849b0972138a879c4d91ff543c62a19068a1df3814876d0bf0ac943ae8668562a1d31acc30950e78f8a429a872c61921c7260c34c50e18ba2189a86fc3050ea5437632585df0d8a185286dc7bd12bd3e461fa8f90a1b3136486bc17d0b9d43561818b44a1a70d7466350d1808e110a867d0bf0ad143360d68568a1970c0c864c5ef0ea5431e24485cea18b08e432450c384660cb2860cc7115a542fe0c380c301d142d685a875aa17b12c421f50bb830e143a7b5c03b006a3dac4ed50b99bee142c2b280cf030e030c0b8831501120d745868794a1630bcc85850b78c9e30da85ac94f11ea3d8a859c6bb0f2942c61b28e92a15f111450950ad83da0c5a656c2f306ca32b2855c81f11e142a60248444a14f0e7c1ce8afca14b1aac4b250a381ca0642850c54520d1427e24984e09ecb3f0c313495f92be3d9484ec38b1e3d425e2ef8c4ea11f1fbc84e505f8ae2415e2bf8aaa9ee72abc36b8ab0816f066c05b81589ecb415c1c5855512be0d9c1a38ef31eca259c4b088790b061614179886514d637c40f68363146e270482f87f50692215c8474f65956e29ac84a8aed0aaa0d9c1a38ef30b0a1e2c2c1869d212e219c4348b2f1162306c7b2828d0d4e1aac5748adb0bc2197c30a820503b61d4a7b2cab7146e27fc4e087ef1ee6294c7b28c830a862a9c023909b070e427657e84cf0812111284dc19f2133065c099503d8346165c57e4f658a16141c7b280cf07a22a9c023903c9ee7151c7b98f689ecb141c1e890691eca2b6c6eb8ae2a12f28dc4ff89c105e637c41b1831503da1fd406788571c0a142c2878ac50a8e150c1e88a53154e0344023906709e21014847905f069221f46ea88d90882171c28c505f833a417a84ac5850b062dc41b38ab71fe22b6c179890510fa28dc4ff89c1068e3bcc6f88363062a07b43f887f5019e203c42b850f07a20fd43ad8aa7128e2534458909301be419c0238443077a0eec4705093816642461a4908f857209da846c82902b1422e5b88314a113151c3b65087802a24da842c867116210fa841c01512852cb60678b2ca1031d6c4fb507f9ede037a83ec1cd051e09da83dc5210a3202ec0815079816213cc28e5077800a037a83ac4cf0b9d41ce0678e04a0e300940118001026141be088814aa0db111c509506b90d2306c098506987ea141a833cdf106c641960f68b14a0c713cc05b851ca0c30fbc283505f85e60d8c18a87d1016620ac0ac505d9846416e6b7850aa0b32dc41b150578afe257a82ac5d31a3530162d48c04a0a712c428c4c778b5231dc62a50518d8a1e3a827c403087d41361ee8442a097195461b504983ea4072823c5d70baa1f12822c599200940b62f0902ca08713ac27687c4a08302dc0824d5f8b32357a81fc8691836219c45880db008e0f7481ecc852077173422350398bbe3e3c2148b5ca06f077c1455035908e0922819c0dd01ae327c3f887c30fca084c818c04b049540be4e88adaa05b1aec30a50118a924042815c4e7158940a67cd8adaa04f15047b9502586060c144a04c6f822214fc6375023846e10ac7ff5021813e028c12742b7856e0af4124501f876e238280ecfe515f9406e60a887ca0330f4430c501787ba180a80ac53d1ec9404e1be8792a02319943b4500f8bc21862806c5491ec9402e29e8468a0131c6c38c82d31e51401e2f7827f0d294016273851ca0070bcc1b2900181ba0c527ffc017002601027dbc6170c26075c7db4ff78bbe1acc7fb4ffd8bc21afc30c4ffb808e111a7fcc5df1fef192c30a4ff58d762b6a7f9c6a109ae1c627edc1f70ba634dc3718fda9fe307dc5b88df09fdf24047f6c1f70c053fae0318e2791ce162a712c0df101e1ff26ffc7931c4a1e3a5a4c78f0d761e4c3c782ad1bee389c6ff818f00ee2d242b480c31dfd37fe1568df70a16143c2a1849d07f601dc1e28dfe9fd3176c57f4fe78d7618627f2c5810afa1fba1b1c2f306c513fe18b874909fe17fa660c1ed03e633027f1c4d91bc53f8627584ed0f853f7e1ae87910d3a334a7eec4f70f91) (ReplayFast.packedGroup 6 0x24ac6ed890f17c62d8c2fd8c5118861e2c1d891ab114a105428a91a8a35712340e5889d0f8a0f8427691a9861a225a8d0c03b2341469e3ba86d723461e8c34f91a58b8e1c628d1c69f1d6b25cc5f18ec888731b5c2e987750d3e10e43d1897512ee376c6c78eb50bf510e620684030dae163421c9151143624b46ed8c151b7a285c3ab8a2f233f14e429644398dae1dd434f919f0e3610e46288b2f12d20e9c3c5519f8076174c3ba869f125a24ac6ed8be316c617ec628878b052e0f6c0c1919f23431fbc8cd443980761b5c2e987750d3e1c6438d84d5087217ec59789690f16467c8cd818305261fba8cfc6d70d3e0aec15a8c4312161c6a8cec1ab0235466e257919983462bf28cbc2bb0645465627884050a3d464e118833904d9464606882f70629463e1b788651bb60c6c18980d901a21d2c17a85fd0bfe1aa435583d31629463602784649e1f1d44787518b87e244a28c4c015002e00fa8c3c5a718a9461627887c4a30714c42628984a303131c4c24d7d87ee35f2836c0a5013e41b28bfc3d1225545f606080e8a2f7036c8454b4196820c528bcc1d103f5359e0f58d66a2ef036c098517581ae1f228b9cc930ea541ae01280230f962e34835898ca2e3209446f516f8d3e1c7a8b6c69f0e3145ae24891098fea44228b4c759173a09328b3c15502a6037a8b2c44d07860fea8b1cafd22c3411c449515f879212fc216515d921e456e46c913c97772eec281515981ae411a8abcb2f1061455601a803913d6454e0fb824aa2a30294051871c97cf1b3c5f3514fa04207dc51143d987b210fa8a5c5e1229545364958718a29700bc0188fe6a29300ec01b851ea28f1fe48a2c7e10095450e58e8c9ea2830f7c3508feca16f177c85b513f93a22b1a89ec40d227318943a48518a26f43e488250c38606430a882c5850b06327a87cc36921ef1a9c3c5509785321e2a84ac9270dcd31ae2018c6aa11f14fc7e34fcd8d461c6a7c5c5db0426189a74ac50719b30f1424a83fa92bf159413bd0bf0a1d02de327909680ab257c1c5805514d63e2c5768367068e3bcc51b89c105e6336456d8e6903ee27a4574886710c221a44358b2f10f2306c47a896d0b0a1e2c882869d104e214413b80b714a509de2bf8ab71386151c285850701c60f445d08ae30dda179c3a98af70d2a079450040b78afe2adc4e08583146e1aac3f789ff037e0e1c1c48afd016e320c2a1859720ea2a9a05bc57f156e1aac2b883471de6142c28380cf07a204bc05b85ff0692175c13b4cd994d63e2c5768367068e3bcc74a886710d221ac61188b1183625b444485850f1615fc55b869d0f0628e44e18cd914a6151c285850701c6039c1f783f7128201dc2f282010c2a197c3dd4cd98afe2adc8788aa70b060d9c5358a3713fe27040238cd9190632dc1c3838905ae423a66cc57f156e43c4553850b019e336274ace951f1b15fc55b4e959d2a29ac7c58aed09f628dc4ff89c11f1a151c6418a530b36165c2c190f7070e2bf27c6c367226d3a563c187bb0e1e29ac7c58aed06ce0bcc18a80cf1f1a2a9c27d83630be20d1c7798a3713fe270489a85471906294c74a80d10b061fd4833891b09e2101428c88d717c61ab43c54f8d8a861f5a7c5c57f212901561c58a6b146e27fc4e0895f15de3e2c3db8ae906be0b7402a8f8d15b607dc4e888671846363c5f88889049e09241c28cb7075a3f3402282bb1502294c0d981bd0b9643e438f8ac50d421a8c3f7903c9f1b015453587b715d20b741af8f8d184622248794f8d86be37c40f582f3062a033c02a87b715d23e3455b8c9714a644e44458dd5227a1aec2f086150ec60e143328a811dc604442a0814aa27b2b1435d85e10c2a1864332864d07a22a9c6c68ae2a277103421f513994d60b74879c5c907593e367c68a6a80ab29ac3db8ae905ba0d7c02a8adb03ee2744433886118462cbc5f88c751112093c1248385196e0eb47e68045041a2a0452981b321f20ccc56280ef21e544c635086a3221f1f943f850f3a00a147455b87490a8e17fc726c3d10a0d015653587b715d20b741af90f3156e015443388611846363c63a8889070a32dc1d68fcd1502294c0d9898b1dc62a9c26c871d0daa43e456284e70a32100c2068f8f15c50156535835f1be207ac1798315019e43cc55b8c9714a61edc57482dd0d76178430a87610ec6199402a8ee3154e223c0a784d911ea393202aca39196e0eb47e68a530366053c4c58054a20f06fc06f50f394d61edc57482dd06be43cc4308c2318ea22241c28cb7075a3f345408a530366151c4c5876f1dc62a9c326814d15c603bc088910f158943ce53587b715d20d7c1798315019e3e3286dc4d9081a1464817d107087d3e3616e850f0a16151c5298cb7111637548794f8b871629ac576875b128e308c817838b15de2bb47c5875b128e308c4af90db1f1a328a85cc4d7091e1c6280cc1eb20313e360f586c5068e42cc70d85e10c321854393866115ee0fe27c5c38b14d62bb4577895f21b60d7c7f88adb0eb6251c4a6894f12a2308c6c78c1b0fba3e342c690b914a63e2c7e48f689f1716341af82f318460c540678ca303d61b1451c89c31e6e158c2b2850f0f2a12540c48077054228e44e185e1163e1c9c7c550b986be0bcc5358315019e328c0f689ff13820d1c09281bf196e03441a283850712)) (q (ReplayFast.packedGroup 6 0x363c7ef801f0e360b5416d92529f8337dc4d1923d128e308c008800f001a1e444a9830113360bbc06d8fc0a4ab0b5415f871ca47714fc29747918022003c006879124aa49123c8c011001e0034018802d24760e444e18791071a26244c0838f0022003c0068fdf003e134457e87af0daa48f44a68d8f128e308c3a88031004200bc936871b0d3a18644d7926f8d463f92936c011001e00347ef801f05de26244c0802105b60e9c8008f28a4ab0e444e187910f5e1b54008800f001a48f44a788f5129a363c7ef801f0e3a0eac92a85cea4d31b742ce87a28f23484493087910d3a49a43c7526b86960a2a934d269063a003c00687510f4a1a541a5830aa4d31e5493047918022003c00687910b0249123c8c011001e00347ef801f247a25346c789510fba1e4416d871f06d6499e2e683ac8f230044007800d24c637dc48c89a30b621e4427389a6a4cb0b5415f871aa4c70044007800d0ada49123c8c011001e00343c88943247a251463a858d1fbe007c4c48981004216dc2da85b10136269c158851d0a32040479491c509622bf46fb8fe513454986008800f001a492a92fc70b013549761b38ea2a4b714ec705525986ba0c5292bc0d7062949562c687af0daa0044007800d0f22250c7ef801f0ada15fc2e389191296471434e8795070a2d1c49152538022003c0068fdf003e1e444a18981004216340d187af2216494636a91c4a3f31fbc0d08afc9fbf3f7c4e191ff1fbe47e2927c1f906d60c4a926c95307160c044914fdf9fbe0044007800d0f66492e923894aa4930a1c34a52478022003c006857f248b37dc4aa4fdf9fbe385c3d489c29fbf0044007800d0dde3f7a921cfe1112617dc28152418a020c5a91fc6ed209548f6008800f001a1e443ad8942a477143c4aa5239884626ca91bc1f719c948d60d68356a467479c3d541a780d600b401581a69c2f0044007800d1c2d48c607781b3028948be80289a6a45b1bf437d809aa45722cc447522780d600b4015814f0296043c0e1520983ee26244c08021228248645b251ef8baa175c3e1503f83ee40fc18b505580da00ac017826d04e20b0c1754791801a003c008920912961e443d88fdf9386385e1c58923060247fa3c8d1ef0f221da4008800d001e150449e876b23d2268c3a88e17135e14f406d92091296267c9138fdf13260ce44cb922b003e415436a87a9242148ae3c8876b23de47a44d187511c2e26bc3b4853d002200340078541127a036c904894b244e3f7c4c98339132e383c908c3911385415617784d90f1e1e4c34e835d0e320c5443589349fbf267c1778bbb83ee2eea3c8c00d001e0044904894b23de47a43a8806f005e1e449084bbb87ba2d9418b87491775345e008800f001a194c336893b1bae24da3c8d1ef23d2268c006800f002248244a582ef0f2226dc82a835d1a2d1e463c8899f23de47a44d183dd001a003c008920912963f7c32d893b0ba6488449e80db244e48a67a785faa44f0bbc484886b244b303c18a52218a8247d619e876c9fbf1e444cf91ef23d2268c006800f002248244a582ef126e07dc16e91f512122404435892b1fbe0c4a8fac3dd1e9e3fb23c8c00d001e0044904894b23de0bbc29e86650ce21964335876d135e24dc49d801f03ee48844848d370d3a1e441ae91f50626265c433821917e2488e16e8248a44347bc8f489a305de213c435831701b6263c19d899705ba487e10c8248a38f1a7c8e3521d9926025c217506f805a00ac8375209a3de47a4904521b8e92140a90cc5d50bae2c5282ac65f20aa26ba6b4c2191ad1485e31f92158c8a1c0c11d521389ce036c6768cfaa3eb01b403591f4834f053c0a581a7038548464d786bb2231483e382809aa41b18ac07b8fc2a4171a7c00f52098afe268a8f7cdf713460034007801123de481e2bf894aa0ab0044007800d0ca619b4335893b126e41544cf520587be480e1eb8b14a4031c1c04d51fb8ada24628f7d1ef138647ec8ffc391132d47f60e181a523ce15928fdd1ef23f3270c180838b133547de2608568a3df01b403587b10f2647bc8fac30106f947be3d8879306ba1e3c34e89a71bee268c273806b0022003c006899723e61eac77391e723ea24f407c81bf19f647bc46f51f585de1d44016802b0022003c0068147028a1d9c2a4833d1c2e267c49b89af03ee0f741898bb50c0547ce3d891f18b1a1eaa8f7c82523db036c09751eb8e0e1ea28f4c5391c15479e0d481c2a3cb1afc35e8076a3c708642ec832301fe1f228f0c51f1b4f369c3154b97972e11128efc21901f210340238cb511b6237c5f88825049a0eac09951dd8cd611a28edc41108262bfa8eccb490f261e3c1bc837b093a01da8e7c2a9239d475e0b38568a3ab163428c51d3878610d28e8c5971e49473e0c48382a39b03e452951cb86aa0a841ad51c985e2471e1b78dfca38b1c648e1cba70eb147061b781f7236146fe2e891bd9c9a17ea8ddc753018a0c1c02151b999ea46de480892aa36b0dcc0dd83aca367465c1c787f8a363376c43291af8bfa46b63a58312890b12141f05157a2ae17ea8d5c5d705ea225a589c1f1162546a6106832c98e7179c63951a786ea1aac3c551a38bae0bd447044398eea1a7c2e986d708721894486890f17c624b43c583a70e3510e636b877523461e8c2e9869f007610e425791a7125a) (q (ReplayFast.packedGroup 6 0x3fec49b52b9a29626bc008800f001a1dbc29684030c62312c49d52b798d2252a95ac39325670e543fd52b189de4abe2c7851c8273265c3c88139065d41be4cb854120dd4ab68a589af0ba6265c3c8832f065a03bc088820d134e139c20691e0a4bf003c92f928ea327196c8c952ab932e1e4419752a989ce147a953c563254b132434952a19616026a94fc6ff0c914a5611e82cb25294a763d787270f5547b60df91eca523242c38e528f859608f2944c2dd06de38f293dc75f129a363c67a524b85161a6a919c20d066948c62788afea44f0bdc470521b847a0cd2908c1110689480641f8220a3ff074c0e58312a2970044006800f248e452c4a54fe78bc23f9a17ec2fd09da23826d7c3dd2436326a38bc7170759265e4cb8daf24213b9e7d88fe48c8f1b5432346438bce190a705c4d90e3936be0068011001e47fc4918daf1c16492c4c78791005a00ac7738147028a1d9490087a90f560d541a984c9035a4a42900c00d0022003c8ff89231b5e382c016924b131e00ac7738145028e1d94036806b070647ee3d487ab099248043c881ad24f53b9e6d7800d23f6269c036806b1dce4a2491387aa9c171e44036806b0386069494792329b5f0034008800f1b5e382c0068011001e250c91892a123f6269c273800d0022003c8ff89231286265c3ad894512a21f746d79231071e253c47a8c75128e308c925898f05e21e444c4898100d600b4015802101de051c0d981c3034a38741aa8afd06ba4a747f25231871a265a6d7c99723f6269c008800f001a250c3ad894f11ea251463a924b131e37dc4d18daf04820d04918838d132e0bc43ad894718463ec41c789891302008480e523189ce00b401585971c3a48c48024fb186d63ec26d7c997071a264c8fd8df70a96265c17889a70022003c00689430eb6268c2738945071e31d48ff89891302008495080ff253e14642018daf1276476c20987d30022003c00689430eb6251c27385db11c2481c3cc87830ada23126d7c03100560044007806f001a1974231857f0ada252c48c8daf0b6e16d492f809b254708bc3234daf8f5e36bc38484e2a53f1d6c4a887dd128e308c4c48981253d4a864cb82f123f6269c3ad8947184625144a887dd18ea26244c09005253f40f44c480210b923f941b5929d99660c4a749c36d1d2547fe1c289969c17382c4aa51fb932e47ec1c2899aa3f70044007800d2496263c8ff925b13464a740b691faa53b47fc4cb879100da01ac1aa835d07060e444e185bb0f56492c4c791ff021e496c4d1899705e20044007800d253e15044a1875b128e308c18a80d7062640044a887dd129a363c29f899f032616ec3d787b303621b5437f801f036624ec26c83ad1bc6495494e529fa496263c8ff810f00d600ac016814723ce14ba907c53b0a1947fe90791ff13854a6632b8640a51f0d54913c7b10705483e0068011001e483c2d885b9013601ac79189970f220e14947520fa44e0d749075297a21e012293fc83703f5489e4cb92972496263c17889810022003c010800d071a0e3c93f87ab0f5e250c3d986d524be007c49d8757128e25346118d8f06260c5494c92271c160d044d182412002035c94e871b0e3a0a64885529d8eae253c47a894d167a26244c0802107560b6c794901d1d86173c94dc4af0c494a663ab894d1162363c4c48981004214fc29d899f1346136438e850105b610fc205901ca52f01ac0368383241d497e384925ea41f265c3c88011001e00341c2892306a6483c3d75295858e1a52949c2870d354a46164809aa51f49e4491506583e64192800c36d20014a362d484090a314a2e67f8c98a41f0b249075289932e144c3c88011001e003409181ab070a0d5449152878daa16343d352858ba624ea941c65b0edd49e6143835aa49700340078011132e0e1449183911386492c4a182f10f2237dc4d1927922f615b44ab835d123216c41a985630d1e1eba93ec58f19f5492e006800f002249f492552818b2e41d293ec00d0022003c93e895724ff265c3c8806b0022003c00683850722248c4e187b10f521eac2d885b90b763c8c04d82c906b549f6008800f001a49e4922527b86b61a0c3c75279932e03e40df82f11312008406d84e7025e207440d8c23162231d418a9197200a147c2be858106d6468281fc0db207d21b6098886d064549de10c840d1d19445e88b878aa4eb08ec324527391361f8402580db07c1447e354911ea1ef0dd487b511187b64442938c75b19fe147a936c87706454986080851ca4a733fc67d523d8a6a14dc21751378ef244da7efc35d1d453f0610c8bf797ee1d6270bc58d0f5d1e467e0898f1bee268c91e894518ea0034008800f0f22254c70b89c324a648bc93686d5247a251c611800d0022003c3c889530602266c6fb89a3200625346c792611fbe007c4c0806d00d600841be87950d3a1c6438d82d505b649c2936d23d128e308c0068011001e1e444a98301133637dc4d190031f82263c930806d00d60df4663923d129a363c4a38c23001a0044007879112a60c044cd8fdf003e2604010926d066e24dc16e83630e3e0e1c938c389221549b6035802d005605148f387aea45f03bc088922ea4a7385c4e1923d128e308c0068011001e1e444a98301133637dc4d1900324c201b4035858d06fa1e5434e8e61001e0034008923d129a) (ReplayFast.packedGroup 6 0x44007800d126e00bc018802b005a1b5c4db8d1713760cec8f4893d134606fc06d8d1b103a23bc8378c85127e14f42978e9923b9345e8a589af0022003c006893703ee174c01787550eae48dc1a28947129a496c4808bb918462fc44d18ba11a2e2ece68d848f07ae404c04d8e2a933f252c035c7570eea2eca016d22d00d6479c8a589af0022003c00689370ba600bc4cb802d0056486c0fb833b0222496c0a38943134614fc3ab899f128e24045b2522d932e003c30e802f0f2248b404c823d066a044490d522d8c3a00bc90d8997002204447e385350a7e10ba90dc00f001a00444cb914b135e24dc2e98791127a0d148f489a301b6346c40e890d20de48cc3134d1ba29626bc0fb8901184634dc5d0831b062e0a6c1b6922e9337491c4cd89970022003c00689370c3a1e442d8921b0f561ebc36a922d24be007c19a8111127a498c68d835d06a60b249505263a29626bc008800f001a222c4468c151b1e1d7c67a89bb0d3e1ec44a5499ba48e0044007800d133624da68dc011001e003449b8cb705ba26dc90d922d0f5d266e4cd914b135e274461189470ebe26ec008800d001e0bcc2e9835f23d2268c68d893f0a7a219c59e92630716270a931d14b135e174c2d8852d0806398431252478022003c0069263123147ee02391faa4730d7c1798dfca45f452c4d789890042123c1eb809b193d486e4cb8791001e025408c921aa40f046419a505586ee036418d4c718b5231525ddc439003d264e2779206931f07dc5dd874b16c9069e26682cf0e7504e61e985d50bfd026e4c0802105ee01be17a87c280db163c83c402f80da00bc4cf406d8022003c006806d1286069c04d9055126e1d7c4a68d8f128a31d46fb89a3132e1e444c789c31326269c27381390022003c006801f006200ac0378c7093270044007800d003e00c4015806f132631c623184cd1bc6138c36a84bb0f5d264e8a589af132e1e44008800f001a100c211893b065a083470c498f8022003c006806d1286069c04d801f20aa24dc8a589af0ebe25346c78b3d1326100c4c78c4b2472255a4c9c0310056118c2668de30daa1b5c63889b2931f37dc4d184e70022003c006806d12861d7c4a28c75132e1e4409c409b8022003c006809b12ae0044007800d00da250c6fb89a3132e1e443af832f129e306c837402f834e0044007800d00da250c6fb89a3229626bc4cb802b005e0f743af894712022ee46118d17132609b4118893b0ba6326c5b281f103f2450c06d92ad131d026e007800d002200bc0d3806d128637dc4d189970056139c3ad8947128a24045dc8c2318ea026c4cf8d17132609b4118893b081a491a04dcdf713460044007800d00da250c3ad894518ea139c0d389970f22026c09cc40318f6147a04dc5131346265c018802d0056118c23284dd0a9e04e40a280ef021a48bc822809b0b1a270c37e87aea48f452c4d789970f22147c70c80ef18894826106826ca40f168c28e506f932e0044007800d01de04448f6893c834f0044007800d00da250c3af894d11622fc44a38c23177224048a589af1bee268c0d389b720de264c3378657133e24ec1ee85d30bf62d9414c81f12286035c06d80dd092226244c080210fde327c3f187c3009247ee2038442a287308c5dc898913020084281874d1fc212448008c9ea0df452c4d78989130200440078021001a07dc68b893f0caa24ec69b8ba107be0f5c71582f705ea1f0c3e4901306360dac1b687f0a027452c4d783d707be07dc4c489810042036c9399033052a093a715d14b135e07dc4c4898100420c5c7d880db2065345e8a589af03ee26244c0802107ba2d947f687490e96175c2ea84910a0640047d89142834f0044007800d00da250c3af894d17e2452c4d789970f22069c49b81f705ba46a412441a78022003c006806d12861d7c4a28c75129a2cf46fb89a3132e1e440d3893b25560cb48a589af0ba6265c006820d045a189c62186d513861ebc2c681af245e026c2dc8eee834f265c3c88e2a80db003c00680111bee268c0d389c3240e01b403587b120261ec48fd41a7801e003400889971bee268c3c892471296069c3b68d17127a0cbc0df80db229626bc3c88011001e0034077812f103a206c4808c75208a255c29e899f0ea60f742e892289a2f00340078011248e252c0d3876b0eda452c4d78df7134626244c0802d0056008483785490272269c4cf81450b320f7407790450afa160446b88db11b224046c788f11a2e1e3c00f869d09b2334c38c85cf05b60b5436e81b90ff5069e006800f0022491c4a5914b135e37dc4d1802d00561edc00f92b9134e139c95d898f034e152409c8761133e051482a83dd01de24dc82288d712022ee47f685030d46035c0c09208a5774ae44d38df71346036c0df92bb025e45c482252bb932e1e4463d52b98022003c00689971bee268c3c8906f127a036c0df92b911e2207c95d52b980220034007906f127a06fc6fb89a301b6491c4a587b7003e452c4d7803100564ae42e784cd09b224fc29e846908c219c432c8403126e24ec0fb8c4b0dae243459e8c2312ee0c5c95ec7470f454ae63c88997001a003c0089247129637dc4d1875320de24f40df80db0f6e16342e392b910424aee63d812ea5730044006800f20de24f400f914b135e22c459e92b90a7a1d844cf905507ba))))) (q (q (q (ReplayFast.packedGroup 6 0x1a626dcc78300ce01940348b55145a13642bf8a190a1e141c07485471dc21efc69e91c498330034021803d11fa446c34e925b127241bc6dc8c190a86250c784801f0eae251c480922f0a1e118c6fc872f0f253c26006925b1272010c6dc906f1832150c4a1911b0d3a00f48cc8757128e240491784630936497a60cc00d0082010c3a88db90c8a24ec837925b127224fc78487931fd6250c8a585470f6e1ec44ab893d003e250420684d9037e16646258c190b9d3fae0068f090f26446c92d804100861d446dc8645127624e434e8091007a1d5c4a3890116c607ac7f580711a6e24dc135873105d53fae006911b11fa2c32784c00d2236496c922850f11fa3faa6dcd06f24b6446c6dc85430a8e1d8492292630f2536e6006906f223623f46dc87931e1211642878feb831e2c32784cdb90f26496c88d869d11fa3fac78452638a1e49460c780e8a48b12741fd4feb8d9637e41fd850e9e13003449f89430ea20104021801f0ce6136492886489b7300344a1925b22361a743a88041007e010c3968757003e25346c78f0912ae2dd449f867309b236e43244f09801a41bc4a1925b1272446c396801f248a1d5c4a887dd128e240434e878309f61d4447588850a263c2477b85550f4a280449d86730ba62d8c2a284590bf624f428781bf196612347f5817501d141be006911b11fa2c34006911b0a0e127492d83fb07a2142c49c869d008600f40c7879324be119c9318b2f129a1d5c8378942a4c717ec7f685d3126e197449d525f801a446c049872f09c5496e35d911aa48b003401f80430a6a255c88d869d11fa17c492284ef123215942b18497161a061c287850b07f62ea49175245801a17c488d88fd248a2c3436083fb0a1e141c006803f008614d43aa80e70aa149363bd85a30f45491e2a280e8a48b0034021911b0d3a1d4402092450a0e0f443ad8947120217ec7f685d3126e24ec32e8644a48b003447e911b161a05d4360803f008614d44ab870f0d3a0bbc01e8093006623ac44285450eae24f42718947129a25144a789011846363c63a8c1b245e143c23180cf030e26cc4c483170aca07dc0fc8919126e163c958865d0a3203cc49d841123b61f0c36d8ff3193d48be00687510082010c1e884590bf619149425199801a17c4387911b0082024401e88fd0f260d741568b0d164208248f9818f124646642878ff108b209ac49b51e98a8a051a8a5c00d23d1446e3c7911b20df1ec4837511b801a02443ca921b22361d4404989432296143c34c922d892a120290dc2a124d547ce15382eaa333142c8a5cb712435446e006808f0f2a452c3c791990ea200fc02188fd23e61ec45d287a5128628043ab89471846486c287850b245a00341bc834d06f6446a916c00d05de250c3ab894718460d7418981eb12a21f74020803d0616386c6cf922d127a15441a281bf08b20eb4167826aa45b1d442a2833707f619ec30a521b86ba0bbc6b751f3801a023c04987bd0b8a47a629c8f06a3332244837d06f1281452e2b28b47228706240b8506f87224932809c29f051537de0068df69d330bc45ea4e7b894e4662715c5e7253d37de36a86d7140224ea589c3df07ae2c4a68dc7951cf6143a68bcb7d082211b44044bb38ba626bc4d189c317652efe28f84af0a39268e5b1896513452ece7e18afd04920a543f749c3842e0adc31349b381ee14740cc812e935f07d44d1c1ef1629265e273850303ee26241eb831706361d2c17b81830bfa1f2414d87f0931f0034020803f05de0bc419a8952931307c417a83168f2303e4097401181b6004204dc5e70e064922017c78b0e8617f2015d1a706ea387a006c791001a2cac4d9402183560472008c3dd177e263a007c581193d0036017914b135e265c008800f001a00ac1208339066e250c49e8757128e253c5dc8c23183637dc4d180db1376026c18b800d0022003c4cb802f00560ce44a18337127a37dc4d1914b135e09043ab89471772253c60d8c2301b626ec04d90011202174c0f88021228617ea010d14b135e262401083df07ba1fbc3f181bb809a317204dc0db229626bc4c480210e9a140c1ef83dd07ae026c3f08c9f009a06ec09a49bb86d607e418d49a7881a266e277858f0a3126062d9852e806310bc29a402d841a03bc19a402b805a269c008800f001a24dc8a589af006200ac68b84fb09ce26ec68d89430eae251c4a68945129e24044588c7511ea2ecc49e854f037e266c49f89810a3239242e7498180220034007914b135e24dc01689a71a2e346c4a18757129a22c44dd894712022ecc49e899b127e13ec2a7861d006200ac2c685990b1e270c4c0840308c2119433a87330e521e9a68dc02d134e345c2738011001e003449b802f132e0cec49e80db037e346c40e88d711de321449f8e2b0afe16644a591f3138538ae0178031005614642e78403099a11843b384629a2f0034008800f248926ee01789970022003c006884717e225343af89bb067624f406d8d1a9767452c4d78011001e003449b85d3005e265c19d89430eae48dc0fb894717422d946118bb2936f0b5c0fa8248930300b44d384e7229626bc008800f001a24dc2e98757129a2cf44a28c7516fa251c480894f13122604010851f1c3203dc07982171f862bf41eb88091172121e2fd848708d9266e20683dd21a100b64cd89c3132e) (ReplayFast.packedGroup 6 0x100c3a484f309e21b74230841707a222942ff81ef0f8918e66968d7b046e1d5c4a28c751762251c611890101de28a432a8a2d0cba28242cc8a25138a02b405480a7013a261c7b28a05028e033c31c8a0d020203fc87683d12226118420185190e8a1e8c36f86dd15fa26243e250ed819e43b231cc0a70152051c067865d141202b431c846107a243b60fb92ea9ecb03bc5148599144a02b405380f901ee03cc50686391eca118231cc639083a2e6419a4f658caa28b432e8a0907a23d943d187431a693d964e2809d130e1b7c36e8afd208e34d211bcd2d1af616645128a29138a02b405580a7013a261c034846708d2100c1e183d107fe1d6c4a3894512022ec463a85190a421d143a484f309e203bc3d186d5057e067c11b8a051e4a28345cc8335046228242fd85ff0d3a07bc39d87c5145a1b7457e42378152029c0a380e316a208dc6da4d7b9a5a28a405680a70c9e2e242338a19080630a427385990a3134b64e280ad014e02744c385990eae251c4a6894517722cf45d88c751a5a35ec50a90ed1432139c8028519080610442098d7908ce0f4433486610a06282451690790dae1e8c3a1819f1ec935ee63a89c5015a02ac04e8987081a326429091390e9213cc27886d50dae1b843158a2d033e1acc7e18d7b0e7543b630e85131b4a19841fa8a2d1af21b5c89c4d2d8b3228943ab894518ea253459e8947184624042898799011a02242e285d30c3a02a4053809d130e1d548768a0525e24be428580cf1a5a03bc0a6898925ee104420684131af228541e88da50bfe07dc504833725ca2cfc5064d2d8eae251463a89471202174c05680ab0a42397c6bc86d50dae0f446968a2ca5f3174c72685ff0ba618743cc851303e207dc50492f7081a28546d2866f0f794bde63a89c5013a261c28c85210c5644e427984f1057a1b843e4819f0ff943b65128757128a31d43cc8513011202342e292f10a1639340928757128e24042e9808b011202342ff92f321da288297ac4db0b9d4bce3ab894518ea251c2e989c5013a261c3bd84ef132636b44708519057e03dc07981cf23b54bc60458089011a286427385191af20e042b692ef8ac62882976c22b04d54bae2ff874b062d4ba621a83cb25cf0f2434952e58eb238644a6840d167a2854621866f14594b8e35e83ed0d26131c1e752ab8ca24aaa970c66d25bf0ce43b549f98e9a27e2818c94516221d1c19180ff01f2067c3a1894d167a2fc4313840d057e476c3fc81ef0fc240c296ec2890d314b6e3e98926a5b316643d185190962105a96bc3070612254a96ac7070f5d48365b38c752272146429086e10e9213c4279920ca2732d9c63a9138a5a70a64187806311c224742fa86aca5a30bdc58a52cf82d61592966c5390a0d3f7627a8fdc9e7f157c0ce81791e7d4b2e3c9878f06f61b32964cddb10ca46b42ff52c78cae4b161178640a5871aa466652c1883a191295fca0d002a004c00b8952a577374c5c581af02354ae654992ad870a29fa955c6570da54a8601480270c0508de320863f083a08dc021528585fa0bec3e4526b8bea46b28fbd1f70ac9498e5028015002e004c49e51e5841a199c512865b145219c450a866d145a479492d525f8efe238292dc7610f5148be0f090c8a3cb1a742e986d50c4e243c4968cd4a3b302ac053826b0ece099a8eac2db0ff500ae0fc802a84ef0f443ad894f11ea306c4a28c75129a2cf45f889471202144c0df812509f61d544e2809d011602244c3808d0a1e141c0678551025e04d421b80f701e609dc51084ef0b1e146470e9113091a15cc1f0889b1142228c3f584171766013213bc3d10a0e143c0df875b129e306c067812f01e6144c3aa81250aa210dc4a28c75128e308c27d89c5130e09dc2c6848d22260f8444d89890f85444e1d8911284ef15940928276a3770f4427d912b07621d7c4a78c1b037e27144c3812f026a03cc21d848d07c2226c45087c30fd607bc026519987a2143c0678135225210ec50a511b8d3a1c4c770c79506ba0eb2718c75f129e306c4a38c23048210dc6fc8a050a7e0cdc50e8ee1141907762f880ab014e019c88d91991452174c3ab8e19128e25341068901167a09ac31281eb0412256c36a8b6303ba38c28ccc7550eb2251463a85e70dfe30dc6208a1d0686151450c87af09ce475288dc403223628a42f391898dfe18fa88dc0a7015a100c23183d10be202ac03485d30eae251c4a6895112022cf43ee85fb0bfe1a740f5826b19ee083451686270daa1c4c57b83ff0f2a15141ae8cb71409003600691d8a0df00348c44be7801a2f9a811c00d23c93ffe00691ba9bff00346ff4feb801a408a795c00d1ffd3c6e0068f1a9e2b003478a4f13801a3caa048c00d01213bde0068ef69e130034789408f801a023a01fc00d007d367e0068d9e812700340494041801a0102783c00d1e0d010e0068042940300345004c59801a316271bc00d1c6d3a7e0068e9e8d9b00343664b5f801a2d7a592c00d164901de0068076963f003458f4b0d801a2c32590c00d16413b863ad8945071e31d44a68b3d05e2139c4e2809d0cba28a42e98b7d11260e341c28afd0ada23ea6fcc09d130e36e606d81bf137604d47f287e300990d361e483c3003602240468751083a10a450a85bf0ad237241a683511b7228d43c987a50d3536e63a88db90d3a)) (q (ReplayFast.packedGroup 6 0x2822657c065187228540678a1901da0f742a08caf0a0530e62a4854301d918c62f380690c62286428383c70bc20fec5128d31145a142c06783d11872174405680a714524c1c51c92fb25fe25d46ed8865121e4bac62581f71b414c1e3d88a350d3e0dbc2fd8909165e21ac4b48315260b1d1c5834da188063682698c6311432141c1e38c390f6a28e43db850b1a624c0e2f788fc9a63019c03280c3070634c2318cc390c6228b46bcc7b7046d18c62f08a25187235e43188a151a5217442bf92fd146a1b5c3d88a388c6301a427d85e12602289461c863114721ec411b4631a5f618c459e897725fd4c061e383fe8c6302b4053846908c218c42018c4b14514bfe6e687a30efa46fc50852fb81160224046858d0b322874296852f0b260f2c51085650bde031c47e4d798bc2289427d8c390116022404680690d3e28d43d885e70bde17b451c8a2911fa0ffc6e68d7918962cf44bb838b142246fc2c68593166628828dfc5ef0bda23f43a8808b011202343d1877b144205bc6e785689af3100c6bc8a1d0a62045c6da516182de15a2735c23f04d530e62f0876900d2289497d8a350f261e3c1ae869d0bda30e450c85070a1646fc1fd80cf121219c44358d09141130e6512876922c228b497d8a350f1e1a747358a391b9a01a42f38a290bda174405680a709f60ffc97e8a150ce2118450484031a6e30e462552fd89b20f7438c91b70bf54bee7358a3922c228b451284391a5145863b480690cd64bdc2838a1918d208da735ce6b1c1e28b26b0c0ad01563582735c5e1144a39ac51a876900d2458450486710afe286428392f7878e0fea8b0c69f0ba207dc2fe8909165e21ac4b4836f160a1d1c1894faf8a162dca745c5e1144939ae3c7867f0f5134b61e3924496e715fc50c48cb943208de2bf8a3483df1d54289831d046e0d040f78a390bba0dbc51a8b73145a0db41b5835d071e1e5434e8759129a363c4e2898724ca205688583a70e3d17763ac89451622251c61182f1015602a40538e99062a07ac067826b1d16051a28bc36f211508de05480a70112191a107c0ab014e08c419b826e83df07bc50a875f129e2374107859920b1083e465823701de34b451485170ca228243af8945129a22c45f883910c9628b40f78a15138a02a4053809d130e177406780b1028e281407b80470b3236c440a88410f92083c06c80db0ff23ebc50c82d90a22327c1e884d51ff520560f78a151a5a28a446585170c9628b411b80ef0ca228243af89450bba16646d880a70152033c0a38a05008e03dc058894d17e2271404e87fd041e20522eec75f128a166446582371a5a28a428b865114121d7c4a38c230be227144c38e6b215a1f242ee84f30172224c18a877506ba42cc51a4e6b83de28546968a291196145c3258a2d1b6208dc3288a090ebe251c6118e6b215a2052107c2d3041e0932856c2f5215939ae4e2809d01fa0e4c3fe4815938a261c3e2881503de28546968a291196145c3258a2d1b620e443288a09046e271404e875f129a2fc473580f7008e1ff416982bb049939ae0cf81029b6331d45d8928d0dba35ee3a287a28a2f08dc8b0851709e213cc3a687491a5a28a44658a250eae25145d8859903de251c4808d7b142a2ee44a688b11cd6286497b87a3057e067c61192fb09521b7421f8a2d07a2195c2848a09019e36c297dc9c5013a261c57e87c503e217fc1e8898925f3033c28451619a5a28a45128757128a2ec42cc81ef128e24046bd8a15046e2ee463a8e6b14324bdc3d182bf0daa067c61189c5013a261c946851915fa1ff4201840522c228343248231234628243e481f701620bdc18b5161938a261c07f831f22c139ae07783dd11a935ee6968d28919734b451485e703de28546968a29046e1d6c4a28bb118ea25344588bf1128e2ee44808513011a35ec51285991cd6286497b87a30daa18fc465842ca5ef28940458089011a01a43a1877b0eea1df45108a351422141c1e883fb0bf60f1434e85690d324b961a787949cd703bc4e280a9014e02744c384e707ba14642818403080a033c0c09079028e281407c8127141a111c2448645041a08c450489af049535ee0f78a151a5a28a411b875b128a2ec463a89c5013a261c6bd8a350eea16643d1819f0daa0afc735869d1d46060c9728a1909ce161c94692f195fa0dc43f752e5a0c2144c04692e49cd71664289808d1cd6184c1f792e5885a18fa735ca1909ce367673585189af71aec11b80ef0eb6251c6118bb90c2618541e881eb11aa286428580cf19d20c6a46ac0a9014e139c28180cf01b6367211bc2371af62862323c14f029a030409146398d3a1cea11bc6391a5a28a42cc8c290a3a14843a484030eb6251446a8b110daa191c10689f9141a08c431f8a090bbe08da876cc57145918e631c8d7b0a0e28627b2c6bb146935ee3ab894518ea411231cc6390b32340231cc5991a5a28a43ab894f183618e42738a1907de183432885df03de285446a86d50d2a142c50480cf1af6281402381309af71e64071805511fa0a24508463983de01a451285990eae23544a389450daa240463a851d200a1d2450c850707a20fec6938af6846f1d5c4a389010a0e28941e88d3483df34b451489c5015a029c4c384371af628942cc82370cba19543ab8a09145a251c4a2890118ea18e4290851d11aa) (ReplayFast.packedGroup 6 0x346c58b8a350a1e141c2f785ed11fa038c5028631146202343ab894f11ea030450a8551247a163478e8cf719c228b20ddc0890116023468d8a21162e28d42f0850f144a141c2f785ed11fa038c50286311462033c2f38a290eae251c6118989129e306c4a28c75129a2cf406080af138a02744c38d63247a28742a884ef1366163c21b851923b610443e187e1037633dc94586e3147106ee2f0863114621d5c4a78c1b0cea09040dd4d639a36178458b8a350bce18c4044808d1e3a16fc67b91290ce5346e58b8a350a1e17bc2f688fd0c6228c43ab89471846030c3a885690d0a1a4468d82f306b62842653c0ad014e0fd42314c3982de0d6258bc63114622ea40348c390afe28642838b170bc24bdc51283c707a2329c2e885ff0bf61a7c51685e70bde23f4060852f1b4a07dc6b14ca79f5e30e62f08b170c6228c4045808900ce023451285e70bde17b451488fd0eae02bc4a38c230412329c9778a190b0e30e450e9033140a036c2ba8a2116662844179920386ce0c52819c53f021600c261cc63114621d5c4a38be30056308c5dc920301b618c45188757128e2ee46118be30056480c06e84e7129a2fc44e2809d130e4b4c1ee83d7162630e48198a08a5a7037448085d1013a261c2fd85ff0f0a1a7c969520389ce271404e89871312140c2c4858724054bbe046808b0112019c2f78209194e18c45188a250bce28a43ab894717c600ac4a68b3d184617b447e80af162e143c06780c3018226242b28a21247a28742bc92eea47b17b42f3923ca5df1ddc3a885d109de23841788a0d25de48cc31552ef938a02744c38411237d4a2e2e889c5013a261c3128627080614d450e840d09de16842088a15136619bc7e18a08994f28943188a310bce28a43ab894d167a251c48085d1015a02ac053806907a24bdc2fd85ff08b21a7434f81f7145a2824653873a987318c45188757129a2cf44a389010ba202b405580a7181233945b28a2d0d3a2854337846319e61cea1bbcc2306ee060418d4805938a02744c387f1193e1f2442882f504f2201258bc5e70c6228c458b8a390eea1784512858d0f0602b40558a2908721d5c5168947128a24045f18bb10f46315436a8d530eea1d442e889c5013a261c34e86870f1617ec2fe835d03060a5c24683531efe284258bcb170f06179c9458c39142a4c3c3188a31144a1a742c685d10eae251c4a2890117c631d42fd930b25de2872987c0ad014e178c330860908c611a42928f02a517019c03485e10da535e6945875698731784318843700d24bdc2bf85ef0bda286447e930b16a3141c28780e30aa12c5e58b8d790b1a4c2c2bf8a190a0e143c3188a31143a1d5c4a28c75128e308c06784370aa2038c5a88a2919321d346df4b179af22c5c5168c390c6228c450a86610caa19bc5128a2914124c2c2bf8a1d1432141c2a28a050eae251c48081f704ee2e82986c8c109b52c5e58b8da18a0e2dca58bcda1261618c42a585510a1e038c58b530b8116022404685b11d1715c45104da19d1618c45188da1143a16342e8869f0eae251c4a2890117c631d42fd92efa226123421b8631146202744c3857f0b0a0f84450802b00c536868948b729af30f1c1e886311462174403485e1144a0fec6bc8a2d187219bc5048d358eae251c4808d349af318c451883d10ba21a7c657cba90bf530e605680ab0e761e943a046318c623a2a5b5c58d0b1e4bba318c6310ea2174403485f1187228b42f38a291af214e42a18caf143a2854067840d0bde17b447e80c11b424c2c3b3866d14120cbc0fb8b6b14193686046808b011235e403486310be232bc2f785ed11fa030c2f38a290a86285429c8a1d081a4bdc3428da10ad223fc5108c7513354c2e05680ab0e761d0436a86ef0f6e189451c8a3525f72cf44bb8cda9af3286461c8a2d1af218c43b080ad01564c2c97d873ca61730e45168d790c621d84390878f046d4c262c6930789ce36aa6bccc39145a02b40558d790e764bee35a82369af330e451680ad015619fc6bc87409a1b1a2c2b14c398be218c42e880ab014e019c61c85e70bde343451482090a7a14e465e8a15143217ec2ff8dbd0d3a07dc51a8a090f1e37363b2876104e1343650e8a29187217c42e889c5013a261c03485ef0bda23f40578d0d142a4bdc2068da11b9a28d434f92c3181217ec0fc81f107a646fe3e485850fe1373603380650f1e1e543d88a3906fa373462585991a3a46fa6d0ca290bde17b447e80670be2082431887510ba2022c34e85fb1a6e0f745048a1923b2143c11f80c11a630ce41974d0d945217c431885431a1a19c43b08a091a6e1a7434f878f146930e62f88631138a02744c38069120e24245e1886b187232bc50c8d31142a14f42a48a1d140a139c06d85810afe140c51a85e70bde17b447e8d0d015e1d84589879306ba0c6a698c0690c6217c461c8caf1432241c45983dd1a6228142a08a1d09b210fc2068d289a6301a431885f1187232bc50c83dd120e22cc5e188ff16ce022c044808d01b6140c27384e9143a288426c843f1ff6100c50485e7145217c4318808b00ce17bc2f688fd04124764106823f1886045c5d28a38995f150c97b850e9873241c4598bc311fe2d9c2f886310ba2019c03285e70bde28a41048c39142a32bc29c8547143a281420684d90c561114106804723b2))) (q (q (ReplayFast.packedGroup 6 0x28e478e869d0f2a22441ae8a2d0376281464ec1bf0e2d06ee65481bb1432369451c85ef0bda23f464e861d011602240468d0d20651c5e38b85ce9e3b17845128631146206ec50c8ca90eae25443ee894f1836251c4808c9d0ba2271404e89870bf6326c5b183df07ae285429f85ef0bda281447e80af0b0206fc4d18cb30a021fc409a87e5009936962f08a250c6228c40dd8a1919521d5c4a28bb101a64bfc4a887dd129e306c4a38901193a17444e2809d130e16046d28a150a7e28140df857d1e3a17ec5b183d70a0232cc09a85ef0bda1fc447e87e5015e268c0264f1d8c6228c46548c9d162e28d40dd8a190eae25145d880d325fe253c47a85811b4a285429f8a05037e25443ee89c5013a261c34e879506ba0eb41c98395052a3cec3a3917a9b4b17845128631146206ec50c8757128e240458b85d1013a261c5b28d1b993615f468bc2991fb132a664e85e1144a18c4518861d0376286458b8a350ba202343ab8947120232a450a85ad16ca326c1ee85310d3a1e541ae8d17022228340fb8a090bba19cc1c888911471345e1ae8631146206ec50c8757128e2ee466e8a049a1b15b42d88a2099bb45ec06d8bda995318c451881bb0bc21d5c4a68b3d128e308c5dc8ca9193a01a49808b17146a1d442e880ad0156029c23084030a5618ac1068d0d0f2a0d7466e8d170662283410c8a0904ce07ac74c4d178c621d4419a834299bb0d740dd8a190bc228944e280a9014e02740328987028e033c66e80eb0b020c54057874d1626140a686c5d10bc228943188a31037628643ab894d167a01a498080ad014e1184201862b0c4a32a464e852b079611a44a38c231202187458b8a35138a02a404e89870d3a17ec5b18d17140a05342f788fd0d6a02bc33a83371a19345e21b85ef0bc228943188a31037628643ab894712021a745b181cb0ba217ec1eb82bd129e306c30e8b17146a271404e898711fa1ad40578a2d0cea1f1436c82410fc620fc57e804d044203d484c4ca9993a14b429783cb260606ec50c808b011202340638565039f15b451040d38b1a327430e808d01a616b40e7852c8b5b0f2c21741cf993a18740dd8631011a154c2f785ed206623f2069cca90bc228943188a31037628643ab89451622253459e89471202163464e85d101a616b42fd83d71a2e17bc2f681cb039e23f431584030a6a045c1918a0c9a2f253459e84371a2e12cc64e85130ba2271404e89870bde17b447e80af0f8a1f2445284150c560af40d187fc9a2f327428985d1138a261c3128627095e10540e588a50f8a17bc2f688e9815e23f22d6c0d30c6228c40dd8a190eae253459e858d193a17444e2809d130e0a642d686250c4e100c25785350bde17b40d188fd022e283410f901c8b5b12cc0dd8a19193a144c4e2809d1a2e23a40d18afd0dc615b42d640d3886e17845128631146206ec50c8757129a2cf464e85130ba22eac67283d701a618ac31384af082a345c45240d38bc217443188a31144a33940dd8a1917560f5c21b8ca90eae253c60d894d167a163464e8513138a02744c38d1b0c4a100c25784150a5a22a4453853f0fd628140d187fd0436085c005804d01a606fc0964d1b857a068c25989c5013a2bf468bcb17146a1a7468b8a2d11221e8451c4d17837628642f08a25013a261c9374ca98bc228943188a31037628643ab894d167a163464e85130c3a17444e2809d011a03bc0d0852f0a6a100c1e5842f08a21894315853f09660af450287fd102e345c5d583d71952041405793029a2f08340dd8a190bc228944e280ab014e02744c381eb04d641245044c9d8bc228943188a31037628642e889c5013a261c50e84e70eae251c4a6894512022ee44588b3d18ea2df464e8a1516ca326c1ee840d19320a6428186250c56147c8888181057a47e264ec08d0c3a345c2f08631146206ec50c8a1d0eae251463a84e700d24c0405680a7011602242318c9d01de14742c685ef1a3617b447e8a21018e159268dc1bb1432139c9574d17879610d264eca1d193a346c58b8a350d3a1e541ae863114621d4468b8e99066a283268bc5e1144a18c451881bb14321d5c4a28c75129a2cf44a38bb9129e139c2e889c5013a261c2fc829903e2140c24880dd01ae1fc464f87c9116e15b468b4d1b8bc228943188a31037628643ab8947184624043a885d1138a02744c385fb16c617bc2f688fd015e0cd4686ca0d16260bc428081830629327630e87510116078c11e8d1b047d06ee3188a310bc2289458b8a350ea2174405680a700d206ec1e883c725ee327428580cf0bde23f40608759128e240461185fb0bfe1a740fb879514120d7418a82f1141a34342338d63866a346e12e832e9a1b178451281bb0bde17443188a310bce28a41e88759128e24042ff81f71412019c104806925ee02ac0538403089a3864106826a993b18c451880690bc206ec97b8537143a1514502845907a228942e880ad0156022c044808d0bce28a43ab8947128a24045d885fb0bfe1a7464e8a390b8a166497f92f3145a2884686873a993b2c5c51a85e1144a18c451885e7145206ec1e885d10eae251c48085fb0d3a1e541ae85ff03d625443ee894d167a01a497b8545140a116405580a719ee28b40df911b075a189c16e820d193906ee05680a7011a179c2f681bb1a36118c89484349a37) (ReplayFast.packedGroup 6 0x2b4053869d0d260e04231932f0ce9201650c821114521d5c4a28c75129a2cf49a28a390ba6034c0468069080618ac31282bd0db2088c402843708362dac34e869525b61a4a5b5c21114521d5c06d894f1836271404e89871a6e2d8c0fc8fe5203a1f8c0db8d28900b28a42e980d3011a285499992f31935088e50e84e70806022c044808d143a10d428c83c916d508466068a190446285410893451472034c37f88051462349432c8a1d0c7e139c6a38a0919e2283407c82f1064634449b34d47a68a28e437f80d3044628544028a310cb218fc2018215145a349450e8d47181a286410881f7266a1d2c2fe8909109e488a99ac4e701b60c5c430857f18ea28d428c858d1bd920169a28a390dfe303450c80db0446285410881250be21d5499a865d0caa282451681f70eb2251c4a689511202308c5f8914125d60c6c690824907ae0a4c3a582f305ee0b4c2c08804a66b034c05680a700d218fc61b841d0a9e0ffc2345287a6b611a2654c2f1064530361118a15024a0194606801b07ce03a42874c0d981a28c41118a1504222cac1778b99141a4d945c98322981b088c50a85f1268a28e406980ad014e022c03380690cb208542a1876908d2119c3d883e70da61bfc34a8641206e3ffc2854223842217c49a28a3900ce01a421b8223145a4a1c51893351412196c65486d301a6022c033808d00d21bfc34a86930c8218fc1e4822b206e10b447e848102de3032654d287146208441118a2d266a282432d93451472034c3d887690ed61bfc3d386410c7e163429282531952287299ac1bf09b202744c3804705ba4d54126884d17e2212460d88b3111a24b409a8ffb088a32dc38f871d02fe0f6c14d82bf23414a1e9a28a39044628b46e2c4d9037e1d7c4a788f50b9e366e2c68e629a5f398438c487fa50e173a111c211268a28e409280d30156029c37a8215146221fc3d98a35037e1d7c4a3894512a224045f18b110fba088c50486571882366c5068cb91a5e07ac1a182709a5f271404e89870c0617f409c802f07b61d2c2eb83730646327c07887c299730dc4659802e84474d1451c8215044628c243fd3451472085451886f5015a02ac39f86571412088e02382110eba25345f89152842b1ed46974211844628346e28a15041a034c43f86490c82100c65c86570ca628245188211042a011c3ae894d129e22c460d84450886133c1e98fcf138a02744c380f501e22bfa96dc4810b624cd42b2529f8bae072c2fe4e73938a02743754cb9a68a371450a8a2d09b232e4478887f1ce51bae96d86ea9ce728e40df8e170b9d351e9a28a390d3a4d0c7658a349973371450a84d9041a034c43f8649080619046ea8c15088a1d640238d47146121fe9a286ff1471088e9a28a390dfe371450a8223146233c45048047268a28e410680d30c9219042018653145a13649aa84450b1a37546f6892d146a1a7c6f342239b8a28541118047041a06fc3af8947129e308c60d813301de0cd4253c30113a22842111c31d138a261c1118b9906020ebc508835f0eb2251c611919123fe0aec65c822084474d146e28a15063a083430e89c5013a261c0df875f128e25344a789511202308c6c788b1183623d43ee833501de04bc0998cbb01a20aec111883f108620f4420904710b221fc73981a3074a021c1af8ca3096612bc25383ad196610fc16f90b90fdd39ce04e89870b9e431c21e87f103f217fa6e2c20d1ce628346e280d3268a4a7c51c4dc581a610746e253678806108c28f8a1c9ce70834069934514724d9c51886591ce54d9e069934514721d644a28c750dfe1ebc324858d0806108c7928a1c98a71bd4629536581de03e45c58a1ca6c71b8c15d9346a6c3134436e91c4a6bf0c8c60e824a93bb006c4ee535d803603a29adc46707860ffa9acc0db02694d5e906881b115604d48bf8442a6ab011c0df82dd09b2173c47888f3109237546c7824f1ff617e46695353872a1fe29a8c29505360eb285ec4cf21794d3e14c901ca0eb167483a534d872a40729a5c7e300954d26180838b14214d1e2e98626a68b0e2c6da8a10a63b164c3d14db5a63a36d29a1c69f145a194c6cd53418d46327a99fc36b22154cf61a58752a6771ad43ca53398156029c13881d704dd4cde138826f03ae082299ac08900ca4cd400c828902e14cd6045806711fa05bc1455333879210ba998c7b718d14cbe1208df8a65b3f943f1532b8dbe1c72994c8ed0b9d4c9e32d823f04cd4c960749323818a1d4a990c69d16714c7e06983ef1b894c760698dbaa6370dbc1788314a6330af457e531781a61d4a760c3ef1d814c5614593138e1a1a52988c0471a0d4c3e0cf851ca60702a40538065029e053406080eaa6030cec3b751d585aa475297fc6a705b61c6a979c69d0d254bbe3598a249a5f02b405586f51a5d4b4e326876aa55f4834455528b8ca631ca91ec3710d4e3a8a8fcc0f70b561472829c4b320a5301663a8bb1180944464ba87a291a30f44468509983d6092a824c7750f4537260658dc920670c1c47e4faf8ef23b4a79dc2dd1e413c7625384b30e31369623f85629a53013409a4af38ca22bca686c2dd075932a6069865b19e2476431f8a0d041a100c7464b178c9218fc12e867c8c63036c50240d381a634a20ddc3dd1755034e58b8a350c6228c40698757129e254447a87dd1b4a)) (q (ReplayFast.packedGroup 6 0x28d45168ccf11d228c41b7837703ee28243378a150bf21d7c4a887dd129a22c435486ab01f602744c385850fea1fbc42f87e31a52012481d437794621d7c4a38c230d521aac07d809d130e0ddc189831b0fa20bdc2bf8d619022037a474c27714621d5c4a38be31f5e28446118ccf0e4e1cb407d80d3013a022c0448987011a0dbc0158b050e8e1ddc2bf85830b0a0c5451087d11dea1a54408847f051223a406f4d5585121a52667cccf268a28e405680ab0d3a1bbc39d4ccf999e28c213bca3104ee28d465e8ccf81f628144e2809d130e0dbc4028a090eae251c4a2890117c6308c5888c75005e2c140f581f90e861d143a3857f0b06161464f80630fa217ec18a8a19114220441e880cf01be142400380b10a760f8450e8bbf0a3e46cc2068a0d14520cdc667480586de07dc8e08967175200ba13bca31100a285413b8a090f1e1e4c34e835d1aa909de07d8a051ac20cdc50682f10eb2251c6118daf04ee28646fcc5450a1509de9a28277145a1d644a38c2305e21e0c4e2809d00ce01944c390011bf21e5c1ae837d1d320c541a381f903e237a435085f5193e3f84470856d118d37e61788759128e308c8008bb9128a1a746f4831506be37326f4c90101ae271404e89870afa140430185fb03f207c42ea8b149b9b40049a289c5013a261c4c489bb062e15f42b687f5193e22f49214daf819e48926b0cd611b5e034c03380650f2636ec1be4dc984520cb26d7c0cf141a0bc43ac8947184648926b0c0fb140a02a40538e75029e03bc2a2853f0eb2286450e894518ea40142c693450f5628e2402ca3104ee28b426c878f0d3a201450491c31bcd35560fb8759128e27764808c23235d20162f88a310f260d7413b878f0d3a10dc07d8a050156029c4028a190eb2251c4808c2313ba28a433985d316c617ec0f583d104e20cdc50682f11ade143a4eed3451a0628e2402c277145a1e3c34e83dd09b21d644a3894d12022ee4458844704230f7407d89c5130e326c7f68daf0bae175402480d71d0503ee4028a3506de27744028a35197a03ec597896901a61e2c3bc8a110ea60c041088a0c997b4d1451c869f1ac228b2108c2f1268a28e41088a2901f62cbc4a68805146a1d5c51889dd12121f7443588ff138a02744c381bf06de15fc1d6919106260c5450c82b5071e07c40678e050f521eac50e86d50b1a476c89c4c0d8d3e4722402c9dd268a28e407d8b2f129a1d5c51889090fba06fc3c7879306ba1eac2c683ad056a21ac60681f7100a2822606c0d31c2a0c4a402c0fb121221ac8c889dd11fe31d41088a29268a28e44e2809d130e07ac0f8880506722834178838f062a033c06d8a191c0a28748ed8f2493bb03ec597894d268a28e44ee87b11aa9277607d8b2f12d22534484886b042228a49a28a39146a1d5c51887b5145a1a7c583836f0e8e37f42bf8313062a282450c81eb019e277428540fb842228a42e993451472034c07d8a2d197a30346e487b514621d5c67289470d3a308c3778693146a022c044806700ca02341c1836f16da0c4c2b88a1105de1ebc510856106a937269a28a391ac217f26d0c7f91987104c8e84c0da68a28e410880fb145a303465e8a35037e034c04e89870ea607dc0fc81f106de351c2c185850fde216c694888b10ca330c1d78dc90aca4c2c2c688d9143a241451890591bd228526a3c08b011202347454d29875a0ad416f4d25875a1fbc15a885b05bd34463a380cf1b7d33de21a8460997b03ec13b8a2c981b03ec5169345147233dc4654277a68a33dc51c40fb842228a42e980fb146a1a7c2fd83d1181207ac38782770f7e07dc5048da113bb02ac0538dcc84ef084451489dd146203ec51a85d30d3e17ec0df8c0d142a0f442bf8277143130363ab894f11ea1a7c9a28a3909b221fc8e249dd842228a42e980fb146a1a7c2fd8c0903d6049469b81f903e228244ee820d181a1dac3b68671197a285450e92c307a61034315890d1846330e4e2809d130e0dbc8c891be81f74d1451c80fb14621ec43c7869d042228a42e98125268a28e469b8b630bf628240f5880513ba303619c8c0c93bb17c405580a700ca01a413591d90ce228541ee8a190a1627740744c0d8422034c045823f16d707843a948058156029c3b5876d23ca099a07dc75712a21f7407d8805037e446a402c805042228a43ab894f1836253459e870f0ba634dc5b185fb141207ac5b5862b037e46ec8cc8a1c96d70f4410887550be202ac053820d04d619cc13bd12904ee287207dc80509f608445148757129e306c4a68b3d1b1e174c4e2809d130e4d1c3128ff316d634dc5b185fb0e321c6c94f81f90762136426882b307c2226c450883d0f861fe4031822101f632ea5b5c21114521d5c4a68d8f1fe62cf42e98625268e25443ee894f11ea306c4a38c23138a02744c3869d0d461e541ae919123fe06fc38b82bb095e068c8d087fd23b632ec40b83210209201650c88050daa2dac34e8c0c96d708445148757129a2cf49a38d8f0ba6326c38c871b09a20acc5b54c0d8eae251c6118bb919d2036c66e85f90635201650c821114521d5c4a38c231772174c4e2809d130e036c4c48805142a326c1ee86a10d46330a402c21114521d5c4a38c23143220144a78c1b086e303469b8df8981b10dc50c82110eae253c60d894718461d542f8870f01a6) (q (ReplayFast.packedGroup 6 0xfd46538a310c2e10740f581ff11fa1d6c4a38c2316da28441a6c3090ea5085610a8a31094e28a4504834d141a1d644a68b3d128e2f8c0458089011a14a43c585711442034c3a98d5101f62894069806706120c1c47e820507de271c30c86170a0e1acc228867a8a5303ec51280d30116022404687770ef235a43a98a211422100c1848307138e23f2253c4a7069b351c1a69316894f08545188a0d1412129c51c86ff0eb225344588d8f01f62894069808b0ea622bc32086490a52192c32784030f0e28b450a84d919a611141228e988a53022c06980fb144a1d4c45782ef042a28c45048a0d0eb22514588894d1162363c32086490c96193c2018a2d142a14a426c8cd3088a090c0cf8322915f078411d4529842a28c45048759128e2f8c2c2894d1b1e271404e898721ee402415f8a09042a28c43ac894d1b1e02742c289c5130e3ca46f344a7842a28c45068759128e2f8c4e2809d130e1dd41d1878b0b0616141bb8a2d26c20e84978437781f6315c51242159412129c29c8a1d119628a4457840301f6289432680d30c7e1b546c98a1506ee281410a88e91471085610a8528915f282425388cb145203ec51288af21d92f5e1068bd691d33ad466d48af941203ec5128d93142a0ddc5028047115d232e29c8a1d01f628946c98a1506ee2814023840d11d228b4457c4d9115e232a474c53911d2287265ed26d122923a607d8a250cbe364c50a8377140a02b405588e914721ed46f048e9837e103402389c5013a261c2cc9356919713642eec92d1bcd129e5048377140a03ec5128d93142a129c32f8529945a1364023809d130e14a2253c0fb144a364c50a8a0906ee2814023809d130e129c51684d90a5306fc16e8de7125a24cc49a88491baa23d43ee824d049e3fec22285cf075a46d415d8297091a4682253cdeb147228140df80fb144a364c50a8a09008e3b244b3881f226a04d21bbc0fb144a151c1bb8a2d0cbe37ac51c8ec906de259c432876f0676283428582f11add0dde2a380fb144a364c50a84d906de379c496892b10ca2f8c582874720b503ee07d931684230f2478741dd83ee3fb45da8df081f70ddc0ee934514721ec43c9835d0f1e1a7410882ef0be2019c032837d060e082407d8a091bfa340c514437783ba4d1451c8a35094e1ed4516869f06ed129e51a8cbd06ef084417785f100ce0dbc1bb8a11060e082407d8a0903ee0c4c4338865165e259c01740fb83ba03ec50280ab014e022c19e932704e10dde1b7821105de077407d8a050156029c0458faf12ce21944e88313141207ac19e827104ce196c0f0823e8423077407d8a050be202ac053806700ca0cec1808303060a28441be820904220cac1338a09094e21944b383771eea1e4c465437783ba4d1451c87b10f6a28d451682778ef22c1a108c1dd01f6281405480a700ca05340a2854701d507761088a0d03ba28c43ab894518ea03ec50280d30152029c0458089011a09dc0a280ef022228749588a210ea60d365cc8dc3180d09de5188211141a1d5c4a38c2301a6033c3a982ef060233f418a4211a68a28e413b8377070a28443d98a2d0422282416e8a31063a07743ab894d17e2251c61180fb140a034c05480a701120bc40fb82491d320c5c106821906ba033c5148145029e1bfc3248db30a52048a108d345147209dc1bb838f071a08441068a3103ba1d5c4a28b11129a363c4a38c230f6628b407d8a05138a02a4053809d130e0bc419180ef028a033c4dd831506ba0db41d38f291d2108461c28a1103ba28c42f880ab014e019c13381eb0412256c74c83071cf907765188757128e308c0ee8a1104220e14506421181f6281419b89d1141107765189345147209dc1bb8757128a31d44a68b3d17e2251c6118bb912021ecc51680fb140a271404e898703ba283419b8301141207dc16e8249041a0cd40778137022204f450e850b143245042739005132e147c2c6859b01ae1ebc37f8a290ba6270c10991da83bb0c741a38a3106ee1d5c4a38c23177225143c185f105e20d04120834d143240040ee8211142a177432e8a2911d237a46e648e98ba60bc49a28a3904ee0ddc5188757128e308c80089451622253459e8bb90f6628b43c180fb140a271405480a7013a261c35086a31b9a1fc464f80cf01ae051c07783232366087436c87c9102b103c31245dd815a029c03492868423253445889471772240413b934514720ddc3d98a2d01f602744c383dd09b2111c1089131009107761789345147209dc1bb8a310eae251c6119001063a0d04120894d11622ee44a287b3145a1e0c07d809d130e37346f486a10d461fbc3f1804903ba335c50a41dda68a28e41bb8783146238c40ee434da68a28e413b8377063a0d0412082f114621d5c4a688b11b1e251c61187b3145a03ec50289c5013a0d341ae8e991ade142c29d8545143a28541c784d924aa23a42fc843f088e102471a8048869b0ddc9a28a3904ee0c741a08a310eae25346c7894712021ecc51680fb140a27144c387950d3a4994474834d04ba17741c7836b06da2052474c377129a22c46c7894712024d1451c82770f6628b407d8a050a8a050450a838f09b21c6428783d10bf642f42e98e72869b0ddc3ca934514721a7406985070a160f442fd85d314521bfc59586491ffe0d343d7437784ee0ddc38787be86ef) (ReplayFast.packedGroup 6 0x2ad45779045158501960348a1501f6289406980890cca19a4330864f146228245168a2905ba1d5c4a68bf1189a01945068219049207ac30c83d107ea1164318406581f628940348a15011219945188661145a19a450482dd0eae31344a887dd00ca281465b835d06de1e5451a406581f628940348a150112193c3348c4d01a6019c0328a1907ea33dc30c801d0409019607d8a2500d228540448669189a034c032845919e101960328a1d01f628940348a150112199451893451472198451686690eae251463a894d1b1e282405480a70156033c0a380ef200a385c36a85c71bc502ae50e84e701f628940348a150cca28c43278757128a31d44a38bb9015a029c28183d104461182032c0fb144a01a450a80890cca28c43348a090eae31344a380d30152029c033806518ae044429f8a19028e033c0758cc100320f44045c2050c31022604480d3011628e49a48752811702ac518820f146a1ec404541efa25e0c6a090cb4718c5022e07d8a25041e28d40558a311b0e28b40348a151b2628640448de1140a036c045876b0f260ce41ae8a090636027616e8c23013902ae05582ef262d02ae0458bd5041e28d41ae8cfc813b222465b408b81a603ec6da8a248113083c51a80fb144a034c50682f11b9628c43ad8947184602246b480fb144a07ac3088a10811328346e58a3101121d6c4a28069142a02ac50c808b0a7e28741c784e705e2251c6118c7501f6289406989c5015a029c04e89870c2e118c0f58403062614641b58fe50b2e0e3457e40ab941a372c518875b128e308c1788069142a03ec51280d307ea185c0f5808da2560c5a045cdcb068628145068a310eb6251c61182f101f6289406980ab014e036c69081eb0c2e09c41e88cc1141102266e58a31011228340348a1501f6289405680a708d2119c5c483d114321d6c4a38bb90116108c50e81ef02422352045cdcb01f628940348a15171202b4053846907a218c4506808d011628c43ad894718460fa423382f1015602a403291d31b660d0c47e8147019e03ac18b801903d639aa47ec0d3021623f465387528c6328c450c875b128e28241a08cc1260618c26e5ca0d041e28d46268ecb1b9537860348a1501f628946e6c33b1315370e3a187a29b6b07ac6b44db381f628940348a150cd202ac053808b04de4ce411f4daf984637c26b7c3f50a1d33066118bb9138a02744c385030e9a15f42c08cc1062d33de0348a1501f6289405680a7011a0fd462b854519ed315e0348a1501f644b4512420f841e1a740348a1501f6289406986130afe0fd450c4b9986de350a508cce9062508de2cc840d087e44e4455406980d208dc069806700ca1d4c6b7830706f901a6626823718ae10dc069808b00d20fe400e83c50d32486c3a94237846e007498b8b99060e284211bcc4d1ade28643ca82369adf315c07d8a2501a60fbc3a988fd17320c24508ca0d070a28426b4cc4d0c293546189831b1a8f0bdc06f4d1181a20c5a66bc2b52655315e62b80fb144a034c626861298af315c51880fb144a034c68880fb144a199c66b4d45a272379262bc0fb144a315c3288cd701f628940698d1098af03ec51280d318ae344630c8c4d81f631345124c5798ae1d5421b867b0eae251c611826504ae07ac6888a0d1a8a344e180832c9a233a641ae8cfd06de28d267ec0fb2166289262bcc5701f6289433180fb144a034c678c61919af344c98b4ccf803203a262bc0fb25dd313634e820f1ec9309636d901c96e7260c34a420f841e2dca1bbc77924b908563bc8367222d083e07d8a2500ca08541bb8a31184a083c3bc8a1118c60c1c18488fd01d20fbc287420f81f628941bb8a3118ae0854107850f07de022c33380d30156029c3a9931f194e23f411f830904d628440f58b6d189a2c12653c0fb144a02ac05381ff03c209aa62bc3771462085461280d300ca4c92612c0fb144a2d5e33388ca86ef1d6c4a38be318460ddc6888b0486ef0224045808d041e0ddc2b88a2101f628943aa80d30a1e142c1fa89850aa22cb43ba8779147228445d28dbb22e52cb63ad894717c62c12253c59d18a90dde07d8a2506ee085459681ff11fa038c2534b2d86ee085405580a7094e033c07188fd165a099c1148a0d05e2145a596c337141a1d641b782f1165a251a253cbcd041e28a407d8a25160a143c285874507a20fd429d8a150eb628744a68945081a22c463a843f0b8e32621bbc0fb144a019400d83ef18ae03ec51283ef0a1e141c00d820f01160224032808d01d2151421989c71d15083e10a80fb144a129c1bb801b07de2d5c6538a3101f6289406986510c2e07ac283850f0aa2033c1078c251419329e0328c578a0e143c29d80e896af4b345ab437798ae129c10a80fb144a1944069808d06ee10b48c44377842a315c65388fd01f6289432880d3199e28c41bb9188999f4c8c7024377842a129c2018ca711fa28543ad894d11620ddc51684d9087e0f4428780c51655329e07d8a250ca202ac05381ff25d9315e51c8775042a4c5c62b801b003a329c508830b1da633c44b389051461329e6da8a3898af2e64506839b14220c248194b5781f628940468c570a1e0fbc47e842d16ad315e0328c570a8e03a262bc0fb144a0194881833d01d123a670280c116c1232e2a38529867a1dba253c21501f6289432880d31b26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x143a9ecc6f10de639ca9ebc73d0e6e0b0414e866305d14f560b68564a7a7177c31f86490ca208ea9e8c5df0ca207fc5ae53cf85ba4f22468cd8f11621c64468843ea79b14b4297842b021e39ca94bc1bd037e4a5a9e5c7e30091220644083a4a793470c66953c78c92190c2ef867c9ee3177c328864082a7054c7b853c58702118a9e0c5bb27814f0e6e98b8b0b7616e473953c18b7201a2985c5df26154efe0848344a77b018c48e86b0a7770c141818c18a773294477d8ae68c7b18f42dd85b91a061e949c78ca70ea202a29c7c5bb0b724ee411c938f0ea20c0c9cc8648a71f08e419a938f0a5623f29dcc305002608e481d463da7724e1418287af0c7a40ea9dcc7af26d238a49cc8534a76f25a458253b58606023a9d9c16d01594ec61b683aca75f033c18a8c33025d3ffe29b8ffea75b06fc1b78b071a514eae1168334a75307c43e153a782223f2419b93a59e5e4e8e1168332a7430cdc9ce539f82260cd29cec10d06654a6637a9298a73711fc34953998852010a9cbc2311c554da608c9368a71f481c19a903b26d24dc49c7803ea72b0cdc7718146a72733c43224af38bbe2bca9c8cfcb128d4e3e2148648a71b2e2c08b9370a717374c29b84bb1dd14e26009801712814e1e0d79382a70b045c29a53838e061c047394837906e1fc29c0c5bb023218f429a537f88fe446a9bec4290856004c021537b802e004c00a8956a6f316e49b953778f7e1eaa9bac26f04da0a9417553738e0a1eba9b8c5eb0bd200fa9b7c04717054db6922850ea6d708e419653698e121c2c73953679e5e14d29b2c6f305ca1cea9adc1e103b609aa9abc0f923d94d262738d0e83cf1a5c34981e705150f6624483d8a4e3139c93846fb9c1a1ea437d8e72a68b08c419853438e6a1cb415753399c0a4b340c7849d00ed4cd62b2856302ce11dc03b533386760ce40284e9d86f23a72997c6710a864cae19c876ea64f150c3358deaa64b07fc30b4f958c823e543225323850a005298fcb7119454c5e2b88ac2a5c74b8c561530b8c9e02aa981c79525e70dec978c37900ed4bbe3c9878f06f62f9a976c39114e54b8e2b88ab8a5bb1ecc03252db851207a2965cb0d0f294b1e3d487ab0592132400952878de21bcc0095285a50a17b42f78936a50b1a4c34c82c90de2421a936c0e31bf1019603292ca801b0194006506f80ca41ba5f3c06517cd408e03290229bff01946ff4b4980ca2d227f5c0651fd53c6e0328f1a9e2b019478a4f1380ca3c4a784c0651e110056032801480270194009401780ca005a797c0651e5d31660328c589c6f019471b4e9f80ca3a7a366c0650d992d6e0328b5a96bf01945af405180ca0142029c06500a501de0328076963f019458f4b0d80ca2c32590c065164149762738af8a4ab0c4c18b85ff02fe123c3f8524383f22d8c14d8312a44b01940348013002e005402186429a2b0cdc68a521b8d6a1a5a909c2f315f147961548208a3b70cdc7d951d98bc617944a1508380ca005c8414e0180ca16d42db8e009beb1f146fa87eea3931ea46788334a38f0e4457451bf80ca2c3434a447380ca01dc2398562a10f019400b9086a377030408d51b58816133c222519d8432174c0fb85ff1212213c4358249074e0c4a8cdc7510c8a3b94165823aa05f40bc28f4b898e8e2e228ccd18715de1ddc56851878eea1dec567517395ce1dd457451318e86339288dc6990d260b241454fcd85b63f3287cc065002a004c00b8922a1db2a3c3bf8aca9af72cf44bb891311ba1b5c2cc8d7b193142f6309861b08d217940278204a08312fc1e4848096f319745bc503b822e0cd281cc1ff1e3140de38587ae9cfb06ac73e50338ba6326a809c3dd087d402632786409fff107c2964fd589a21c627e1c4d507b610fa7c2c04f0a9d3d9607280cc9ea71bec3d34bad975a4d1a795c20d268d3ca62608692822b04540474f17896e427a788c107011d3b7614e82e89db314f41114c1f983e3eba76ac2a906a53b4e5f18fae9d832a3c5458a57151a30345364eb5951607dc52b4e919dba2952741ca8f0d3e2a2a73ec0c702e139ee54f8d8b87ba362a739c065002641ba735c57f155d38d62e985fa9c63259c6f4cdd5087d379626386929bc312dc24984e29b970e042b14db5821e14ba6d9c22d0659364e0e181c50316013c0a54d87831e0e0a6bec33906b6077c11e4bf98b722fe26b4c4e7081a0f7426c902f193134b60328015002e004c4a54cfd88ca119c24c83fe99ef2aec55f91c714b933c6165806899830464297406980ca01a2653c0650b763cbc00a8013257e010401f833488df17b42374c7f85e2484a518c64d1461315e1828ed4989b01940c3807697131d2c94249af804e26ba589c027162528e601d91da946b00e47e1446f88de4b8a518d0b7207128b61e38ec094531d4476c4a2593623f5250ec3471e0128663638d7c942b1de487c44ab877212aa1dfc3bf1ea528362648f1094131be49634a05814a39ea4e2c77b230d261e01d919a91fb17ac78b48d58bde4b72242c3b3090918c618083528c23066c82046098bc63e12230c2c7206d088e25f9332841f182469641d983ca486a07dc1d92025034e063919c815b019400a8013002e24ea055cc7f015100860638020815301940098017002a2802053ca6704622b7a044c0e3019901a600a8f2a80cf) (ReplayFast.packedGroup 6 0x2b0c5708aef0efa1b5ca5554c9838647a2a63c56308fa142ca2c91e7012a1c32a62c70704fa1a529dac3052769530e0f39376a97f197475985e719b20feca4886930ad201cc38181ad291d52f6a5f8e62a83b079c33e8675089a0f44a5e94bf283953068038076a97f179c7598d030b6e1e947158695058e02a2a5ec1e70cfa19d422c906f07e20f4428591e70dfe5076a0e941500aa251c7418a8b1d6a240430153838bce3acc2968b8b0b6639cc9c186950c9209f4230506f8bce3acc1ff838100ea1a6487593232235047608e906ea977508c2fd411d845a0cb419a8337023952e6385822f0c9152de53b843914f508765588439155d079e10e81e7290e500670d879483cf4d5c32a844d08b2087444883d118d21e5439381e707e2142ca1791e7031e0df423e9007054246fc2e887512966171404a81af047a0cd4a00942580aa3bf20f3c3ff070201cc03a85630ad243ac0f38eff018e0264a1254b586ce0d22a59c53101823c1aa54c5ef26461a52270c5ef04fe1a6210ec21d2952521c337807300ea12541fe94910ad250bc8758eff00324a1c34b828b0a16026417284e0a03743ac23b8095296215940d780cd2036354aa58c16102d6406c03b54af835605ac19a81df011d52b61c892bea77f0cd419693bf007d52a610e93570caa52a2a55c599184152a61e8805515222a2c75a8a8d0eb2529e5a18ba0a9334ab469654698a621d4c08b85ef007d50be2b194970ad14d5e66c86790dda3462956c013210e43e4841893906c23fc28f3c56528b23134061901ba00e023a10ec21d08b2526437787a920361d4477a86950702079428580c52949406e94e85b70dde1ea410e866f2932116495c844d28fa11743a985d10bde529c8f383410c8e50bc1e883810d2e15a41398151280e1d6c4a3894f10f6306c80d8779150e29b451f93571509406e703901b255a51a2a53c07307fe142c07294a592460e144a95499843a19bca4c8303060a252c49b893912460d847f88942a9334a742db86ef0f52087422c866f16161d4c2f79499293650be1f8850b00ee4a942b48691285d526e1c08c890d2e15a41638e7d0669526603983ff0a16039c072834529310876a4d86ef07a233641fd94910d261a5c2b4807300ea16342d8875104e611840a88eff1cfa02bc19a821d29472a44a50c38514f908763ab8947129a25144808c2310f622c463a906d043a1d14a46877915062a1ca4fcc99151952365618ae119322a9210ece07043a4ab61a4836125590876703899913ae2a2c5418a87152629b4546948d2486416410e949d8f864412a4dc6550bce340c66c8ef4a9330cbc196803f046639caa4bc1ad254934ae5d88d2aa0df004c8378069066952562d785b30a62315c73990c31e0d524e1c58a8aa92333642b1548f802605c280dca8b15ae0bcc1b0875720360d22a46ca9115162a0c5438a8d081a3862a45c65f0cd60feaa07d40f157d522614086989aeb2b6c5748d7515dd521e331866f07f552163a9948386120c1c7835481860e081a757c5b50e0a3abaa3fc6ef0d2951f62d8852ca8f75104562547999b62a1a5f5cbeb002522be3038eb30ca22cac37f9433115e1922a3bcc9714a551d602a8a94a8e72ad42738ac2a8e30244a2f546f9ea22a12a36ca8701f228faa35c1e9012151a675a8baaa8cf2a4c53f839b15dd51961188648a8c7303449b54618cd61964386545f8026005ca1c545d9d76004aa2bd44728ae0fe2a2dce69126d51662b1856519b24a9422c850a96832a543ab82f31681508656b8aed15d6508456f4c89870232242b4545780ea446aa2ac01309824582a29c0e30a1551463ac8aeca89f14d4296854101a55136548944b87162bb2a24c38b1525511e24a83c507f1511654686d7151d510e73989850a6951061c58a86a87f41c44c6543da81a2a1c67d8a3ea877252ca1cc57f12a950de5c78998a86b16bc00b80131e0d50ce2269431878610b208ec0c702391386270873d0ec21ee2270c45709321382a17c7350cde081c1bf82aea4eb196c93a542d8026007a644c017002632241ff542b831239f2952c0c3254950a62fd9157165e5034a13c9691f5d509629885c4a8472bec7d7542188722b9293bcadd14ca2a8453d8a4d24ee2afa292c5250859507e3dd876c85070a0c0f4541d80aa1d64548541b9de61df4549541995222a148bd8a3ea82f504ca0ac0551525504e02a8a9515162a3421c8a8ea54b061c0b84cd189824a925b5cac515c6334455341dd86ce07720a5cb6b0c9103ae0a5814d031603aaa08cab109ce2afaa07cab117ea2932a06ca8709ce2a12a05c459089a14b2a04c57f1559501e2bf8ab2a80b3e3457754039cd62b82a00caed14d634d456d4d5385d2354a9ffcad915c229a453f919d85e246729fecaef0b322b0a9fdc59915754fe62cc8abca7ef2ba42cc8abea7eb2b742068aa0a7e7166456053f18bd61d4a9f7c7bd0f1d4fb61bd80769bef37dc36b85e712754fae4aa917b24c52eee5dd8938a7d301dc23b8f08a7cf06ac1ad53e58356031c09153e3881a139c21f88b311314f86201840d25162b8a1cbc7c5072d2eb60a78ec51dc50e665d68758872f0e5c1cc8afca7bf177c298852f098a16b29c4c01527114f7634f8ce4a06308644a68b3d268e12c44a28b110e8e40c419182bf082a067c5bb53dba266)) (q (ReplayFast.packedGroup 6 0x371c3a95529a97e2b0aa93c57f15cd54962bf8ae09b8f15a48758dc6aa471efc6815521a8fa394c263842eaa3f2b845618ae71b1a2a929ddd3bb0ea554768128752aa370e2c541551980d239cc19955178a5e5456262842eaa270e2c5475511818e00faa87c8b3126554361c58a8caa0f06bca83550b91623feaa84d3f315d9541e0d58566a05740ac55b5505a76a1d4aa3cc38b28f22a4a0f3c19100ed06360c681e729e9540e073850aa54f11f49534eb988fa3ae2a80d3232831079e0c681e70c0e51aaa7fc38b0b322a1aa7ecf6d152553ee87c838b271153e6a37857f282953de2e3871ca9eb3c04a79cf69152953762d98564a8d71d4c812943386060c141c58922a8331a54678946b0e19436e3f494049737501c57547e987161f9e54987c18afe2a120d2d1430ad106360f38b9b0f2a0d743c788910c1e181c1e88555161606942c685b70b621e94a19875329521a4c34a94bd05de125413989590542076403b8461056202440ba818f031a02bc18280c90f820fe433d84fb048253bc09287e90e8a53c4a51875f0fce037c84547e7929a22c44a3887b1016204441387e70092537473ec3491cf306740ac47e98fd22b745508ae51af22afa3f4c7e915462b7c86d8ac08fd31d7c4a688b120da44ec3f48a9913c62af426c908b087e037c205880d150e0e2457e47e98ebe2534458906d128a31d48a4851d0a32422c08080df10161fe42098409153d1f0622c845d07ea50620d2cb0b03ce2e6c3ca835d1122183c30385f107a21594731856302a2062424a8e7d00ee0a34a6282a1054e523c8df8193034a05ac36a808f0ea6072417793b503c239e433d842f04822e94a77812529461fa43af8947129a308c4588b8d29e244ec62f84f309e23a647b587c08fd31fa4a78d4ab151d1fa63af894d116244ec3f48c5f870a2a1a3f4c94d11621fa45418d8d15191fa64a3894d128a308c43d8d8f11622cf463a915122760c4c0fd8833107221443f4909100921d0ca788c5f153d53c68a4862716fa087c04354ef80a60d0c1334e7988b211741fa8e792833051ca0c949b294245eca76c385147953ae55e8cfb149553a638e82950e31539e5218fab14b553966868a62a9c71d0c63354e182c201daa5ac77929692e6e5cd85b726ee537e2db929c973f007c4ab8943127e24ec3ab84d9081a2e7aa52d0f928af0e1495f4b9b9736515c58581e707ea1efca5254dd98be2a0a89dca6f14e6136489d54a59a061eac3d4858d0b621b5438380131c0200549bd80ad127e1d5c206913912892e6e0f386070dde515c58594a907ea198c771864b0c1e0f443a9929d1ca616345cd94a5015e031406480130a160d0415894c50aa24ae40a28f1b036605d4a518759128e25344a2894f184622c463a88f520da536ca6e83851332275c5418a5720b2160c940838f1bea2bf2a6eca6f14aa29b44ca89d320b2160c1b0906697371d4c177831d060a2e6c4e4894b1246255c4758033128624dc49d875b06c2388c4a38945211616146118c750162160c82c9066a9b72a1ca6cc38514e5535e5378c9914f144ee537913b14f15356a1c8d2ca9872abc5548c99152d515e0f38b0b28ae1efca6154d381b62f3aa61cb0b0f521c1ca2fc01528be34b2a5fc57f1551515e30386610dde52a4a2b54718b6a51c44a554ab870a29eaa4dc38514e1479e0c08bce9d5f0b745304c89815223f450041e79d5e079c3c787bd1d5e3224875838119b2116428580cf08ee1e541ae845d22ca079c2db94bd0aca479c33a81a5035642fc345814d0ea60cdc1779382a88b03fc51c543d87165112a0ec7531ac641be2f78c9c99133abc0f3906f0ce619d422c845d089a32243ca850b0f1e51641ae80cf254a063c3de837d23ee1e9415094a9237e1d4464e8d631c0e4e0e84594a2993b030401f4c8987a20ffc1c080730ac615a4a178dc71cfa1634a6985b50b623224383949b0f2a0d740e1814729461d5c4a789510fba23d44a28c75128e240464e83852879327653d8a7914ee28f464e8e34a0df079c759906f297e19f4a2c8459089a4e0ca5e85c4843b2ab410e8ab4a24b1a4c16486989d5f079c1e8941d297e530c75791250b665084a558757128e24045f18d7507163a0c764512583ce5074a5f867308b21134a618eaf29a644942e2847d262b50bc285512583ce5074a5f867329863abca1094bf08b21134a6983f107a2142c2d78bbb262a53548924bbb80262eea892c58d04fa1a5436a8759128e2404a6b8d7595b644946ba54d7a83630825ddcd2d015a00545dd9388a62b535403b80e701ca4c52a6ac5ef29654c5606793150122535418191bb0a615356a348e0729a94c5600a9314a9ab0244a548f1903d62f1aa69c3ff070201cc03a856921d639f477f80190a623be42e292c78d2e0264145525997525332757c3d103ce5074a5f867308b2530c22684571d5e4b1ca6883f10b6e496428554d195222b5c5758adf15ca52ee2e9869f29753cd63838f34a4b3033ca68807717960f444808c23299a1c1c170827d059a095c11682af1c0e4962a66c013299953460728757128e2404a668707299f52a404854cd9a5a02b400a8939003e1a7c71a52c78b6e0ffc1c080730ad23bfca4787070d2e1efc96354cb95862ad45fa8a50a987079ca0e94bf298619cc6e583f108b2531aa55ca9315ce) (ReplayFast.packedGroup 6 0xd5418494428c1f0484457818d07a2181c30792a724b2198c3348e7103ba125497981dd0ac235dc5cf941983ba15846bb92a70b1a4c4c1ad8281050e01dc0c7954728325152aa3c9431276007c4a0894b0dae01aa989c309069602449894e71a16639c4a388b9f8b621cac5cf54718b1a0ffc2b0954906a949663078607024222bc0c694712166496433095471ce30c1c1448e7103d1551e9539547085e1634aa58561288e0d541848301128600fc019888511d624ec49b8941127e252c4a9877504320e8c1d08c210dc21fe477b8c7d127a44140f9936eaa974584aa88692aa8f163437785b70b621cac34994a912ae250c49d8937127e15842068757187a25344a28953167a31d466294818e92326292cd4712166181c953860f02421634457818d0cf60fd492c83ff0ac235dcaa354718c0e04840c694712902077424a85611aee4bcc2c68c63294f0c241a589431282252caa7869483bb07742b454818c0e4a9c0c686ef0b6e1cac34a94a90122076463154718c1e181c09088af031a19ec1fa83f325e64a9c92c83ff0ac2552c6bbc3071aed50660d780cca4b316dc3959471060e529a395c5b7061205bc93c9454824322bc0c683d11666158c2b293352aaa125423e816d05020484395948728320d4c183894301224962a0cc28102da2ccc5a382a9290250642f79538a90305b496a925921051cae090818d266a0a042b2816d0ac611f445783d10cea556c1a98c0129021cac157555b96662d1c15494430bde529e7898f190029510e4a18939127624dc3af81f7294d3ace4808ba08243063499a82810aca05b42b1847d166622bc303860f0d2a1b54759866902420d4c157830706020b84a218943127624fc4a989570eae10344a68945167a31d47f7c62d06423a6a759c18d266a0a0430386950c1e3acc157872b058a0bb2759c12103192f064f783950ff2289442c8265837a34a2113c227059908a6114832d04ca07a2457c18d1d66026c4578fef178255661838289002a4d5e0b6835a9fdf19549ab4bc1a97a22bc2f3818d1fde55542c6834d178219741fe955798321d4a5e0c3d1069a250c00f8941126e24e46fb81f70eb230844a38743178155560c693352aa70de43ca4fefa97a22bc0c685e71fde197466c949122c21a4c2c69551928625044a5954f8daa01aa7f7d4bd115e06342f383d11fde552e2c69547869a551a7f7cb331fdd52f675994bd0dfe1134729842c915f06344579545860e318a457c18d0136179c6dd88af0c964fbc0c6809b0bce36ec457864b2a8a1634aa5554da95a4e22aa5cc632a930c24aa3c943003e25044a58df700d555160c6809b0bce36ec4578b33266a010c4a1803f1282252c14087590d2a251436a8bb10a6a336c4ab48af8dfe394c457518595fa13cc8c25543898a132432442838bd60a0c11a801484af095c166554183ee29a27f7c9431272252c00f89370eae1a7c7f78946aa7f471c53d553d872229e2a9dd527156154d6a6b8a72a6af195c9ab55259e0e3bdaa63c2eb04cd523ea048ad8a58f250c0488093011e49628ced3630ff50a0e14180148c6f1bbc9f4462f91aa024c1ffc693224a1c320eec34f0d3106361e8818d0c5e523c0ee878f0f2a1d843b187b71c3645941ff83fb0a1619c432c942f298e130431b80551dff2a2c52b8a8d233a29b231bd4950b8a4ed40d7832e83bb523c317818d2a4a3bfc32c86530cb633641fd93150ece0f4431b942503b918de66c80731b8e01d419686330c6e118434a4eff831a5494a47862f258e19aca458cd900e601d498a85390ac615a48758eff0b8a006404c86f12a75170604c85c0a58f0634a92948f0c5e54d466c83fb00e601d498a85390ac615a48758ef91dfe171400c92c6aa770a2c34b55398122024c0478bbaaa6b0634338862f291e505aa99c4391515077656d8a9515de2ba40ee8a6aaa5b32741975525a91e18bc0c683fd0cd619c432c9416a8f751d4a3d80551506295c5468a8f14da10346bd82192a431b5c316548f8c0e18bca35d46b29e9496e5778d57872229fa63cd125254e355a317c18d291e31e4326865919b20fec1fe80731b8e50bc3a9850b0c5e496aa47cecb031931e60c695252a4231e4a4741dd8d3e0772a5dc68b0ea5523e66c83fb292201cc2b485b70b6a50bca47850b0e0e496a63cd521031a0f443388c7915262b64a968ae098f30634a92952118f1516e56989d114c531e633884592a660f4428580cf285e516c5458eb5151a2a3c604836f18f1516ea2d8add15a639a4531545ba8b62b545db8a64a8b7516ca5d952aa8b754d4062830328b624e2a9ac7530d1617bc3d48c9d0ec60cbaa99c66b29161ed494e8cd900e615a43d485b70b6a1bf4a47552b870a29daa90c18d2a4a181c32f87530cca0f44a9a82ef2a42142c067953315062a4c5468a8f150e103426c836f2a5554ce062953312960c0c95c5533818a54cc00f8303295554ce062953312760c0ca9bc38514f154d63b087670f561ea42db85b50e0e54640098015061554ce1b080cf05de54d4a6c83852a6629baa9ac0c5019e0bbc18e83031392255ca99c40d09b254ae8428314aa4b06341e8952b07fa19ac33887e72a4a2ab455a8aaf156254c652d952f8d3e48e2a92d5250afe2b64a96ca69176f174c0fb8bb713a154ae0c686650c0e511c307911900e6))) (q (q (ReplayFast.packedGroup 6 0x68c3ac894d11622fc44a38be3008e2ce457e889d1d9215fc24885c707c92ce610b91208743506c1c58a8d1c0e1d644a38c23171a2514588894d167a17844eb8a0f14ae29b410c832307422ce4ab6c6d513e12ce661086271f1618b44c385d90f8a02c459c83168333066409955678c1a0032302cb69062901ae03586051b7601ac35f95670c1a55b4457556f8d120d62ab6d56d15de2a041b782f127b63e32ab6c759128a2ec4ab5858d266955aeab487751aad55a63d1953f0dae54f2ab3c6b300d522be4578aeca8e351c45525565881a326431584e72a0151c62bf8a96a8ab51545994f538b6a3d4aa0ccaa5081a2b0a035c00d00d6178430c878f19a2558480790b306f601dc23b91610c5d403e15490b299a31784331872716e530e61848c3880d71784035900f19a20ffc23f856108ee35dca0c9470a01f0034035900f0bc22cccab282012669559600695610126024438695638d2a0a0499a556188fe0f3c34984c707fd557e46a828903d211f434a955d85961c32aa8c41b079d01ae006866300d61784aad92492aa24e22035c5e12492556c331800d00d6420caa8c16d1aee1864a53c9832aa20812035d55d0cc600342f092492ab627b42c68b190d2a1a6436a856100d648d46bb94a706b501ae2c6806b1a595576331800d2aba1784aad9249210618640b6898316324cd4154820106b20c244a150838026420aaaec5e12492556c3308663001a55742f087570c32253459e898316321a5436a93d5130602b400a801326f6081449b893f081a0aa4316835304324b5e18092d6a4931bcc924555d8cc2198c00685e10c32556c4c186950de64f540184ed59daa0812018c0171ce600c2aadc47d0de21a4a109c1ed05ea084c4005555980a2892aa8c2a906ad553e00b954d82da15aa705caa71c162ba26ebcadf14ce375c56b554b8b2e2cfaaa4c4d9152d540652d821914e153362e98c66a98f1bbc57b4533808600fc29954bd8c9a196420054bb870a29baa45c2c9058e1922a43c1b915f952068e08966a8c716bc2d98016a8c32a9455a8a6915b240fc52854438afe29c2989cab1157e29ec63f8a4ca5e316d40908016a50b0d14197400d801a0f1c1e2818ca4b329c46588a42a3fb07dc52d50498f2a0fac978501ba97219f272cc0f9195122be1c88a7c8c6f0e4453b460f845a0b3222bc4e719310a0e25d84c90e79063687592a7224a005a090c7b51c190036090818d0c1e003459985630aca4cd4aaa8b4702da0d3c154828329761eba141c495291611f40c684570bde0a0ca804457892a522c23e8091173e1a543038e58801b183c090818d1ce200341bd83790f1e01dc3d88761092a4584a92400d831a39c4006858d0c1e0d7409083d108ae52f42d8872b1276255c00f894b115e263ca1d89390ba61a7c2fd88ff12122cbc63a886b12d21e2c3a28c99127e1164338850b126e033c0fb831888af063473884570c6e45840ee8e598bce54e231bc457031a39c409084c11b9e336432c93130ea5115e0c68e710242181c32692a72626318a006c60f0242063432f866b19b20ff42b4834f0d2e1bbc393800d08ad183e090818d1a6a183c3ca86371666158c2b29335007e0244047803d0126010c4a5816705020d4c60083010a6a2e7c3d591fd0ec21d8c32380e90a1650e25cfc70d28c2193466c46378b1a183c0c68d35024218dca5e85b10e5624ec4ab801f008200fc048803d129622bc49c8b9f0ad2267c3a88353066a256c140868d12a61ea46068763298e24da6eec3510d312e7e49c856119b20d5461e867128c64b5a457c3d10c0e199c3328c631b7624dc49f92d709b2103410c843f11562d9c63a94810c5518de307818d1a6a048431b88af22c215a4a9c85e7133f377434c48af8ac233641aa8659061254e231bc60f031a34d409086070c9a4a9c6dd8c790ac20d541ab8309050e023caa6460f831a34d409087951c1e115e090865f031a19ac66c9161127219b449b865312760f440fb8ba111fe2ec44a58093012200fc02094910b1a43aca45807500e618dc3a883352a990486457818d07a204843078e7108ae267c5cf8dcf22c215a487589430122024c1a787570d2e251c38689010f4a1e3ca664b9f87a2077424a92f31ce2506439592c6933f22bc3078457031a048473883d1133e373c3ca9161258d267e457860f08ae06340908e7107a24a9c4cf916107fe1a4c3d28797258d267e457860f08ae06340908e7107a215843ca835506124b1a22bc18d024239c42c68b9f08ae521c24a91610ad2250c1a786970daa1bbc39389410f1e267a22bcb9f031a0484738860f115e19e422b8e589ce323542b08d769cb30d7472c87511b9e45844a18041007e24dc49c833503ee3a644a94dcf8ea215846e74e5987a2077424a92f31ce207742b0858d294e0d6c14082870d1e01dc0c79443203651525cfc60f02421634457818d07a234d45cf94870cde01cc03a849522c243ac3ca8943008200fc44288eb012224ec49f894b1272024c3ac894d128a22c45d88c750c6e1d4419a8953072225042d8937b081a388c82c8e19087e133c59f46378c6e4fa49c486d5209134d61838e58973f183c090818d07a22e7c2e8875106a60d54750869102de4a144a18d3512712e7e457860f024206343ca83d1173e39c63959442973f16341e8954b0ac2) (ReplayFast.packedGroup 6 0x17b423f9550a22b01ac33c82952ac2445435a800d0f2a141c894850f0a8a42fc0c7834524a2159403b8019018217041bc823d0666509288ac06b0cf20a54ab0870f222a56d434e92b314c6201457052b380d64acc33c55bfa46e295aadac295001a56d45318ae103ee1d644a38c2306de56f6895831aab6b0a5488a806b0cf2558438792b2ab0b012c12752b3886e56149598991139e281cabb8a68ab1b0e54ad1959aa56756142e984fb00aa1d7c6108947129a254437086e312022fc459e87dd18a2453cac78c231202174c1c8839515fa203447b92b31526550453f9237174256d4180848f05ee5634357835d00be0b5c4dd95bb996e037a959c9012b22429495955858e8e1dd44de8a3314d25504ada55778eae251c4a78c210b0a160c5f188f50dc21b8cad19584a22b44545708a630eae251c5f195a3120226c44f78a270726447cace55618d6e11dc26f83f1093d445688a8a69140e273c4c8875722eb251c4a68be32b222cf4ad193632b3944563ab894d17e201ac8a7894d167a56642e9958f128e2404628806b0cf20a543d0862508062f4485295912b392f462c6957727f90a560358679052a298c5698bd10d6a0034ad88055151a4fb4180953c97a32f4435b847709be003424f4bd195c22abc3ac838b128e2a344808be3184654f4180958d06ba3a2493581f72ac217fa14ac29500d619e488a86b5001a56c45e89174ab6f4bcc99d51758c6e56bca494bd18d6a0034ad884370e1e45d452d8757128a253c5d888f517a21d1c2be95b6ab73004c84355b78eae251c6118901140e273c4c886b50f061c3c2c092430fea246c3578e3516c62c4c06b8ce906292f4650389cf13221e8c62a86e30afa1604ac28055051a295c5e88076a2eb1ad40069174ab6b174c91b8759128e240461183131f622e841b6848f1fb156ce2528624a2eb56c48ba838b150a0e44ad78a70a2eb174c3ac8947129a253c4808b3d11ea3144ac78f6322e956c635a9592a2eb174c3c1870f22e956be18093edab1a3a749f6511580d6523c14a911514d2296c50389cf13221dd43ac8c21128e1b843718be32b462592ad6c5851efd489e4fd89bd2a8234dc9218ba107ae489aad4c8bf09b544562e982950eb2251c4a68945129e24045f18b3d176223d4628958f2b323d8c88a8ab50eea568cac88c55072a566a88ac759129a2cf42e9958f128e2404628870f222a1dd48ba559388ee137c24f51158eb21c3c2e9894d167a563c4a3890118a244548529174ab1b0d541a981672b2544564a68b3d2b32174cac78947120231444a28bb118aa45d44b2d59112c90a5603586792b1a445414a858d2b514ece35a933505020de458c8c39127617bc183955b1cfe4ecc1ac55a9aa1a56a4a9e42958b1a0a541c5839114ae56a452a42958eb20a542c695ab87160e445428a712b530c0474e9334852b25443ee86b5052a0284ad3c0a31dc10a5621b89471202174c4a68b3d2b1e31444a887dd17e20a5288ad1152805569615a82bb0491445688a8a5b0afe29a2ad1c6ab06e23a2288ac7572b1a01ac88a8678ab4303bc09749bf8bda26faacfc52d0a5e107c20d8117295214caac0c59d2b0144564a68b3d0ba6563c4a3890118a225443ee8bf1086e445451982951569445688a894712024294ac8894d167a56642e9958f18a256762ce859f2b374acc57e5599842e1b8c9a35597956a0f7cacac4910bf5564e1408076ab232404354848d1c69563e01d80390c5556362c6806b291e5624ac5c0551515562635a933505020de458c8c391a6a24e2ac3c477093d561603187ef11862bf426d9583832e173a693c3d11a4e0032959c5850fdd25962c492b2852b167c2ce83932b021ff44b281f5052a0a6c3f2824f196e012aac0c59f203955fe1ef86a90bf54956257851507761052913c6af122e246c3fa80dd215a2c6c18b517583ee1d644a389010bfe0f5c91b848f129a2cf45f889c3184645d437083950ff2245c357805f24860bdc5d9517583ee1d644a389010bfe0f5c4a68b3d17e2270c61192371f16489c3a38fb124aa45d418b52278eb2253459e8f8b0c4a189c4a38c21095e068c4c38a352086489aabec36d063555ee2878545217d55e645083e09fb71b847ed55778a6e14b2ab0c5010635547607781328343045c20d804280d701ac0d086bb27dd3fbe51c862499a30e2c5424bcd8f7a1e4a0d0c06b2ace1b142f0861919a21e3a035c06b03423fbc576957715de2f342f08a952ace3ebc34e95612a3955de7f7806b29e53fbe7f7806b22d555d60778e9aaae7042401f55718bb21892769ced3128d20b6005882caadb14d4228852e9fdf01ac0d08fef071655b2990cc2317c63ebc9908b6caadb1784a0d8757151e2a3436b894517621e8c2c6875306060c146d289229fdf0e2c7f750a98fca42a27f7c06b1df92f562068fee834301ac0d08aef152a1acc2f0956705e60d9c30c8aed03d62f520d0c06b034245ae1c58a90874306048b541a180d61acc33086632ace0e820ccc1a103310e86a0d83a1071617844cc8a0f15262a0c5468a57150e55b43ac8945176231c463a894d167a10346338e9b184218b43a585d9034228d40588516a3c7176c8f143a1a82a0e84890c05515190e861d080550bc217c4ab68a571506283c4eb8999283630842c69121147e3f243f351218b3a)) (q (ReplayFast.packedGroup 6 0x1e0c337870f0ba6314485395ad1b921d143cd94cd24aa2aa26e4c66f1b9145661798a86a14f166454c4dc98eae251c4808c510ba6253459e88b10b1a1e846e48625268e56b4ad582bb0376261c0fc8fe4895f163425785650a0e143c29d90be895f1d5c4a688b10a2612bc4f789b1153e2abc1ee859d214e1d242ea8bcf0b8e404c20c91591149429e2ce858d27662a344d889ef144e1d5c4a389010376326c14c8fe5214d12be2c68757128e24043c1870f0ba6314414a84af0e8a1df45418a85141e49561ee81bb1936479c2488d16895f16342e98757129a2cf4ac78947120231444588dc90f4218949a381a3057656ac25783dd0376326c836934e9b9316342e98295129a2cf4ac7894514262a0c2ce859f05e6224c3d0839d0c4a1f4c4549254852b1ad49ec933506f20b9c14095c9052a30e44aa47e98d56339414b8e8886d30da43f4916a922f0c0c6e447e986d20a0c3378aa30fd22bac3ba8adf00d62b5c2e98dd1145e27dc4dc891712ea25cc6ed88d9121e2f8c69392c32b9e4e6c560913d1932416437184f30b0a469c3f88c9f0f921fe40e48193128651542e08b32a7370da456f806b15ae174c48b8975121e376c69395cf2b82250caeb8f64922f0da45758775122e1fa4141866f00d61e8c36a8f6502de0c2459995c10b825154ac681af011215442834f6599ce4e6c4a18e9f178311fc8eb436980d60da4a49806b06d22b643ba87e9050619bc54e8757128a2ec456987a30dc61b544a38be313d6288c4d68c5518ea308c5e08abb193257443a6836f1d2e3b225e0cce72b82575449c436997922f04a0d87e90eae253c47a8f63129a2cf44a38be312025434a2485d318a2563c62a959106d2469c1ca955097832f2448b87e9050619bc5e08ae10ba61d5c4a3894d128a240459e8c751a4e573c7b28745291a57044a58ce72baf35dc39095d382da572a7b2c7a30daa339c4a5816f06122cccae091cb06aa1704a2a81af1eca0e0a5e0c7e90506090438787750f460afc3ab8947129a25144a7895117c62cf463a88f50fba3d8caeb95d313622af4a9e91a70b061614882831d06de0e543f788131782216c25893ad20f5575e3ba87a30daa339cae095d3127657562f6847f1b4a4a4ca3155d38eea1e8c5f18f6312020afc2e98c512b1e31548d395d1a6a64412ae7c47f23ae33caad6c0a5013e286c2068444ab3f1034792558d801a33648eb8e9e922f245c5cd4f7f845a01a21b4c2f306ce251c5f18c2310f656441b490a71efe214c0c08179063207c48484afb861e140a48bc06b050619bc57d8aa5156a2b6448b8ae10ba606ec14c8a33137a1c3c2be8d538d5e246c2c087f495f701aca0494030eea1fa42e98afb1ba21d5c4a3894d128a253c4808be32b222ec447a8b3d0f460afc7b18c512b1e563257dc2830cde51c23f4c7e915d616341418afb1aa615946d2856308ee11f403b816102ca420c4a186f305ca0a141134d53851a16745488a2f13ee26e42c195ac95f7163499a86b92b3d0da635583691d11245e5d48d528fd31634141866f00d61fa474f89172b9e523a48bc7e91d3e1a7457d858d00d60a0c33789172b9f15942b181872b9b336428749178eae251c4808be31aa63ebc3f347e995f6163403587e926fe245c2b2856308ee01dc0b081652b9624e248bc7e9001a2beca0d858d050619bc38795cf2b9a26f44fd8ae1154a2ad454985d303761d5c4a389451202354c14c82f303e2224c7f08491122e1abaae7c5650ac611dc626850eab9b1d5c2bf8aaf13be285c4d09174ab9717bcaad95cb00294dfe00e85ed26fd572e37994a899e717b423f83cf19e63c223f4c58d15f61fa400682830aca572c061850eab97369417380712b960dfcae455519332275c507955115191fa657d87e8ab97023c0b88564ab9307f413f82aeab8f012422355c58de60052819c5ed08fe0a8a57dc58d15f61ae499a4d5395c22a948198ab495f7163403593d91aa62ccc2b2856315f624e2ae1c47711a9354e2c693d90506354c59985650ac624ec57dc16d08fa2bea6a9c58d266a0a046a9858d266a0a349ec8b3300662214475894b0b3a167c3ab8947129a564459e95518b0a46729ecc5ed08fe556c924954e9aa717bc0fe8307200e07a436a820d07312bee2f7924900290a561578c3903d607f40dd893e85070a0c35a829515d60a0c34e8a6700d62b5c56f8afb1a6d0a0e14a916b052a0a0c0358679001a56c4ad788ae95f72bec764428380d619e414a9551001a0e2c4578a9106024f64acf85c1050617140b68ea123960e0c0c7850e85071ee423e86f109ba0a0c34b829d1aa5567e599939b0de21bcc9ea9082a737339c4a185ed27354f6629b93d90b6616bc84186f3050e49246e78696a7b355b408c93d92b3d57060b7830916662fb41ad8f138b660a1c0094ce78bde0c1c78948c380c61fbc4618ce6ab6b1b84209862499cf2bf426d8ce6aaa30a545cd51158afe2baa6a3d0a515f6568a356c77516590a5688a806b0cf20a54ab086ad2b6e562a356c06b222a298456989eb14460a5427d870f15b21dd43ac8947128a25445f18c2317621f742c2955118423154371839515fa2c141b7880d11ee160c35681f305ae3ec418d8cb71a8d554603591150eb225443ee894717c62b643ba89eb144626b458283930b92160c9a8959ca567) (q (ReplayFast.packedGroup 6 0x2b1428c8c47057640f2239ccfb150108a6063806b284219cc33a847304522b545698ad90dae1dd4365cc210dae2b644f58a23135a1d5c4a68d8f25fe0e4c2c1959c845308a456e8ae10d961d5c3ba8947128a2f8c5d895a30f4649a42c185850dbe25961ca8a248d972b844d889ef144e1d5c34f8947129a2f8c6c795a30b8e160c38c86df2b3908a621b82410ba61b2c57389bd13f628cc36b87570732251c4a68945129e08344808c231b1e2cf45d88c1b1a4e3fcc6259449080625943a3924317a255ac1ca83930452090c72f95b501de1fe419987e1193e0cdc0268181037a04d45284229860214dc95995c11e0e17bc144822892cb2f443d146cb8eae10e44f989b514561dd421b91752aed11ce035948f00d6031c33a86732842500c12085d3048a11cc57387570dae251c4a689451202308c6c78b3d1762349ca2489650f461634365496588e6512457386d71fe60e6451989fb137a174c3a390012486327c4b282432b6a0e541c987f892cb083495989652ad60c046dd85ef2076551a4b2c6d70b3a167c3f4c7f905aa53da365cae70dae0e6451989fb0f4649a42cf93fd07220e4c0438b3310864acca9c81c9044111ce21c8775145626d44f98757128e25148ba8bb118aa24046288be30ba61e8c36b86e314562b9c3f48964848b2ac421c8ab484872afc21c8ac2818f031c6798aed048641dc1ae8c690e5a1ccc00693db05e62a54ac392f2848701ac0638adb15c6174c121866f154e2bb455b8cf30eae251c4808c9b0e1e1e0c2be81bb0532270451b8d528487031c0358aed08e633cc33c843714d6163456d8ae30ba627fc51b8759128e25344a2894f12a2240459e8c75183623d43ee8d270d9613ec28790772252141c067835d158a151452981bf196e431c2e78135025e067c15a8245048617fc313911309523efc1f046cb818e51d4063806b15da33cc33c8759156e2b6c57185d3128e240469384370d960c04ad893ec9ce30bcc1b38b6d062a07c405a8e79212133ce0638cf30cde2a9c0358adb15de2b8c2e98aed0eae251c48092c312a21f745f18241138228dca0284fb1ce23bcc54a858506c23ebc35587f10fde203c42d82f3275a2384845909f816a037a738c0c700d62b6c239858d19e619bc5538aed0eae251c5778ae30ba62404a0287b91a4e251463a894d167a308c5f189ff138228dc1b7802b1ce22b145b58c9920b247fc279949c9ce30dbc2d785b327120b943798287213e1a747388b04a13f1cf484f869699e701ac33c8437018e29ac57784730b1a2b6c57185d315da270451b870f22661d644788947129a24046118b3d1a4e42947c68cf314a615141b781f725f20c6a679c1bf0b0616142e787ef1182136c43ec4a92b651b2e56d8a6b03ee2b8c2e98947120217fc1eb894d167a27fc4e08a37150235741789031050511ce063806b15b62b8c2e9887d269a11cc54a835d15da0bcc7f88759211629ac4a380cf1202349c2878759128e19bc55389010f06270451b870f19e62ada239d34d10fa031c97986cb06f60de42398b332b8625029a6c87d20ef1e4c396879490fb031c43e837f266a1ae49ec8b330aca574c4a0487da266259c445887d018e2bbc0358adb15da270451b934d1de62a541b08faf0d521aac9f984fb0aca05442c28c9f0fe21fbc428880f10b63fc4179908b275a41dc84853f3818e50129d9c00505fe4e6e0e68e7ca69b031c5998da51a6a2502943ce9f2b9544ce0638d17920a2bb2394c30706b113fe160873c895f17fc5da8d4286d30bcc449427b84f60d4a14ac4e714e10a0e4808c2309fe2382063c369018e45ac35a800d273656da063c0c706d20a0c0358295095e524c35a800d2b6e01cc03a84772b0e458446a8729127217b49f444af8cde12bc54f950d1362289c35a800d0f061c3c3ab8947128a24045d893b30e8e345c5578d1b8f2a143c1ae91329a2f1d0c679c57d1a2d12be35a800d0ba612bc3ca878f0a1e1ccc393818f0eae253459e8cf32b0e01dc1bc82a10d2a1d4468d4e718e8e4f6a68dd41d1e0112be2e987830cde1c3c73884af0e8a1df44cc8a0f15062a143ab83dd0376251c8f389011a3512be3378e71095e3342738c5d30d6a00343ab8947129a25144a78901167a2ec463a88f51ec64ecc3a28e71298616ccae5934d27e61bcc943946312a94d36039847719e645844aa4e7198a2174c35a87830e1e15f468b8e71269a1c9c634534d8d6a4d349f68e9d00e611dc9f491610bda24fa9f9d34d27d9345e64d8b650b02345a9d9c6b5001a1e8c36a934d27da4e6e23b849f0e661e3a9a6c75124ab1a541a587949b934bcc3cb479b86f20a04a44875106b10a560638369050601ac6e482952766543214ac66f0f361e0c38785d30eae251c4a7890111ea31447b1934d0e8a1df414a8a8324aa2a1214ac66f0f360a529a7c30f179d4d3614a95ab095f1d5c4a28bb10f461b8c62a894f11ea174c4a68b3d2b1e251c4808c5107162a0c64d81bb053212ba14ac5d3052912be7b1934d1509031e25793f3095e0da42c686b5050619bc6d285650ac611dc1118c690e4e52c4ae58943018e14d2257c06b06d20a0c257858d1b935624a4944af8b1a12bc3cdc6b5001a15942b187951b4a1e3c28784770e4e3134a588379254912be33786b5001a12bc9fc8757129a2cf445889471202) (ReplayFast.packedGroup 6 0x1e9e3ea8e9f02ea01ac377872d22d61ad434e8757128e2f8c7a987a70b1a16dc913866f246a3ebc49d523595162a342e995bea44f1d5c4a38945129e24046118c7511ea3d8c8ba89bd13f62b8456c8a93154a523456185d319ca38d4179924309e213cc0f883db162945d64a38be31f5e2a0c4a28c75128e2f8c5468a871b922c126ecd4590fb524ee8f58d2c8fb724ec2b247d580d62c9c3ea800d00d61bbc3d987330fb60dfc6ec867922ea16342da85b70b62572c3ab8947128a253c5f18c2318ea23d47b1818d2b0e095c9138d2c84af024412b80771ce3039428742578e6a39c413e8256a44f004c87c80ad26f624fc0198939110a2db482c8c99005644140f884f30f8545d63ed87330faa003403589cd8dde36942b295871399376603587b30fb60dfc3ea800d0cde37642da85b72b96081c0c694991f7f55840488e7100ee05940728509032215140e24e7184fa4d0a6ecc7d52ac21f6c006806b0dde36944fec565139b52c449dd2a50a1d1f6e03587b30fb619bc6b9858d0b6e16c4ae58757128e25344a2894f17c6308c59e8c7511ea3d8c395818d127e24ec0198939110a255c4a5840d19320dbc4c7802b0ba6416431584f30626072ca4e47db80d61d7c9ec8947266a308c395818d0b6e572c49c893712960dbc4e647d580d62c9c4fe87db0cde01ac3d98757128e25144a78be3184631d447a9471253a16342db85b11ec6572ca949059246a00dc3ea818d287602bc6ec87e728120d848ba86ab16da4ea48824dd995c2115c55a4dc98e8a32620c6c5ed08fe06324fec06b112201ac377936119ce3efc0b39551050e4a742da85b70e5653da490c16f1bb230e23edc06b112201ac37787a900d619e46e492ad001a564c03b937f0dde1c3c39a87db2876537cae547db82ea1d7c4a28b11129a2cf44a38c230f3202bc0b28b0b0ad215942c685b70b62004ca9487db0d221d4c177830513fa4ae23edc75f128e54a43ed82b1129e23d47b1894d167a308c48085550d2a0b342e8820d0fce516cac786270c5612c43748411124220a442987c505fe39c456c8ab514d2565c9134e718fce21ec6118be328120d843bc917511c21aac73849fd8fce5024a21945b0ef2174c92e89fd14b5372633c800d00d6551c3d995b11b91551e3af894718464ab40358fbf02ce01ac6bb941d0e5616dc2da86ef2a8e0d74aa88287002e421c49c89cd931e2732aa8c6950ea20d6aaa3c06b0dde50742da85b70e56300414394f7802e5352a0ed29d00d54ab6035889100d61bbc95687a8a7e7004ca1d52ad80d64f641bf86ef200e081c9a1827d253a16d42db8d2d002e4ab29ecc06b26c31bbc1408695269b1a5c6e7929ca46b388c8028aaea2eb1e2c3bc87e6a2d716c43d350e7896640727dfc00d0dde01dcac387330f512d06085803e8567039c6fc4229967a363c36d934705661c6a05fc6a1017e327a063ccad193d02fe4c483171fc217e4281406b817e01ac0638aed04521ef456d8ae30ba627fc51b8757128e2404693878f0d3a2c346798ce51c6a05d454a835f1682033c7a4850f156d3d2606b8b129aa750bc28740bf817e01ac06382290f7a0e2c5458cf327dd02fe05f80c71aa608a25bbc5d316ed33ce590879296ef2d8c58985fa873b139c7cc40bf817e33cc5258759128a2ec44a38c23018e2b74035867304523efc34e8b0d02ea0e745578b771e921d0c3d1858d27f2159429b83de9e931d644a68d8f0e360ad47a44b77845202fc0638fbf00d619cc21b8cf314961d644a38c23128a2ec456e869d26c20e745578b0d02ea31d44f78a270dbe3d243a187490baa2ddc55e85370a162f360c78bcc96ef4b648fc8b769e934d843ac89471202339469385fb03f244a428790bf0aca47dc2e28193091a28921cecadd136227bc513839d1e922a323f5c7eb11410f7e85f850a817f01ac06386750ce610dc1148fbf0d3a09042aa8b0d02ea0f7c3ab86d70ba6251c4a689011b1e2cf46288b631c6a454438d87192172563c6258c4303e207e415984d100c61fd43f883b12216228445488430f92167c1f084150442035c05f43df818e01ac339822919e63efc34e8b0d0ba628ac4da89f30eb6251c4a6894519ca240459e8c7503e2349c71a83df0a1e44a485f818f27ee2afc2b291f70ad2444cada85c50d1248d45478f5909e6439a1efc3df1e932c845e6439d8efa0bcc1cf839d24d245ec690829720390f7e51589b513e629345588a8f0eb6036c3be82f3128e2be4141908b09d613b40f881f906ca3d220cec281187102fe1ef82f10ba6139c7cc890116c607e458987d101fe02fc415819d02b53e663be8f591f3144ce0b780929eb31df47ac50778a8a141a72fc393221533ce11480c719e6354e6a987bd22d62c843c74d7588fe0242679c2291aa635d47df869d1642543403580c70ce619d467987570dae013c4a68d8f167a1c6c6218e5f1ca13efe06387bd0f1e08a272fc3371e0135d66a98229018e1ef43c78b212a25354e11480c7179933ce0f58bd1263e2a325e8c5d319c92566361895905c246fc34c84c30e190a8e1519334845308a40638ae900d62b6c577869f15c6174c4ff89c1146e508433984370eae0dbc6728947129a25140fc890117c62cf463a8d751a4e2c143a287470afe160c2c2908b156e1fc43f780cf113e14241f085370762))))) (q (q (q (ReplayFast.packedGroup 6 0x1b6459f8b010b3614828adcae9073629ea7f7cfdb1fde2b5454e8adb15764fecaf18cdb1af6456c4ba4fef8f020da47ed95331de6174c1b087bb1eea3fbc34f84391f5e27044ff8a37158a2a9c529896712d60bcc72281bf231e219444b88f525020e240f8919124613fbe1c58ae886d33f6c3c08fef2bc20da4ae7867125725764760953b0d3e3ebc4b38ddb1a6e27361c28a5486d357847ed8369257257643c086711d8257a434f9531150a296c4e68a7086d33f6caef94092bc23f6ca9d87e706d2526aaf0cfef0f023f6caf08e50abd3174c547941114ca1de47a655e18f02573cab6853d022e0464296841f08361eac73985330ec6430aae7d5cf0f01394672884370ce2551c54989fb14662b9c56c8ab514d22b0caa085d309ce274416e835f10ce21846118bf1167a31d44448389070e093c5be8cb7228d551eaa39408abbb0e1ca4e55478ce252fca9d87e72a631a7c3388faf0ef2259ca9882f319ed54c62e984e705e6225aa5fcab12a622a12728c6770672577c6ded409297e15fc72843698d3e174c7d7877912ce25846ed8dbd06d139467288a849fdf551c3c095dd0ce23fbaaa3d5e12bb93fbe7ed87811fde551aaf0cda50f0219c47ed95e12a8e4e166d285630ea6088c2f78535270a00faaa3d5df2a8e3e32af3d51315d1579657386d715dd578e56a86d715b5578618183052a71577e56c8c25156957767ed9416ab7f56fc28355db8a86141aaecd52b1515575e2bf95d4a523136416e92910c595756a4d8a84a85b0054a164b97972e1892ae9c90f11b22aa42cc913cab9f3ff4adfc7610f5556de1ee8aa6aa6754cc54a4c259586174c5738a3313f626f455283dd1ad2547c2cb859b115a22ac4808b6716ca17eca66829918494a76009929c9ca32ac454b84d90d3e10347d7896712d2376c6ea890f1b1e30242228c4719a607ac0228e50aa6754cc5475547a81215fc1224fdb8f0219b461d91210f0230ec3368fdb28e954162bf8aee9fb73f6c3c08a93187619b402a4fdb8f0230ec335866d0cbe551cad5958b0cda19ac2e980551332283c5438a5713ae2a0ca82840d0b32351c78095b7147e483447f8585072a3f6aadbc5471eea1cb4ad8c00d0a0d56ae29c8ffcab2f3f2c486559383ae0102aa3c781187619b4a7c4fef9fde513c2b25505950e4bee97d8c669d13259c74454598036046a7fec52d1fdf088c2b14781aa8e559c3c08a9100d617847fe86bb1d6e18647f78983070a2c6434a8a7d0e0e54148414ffdaa8e559c3c0806b28b21c1438390831b4a15942b1816b02c211dc4a1807704023ff2967cda5259d551e3c0954700d61c1c382908304ae19d45488da50aca06acac994a0ab2b2d9c4435593a76a358a722c2d50db63912368c6d104021862ac6ca8f19ea295aac4ca8523da28faabdcbe70f2a1864aa8c2a906f9526655891ed14994ea65368a870faa28fa9b0d0b30aca0aa40c480768f034d8412b87810cea01ac2f086bb1d6e559c30c81eb13061a54383875f128e308c8a1894d17e22c643a993b5243e251c6118ca2a43f2a345478a5705ba487a8a1cca321f11e069b087812ace3fbea4c90b306fa06242b2478180d6551c36a82570ce64d843c187990aaa15946d285630d161a043a9800d0f2a0bbc065835d2286064c9d493b5011e07243ac89472af61e04aa887430eb2251c6118b8d129a2cf46c7908b293652ac1c2838701ae454453c8fef14e555eeabd85068f031e04aad5577880626faab1c48d2b295546aad949b070a29e453b955114e5556e5458a8d150a2a1caa8c5d324b9551e3d7806a8f03308c4808747151626645468a0f150a1e042be924320021f4275bc7051d6d53de2f087531b4a4ed29f9c01527e5487e52b921f14d9537e14f8b18a59f4b3c047549d8bb2176c3e28a39207a1462a4cc2031ff9516612b891f00d5507623e89f4a6c34d843d5806aa80f104459f53d9a1f2482c7d753a98aca06acab6520b802600549058938a6c3095c3df49f188fe4ed212bc25700d6198cab389f0a69b1b1444853439666023a956c6b32ac53efe2f0955a93e3178437786b313e13d961b390f88f4f0d8c1c4901c8dfb1a5407d861884af095c3d3806b283a380437e872d1c191bf614386fd269a49224fece010dfa1cac7b242a388fa0a8a12bc06b1652095a4e6c2f906ce37f239ac4f30b362c02399ce9f2ab5095e3d38aeb280e01ac37787a900d61e9c3778adf15ae1cb44fe890d0e6616dc2d88e012b96095c33c872d0b6e572c006837f040e06347df425795821cd4396866f15461034623820d059a09f49bf82568e671cb4035800d0e6627324fec72d001a1ccc3778a9118460634ac389fd0b6e3804ae5825713a2299a12bc7330e5a0034ac3837f04ad27f60c6800d0dde27f237dc3010df5472651395ad14251bee37d91c8a53b005400b8938a30b461454e5235960218aa913ca7f15861f54528518595a62ab422b8aba86d32a5c54c84e706d145ae36a86fd015a0054009801726f624fca668938a10f2abc55494cd152d24ee61182f306be0e2447091ff23091f560df87908f4f1f5474f87a702ce01ac377872d22d61ae435a869d266a2c2c2b4858d0b6e1cac23f8dc91a5a005449d89390cde2014843493b9a5a1d5c4a3894517c631d449d4dc999ce024249dc0ad26f600545828dc9127d) (ReplayFast.packedGroup 6 0x3b1c0c385e11b4a1d4c5ae81db0616032c0648bed2bdb10bc5d255ebaada1eea664c4f31991574e36b95d2aadb55b4af055e983d6350aaf0c5e10d66184c30a90e3a88e438a3b9c33d0ee5577e3dd8770abaf1a7438c559397e20922abbd43329fa50cc5498ab5158628cc4fd89bd0f82061c61d8ae71a1a1dbcabb95bf14a215242f08da516ba437c4a595932b9f0c0c19655bf86be0bcc27381bf192e0e241c3886110d2308c63a88f5111238741d68afd05b63f92abbd433257155b62f086b32237184c30a9447040607fc88d550f9bce543aa9dcdeb0f6a3d542a6550f85b64a5aa7bd4470f0344943c0547b8a9214a2a19c7e70afe50cc3e085e11b4a1d4c1819441860a2552a19c57f2935505e0ed8614a4130cf44c543198bf20c6286dc90f231e311c0f592089ccb2ab45588e6914b51f06a1987c1156a3994686cae715263434528833b257134361af82f3037e036c1c2831514fe308c19c88891a1a29a2732c7c115b22ad486d9433030e1dbc7358e6514a139ae57085410a923092732ca9306be0bcc56c8ae115ce174c55a818701b606fc1c283150f5e29fc433886918461b5459e8c1b111247b409a83ad01de011416782dd065e0ccc534935b060a08346e58d9f2aee18a23e0d4330f8239ac416c57f150a2ab4a5f833929351f06735857f0f82144ca198555150a26844ef8aad15620d843bc869f0ba62c1c179941712ce290c6ed8865112e464460485fb076a20b23e0d4031cca1de43e04e65a866061c2bf8a851342285c4ef8aad15522ac4a5f83610ba62c1c1798e451b7a259c4b58e651bb6219444b88f51486302427884f3195a06fc0fc81f10f8a0e24885903d0b9d50ce61d90daa82f061c6054245848a2ab2a04c57f1ea14e762a085289ffb28e428c478181f61a621b4d3fd2919061e3c08369073a2d243b0850b0aca141c0c38b0d001937fe3d88f9a873b0e743c083690f6237fa5b4cb691a850e761b48781073a19947fe8d458cbe199c33295e7224251d436b8055150e295c541840d0b3213646a25349a27224a438e5231954e29ac81f8a52a14f381c62290a724622a2a853c23729e531165478ae915ba2ac456a877d0ba64d221ced4f50f02502433883691ffa3f6c3c094090ce20ce49ce92190ba608dc5628aa720562adc20683dd09b2362c81788ab01de2d9c6d28b6b204a311211bc5d30dae502c1ce83dd09b208dca20439d95062a64853839ca8172a5c5548d7b210d50269ce870f0f020da433b93b92ada14f408b85630a5a0f248658042a773562c95ad1210e1e174ca37805528ea26645078a87281a275c52b8eb50dae16646d4841108264ad41ae87950d3a56348db8d36a56b166436b85810afa4ee46fe86a325694ee63a382f705ea1e8c3e489750fe21a8c8d8539d8f024e74338866d15622b5456e85d3151e2ba43be82f30f020da49a48ffd9ffa1d846ff5349957e4fdc9fa9348a73b1e049ce866b2bcd3d362e98f4ca73b1e041b493310ced3f6ea498ada9a5f3bf454a49e5870a0e2c540436986d227946979567151a4c14a9b4d2fa73a1e041b48ae11fb62b745468ad30d3e3ebc4b3896910ca363ca2d8671153e1364697539d86d24866a868ae2942b035c90c49e5a8060da63c0836913ca559cadf8a14a60b17846d28753276a1f6a50aca1525722854aeb522b95ce0b7452893b91bb348ac65b4a158f020da44f287ab0ec61ebc383870529ee54624f2c78106d2199450a95ab13c928563c083690cce19947ed947b28ea17846d294330ea527963c083690cce53e222ed50f08890da63c0836908ba14e44f295cf2816141a4f2c7811fb62794338941693cb1e041b495ab08bb1e047ed8a150ce2505c22e8a9315b229a4aa092b915b22b9c4e882dd06be219c6118bf111122c2c3d587af049232dc3b18707041a29449ce8d2c88bb3f6c3c08a1506d2376456a95d915160d9c179867114c2150c18e95df12ce25b416e88650fba0c541d68cb7019e06cc52489e50a1a11740a74dd98f023f6c1b48a150a8619c46ec869f2812295c1b791c11bfa259c98254098f021a7c2e985431f5e259c6ed8fef9a4e141a6ecca8f14ca376491c4a15942a2a947ed8ae706d213645618a9305e62b642e9835f1fde53344868913121e240461188b3125a349ca8f87190bf244ac18c4fef9cc23fba50ac3691fde3f6ca04953b142a5762aefca8b1f5e376634e95b0942b2a7455d840d0cee09047308a1518ce17443a98303060a369449c4a1589b22a2c51189eb135a2434489890f17c622cc47a892d0b0a285421f84450e3a42e43f7929705aa3764940819315f954eea048fef2bbe54eca6d482d83e220b2a9dc69f2a761a7c7d78967121e3984a6694baabbf502434f8fef1fb619dcaef8a8715323ebc26c89691b1e34baaefc31d0d3e54c4a9dca8309b239846ac94ccaa631a7c2e982410ef23ebc4b389691bb6243c11492a11812563c17981f1112e13c427987c90f8a20fc110862b0c4e10342588a1307121ff2a04cfef1fb62afc7ed8ad50ba62a843c083691cc2533448689011a4e1594283850f0a8e42fa7f7cfdb1fde2b9c56c8aa515de2b0c8adc40d1af6312a7f7cfef1fb654cc8ad923194ee0e6c56d515b9c0e3bcc2e9915b0d3e10e44e08a37158a2a9c5408faf081a259c46c890f112e319c5b584f109e6)) (q (ReplayFast.packedGroup 6 0x2742a5ac67125bd38c61ce87711c624cc45495429920248a2718c39d0ee238c49988f6c9c630e743b887b50b6e16d492b8e30a5d30d7c1798c9713a228ea92bc7b518d138c67068d2c9b7b19ac2a48dea8ee31e0c3f394090afe16d43bc82f324ae2ac45548e450ee21784a7b954908662a5c20687532936437c1818955031a26fc34e83d11c623eba416c01b003a0c2a3b8cab10f0620b455694bf0d3e36f4a1495470a921dc402783d10f4a119423492e90937126c2714e458b6e16d41b0858d1486526c0df8e45155a178486f8eef2a1e2554a5a818d2a921a746a6c5cf1a9a3ebaa87c3030ea552d6332895507d2005c7dc822d06720cca722c779160e1a7c722896712d646c443288f503f252d2a7bcdcd293552d64ef89a1148606fc65683892216173a92bc7830fce383ca044f4989e2104468746219952188428f4b8f993e495c3e1439d81962b7c7a485d315222acc1ce8b8f0afe52d2a64cfe5295f1a8c0fc8b629e93032c559857f01962b7c5608a91171e2a8c20685551566139c4fb8a2f13720e7457594af15ca52d41ee8d8b115a2ee428180d703023d22a5acaeb22362b5aa57c0cb15222f4ca25549d8e925272a4ac04f299151eea4a852ca86b4ed4a5754338b6650d294bc0a1252d1e6e361879aa73f0c149cf503b860a40ea49dc039127502fe35180be932f2fec4cb48c39ec6230a7fec0a11ff94f46011950e93474a844d14cb98d5632e2716d2a11c5936c62d48db098ef104c63b4b9f89862e7a5ddc01717754a5e0119296a71f1c2c9c7414b8bd6052a5d6c98b1759329e2dc8ca6a70b176c9c2520b802e482a9cac01d27a14e2e20f938a82934e540a4519b803a466a10ac2f3042937263838dc88e571cac59942138bb6084aa15c2f329694ce6156933899c717ac67150098bbe402281cc5e520713fae11c8fea9e2b17bc78a46d18bca1b42292c4c50a4928662ef8a18a8371e64a0d522d878a48b2a12c7ef193e2bf49c287c2a56b42e41f1429185220a6465985cb0e3d34363ab89471846328c0f58389129a2cf448082f306be422c06e80d713c6286c4d2900b102a40b455d4815a4862ddc0f886a1203a327c36c88150f852f0e05080a307592e3e5c78d0d0196061c4dc89f7145e2b7c5598ac109ce0bcc1af8581256a17442e98ad70d76185430981eb07a20c4c430886918ea2f0c281838901ae57727fec1b90b963ff29c2c6db0436189a95ac555214e178435d86152233184c1f99360a14f2b941af82f315662b042738adf145e27dc4dc8ad71e92035c18a886710c221a45978b3d18ea2f0c5be85030712429c5b186a320164072853c1f90bf208a480e4f4989ce3d244338861165e2cf463a8b7716fa15f41c486a3193e1fe4805c6db0576189a7a4c35f05e6139c18a8df103f207c47a4857d193e1fbc45b87c308220e2440489130c56189415d8ed98db22bf2404c8dd101214642cb846c9a1b1f9c0658d0d0f7e0e2c2bf87ab15dd34363df87ab1ea12e3e06581870e1e34345e986b5171e26645078a8d15222a14543940d152a1d6c2cc8947128a24046118c75208a14642c0841307263b6417a82f7072a28e276cc9d7141e26643c18ed9151639b40f58a109db33b6492180fd20392e3e0658d0d17a61ad4387818728962e3c7a84fbf8ba62be25c7c78305e60d7c3ad89471202308c6518b8f062a400c0f580d71cda0e2c57189ff146e3b6456d4d0d8fce0e2c6864f998d663efa76cc57d24863f645bb4d0d9ae65012193c2f3064d31162bf8a50864f15fc1af917b15d5032e0c380cb28663114686832722363f6c7cc951320162a345428a830dae174c97e869d0ac615943ca942b1db1402e1c58f999a1a061c0659433188a0c9ca798da5204a4e12193c53d0a5e14b43b785630836378423b83270702402c999813b1903034c2b243278bc21aec88c875301920c9c0ed830a988b34340659433030e3204853911b188a543411bd5770dae08dc55693fb153a139c6c28a8b0e863e6288dc5e10d76184ca7b8614a14f320468680cb030e429c0f7947b1b9a50920f7c5e10d76184c30a81eb07a20e2c5428a87147e036c5fa88d310d607ba853cd0d019650cc0c390a728f6562c95a95e6a14f32046869433030e544c8538a8d136227bc5138aaf157a56fc52550a7aa263f6c2e986d7071626645078a8513ae2a1ca068a3f0b3206fc06d8da90806104c2b18de10702118c0228135103a20846118b3d1376310c1ca82bb2039320668680cb2866061ca3a95ef28f632042f086bb22353206686943315d2061ca3a95ef28f62a9c26c8ac515c6103419e902b156e2b6c85385d307ba362c81788ab1b4a03bc5b3902519013b662978ed90a693e4ea088abf149a4fdc7c955f1a9d629e2a03ca4b147a2924a039346834314f429781a10a5957be55b956d152955de55e82371575311654782f3188955b656289c113fe28dc52995bf15d148c69188adaa8674cc40654ec78f6e4142686c0cb0a671ec43d540cb819614cca1987c19a1a2ad2299c5330f82061cab64533aaee1f040c3853d0ed214bc296841b1d8e1eec2b185e10ea6032429981db0c2a57ae34087ae9d8f55dc29e852d08361f040c3852f0bc21acc3a986150192076c29940cbaaee1f040c3876b1d8e57ac06587c10bc2369486f87530606367a065d5770f82) (q (ReplayFast.packedGroup 6 0x3bc07c8a811a630c046985171a3da45c4802492f886e09043aa81ef1bb6236462893a32a1e166482286d701de139c46c85d3121e2df41208625268e083467594071ec624bc8a85407921e4b44a034ceb860233aaa87ca3725a2294aa7bd445043a1ccc3aa81ef297f54fc18093ed1de21b0423b95c322c2007aa05c22d28a94ec63999445043a1d540f78aa9155e268450b89df155a2adc55886d7281610dca258a5b23fa0b748dc86a326a6222c496871d072a0e4c88581bd27614d4e36b91b90d42174c6ed8849121e17fc4e18c4b2b6a0ec41f09353113546e68dc8d36a96f06fc0228132a8970e44538830106724fb4778832f122e11dc8b0803ea88b08743aa81ef28771ec4679ccf30f1d4b4640f88651b71303e8f88c0ea4af0b5438d4c25807600dc01c91e0843b1ccc96887bb043a2b0c5708ab5137a27ec51995e515b22b9c57793fd09ce174c2c08c251b523f34209841110ca2364487925700ce310c3a38b3f1eba3d84a5a8a512a823482968c75503de4b44a04cb0b1b924ee469653f3a7724a746e4cdc9061205bc93c53b982da35dc9a152d18afe4b429a1c0950b6e4bc49a153a38a9214a63388528a5e311fcaa752d18eaa07bc585872b1b9227c42db816d1b4a4b426e4c707050e37242f6847f0d354b466bb89549f9b174c2738da9082624b42be8393072a1fe47e68c9ea4af174c3d189751bb646ac44b94af0afa4b4210ecf8d0afe0872853c90f05e20e3c44b84f109e628e43e486250db21ff2399c75503de1ccc7cec7b700c91cce7ce8099012e1d540f7847d0de22d64a2a85690126059c2f687329f3b1d540f78f9d214e17140d681af1aee43ac23f8ef721d30c2475091cb1b0e03326bec301065e35f419a50a79f3a1d540f790a715de0e4453f83011de22ccc4a58ce721d235da853c57f214d43a60b695c4a1871e8c36a8ce6a14f3e747c687750eaa07bc554906b06023bc4853897317c62c1434e8b332872572c1449356a14f336c36a8b3319ce2552835c39114e13e7609087b51ea630ec2db92f127e53db623f8289011d090e1218aba9ebb52dc53f4f5182025112122c245156d3bae3bc877d15dd399e138826d058608fa728c4bf0ac534be2f090e8873b2a045358a5308e6086407c8eea83df07bc56f8d2f0ba62b5c2e88a9115660e74a2585b50b6e38043838e51222934be0f78ab315220e74a25857f0b6a16dc7008aeb1a5e1c1c2f08e518d7652a4a62937f1286437ca504e45a05a003430c4e31866e4e8a697c1ef15662a442aa944b0afe2bac5948581214d31fe33887688803325c52441ef873a10040f78d2f243216d42db8c7e9a5f07bca0147c18e921d0c5778f9d15cd08de1f180f31eb907be3e085d30e921d0c2c68237150e2a545458d2f151e3bf46c28a830cca37340f787e69a5f3b1c3f342378f8234bc02a946f0ba638c47228e67046e199c88d423795b608dc56a4e4580aa55b47ed866703dd38c602a946f0ba61eec722948f0cce3d544f24d2f8f824cc4a0494fc8f8316dc2da87c10f62174c3b88013002e00547cd89388f8338c4697858d0fce54a472285d30afe1f0456c4e458afe3d42718cd2f0b6e16d492b81211a8b15fc6964d2f8b6e16d42e987490ba21d0c2c68a85155a27c40908ab11a5e35146ff8ab49a8b27c40908ab10e0e2aa4a7b9549152e530c20688d711b62f8c4588b05087e1a741e894a9298a2c92697d4bf1c8a2ad2200c39d08022a34697838b15c534be2db85b5155e15fc5708c7f8f6247ac056447388e6294a4f8c013002e562a3b8c7b123d510061ce87711c62100454989f118fe2a5477e833b1a5e35144c5911a9a5f2a545478a93046e399c9dc4c7f98fe2a4a4f8ca8f0ee22a4c63f8ef9152a34bc4f893b91a8a07ba4f8c5c1067227c487c84c1122e15a40108f0f065d27c60d790eb13e20cba63fc5b50b6e1ec48f590f888030e7471884010ee2163463f8f6d00aa394473390c3157e2b148359576a1870e2c5748aa71ad22b6c835cd452235399e2a4804f0ce23cb42e281af0352399a728c38b2ad931fe1ce8e3108021dc42c685b50b6e41ac7288ac30f6231fa728c4e71ca2543c19d8dcd21861ec473595dca18710cc696948d11b6430c45885e12a3e437c1e889bf2875543e27387c10f624044a5d8e6b881a34f46d447c186be139c17987c11316523446b88db184622c418a85012a3d3946a878e510f623d8473595dd08ae236447888db1162363c2068d6909b2288c2be878f088a173c34e93d119a557768f594298026005c00a893e9cd72b5455083dd08ae50a446b4e5186762b647288e6b0edd543e95c87b1070a47ac95f506b873a1dc42db85b51c6210042c68f511bfe1ec48358c7fa3d64dea607cc0f18fd41ae3d8906b2a1e5774af789eb135a288cadf8a48abdf4ba44338869165e2cf447a8c512b1e3d8cadf91eb24c5577656a8a6526273d3c91c506b86be4c4c179906b29da0d7c63f8a0b13a656fa7a8c9bd14662b0c57389fb2b7e2942200cab11ea21dc455a8aa90b1a1ec4a5f84012022552454b840d2a8e296c16e8d3d2691551e19e8e46880352fc3d885b70b6a551c219878f0d8210044df91eb0026562e00a89549ef3350c18a81f11ef1551e7b0949aa97f1ec4a4d950f297e3e6c556550f867252d42a6876ca97f0d7c52d94e7185a) (ReplayFast.packedGroup 6 0x290c6dd81bf14e20eb41c791d49cbf1fa472f8a5b05ba33d438e9549227a37345388eb707222ada89eca5b05ba1c7426b8cf50be2539c1b5836d06de44f272fd1471cbe2ada8a3ccdb28962ad272fc9df13424d2c55a8eb725fe1c6c38c858505aa442c6e48b0b032627c26d1c75503de08743f4884910ca21c46ea88d9121e368c3aa81ef155e1b5c55b934b1d6e2ad42f086d90db6397c52d82dd06de2abc92c9147152e334c49a93190fba43ca98cca97155e530c3a48dbb2ac9451e0928a5b13be285c21b8dcd14e254041c791470499496652d82dd06de277c4d08a4329ce22244468be31b1e1e2c2c2871f0e8a1d1c2e3851d1f6203dc8854e5f8eaa07bc3338aaf0dae2adc6e485e10e1e397c19e9209152e55242068445087e01141e893750c2e075c6dd823e9cbf1b546dd8e17148629c41788f250c46496271ec3951cbd368e10e875503de2abc3f488651b462adcae98a971c7a19942f086bb0722184c53883f32b5d32966528ceaa27b285c4d093bc9c7b199455b870f156a1eec1b78cdb12e625ec5f187dd1d921a742f0861503d6350c5388dcd296a539a6d1c7e926962ad475b8da31c793ff62c2858323a9368e2cd859706de243c4ef8a1713423ff4521913d14b60b742e48da2a27b199c9048a972a9217842068c6711a21d0c9db4ffd8b060dbc0df8da30b0a47526d1c71b1b460eb271ed34b1d6e2ad41b7890f11b244f454b8e3d14b633d494489350e861f7431394e71b9a540271ec90f11b244f49a58ab506de38f42c293189d6f1a742f08dc91d6e4ee44f84e3d921e236450b89a105b61a9c97f8e3d12521d0c3a291390c4e14745be8411041a03bc59f8ffca6971ec4977531986de160c1208a97103e285c4d085f10fde1fd43f18839009a4c6453883011b9a0ce4521832f037e547298cc90f10ca350c72e81fa8fd32ac47638ab50fd22adc3ba85992632259c4ba8ec907221a74538818d0bc2430c86f9438a6332ac47638ab506de197c43285e10d6618540f58d4324df36ec5384ffd99d629c23f4c1210f6a3d4c4f887338b6e1eaa10ec733288a08743c1875503de4ec43f48adb15a626b44f58a2315764fecaf18ad524de298416e8ee7125a1c6c1c8869d14ee0c049f68ef108ee570c8b089389dcf0b742c084e710ca236448785191f163b9c4bb897b1b1e1f7438e871b0afa4ef49a88fb107260bdc7fe4ee788260e541c987a315fa1d1c773526f872229dc180833927da245c778832f065a11dc49c9507281545062cc85d309ce36a420884131bb6236448794af228253242c090452b323e2c3f88afd01fa1f225dec92d0e3a0b54ac089c3925a23c44d9cfcd0b9d1fa639987e9157e2af4a228ac50dae08743aa81ef136629741c891b914e61a741808ef127da255e23b95c312ad26ce562875503de0e44539830106724fb448b8ef108ee255e8b089568fd34ec43999445043a1d540f794f70fd226c44f78ae30b3216044e18a6305ba26cc5de88f1125a49bc2be8cd30dbe1b749a54bbd87ba07dc6ed92c921a6405a4d9ca6305ba07dc57185990b02289c4f789b109ce2ef444588f112ea15f493786df0dba4c649a585fd11fe241c4848c751836213c435824f280e012c06d89b313764072a03ca2713de26c43f087e30ff21fbc0dc836b29c94d2e35187112b06289298ccae30e8617446dd9568a4df24b416e83950e3a33d41c986a322152ef616e81f709ce376c466884910ca23648a08997049e146406b80db00961f843f191ef1bea0ec42ff49c395c616642c089ef136209044e184d9177a23c4496857d0b9e06e47e686df0dba289416d86a319a53f361d5871c977b0f742738ddb119a375446c8bf50a06111c82c80d700921f848f787c3163707c45b249c395c616643aa81ef153e4e8c525917101f203bc6988a788fd353dc2e993b109ce511410e875503de30943f48bbd1386166436b85811ad22c6c628c8f11ec63f324e1d319086e270a5decbfb177a314258dcddb1092314458d914fa29e281a58dc90f1886083446c904501de0e4458d92d114aa28ec770c30106760cc258dc2dd2695270e2e984e7184a1e0c1a38555138228dc53582dd2696222c49689c30b2e166c58d86db15fa49bc2e38de696370b748dc871d0d3a172c77049c385ba4d2c47881f70ba6139c612858113861b6c36c8b1b1a6e4504a5787110fde521c2e74b1b91fe242463a884f0a32188c12449c38b020b749a5892d03ee174c2738c2523723fcc38e8da90d46134420887ef193e1f8c4638b1b108e235c48689c3049e401457e80f700952c6e47091a316354d2e0fb85d309ce30946ed88cd109221948a089972992093c06d934a8fd3174c9d884e729ee3094a22875503de1fa4a0388f12632166436b85811ad23d8c4ce8fcca633174c2738c25138228dc5538d69125e165c2cd88ad115624045b394c916d64c64a6654078ba6139c6ed8dd511b2243c62891c916fa24bc55390451896310c0778411041a2cfc6758a6e925f10346c547e98ba64ec427394f7184a51143aa81ef086e24bc478892d27461fa42cc86d70b023d8c7e687cb22e226323f4c2410ba6139c61289c1146e294c06d81bf280e165c2cd87e90db62bf43fc87e1009a04d440e91a5920253223f4c5d309ce30947f991a50d4616042cd85970fd2327aa03ca5322e2)))) (q (q (ReplayFast.packedGroup 6 0x40c21b83b70a9a0f646f58ec506724d2c3338ee70ffe20621ecc3690fd606fc94084370b0215fc577857d1d8e2ba446884d9228d0ede20686670eaa07bc19e83b72696551c3da83d91192233c5b38c75227222c4870862d194a25242cb95ad0f962cfa1ecc40d09ce2fec2c08bff0ffe244c45988dd2b5a0f648a48457071e165c5fa95268fff1034633862d0ffe0c844a447ff8ba2236c2bf87ff15cd2ffe273858117f61034652891311662374ad683d92292115c28f85970b3603bc5ff8bf589b22fd2652c40d0c5a083468988198afe29fa1dbc58106d2103421b8667076e2a0440c8913116623741ec8457071e165c4688ec7188b15fc46948d1946e27fc4e08ae923aa382a40cca37138210348708c670c5a206422b954b129120662e888db0afe2bbc7638ae90fff136446843b78eaa365c0f743698b32370c98341038fd20874120815b12ea24b4478875503de0da4092883b020623245b38c75076e139c8a48599208a0e5428c87a31ec60e4c209874307223112081c75503de08743f4815b11e224b44ba836910760cf43ff8b1d0b321e8c3a1810311b62cf4313820d1a26482453743e394fe373455241038eaa07bc41d8b1d0b320e4c1ca812509ce17c48a48ca5122622cc93390450a32104c20887f30ffa206444f810301ae140c2be83e2994b139c8a4812504821ffc58e8599208a0e5428c87a31ec60e4c2098743188b021c3f9862710862064110800502052fd68ea871c91a70e44577483ba6964824a3843698482139c62287eb01b606fc1b488c911a62d9c63a882510d643848a4907123da04d4079804d0fc21f0c2ed82f50c4e072c69043698fd606fc06d82410be20da446d88df167a20948708ca48fd7294c1c885e11b7628f21b4cbfb0482139c2f8836901b606fc5fa857d07a2397c70e883b1226306c09a809f009a1fac3f191131fca171ca7493f6907706fc06d824109ce17c487087eb07c604d4450881d1076308c7708da322922a0450591f907261f4a770c2f11cba325c690836b03f50da6529839106d131169a58c451dc2237a622d34b188a234c770c8251dc131169a58c451dcf244c60d8ee18afe4eda622d34b1dc2139c8a485f121c2368c622857f037e2fd457393b7146629fc70e92b510360bc407c889b162246ca770c1210f6a3d4c2bf87331a5934c65fa80f3263132965fa81350afa1faa58ecaa71b9a2a021dbd209154d0da65298a3d1a62411211bc33918f5056e48790e10fd20da411b88d91baa233410e85f10eaa07bc1a3855517f632947af8ee702b6103422b8e9b2b5a18b42cb859901de083459f8ee11501056e2f88f5f1dce139c46c9149119a2fec2c0890f21c23754424815b1f26499c16e8f8b0afa0edc0258b1d0a054386208957080971f8464f804b03e6093a1dbc90f10ca17c41db83e321c2228417b8fb100c5499e8e48dcd1415056e27388d9229223345fd85810be20bc41c7857d02b6140c06b940724ce0e4451b5407872229aa7afc4e711b245244668bfb121e207c06d81bf23da2fd409a857d01e60edc7af8457190a16645354f5f8fd63e2c7af4ee7919a15fc27388d922922fec5298a03147616647734ca58fd223345fd8237121e23646ea875503de3294206845718ce3a6cad6862d0b2e16642ec80ef041a2cfc6758a80994b1d540f7821d1b2e08743f482370eaa07bc65287ff274629ba3ffd20907222a9a0adc90f1cba139c1db850107c63d7c44d80ff0ffe209c0ad4ca58482243c46c881f119a17c465280db037e2fd43c881350afa0edc3f5845718ce16642e893b19b762a023f5c04d0fd60f8a652c90f11b2294c82280ef072228f46528dba9df7103477d42378eaa07bc10e934b06d21c3c3f493b1146626f443885f1280e29a411b940b14fe499c10c80ff1951502e48788d906020cec6e6832f2aea2a9211bc90f1f1627ec4de881f119a2944a6580db037e47b42be83b7190a08daa03ca33137a243c46c8dd5103e139c9db833d24122a94a46951f081a3a6c2cb83b70c5a2cfc1068d1314fd4ede52880db23da489c698c0ef1a614ec62bf87e8a4b30f4422150e18be23d7c7c58e5d1f2729646e68a54876f10441db86249b470ce46898dbb041a43825ffcbff14f50da63f4925911b2139c10e83690fd2139c46c9149119a2fec92c8da3121e207c10e85f10afe3e4c7638a4d281e52649fb8a6501e632648898f8b263315f47af4f93919a2b9c7c994caa4b31d540f7821d2696368c3f492590afe2b9c32f8dbd2bc1499e4878f8b04320e3c316838d147149663aa81ef043a1fa49a5881f0afe2b9c52881210f6a036c8f68f53244e44f60778d2d02da35f27c9c3d11cbf197c6974da39cbe08743f48da311b2139c1b4c3691d8e2ba49fb8c991542373475bc39114f50da646c84e70afe2bbc1b48dcd1aad368e3f48e5f043a1d540f78eb71d8e15fc6d14eb7921e236440f8f93293236ec0778ca58ba232926d1c667119a2b9c6d194ca9cbf1fa410e875503de4d2c72f95470f6a549a72fc81f0afe2b9c52887b501b64b849134da387a234ba3f4c21d0eaa07bc55787e91b46222c478892d12ea397c36c86d7156e17849a58eb7156a160c2c2836f24b244f452d82dd24ce379a89ed209227949664ef8a1713422a5caa48cd323aa06e48a3c59b0b9d44f64ef8a171342) (ReplayFast.packedGroup 6 0x30ce19c8e4091a30914065858d00ba30cc4688677220231e454a8ab705e648c263ccfdb2a2601545418a5726aa28fa468c05d048a032c2d985af06722344622c5271efe0cca468c33900ba091461980cb0b1a2f6c3b78c451fb6234454a8ab715d2294c55382f306be06fc26c8c970b9e23d443448d1aa2623445578a850efa31e2468d50d11a231e636b85d30f4625d46ed890f1a4e189420189bf28f523463a1877d1332275c5078a8d150628fc36b80db11a131160888e309867178435d911b0ea6559c1818619201e2c925ffc3391c8d2fb64d88a271b72292a1e3c465078e33f25edc5af0b660054a194b53860236ca5a7c795093e4bca1fec0db10d903b60b78921022e03341aa818f01d90f8e61991ec86b347b451e424580ba0f8c1fe8245156e0d641c8926e87fb15fc1fe4b1d8552082a4a0c2c504dd1fa615683828d8f0ab436843fd87c601741fe87e915b22b84573925b14d257948dc869d0d8e17b42f789408d8f0c0402e86c712820a24aaf88d50d2a082c23e870d12b30aa473f4941ab8254e2490c30106763eca3f4c3590ea61fa429e883a86b333cc3a888c502de25245f683591e262482462c5ef0bda1d4478380411282024c01f8091011e1d9419894ac8fd323143a982ef24621fa41c892d6918b150441d87531de217bc783810b02de25242978bed1e2630e21fec3e300ba23141fe87bb15b22b844de8aef146627ec5738a510ba6579406d88d1154a255e29e8c7e91a30f7426c92fd0d4616045de88cd10ca2f6c05f43fd99e601741f188d10ea217b42f783fd0a7a3c1c0b7835512934bcc23b916087fb01741f188d10bde17b402983fd12921d94783816f17da13942d689570a6214b461c81af050e39ca4a4c5ef0bda1d444a4816f17da13941aa8957a5e61e34ac349499e0e0104048876126e923464678753060e20ec3b087650a7a014c733895b041201c4361948912b246fc23e955d04dd233e1808dbb06723bc42f788c998ae00fc0208330918b0904092833d118a1eec56c8ae1137a2bbc51989fb15ce396c2e995e5154a0f7426c92fd0d462ef46ea8447265a0122462c33d0a821dbc338883b0ea63bc42f78f07021605bc2988bed085d20ee18383091e0e1fa623f818d23ae2c321f1c5e11b760f8c8358ab687c715fc1f18c6306120c1c4a5847f0bc231e43f4856887c70f8c40cc6bb26051fa60b390228df737249dc8014848b091455746d1969e1b4a363c47f18f118be3638e3887c7178435e847718f10ede30c839d801a185210ecdc902072c2c9dc937a80bb0174a94805d043a1d540f786bb216606344ab92f280bb08743aa81ef00ba040c0a1cdc9161604f69dc80ac82071d540f7940315c63b1c1c88a790602178435d8ef121be18bc23b930280bb1d540f7821d00ba040c3f4813d0afe050a1b4c069002e39cc95f815ba5ae0cd20a1c6d502862b9c09087b516a63d4c2db8d2c828727ec51989bd0f321b5427383470aaa1b6c36c85e1028629fc178815b11b20e3c3e988c5112e187ca4e80ff0a3d056e2f0814314fe056c52882f113f628cc4de8e1706d229a416e8219071e2bf47f28fb103e6564c433436991e2090441d84d9081a115c2e788db03720a7e45890a90ff9056e07c8e1722e1050e18090df1de2339c4a5413d8fd215fc3aa81ef043a01740818aef0bc236ec6ab41038daa178435d81030d261a54a23828105122c92081c6bb0bc21994368861280bb1d540f7821d00ba4d2c081815b125a1fa414f83690afe10349a584e714d2477c10c8fe314a218b457389130cbe37ac09087b511ba3d4c3b584571a5a04f40a1858d1c950da62bf843714d229fc7f1836915cd0a7e3aa81ef043a01749a5810302b61fa414f857f063a26f453489fb154a19941ce8ae70f6a36f419f876a873b24b44458cf505ba0e3c38e85810b9a4d441c6910a853f087402e810302b624b444587e90eaa07bc2bf829e86d3197ca9d429fa69629a45528a7f07c61994528829f15ce1ed47a987ab0b6e1bea14fc2dd19ea32dc34e835d0c62260c736405d843a040c3f4815b12ea24b43aa81ef00ba0a7c1b49504853f0edc26c83690e3a0b74535405d8fd2040c0ad821d0eaa07bc14f8c4512ea0e74a82805d0b32336c5738a7f14a217843598f99249244f48b8439d963a336c1f1405d92ea24b4445805d073a2bbc5358a5307b30dbc7d5439d925a45444ba888b0b32336c1ca83930afa270c2c089bd13f6294426891d522160dac65b405d963a336c02e429f8206056c3f4821d0eaa07bc1db83d9072229ac16e8aa705e20c7449684e70e3a0a7c2e3839c853f24b416e871d099a33d434e86650a920a7c368c3f326050a7e85e86130c3611a4154829f0da2178c61c803c8fff1a74478888b0b9a1f2e3ca835d0e2d0f663c18975125a222c3aa805d07b21f2c2cc8a6b14a61fae67a82dd21a632da3e5c92d22a223c444585810fd606fc8b885cf218e00dc3e580f709a2475438d90d307591fae4968a3b147a33d44e183010d3a13349f683f32b0d0f664ce89db14b22a9c5208cf505ba0e541c981bf0e3a16049a8910a80bb454427385f1024a3e4c58e8cf505ba16641ca87a3072615f438e85810e861d1c2688c25010e1fe448d86b100ba3ec4431804a876f3b1ca5f4103843a199c3f4815b12ea24b4478875503de)) (q (ReplayFast.packedGroup 6 0x32dc905888b16fe4574a144c0d964e51143998cf31b92368c3d587a91616050c2c685b10daa0da469680132b72005c10e801f05ba30349f98b7f28524d2620684d92691513e2a3833ea897559c28354458f561ea458585b728731c1ca52543399b2503c34b541d950e29b452b8a83280e28faa07ccd9041e1a6aa05c54723e9242e4858fe2a80f32f43a691dea7d354dc54653b7a8b62a329c9c20f00191d9e1f78fb90ece141a9abc36f062531fe2a18c7ea4eb005c0098069002a49d28a6c90109b245325bfc66516fd35666ac8c66997b103410c80f9197a331285ec65321794b1638192c4a6971c04a0e532d885a3f6a1fccb5d1f72081403a83f8a60f3dfc1e48fdaa1d30174874800ca5671c0c34d4beb80ba0f1c5f585b71cc542f637a922497d70f1c02e8beb0b6216d485e865911fa4acc983531994d22a949aa8a5091fb007400a842d0e1623f2983c3c717d601742da8dc9002e4ad60349275808638aa85ec3c717d616d402e90bd24ea4ace6e48012a17b17ac18380150e1642f293ac3c717d616d402e8dc9228f005c854c5e72201372e3858091083a3b925f5c3c700ba40dc5f591472152017432685e717d601741e390371b961bfc0544dcb80ba024c6e5847897d701741e3903702de2faa8a3d147002a482402e522b94d248ac5525147878e01742f39101228e40dc00b51478e12109c31f43c780ba179c363413b8bbe108c29e83c70a621dbc09d8050a153482400a4f9da056451a363d0a900ba1b1c32992671f3a3234aac4f9d80ba42a4363865324ce3e743768c7324924fa40b392b324e90a5653982950a3149d693a9224a4cf1314264863e8d8f017491886c7069a499c95a816d180e023a96bcabf2822146295ac05d0ea60d3485492d719e617143b0883aa1d31274a5e46c780ba48c402e926721524ad432d864d0d8e4c1c0b690e92526023a983c013002e4c1a363c09b0e060a1c34d856108fe1b1c7a9530781524e2469695b9003e1b543ba920b25114b5e2e293991fb54ad693390a900ba4ad42e28fdb2b824e6295ac05d215205b4959d0e922024a4e23f90eaa1d306bc87452758e060a1c34d8c5b08fe010a161c2c505861902937c2c705921902933c05d2412017485484c5099218fc04c8dbb24e90046558941115aa293453280111541492614086b90d2948c618393f09d7b01cc75e520988fa1c045ac51018082010c3224479884e11e2854c05d220242a28fcc017002a233a880cb330aca44042f485eb119d44063a98dbb060e4e64a2750a9a152440402e516185e229da8a3cab7154e29ac529801115b5440659987011b4a339c04950a980ba179c8548b3300ba4f546d291010cb244f40218ce70e06005289ed393191144062168c890e06517a85ec641046a077c9ab9224a15301742f38b478ea64cd45a390718d861e5275fc3391d7d403e5568abb15b64fec87f4fdb8c8a33c431f4f938e0202aa7bfc4c3097e18fa263c641098e19127afcdfd2b712d4e19c8b529cff39fc5284f5386aa30e418380909e9f2b8456c8ae7237229a262dc30918b50a76174829d054e0d4a789c01d1f713b9e2f0828120461a62770c2ab0c26125c03b4295852a29ca592c075092e2c92121c24315793b1e1788c969cff292c526843914910aae30b82ab0c2539b65408f5d14f1395e5618ae1154a294453491df14fd03b604a809725e1032e19e8ec480bb017407685b10196395c29e947d0a5e107c7058dc91ce5395e0768b0b00ba03b42d880cb1c1637240184e0b812e4ee263cc097268524fe4d689eb14461fea467c043007e14d2122c955126e24fc49c89531cfe24f2076c0ed119e09144cf4c458cda4e724cfcf01280909169988244919f017407680cb048a4cc446780ed29f1233e2d985af0cda0ce4622876e81db01744cf853d048a19ac3b780ed119e0cfc63c8da31c16395cae08f069caf17b423f94630de64a4a705cdcb0a5e4acc5a040ed933e0c0402e853d1b463bc40d080ed2a49267e1228f9d280a233c122899f1f3a382c736906b133e3e742bf8e569cff0bc481f4e6d9cae01746d183011de215fcae089549caf2ad4528946115b229a45528e4b8e9a0042705c2451f3a01744cf88cf1242382c71cc57f20d5382e55a8ad9154a0f749ff4dc3823239ca6d9cf070236395a467c2451f3a50144678db3048936f61ae84ae9b6741ac7ce857f1aad368e18390c8919f233c02e4ca58f6e4b8263cc53d1cbe318c1f49482933f178472f86b3288e267c2b44bbba88629fa233c46708ca12642714833831e42ca1ffc83303f5091612283ff29e9149e94b85ce87ff149c1ff824529f1149e1ff87bb00ba091406585b30b5e0ce45ff8bbb045a0ccc293876c91a30e5488548c595063f8c52b47ff80d24dd21ffc05d048a234429e8c3328ea0ffc02e88d10a7a30cc12280cb0b5e32947ed95130ffe54343b18f4f1b651ffe02e88d10a7a1da412280cb17b630cc6d185af194a544c7ed80510b1a543436b8db30d3a231400d8cfd0806312448787ff138523164628c790ea50ffe02e88d10a7a30cc12280cb0b5e32947ed8c570eda23143a983031e0e11fc1ff869d1b7a2a54571923914d536f6a89950d1b671b5c02a91b914ad368e29e8111067614c41998c57083608cc0204ca58bc21aec3a990df18f30ffc181847f1e0d) (q (ReplayFast.packedGroup 6 0xc241518a0102464bc249ec5b50b6e4cb23b3cbe312811cce0df8a48843b1ed47bb41e786064fc20a1c23126e9040e08181430b62079c86581a083cf050c2d895aa8287040c39987b50286150c0f38763266608745858647a3a6119a10ed5db0285079e0818143265e432c10e85430ede079c2da85b72a32141c1f3800d0122437c34293148a533abc1efccb71491079e0c387af1b76344c0f1928e8287040c39987b50f62191c5708ac3154a1034a0490cb15260f7c2f081e721be0d7c4a5922b1b4a0ce40a143df8c8e1ccc3d8940915262b0c5528ae1081a040c3da83df0ece0ce40a185288ecf0d7c915464782060c7439987b5043a432c32385e103ce1d4c86f898d06721d8c3b38fb9161602449da89c9003e24dc49e83d11eca136416e8dd91ff5263632381030bc2437c3a990cb0e6608744c687a515e2367a4c6c5e10ea6040c86f90cb043a4c141f78d9e8c8f040c399821d0c8e1d944c6464787be040c86587330f6208743da85290b6a1e940a1843318f2336451685690c8e0084182832e98f326fc3238305065e03042874647803e24dc49c8e69124514a6a48895f07bf040c676821d863a37246d18c8083cf040c2a3833b28961dba0a1c5b50b6e54641168333065a0c1477741238b6a16dc00b41038e661ec40f3940903ce040c2d88b611c1637246d182a31ce5040e08190f103ce040caa287330f6a37246318143043a31e4151823f06120da4a148b27002e23ac442840d003e0dbc26c81230cce2d5c9ba92630eca03e428383d1071e10fc81788ab09e62c4463a83de8247551463c8dc905461ed46318309002e007c26c821d081a0da4593812305de1784adc82dd0a5224f42a381c30c8e051c3b180cf1f720c541e890848e57332464f43df81f2465407c91d1160232a2081c1030a86079c39987b51b92368c63c836f05464fcc1b480ad0026482c00b8b2705e2010c23386711ebd040e0f381030a8e37246d18c7903860f7c19e8647164e0a8e2da870508fa0a8c2b585ed22650f7e39981e7020633c42a383df02860bc41b78da318f237243da8cf71ab21a7c3958dfd14b11cae206872b161656e2678c7330a8e079c6d18c79038637243da8add14f62afc9fa8ad50e56299419e8647164e16d4382847d054615ac0b78ed6964f004c00b803c8387070c0c5850a8e57174c1788cc503ee565a081c1e70e661ed46d18b27028637240818b0b277250a2081ccf11b92040c585934324c5040e6e481030e561a7c6accb0b27e51cae0df84d91b920dbc61a85850b060e341c78b0b0e564ee49f980170ba600cc4758d5912821b644808afd295e1fba678cdc919032c2c9a18368964f372458593b90026005c00f494189b223bc49592810b9e334c2cd8ffc8bbb327c0f88cc88a530864023824d109a22cc77d821c87bf29bc53b8a5509b21a7c8e085dc83cf1ccc3da87b103ce061c1ef85470ede0cf495c852916c256ac09b920f07ea46f2294c3df03ce061c2a3876f067a1ccc3da87b1257246f48788529150e2a345478a6d1506295c20682190f5e1b54948452987be079c0c385470ede0cf439987b50f624ae48de90f12956141c1e8838506de381c89d905d11590f7e0f383df19022d821efc7330f624ae40f385290a860f7c2b245298a52079c0c385e10ea61ebc3838705294a15942f0816102d6408ca0b830a8a531ccc3da94f100a6079c0c38e83164e1ebc36a8529012a52444a08a87151a2a0ca2f8a8a9283381c3bc83611f5e259c432911716da033c0f5850d0eca4dd49178e668fff006c00e830b1de114a639987b503ce014c294876516161ebc3ff8faf0e0e43e23ffcdbf019e524428645298f5e061c58587ff19e225020f3c7330f6a1ec42da85b70f4a079c29492b885c309f417082cc8a53151c708852921e246f6a788ec1070a29e453b952f14a938462a38ced0bc21d4c28580e301ce0c2c81194a899db151c4c64c0d81c614324c6c9e12629079e39987b125721ccc3da85b129e21ec42c685b50b6e26348788e110e661ed42d894f10f6216342da85b70f4a26342f090f10ea62bc40e28c0d0d3a52a434984770ac20e142db85b5257e254ca62837f018a079a606cc0d29d9263695c94f11d0626342a191bd1332275c5078a87151a29b451f8a8b037e174c703836f0b06507458387450a1633ec0678ceca83b259c4b68dbf28c2376c46c87dd01b2034465981f10bf6444c58a51bd8a860e1453c8a770ba63ebc4b390a79bb646f2741d4f11d061a7ca95498d9c221de41b08c0d1f5e292c51e8a45140626344e592631492259c15885d3236207c48534e11950e2a345368a8328e228fa6a6ccd90ad130361c281bf14de13646a64b27a9e24fa4aec85d30d3e50747d789692976363c26c8de713991cce5938c0d18fe1ccc5a48e11288a0c748f58bff06721dac0c385b50b6e34b40568013002e4dec87c8015253a54c400f4733981a502c63f8b270e6637246d187ab0f522c2c0a1858d0b621b5400992632852005c0df937b003e13648ae88f10b9d51c60df840d09b23c94a31cd650b9d5186703896710ca4d5a6dfce0712ce21946df545f8ba62c3a606cc0d063a47aca2f873316160da2a2fcc0d23d63dd45938b491c221eac3d48b0b0b1a16dc36a90f91a5a02b400995b9002e498c9bd80150ef20d8400f82dd2512) (ReplayFast.packedGroup 6 0x22344b489c7087e22b44808b510bc2359a5a8c3d107f6375c24c936495e32cbc458843f099a1cec9b282c118ca375a4f0c69d0d66509c56b8b2f1c691776179877915462b042068a2f13ee26e44df8af115ae174c6878b510d3a1774a138b2f2585177634e8e9f284e05d459785fd03f217724e3c4cd0b9a382c39d498d99e20f442da839d030a040c12b8b290e1e16c421985b70b1a27844e3898d1aea384487c8013285200549bd8f650ef223ac4428033081a388c3ad82f31d46422c0588947129a25144a88c23116231d43ee8585194610fc82c8583053217348338d249c2315541588e11133a284c54c8a830eb60d7c1798947128a45d41c48585184621ec63a8ca3062a160c14c90790fea1f4442b882b20fa0564a154e118dde1d5c4a688b12392251c61191750562160c70889a513c62a1c2c28ca305320e243f78afd099e102c21f4e118d3a1d5c4a887dd129a22c4206843f099a1cec3c485cd1c170b3c1d64d75937a28cc4fd8aa5158634b45498f5f081a388c158875b06be0bcc845894d071202c4458843f0886133c0938df2931b15544d889ef144e2a7c55e8ae1151a26340568d750eb61de434e8947128a1614ae58c2310f631d40488ca320b2160c0578299193e209c9d987c2938f06344e3869d1aea1d5c4a39175120238d456c4d7595c245d43ad49e18b6e16d42d8858d1b92048c4f04cf18b6a0e740c28103165216c421985b70b1a26fc4f08433137e1d5c6788aa5285245d434e8b51ab962d42678c2571aea33c43ab894d116247244a28c75128e308c5f18433137e382c8ba869d2b962d44009937b253a450c2c28583110a00cc64c802b0bb92d465a8809099e324f454649e19b921bec0099429015a4dec696898f11d62214019840d0eb60dbc4a3894d128a308c59e8c75062632643a287491d4618ac14c81cb19e10e7608185b1030a16d4219858d073a26e44fb8a2f1546380456f8ac115ca0ac46e48707081a13640ca843f07a2278462fc7bf23d5065626c840d115622c45b38c75227223cc64c90590a421b642e7874909e606540df862b167e37ca4f0c50f0a0e26fca17855108ee038c0738091161a53021cece11020627842d881850b6a16dc3df8c5f0eae2534458894718462f8c2c683d12a3e47ac8ba812322864f6434e81eb0bc20e72708c1850b6a16dc08189e10f7e317c3d48707190324f487c4c5f8b6e16d42d8858d1b921bec0918013285202b49bd8d2d11d62214019801f081a388c3ad898f0a2e13644a68945129e02c40c08583167a31d489c88f50a32416436c85cf0e8a1d240dc8e1093c327847cd878f0f262c340c4818f2b9a15a24f0ceaf0b6e16d42d8858d030a040c770847718be1544283850b13c217848599567031e2f9a62fc103030a16342d885b50b6e1e947578ee108ee11fc0928e2519020f4466c85e121661aecab386150ea60d74a5481eb18320c1462f8e9914dd320628780e301ce2c3403b90071901389627d8a8d1c4a0f4449e4ee1a62a154427d942f0a1e0f440928e251dc22a844ed8a1315322a0ca14875706be0bcc15889450712422c63a818120f2037c40587f90db2104c89c4ee189f650bc28783d1024a38943c185550eae251c4a68c231162472462f8ee113c64dec55f8a870562136421f844721620e2420587d30ffa239c3f2858b009212449e74ee1863a1d5c4a28c75129a2cf44588125285e143c1e8840d1c46326421f9139006e1d2427984a90c560af40cf8df298bf1d5c4a688b12392251c6118e07171a3b8462f8f5f8eae251463a894d167a22c42068e2320b2326421f9139017604043a484a924693b8689d8a7a9c4b27bc5138a9f157a2b7454680ad09b20d7c3ad82f305620e24845894d128a06044588c75087e41e42048e249d5f1e942db8dc928aa368c0918c190ea64fb46e786c10d2e4b942b44e9b881a03e465a91951d361d2427986d90c563a0e1c78b009c2348f4a124d679f5e359c5b64e0b927a2a4a100c5e5040218525f3cbe700ee1e5415486149bb306e48ea4d758a1e141ca17855101ce038c77085e30bca320649e892296871d5c5a18e3495e3143c283855101ce038c62c91d90c2526361b38ae0927b0bcc1a0c35f27b50616640818485572b6491b8a68830b06147318b2b0dfe179c4c685b50b6e0aac578842d1912559c062850e830b398c37f85e7131a040c2da85b71ab20d045048509030a24f2284c6ff0bce142423f842d1c560b1c681872d0d2914262f38ef51a050d062da85b70bce1bfc6ac898d02060d0480d8fda868310b41e18d750a0d0616771801b0bd24c1c7728641285e15a41e182390a1205c49f283410aa206140a248fd9f5e2a2c4028a56855716d42db88fd0bbe0aac1f7893c9b7f2b5c5758a671cd22a426cfc7bf0f5135d629283c30792354a6acc5b50b6e02a223cc5e908f2005a67bc307183133c6664910498f3161439545278a4e1112155c5b70b6a177c1558617127a3f6c102812316b608bc7b8410398f2150c08186590bce1bfc595863f0c8210740f08041018a142a300c601151533b64e88a5c8c033ad43004c79820631e4640c5b11cc531e608185e70dfe398c2da85b718f202a4a18948b1f1e503c34a4c7998f2040c59586ff0bce16d42db88fd0152143ca1780c51ae931e6081898d96561bfc2f38da31b92))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xd748f28e67139a3bfa063c13d0bce2cac062850b0896116431f404180823aec081813d01520fd40208e6307e20f9c1e88171050a4ee404790cb0fb601c4a6881fd01d2447406341fd827a02a41f38285011e432c0b893b90082398c08185451b6a1a2a063c3f10fb60a340c3819307ea0f443ab8947129a25144808be31846363c59e8b1118ea1eb433a86d50f22083401c80c70da207f422d850a8da300e47038ec11d222e3410c8a5d140e28ec3688a6483fb07f44fc47919c0e4d1c6458ad5135a288c4f5879093f30d0c13647dba9c21592345c18707ea0f442a28647009e2bc43ac894717c61eb434580cf1bf11a2e3ac89471846381c4fc8759128e240470385d30bfe422c75a83672a8119d62f790070d3a38d454587db15b10a160b88103027a02a41fa80411cc60f9c1e88285258e17bc00a90cb26461c1c34a869d08a21a2a142cdc90df64fcc0568285210505c6081813d01520fd40208e6307e20f9c1e8856502e205b40b0808f030e01dc58685ef21961e54703835d054e0aa43a981e10cea0d0c1348eff294227363ab8947184637c4aec81f7139919d66fc80cf270505c602085630aca02a409e83f102e20624af5879488a31d5c4a389012bb238d49f4417180ee31940b84041820602a41e8813d07ea0f9c13f80410cea16dc2da84510e0e0244a54869d0d161d5c4a3890117c61eb471a8a8b06ee2b62345ca9115ae2bac56f94231c6919d62db85b51b921bec9f98e01015a0a16696801f0d3e2d0a020c1030b6204f405483e704fe16dc2da8eaf14023bbc33a804128720f441fa868b0a160f9c1428b0d29520244a52468ba4a257649f487950d3a3222142c3e707ea0f44282845b05090106865804118320cd2142c343294652943ab89471846381c0e28091050a17bca54869b0d3a15840c8835d062607ac5b78eff2bb22d0ca2d4675820602a45008eaf027a0fd41f3827f0b6e16d41e8800d08b219d434e850b262a1a2caec93e919132d0ca514a01827a0f9c13f85b70b6a16c42a282b3161a1e3c00687a50c8e52a401e427f8b6e16d42f386ff19123564500844d04fd33c656c8c4915c10a8e15193b90025031e7038ae7137a28cc56c8a931586294453f8cf11fe6031a645cac314a2396453f4af19b7e2b924fcca8b24062b624fac34304d102a60548e0b02791e465458a4914ee2aec368ccf1226d11462db85b51c0234b487c920b06ed0616039807113ea1b4c23f94ce815306dc05485b70b6a040c0c28e011a5a43e47b282f327b50c663349324830b1c1c0db850f285e11fc067813d0a0e151408180a90b6e16d42d881850bc21d4c06280912952435434e89f90eae251c4a78c23183620ca0c2c7070b621e440db850f285e359c6f0847f019e04f42838545020602a42db85b50632061406280c1275611445728a9115ae2bac34f8214830b141c2a2850f217e061436880908f23179c37f8d59036e16dc3c849f99522085457548339c0e4ea490192268da301c436894a88f231bfc2f3813d0206141c2878b2b191650bc062847f01222bc40f08e76836f16dc2da85b10b1a040c6e486fb1c02048c034801326f6010c47588851c5637240568757129e306c4a28c7516220da409e85070a1e1514067926319f63c943c884f3077627e420981b7160102a62db85b50b6204f408185070a1e1514757942f08fe02a47a485e1106655ea7a4cd671bc2033c18c868b1e071144a51468ba19624f43a9868b0d0a1e540c7925106fa004c11682e0927b031460c44518eae253c60d893d275102a659585e70dfe031460c80a91912114413f4eaf9d5e33ca705d07712bd372e74c8a7e9917193c643900903ae193c2ef9009261608bc7dc427f84fe322a6b3c3c91e052bc632e822f1b9617ac32047ad9c162b821cec41d079d0c6633a805108c509fe2f485eb0121061628392470a1d05ae62e8a3c827b359c081813d1e9206141ce818715e209fc6d285630aca11dc0b0816b00ee408c100894284ff0614081813d15be2b5c2e98af1012e2a8c57284d91e922a441ce8563123e5244560840d05e609fc36a8681161e533434f890d12262bac61188b30a1e1e5421f80cf06ba0c6213fc13d073a3694081856502d6250c2f7856308ee058403b827f0f5a46fc3df4af196160614081813d1e920e740c390830e0e2bc27a4c13d02063b866e48e7d85464ee48414e25a922257a708ca83151653345434e0b95ba2a3413b8ad29b4336942b1856508ee058474f94b09aeb17843598f991f6a185434a873b01f60b944c1413d827a359e1ce8d7299e303e48cb8da096a305ac2b542a38e0a11f45ac82a2923f36942b2842f03562e923edcfaf0d3a1a4c6d2856508ee52c209ec103073a04f49bb8185073a061c2b285630fb611dc0b092cf00ee2c342f7879504020d7466c875305de4f6a09ecb51030a04f448f86d50e0a4ee4739801706d257b4a148757129a251459e8c7517aa4dea09ec185123e1c1409e491f873a4cd46328103123d3196361955296a3040c0c2839d1b92061c383809515e31f6c48f49e1891a10fa3edc7db29220fdc9b0902c938f17647a4498d8d3a1a5a2eec2731cf90e7608185b5073a1bbc0c2898d1c0227f45948aeb0b6216dc2c6825715be2a8c560840d152210cc2ee83d115220d8456f8aa304ae27840c68af110ce) (ReplayFast.packedGroup 6 0xe2483c8df2852b15543cc80410b1a16c41588dc903de1e0c3ab894518ea253c47a8f6304fe0e1414a427fa81a26644eb8a8d150e29b428c851d082603fc0808a3915fa176c17d88fb24b9095e6e485b10082031c0f78ab104ae2aba016c521005a18aa12bc0410b1a0ac42d88aa91b922a143ab8947128a095c6118c75081a2a5c50b89a106be0bcc6518315071207ac83c8a3903e207b45568a5b0cd240b212bc94518ea253459e89471552285c4d0858d2272146436c87450e9224ec31540c78082031c5948b9b04fe100c59485b10b1a010412b86010eb509fe2f387070b6a16c46398f0d0a11095e59485e70e0e37242da85b100822ad454283610ef23a8c34e94c50d2a09fc9bf82c718a610b2063c0c72a4505264a3860117c62ad47d78a84818f01040638ab30b622b042738ae51b922a4438385b50b1a1a2c11c8eb10c1e100c56b814914ce2c8c4e8414984721c1c75884030bce19046e48a9100822acc2d88ac10b6a16342b0865d115a22ac458854b154610b41af82f3184631d447984d908fe325c12b85cf285e293c07781b302911a2e53e8dc9070a2a422b0c5e7258a08bc7b8865d15ae362c55140c78eb6031c2f380410b621c1c6e4858d128a31d42b08a8f25ae100c86294aa8ac3253445885e70b621c1c6e485b50d162a1c1c28a7304723ac4320860f08062aec6c58a990cba1582345c94518ea179c3838dc90b1a43fc2018e2b218a52e410682c70d2a1aec4a68bf1128e308c342838514ee274452a468594ae3ad491140c780822ac40208dc9150a1d5c13f8403018d09fe2f38707218a526a063c0411b922a142f38707018e190411c949a818f16344a28c75008216c4554852101de253c47a87071b9216d433a82391d62183c13f865d1c62031a33ac0412ba9183e35d9009031a10b2300c94518ea43fca94456195823dec52e42b39522503454382a39852146213fcab3150a2ab47bd8a5a84af139c28d423389e63a0a113c4d90812334c6ec85ce838b139c47088bd033e021a0dbc1eb1ccd051e1ae8d42827b19749514107aa922ac2063ca432a9232aa044c107011102ae2f380aa808301040638d728207070c0a340c7818e0a8c09e81b707ce0fd41e8810300822ca42db85b50b62095c3778e01244a004c696801526f643e4056929d131e221401988eb0ef21d6c2e98b431756251c35486ab03e231e447040c7818e47aa0b8c73105821a52063c04116520a8c1bf813d036e0f9c1fa85b70b6a1bbc0818561056607140638a9102e21a144a1827f2b964c8c113869d046505c609e804107ce0acc08195610dde3a7c03b95cb1e4e5314048850b0ea203040b894a0818f16dc09e8041036e0f9c15981c516520a8c1bf856107ea16c408182570dde180434280910bde432c0634601820604f402085b7036e0f9c1598b2905460dfc1fa83d12ac21bbc74f80772b963c9c13e94c50122142c15785d10ea203040f5817117565762159d26d05664a1c0484561aac21cc417195cb00ee024415981c50d090a8e09e81b707ce0fd41e885b70b6a16c42c681030082095c3778b290aaa27f46e486fb05464fcc1b492251a5a4dec0568885006623ac3ab85d3131e0dbc4a2894f1686422c74c8c750d521aac0c0907903e2327c45b87c31992104440441b7836e040c2db85b50c0247ac0db81030b6e16d42b08601990238022b0c041165206dc1bf85b70b6204f4ab086ef0206180430786751d3e01dcae5827d298a0abc2f082070a1e02a40678f02818f0d0c1bf875b128e253c5f18c23183620cc06781910ac21a6c89282c70d3a031c47e92b88d0b059485146758c1e06dc2d881030a1e033ca1780e508fe02448658f028c1f41dc09e46018e620b8cae5818d00ee39c40484529841a2fda228c04f23d10b862a2918c84d3013c13542578caa095a119ca9115ae2b7c91c8a6683fb08cc181833482e34eac942411d83021f444618d60818f09a44ad82cc81530b9430740418152010400c92cf25aa5172054c5b5008216dc009810318be16d402085b700261c1c6e48019015204f4081926d018e0474a518e0707ea0f443ac8451128e1a746118795001a0d740b8845b20b5047608185b1015201042da85b700261c1c063813d07ea49b46e4858d07e20f4418290df03fa26e44fb8a2f15ca2a4456b8adf1582293c1af81bf023a299c6eb8bb513a1047638393ab023a08b4077856905c21a4403b82cd02ea0b3c1d6888b111e376c46c92c911ea52bc28e81f1218e1caa0fec04121be17442da85b700260c1408185b101521c1c063813d07ea49b46e482b10b1a00641f383d1086e1d5c4a3894d12a224046118b3d0fba07f41a293bf065e083401085690d0a1e541ae93b72b1e189c30085290bfe19d40fb8cad147514a62948ad48ceb1d5c4a78c1b287e23d47b1894712022d0c2ff81f714761a2c5324601951e18041efc713050907f609e80a907ea01042da85b700261c1c06385b124da1d5c4a887dd21be17441828dc90b1a02bc1f883d109f60474116856905c21a443428077059a1e540ba82cf06ba07f414283df0eae253c60d88f51ec625443ee8947184624045a185ff053250fc1798315196e19d2345c2990d421b6464f87f10ff21f94026909a8ceb293406f86a11edd0a1665b8a3e83fb32dc52541718686528c228869d0f2a)) (q (ReplayFast.packedGroup 6 0x1049a3820d273e0cd404780ef021a17bcac495070d1e3eec0f44233863a071401680411ce6004c0348015253a0cd4593801f125e158c11989c88f5b00b40e28e63015a36943d687db8bde4b3a3d6cbd315ba1e445468a27276e245cadf833714951e4686f808e8ceb159c0b09435161a1a622a7c041005a071412b8e630eae253c60d894d167a03b434886d5030e27c45578aad268e38bc843820d0c4a100c6d293b5066a03bc086854f148652dc67e4257805a03b402086910dfe061c12b85e1064f1aec159d02d2232446a12bc02d17a61a4437f81c5008203b433a85090eae251463a894d167a061c36a87990aaa095c53c8a6d257e29dc2a594cd268e174c537862508060e1c0168da50eae251c5dc8a770afa064c53d8a0b17f614244a887dd15fa1ff43fc884105661e440208a5504420c9c0e48b51011d1e4616e927b075a1a8c0de87ee84af1e0c1c284e70eae251463a827f129e251c5078a8d0a96095a395c21904991bee75a921e84af0e141c68afd0ffa021c45c825681db071473e80ed0da300b40cec7af1ae21eaa076c1c5005a1b440ce8b0b0f5e4dec076816d1aee2d1c047868d18b51b4618e830116164fb41b484772a990676016819d0bc22d1a0cec6910e0a1b5436887570a12251c4a68945167a31d40168783038a398c1a387990aaa1bec0ce90e117722fec27392bf0026005c00a929d0a9609fc47585d3268e087c5808afd11f60bf237dc0ad033b03b40b68d77011e4cd44a4819c8da3071401680410d221c149ea89f08d2300b43d745618fe2327c3e4856101fe465a2a5c4130a951a2e8a88bfb0e361c6424491d48c1f0bc492e4601843e4d1a2dbcaf3046216d49d08b5a8b6b08c47b845b1807600dc95489e28ac31fe43e180ff177d152e2cb90fe8a1300ec01b927113c50e061ee8bce864f0e046f082331f0a117a17dc9250dd10ace3ab894717722fec0c18c9f05360a5c672429596be080c03b427f8b36498212bcbb917f6139c2898a8b14da22f42e9857d2ab60bf417d8b8914720f5c40442339bc24f120e2c02d25a9048e208841304662cfc28e41218fca0b74ac2402d808216d42db802d024601a4009801500860484715805c829319342ef8fda824316dc2da802d002a048c009804129aa00b42da85b7024202b470080150246004c47580330b624dec02089f10b1a052418e836921f20616179875b06be251c4a2838922f6308c63a8315200a43fc06b8413070e37ca0a4c0410b6a16dc4f885b126f60054091801311d62214019858d0eb6251463a900521fe104c02089f1257e1d6c4a282f1020203fc4a38c750f061e642aa8385071a52740e24121805a16d42db80150246004c95a411d80d238aa016c02d023a010402e8d030f6204842f387071b9216dc2da85b104724314320864d0cb21d8c21690df26d611fc0c28dc6823b05242bf811c83fb00dc6f94149805a010402e8d030f62372495c411d805a010402e80c71a061ec409085e70e0e37245428ab1156a296c08e82390c8219347348aac823b01046e495d4818f179c32d92c480df139c4a3894511c231d42ed90ff1ea24012016c0410b6201bca9480410b62031c6e481ef0eb601042c685b11b92031c0f7806f18be095c01694030fce25144a7860118ea23d401d84030826401407781fd1ec6158418e82b1064e0e246f9402d808216342d88dc903de095c38782b10b6e268450b89df15522abc55a8a850eae00b44a3894f082610345f18c2311ea3ebc2c1869d031a572c4aa80af06c20bcc8458b6d05320472016c0411b9216c455485b70b1a1d5c4a6894502922cf463a869d0a32572c3a4818d288200b212bc7e7070a2eea037cb29008216c4063825700de17842f785ed012209fc2c68dc903de1d5c4a788f51ec6306c4a28c75129a2cf44a38c23120202bc15882b30076142455e89a5150e2afc55d858105e6328c1c482948a1301042d880c704ae01bc2f085ef0bda02446e481ef0eae253459e894518ea253c60d875104fe0acc2c688f51ec62fc4057900501de4eac19a820d0b02152c01d8a8f151a2a2c52b84110afa0b744d7824885671d442e885b10b1a43fc55e862b041a0cd4077810923da2912037c257018e01bc13f80410b1a37242d881ef0eae253c47a8f63129a2cf44a38c2312020ac4284803b0a962af44d282b3157d152e201803b063a1d5c4a788f51ec6251463a82b1200a03bc0fe854b082615841af82f3071245ec6f9456189ce1d5c4a28c75015e41e40488bcf07a226fa2a5c757128a31d480280ef128e2ee45fd803b063a25346c782b115ba0d7c17995bf0712422c52590791c6237cc53184d10962378a284c757129e23d47b1894518ea253459e89471846240496b90ff157a26944f182b38b020d7c1798ca30712422c0f580d7052a2aec35d8e44852b174c40a406f808216c4063825704fe16346e481ef0eae253c47a8f63128a31d44a389010f060ac43cc8555281a26644eb8a8f151a2a1c159851d0b02104c20880ef03fa0a5454585d3295e15f40e28c9f017201ba14ac6bb031a437c491427f852a15543cc80410b1a16c41588dc903de1e0c3ab894518ea253c47a8f6304fe536401d85550f3201042c685b1056237240f787830eae251463a894f11ea3d8c13f8947184654dc2098385200a381c1af917b062a) (ReplayFast.packedGroup 6 0x320664588e91901322e29c8bbf835e2efa63cc38b14d930e629c8c3897ef2fdc60644e198a614e433386710cb631e4270879b8222303428344e18a7213849668e0501ce038c03b849d07d63c1c6d1940089c31ec429c8c8b0a6214b4085810f00e22c34ad88071161a3c8c2e184c10f361382645c07522ca4b32270c7ff09c23c1a63ccc7925993226111869298f319c432d8c0d0cce2fdc08b8c79233e45940398c8181d2381263cc5390cce19c466c8c5f0cb630345fb811918a61d8c3d88bbb0b860264285811700a603a4039807107f64bdc175801d0412099c195875298bf433c2854c0d8a723032629c53918fe3f5c3b6940b0cb60ce461cc50717ee30368c18b6097ef14e45df8bed812e06bc4c2919e977f46ec2854bbb8cda1edc7eb4bb5a5762e2c060850a942b3054a2882f115b62bbc4328a1506de0c4c0fb8a6b0cda1dba5d7c5471819285656d8865067a0cec5358a8103ee350c1ae836f15de1e4c4328adb067a29ac0fb833b1502350c1b78aef05e20c5c0678a150a8e21243db876315d20b7426c8249041a086457185e70c8a34e42018de8942b285468b4ba58d424d0250acab7142a15fc9988aee942b10dc1ac8adb15d2376c55b8dd5119a28dc4ff89c109b22e942238ae3175e405c5b286a10d461d242c08a150a052ebe02288cd1bb628dc4ff89c103d607dc0fc8a6b23262a045d785fb0e921604281857d14292ebe4328a3713821a7434f8aef1fca1e543f1835d1d8e01225d2cab70c3a2e3e02e8f4097131eec7eb4b6f921e236474d4b5b915631d44d34b5184622de25a6c86520b52d1e1848cf6964f07ac18d4b2383ee1a7c8d84b0b90ca2adc64b82f3152a0f1c7a04af189f6151c8e68c829453101c2058afe941b0ec420a4a01a0be3e9a4fecc2311c2468c18d82f70f860db464f49f98cb61daa4f8c57115cd27362b68ab0939306bc2df495f8fa622a427390050a3237cc003841692b710741f4846292871d441e74639a68e2d8c36a86388b7f16fc01685c480d700b4035493b8eae2baa497c4e909ce2ae248fd05f1f49090e1218ac492170bdc68848fd95a2233e2b88aee9187359428e460b8c16143a3a0c749280d115625e861301320b1422a8736897b184c25e874108ab11547da48b784322d3468f4833867a4a0a40ac80925060172404c3391e860f1ca7947db8ada2ada1f1c05d1e8506960d280ef152a0d7c1798a5300ba2adca3b8c23111232fca7981bf15d20eb416e8333046229aa0d2ca9506be294c0df82f307c62adc5a487b715d206948788aa709b253cc3ed850f12be033c2c6812f2156173a3edc3ef204a318a24acab7158a320c96695670edd069654a82f306be0f8c55b81a5158a320c9668e050ede4c5424a83c522ca52cc86594f2834b2a541af8a53037e0bcc9d794f3152a0bcc1af83e3156e1f6c285850f1c36150c97b8cd921be43ac0d247db952a0bcc289835f29e60f8c55b850b0a1e1e542a1820f0ea6409418183c521d6158c50685c487c7294c1f194768f5b0e1454a4791903e04ba368cbeb1e851b263a894648d2307943a88a290d2a125c34d4675805a2a22302cfaf151107860f08751098e1904381868121d600522a7c4ef24f9085610a8a908a9714b429885b90b76032401f8e730e0e28a2284c7050dfe10ba216d4df26fd0d6655b95b715b50c9e35c8ecf0e7109fe00b942c838b398431340eda76607ea020c4e70eae251c4a28901184631d492185810afa152c13f87fa805b0104076802d1cc601720c3ce65150904361e4842c81db04340208ab3222a2c2c1ac810d01da071401680412106528c08c8e63174a14bc0c38e53064e14242f0911b0896184a284ce530daa04645d2840315be2a440208ab315ae174c48f86010836293c9da9207041a0d7c06d82f30c0a18a21acc10d1dc10ace4858d1e85231b2439d41df8bbe192c31f4151953e3f8c531410d96161b4401680ed021a077c0c380411ca60c9c0a885e1056505460768e530daa00b40ef81c503de01041ac8119174a100c3ab8947129a253c6118b3d18360a440a88437083618049da832f066a0d1410682410c5a2fb45694151805a0714076810d03be394c36a8bd303de0d6408c8ba5080601043ab894d167a0a4428488b1128e21ec19385ad044615ac34c815104e61d4c177854f1afe1d0c1af83488a9f2b7473d8ad286b300b402080ed038a04340f7854f17b203bc0878759129e306cac4949b070a0d622a7c1df005a03b472986d5021a100c2a74601821e48ea2a7c5092a6e35fc2e995d88a132a2c5d78a8c864f1a042b14291955e312455641ef802647e2086d3350d860a041bc8c39163234d446740ed81da00b4020810d1cc607ba086c02d021a067212bc6db0c0108ce17c8fbe83bf00b4731418583be08ea086cb0b005a03b40868a871cc6061c3ab8947184606140f4cfbb20590616086802d1cc62af40768187150e2aec2e9804115522f4c6868abe821b00b4076810d0082398c2f08187064d04360168bd304ae398c3ab89471772153c5fd8509129e306c4a68b3d1162308c0768691030e1eb46d284350466043454587db14462f4c56a81930eae251463a854b129a2cf436a90e1128e2ee45fd89510fba363c611831d0cea1a043c881c90f2a0d74179858119460614345829109222e3a086d3b50daa))) (q (q (ReplayFast.packedGroup 6 0x23ac01980691c5602b42d087f90026005400b801f2106056c9c4802d14421d6c4a38be318461ddc4758885131e0dbc582857b0af20c4c14c8c9e82b71e647398017002a01a400994fb0722056c4a945338b4213bc64c840d1b0216946e1415585e613bc0aa80f301a246443fb8868848b37bc31641cf9326168c5bd414989de1dec2d18d84807b49d4056401f802e0054009801f005a05242df8e8b0a66252a00fc1cf2852005400980170f6e007c9c48245015a1b5c0098015002e073ca148245007a02b2122c659215100f60a4937b271216640e794290b7e23343d189751bb600f44878244807b05249bd87b7002a005c0098043007a1d2427384ef12aa24642a184670cca3fbc49c48cd802e005400987750ef61df44a5891912460cc66329334848b05249bd90e10c3a16640e79429002a004c00b87b7003e23ac44280331ce601a43d18c7712ea25cc4bb8ddb119a23646c7851d048a189c59f8953126e24e47f991a3295e3d64470892305de02e467583310f8656e419d8c9f03ee27f406c9262926f1edc00a80170026010c01e866508ce150c7174245a85205249bd87b7002a005c0098043007a221401985d30bb64a7433284670a92150c9318d3112a9073e0a4937b002a004c00b87b7003e073c05682452712166436b8d7b18ce1d0c6864245802a004c00b87b7003e073c05684d9029216fc9bd802d1442269c46d8d8f1d9a252c3d88ded0f1e1b54aeb41cf802a004c00b81cf126e196c85441cfa4ea4e2400a80170026073c4aa814926f61edc00f8df7048a336c2f395571295091600a8013002e1edc7d4801e839f005400980170f6e007c0a4937b09f615b448c802d078e4e2449185991bee1df47d487a28293005400980170086452c6ec853d0a822da40e78e310292196c12241cf802a005c009914b12aa073c0098015228d38c600a80170026452c717c1cf12a92da67398069066637642a09263002a005c009914b12aa036c3db801f0a7a50a426c88eb110a0ce4adc81bf05ba011c6428821103e363c458888b11e2334c7f18445196e173c248829b057e0db48d041cf80ba073a3dbc015002e004c5b487b69a8b4e2461dc02d039d2da65b4942918764afc9938cc496d330ec95f8b69198b0e449c44b699a8a30ec95f8017002a004c01690bd0f6a28848a580ad26f613bc2068e0112961e4c1ae8e2f1272174c7189263281656e466281f716d138c621b8cb511b62cf48b587a89c5f1ed48284e01805a3a2a6a2c015002e004c3dbc9551a8a194c02e8a2118764afc2ba894b0f6e01941c289229a8b38046a28a209c03005400b8013008631cc02e4d45802e00540098e00978b197c5e24c3b8026005400b8d45229616fc61d93891ce601a418e8017002a004c705c38b02b6248a6a2c017002a004c4aa8e0b0f6e3512705c015002e004c73980690086382c329913d0ea20cd2705c05d1442005400b801312aa15d495b4e018ada25526c8c77b0b461b5c6c887a29be719846974de980e20a048df4dd98026005c00a80431ce614c26ebc38f071a4cfc1d64c6d98da1db26e4c3c729f9371e19e91f518db31b43b74dc381fe2cfc316862b0db63fa26dfc52b035e3f6a6dac4d926aa3fec6ea892d0f423f8a6c3c5df242a3e3a579c05108d116d65798429046219442ef84c70b6a40ec88083031c5240e46e14d7186723b126b5ca1f005a28da6b0c7771ac1359e2cc858f1ac32a040168a748f8f14e4966850b181a1f1c8dd85b30a59356653c8a810dae164c3bd87a29a2f2d6c77d4d118eea1b5c97d85991a1b1d246c24a31a3623a22129cf8f085242dc2ef864d1462075c12983f899fb2bbc2c98ace99ef31cc37690410d2532fe5f58a00991720940994c538ada29d2497d02b005a204e409892f15512eee76d8ab8976b2a941ee8ad891d30e4453a4813925e35aa3e3cc0d130a025c8dd463ba3322bbcaf287a289c34b342268d3a889f226c45087f900c612c4a7440e9a396361c1aa40c18a72142c29c844f0b1a467c5b080c10a0e03a41e1807307f5113e175925b089e21944b3886911ea219c59782eb0c7613844e089ff146e2b6c5538a53150206fc2c185cf071e0e3426785850ff232e464f44e1848218dc3ba91a707223b244ca8a0b147a1aa42c287c72759113e1758fd7019e18ec22787bb0e1e090428984e117860c5418d82f122c20bdc0fc89d314de28f40df8d29072a0e4c42c88130ff2041483a90ab025d18ee067888b10ca113c44788f511122f8c31d874705e245844e98995141629fc5378a3d234e0e541c981bf0b0a160c83a87fa8c77033c4458865089e0c54270c36f1aad113e540931b15dd0bae64584e1273a314c3d885390ede0ce42278bb500a62eec9668e0519b2317c65f8bbf078610ac1fd807300ea03a447480c50b860254175863b04d52efe2988bbf0a5932fe1298cbf07f64bdc7564cbf80e601d407480190411322e2708539259a0fdc1f78e05205a080c0ff807701ca3c1a5fbc1ff205920ee96683f517ed113e96684e1273a14e43b7833918a6113c61c8b75083e1ec45b0883b0b8606b41f883e729ea2d1e9798b4706a920ee61c83f10f6214e441d94f499032a3c5458c4b151920ee41d93ec889f13849ce85390ede0ce461c83e71776322c8cf844f190201c47028c9d23760254175935b2191) (ReplayFast.packedGroup 6 0x83420683ad2b2a311a1cbc1bf06de09040f5918f1116245c104828d1a4904ae4b588f5154e2ba426c8053182a294c3ad8aed1baa219454a836705e63bcc51b89ff13822db418a919103d6033c28783d1088e10fc0958405081210342e78ae30a2a464c44b8a8103a20e5a101ca9500aa17845a681ff8c2618541fb83ef040607fc03b8d15811203942854b4d952a0bcc2f8869d1fea2bbc1b38faf169a259a686c5e10c2618543c0898319ef48b4261869497832b6c2f08da318c60c2404483ef0c263fd48118aef17823c7a675c5e11b46318c7dc830919bb0fbc0444cc58ede1db433587ba98b7131c3228f9528623c4a378c6f10de6004a61dc9bb062e262418d82f7187527f60fb85d31202308c69b85ff13760c5c24783d70e8e1d344fe40bf8eb6251c6118bb901b61a8c62d8bcf19ba1d3405f4c5b81b626242fc890b063630ee0c192049833197419c87bb0ed5250e36c95b30e31116e29e852e87ab1f141ea87ee88a70cf4135805308a6116c4a144978d2a1a6c24b848097ab12fc34d4b8f8a32147c2c78eda968f10ac933919e892b125478f480985ba379c34e801481970f8c56281a5154e2ba426c833d0a8e1dbc0658adb0a0e2b8c2e9840d07a210fc45688ab120231d4693899b15a1069633881a5156e150c3b781a5156e4cbc2a1833d29e60f1e283850b07e20f9c85f8b46834b13ec40484fb171e13ec4ea856d15a20f1c0d24b0996124d125cacaa1154a2a7421c8a9e96f71b5c9264b698b76004a599c0e50111268e6d28b33011118ee31d8ae08e530a2439449498bc24ab23d6c5d91f890c661fa831888bf10741f3845e859b004c11a93230e060b3239fc5311b7e14b2344c0130476550a2a9d2671fb50b965298a47039e29120aec5e701321c0492540658bce125c820806481271c0c00940918a6a14bc2118552811f3ce43d14089811e024c048801280cb1a0431f404380ca1a7435a8aef00862a5476994508087019474f86b515de1bb44c98a8128a2251c2b88ad102ce308c021865702ba1cfc17286891e2e022423f822f1ea609a41ae95e885cb2bbc2b891d715a105760328e9f0d6a2bbc2b88ad102ce0b942b480898dda1ad45778e9f0d123c7c23e847f02ce004c2b28ce718b616cc77b40658086264c32b86ed0bce1cdca7a806509261a4a032c6ed0cae010c39c82e700ee01945778aed05ca0b3c39b85e70d2a1a4c25b8f170026057c3ad89510fba05741aa835d031e0eb40df857f14a62adc2a280890a223db4916415d8bce1bb4349869506123db44d140658dda195c021873905ce179c34a894b00ca1182021c6570dda179c3dc86b50d2a1a4c4a5863f04560f24021815d00ea0d34230415d8cae1ee435a85e70dda1a54349894b0c7e08ac5048f7f002605744c98a8100ee37a43d6415d8792010c039807102ba410423089490aca0c247504b3982c215a24fac575156d268e2f38cf6817f060c05f49938462195c4a546f98df21bdc009498f8b462b3a4aac42329724f0a4a9c4211e19252e2f38b94927300b455c49378bce3c22491c9f1159509a613489f4893b33642b190eb0b7e4a9c24e934a9233075c11d48eb83e200144c4831302fe41fa466c4610d3522160278fc7022234540d48d928fef00dc01c8ca913a51ede15f87a28af319a462744019502493453943a797e222c46838eab08850da638983ac838b0d7c18981c525d247f213fd13f14bd07162008aac82b715b4554411d89021a5a056cf9f159101a65258add19c22a7a01ec5070a16127462640338a72108c32c8dd300633cb423340159e4240647fd401382b64e2400a80170026010c018811d015900c600b8015002639cc0348031271200cc705895280673314018ce73005a288400f9083007a56e400b80150026071449c875d128e0da4277937b09d225540218b750c3a00c42c68c7d24c650a427a84f7120223ac01993550ade15cc13f8ecd1346252c34e889086d3308c00b80150026071449c85d3003e420c0168a21007a56e44c7875d03ee0c4c470894d0efe2fc4491836904320e9c12443618d76178487241c5802a005c00981c5187625520e2c1c51c0234b20f7c945162208644a68b3d0c4e1d2c191819f0bb218b47c58c7517e22f5407c80ff14721f0c8a28b38838b005c00980151832318a091cc291b0100f601e8d2d02b638049c4403d82b64e2401e937b003e420c00a80170026010c73981230eb6253c47a81c512aa31f45ba81ef24c650a42c681bf18224b7413f41c582b63512091c01f210639cc00b801500d2004c49194a506660cd419b898f06be15e201ec15b2712005400b8013005a2884289801f2106010c475888500d20d844918369071a0e3c01e87431c5602b43ad894d128a2cf463a85bf1336163c09181c4807b056c9c4803d02b64e241b48017002a004c4c7801f210600b451084ef11d62214019875b128e25144708b1118ea17642ed85a115fa1f14310c0ff0c410d8600b80150026263c00f908306c2252c739806928ae0d7c1998335066e15e660c93ea86c3056c9c4802d144213bc120801f2106005c00a8013006639cc03487770eb6251c5f18c230af2248ca5283611f5e0ccc19b9143131e498c14c88e1232249d476180ac8af30da41c6838f003e420c0ad93890eb6251463a802d1442005400b80130086)) (q (ReplayFast.packedGroup 6 0x1acc593869d025600b475b87c7122e00b4a7e4917805a0ddc54a8a8d0dae47142e38c208f8f2b9c1bb8a8e825700b43598b272bce1aec811812b0f8e01745cd47c7805a039ca818df90a8e14ec5518aeb15da2b7c6888ac0825704ac35d8b270d3a01745598aeb149e036c10a45c198ae245c044412b805a1aec3598b2720461a746a985c1289a04ac29c8bdb21dd04ae016921921e200b43e39475152a2bbc5628faf0256259a3e3d0f1005a3adc3e08c1f1d811f0636b93fd0f8117065938d53005a0264a2690f1085e1f1c2e08eea8f832b0c55287c11af6319a775cb271aa6408c2b281650112435476bc02d29e93b0654a8a831a222a1a3e3c5391c0a1f1c86594b2983f1b5c60f87a3073616342b290ef02ca30dc86a80889d7705940444eb79dd63bcc5494d5388fe0fbc6a94e9195da2a441cd8a7c8547139c1514b27a046059c2b4847f13e30c24631497f89ce3012184c3070611181e3ca861b06ba2c9a122cf930025042e289858f1dae4fda084ceab02123b02075c11106763b8c62b80ea821304240858acb005a54fa085c10b021229ec2a3839115d227c43b4410b8a8e3adc574810b13e247d2085ceb715d21554748810914f6151c75d8aa11d562b74532867707ee0fbc3068607048a21d446e89a7157e042c78387530a9607942848694848b2b7410c855505e22a8451589f3136a32a41c7838d01de303455f840d09de163c6d3824523c61b543fe84a112fd3ade0848eb69ddf2b9c3bb91731daf00b4565410982123a462a3850682133b5c5738e9115d20e2c547833b02113b5e2a3833b0ede3b5c3038f750f6236ecaf34ed79d563aec7778abf0a8e0cec3b78f7515422b7456a8ed70ba61ec49fb8ae91dee2b2c757878d00193bde56e84ef1b4e0e2c1068d13151d3b5e5738e910a8e2ba476b8dbb2a253bbe0888c0c9daf514c76b4ee1a21a25d2769ccd91da52ebe0068a2d2489042e0858c0d175d3b4e51692450d253b3e17885d31fa53b3610c91529d773aec748953f1d761e0c19d8eab0ae22b2c0168cc500b9218e7d88863136d3aee5738eab1d763b0602e90fa9d773aec19d8f750f622ba4a89810986023b04084832e9d830c0476b87529d773aec67994f09d7715243d88ae90a0e3abc1f892f32a253aae7558ae92a263aec53d833b06020cbc08493711b753aee75591c69d5f151c28580e725953ab62bf8ab09d573aac68143f98c9a3d545c295470c9a177c808854707f23e8462d4eab805a2b2c4f8c7b113e13a6e3d887689d2300b4745c57115953a2608593708d8f1b1c5a3948508521cfa6c3c01d0852361a741c33b0a823f1c57a8c57273214ac7144e7f8cb204ee09d8b029cfb01744c08eb9018e004a73dc2eb171133162a18cc49acf1be43214c918cb60ce46484c379ace29ca419c547106526062a0810f13012c0e5818c369ce7196c19c8e4303ce014c648d19319220a941044e719f1229aa732c339250539662148ee49ca7063caa84db3867a27e26c0c5cf1aca33ea607c7b1181d2dae3268b6a994b197c6f54c8f9f3619da5fbc7b11a052c8e583836f1646259a5cfce7f14a52de68e7835a964b1c1438380128c6b1ec4500401589b20b747f1892d1092375400a411b84c64cc42f086bb127a193408d805d1f361ec43b083618c6a1aec2f0822306c2460434946358a5a14c40d786351e52170a08dc93d0d764cc47cd8c630f624b3432685e107de3034064914b0606079408d86990d2a02545cf493d84c640b45928b6b0a72318c0ed893d0a152dae2f086bb0c26438c81642638cce098c592c5e30d7640b430983ed078a32921a6c01d0036390c29e841b067214b429881af1b65098e333834d05d6446c24f82eb266201743338e430a7a178435d902d0c26098c3c083f3208236021a6c5e10699255e4ab87b103490d36333834d17ee022224fc2eb0bbe394c1a6849f01124e541158b78893f0bac33385df003a10a47728b030bbe2dac35d83ed191e2c9424f4e538bbe199c1758e531f1e2c0c88d4e538cce108c175911a9c8b15b45424e31881210fa717c05514ad226617988989b4f10346d38c989bef37dc4894e0b8b262aaa65ec74d0e9213bc54d8a5f148e29d465e8ac89c0729cc2778a749c032b142778ad09bef23744d34def953a2a0c52c8f4d153d37665568a8514b63d345574c7987162a22066c0cd011112f663c8a8082270bcc54a403f822600fa22ac4bd08aa1852581c53d0cb2108c58184c90e7d18be330862e98631d646188c109b27176c47081d30c552fe65fc91eb1c06004a6bac4031ae93606018852c9aeb1b547c74d458bca081222ac455054a0ba2698c70f020e4712696d2950669109e16e88b687f3177c7dc876b067e40346c383f9084e50c2692c4c90b7d2f162f08bc4994b178440c878096d7193440c911a969b196c9ce4309861202224a4c4c50c1706bc0094515803a17ac7ca4397824a4cbc0298ca515de16142c18f1f037e0dbc27d866d06721dbc6418539265e2a9c38783970a2a182c433886118462cf463a8889075a0b3c1378c91041a2b8c5b5840d0e921464316858d0daa25246ba460b83d62db418d8a95019e182c6dd4515a5c20ce4336919304e209b41678731041a0eb430a888b0ba2243c5b54397837e0dbc19c8a3713fe270456d8397232609c41368ae3059e) (q (ReplayFast.packedGroup 6 0x1d54263850f27de2f3458644c78e861d541e893ef0d3a03946578a8a83c319d454a400f95122a4c5418a8b1332283c2638a9109aa405c0fc857d03c2003a26aca8b1332283c2c081e11749131e5418a8b07ba266450789d71636131c3a4874d1fc213f42fd8ba50306422a263ca830eae25344588a8b07ba26644eb91e7179e534c06b84c71fda17ec80b91ef03f21f84794804909aa111a263ca8b0d421a8c79441e189f601742f38a8315160f744cc89d71e5e1a743618fed0bf6295c8f7865b018e131c87c875321d6078423f80ae9e5f063427d805d0bce00b4a354f299506283c4cc84d9151200b454a87ef0fc6327c54583dd13ae2c6c3ab8fe1129a25145e788b1176231d4794844716ca07dca6980489e53174c2ea8743193e228c8f78d8b24d202c4822841883eb1a8c0fa901696372a2c54185d716353c9e3d88f258ae22a4a791c7b1152623460168970811f2a3c36b8a5705ba26644eb8555011e25d44bb890f1b1e5664ac6871d0ae61a8c4684f218442386278fd59123393c4e351836b03f246ba5f2c75917ca2c1a784c1bf184d3c1e2c685991f922a1a14dd0ad062e0c6c902874b053648da781cfed0bfe3f6414d926a9dff0cdc29f88849def0bdc06b83169dd71d143a4874d05053b0682385fd0bf607c41ea420180ee08040714e918a7216fa738c7b10f5118ce31987529caf174c6d34dc389b22b9a6a9d58f284934660808dc281974cc406547c18f822bba2a5c02d0a95247e27d891e99fb1e64ab4496f82c64efa4a1c74b23c51afe28986be926f174c4a1487f82c651a240ac3911e3d18f618e863c858b00b440a40ab8dfe02aa0b8c2c502e11f5e3768936860b0c0493c43038dfe34620b9c02d1eb5058e18181728113058c044416982d2022208bc11701110386070808881c7038c044416f82de0222062c0c50111032606480888187030c0444173860a0222057c0af0111006e00d8172803300640b946bd8d761af455a86bb01ca3e9235ec6bb0d662dbc57587d715ce039434e86bd0a7614dc2e287bf154a13643af894d128a253c6c78bb111ea335443f863a8d7b1f5c07286bd0d761acc34e85e10a0e0fd41f7896f0ea6152c9bc842e92df2a945738ae12bca18ec4b78cd48faf1aec5618b6f15d61f5c52880e5159e1acc5738ae1146627ec4de902302ea1a743df875f129a25142b78d8f176231d431d85a1256203dc8ea8d3e8faf1aec5b78aeb01ca307c5678ac309de408c3af894518ea523450080e70a8a1f5a66ec099012a16fc96a4cbd956a1ddc5554c1f959e163c561463b99fa18ea5b7c6bb01ca2804302c1650cce039435e86b30bc243c4302939d0a72141c6b883ef181a39ec3a9921d0a9518160b28b5716de17846dd90f101ca1aec359869d12464b8c30284ef0b1e307c4cf85711549307e47888d90ecf15c4a4646059352287c56789e71536291c30281bf0ecd2dbe87880e5204605d435d86b312464b8c3e389a9143e2b3c56489e714ea2a6c523836f037e2dbc44588f10b060e3c1d6928123a91f1e277858f0d7e2364478899f0f8e2a924cfc58f09b2173c2b885c48c1b15c453a42039782080a219d43d0f45059635986bb086627d43068c1f01ca17843dd8b7f1b763dd40b2899f00aa4484760951298af04245264c1f88661aec07288fc933f267c56149f58d76039421991990d661a744fa953f24b6307c58289691b1e39c260fc6bb08661a7435980e524b654fc8cc8c1e93eb1acc21986bb01ca1a7460c953f24b646644fa8c1faa7a1b5c1c8928914a927d64fa8ad098331eec5bf443381ca1aec2198a008c133cbc29645c5837e2942219c5e10b8a10cc3a9853906060c1428383ef229510ce60c85c521e217843a990cb060a02241f78fb90ec21ea438286810866182260cc5c50bc21d4c8658507060a337259bcc991535267e5738ae1159e29a45528d1714a1171681185c51356150c1fa8f87067d171607286bd0bc217143a985390a0e30341f780c92296152c0f290410a121a6a2e2c6b30d76408c07285c50a8e540a2e2c69d0b8a4b8a08fcb37023d171665e8e570b8a30dc65e8e570f8e163c52f8ac923be291a2e2d277197a1f1c35f88db1b1e17123e3c57115351afeaf894d70a3a326407c8a408c1b1aec0728a008b8b15c426c8de714bd0dde2a18a008617168c97641658a723f5c306850682932b9c5778ac315c22b3c0a48aa482c3353c57040e5805a1aec59385e102c2354c48b80e506ee519a072c5e10f8e058435f8b271aa6245c01690230c9a43c43a984c703c20c2c0b280e50aca142c7028eeb0b890dde35d85e102c22c9c6a98917005a3adc34e899f06ee3a424cfcb2d1521245e86f90cb0111058635d891717361aec0168b2702c253e2416c05514d9058635d8b27005a1acc3e3882d0bc21afc32684c72046031c00f8161183e267ca6e854c933f1acc35d802d0f8e2c9c60c899e983f1eec5c248cd8f764032416c82d0d762c9c60f44c788fa1c0446684c6983f00b4a7c482d922e1f1c35d8b270d7e1af42f092ab18ae2bac19e93a3272a1dbc063875302ba007c60f882d1dd7408c0b08b390aca1a042928f8e82bb11f40ae4c578d7600b4359857f18ae2aca6bdd2c50489315e3dd8db2922f00b435d8b27122e53f260fc2312741245e35d8b270fce1a741bb47c78d76) (ReplayFast.packedGroup 6 0x2a1c2cc839114da1f1c22f84cd1bc2173c38e8c5f11e21b5454488d909de179c6ce445f811e1e642a186590ed21eec22f85e727751f1e16e81bf126624d447a87dd0b9e32dc1b58e3c889f25c4047420583ae08121f2c08f001e2a141f287e70a8e1f1c4cc8a0f13ae3c0419d910315160e5460143e58fce003c54287c7086e1c3c0478a3f00a60f9432d839114da0ce4063814287cb136421b8999141e275c52b88c5008e1b7c64088f9116a35142228c03089e0f92640c04705ba06fc412884f0fba04d479d8311196d1f9e0078a850f8e13644cc8a0f13ae24b44998ddb109221946ea88d911ea35148ea87e7147e06fc2e7858d0b322a1c966919f07a2413a3f3c437001e2a1404788330a8e295c7718f0106763a0c7839103150e173c54581b3029e053475a80cf01de093c975843b0a411f1e21b86dd0f8e2314494893311ea0e44536808f1b6241d454381bf1d0628fa3e3c59d09b21e64387808f0cb620cc73d8a3f150e06fc6d89328801f023c4cc8a0f13ae13ec2b6857d0b0215fc3f38a89266200b45478a950f8e2a0c26c8af31516003c47f89071202376c47a892b19022a1c6a28c0320ea1b740df88c51cfa28fa6a2c59f2b05300e26c91d517ea1c7c36f8c02990331d426c85991b6243fc4e185cf044e1b7c0dc8c038ff22e92579c64d223525c64ea833b1df91f1e0168a95011e179c37d86591dfa179c48b841d1b4a11fc77290cd1a491bee32c8b02874f011c2ef8bf1074e3e8c79d45a98b52300a047c08f1c8903ae2a080ea8a4707ac5e241e18cca313a0a3c0ef0a45023e3e386fb011e051c0f082a78a72435428383ef11a1078654787c715061bec1538a57011e2a3454381e115e62a520f0c02d1512345c51f8f271ee9051e3e38a83054e295c9988a9312e2151c29c8a3f150e15c40a381e092e34cc4549836f011e197c1538a57151a1f1c54186fb1332283c4eb8deb0ede2a5419d8a3f008e06fc2f089710392051c5438507181a0f440778133103a208461188b1232246d48fd839507262bfa0a3c1bf151a266450789d7081a1664906896111da221c2c2858325020e540a3497195060a9c52b8047151a1bec0478999141e275c7dc83d107de2344543840d0b324abc22148d1822e30323e3c6fb054e023c6e6854307ea1994028846908ca12e472f84e387ea126c2718c4f0c3601d46a246fb94da147c0168a891e4e023c0168a891f363c92224c3f51cbd0a9e2248a8705d62a4c15388d129e911261538449067a28fc536808f0df62a3c1c881bf152a00b454484ef0b1e36042b884d915262a0c3d88b7e8df74cc4549839111a22a52224c2a708921bec3da94f48df7023c3338be1150e2a3c224808f13560a9c53685130a3e00b43d88a8916ae1f1a28fc39115291126723808e854f023c33382a70ea2058c1f78b6f0c250a9e631808e828f3b249a883930ff502ee6b289a6811f2a345458e45011e00b454480bb028e3c9c9978a83067200b454485d30eda14e454384ef0b1e39aa0a3c08f005a2a2479380bb011e00b4722814705d625c20a3ce45011e02ec63f8a8314da0a9c546802d15122a1ca3684ef081a147c46d8b3d1a7a384205dc08f005a2a2405d93311e4902ee047802d1c8a02ec51f84491eea29b475a86fb12e2211c3c98c23028d1126791808e8177023c0168a891e4e295c0928a8f05ba023c0168a8917f23ad4543897109de163c3c9835d050a222c424886511b2093c18d81270a39023e54a8f0108922a1c04793310cea2a4c5468a951c8a2a2c2e98999141e275c64085470a8628fc54180530b32103497d8dd10dc63cbc46c890f0a32148482c8c47017603dc51a8a570cda0ce486d4f2f92ce568cae84c81811e4cc47978c809e8346a472b4f2f811e2a347228a9508922a1c998867515262a2c6a382411332283c4eb8eb506de2f343548c711e5321949648d41063531c64ba8c71072a0e4cacd4449811e4cc422489709903295c5b0c33918d91126a7a8e450a72023c224866d265511267228539089211fc98a44499c8a432c5458a570a72023c9988675152621fc08b8b610b5e16cc5ed842f0de22f34ab0869d0cd64b34702844916661cec1718076811f2a547228a8d1516174c54795331526023c5448efd1e522a1c1758539259a4c541e88eb508fe17fc43f88ff08062d9c6404f29951a3bf472290cb09f62a2c50789d722b62a0c2a1932f0a0e142c52b83e716660b7475a80e325964d4c51f835d111632da047ca950ef6164c5468a8f0dae1e8c4ba890f2a662a4c7228a8b011e0bac7088eaf87224cbc5364e4580ba3d12323c5470edd0a9e1538a89067a3abc32387b121123912757c2a712e132be54189a7150d191e54a82a715122a349988caf12ea23643238263150e269c9d18a828c8f2a3454a82a715124cc46578975121e2a3c36b8a8b1902310c201820d0c8e0bac7224647867a2a34708804f0a9219c4232864701324dd2153c33d005a01742a38c6d0a8e540c19e8eaf0a0e142c98a8b0d1ca60df400682a7205a09c40278cd895e704ac5448a8d151e295c16e86d7195e25dc6c7871d118a13343328dcd0a860fd4579412b8eaa04ac0c68eeb82c6318a657cf390b2610ca4b8c97115252f36a408b04963707c477591a28ceb2a4c75b802d1da113563a19562898f3ce4a0d877d0f32))))) (q (q (q (ReplayFast.packedGroup 6 0x7dc50a86a7137e2b8c3a08f6528e926fe53581f706c2294c55380470332179c329875312960bbc106824b108a2c44658830128e91a9e5778047146e27044ff8ae909b239a447e800f0d4e22cc77d8447088a2b8c1e884030bce26fc7c246a78d3e07dc483893310d204e42fe8fed0d4e16143a585d707b61fc418b80d10f9128569988ae913eb3cec488cf8910990d865538a6b06c22a0462e854713ea4cc45779475122217c40fb8a1512ce0dbc5cc8867165e00bc34e88fd031a142c28380e32b860fea488cc5d13ea2b6c1b08a8114d606649988aef0a8e2b1455382030bc21acc5e28ae303d6260c10c840d12222e624fac36115023174535854703322a9c5628a37138227fc57484d905ba32545718219081a3b3c56d85e113ea3bcc30c83b7071a0f4479b8195087d3bce53582dd03d6260c124869510921b544968fe2992b0d845408c5d0a8e179c10185f1192a01540078ed99f0a392e285850701ce2576586904892231a54488886688773e8c7794361867651d41808ef1065e55cc2f78dba833306642a08e4b156e0d84741879a86c32a0477181991c962adc2a08a6b08762bbc9988ae905ba25745718ecf15b63fd449e95b106c13b3e10c81f71d9e40d24aed4f5029f179c2a08cf3290a368c214919f18fa485c0d7876303861a240a7809b092b039c586443ba8ea10ec0cc8e4b156e150424a85f1040512563c18a810a823254329895d1db110ee0cc8e4b156e29ac5408541154e2b8c24a8adb03ee174c21d44958332392c55b8513092a4b3470281371819392e27d8c5d98ba3d0a1b0c93d0c9a178435d933106c131765f5947483eb392c81f419998ba29ac0cc9331280906665298ab7154e011c51b89c113fe2ba426c940502362b6c1ac93551ff622b445a8dd512022094427892d03ea06646838fe30576439a62eca6b154e294c0238a37138227fc29c8c5d0a62467c077858d037e3f3c40e8821103e308c45888f11f7e4cc4577928b0b062b8c2c292cd1c0a0f4406791fb06de0c6c8c890649f7f30445744fbb888622d47dac8251f9d31765358a53154e011c2018aa714a64b3470283d1019e110c45a882518b93b9629c919f0a6206bc7724fa99d9e243221dc36f1d9e12bc423890d1d9a10ec6ae420395b619341014fa781c6142a7d2c3ef13e11d065408ac50e822b1454080f9081a086465a91e111be1d2c43b8cb09bfb29ac5748adb15de3bf434f836f0e8e37f264acae915de29ac56d8efd03ee1a7c3a18c951731130e34a869909861202386cf190e193e8e5f591989f4333545744f9f81ee03cc57f4f999f1224ca7cac3d11eb53e4e04c80950b7e40da7c7c8db1b1e379c534883314013e2602381bf09b2306c459813522fe3fea7c1c63f0c82100c1068f828c8f0cec3234f87958a380479b8d8099632b146588a809f0b0c243a94f83888a3dde5c38d068d4f0b643538cd29edf2a8456e8acb1ede2afa7b8c17b14493dbe2778da69ecb0c047788f649edb57945704f659b76432c4d1816f1b9e15a27afc3011f65361e3268d869eb719347c14f538a7215047a98f0720bd3d6602a800e9eab43a411c8429137d3d4e3c1905f280a0174739905f17d6003c1cd94429ea31bb434a4e738b6a39ca7a5c3d70bfd3d261ba90972359347685f80e889c7037c002909289732dec68e8c4288d30fd4332854308d2119425c84e29e8b197462040939aee339c904816d0125169e3bd86dd0b4e3082793c3091a153c8e1f786189daf2dc418d4b85868e1d6c76b835f068e381c4a38945129e25446118b1111ea1f745c68ca3062a1fdc5e1838514ea28f453d80d9071206fc1c383ad1966442c2e785910ade4752367ca551fc629ba045c0750d9e022a129c75b14f9040e2a08b852206177c29785bb16d21e946ca8d0b04a608d406281029e0f01545f5800e9dfb2bbc56d8ae9164629aa772d1bb28b20fec2864ed98bce5212764c18f06ad3abe36d8ed89d230f0c7dc4e899ce21eac36a93089cfb291c06d8aaa9cd7196c6204e518bce36ea2d2c4ef0b4a03dc28e4c458c560af431240c18cda31140604e4790ca2364189874d1931391620d83e705c12da62dc8b689c7b13bc57c4e118a8e30ba6f0c4c51ca1369632b82310c8536762d985af00252c2619b8b088aa714c4296810f1d12154a584c11116124d14640c42902c513762d5930e8037195426e87368033006c0d58018803754440d5801a97b7327c5d281f90c0525c605a91068fcf3154370929a8f8f0f743a48bab193607e40f88fe11e95147e2fb924088bf0cec4ea442d81ca08e421686148473179c48b415d8ca6252a047c20d1295003e007851f14d9003e0ae8a8f26622a4c2b88a89011e194c0078a8508be14e474190ef17b608e44a5445f811e057454787c726622a4c2b8845f15111f1e2f3808e88bf194c22743e58a8e4d720aec00f150a023c22f8a950fce0f942c1856f15262a242f387c70d86147c53690cb277605746d2847f262a43ac748451f88be147a3e3c08f08be2a543f383e50ade2a242f387c6918b24f462d47e7811e05d42c2857315262a242f38b0d0f8f1d4c0c6816329e9117e047802d151215c45fb8a92889f245c6d2847f24ce43ac2df43e5801e2a141f28a83089e117c7578a5688bf28fc0df870f0a86023c32c899913ae090416e80510066) (ReplayFast.packedGroup 6 0x2bfe4fb89b915fd216e2f0947e8bbb48b430c42778ae22f8c3bc802d0b0a26a43c18367140209dc76f84fb1f5e124434e8c9510f6308c1798b6d062a0a643fa87f1193e215c407882709c617848c8932107ee0fbc2ee84c284ef00b40728c9510f6308c5f1877906ce0bcc2b88acd135227a42c28faf234e12442bf87ef0fea1fc442d8857101e0c54271875918264eb2072ccf701ca2f8c7d782771c1e3a2c34f8ede906f0a6441b8c1899ef427413bc0e50716308c5f18367005a05746868cf7058a2adc68a827715b53456016815d018e196c4c986ed18e62a046f08ec72712294c8758da10a9211fc2924cf7805a308c1b382f319ed34360168c2306ce0bcc02e8cf7a0b603941c58adb17c633dc13bc27715d133de2a383b794a634340ae40e5984633dc07283b69a1b0e5c7b443b786ce2dbc2f083b703d637c2072ccf7005a0e2c0ae86671846177c5b681eb01ca185267bc57119ee0e1453a4cf78f0628042f0932107de245a658c5e71ea132561c58c5d8ae235aa60cc5f522f12e1601689e6876b0ed480f4b31a86626fa28bc02d00d6145c0ae4b138136004a28bc66700d50d961b2909087b70fc49ed435996260d6455383db15b6145c1fa94048a2f2b6c577857115a22e142f080e50c250f6e5748b1306b20f6c5768b3107a21d6c4a887dd129e23d460d894518ea251c6118901154e2bbc51b89c113fe50142bf85850b060dbc5858be51e261d143a387f10a2e1f94407889f019e01341f08511000e14dc06f8ac5037e38741d6909b23a92cc65778aed17ca1d643a18b3087b70d645898ae915de1a7c56d85e1154e0f6ca024b858c9e01aa1edcaef0d3e2b6c34e80b7189e01ac47e435996260d6456d83db0d3a17845768757128e308c577836f170a07ac5b68d4327622a525c2c3b711f90f6e1ac8adb15da2c4c3ab894717c62bbc2b88ad106de2c1470f81eb0bc203941db435995da2c4c5748757128a31d44a688b11b1e251c611843715de17c434f8cd31f422e141e8835907a60f6c60c87430e8a1d1c9ee82db0d3e4f3c26c8a37138227fc1b7851703e216140678c9f0fe214443e187e5232202c452980490a76111456284b10a3a166c8ea4c1995da2c4c5748757128e2f8c5838aee970b1a7c3ab894717c624042fd874316092dce20b8fad07c10bfe2eb82ff11252c4e59d8a950f7a2bb4089835f16262adc3ad89471202308c18a80cf1f362b6c5b9850f27de37e41e883e70d3a2e1471a823915c52dce55387bd16762bb40898b13156e2a54574875b128e308c7cd8adb06be0c540678389129a22c46c78901146e27fc28784d907a210fc3c7869d1c6a4f2466a82d509621baa589ca9506be2bb43ad894718460c5406b9029152a2bb43ad89471846400c651890115d228dc4e089ff1e262c4c2be8c9f23de48a259dc7bd19e52ce63a882ef167507760ee92f296171a7c402412182421fc20eec4770d820772579c18f167211fc0664a1588523ac24dfc0e30a1923363a981db018a142a434cebb0ac90c2e18587a29033164c56547418cca05941f9436182ba0d8421dc38b001d0d862f08dbb08760d84332815d067e0e2c0078beb07e62dbc3dd92d287e717841f9430b861623a2232c0fb013248b221dc361119a1784332816500ba0fce30a861313060fcc1f484c286c3199478383258bc240b435d89830c2633dc34c415d94d60d840ae83250cca1d042f084650c260fcc22488191a1a0174a7a845f08751d06192815d06c21124a02446582ba0c941b084490d76039482f8aee889317843328f9118310d86998832502ba1124a02432582ba0c9462e854306c24cc43358aef08ca51d49988f6511f912be1808d1d0a1911961b78adb15c6174c53581f715022e64257886707a22fc459e8ecd1aba0114201846486c3057462e854315b60c945718a6b03ee0d844848e4d17410d865358adb064a2b8c62e815d1bfa2ba40fb884f10d6488c4e88219001e2a042a1836106ba4bcc18d83f125f10d861808ef12596432c68a432582ba19641928c73083a179c7c29474864b057432c85e706c231744ec8753064a01540078da30612107490b4325a7760c94960443b95d2294c7a18beb001e0d7c585888b1f550d860ae8aef0f763bf47b3843a83331074184415d86c206640ae8f9d1e865014353cbeb15e601720aeca6b06c2294c553804702ba1a9c57793310d762ba443481bf116a209442787dd026a3cec1888faa8d4f05742f08a6b06c2294c553804703321a9c34e8869116a213c4df8ae30e8236eca3a49bf8c9a316c30a820d213121a61b08a53154e06645628a6b137e2ba426c8efb10d23fea4dfca6b154e0d8452980470332285456246a78f0605745358aa706c2294c0238199158a1a9c45989bf142b4f8492c8e5e937f2ba426c88fd1df63fec07288699f2a2b8a353c78302ba1784553893310d21a9c57488fd19aa039436a8b73076d1a9e0ae85e114d60d845298199154e1acc5e281eb13062db400786950dda2b8c6dd874082bb29ac1b08a53154e011c0cc8ac5146e27044ff8adb03ee285457786a7137e241c42688690272092c82a820d192a34dc0ae8ae2992b1aa435587f106de46448ff87c8937f23745538199158a29ac1b08a5315b607dc50a86a727c226fc79b8e010a3126fe5538a6b06c2294c0cc8ac515b6)) (q (ReplayFast.packedGroup 6 0x16403e805700b6023c512837f14664cc451586d722a224b442482410be2453a1f9c79918b90dfe1bf8a2b00f201ec02c807d00ae016c0478a25014602941f9892d0e3a1b5c62e43f384820fcc509807900f6016403e805700b6023c51288491baa0edc505857b089e03acad6444f80f201ec02c807d00ae016c0478a2507e6375450995ad011e21241db8a0b0af60fcc227879a8af70fcc2278dd5103e284c0508a030af6285c368ce4d20d915ee06d8c84889f375440f808f013e02848e485410a72280c9ac8a1687e70dfc51583e3144619941f981eb089e24d4269c7dd093b0dbc5e1444f9456028c0528e6f0e3d0fce1bf8a2b07c6288c332807900f6016403e805700b6023c5128241014602948108849125a1c7c38e869d0dae28dc01683f287c701e403d805900fa015c02d808f144a028c05281f70d3e30248db871e876f01e403d805900fa015c02d808f144a028c04f872a872f00b4500437f84820dbc5e1888b1092453c1b78bc3111621245e281eb20410b161f38506848f0d745e142038146027c8b4408f840628ac0478a33014602841b782c50759080e1bf82031fee288a101c08f1466080c4a5820d048e0dbc5f8888d1785091e0fb80a3013e091a1bfc241130607ac0478a33014602841b78327075a28bc445888910ca03941898a0f05de2de41a943318d6632c2193c759173a4082047c2410406023c51182e71f36179c35d902d064a260c01686950dda1ef2173cf9b0d7640b42f393310f620c944c182e7163223341b08b6a85cf1aec81685e7064a260c34a8b190e060b9c775891885cf179c35d86130c8a112c46242c58406179c051809f111622344248d8f0589023e0478a2b0be2090405180a5229e2fc4424888d125a2f0c869871e858b45445eb824c811f4cc451782030146027c3ac894d17e2023c12642c18d2a1ce419382c105d1080e1628a2f0ca628ac02c805b00f201ec03e8057040624fc120914f108e21344248c2311ea24b41738a3313a2283c67987b122a23d8c3d080ca85cf028c052916e858b080c1208759129a2fc48a7429f8bce10a4324852d270e14c2101c64d0c9e284c3258a2b145e179c051809f014a1d744a68d8f17e222c4810844703d60f44719861883ff3a448cd41a595963a3c55f4179aae603320aec0bd179504ae2f3923e81970574065812b15d205e40ff88330cb63994101876914a639ec54085f10f7606fc0d28aa709b23e1c2838cd918bd07fe0bc80cb02ba0a7c56d86670c0a17840ff429f858a2b8c0bc812b0196057412085f10ba60b9c0d28aa7053e141c66c85630ad24c5477c816716b225740b7429f958a103457484d913fe28dc5688e011e6e113c4d38da9037206fc46d86db0db20a7a173c12b15d22bbc34f8ae30ba60b1456281790196057428383d10bf6241c60d88b31b1a2a9caef815d02f24cbc54080cb0a16033c56287d514a50b16571817902562ba4065815d1cf60bac333867115de2b6c553869f0ba60b142838baf1a4e1b548a642c582ba05e417588fc82f3032c0ae82c51e8504ae9989405266223f40ae80cb0a1604ac54a931508ee11fc1db93312a06038c1bf8e9f00ee0b9cae4412b81960574998812b1b8e294a095c0cb0a1604946d190bf134615a423f8dcf1f09032e0ae80cb09f6151c2a18c8314a62a9c095865b02f24cc41cb8aef15020e1440a8a952462268c4a593e10b1a083474641798196151c52981bf0256150c553853902ba2ba426c85e706621d9419c8a811f0e0f8c5778179070a127454a850f1f0a11fc86743e399e62d22198c12b02ba031c0658543154e2ba426c854714a606fc32d805309f6320c29c89f902864dd43dd8a81041a03e47c38ca929e621d4632933511ea0f8a095c15d0196151c5298331072e14e427d8c830a862a9c57181bf089e3d9454a812b15b6134c2c68e2489a7174c1af8ae9037e10344e08a371f7e23c46ed88651baa2364487915d295e32b48c88fc320b21b641c48d52889f2b4479b89a71aca3efa1f1c58d1f7d032e0ae80cb034a5012065c3e30a82501455b815d0196196c2f3856d15a22fac54a844f13c90f8e2a6815d09a62a0473983e289a70e143688a9486632b8c5298a81138228dc27d85390a862bc46418aa706c623b44438861103622ac26981bf17320e145778a9526623efc2c683311e6d134e2068a8114a627044ff8a37037e32ec6599281071a0e3c57e87ef09a627821d0c47f06110d8e20680f9162231d46548cb5232a567c661873482f33e3454086670be20e145e08a94817b09dc1c580bd18460d9c179831517fa29ac1b189e9004e05e464a8be307423eba05ec57b04822ff40138c9510f62f8c3bc836705e615c47d7829909221f4441b882b11c202f4002939a907328a4623457b984642c205ecbfd17c63ebc14c877906ce124464a80270fea215c3e8882b10f60bcc05e9090857310345cb4159804e1f443f8883710561f2447084f502b105e661183671be205e443d8be304ee1de487b8faf092232542bd80270fea215c15c855d10720bcc4708cf7183105e613b817919ef090402a417997fa2f8c7d7869f0ef243dc43d8cf702f250ac15c81cd24fe215267bc02717c63ebc3bc849121ee325443d82f30fa21fd441b882b10ae238415c80bd817a39e215cd42b057241f2609c5d31575) (q (ReplayFast.packedGroup 6 0x25344a788b1167a306c3bc813113e6036c33185e10d66277c6c489db24b234ba131c4d313fe098c4fb861d007200ec70c875913d6251c4a68945167a2c44ac7862d0fee174436a875318460c040b189d704ee0d7c35e8af716711de601c803b2a41134e13189f709a62e4c3fb44d38f32098c3de803b007227dc70c89eb0f721b143ad89471846178426980551b76275a269c6630c2a07ac6dd8ca313ad098e03589e3007200d401d826313d6134c4ff877913e610e462189fb12262454459884f22a60e444e789d305d60ce44ef8e431b16276a3bcc4d304c627ac99889fb13fe01ac4f18039006a00ec6238915109e454c1c88f53139e2d844e94735921e311a395c4c5274a10ba131c26313fe134e01687b109a6279a131c2630f32273c30e872b13e6197c02a800f16de34bc5e289830bc21a641e289f08e5700e401a803b0dae18b448a884f1a0d098e03589e30c92277c13186d18afe27ea324c26313f614e46b889d30fee0bc4437836f20b9182e016857113cd15ee2bf89de87e73f3c4e5406b80d6279c1f984d38ae227ea1f9c3f313ee134c99889f300d6279c2778513006e00ec3d889ff1e6e3b845bd44d380d6279c2778039006e00ec7cd89eb0ba647821f9c3f300d701ac4fb802d13fe00ec01b85991c4101ae30e805d005a27fc0358599093a272c26989d307163d9400744d3807200ec746449d8c8e113e1c889d280d700e401b803b089e27ac623891311ba01ac4f3802d13fe1664290406b80d627dc24e89f30cd6276c01d8039089e27ac6fb8c46893b00ec01c844f13d6311c59e89770ba630943a284ef13ce00b46af89fe889f01ac4fb80390076197c33289f31ed622ac5b38c750c561d248a4444b8a2616c2224d153139d01ae30e875500d60fce4f384ef0eba33fc8a443e380ae31d480280ff176225fc3db831f22c50e96768877f159d0dfe3a187770c4a2b221b0c35502be4b2a123c289050205a40af80bb88ea01da052c335065e0cdc94a40a395964cc456640a1931e2b0a04fc69b00ca1a5203dc07b0dfe20cc7388396811f049462b8ac3183e2a946e18f8f0a3101ee32d85e70dfe39c40638e6b0c8201ec106863f080600b4047809f15862b3c03e8a7e813f023c32d86ff0bce39ac31f84030c820834063807b005a15c455c8a751b363a32047c6ff1ce200b4523857114a101f62c78e8c80f72da4731407996d24f3202dc0570046443c026405980ae008c01a87fa80af027c51780a100ae287c02e8d6b06fe286c0478a0706c23d8c4788dd50722282c99791c880af0f8c1bf8a1b013e28bc02b83611ad64cc451583911ec6282c12388f280af11241bf8a1b00f201ec02c807d00ae016c0508a25013e28bc0478a07014628dc3d88c7f142602ec1d240a3813e28bc9988a2b06fe286c03c807b00b201f402b805b0142289405180a51b210dfe050809f145e023c50383f314660bac1bf43f3811e281c04f8a2f07e60ce450582f1067a280c1b7849d1116219418a8c97019e381450b43f3813e28bc0478a0708920bac29c8a3307e631b2224c0a1013e0dfc51740a1813e28bc0478a070892282c050838b1d7e283a224c3910143023c503809f145e196c05080a5146e35ac62e8a330f6236cc3b58a03067211245058fd714360d842778d8086230c4409a43e38ae228ca04fc75b013e35ac51b83e3129e23d47b185710b1a2f4c519409f813e0e4450543e39456027c50580a3014a1d5c1c8894d129e28dc6c788f50e3a1b543d7858d1ec50ede0448076874b163c7b1409f811e281c04f80a10eb642d44a789510b1a0d8460d87dd14362f0c24e835d06be28cc507830106aa476c85f8a03026604d407780db142e143c28587950ea614d4225820e86c3163c2cc8d6a864f30ac09942479b1e22c48a886d5011e281c04f80a50dae289c11885e70c923104201865d215d0846108816284070b140b1408f86c228bc0478247064e28ca047c20300f201ec02c807d00ae016c0478a2506c228bc51586d723864542123c2410142091c4a6895117e21f748a786c52b4d091e1b08759145d080e1b08a2f0eb228dc1018a2b074a28cc120894d12a22fc43ee914f0d8a091c66f43a586c228bc193c75709a62542101ca3700f201ec02c807d00ae016c0478a2506c228bc05180a5064e28cc1f1820302ba1d5c511820d0432283c4a685e114160c046c7871d0e3e0cd436a869d0d2a1a4c3d782870982182a193c78306c228bc03c807b00b2016c0528757129a25441938d8f17e21f740fb8de7076e2f0c1af86b1074a220c48e4361811e0d841bfca1700ba15b450f436186fe28cc1b08a1f1ad6113c1c58a23141e42cc2f081dc86c30d842bd41c38a8e3f246a481a98352070a1b0c361142601e403d805900fa015c02d808f144a1b4450d8b5b23911b462a3836114260dfc519809f014a1b44836844507a2100c90785311a7604dc505876d07221ec451b46d18142029445a88b1109e23cc1db85cf141616347e4457b86c2284c03c807b00b201f402b805b011e28941bf8a33266228ac04f80a11406345c50d85390a0e1b4460688b501de322a1b0c37f14660d8451b857b0daa39c22bdc37f14660d8451b87b11ad64cc4515824122a224b4424914f16fe11262b68a1686c30dfc519933104821e642278a2308920d82227c07900f6) (ReplayFast.packedGroup 6 0x1f5601a80571e7d1f4e01a8fdc8fa3015c01a920c8f9f00d402b89968f9b00d402b89ae8f93015c01a8bb28f8b00d450247c3806a015c8c7479b806a250a3bcc057006a46ca3b9c057130d1bee02b91048da3015c51c467580ae4682324c0352085185e01a8fe08c17015c7f245b5806a411a2d8c057006a419a2bdc057006a40722bac0352215154e01a8057207914fe01a87ce801700d4005451b806a1f32269c0350f89127e01a87c8893b00d43e14455806a015c57e444f806a015c3fe444b80ae00d43fc4449806a015c3e94441806a015c3f94087806a015c043442d80ae1f4220bc0570fe9018e02b806287fb015c3f843f980ae1fba1f9c057193d0e9602b8a34868300d4761432780ae2cfa131c057160109864f2800e849b29ec4ca8a7700ae00d42e986d70ef62dec4ba89771bb6243c44b91ab1b1e52bc87082f71fe62c52098c7a906b606b469240818cba179c6bd407f8bd217ac08a406b874a19d201dc8a9082d00e63ba8d60806b01fc4fb8b93006a1fda01bcc29133500d603f89f7026201fc4fb808113c600dc4e7806b13de00e401a803b049a31bc2ef89db0eba09844a681eb17e222c4683844313e60f44325861684c301fc4fb8039006a2e0a126c07f13ee1d644a68bf122a900de03f89f7006e093404089e31a7604c2040c07f010227da126c07f13ee00dc03589ef04c209344e58337268a0bbc180816313ae0f0c1a0426180fe27dc098807f13ee04444f180818eae251463a8080849b01fc2694131864e272a01bc07f13ee277c09889cb0eb6253c60d80368263098412689cf026227fc4ef806b13de25344a288b118ea16c40ff89db04c627ac3288b09089d098e01a803b2099098603f9080849b01fc4fb875913be01ac4f78039006a25345f8824b03d6455468389f321ba1b4201bc035006e45da0ffc65d084614fc2a9413193be00b42b689e680ff01fc63a81ff0102278a03fc1ff13c600e401b807f13a60bc4191887511ba020601b803b0a424ac42cc826080ff02044ef881b00fe276c03589ef006e47b422f89ca8103206c03589ef00fe276c32c8035006e191c1f9407f810227fc0ff89e30b3200ec0ff89e3006e148446d88b100fe10dc7b5408180fe10dc0ff89e3006e00ec01689e709de163c28d826311b501fe09881ff13c601ac4f78035006e00ec4f9807f13fe00b43da89e71c2213bc2c789cb0a363ed446f407f80ae07fc4f1813100d627bc4f9933113f6194c040807f006e25f401d85990eea148446b88d917c625d42c1849d19b6272c12689eb0b0a469c3f6424da66227ec0ff89e300d627bc01c803b0bbe0394746800f1b76274a098c9df026227ac0ff89e307fa00ec1268d8a8263277c1fe870f00d627bc09889cb03fe0fe44f189df006a00ec26c824d08820f447ad842d0d761eea216c06b13de07fc09889cb07f200b431a4261970a27fa098c1ff13c6277c2738035006e036c098881b18ea4522126c8ab18ea112a0ffc06b13de00d401b803b03fe27ac130901513b610b44e5824d13be0f747dd424d885a272c12689cf00d627bc130901513b600e401a8539185e27cc4888d06849b10b44e5806b13de098401c8035006e196c7398fd713a609344ef442d80d627bc13081ff13d600e401a80371d0615044e982f1089210b44e744498cb61dca216c1f726bd098603589ef007200d401b8261266227cc2f3875305de10b47418b4d13a6273c6838c1d064510b6130933113e601ac4f785e70df600d401b89cb037e3dac64588b484c327ec13085390af5098613089f30f6a27fc03589ef0ca60e2c37685e7001e3964a42426193f61c3c30587ba83ff0984216876503fe01ac4f78e83139616d44e7864d0bbe2c0c4ed8035006e3f3c41083a713e6212c39f8429122d10b60ff806b13de3a0c4e585b5139e19342ef8b0313b600dc7eb89df23da20841d383fd8afe27cc99889fa83ff01ac4f7864d0bbe00e401a81ff13f64cc424f89f3139e361c1fe90151fae2d740f58f6b170e092a1fec1ff13f6274c3d8839113fd07fe0ff89e713a61fdc4378c230aea4c6c83989de83ff01ac4f7864d0bbe1bec49e89fb0fee21bc072800f0ea62fac18483070c9207fa131c8b11ed5098603589ef0c9a2f8413089e717d6275c60589cb13be177c06d82f304c610b44e94263807200d401b886c84c301ac4f7864d17c215b44ef424d85e20ff2035c24d04c6187401c803b00d617442e989eb16de1de431686d50f5227fc36b89f30cbe2f1439c876b0ed2098422a406b807200d4ac78915109e1de44f584492b1e1de44f5891510ee244c459824d04c601ac4f187d51cb61e6c4ed47d586721fda3cdc06b13c60934131803500762f7c82689de8ef3245443b891318361de44ef87f7049a098c03589e3006a00dc813917713951de6427824d04c601ac4f18039006a3f5c32f866713e6341c4e7424d93ee01ac4f1824d13fe098c5fc44d393ee0c9e01a8037037e0c9a126c44f0ef209344ed8263007200d401d8757129a22c459e84451ed6311c31684cd13e627ac36a86b30cc61cda126c4d300d6278c29f824d139e0cdc44244d389a61de64e7824d84c600e401a803b0eba25345f888b1167a09343bc8c470c5a0b3c4f989eb0daa1acc39c873d0cc2276c266844489a7272c01c8035006e00ec70c875b13d6)))) (q (q (ReplayFast.packedGroup 6 0x4cc661805884d70054563915b15364cbc47441e183862ae400a8ac70ba626a499887b5159e032c79b9199072229d419c839318f20534689840d1ba2083439a899683870bac29c92cd1c0a2b3c1e880cf03862b240f08acb0f6a032c5b088e883c30054563869f1c6a2424597886b12d22c1c1b787470629070e73281a994ea0e4403d80ca829b1d5454d8dfb1c8103ee83089f0802b2c244b580cb0f622804584896b01961ec400a806b02ca33ac0a6876101f505962f0866700f6181430983ef1f09053652385e1161225ac06587b515961ec45678a5f00a20f64234888b111a2a6c4248dd51b1e136440440fb802a2c244b580cb0f6201ac3a38743159e1ed45658b5714be33ac32686650ec62b246cb8a9b1dc629d415982190daa03ec0d487ae81f72eb40a680cf01de2f7498d401581f6291c00a8a75161225ac06587b11402151c830838513e2003a07dc01514ea2c244b580cb0f622b3c3da8acb135204940df857f155603ec55c8bbb071a0e3c0b290f7160a16142c185e10aea1a741fc81e10aa6115454d85cf081223c446c91d082cb25ac06581bf05e22c243d88acf06de1ed4565896712da207c43288710fba04cc6a1832307b20eb402281eb041a297c167866704d503ee4b580cb16121ec4567801514ea15fc555853901f6259c4329135263503ee29c8b050bc21a742838e0520c21d4c1fb84c303ca031200ac96b01962c243d88015157228044b580cb01ca291c58487b515961ec456785391ae2297c02883d908d2223c7c48a9a81cb37342a08d711dc6070c0754015962a2aac00a83ef01ca2c54555801507ea2a6c1e88b0912d6032c3da8acb0f622b3c5648d8d115a09dc6cb800e81cb177c48b4015962a2aac584896b01961ed456587b1159e00543268f5b190e191c34e81eb148e2c144b3896d10ca1f745b683d9001e3afc52f4015962a2aac289896b01961d540728a4701f6005454d8dfb20d103ee36a85e119ba18146dd86fc802b2c244b580cb0f6a2b2c26c87b1159e0dbc71d869d0bc2184c00a866714bd0396584896b01961ed456587b1159e2d5c6e68a5f1536178466e81651b2e186400780fb01ca1a5449586d51fc52c56584896b01961ec458a4b498bbe36ea198c6b31ff2260c1984b3f9b2e23a259bc9831da92c562bf8ace92d725ac4744b098a4e032c1c88a750a4e032c4b5cd9718f11fb63ba836f037e16142c1896712c225ac43288d9176223d48c890590f6e0e5494087ed08a92c060d68d7c8a4f340c5fc852695ff2da43d545278f562b2455c8f9b159e16343d486d50dde2b2c57f8a9b081a13649a4913905ba0b6c47688ab0b06149a57fcb7f20ad02766798acd15fe29d40518f9b0e8a3ce400780cb17f2340c55c8ac916022aac7ba8a47037e1eac2c6809d18fe2a6c26c8b02813b0d7c52f809d04fd2c0ea318c989603028c5668aff14ea3ce40658d0315922fe455c800f13521d0c4268a471ec23a2454d4aff99e62b3457ec385001d2bce5868c7f0ffe2ccc9b64af1813202542df4a39889e21041104a37a096374c5c586550dee36fa085c10b1edd159e2c685671e6d229e453844e9193058c4644a3597da3032519ce05259a033cad08c0c945f1b5436b8e71019528ae2dc8ffe94531bfc7874a27813202549964a23aa062c3250fc10b157d286e5228ce11531285e648932f00a5284e53b8a7b147a295461b935514dd283e19f8be08287177c67782c3028517a61f783088a2b17a41ce422b84561452194c16306520332148c07105220a945af4a0b857e1baa30dc619224e186a045c65101150dd60dc87fa81fb112c07e849c83e707cc1ba8e98940f4a4c0b68565061206bc875816d06aa472c23b8d7715e601da502c6db24ad280e0b7856893ff045406649fd958254242c7802d159927ee2af87d30ae60ff24fccb410a5d27de72e86d118911e6e4a28b1103de1e6c15f844e93e7151c52549ef966e2b224f5c391019527a6998878315ba174c1f149e79d0e2aba4f2cc131579278e24e83f287c72b549988ad886c7112c1f94035806a0f8a02bc05706c520e601a80571071056601a805702b1278602b8afe906f015c41b49df80ae4422090c05702411f1e01a80570f8d276e01a80571f3d275e02b8bda93a700d402b8eae939f00d402b8c029397015c781429b80ae00d414d49af80ae00d4760499780ae00d4797498f80ae00d478f498780ae00d463840bf806a015c05f497d80ae2e921eac057006a0f52475c05711d5257e02b803520c9257601a805713f9250e01a80571451250602b8035187507be01a805703dd14ce02b80350a651bae02b80350dd524f601a8dd6926b015c01a8d18922b00d402b895e922300d402b920480df015c03748fd80ae46922b0c03500ae1582113c057006a089a020c03500ae0102345c0350d15065601a80570329233602b80351281231602b93d083fb015c0fe48b5806a3322459c03500ae2fd2442c0351ef1220e02b8d5290eb015c01a8bbc90df015c7ec486d80ae4ef2430c03518a1012e02b804a909f015c968484d80ae00d4adf481580ae00d49a947fd806a015c8a047fb806a015c8ea47f980ae00d45bb47f780ae00d4a4e47a7806a015c3d347f580ae36e23f9c057006a56723f8c03500ae40c20a9c03500ae054a3f7c03523dd1fb602b80351be9) (ReplayFast.packedGroup 6 0x177c0b28ee30a722d1c39f840308525214007835f2456040c03c8b41046a1c2c6ca4165805a280403d802d002a24e456184ef183e2a9433388cb291a2364478892117fe29fc1c281649273199c4658be1067201ec61c416582ca2a4a490c02d002a1ed44cf8ae6923f178c1e286128b97172c1d6490387ea150c87a48ad8312006243ac7fb0759218606b80dd13c5213e3fe8abc903f0e2c06547fd8b32163c065802d002903f63ab894d168608a424683e101fa226a3f0ccf519aa29621d0d2cb02ce475c1d083548f9f291c6568a888f0f0d740f88312885f41046f2842e884b109471f47358e960bd417b85ff001655e237ec6d51891090e56182430ae224e2261c817089d11769c88758887307dc5e342a586de0c6c8d680cf1a7217fa137c26d054a09ba1b8c37126a23a8a0d4c0151ead015e4e98de2802b027421c8acf0f621e4c0d48acb00ae297c16e809d08722b3c3d88015158e0d7422e869d03ee12be8d8892d1a7d117604e84391d962b3a21cc45d1116015c52f81a915960054563869f08ba24b46f382dd0b9a10e43c383ac88bb06a45658015158e1a7c02b91c114bd10e602b8a5f002a2b1c0d48b23159506a6707809c81470624182409d8196015c52f8015158e1d5404e8aab0352466479c80a303ee10e456483910dae29d48dc869d095e291c4fa8a9b1bf61172257d3310a8e191c33b845d8a0e0fc498144399e72394447441a980ae06a47ac43d98b3a167c2c1858506c506a606588e90eaa06a40518acf019600545638acb013a2aac02b8a5f13520c041ec8543198a0cec25783d1080e2ae42c1843916562b2221cc36f03ee351c9648986880f150c1808ef1025621fc865841f0342045c2e1809516010f661808ef100ae297c00a8ac703ee2b3c4d48a9b179a1aac3548e511b762b242f782b3157214e4468850685670dbc2cc8e47130d09de36e84548353005402b809d1556297c5638755035229d413b81f70566291c4fa8a9b1bf60f647288ac90ba6015c52f8015158e07dc0658ac90dae1e8c4ba85071bb639521ecc58d1e6e36ec2f781a085670c04065870f013a2aac02b80150c8e0cec4908ab91e6e0acc33b86331a250ace02b8a5f002a2b1c0fb8aab086e276456486d7102a444213bcc79019506a6065831d11d1027606588e909f6027450040eb87ba36d204ec0cb0eaa028c00a8057013a2b1c27d8a5f135203ac54d81a9148e39f413b8e7f159109de16e86d712ba46e440e8889121a24ac35191ed1f56566438e819f04d70db42ba41a981960cec7af8c7881d713ec02b8a5f002a2b1c21b81f501d6291a04ec015158e032c3aa8ab9013a2a6c48f80a322b62b242f38dbb18f105366f391b71fd9027679b8ab909f6032c04e8a0115921d54051805714be005456389a90dae16043fe8860813b2ae427d8015158e015c52f875508be015404e8e7d03ee15f4500800f01de028c1808335041a488c42389011772308c3e7409d9e6e291c8b88ab880af015c03d80cb11d2015c75f8c7880af2b240a680571556027454d93a3148e06a43cc87b112ae52d455c8c0f14e906a654d93a3148e015c5558241002a2b1c4d481a9120e242460d886b0fe906a63aa814d0146032c02b8aab15364e8c5238015158e09044d486d70afa160442794af10ea0fcc2688393032b0e54225409d8eaa05340518057155616040d48015158e2b242e989a909b202743d880cb22b61b5c55c92fd273a1a74351897d148e1e5443a835d1bb621946ea890f16ca362c62181cb080e06520d4c755029a028c00a8ac71592174c02b8aab048226a43388a9b07ba13642c0857d013a1ec406586d725fa1a74351897d0f2a21d41fe835d1bb621946ea890f0fca2d946c584471886072c2038049032b464424e409d829a1d5404e8015158e015c55583dd0146174c26c8cf30f1e1e4c00782f30d3a0d749f18e3515722424910886b192e291a0a6ca0100af015c52388cb0cda2b2c4198ac9067a053400a8ac7032a032c8ad843915720bac567419580ae291c465866d1596005456388331592174c19e814d28161ec4567869f032a2c3c66a8ab9125a240c966419580ae291c465866d15960054563940b0f622b3c34f85850b060cf40a684d910662b249d18547048226a436a86db0db206a40f38ab9081a06542cd844b0ff61f84669804908b9079e9668e05181a3b4c516906e832b136420685cf032a11140dc81c380921f9422741a9802a2b1c34f85d3214e23c202bc015158e06a456485d3038631fc54d805706724b845ef8acb157209ac0658d3d161e0054563869d0d3e1e3c5674057802a2b1c0e18c7f153606a4564812503ce2b2c61c8ab9037e136453a85d3024a26a476d805711fe23b440d94af2ac64a042e7838d197604cc2cd805883cf06a45648a75002a2b1c0e18c7f153604944d493310cda2b3c7eb85830b0a2ae45dd81bf00ae23fc4b088ed110e206c1c6838f19724a0402c81328353049400a81a88387005409281c3159206a60d481e183ce285a0e1c1c31572005456389a90ba60784565826b01961ec456785830b0a1a7c0df8277063a0ce4997814d2a622334587800f17c61b546898b070f5e08343a2858d1b4d09de1b781bf157204944d48a7517760e341c78277111624b41d682db0ff615d436c916c84ef376c40f88d9295e)) (q (ReplayFast.packedGroup 6 0xe5420685cf218e040e411844b2b51034e0818a7f00622bbc1c58e51152500ce01880d302ca00cc32d8b888067059406980a100a200cc573811d14d202845288ad9154a55044fa416581a60594534865b00621eec96f925a82cb00c49fe80d315ce028408e8ad904821eec7b3931882930f842ff40d382ca034c08e8031030a10dc0a48677171106160b28a690062047456c8aef15c2034c8cc8393013a174c7b680a114a226f41638c491f16061456195b521c2276c0e742c7967a25dc31d418580622bbc08e8b950a8602840b28a6915ce0b746ab805101a646647b684030a5a16343d189771b1e1c742668ee910fd05960188165265e496a0b2c0d30062052429c8b6124b504c62a18e4081a704740188aef01a62e5409887bb18fd04c60188aef023a034c5ca854315b22b847b68a69282a04c47b28a7e8263174c7d48d1e81a710dc570811d0062034c29c813102ca19dc6a541658a722d82098c031086e2b840698c390143028401888cb0cda1eeca0540a1806201e47ba87bb00f2023c18080a11b76191c2a3866b27263bc486589be8143047456c9541026201e419d864709f63ecc018809d15c229a408e8ad915de2b0c05084ef02ca3d045524165823a2b640188aef086e19ac5738b7b102a25d2098c0791eea191c01886530f750476018925b1b2e00c4a7e41038062234a07dc8f111da23645d88e8f1aea4932069c7c115cd023e018941480fb14e407d4079a4b600c60168079006243c4500403180f200b40189327140100c603e8ae1011e01e421b802d15ce034c36a86d90db6040c18e81311a4614f419c933302ca2a4c1808ce70f5e329c7968031050e49e420d863101123af43f4811c826301e4047807d020610145708ae701a61b6c36c86d5086e0e5c2a1932f00a2059454983010f5e3bc479684350061040e03c802d06ee04c453f8ae701a61b5403c802d002a06141cb82c702062bf2163c5c514a229fc4de8c1f158613bc2a785731b02237c38a87dd1279040e1a68a2b166a0c246d18013020649e20c2c08f0ede0cfc098c07d026201e2069c07d00f206140698a5102634e8c098410381863812069cae7030a108409285c500fa01e456c8ae102060e5c1208a7f005a00544de80d3080633c44868913121e240460d88f5125a52bc1c682c71fe616342c8859508b6117e22a80ef19760fe2163ca7f005a00544de85730b9e15d407a90c7058d034e29e81250a5a2dd42dd8b6901a6324c93c8afc884329fc56c807d15c2174c01680151586153c07c88d711b6237c4808d8f167a20947f98d1f0ae60b1e0928ad900fa2b8403c84370b8a52bc02d8132830b2b6403e8ae10ba6023c03c802d030a0b1c60f8ac3080a28042a1932f1b520144201846700624dca202c54926010b1e047807d15b22b8457385d300f200b4691833914d2550416e8a011a464ccc29e8a2b2196119c0d08403083614ac0b18335041a09245a58628830b2b6403e8ae10ba6023c03c802d002a1d3427784e915862ad4691853d14564cbc99984672a82100c7e5890d19e101f603c807d011e117c9d1802d0bce1bfc320863f0842107424b813d858e061203ec40500f201f41cb84230f6a467c9e180330f4a04f4028407d94a200b45618a010bce1bfc03c8543011e00b400a86410c7e0834201807d14fe080c595440580f200b47b38a00811f01e4338808f0cd61964332813194d229fc57382dd15c2086456c85d3137a550417888b72446218c36c8847108a4ffc4808c2316ce2c4469b8d43062e18ac654838f0d420db41d880b11105040e53482dd14fe2b8456c85d32a8222da047c0790cb22b840988ac3005a005427781030ec619c4534866515b2023c66e8d13219608f20f3c1d7047904c6081876300f219ac573865915c219c4332843702621b5436c86db02ca2a4c1808ce71de223220b2ca6915b2550416e835f13a2219c611838917e22224225824f1f564512098c0790ce229a43328ad92a82040c3b187610cd62b9c16e865915c226f47a786a30262003c1af89d107120e1c4338c231b1e222438e83ad037a15d2098c2dd0ba63d7c6898051041a488c4238845109224045b3892d0bfe18a4727871c82072fe403c86590ce2040c54983010f561ea409884c90d061a3414489c91a59040e03c865915c22b0c016801509de19c4534866515b21dfc7a6408f801e01ac7a6407980f21bbc03c87b50f5101e60818aa500f2370c01680150b8a023c56184ef02c9023e0168079011e2804081861d03ce1c143838013146a4b320b2cc1f16062b0a081cae1072e01e40478ad915ce00b42f3807b0dfe4c6476992cd183d01e60168a0100f2040c0b28235846a38142f685ef01c508d69668ed3146a2c920b2c1030a8e03942f087532572418418441038a8e2a94573807915c200b400a8ac3134e236c4588e4d1b1901e61cb80790a8e179c37f8ed30a0d023e0b28a69005a29442e2808f00f22802047caa515ce370c016801515c2345c5008ac314664b3441083d12a1501e60b28a69154a2b9c6e1864d0bbe01e462d820d1f6e0f440478a51008e3ddc7fd408f8c9a177c03c816518b63edc1f78a27041a2a94561802d002a13bc60f8a6915ce370c4de864714fe246416e86150d3a334c0478f8f125a24cc20292b1109223d407f824921b215bc4af40798c9a) (q (ReplayFast.packedGroup 6 0x488c127820d008a179c0a786410daa0c2a15bc60d14fd0a6e9988a7f0c1a4cc453f857f14e2151c6f58a8106de29bc14d8a5503ee28c435486ab0d3a17c401c8995056e29e4159805514e6003c4c08da30de20b4458c8b3085a30a1c1408d9d26690ade4a5813d19610a6e33688ca844b17c43c1870f044a07b4736422594de1a7c387857f14e200e44ca8571002a00b41128a3d037e0a6c52a865b1cf62c145398be311990a6e26c8f891266379a112c57f14e200e44198b2314a907b6016860c83971d5c4a68b3d128e308c74c8313235a0bd480582210c4d05f638989d3029b065c1d64121a5fe189c1fe81cb24fd008e0118027049d00be017814d15bd00be5b8802f09221a74090870f15a607dc4d8875902fa251c570890103da2abc77b81f70b02272c280829a83db1e541ae91ad0636060e8bf85fe82fb12443ac89510fba251463a8947184624040fb89b106de1aac18991ad06361d3417a82f70bfe033c0c0891107a20f541fe8aaf0a22203c24f80df07a60ec454f8537157a32dc28c82d10aa50536090933115c215c400a802d15c654f47b2950c805f048456981f7029a46c44b3818310ce308c5978947005e1d7c0be418383ee0c4c8d68747246e2f340becadf26622b820a6c35d06de4cec570412195a607dc12089b115ba0b74090814d091205f456f8759128e25344a8890118462fc43ee8f132446093c112818300c622840f692371fda1d2c2ea843d0a3e0f820f6c24103ee12243ac8947184625443ee89011e2625345f89223044a2c2c24b417d95ba09040fb85c70b9a05f457181ed0d3a1a7c3888ae10f2a0d74a72888b110e21945d892bd062507b626c85cd091207dc12089b103da060c1b5806311420adc4968cf5057e0e542ba42b783ee376c4328e2d1fda14044a041eda9ca46c4445417d95ba0b740fb802d159215c457087b10f1e1e4c34e835d095d053656e82dd15a609040fb81ed029a219c6118d8f17e2251c38e8de70eb20adc34e869f09221a8c56f8ae10f1e1e543d8835d15c6539436e839502fa28920a6c1ed02422b7416e8ad303ee26c4251871f029a24b41e8848d1bb630548d885fd0eb2060c1b5874b0bae175428f8adf07fa0c5c24f8aaf019e03444f98510894707dc120869d0d3e12443518ae1094624b442492230f2a0d74112c2bb0449128e16e81f704821c746f3869d09221a8c2518adf0eb225345f89223056e33a4112c9b129ca0c6c8ff817b044a21041fe44a38d3a1e3c3ca87b106ba0afc57194e506361b741ca8f7083db2b7416e8ad303ee222c446884910ca30546c79223049e1d6438e8de7057a2b7c34e869f09221a8c570878f0f2a1ec41ae8ae306361b740c0839500b1048656e81ed15a604842ee88671b1e379c34e869f15c2128c3c745dd83da2b4c0fb8d4317320d74570879309471ec430241ed95ba0b744d88adf0eb2251c4a689511846363c3ee81ed15a607dc5858d4315c20d7421a8cc71bcd07b656e8adf0eb225346c78947184617c43038d4307220e341c781eb094612240f644a395c600b42f082dd0e3a379c36a86eb0d3a12842ee869283db2b4c56f82f115ba09043ac894718463ec44a887dd129a363c44a89b10c0e53941c28d4321160e341c7817b03da105c1fe842d07f2289448d882b0952128c0b28cf50d621f144d88605005a2b243e987770abd181e1ae836f21662b82302c39115c504864d882dd086a22346c7888b10ca07dc0908d43173233d424bc35d198e2b82090c711095207dc24482f105ba26c46ed884910ca21c48d885fd1fda093c15b83171f62060c2ea843d24e615d4090845b81ea1de221ac5cd075a060c49e442f8e0e2da2210c02d159237fc203c57115c11016043885e872f143c067860686ef281c0738e9f2ac2572c37880772066038a04ec0cb0f0615fc5b0906b072e0ddc007857f019641ac2b8850b0a0e027485f8fa51a990e5e1bb800f0f06142c28383e7061234721bbc0cb0f060d1c02a8b611e010d361fb83ef07ea00b430285e10ea610bc2a5410d9efe0432163c6951dba1cf2137ce0d15fd09b69c78b6884271c24385936900264e049038c810a69062e7418e72830b1b840194165816605dc0ab411d872229ba069c02d0e8102860c581c6811f05a41aa4033872a1edc22a4031811e00c40198dc8811f00cc50040798aaa2802019c07900622bbc019941b1eca461a019c0a11586034c29c803100662d840478f65080d034e0508ac30a72034c0188aef28920c046d185071de22342050c0d315c2047456c81650a862a940188aef0b32174c6e8851328320284029803314a226f407b8a690cda084c106818484270ce4ae7826f041209b20c2c0d315c2047456c81650a862a940188aef0b32174c6d384ef159e3d94a2440f7837e166402387d111da211440d88ab218e3f4409a8ccb01e603dc0c083a50f9a092a0b2c03115de166408e8ad901a62b842e980330e1e028452889bd0b8a2d84534839302ca061447888ed1092243c5d887d12b6a0e543d1862308aa26dc429944917620d1c18090c31de202bc13c82130da106160508a5100622d8453480d315c2171457785990a2626f42e784cd030a2a94a0c80470fa2206c45581351a8243420c2c0a100a2034c5708033023a2b648ee83d12a822e820b2c59911fe241c5d887d111ea) (ReplayFast.packedGroup 6 0x13640228a3d00f62954023809714f22a0436b8743172e046c2068a7281830114537933114f62a0404e809714f230e45398c371b0902765388261012f01ec52a8045147a027453780c114f6031c3268a77012e29c42bf80eb14fd025e063864d14ee0274537807b14aa030453d8097008a28f429c93550b1a2efc2f38e6308525214a7a40c7818229ec03d8a55008a28f404e8a6f008e025c19f8be114e2036c0b581f510420e9c53b40c1812e01ec02293310ca629fc2bf8a0f14e1027604b807b008a196419f8d22812f025c38780c1013a2fdc53f40c1812e1c3c10080c1018d03ee387807b008a284a063c0970e1e01ec02280c71425025e04b807b14f603ec02a800f140e29d453d933100f903ee03d8045067e087204bc07b008a03ec5388097018f0cfc4ec409781f629c404b8a7b00f629540638a77008a28f45378a1326aa14e42c6852f19262caa07dc0c714ee025c04e8a7f14f601ec52a8045147a03ec53780eb81d62fdc54040fb8cb2179c12280990e060b0c9378fdb21fa0b348df869b0d2a1074578886900c9031e04b80c18c9a01ec04e82e714fd027603d804514f6014452a8a3d0afe29c404e864d0bbe240c537804709b23e0c36a8f990d9d02762bf8a710f0629ec53b822503da1eec7b3409780f6011499886530df229fc2bf8a710bce252c639813d067e2f844ec8c3714e629bc086898d266201ec52a804514fe00e451e8995067e2c1410e87ed150101ee04e807b14f64cc453f8571002a00b4a7a8a070cb6031c2f38c731f0a0f0c23c407b813a196c387807b14fe03ec53780c1026231fc2a187b129ea179c0408097029e10747c2414f88ce096c32240c194e203045398045147a26546298beb109a29b207dc045013a01ec53f80c10cb610dc07d8a710a9a3a6c0a740fb818230dc0228a3d14e6136404e807b14fe06fc2e7822b0bbe09343d88a81097a03ec00a81dd0741093603d8a7f1f3608ae04e865b018210dc115807b14fe29dc1268cf315e61e3a126c09d018230dc0228a3d14e6136403d8a7f037e173c47688f111b223bc4ca87b1150236c450e9059001e179c7c2824d14ea380c3bd92b123460e4c4ed424d87421e340c6407b8e1e01ec53b82250afe29c43c1824f18fd01ee2bf8a7100f643c4537407b808a03045398c3700f62a0426c8a3d132a06fc1b785cf11da23e42c18585072a36c43ee887480f701ec04e40c1813a030403d8a8081831e6404e865b049a29ec9988a7f0afe29c429c8f010182177c363860c81834cc453f857f14e2027409580c0849b1e6404e865b0e1e39ec100ca71029f12f45f58c52813b0a6c0228201029e31fc2a1824d013a29fa126d0f114e629e499887b115020acc53a8e030ae60932159c543008a317c285847d217e15942df8a071e01053e0228a3d040229cc61b81bf14f229bc159933114f61364581814f0b9e1d1401688ed15022ec467e42b3840229cc61b8a7f0ae2160c2c2801514de29e453f802d1502344453d8039008a28f40df899506de0acc53b82b71116259c4c3935116090ade43288d90d7e1d34291831285670e541c985d31ba211544cb83f903f21f0a100c29b05d60a6c29c8a7f008a02760f6809c829f30dc5398e03160501f62b88a7e808b01f40a787630402151c02286670cda04c49418a7714f629bc53c822514fe1ec41758a8122b629ca022c07d029e1d8c1008547008a26ac32f910314f629e415987b115021b5c367892917623564a258014856729fc127c1ed0f75011652a814f00fa08042a3899514ee01140fb8a7f00722f34168869d0d561aa453d87b50ca619ac5408a79056629ba0a7c2010a8e053c3b7404580fa4cc43d894f50402151c02286770bce3b62022c07d0ec6295453b81f7266229ec16e87b1150208042a389d514f21b5c8dc869d008a3564ad88014808b174c36b897512ee376c424890f1b1e17fc1278c4b0e3a0f440228e4880fb08042a3940b0ed2295403e8a6f0cd6404453d8a7705a229fc67982b685a300e459142b7840201f4537900d14f2404453b940b14aa4c4c536407d8402151ca05876900fa29fc15b8cf31a0653d215bd331086e323a03ec2010a8e1da415b8a7905a2197c53d830b1a220e2c539807d001d0c2e54085170ae2149a168c2d103da2a02168ca770402151c3b4940b14aa00e45e686a90d561a7415b81f714f226543cc82b385660154539800f1b4615c400a800d05a22c644df42b7807208042a3940b14aa1da43298eab0c9a2c8c53b420194e215fc53f933114f6080415b8a77067a1db42a4854114de30dc5398d6914f236cc538856d0616005219eca7118a629c42bf8a7f0f622fac25e43259a8a273a15bc20114e215fc53f898b0d4e314a14dca7104c30174629420194e2314c19e830a829f080415b826105360cf42a393311d362a0453d8325029e1b5436b8a790bce19041bbc13d0d29053e2a3833d14aa3a6c53b832514ea07dc3ca835d029e10047948974829f151c1ae833d14aa07dc74d8a8122464b3406783d106364b24433897517e20e2c0a7800e864b151c511429b867a0c92100c5470ed200b4a81850b0a0e09843dd829b20c231641fb8200853700b419e8a7705360ddc41642618a8e142c0168a23031a038c6d18260861700b45f5882c829f4cc453d82dd14ea1e646ac82410ef6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd7c18a817d0db2203442987a709c502ce1d681bf148e05ec2f889a9048216dc56480ed05320a3c38d83490166274a076c5750e3a1c7c0be8829106a03b205ac1dd070e0e2400a8acd05e60d7c0d4894718460c54651894f11ea25346c7887b026226a45638ff103e207e40fa817b075615d438f897d0d4217d442888e1212202d40ac41f5935208920eec34718f22b441c281a9128e02f456783870712308c65181eb05e60d7c18a89510fba253c47a894d167a22c46c7813113521d0c0fa83ad19660b7452f81dd158e07c410e858d04490876731821d159108960c0809c843b297c53a89a90f5e4b549b986d50026189c1068a3904424e8449b883d0f9e25f2100c70f002a2a6c3398d9b18210776387902d1fce19a41e88a9b182213642c6843f0f5e1dcc0c086d503b907d61d582f306be06a44a38c23062a05ec05e8acf070e0e2465181eb129a22c46c78131135207d454d820114be09fc7d8902d1fce15d432783f50e3a2b2455586d90f4d08060d48947068e0e1453a81bf148e06cc3a282f306be308c18a80cf128a31d419b8eff1cea2ae4077814f0a3907d64d48cd309b20a6438e849107e610b420b844b11ca246c258858b20261ac2098c131159507b638e871b0532122c1fc414f8a261634544835f002a2b3479b875b12a21f741c385530f5e1b548798a89070e005456682f306be1d6c4a38c23062a053c565838905b606040eecacb002a2b344d4857507f212448e240b381664232098c015159a04c43ad414f802a2b343ad8a890263251c05e8acf07162ca4568412d802a2b345638139153617542ff83b10bfa2ae42788545148e1d744a3894512a2308c63a87dd171e444c2c6859b0b32165c79b831d0d3a35cc565869f159e1e541ae81bf19460eb416a80448253251463a894d167a2df4208846d100d046e2818aaa81f72b8c0168ac881d72b1c0168ada81b704040d18d04818f0c1c96d40c181b6193c2ef8c4f018e030481140db8c9e177c62786b307ea0e7434080da818303045998d6e81b7031c32783f5190e107406d82550c85036e1fa864f0bbe313c4ad839d096e126a063c64f0bbe0fd46438fb903b6342a060c5e5063102de283850b07e22ccc03b409f940e0634184816f06b647dc1438012808b021c4404039801a29f40228a550072151429d8c371852025e537802d14ea025c478856f125a07b453f8e0314e626544cd953508061bfc2f394b90c7e195c53d90d9044e2cac34e879503b21a5204bc00d120a29f201cc02d14ea28f401c8a6f00fa003453e875f129e23d44a68d8f005a29d44ca8b2914f633842b785730b1a16442ca8e61116500e604f8a79147a011452a853714e630dc01c802d14ea003453e89950bc217bc2f68a77015e1d5c4a3894d128a253c4a88901167a31d447a87dd133616942d08573082201f40df90c7016d00e661b802d14e628f453a89950072251c4a68945129e25444808b3d18ea23d43ee92b1133616942d0857301e6104403e81bf218e025c53b80b7816e1e54448835d10ea29ea05bc5d3132a1a7435a8b6314f632cc4414097812e15e204fc04514aa00b453a800d14fa1bfc2f3809f12aa1974539863f080600da04fca3d001a29f45378d03013e371453d409f805a29d43d9807c80f717a459c40478ba6311c6228a38808b0114016807b14e901160228a77005a29d404b802d14ea011453b8a7b013e29bc0068a7d0bc2090426c80b70a7628f4023875d129a22c47fd844507a2100c309861b0cf607ac37f93c7041a4dba05bc00d14fa090461b8c29005a380c5398a75001a266ca9a84030dfe0ddc9e3409f801a29f42f089950a8a0fd429b8a3d14e630dc3af894d128a253c5f88c7511ea1694958899b0ae603cc04b80b70c3229e40f585a108220e94124824b05a60b64094809d8aea173a04bc6bb00f901160168a75001a29f44ca804514f6036c3ac8947129a25144a789511202308c6c78c7511ea1f7404b85450a6e28f45398c371f5606fc2d2857306ba173c3ca869d19ea0afc7898574812f003453e804514f609043ac894518ea253c2f8802d14ea29bc33e809714f2269c5398f890a7628f204bc02d0dfe179c73b813d013d01ee594807c808b00b453a800d14fa1d644a38c2300fa1ecc67989d114d900e6129800d801a2a040168a7500fa003454087b1013a031c2a1876d00f6011419f400d812e00e453f933114f61e640068a751ab225ec3ee89771b1e29e436b807b14aa01143f58a3c801b025c53c803914fe4cc453d86d7018229dc04e807b14aa011407585430a0e0cfc8dc876f0d3a0032075c03914fe031e9988a7b0182027404b8045187203ea01cc0c1013a025c53c87831eba01ec022803914de150c335833f0edd00e6060809d012e29e453b803900f629540228a3d132a10dc06380470ba610343fe92fb0fa2374437188ff103622ac85290d107a21bec2258197033e44ac09640c1808a01ec04b809d018243c45378a3d01d629cc53c840d14aa011c5408995186e1f4440d88ab02d645fc86840eb813a025c022883a8183030406dc1ed14fd030604e809714f2011403d8a55147a4cc453d90f114de03040168a751a2e031e61c8a7281834cc453d809714f22a0436b807b14aa02740228a3d14de011c26c80c7018230e43a482b914e5031e9988a7b14de) (ReplayFast.packedGroup 6 0x3c8a037cad1002a2b340598a8902422b3c05f8757128e24044d4817d1a6a0354037836b06da33a435d86c10d862b1c2e985fb0bfa0f4418688e1076a06d427984ed015e2ae455585ed084a2cd4510850f050e31341ab41b58ba617f40f885fb093a12341f9406f81aa005456680b315124b745658757129a363c502894518ea26a4037874d05ea0bdc1788a750f5e0adc2c68ab90a3214740cf86d080df035400a8acd0eae251c480908b036a07ec55580d70ff22b1c35d806e83f7005456690b327b62b1c1e88e34836b05d496540d5802a2b340598a8925ba2b2c3ab894d1b1e281459e89a90daa1c1459287190e360b0c0c9836109ae13443fd83af08aa0bbc180836d211629d406a8e5d09a505f65688015159a02cc5448121159e4b7456580bf0eae25346c78a05167a251c611890113520d74979848302fa1b545928cf519aa1c6438d819309a20b6c3fd8455089e20d444e8841008a072c1788e5d03f640042e985fb076a0f820bec015159a02cc5448ce706f60d7456892dd15961d5c4a68d8f140a253c60d8b3d128e24040be85d10bc217b456380af0bf617f449b83d1036a2aac9ed850f05e20c3c0718a47037e04bc0cf8044836b16043fc417d81662a2499e8b1e817f048456780b315122b4405f8a9b025a06d400a8acd0eae253459e8acf1352331c0be86d5164a064c10e82ef0e960bd417b82f12016189c3128a75041a1b449038ab8843b005456680b315122b3c9798483128e308c4d48313043a0f6c555421d8532251c611894520020fcc43685d303e208720becacf01662a240da8cc719ce05f43d781b5002a2b343ab894718460c4c14c908b01662a2456792f30906251463a89a90b1a091455c89c720f206041fe886d03e2127a122c0b315120dec979869d13522da41438697237e462c1e685d10bc22aac0578893158e1604275897d163612720bec015159a02cc54492f30eae25443ee894f11ea251463a894d167a363c4a389a905de1d2c3a682f505ee0bc48058a750f5e16341658b6923160a1c1268aab048a2b1c9d588fd0e2e297c0be85cd1bc50b2e4d48ab90a321c5c0dc86d080df005456680b315123004143806f0d26174492e82a58f5e2da455c406f802a2b340598a89050e34d43ab89a903ea30f43d78a750b1a2da41c6806f1571087630b8892817f02fc0dac35d0d3a1e5456740bf959e2b440da8491017d06d600a8acd0eb625443ee894f11ea253459e89a9037a0eb415a8b29159630441b481a30302422c3a582f505ee06d205fc015159a2b3c0598a8915a226a410e80bf025b4b7456540bf8eb625443ee894d1b1e251c61184d9017e04b4436421d802a2b343ad89510fba25346c7894718462b3c0598a8915a226a467987b315961364094812d85b60a64a74814d1a861b6c36c80448253018c7134121802a2b3456889a906de04a43ad8ea3128e25344a885850b062f8c6c78b3d0fba04b410e90f717ca13641fe83f9108205f46f181cb106e048210ec015159a04a43ad894518ea253459e894718460dbc751869d0b0616143c180b315122b2c37782a5043a0b2604c828718021a5c34a8ebd19f10a9600a87830339087630e8437135216345b48ab913de416420687490e9a13cc315831323fe0a644f1412d802a2b343ad894718461a7460a878301662a2456889a915920a6c37f8303013629d42358b99071e0a641c6841707f206743d48455124a16345b487bf099e2ae438784090dca12d2094d05f06de1e0c00a8acd01662a2454d81a9128e2f8c6118b050d3a08745638be515961bbc0948ac90bce19544a983030c7e10748208ebd058504a600a8acd20be2a6c0d4894717c616144d48583158e469c03188bb082e217c1fe889f07e62f945658b0512a21f74611890104aa174c0968a5f275a19bc5238545054a07c42fc8129157239147d34129916a04a457c82c585ee127a096cac7153613ec0fb8ba1054a0f8429b812c858734d4184835506a605a41438a20817f0f742e9875909b206ec5a1894d03ee07e44588447017e182c9e542b98a8a02da15bc6310f5e0a1c5b442558bde0074059825485671bfc2f78b2b029607945ea8690853702cc13fce51151106d64a1862481eb06d407a812e84c31b5c4a28bb1129a2cf4a7186d70b521034633862d0bb628e212dd233073102de16280b684ab3e14544425381c60d12127c4492129093614385e11c6d092e63a9059081a44e429086d91269091e72580e2848b0c041a988ad06b508ae27988e0843b01ec63141f5850e0a04123801308e211ec1db41dd8d520fe20bdc5d30fce263a0acc0ff0da1053e07a844a82630e3c22a40edaac6016200cc35306b60dec00c40b586020b24165830506a622b419a40b385e60d7c098834718f22b441c28a7503ba0e1c1c481a9128e308c18a8ca3129e23d405e89a901660b7416d80b514be16340a787af15721b5407684d90aea2a6c77f87ce81db005456691c5135212440c08837085a238447284fd0b1502ce1af81a912a21f741d685c9016502d61d582db03e902ce0d48947016a07741c28a75068e31e456883870712308c65181eb05e60d7c18a89510fba251463a894d1b1e21ec09889a9075a05ec0df80b314be3ec42ba871d1bce1a740768ac90c7a177c55c861520f2193c2488a9b20b216c2076c2f31f62)) (q (ReplayFast.packedGroup 6 0x6a44a3890115a202cc5448cf30f7a1c3c4a788f50e8617fc2fd81f92ac606ee43786af037a246c1ca839320ea021a0a6c7450e8616042be8c9b07ba06ec14c94d303ee182c43787e309b2571a096c11b159e02cc544812d029a2b1c3cc811b0352251c61180b300de1d1c4d488c704523a4c4be422984f22b244d4806f0e8e046c0d489471846053456387990166231c47d89011e26253c47a894d1b1e08a412a84550372068c14dd0c71d260fca13cc9a9002a2b3403787430e8e046c0d489471846053456387990166231c13f827914bd09fe0fb923708720c4c0bf897c84f30a6c53a87990166046c03788fb118e053456381a9128e24046118f13129e23d43a189a904f2366c10ed0d7043909e626884d9153602040c9838d08a905363cc80b31512046c567806f25ba231c565811b159e1aec0a68a5f02362b3c35d81a9128e308c00a8acd01662a24037874713521e541ae92f306260c5424181eb030240b41f9866905320b6c9e48a9a829b046c56781a912a21f744a38c2301662a24037874713523ec416e82790f29015e16e900b075a05340de857500ad09e61ae92f3075a120c0de83f2836b0fe4986411b80de1e0c8cc8ed10e8e1d1400a8acd13520dbc3ad8e1f128e25140f58c2318ea0c540678a010afe16142c1811b094206d413c829b14ea0674681858d0f7e09fc1fe880f054a2cd455c907919f6037a152c5e7002616fc143809b247e143c7fb940e84f3046c3c18a0100de0dbc3a38015159a1d6c4a38c23062a033c4a788f5128a31d44a68b3d0e8a1d0c5648b7d04f22ae425484b30b9e06fc8918a4684f32b2408d8783140201bc1b78747002a2b343ad894718460c54067894518ea253459e87450e862df41bf8ab90816447454d42558db23f520dac11b00de1e1400a8acd0eb625346c7878323321b543778fd51595046e03787850b06161400a8acd0eb625346c78783233226a408d86d50dde2c9456581930ff61c6a08dc06f0f06095400a8acd0eb625443ee894518ea0dbc8cc8ed10e8a06d413c82a5075a0ad4225838f033e29d428e83010f5e2ae465382b702360c1415683831de20222152c9a90b0616140da827f07fa203c13c857f00de0dbc3a38015159a1d6c4a38c23062a251463a8783233206e40df844b01be0ac483c82a485872da43d7427f8f062804037836f0e8e0054566875b128e308c18a80cf12a21f744a28c7517c6387c7688745005632cc56381bf1ade291c891850f15720fbc79389ee84f3160c2c2857f0f062804037836f0e8e0054566875b128e308c18a80cf12a21f744a28c751c3e26a440583f3196606fc52380df224641e455c41b580de1e0c70b91988243112c7cb411b80de1e0c1648ed080df0054566811b159e06d45638be515960484544806f0f321ee44d485850b060e4453a81a9128e2f8c58295a3072a0e4c34e83f30fe6112c61086e10daa2b24100c5e71326026c924869305d20b1c39c86551e2d06d62f08121151201bc6dd88e882e71acc2f086951b121a4c78b93d6823700545668121151201bc0d48947129a25144808c23167a2ec41ca81731592129c1c9845510a606d42e982010732310c36a8acb0d6a091408d82f503e220049218278848b17bc6aa411b80de005456681a9128a08041c88a751352251c5d8839502e62b241c981b50ba638641158ab902422a241808403094e11544a68b3d17722404122889305ee134c41c83af07622a6c08b85ff16ea0c3c08d424593520eec2698ef1015d08ae36882f70455080600a8acd02e62b240da806f035225145d883950726129c227881718ea251c61189010f0626a412283910f46353c311824d040228e455c87d120f509362e982f5131207c494f924303022eac247886e848b05cc56481b500de06a44a28bb1072a0e4c2538455128e166412280050012468c58d84f8848b01bc3cc82011e6d0876ab183f2840308340d4894517620054037817315920e4c253839502422a244748391060228e419a832d048248420fdc5d3248607e417b87a11756134c1d88c48836b01bc0908a89167e2b1a0bec4db21ae162a0b9c06f11d2048413f413582220c047e3853508523ecc19a8e2902820ca40b48fea82430e2c03740f5968231f2076c7490bee2f3a045c48d07c101be5688015159a26a40598a8902422b3c0378ac9053629d4178808b25ba2b2c0be87591556251407a80ed112503d600a8acd0eb2251c61189011e26253c47a8c1b129a363c2f88ad1159202cc54485d102e63e140da926501ea0f9c1e18a9b0c7e4f241d5820081eb2b2414d8a7505e2005456689a90a1e4f6c067835d06da4b2c0738a47037e03d42ba91c50b9e12cc37540ed802a2b340598a89053629d417892dd159626a40be8aab0e9206d400a8acd0eb2251c48085fb07a225346c7829b14ea0bc49328c231e26253c47a8c1b1352143c9ed80cf06ba0db496580e7148e06fc09a80f501da15d478e85ce836b1a742f386ff24aa2caa0bec75b128e240461190011e2606d458d817d0c2e25f20dac75b128e308c80089011e262c6c0be874909da24442fd417d9636308c470857d0baa147c4308bce81170484567808b0d762b1a06ac3f71a35022e56880b315120484567806f15920a6c56385df0dfe0c0c04d869505124f4c25f9041245a022c75240bf8bc6) (ReplayFast.packedGroup 6 0x466d18011013e06840b48b2503c1004604f8ef10bda0d440088699078a42ec04f8ef106a217b40088699078a03da008c011161a368c01e81a1003e281c69289a2826f00b42b8812c8023068404f8011001a057c59289ea813f368c0d08011048e3bc404f86830d020d5c1568b21026e0fac1f780770da608240c78b550de61c8c39287210a1608fc3b58453289d04de2878507031e0f9204fc1a1048e3bc404f81a90a1e0fac09b807683530684123809f26ba151c0d4828117d201da0d4c5ed0d320f14283409f9b4606a40c7809f0f2a007a0d4c1a1048e06a41e2850e8353068412385ed1b461a640d480151de20d2c3ca802e807b06840088da3007a073c0448246839f14e4283807307ce0fbc1e195031dc900f601e8da30342073c03b8e05044e08dc123c3091a663e1211bc1cf00ee0fac966422781863bc42f684751bb9073e01e8da30a720a042838e05039e04de3a88309078a522201ec539034219fc34193391f0a0d5c01e8b0d1d3e14e42838e05078642fc298852d026e10bca0f403d80e200f2107caf70a0d06860d08ce70352007c008800d1ce227aa103c0e9019907860658011072200320d4c2870502281c99a8013098247dc50183511de1068667381a10352073e77880c306b506a60d0875106121a6c1e285070a8e4d7485f8ec88343142c28785431f4a50ca085d22d0a1d007e00f803080233d9400a8011005f15c40184011a876394400840219066078200cc82707e50046008801f00620c040858d971de206843a9801925961e54599820f0a1d0066008802f0a72007c018810b1b2e06841808ef1086233cc3b087650a8e014c2de8f372662032c97981a9065e03bc010803f193a006418280130a1e1b542388499099506a69988b53046d00be00f80310216365c0d08011002a089c01741a180220c04998932f0a86081c05b83790d860a04157827b05d9042e1808b450022007c018801502160bac997802f8b7a00ba085c10b003e00c40638b1d20e2082a063c5ef018d042e18081e30ea502d61808ef11b46045a056c4cb0025007e2b88014803300543bd82e5039e2aec52e8a9926aa2afa008ccbf17d6007c99881a9002a365c72890cb0032004473880cb139a10dc2b68aaf155206844ba8b7a80234cc40d48beb002a0c0473880cb1e6e056c05a810b1a260cec0568010821706a45f58301041a08f41438e370ba2042c056c6d7015902d600a815b0ef6073c3d180ef12ea0cbc19a88d9067608348c28011097202b200ccbeb016a06a48658e51047a0c0419a8beb0602006434687528343296c5568aa903ee205200fc2470a7a04ec5f58dbb1b4617b40d0811710fe107c00f809502d235f200fc01f0ee2170a123c247060233cc5958765044d091e6dd8da30bda232211bc37923e64cda0d4ccbf287606a45f582298ada0052113cdbb1b4617b408b951710fd06a675f8aaf197e4cc4558833917d6005418080cb0ef6382c36b8cf30f4625d448781a91d8a2ab49a3820d1a2506a6705933115622abc36b80150ef61e8c4bc88f506721d840d48e43273a041c6558a4283534cc45588aaf0dae00543bd8339155231ec0e741a5938a00ca09dc659031604ea0cac025004e0c6a07bc50707ca143a017c02f09220c743aa943b01be155472882291e6e03dc0ca86d70dba1b7c56985730d4625920cac4910ef61e8c4ba890f0ae6065454e899d15322a7c4be85d309de438444b91ab05ee12720cac77b0f4625d44bb8d8f032a2af40a884ef046d06563d189771b1e136438e94e912ea45744d289e505aa0fcc6e88194805f0c74a1d875501be1dec2aa8e51045203dc79b802f1532356c55e402f860213bc0d281a90dae26c454f802f0ae615bc531823711e224b4113423786720c0446c8c7b0a3906a63bd87a312ee363c3f08237039d06963bd8ea70dae1b744d88ad3153e15cc2b784d91d1e236c46c8d8f11e20c9207bc75501be1dec998855515aa20644da8aa118ae27a456e8dd103522afc0d28f6f09de36ac07b88d7057a468c1ca8a3884530c0477892cd1b4623420d4c40327ea467c55f41858ff60eb41c6836b06c5046e0078a9081bf032c57640d58b92157a059c75b004e1c3c0fc81f103ee38bc059899329e902ce4a280b31126174c90c40b392a21f744a28bb1128e308c27487d309ea13dc42e84d30a3620440598a9506be34a418a81bf037a037a059c5930f460614a86406f848e142a00ac12d02362b3c00a8229158e1aec9f7806f002a2b340598a8904522b1c08d8acf0d7617840d4894718461d1c152835d25e60c4c31780d503d640b47f394471dea4bba152c229158e046c8598ace8453005408d8acf025a02cc5448b3b00de1d1c08d8acf0352251c611924f01662a2435a822909064c0a114c70f04522a6c00a8acd00de046c0d489471846253c47a812d15a209e460d894518ea1d143a189a910de0fcc20b8063246e217c4738a5f054a0b2c52382c9072a23a41d4844b1dfe387455c42cb8fea162a164c12d07262b42152ca5f0e1e06a44a887dd1a5206fc52381b900de04b456881a9129a2cf43a188e90726264c77f844b159256d455c42798e8e3a4a114c06f025a046c56781a9129a22c44a38901002a2b340598a890e8e26a40a68aab19e61ef435a822907a2346a114c12d002a01bc08d8acf1352))) (q (q (ReplayFast.packedGroup 6 0x3b9c892807708de004a02ec287015100c60068aeb0e1e294456189bd005a04b427785c5183e1d6c4a2894f12a215cc2b78c7511ea1f742d2851d1c3a266c2e780f3080600c45708c99082206d426d8cb3117e112c24e85db043609d417a880080631bd46d2402f801a15c4575400f94a614ec0078a811a7604446dd83cb1f4e0c040f18334801f2bbc0078ae914a60bc40108947184600bc06780e7062a1b34674402fa246294a010c75b01bd00460068358801f00343878358801b003c07b800c801f003c27d82a50042003c27d80111eaa08a2008c021002200542f382391d7210a47ed811917b100462b6800f80420abc008800f00ba00c40178aaf05e60d7c741818b0276290ca738a5b152e041c445888d109221946ea8d8f038a177c404402f8042027c31e809f00620174008800f08420d7c0658a4b037e00bca728c2d276d032e01082af0c8e04240698676813f017400880cb2a1a008429c85e71656245c214829f065614c2018c05d055e004456e80312a26032a018c021055e00b413682131bda3a2c018405d846a027c02e802f804200b409682eb005d017611a802d0c6a008430e805d086e027c11a80d306720a02069c3390222150457a872b1f8d027e008800f00aa017421b861d013e008202ec02100ba14e4069803101ca0ce409b8c6c81cb034c30e80e5002200c415781372825042601084e10c8d039615780210a7200440078d7101ca014423481cf00a9034e01082eb044e076c010405d8c3a00840088a970a7a30cca3781db055e004401880d3030d00861578011001e008417981e100ba0054409877f02b604241338aa91e8e082454b8dcd27463762104caaf0022003c02e80150efe1d542068d0f140236144f38dff01bd056e008800f103e00840f0805d0412056c31a8bfe82b700840f0805d002a056c008800f06be00840f0805d002a1dfc40982f3055e1ff41338ab113422abc52189e7155a06fc1c4874f1062225c4358b2f167a23c418a900b295e0892133c02103c20a92104c05d002a15b402e8015055e27345548aaf1486296c1648d1701a62a5a0f0c23503c2340a0aacfb10ae9050e016856d025903ee20684ef1a1d008607d820900424cbc120831d055e004400787550286315c5508abf143e4fd40df838b01be00b4096892321da0e2427789a70f622c0c46b88db17fe133c59e8ad51b26011a0a1c011001e207c104814303c2502a0a1c011001e0bcc07d820900424cbc19c82af00a608d4016812d03c22ffc8f88143148a269450d8a9913ca2aec1af81bf11e223e4432890f0fba4644189824307120eb40f581f1070e0b3c1338a2f1286083431441438efe0bcc27782b31482267454e8143071215cc1af89c70ba61a84351897d02aa238468783f9093a2434209938508a90ace277877f09b2269c58188dd0e66174c44c414389de1dfc1798a41133a2a740df83890ae60d7c2e99157112e343c246888b082621d207dc20900420abc07d8adc80434cbc4198053004103ee008800f05e6082499782af0eaa0acc02980211362213c55e8a9f00d20af41af84d911e223cc06f80fb071221946ea8d8f084207842b98ad31a7a0c4c66a8ff30bf238c4459402186720abc32d814300410af6008950c85670044007940b03c2207a104c2091eea089c0f0c02d03c204b2104c2bd0ffa0acc1578011001e0bcc1af8235005a04b410482cb0efe13bc878899114c628ec5328a61037e0e242e98899112e343c2b988f51116104c863887485970af415982af0022003c016812d04121dfc27790f105960b2456e8f4d15a90b2e5258f4d14910b262778011001e0d7c3fe81bf1f560e2461a85731116223c424886511b223d49db85a11336431c208851d01e6257c1d29222857b0acc1578011001e1d545228a5d157e0e2c1af80df1f56082444590f110ca274455d42b3844e00b409682b303c23d9a159c2bd0c9a00b40088cdd16560acc6818a290ec23a5215ec02d0022179c66e86ff16560acc31f810d14510abe7078234854f00b409642a580ba08a2140c76d17f2153213dc1bd06e908de2b789fa846b032c008843a844f00447ac4209805a04b4104884f14c62a7c5258235044e2b7211ad35508422b4a104c02d0022003c1048a5d153229141af8235157e4b8c16e8fab0f6222343ec878e846b00b499892e284130824016812d09de0044007877f0ae200c499887b114ca3d347cd83e2844f4cc40174209805a04b4017802d025a13bc008800f0efe1ec41048f9b1bdd0826387858f09de269c26c88db1606363c0df878f0d3a3c120e7c0f7001a027e016812d039e027c0f0c7b1005d073e01681db1401027e04f81ce83b71ec45fc41cf9fae0a9c33b409fa66200c40e7809f0022003c29c8ca500a9027e9988031013e073e02e905e835316746e8409f8022003c04f8bdf0f6a015204fc011001e1d540d4800d0736027c06f41a98022003c9988031017a207419d92cd07a2303407781cf0352298c5258fd1153d073e5308a491fa22a720d4c011001e2edc71787b517f1068691684c126e5027e707809f18720bac5ab823481ef004457e409f802214e404f85e116de0d343a9850d0c32076c3ff80c4813f14e470786771d362f8411a833e807b0bc4442401f8bce0a1c04d80652565004600f8011197d007e67987b103c1) (ReplayFast.packedGroup 6 0x178435986930276024c78b811f00d64f5c3d981690eae251463a802d025a4b8c277876682d300b40968571183d057e37782c282771bbc3d786b30dde17843d4869300d600b45b485b902e248b46f98f170e76198c4f6411f8bc21bbc3598693005a047c24984b71e2e1204330891e823f042403586b30dde1ecc9eb4109801a03de01680408127077c325810c80d71acc42d40419e622baa01fc02d025a16345b48f3d1585005e0068743002e00548cc806b0eee2bac02086d50dfe2b8401f830101ee14a419a403f801a042400b80150eee00fc8cc80410dfe01ac592809f01262b6435e8aeb0e0a1d1408f83d1245a0fbc1f69489197a01dca69815f14a21d740e089471772140c0678190823f00340848017002a1ddc5758a7f007e466402086ff00d62c9404f809315b21af4570813b0c32005c00a87771586466402086ff15c21b544de811f14d207bc0c3411f83d6047a09dcb25013e1c1c36a87430eb2253459e862508060f3c9b3868f03560d5a08fc00d002e00543bb8aeb0eba005c00a87771586466402086ff00d62c9404f809315b21af457081930daa26f43a38743128e25346118b3d062e189408f941901ae15e455a4109801a005c00a877714fe0d748cc80410e0e00fc00e86ff047e024c56c8ae115d61bbc36a8743021247cc7e08e9914d207ac33482688213003400b80150eee0d748cc80410e0e00fc00e86ff047e29fc5708aeb0dde2c9436a874323e63f0474c8d7f14d207ac201941929de043c9b3403f802e01ac18481091aee00fc103411f8e86189c3128e5d043e1b4201fc01700d646640208b25021235dc04f8f11022a00fc08f4109802e01ac184919900822c940d58169001a005c8cc80410e0a01ac00a87770dfe2c9404f809315b21af446a922d1a6a0d74575861903d6075c19a8dca813f17bc2f68169048d023e184808e8127003404980172332010437f80150eee2b8457586d50e8635fc0ce8017002a1ddc8cc80410dfe2b842178ac30822027a07bc00d002e46640208b25035e0672049c017002a1ddc0358a7f0602024a052c25713ed027e0068017002a1ddc561919900821bfc5708aeb0daa26f43a287430b1a1d5c6d48399128a104c19387de8127005c00a87772332010437f8ae114fe024c00b9199002a1ddc53f80410dfe2b843778eef164a064c3bf91870e8a1d0c08c8ac3021225344a28b3d18ea2df480580448127003436a825b15d501060068017002a1ddc5758757001a251c611813b002e4664035809f008217b434a828716d21a4c26085bf079200543bb80f715b2024c3a387a9014a2b8431f8e2b03163a841ae87bf0cae5504189418b860208ec32b80ea814b04ec04f8017233201ac02085ed0d2a0a1c5b487a90b1a1d1400a87771586251463a851d1336253459e89470d2613042df8193139209cc1d780f715b2024c4de87470e8618745be80a514fe03fc1939347057e1b440f881d4814b00341808335014a1efc018823c80830034020813b0b1a005c00a877701262bac03591990e8a0c2493c8b6915861d5c4a28c750a3a03bc1034187802e0422020c13b002e027c049806b2332056c2f680c3008216e45b482870d2e042e0858a008083003400b80150eee2bac0358093013e056c2f6813b158601042c687451a01056e34a81f50d25010609d81ad0b7e003404980c3002e01ac044830901de00543bb8ac3027606b42c680f715b2027c57591990e8a026425084c109760c0c57087a90eae251463a948d02b6010453f415b801a0cbc19a823d1ac6096439d87be8083003400a877715d6251463a899b0822269c07789bd0e8e1d1467d87f1064e29445348399292a0afc0208cbc8277005c3d791988213003400a8777127503de00b91990f5e005c04f85e10d2a1a4c8cc84c1245a186430980eb0cc6260a079d37d27a5027e00b9199013e1acc075409f802e027c8cc80eb801a367a054c00d2a45027e0068017002a1ddc34e8aeb00d646643a1809f063a0c043d780e500ba329c0188757066e25141978c7501de02a2072c00d05562baa04fc00d0d721adc00b80150eee2bac8cc809f0bce039453492992556282463984031722005c00a8777233231d44cd8ac32782398a072c00d002e00543bb869d15d61d0c12082aa813f005c00a877714fe2b64570800d002e00543bb8aeb0e1e461c3ac838d071e251463a809f1c320e6425880cb8dd21124493409f802e01ac8cc80150eee0834190809f01534ac4561409f84de1ebc3988e8116d1024e00b8ce700d5005e0168eb70152005c184816f051217bc71b800d005a3adc054816d0de2024c3ba8358812702a40168eb7002e05bc184816d02ce024c59380e4812702a40168eb702da1bc404f801702de17bc18481670aaa032c072869d0d02158c26480930e1a2b840f58bd081cb17bcae192a700ee004c4ac8f18813f003406f877515d5005e006802d002e3adc0548167031a3a7c1ac40178aaa00b475b80a9013e032c23f85ed003a05b40b387430eea268c0c6869d1d3e3bbc0698947129a240459e85fb07a20f3c7858403002e312c14392b315c1034e006893a81972b643ba80ea8153301c0168eb706120d54054802d1d6e3af48fb89a30612032c03b818f019a06bc93c801281970c248e540a9805a35dc75b409f82da059c23f85ed164e)) (q (ReplayFast.packedGroup 6 0x19a44c142af89de35e2152c4d90e321c74152840b04f6165424882ab8ae61fea152c4d90e3a0b54a748de3088a10fc85c9297182216542c8857300b109ee26c85cf0ade09ea14fcf1100250a564a285d918ea2d9c299428982021e6a140c71b09161c7213ac22f1acd09ce11f826680971d24025400385ea000a0adc24502b509be2aa85c284db155424042698aaa16f200ac5690029099e2b1801484b7159400a416f82de00520b3c167002905b60b6801484a716cc00a423f88fa005211ac5af002908ce23f8014812711dc00a404b8e96024a011c0230095000e00188ea80671dec01941ed804e07b2114c7431e91089e95089ae843734c4055403f807e046a0d2c77b034905660808158842b198c14a4213804a2182104c3b116e5000600089da83eb00a448841e38bda109200dc6f70035077e19b81de83c32fcc0b84043803e010a0efc11104620cca0edc56b0029075e3ae840d128a31d489c907b0dc21b8c26141d58bc6179408b4161802e2b9c0b0810c834f06fc2e781a70759073e08b8334801b0034a5041c5801a094a0e0c00d13f902460068090835b00344f04043801a010a0d5c00d0429068600688ae833b0034a10419b801a25ba0c6c00d2899029e00680a68317003458b4187801a0d120bac00d14cd05c600689b882d300343de415f801a0d0a09dc00d14f904b60068ae4823f00343dc410d801a2baa085c00d0f7d04260068aa281ef00342a840c3801a2b02055c00d1565028e0068a4e811f003433d407d801a2b7a035c00d0ce501960068ad680bb003433e4041801a19e201fca8d1c322a2a01bc5e70b5900c60068b9a805b0e543db844a803f00b45948a01007e017400f8b2900d61bbc016812d008217b4a638693079204242b8802d25c604b44de8ae1006e0194018866f05c10106006805d007e2ca4035802d025a101c03e80410eb6251c4808c3f005a04b4971813700c901f60168b2900ba01f4051813700622b0a03ec00d005a2ca4020802d025a01ac594803f00ba1d6c4a28c7525c613bc958807d01de058c19b832e806f506401b4031805a04b42778c1f006229443ab925314fd01963ab894518ea1684277894d167a2fc44a38901002e2b6453485730ade266c95885d308222be405c819f0f910176047805d01ee0194120803f165201ac016812d0e1e04dc00b89bd15b22b8453f85d305e21d644a389511202308c47087ad0fba490c055836d02d215bc43740ab89ee13a41788e9903e21f4c42e8d29037a06fc442408f81ee019401f8b2900d61c3c1208017005a04b409b89bd15262b6457082f306be174c8458759128e25444808c2310f623843d687dd2486328c27484f703e21f4c24e885510ba202c8488d29037e459a02ec0650dde1ebc02e8b6880cb007c59486ef005a057c04c80952952019414386950d2e1d442f692790186042a027c00d009d0196006802d025a01ac5948571009f013c575403f803e1bbc032809b05860034594802d00821bbc032801f0606023c8af8e2b0136179c03a86570f5e08341a3846b1652005c035802d025a04dc4de8ad91586307c534875709de251c4a68945112a2fc463a855f136e00fc2b785730336418c00cc01902ad023e00f806501361bbc12283030bce2ca401686551e1a02ac20e90411d7a023a03ac10d0c7d019600f83030dde179c34a8b2900d600b408f846100ea4104639865700ca042208fc00d0bce2ca4035802d25320104032c02d025a15c4027ca9315b23dec534401f805a1ae400f804f1a061cb4032894b08c22d52027c00d005a04b40358b29003e013c0208571002e2a4c56c8ac315c213bc2e9921281470034020404f801a007c74f8b2900d600b402780a3008204940ba802d025a04ec2b889bd15262b6453f8171023e1d5c27d84f709ea251c17c8c2306be22120b8ca93156a13a408f413b805a04443a98163140214ec0738f328147007c594802d025a3c9400686ef0f5e2da4158858d00d62ca434e8e9f02ea00b40968389026e26f45758ad915c217142e9875717a215bc4a6894f12a22cf447a87dd0b9e32cc1f9887d0895013e74f8b29005a17bc2f6804f0dde1a1c0358b29005a2804287850b0a6e50ca027cb331401007e016812d0ae2013c137872d0dde3a7c0518b3501ee05d434e8b2900d600b456c8a7f027605c400f8ae082e326f400b802d025a05a63ac89471202174c2fe82f103e207e447087d30ade0ff209dc13b1d3d013e74f804f02771d442f785ed0d0e02241ad404f81ee2ca40358017005a04b409d804f0ae22b645618a7f15c213bc2e9875715f2251463a831f2561013e09d80f7165200b409681710ae22ca434e80f70dde1ebc6738cdd02d21ea4397872d00d62b645708b430ba650641e880e508c6013c01841718ae200da0b4c301002e25242628335065e004c11e83371d423f7c018413b81ee2ca4377802d025a04ec31f84030f5e16346148931262d00de01b8ac282771bbc39687a881ef003459480f6803f007c425801281471ebc15b80a316d101f6203807d1dbe2b6203ec0170ba62be4178807c823f005c5708a7f04662b62049c5d50bae1582035c09300d61bbc35982450bc21a4c0fa811f1a5e186433194a6823f1bbc35985e10d2600b40d040938bc21bbc359869300d600b404986610c2a119469740938dde) (q (ReplayFast.packedGroup 6 0x6fc0a08c3105ee242c0598a8e808304141f681052a360284082875b12a21f744a788f501ee04a42c68253027e0e2c0208a3e827f448c7de8cd90615010686581bf18622a3c37886b506d21e540b1811706ba2cac0d38d63008104a6a7a810581421e0c1a38129020a037c0078011154e04943ad81bf0e1e25344a78951167a23d43ee83d30d6a04fc18e83011b76394405a85d115c6032c3ca835d075a0ad47be8335008a061c12e81930de2069a065c58d0b2a14d42018625188a032a09fc0df154e06fc3ad894f11ea0f4c4a28b11128e308c56d89c115020bc4927838d0ade04fc0a7c29b029e1de209fc59505ca1152082c129014204fc0328105031e36ec72885ed04a1063e09f81a0820b164c0848cf302d21ad43bd8513014606840df83011b76394405a85d10bda17bc03e80af1ba204144ba897912f6376c48788f50fba15bc2e784cd064a0eb41c982cf066a0cbc175820d030e09740fc8638820b0c0418e81bf0b261ad43bd87b70f460e5422786d5102e1e5419a832f020a4bcc0c3825d04b21cec26684990b9e143c47880cf0f2104fe67981690d6a04a43bd80a1027e14ec2c98c210daa0914037413f99e605a435a81290ef60d1c050875b128e25144a78c23112a2ec460d88f5287e04fc3db87a321861b543ca835d25e6120c0568309015e063c05a8335065e061c12e82590e7615cc26684990b9e143c3998197019e262476b81f9085a0fcc415844b02ae099e2568236831f1d6c4a78c1b287e18dc08e818f072228f20c7c75b12a21f744a788f5128a2ec40a0c5730ef606fc83a802d00660fcc2da81f926a2339209fc5930251026604c826e8253028407b8253046a33cc1438169076a1ad4049930281f7431c09440f787aa096c133853b217e5732050c18f014203dc07d80df02262a5456d875b06be1dfc4a380b31b5d03ee05083ed031e1ad407b877b01421d6c4a3894518462ec463a931d2a36524c3d080fb0166284207dc2ef0e9a45641798b2b293d03de050818f18d21ad43ca835d1c360f941be8e0905420aa41ed850f0a0e033c18580f7046604fc0a080e30bde2c7c393827100aa3ad476b811a8143063c35a879506ba4bcc1bd82ad0142042406f80c300ca1dec14f80cf0a1e0f4466c87d700fa269c2e980fb11ae0c3c759429f818613bc3bd81c1021206c418e8301165601f44d385d318ee395c07d88d7072a0e4c0e98a39184634220d8c3910275028615682690eb6251463a80a1154e2b141e489a709de2b8c3768e510fae0914056847319b2038c28740a18eb625145d882ad0ef64c7436a8ce7015a0c24050850b0a1e03dc66c849928661f5c143834f08620334265829e8143339c07180a0815b17b423a8692814303dc05090bf26ba45f428381b119b21264a1987d7050e10c405642ad81260054145c37502da1bc20c7c3eb02d200443c9878f1c360ab458683e5031e06243bd850f19b20fec97b8567003a0f0c14583ed8716046a145c0110eb630844a294f50daa2ec4a198433218a0a2a1f5c16919e501c61ee807087cb063c0c4850f19b200521f1c79506f64bcc85f850522fa0c145a784710362004a1eec30714464c0a1edccd925ee1a621eace9504cd01c685f8071031e0de466780b680e34b2c3948071016d092e153858f13322a3c5368a8304960b4a1e9c4cf0b22173a1e6ca3f0a9e2a1a1e5cba90c050ec63c983b10f29098e1318e188793163c2c98ac4878b2a7456a873318210eee56d8b4315c501d618186ff00e90edea5c805c876b1bc490d43b18d9a05a21d3c5d30db22e8a1d2c1a3261d0e8630c81eb1dad0e762ca845482630e3409843838b2a011a03bc0770a16063c3ca437f8b762da451585371e6a10bca5480b686ef0f9c28a437582ce0da478a816e86d308cc2f6869286c717ac6cc43618bbe360a1adc2870e0e1a5210fce5d043e176424f421f9cba189c312821f128509de36f827686a3179c380835086af0d5c34943598d2649241abc09300ed0cee194832b0675064606181c11186173a070c1670e520644070823300290d4e3ac8ba719a90d4611f8692869b12744be434582ce00521a1c4ef0ef649343db84dd25b2414c453433f802e3084086433da5e60d5219dc16f04b50ce61fa812d00fa15e430c817503d6109a0e2c163038a54b2199c163022e4eac5b48534865b18646dd82918f2a394c28740fb8382042407d80c284a334eca8a8fc8840b0a4439d825104090cae2f28e128653178c1f78612864f15bc0a9432586ba0dbc3ca810c864305bc066431f976230140164091812203bc8f6423584a608d4009431982320242185c267292e0052183c545182d0be62f5948485db06f40dc836285d705c42b983f9072a1152174c1bf14990b9e561810d05462ad2172c57307f10b8609e823b0d2a1a6c00e86c1098209b2155c56f05550b563af894d1b1e4f2466a82d50dd50b4e3af894f11ea30440dc84d921ae0a9c2b7894518ea25346c7879913361024164ca0b116509ee26c8c1104f6435c0dc82c885a31b6c36c89d3089622740458e350d461c4410e42cd882a229445484d3270a1122165d18b0a6e368c9799071016d0b26225897d19a509f61538a2b231614dc05b87af0d862da479a827d04da17b434a42c38aae304215ec57312f90ace3d98bd31c1a2da2158c6130c32) (ReplayFast.packedGroup 6 0x1364277809500fa3e4c01e874316563944184813b075e02742e781911b0223c447980ff0202376c43288d91b1e025c28c838d081206b437594e9000502762f386ff1bd2394409d8b2b0612368c06192dd036606fc0518e4b013a457c1e18693092a143a04ec5e70dfe38ac0c5863f041a08ec12f8eed01de051428280e701760f3a04ac4ef09b2269c20685d31606235c6d4856f12021b6c36c94af05d900f60e08e51054e030c277806502e204ec178803d11e2236444b8f3d0a3203fc20485b5026100f6178861d054e4b7409684d900ca05c43cc84fb0ade43642e781b9037e2cac18483af012a102401e88731b1e0b2204ac4ef09b224c468788db1b1e22c421f84450be62314669403d85e20a9c2778403081238ac1068ca902620ea407f85b517de00f201bc03700424b743ac8947184602543a38b8d054e027454e8abb01422b5204ec03700424b743ac8947184602543a38b8d054e1d0c4a788f5129a22c46c78901249e027454c8abf143615bc26c8c11024a15cc10e81b907fa0fe445187e501f6038c55e89d30549038e2f38f85075e038a07dc43f088a0f44024850f019e10e2071c61d083212c47e6409d8eb2251c611924f129e23d44a28c75129a2cf448092dd054e13ec4cd92b10ae603bc07180b3013a2a7c20880a514de0c0419a8cdd065e432c106823d268e0cdc16885a5148102961c780ff05a2029204ec2a71ca2179c7c28a6f075e153c1c780ff007a0e341d4809c81c72a849fa856f081239441fc813114f5025e3508ccc812b008496e8037012a26b454e8abb01662b5204ac02125ba1d644a38037129e23d44a68b3d1162363c6118901054e025461f809706021d4c2e880e315322afc55e856f18223c4c1d382a50db60bb2071c759128a31d44a382a709f613bc4cd92b10ae6468c47093f505ee02cc54f80d98b4210441a680fc81670a9c050c2af05a5025e3ac894f11ea253459e894718462404153809715322afc5398abd0ade304478983a7071a0bb204bc759128a31d415384ef133654d49fa82f115f2174c1698a9e812b39440108f9325ba1d644a38037129e23d44a68d8f112a308c4808347054e13ec0f0809515322afc50d8a730ade13646088f13024a0bc41c7838d000615cc1d483ab04f60fcc1fe908b0e3a12b441387d302ca157a04ac1e10eb2251463a8b11128e308c15384ef13360e9420185731656368c71582ef0476493c4708097009715bc025403780424b743ac894f11ea25344588d8f054e163450f858f134a2a646cd8abd1cc20a92010c037014202cc56d8113152a0d7c010894718460c54067911d02262a541af8021128e308c18a80cf01be493c65189510fba253c47a80110e1e51d41208ac5012a0e241af89c109f61e0c285854514a606fc65680fb1a520e1c2cb8404816702841f68bc9006e028405980d90b261dec3d18f0107160e441ca94930daa014454689c50eb2251c4a68c23167a432c29b91290a160f9c06781c510fe26241208403008d01465c58dd3084631bc9c6811919c63284137811700a24e2a06cc0d9006e02cc050823522520f9c29b850b1e0221fc10190cb0a564eac0e240d9806e02cc29b850b0142096c9528601217d02ce0508037086e1d6c4a3894518462ec463a80d90ef64c74a1b9493057e1e843bd889507160e54543899b09de414c8d180f701660d0a06cc75b129e23d44a28c75128e308c050803709f61e0ca7f943701b21d143a384c70efa1ad45438a8b0f2a147413c924f06ba03bc07d8e1f062a06cc0df8eb5019e114451f40d98eb6251c61180a1128a2ec4a7f9437006e31d44a788f5129a2cf43c187a31e02524c36a831d02fa543421985d30d6a0da43d186d70f6e10dc27d838b072a2a1cada80d9089e04942a2881720f6142c11581c901c505f65958163025308cc1bb40d9871600b451f88bf11c606fc863817c8143036406f80a1006e462c979853722521e5428583b107a20f9c34e8b3305f20eea050c0d915b600844a28c75128e308c008870f138200dc21b8ac5008213bc4cd83c90252394457185a1082202843a3924f027e0414529413f929e23d40df856f0ae606d42e740a18ba600844a788f5128e2514008870f138210dc8d1889305ee02842698a53118206fc2b792f482530f2456284ef08e604162a283dc81b300dc09480d900ca05c401b80c3038201043bd826909de04144ba897311b246ac1c8813b1ca201f42e980a10146169474783930455041667981690d6a01043bd90c303420c043ca8e9d25e60dec15c8105016d036601b80d9025314dc05083c681b3010401b826901b233cc0b480a1078e1ad43ca92f306f604161f884df038e0f8c28740f7800e0ee43ea40d98eb625145d8877b263a0afc63a894703c218dc97684ef1d1e0e948d18c05010e249467981690e1e1b9c059c5d3045502862a283070a164bcc07383b0808333cc0b486b50f2a0ab497940378142041401b80df02262a5456d801106be00844a3894f2116308c47a8ca3249e010404ac77f016501064e084fb0f0604fc07b8a530b1a06fc06c80fa806f04141f681052a36028408280411e02164c3bd875b128a2ec41c587a315161b540948a3f0a762bd47e384c5006e09bc04a8141a19608443a941298eb625145d8838b1332253c47a856f12a21f744a38c230ef6))))) (q (q (q (ReplayFast.packedGroup 6 0x368c096810909b201940b882a700a6028c038815f037e04ec04588ff120e24245b388f50fba0e9c2b985cf0ade16540c2408b8276019403e85d3012e52bc045869d013a23c4424809f02ea0864988409f9cce47943ca409d837e05c42b983d307f204c2045c07d0ba634dc2fe81b702e901be2b985cf07f20e72034c019059601a401092dd0eb225443ee894f11ea0064153806f011601c453b4069803201a4037c53b1b4601ba034c021003201a4038cdbb0602368c05a8ef11efa0cd40c3822d06662da428487ae80d3008496e8759128e240401b8c3f12a21f744a788f5128a2c444a68b3d184600641538069154229bc5208a9f1e2606fc2b78257013e16542c8807080d31d644a38901187e253c47a894d167a22c46c782a70f320274034803914f228f45df82a5074e06fc7c484030db609ec16185591b260e0a034c759128e308c4808f13129e23d44a68b3d1b1e0bc403485d3074e095c04b827b05da0b0c2ac8af880d31d644a788f500d216542c8838d0ade15cc512409d8eb2253c47a8c1b128a2c444a68b3d128e308c4808a7b05d2293456e82f1071a0f4c2b785d32486053c2ca845f0195022e54e8ad5135a1ccc1e283d30b2a15bc038c573030900de728801900424b7459586ff06122cd42148e59142a01741178b690c1214ec6e040198032070401092dd025a030c0328037068e0a9c3cc807100fa174c04e88d7121a3cf42d080ef011604ec1808cdd21960cd4197820d047a0cdc31380a30db603ea045c4ef11ae146420885a11e7a174c0b8843709f60e342a781590262028c0f8889d0a8a288c0458dbd0f29027601092dd006e10dc00c80c300e2019403e85d3038204b40b882a71202308c050813b0602432c7788e9d015e0ae4051809d131207c40c140a1a5ba04b448094af0142174c15384ef02e203e46d486db0db20e3c22a856f05c903e696e812d120252bc0b882a7082603e408280a281f313bc67d80f90ade15cc46f83f310ee1de2050c2a709de4b740968171086e0bbc17882f505ee04ec8658e9d0572028c0df809d11fe241c484890118ea23d43ee892b0a323cf42d0813f08222814000409d837e174c27784fb295e0274208899b1b52236c46f88d90db62cf43ee88f1188e04fc2b990c71a6e0fe4900409d893a134c04e88f111b2243c79e85a501de274c7958334813b226c0458573218e275a00cc037086e008496e82a70eb6251c4a68945129e25444808c231b1e2cf458888f50fba027400c89a515762afc7898071157a2794050874701fe29cc18090cb1d3a0ae452281bf0b9e0a6c268883d114604fc91b8ce51c6a28140f88a0d1e4104fe34e87ca81ff26941c6809f020a291204fc1bf013e173c62487150869028696e8abf0eb6251c61189011e26269421b82a709f602ec539830121963a7415c8a450ae615bc1fe8817113e03fc47087ad01421f4a080c1f1175503fe0df875b129e306c4a3889509f61d3407183d1090a143c2af80cf0c2204ba071c75b12a21f744a788f5128e24045d585fb061a1c5a05dc75b128e308c4808f13112a0bc447087ad0ade15cc2ad855d07fa08dc44f80a183e2022c5d5409f85e206fc2b985cf053615d4252845a80e3027c0cc8b2a8033008401b875b128a31d44a68b3d068e0a9c3cc92b101de028400c8743017601c456985a101c629dc180833519ba432c197820d047a189c19b86db149203ee2d2804481c7153c0828a4880e3008405d875b128e308c00c8747171a1d0c0508037013a0a9c4a28c75256203bc2778519086e13ec0388301066a3374865832f041a08f4120833701c60e64073c75b128a31d428c8411129e23d44a38901074a0b42071c4ef0eb625443ee894f11ea306c4a28c75128e308c4808a4b0ae63c4c0df85a50ade38743fd820900b60eb41888baa80e3008405d875b003202844a28c75054e027401b80710eb6251463a8021054e13bc28c84110b42251c6118747171a1d0c958894f11ea306c4a68b3d120210dc27d85731e26029401c8fd31f9607c407e86a112fa016c24e907907ba05aa038c4ef01c500660508021006e0274153875b128a31d495880ef09de14644a68b3d128e240405d8c3f00322b4c2d0841100e20c043a9833521963a742e8820d057223843138a4905ea1b6c0004071928a31d4277894714ee45841c6838f01fe1fdc4704019804202ec3ad8947120230fc0508037013a0a9c4a28c75256213bc28c8895184610dc1a384fb234601c418090cb1de23a7405782b90032168420880fd093a0af200cc4ef0a3212ac52585731e26157c2d2856f003101c615384ef00e223842e980e394f20414a75407185e200e4038850a81771d6c4a28c7500420a9c277809d0a32100c04f803681431d6c4a28c7500420a9c277809d0a32100c01b8947184610dc96e89b515aa15cc0508747249e027c56e85a1027e041452640a1a5ba2b544da82a709de1464480843709f6468c0508add0ba6104457c82f7093a15bc1f981f90e690286201809f9f260a9c7318e510dfe179c7158ca105c1027601b802125ba0a9c2c68a1f0b1e16542c885591576269421b82a71cc62af44f2809514e60c043d78753013e2c9204ac75b129a2cf44a382f10f5a2be427b82cd04c500f61b6897c806f008496e82a70f3213ec01b817102120194061812d0382) (ReplayFast.packedGroup 6 0x192c2ef8a950ef6164c3ad894517621e8c36a86410c7e3e041024019800a1b1450c9302801b192c362832921ba28642ef80c10f2a2f9c154818900ee32c4376825b0a4a1184321400b800a05a47cd40058042007c002812d001a002c010801902360d7c03282a7007e014c44488ef071201b402d853b1f920944511842f041d01b6865853704fa10bc6608b2480b7028c0df817102120f4c02bc1bf05560eb2029c021054e001400c811b001a01f4611835f00ca0bcc18981f1025a2404a57887b0ba60bcc3bf81710f5a2384003c56f000d00fe03e85d305e61dfc0b880c309de2384418890d165e0e241c38573295e15d401f86a112fa0fe422589d30826312201fc5d311c224ac486893705561c7a006c021003e0014010801900ae211c032812d001618f437f85e719ba014c01f817524460834006403f846200fa029c61d03ee014a02bc61d0042001400c811b00ca308c4e8800b00a7029c01fc63d0dfe179c66e800d828238aa005c00500320026006811a800b006401082a709f61e0c039800515162b4c3bf82f306be007c56a87592116251c4a6894512a2308c43d87ad1b1e2cf463a87dd19460e24aec8009001632cc14c828f070e06fc12a8349088220448b3400b8ba2328c067835f135a0a9c01f875302c6002c8c88a490a760444799400b83a20d0400584d305ba24744e9871b05021ac201fc1d1135a2aec2c7899b20f20e1c368400987120d7c179877f135a484c80584f7007e1f4c004844f0532095201fc77f039a15741a4400989a6127402b83fe800f0bcc3e9815310aa0d941fe400580a601cc00c8021054e1d644a389451202308c43d8c75187e00143bf82f306be01b492783150bae174c9db808b232202c452592b1066e27949d385c0800b0084153801900e6014c18e801f0eb2251c4808c3f129e23d460d894518ea253459e88b11b1e308c27d8a8d151e174c789809f007e1d140348a8300e22a1c003858f0ae61684073800500123fcc7c5805b0006426c4414071a19614dc038827d08361c1c30440698ba601a2003c4fb150e02742c792b1134e1684003907901fa434c845403f8eb2251c4808c231e262a342e98c3f129e23d44a68b3d11c213bc543803f03e24e1422e8537012d00fe54685d30eb2251c47084f70f5a24046118c3f129e23d44a68b3d0016134c24e88a9107e09fc01f900b044100fe2778a8d007e0e6436c89d3082a06e4161409f8ba6007c54782a709f60bbc17a82f71de202740388a8300d30a9436d8068813b2a1c4cd92b10ae6269c06c406d86be3fc417982a709f6308c470924f19460c5427b84f503e21f4c28d881100da1d6c42e835f129e254447a87dd071234a41c3844f0b220892029c0191c0e01cc01082a700a6007c3ff8759128e25344a78901184621ec59e88f5187e493c05280a10e8a53c404f82a714da027454640a58ba64fa2050c901003e0a9c470877f14da2a34547809d871a01c404bc069150501c6153918b0a6e28ac038826d016e1b0c1bf8f350a5e0454009407194560a9c8c5826d0a6e17bc3a981e50a961a6c20186fc80d3136404b83a700d101b60de897080a70064703807300420a9c3ad81e1128e25344a2894f12022cf447a801f29e2014c03684ef29b101b63ad8947184607844a28901129a2cf44a788f5003e014c1af8315054e1dfc63a807111c201b44f2405398ea0a9c27d8a8714da092c546858f13364ac421b85d300a501ce00c8021054e187403989ad15161dfc179835f013a18f455d875b09de163c4a389451846238463a8ca3062a07444cd9079077a14fc417409d80e60064aec407380420064039863d0eb6251c6118cdd0bce1bfc153809d09de2cac0a08a870d9233b204ec63d0bce1bfc1538cdd0eb6251c4a689451202308c43d8bf118ea50dc04e8f1301421dfc179835f05fe27444708315011602c49588a5d16560504364408b8baa1dfc29f88570115028637f82a7150e266c2018b2b1c561b241068684813b007c1538a8f157e27444cd8a6508064e5a039c01900421ffc04e8b2b00e6032406282a709de1d243a28e07003e53c43ac8947129e2404611887b11ea50dc92794db1716448c050809f86be328c0f887d310aa1574848409d803200843ff85e7003e18741538799013e1d4c03980af018a03245c591230eb2251c6119437129e23d44808e07249e53c404e87430efe02865368a83147e025c037c4d9037e0e341e9806e813b1d644a38c23249e50dc43d91a311c217543f7853f0a36215c415809d128e308c9279437112a29b454180a1071e0c5493582d502ca0d4c2c8826681430db42b783f2813f006401087ff1c0e1d6c4a28c75129a2cf44a385e70dfe007c1538073015e01c43a1877f150e29b4125899b079a15142018fcb19423ad2039cb2b0bce1bfc15381e5029646fc34d8073097e09b2038c75b128e23842ea91a31846493c43d81e1054e14fc42b8071013b0d7c045c327212101c63ad894711c217540f091a30a3620ac3f78c23249e253c47a894518ea253459e8895003e0a9c5438a6d0496163c4cd8573071e10dc14d83bf02ae0352029c411014900de2c780b28033006416580210032368c01b80530a76288c7de806b130a0f0c2dc89f880d714ec07a852d085e2bda034c2ed00dd014e01092dd003200dc035806900fa)) (q (ReplayFast.packedGroup 6 0x260ca238fe680132f2400880050116002400580730eb6253c60d838b1516179c6d68637060201dc11a82870e0638da03bc13501222922039c009011601dc0088757128e253460a89011846363c7f9802900e600de4e18581072a0e4c268803680e71d5c050894680170044004838b011601dc0058073135a2aec9fd8a8b072a1e8c180874707261d6c6828581128e30540778c23066a08c45308155138501ce0088757182a01cc3ab894d1b1e3fcc4a38bb9013e16041ca8393006d02863cf8070801700443ad8947129a30545dc8d8f0c6e004400580738b3a003626889c28017027c1c8858114e60e541c9800c8013022c03b85e702d2004400286d501461d5c4a887dd0012002c4d687a107162a2c180803b00e60b6c1b583ad0e6638dc09a82870ada08d201dc6dd0f3a00b2005c757129e23d44a38c231202002c35187111a8a09dc30580298052009401392ea80171d5c4a3890125420282004c5e70daa1d5c4a28c750c3a029455d900f0716100c545800b1bd20c0421b803b00120dec0b383452ade1e5a052c757128e2ee404f80a0814701dc008808b0eb6251c31b801107222654050c79d00e1027e5fd89a4811701dc2f38011000a2ab40458cd1072229c404b87591b5a25346c7809f0d3a026c1a88235002604d418c409f99ea028410d409793422aa43ab8599072a251c4a68c150f4624046118d8f13860e4c7f984d108aa3c4c13c83f88117001455680770022022c04f8a71012e1d5a050cb5114b5025e36e86d5134225344a78d8f17e223d404b8a97020e02846a286a1139e1e8486b40978bce2d4402ec09700b902869e78a5b03be290c0df87a11861027e1c88010812f083401f408b8dbe1b7436a89a10bce2aa43ab8599128e25344a7838b1202308c6c788f5150a0e44538808b152e3d1452d91fd1e26025c3508711013b0bb42e740979bce135c8988e2d005a226a045c6d51bd2166436f86dd134230c413d81b3037e0024521837b01c101de2f3801107162a3c6dd953e80eb0da411c40738b0215f41f940719202308c7898393072a49a42bd4047889e115444a8c2312021dec8d1924f03f6011c07b801880db195c163406b85e2183c3d685db0c42127a01dc4e90ef61d6c2d18d4f128e2514151889512fe0e541c9803a80bb108c758405b88aa22e422785d309ce24048d188e1045600641eb84870781015e0e98220807b1d644a38c231202112c13f8a39253e00f48ff403b889203dc01d403f94b647f4911403992022ee44708afb16c900de225800f8ff625f438d400d889625f4345400b95a64304758823100b900265868356800b00dc0058005269a002435d85e107ea0ac434a8b250af203047f3870703ce07ac36a8193001a04ec0078290801b04b42bc817505ba030403e817105e20ce410c8249108e2124611892d235a3ec41c6826b0e39002600286bb0bc21d4c006800b006e00149a680090bc21aec01c803f1f0a0fbc0f184e5169e42cc23a92f2807f01f4084812d054e030c0e084ef1932235c46d8c2311620c946c683d10c3207acade40398bc20d6c37f8071166a091431e80f2806f002c06f83ed000a178400580df1b7606c2006c16307de0cb2005c00b0f320014006803707ea03049a686bb0bc23f9c2bc82b103d61a543ac86d5164a251c4a681931846363c5f88ca3151a2a3c52b82dd1bc6092426882170432011201bc00d0016001435d85e100da00dc3ac89471846385401f875300ae0d7c59c83ef07ee058c01c854b0a12322201cc3850071015e2f087530eb2251c6119437129e23d44a688b11b1e1aec1538a8d15060a9436a86950d261ebc0f282230b1a30440df8d1b00d628fa01fc759128e308ca1b894518ea007c153805b06be1dfc6518389070e422c0f5902d1fce023c1e8824100ae2a7c54c858f09de266c83c803f11c1015e3ac89510fba253445882a709b20084223843f157a102c02b81c280b732bc5464037800a1aec005800d006e0d7c038863d1a161ffc5e58c2316720fdc02d40718bc21bfc34a830300ea457c3288e2b130604f405f81630c6500de005800d00da36dc00286bb13322a0c3ac8021006e2a1a036c0050bc21aec005801f001a2a3c179835f0eb6251c611831303d602fc3a9816329e1016e153830304da1304731403f8bb61b4201bc9510fba251c61180050bbe00343ca835d06260c540f580cf0c2a448c328828505ba295a010c037054d003e18093e70669003600285e10d761e541ae92f307ee143c06783a080170034002800b001e2a54a3a86630eba251c61181e8801f00143628f0118c60bbc0b183ef1a350036002800b0d8a00341fa86610eb6251c6118396801b0104005870f001a00143c180210eb625344a78b3d183623d401f89c1154e2b8c00781bf07a617846dd8a81071a014c1c7844f010e0bec10f405381a203c4097403f800a002c020875b128a2ec4362877b0b261e8c36a85e10f2a430c34a924925e60dec1a5805280431b141e4875b128e25146118bb118ea00fc01085e10d8a1dec98e879521861b541ae837925e60dec03d80539e363a943318b36807f1d6c4a28c7517620f2457189b1153e2af43bd8395263a1e54277905320b21edc979844f07ee006468d4021954e269c562401985ea0b12006c0050182002c3628a1921ba07ac00c800d263e) (q (ReplayFast.packedGroup 6 0x2ab41538901116226845578c231e2601a40248aa91836016c3a38059060201741fc804d03262c943d78ce7056e2da41ae8b2125e6387c05691fd022e4eaa02ec4831fe64bcc36a82b6809b0c043f189d3268e0834689833501de04445218187037e04cc120804c80b7251c4a788f515622ab4153890113422abc6118f1313ce22548d188e124260bdc02d8083010a16540dc80e3218e0fcc24e83b30fa9016e4a391a30ade253459e83f307f212744e993471892103c15d844a8093308c4808aad1e262abc4f389a1054e163c958899b0ae6039c0778411268e3fcc10683fd0032377c02c403f806600140018aad000a002401f801f156100fe3ad894518ea25345f882a7007e38ac201899b0c7a2aa201fc20d046200fa001c009000a007c15381e1000615b43ad894f11ea253459e88b11b1e251c611890114e22ab44f38aaf15620bc402d80690ae6012447080bb09de16442ca809480931d6c4a389011846016c1c695630ab20e3c1fc894f11ea25346c7857513a626ca001c01f0eb6253c47a8947112a308c48081e1054e01242748a71155a2ac42b9805b09ea13a43a487450aae15742ad9563046e0ff400181f1113e01bc0a44049854e15b4024404b842603b418b40498bce1bfc00f875b129e23d44a28c75129a2fc46c781e1054e29c45568ab100921dfc542804b15522cd402e8e6316d23e1472c8429076d012e00f8ab10bce1bfc153858f1336100c715863f041a00fc32e838d152e102413d404985e21d6c4a388e100920e145424049854e1d6c4a28b1118ea007c558894718460bc4927804b15521bfc4a68bf1166a01742b9804880bb020402e40498eb625145888c75129e23d4558894718460bc4927804b155225344588107152e15bc178924f07e60ff403787ef0fca01240588ca919ce083450a80ae80930bc421c8c61009217dc223404b871e15cc025405b83f20dac6a1405993ce497c54240478b220e72020c009001b0a9c002800c8067050c004c0050082003402080050fb600143ad89451762016402080090d6a1dec01985e10b261e8c36a804700b615b4668405b8602056c19e40478bc218bc7528663001500ce3ad8945176215b455689a10b261dec4a788f5128e225461185730ade011c3a6855d0ab6493c11b83f900063c2401940478ade15cc3ad894517620e2c2b68a85155a26841ca877b0b261e8c3db89510fba253459e894718460c7402d8aaf13ce27140d28af9101a0fe417b89bb06d6011c16b95ba80b70c043ad894f11ea25145d8894d17e21c3c30e89930136093c52d91fd09423014613801315520eac08c92330491016602080050fb615b48354041801201640208c6300b6178435a816306d208cc37986990f02076481687271701010602094f480b3016406f800900ea016c1f6407583420166004805900b61c3c002878300ea270455b8adb152a02443ab8ae3128e24046118113249e40041af831501ae022a03ac00900b2016c18e870f000a1e0c1c5949307260e544cc8a850eb601d44a38a8d1202308c2e9858100e61d1c3ce84d5249e0e641fc886f049a01da039c5d30eb625145d8894d167a251c48087e700e6113c2bd801903f23d2a03ac6b50dda01d2048c99300a9016e35a828b055a0c0419e40598012001402c8ab715b62a0402d8ae329ea1d6c4a38c23120227043878783068e0bc42c09243012222f426a841681230bc43ad89471202308c92185810ba60bf4045c7f9092221ba02dc0090086016ca3a40738ba61d6c4a28bb1128e129c58d8af90c92115202cc073000a1d6c4a38c2312020784004870f0f0601643a187470f3a54f41c9839114e229dc2c092430afa0e641fc886f253e01de41f808a80b301cc002875b128a2ec44a381e1072a41aca9e83930722129c227845514ee174c58d86490af623840fc8059003101cea7a805b80121ad437685e70d26024c1b4828b06120cf202cc3d7175500de1ca88e1020602e42e781bf03f90026004801102d20e2c679811a801b15b4055400982d23e6c0048011000a1e0c3ac8947129a30544808c231b1e30fc039805b001a00dc569858100b230844e183930e8e0e542be84d108aa021c2ba8fb10ff607b4421836b039501663ac859f0b3a16044a887dd129a363c1c9857d127e1feca74836b0b9500de3c1800500220024039805b001a1d644a38901187e25346c78c151fe600dc3ac8947120230fc4a28bb1014100363ac8947120230fc4a78c1b128a2ec44a68b3d1b1e308c60a8aad155e279c04b83911fe63c4c1cc8c4b14e2100c02c8c2107261d1c1ca800d007901662c6859d0b3e14d40778111148606fc65d81330726016202dc759128e240461f894d167a22c46118ab115aa2b742e9839900b6144c03b8c210b020e4c126874709aa0e44921841710de210c045d237044101de2e98d7f184624042ce80770e8e13540a6827924860fe443788a5141a38d203bc5d31afe308c4808b1b07261dcc0fd85810afa19d202dc5d315621d644a68b3d157e0e4cada805a80e7001400880090eb2251c4808c3f128a2ec40b48f7300e61b5c56980710efa33cc5464073802205a41c58cf3151d016e2b68759129e23d44a28c75128e308c4808a1f157e504464c85810afa016c3a39243036a027202dc39500b500260b48f9b0011002e35d86950d26) (ReplayFast.packedGroup 6 0x2b9c1b7838b07223a8c5478a7b0d3a08c4180835101360cd401a89c90011018e1a88b1280b7000c00980290002195c031811f00b6179c376804f0d3a1ab2027c04f0e6d016e00b805b00de179c376800500361a7474f8ea3068a059c1ae956e803704a437685e700360d640ad824504b62ccc4e480cc80df264c78040638006004c4c98d5680bb000ca2440138006005c0098ad915aa2cb4001804b823e0102009c0030052004c57389b52bce29943ac81f706de20144a3894d128a1a7435586a918462fc463a8033013646b418995a507fa00d45d580190fe6444c55f40138006047c009805900831a742f386ed0d2a1a4c16086551e2e13fc1634013800600a40008a692a821d644a389011846004c02080e51fda1d2c1e8808c8083000c02a8a930d3a026c01a40138006005c3ac894517620e5430e8ac327fa1e8c3db801301ca1d2402540138006047c02a8a930eb225144a38901129e23d456193fd24b60c040098aa5129a2fc44de8041092206ea009c003002e2ec43d186d514d2000427d843700ba1a7407280130e920c7c44d405d8006195439b8739099a0a7417185cf191a0ae42e2405b8cae28dc6e98423171601fc13a823480b3005c596404b980a093a014c0290096010c574404b8ae2012a027cf170d25012e014875b00062b9c4a2804b1586000c32b8391071636b453f8a930daa0c041188e5906c6073a025c00318ea2ec427785a3249a1b54a24925b060208c46d283350806051a023c0f7068500a601480030ae22b62014c0290073000c4674029802e00e459680030072187400084fb137a29a4aa080e50eb20f2c3a585d70baa251c4a284391202308c4ee835d02fe12340278391249e29fc1f983fd0602127444f80d11c5a29440148ac3026a34ec2158ea104dd00e62b8800315ce55043ac804f128e25346118bf10922010401980388083000c92d800314d21a7414689b70416083406385e70dda3ac4973819a8073000c4de886e80670604abe402998ea2ec4277924d09ba4a3415f824e8003000c0188017000600040198003291e00a400b80030002034c4a28bb1128e2b9c4de856d054e01c40084033955a2ad45f28ab08057005c0bd4001800600c4001801700562ad45568001152e1d7c4a380bd150a2f8c2c291a71846268400f8ab70b060fe4582878907220e549358a71072611540d48e51155d00ae001948f000215fc00180170eb6251c6118901137a2a945da858116361f1c1c0857d00721d2c2ea924f042500a63ad894718462f8c0158033120200a402340338e9600ca000c003002e000455a8aad13421d6c4a38945003e2f8c5d88ab70056160c2c283f907220e54538839300821fcc22a8c55155d0006001948f003e00042bf8003002e26f45778ae107260e5403940018afe000c30e875b129e306c4a38c23086e26f40258059000209040ff87f514a1012e3ad894f11ea251c4a284370e1e1d2c3a682f10afa04ac001801715de31d45d893fd1586019c3db897f006d011e00b80470eb500ce2eb804a8003000c00b8aef0eb6251463a8bb1128e4ff4a398ac300ce0b9c3db91a311c200cc4bf84dd077a000448a404b8baa161c02540598006005c3ad894718462e344a68bf114d2550458d843906260a0c6908ef701ba17542be87ef00460a4c10940538b56067c711404d80c60fcc450849d07c20402024c1671d3e0a2a01cc0170071011e4a38b1b002e1d5c4a38be3234e24042c4957f07e6185c57c82f703ea4d3c5d54045932641aa020c6ed0bce3c3420e8238802f000c00b403f8b320a8c3ad8403128a34ac31f4035846a0022019c4e7074600d2009c1f71fda1234716400d8466076a004c273000f096c0b68012800b0c2420e8ca080070104004801f00120a9c2b6800500121d6c4a38c2300662e344a788f5129a22c46c7800700060a9c5578ab1001a1aec2f0803f062607ac7f3891715ee0fa436a82a5152d0036003800515622abc004875b128e308c0198b8d129e23d460d894518ea25344588d8f00060a9c538838d0d76178401f908b06260e3c0f5902d008e07447f385d9001a290c0228049070a0d6c54240458ae60112024c2a715522da43d786d5164a0a940878a97089a116429840478006001400482a7000e1d6c4a3894d1b1e2cf44a788f50066308c5c68a71155e00fc18981eb205a178435d8ab111621d4c59c8385150a011c18486d515ed011e31382a52a0219a454b40458b1e16842a79079024100fe897800280670bbc631800280430bcc2d08044800f000c004934d00120a9c2b6800680171244436836b1d2d001e00380030bbe002400286bb0dfe0c0c85b944706c2002a006c1bf00a60e3424f84d3089e011c26885ce800f00240028ab113421d6c4a28c750006177c1538799125e2aa42c780210a322a5c201864f2311000e004800d0066001401f875b129e23d460d894d167a22c46c78947184624040018009054e1e644d08aad155e01243a6892f09ee13d492782b3156201a40268573000d01364d082a7032616540dc8389164a0a6c54282b70f0e1272003c00500120a9c4d08799125e308c3a6924f09ea1d1443d804d150a328c0f88006809b001400482b31562268402e83f900990126004801f00120a9c2b980050012000c01f875b128e25346c78b3d128a31d44a788f51562)))) (q (q (ReplayFast.packedGroup 6 0x5426089c90122033200dc00f0eb625145d8805f0002006c015c6630d66318c1948308803701fc36a8172801f000402f8663001e010c02e802b1a5d003e000805f003653d4007802ba25a0fdc1f783090cc61784359804f042a0cac3788089166627fa00dc0010cc60dbc038869d06523baa007c6631a5d00060048001000b00bc15340018012000404180df0716046c1c88e510275000602f800900b20dbc06f806502e2000400781c1018600fc03e807312e62f8c05e802b02361a742b885e70dda01b40208005003501ce03e80c30382017c06f805919b60e2c36a81a102360c04039809700de05d405389671b4a0cd446c8d6c80e71a74100403f8ba601cc4ba8973121e2f8cada803f072a0e4c22a40738e1e02840498073005a025c0378a3110b225b40fc82df0fba0eb42c182ec801f002402f800f01be01941c5811b00b204ac036869d012e05d44c981b080db1bb42f3809b0d26013c78b806c801f002406f8065000213ec03e800f00b215c401a8049060a0682057c30123b501ce35486ab014200b42c283f2807f01cc2c1858507f1005e00b803e806f005c01b406b802e01aa001c003067d00be001802e815b000c0b04031800600c2016c017005902ae00180ea80f3000c03c40a9802e16a2052c01706e1028e00194188143005c253409f802e38f204ec0031ed9026600b8432812f005c5e640958006496a049c0170f6d024600180e8811b000ca39408b80065012043c0032ad5021600193fc8107000c0ce4081802e308203fc00328f101de00b926880cf000c0334075802e43da039c017234d01c600b8ea280df005c5824069802e2382031c0031379018600b87a280bf000c08f405b800629fa02cc0030219015e001810a80a3000c55a404d80062b9a025c00315c1010e0018aee807b000c552403380062b0a015c0170f1500660018a688027000c549400f8006005c2e9810d02e2046c17980bd06ce24344b987e726c60e7c227808708aa203c42b8013001e1e2c0d58a3112ce258483e889710f250ac0bb909e801f161400740138006005c086811b06ce05c42c2800f0f1606ac518896701a207e46ed8226801f1aac0ee40098006003c56c8137001e0024569801315aa2b6caf18003002e1b2a009c01f0006003c56c85710006005c0078ad906de2b6c38789ad00262aec3ad8ea30b0a3aa44a389510b060e2c1c8869d13be0a6436a8c230fba2a2c53b9351063609141b4804906121ccc067817880272b6c5e5800315b202f4545839100a229da007c0030012003c15384070006005c00782a70012000427d85d300261d644a3894d128a253c4808d8f11622cf463a88f5187e006457394af021601a45fc82430ae6266c277858f0822238407382f71fe6013200cc137001d004e00f800f8006002400c800f00262b82007c0170006002400c8759128e240461f89510fba25145d8894d167a363c00880010ba61f9c9b183950896113c420802b2bca2b9c6108ff30c4e003c2c693fd24b60e4401e836d1f92015c7d58b9e8057005c5f191a70b0a263a00cc003001200645708ae300962f2c0018ae1017a2a342b8839100a229e200cc003001200043ac8947120230fc00c8aef017a2a542b88049002a096c119823f061200ac11a89c91aee081a015c003128e2bbc05e92791529006638780190056005c3ac89451762253459e93630ba61f9c1ca844b10b2115447b89510fba251c480805f00c20db40de8d290d5e34da015c0170eb225145d8894d167a4d8c2e987e7072a115440689510fba251c611890109f600ac1b581f9248626ec4ee82f7220e4d42015c0170eb225145d8894d167a4d8c2e987e7072a11544a389012ac60fe200cc70f00321d644a38c23008607dc01940198eb2251c5f185d3120200644a28bb1129a2cf41ca802a80a300d402483048097005c4d893f9157a1d6c4a3894517c62ec42c28583234e1edc02580170e9a1d6c4a38c230b0a2f8c8d3858307e622d40f883130f120162025c01718ea1374aaa4047802e258a021c759128a2ec44a68b3d128e174c4808be3003225443ee8395002e174c3f393630056021c1b9885f04c9006600b86ab0f160a5c2fe401380262b72004c01900121c3c014c0030151006600c8137001100660018009003e2b9a004c003002e002400c8aef17ca2b6a00cc009000200640148043002e1d644a3894d128a2f8c05e8d8f176243dc2c28a8b24d2011c54e84d919ae2c1434e86a50095011e00b8759128a2ec44a38be302520c2402387b7218605bc1aa835d0f16160c34e804b927e064c03140478b1a374c9fd4043802e00245f2802980060174728925a803315c40018009000226f456c87591b5a169c2c98947129a25144a786d50dbe22546c78bb118ea23d401480430006179c30e84371e8a3a1453f8ac307360062014c003002e179c44a8593137a0154a2490c30052010e13d8aa48053000c30e843700322b0c6e98b8b00a206bc04c86888033005c2c984ef008e266a009c01717c90026001800915de2ba40098aa70ebe251c4808be3184616140218003002e2bbc56d91a7138229ac0fb911f02720ff400c93568027002457484370086005c001800913822b6c5748aef000213ec53581f70eb2251c4808be3234e161488f83fd113e012c71640098006005c009802900b6) (ReplayFast.packedGroup 5 0x365c1b7806f07be2a3a001c31d000e0044001800f001a0102007c007002a0042006c0070eb625145d8894d1162251c5f181250022009c007800d007201d466d8599100600ec37d400fa1420022001c00f024a001c008801d0036018c026809d00a200643ad8003129a15f41c983950b3a363c5f88455089616047f180228037044401b8759128e006c180802d0eb2253459e8d8f00560544040858d066a31ac29a4037805602042c6908e8057001c01f401d801200ac7e48d3b098a14ec088825127be261400e8036805744b4004400f824a0c74004800700220904015800f21420054020c0070eb625145d88027007e336a016c0071d59009e0038027157d003e0038011001e00343ad89451762251c5f18075004e02a401c804113624fe401686fa80831d6c029839304c100e654f86d719b5009e3ad894717c601d44a28bb1134a16141c98395004d00360038add143e2a840068abe8057001c0088759128e25145d88039015e00aa01fc57f1ee500e60038fc90b1a02bc04c4037800e023c7dc402380460b641fc403180ea1614013c07708aa160c1fc40258432251c4a281ef00d22c4436c82890645007e04f82950eb9005e012802718c2265200ac0850159003e0428033009600f4006c05303ad001e00f800701be000400a838b02362d240d04007800e01e4003800d0071001e018800f0116003c00080150c96177c01b8051000e005c0194007802a003c01b805d0002192c2ef8006806f15fc02240079096282411a8006803715fc00d40358722016a018c0010662005600a8031002a022c3878001002a00fc2f880410afe012c387875b128e25145d88c75129e23d41c980370ada012401a4037814200cc042808d00ce0e4487f845700c215f430f8036806b15b404a8305006901063ad89510fba25145d8894718462f8c02889a1155e01bc2c280a106de0e4c1ca85830896277c40580a5053206fc6a8403f8eb6251c015c01b0afe017200dc051017a2a1200ac001002a037c00d805502360e446cb813a8037037c1c5802b02350056000870f001e0034571804328ea1d644a3894d0b0a15c42c18be318462cf400a8ac5008601bc34e89c100be17c438785e102e6277c6c486d50452319c55340158086251c5f1806f14d627042f8801b150207cc4ef400d801e015400080150eb625145d8805f0019006e1808dbb2a8a178c0ea81c5064100360b986d500c216342c98049001a091a00ac0010be21c3c009836f1332295c3ac89470b0a160c611804713be178470a8fb0801f003c3ad894718462f8c00086630036010c05e836f00de2a542b8869d06760cac194807b02de)) (q (ReplayFast.packedGroup 4 0x3e3cc800f002715c4001800916920a9c1b780070eb2251c4a28be3184602f45d88195151e2a54005c393072a00c2001c003000a002c00182a700260054031804b00a2016c3ab84e9128e25145888c75071a006c01985a101b601ac22740138016002400182a7000e0054031804b009a016c3ab82f1003600cc277801f0d7a1784012803d0af20062005c003054e00bc0038015009a000c0258757128e2ee4153801300a2006c2bb8033128a31d42d08009129a2cf46c78c2300c617c418e879901561b5459281930d16002c3a5900b0041004e0018009063a0a9c6cb801b002a012c00980330eae0d7c17984ef2116251c4a6894500d2308c4588c750bc21af48d68389070e07ac30c83d107ea00f4051812308861684058812703f9006e001800700ae2fe200ac1370007000c0d080070022000c041838b1b2e046a001c0070022000c04a8e39000e00440018015004e1d6c4a28bb10b32021a00ac0070022000c004912d0eb2251c4a6894517c6363c5d881e1010e0474007859f09b2335c018400f800e54fa001c009000e0044001800d9b2e0172001c00700061d6c008815d001a02040d1875b129e306ca1f89451762251c5f1800f072600c2007c0070eb6253c60d943f12a21f741748393014a0f62006c9510fba251c5f18009000e) (q (ReplayFast.packedGroup 1 0xc0038009006a003a004c00b0012001c001800d001f00a4021400b800e000c0148011001e004c3ac8947128a2f8c6118bb1002e002a008c0070021) (ReplayFast.packedGroup 0 0x18001000a037a000c7990006068400087990006365c0c640038016))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314263 : (runProg 6 (evenMask 217) (s2314263,get4 s2314263 0) p2314263).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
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
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h31 h32 h44 h46 h48 h52 h58 h59 h64 h90 h105 h117 h122 h123 h125
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u95 := (R u31 Z1534 31)
  have u96 := (R u32 Z1587 32)
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2314263 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3388,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z878,Z3978,Z878,Z878⟩,Z1745,(R Z2566 u58 58)⟩,⟨⟨(R u7 Z294 7),Z3611,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u117 Z1039 117),Z4076,(R u117 Z1039 117),(R u117 Z1039 117)⟩,(R Z1900 u69 69),(R u117 Z2729 117)⟩,⟨⟨Z493,Z3776,Z493,Z493⟩,(R u121 Z1255 121),(R u46 Z2135 46),(R u117 Z2844 117)⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3897,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,(R (R Z1530 u90 90) u96 96),(R u48 (R u46 Z2342 46) 48),(R Z3129 u53 53)⟩⟩,⟨⟨⟨Z35,Z3436,Z35,Z35⟩,⟨Z919,Z3998,Z919,Z919⟩,Z1778,Z2610⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3641,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1091 70),Z4109,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1958,Z2765⟩,⟨⟨Z525,Z3820,Z525,Z525⟩,(R u31 Z1339 31),(R (R Z2195 u44 44) u59 59),Z2886⟩,⟨⟨(R u7 Z704 7),Z3917,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u31 Z1552 31),Z2393,(R u31 Z3231 31)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3501,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z951,Z4020,Z951,Z951⟩,(R Z1821 u44 44),(R Z2642 u123 123)⟩,⟨⟨(R u65 Z396 65),Z3690,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1139 71),Z4129,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u71 Z1999 71),(R u117 Z2787 117)⟩,⟨⟨Z569,Z3841,Z569,Z569⟩,(R (R Z1423 u90 90) u96 96),Z2259,Z2911⟩,⟨⟨Z766,Z3937,Z766,Z766⟩,Z1661,(R Z2431 u112 112),Z3317⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3563,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z988,Z4041,Z988,Z988⟩,Z1847,Z2685⟩,⟨⟨Z448,Z3735,Z448,Z448⟩,⟨Z1190,Z4156,Z1190,Z1190⟩,(R Z2059 u112 112),Z2823⟩,⟨⟨Z610,Z3873,Z610,Z610⟩,(R u32 Z1485 32),Z2317,Z3095⟩,⟨⟨(R u65 Z832 65),Z3958,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1715,(R u121 (R u117 Z2519 117) 121),Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3408,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z896 u90 90),Z3982,(R Z896 u90 90),(R Z896 u90 90)⟩,Z1751,Z2573⟩,⟨⟨(R u71 Z301 71),Z3615,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u117 Z1048 117),Z4081,(R u117 Z1048 117),(R u117 Z1048 117)⟩,(R u46 (R u6 Z1920 6) 46),(R u117 Z2736 117)⟩,⟨⟨Z503,Z3783,Z503,Z503⟩,(R u121 Z1261 121),(R (R Z2165 u105 105) u110 110),Z2849⟩,⟨⟨(R u70 Z667 70),Z3901,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 (R u31 Z1537 31) 32),(R u46 Z2348 46),(R u46 Z3178 46)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3443,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z926,Z4004,Z926,Z926⟩,Z1786,(R Z2617 u52 52)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3651,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1100 70),Z4113,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u7 Z1968 7),Z2770⟩,⟨⟨Z532,Z3826,Z532,Z532⟩,Z1356,Z2205,Z2891⟩,⟨⟨(R u71 Z721 71),Z3921,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 (R u31 Z1590 31) 32),Z2399,(R (R (R Z3259 u95 95) u123 123) u125 125)⟩⟩,⟨⟨⟨Z162,Z3510,Z162,Z162⟩,⟨(R (R Z973 u28 28) u52 52),Z4025,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1826,(R Z2646 u123 123)⟩,⟨⟨(R u65 Z408 65),Z3707,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1152 71),Z4134,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u71 Z2004 71),Z2792⟩,⟨⟨Z576,Z3860,Z576,Z576⟩,Z1453,Z2269,(R u57 Z2926 57)⟩,⟨⟨Z792,Z3942,Z792,Z792⟩,(R u65 Z1679 65),(R u48 (R u46 Z2439 46) 48),Z3321⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3569,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z999,Z4046,Z999,Z999⟩,Z1851,Z2689⟩,⟨⟨(R Z468 u90 90),Z3752,(R Z468 u90 90),(R Z468 u90 90)⟩,⟨(R Z1210 u96 96),Z4164,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u57 Z2070 57),(R Z2830 u53 53)⟩,⟨⟨Z618,Z3877,Z618,Z618⟩,Z1490,(R (R (R Z2327 u105 105) u110 110) u125 125),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z840,Z3962,Z840,Z840⟩,Z1722,(R u121 Z2528 121),Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3417,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z900,Z3988,Z900,Z900⟩,Z1760,Z2586⟩,⟨⟨(R u71 Z309 71),Z3619,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1069 6),Z4087,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u46 (R u6 Z1925 6) 46),(R u117 Z2745 117)⟩,⟨⟨Z510,Z3789,Z510,Z510⟩,(R u26 Z1286 26),(R (R Z2169 u110 110) u122 122),Z2862⟩,⟨⟨(R Z682 u110 110),Z3905,(R Z682 u110 110),(R Z682 u110 110)⟩,(R u32 (R u31 Z1541 31) 32),(R u48 Z2384 48),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3486,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z933,Z4010,Z933,Z933⟩,Z1796,Z2623⟩,⟨⟨(R u1 Z370 1),Z3656,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1110,Z4119,Z1110,Z1110⟩,(R u7 Z1977 7),(R Z2778 u53 53)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3830,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R Z1372 u123 123),(R (R Z2220 u105 105) u123 123),Z2900⟩,⟨⟨(R Z735 u95 95),Z3927,(R Z735 u95 95),(R Z735 u95 95)⟩,(R u1 Z1644 1),Z2420,Z3291⟩⟩,⟨⟨⟨Z188,Z3517,Z188,Z188⟩,⟨Z978,Z4030,Z978,Z978⟩,Z1833,Z2677⟩,⟨⟨(R u26 Z424 26),Z3713,(R u26 Z424 26),(R u26 Z424 26)⟩,⟨(R u32 Z1168 32),Z4139,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u48 Z2019 48),Z2797⟩,⟨⟨Z580,Z3864,Z580,Z580⟩,Z1471,(R Z2274 u112 112),(R u121 Z2943 121)⟩,⟨⟨(R u1 Z802 1),Z3946,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1693,Z2488,Z3327⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3575,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1003,Z4066,Z1003,Z1003⟩,(R u117 Z1881 117),Z2693⟩,⟨⟨Z477,Z3760,Z477,Z477⟩,(R u57 (R u26 Z1220 26) 57),(R u57 Z2078 57),(R u117 Z2835 117)⟩,⟨⟨(R Z627 u69 69),Z3881,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1496 32),(R u48 (R u46 Z2332 46) 48),(R Z3103 u123 123)⟩,⟨⟨(R u26 Z854 26),Z3968,(R u26 Z854 26),(R u26 Z854 26)⟩,Z1730,Z2541,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3427,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z907,Z3994,Z907,Z907⟩,Z1772,(R Z2592 u122 122)⟩,⟨⟨(R u71 Z313 71),Z3629,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1076 6),Z4103,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u70 Z1944 70),(R (R u117 Z2751 117) u125 125)⟩,⟨⟨Z519,Z3811,Z519,Z519⟩,(R (R u26 Z1294 26) u58 58),(R (R Z2191 u44 44) u59 59),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u7 Z695 7),Z3911,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u31 Z1546 31),(R u48 Z2388 48),Z3211⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3495,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z942,Z4014,Z942,Z942⟩,Z1800,Z2630⟩,⟨⟨(R u1 Z382 1),Z3663,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u31 (R u7 Z1124 7) 31),Z4123,(R u31 (R u7 Z1124 7) 31),(R u31 (R u7 Z1124 7) 31)⟩,(R u71 Z1991 71),(R u117 Z2783 117)⟩,⟨⟨Z560,Z3835,Z560,Z560⟩,Z1410,Z2252,Z2907⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3933,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R u1 Z1653 1),Z2425,(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3545,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z982,Z4036,Z982,Z982⟩,Z1839,Z2681⟩,⟨⟨(R u26 Z433 26),Z3719,(R u26 Z433 26),(R u26 Z433 26)⟩,⟨Z1176,Z4151,Z1176,Z1176⟩,(R u48 Z2028 48),Z2812⟩,⟨⟨(R Z602 u5 5),Z3868,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1479 u125 125),(R u46 Z2279 46),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z824 65),Z3952,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1704,(R u57 Z2502 57),Z3335⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3589,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4071,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1889,Z2697⟩,⟨⟨Z484,Z3764,Z484,Z484⟩,(R u57 Z1229 57),Z2086,Z2839⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3885,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,Z1516,(R u46 Z2337 46),(R u57 Z3112 57)⟩,⟨⟨(R u26 Z863 26),Z3974,(R u26 Z863 26),(R u26 Z863 26)⟩,Z1741,Z2560,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3390,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z884,Z3979,Z884,Z884⟩,Z1746,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u7 Z295 7),Z3612,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1041,Z4078,Z1041,Z1041⟩,Z1905,(R u117 Z2730 117)⟩,⟨⟨Z495,Z3778,Z495,Z495⟩,(R u121 Z1257 121),(R (R Z2141 u44 44) u58 58),(R u117 Z2845 117)⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3898,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,(R (R Z1533 u90 90) u96 96),(R u48 (R u46 Z2343 46) 48),Z3158⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3437,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z923,Z4001,Z923,Z923⟩,Z1780,Z2613⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3642,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1093 70),Z4110,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u7 Z1962 7),Z2766⟩,⟨⟨Z526,Z3823,Z526,Z526⟩,(R (R Z1346 u28 28) u59 59),(R Z2196 u59 59),Z2887⟩,⟨⟨(R u31 (R u7 Z706 7) 31),Z3918,(R u31 (R u7 Z706 7) 31),(R u31 (R u7 Z706 7) 31)⟩,(R u31 Z1553 31),Z2394,(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3505,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z957,Z4021,Z957,Z957⟩,(R (R Z1823 u44 44) u52 52),Z2643⟩,⟨⟨(R u65 Z399 65),Z3696,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1142 71),Z4130,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u71 Z2000 71),(R u117 Z2788 117)⟩,⟨⟨Z572,Z3854,Z572,Z572⟩,(R (R Z1424 u90 90) u96 96),Z2263,(R u57 Z2923 57)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3938,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u65 Z1670 65),(R Z2432 u112 112),Z3318⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3564,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z991,Z4042,Z991,Z991⟩,Z1848,Z2686⟩,⟨⟨Z451,Z3742,Z451,Z451⟩,⟨Z1193,Z4157,Z1193,Z1193⟩,(R Z2061 u112 112),Z2824⟩,⟨⟨Z612,Z3874,Z612,Z612⟩,(R u26 Z1486 26),(R (R (R Z2323 u105 105) u110 110) u125 125),Z3096⟩,⟨⟨(R u65 Z834 65),Z3959,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1716,(R u121 Z2522 121),Z3352⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3412,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z897 u90 90),Z3985,(R Z897 u90 90),(R Z897 u90 90)⟩,Z1752,Z2577⟩,⟨⟨(R u71 Z302 71),Z3616,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1051 u69 69),Z4083,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u6 Z1921 6),(R u117 Z2738 117)⟩,⟨⟨Z504,Z3784,Z504,Z504⟩,(R Z1263 u90 90),(R (R (R Z2166 u105 105) u110 110) u122 122),Z2850⟩,⟨⟨(R u70 Z670 70),Z3902,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 (R u31 Z1538 31) 32),(R u46 Z2354 46),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3446,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z928,Z4007,Z928,Z928⟩,Z1789,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3652,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1102 70),Z4114,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u7 Z1971 7),Z2771⟩,⟨⟨Z538,Z3827,Z538,Z538⟩,Z1362,Z2214,Z2892⟩,⟨⟨(R u71 Z723 71),Z3922,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 (R u31 Z1595 31) 32),Z2401,(R (R (R Z3260 u95 95) u123 123) u125 125)⟩⟩,⟨⟨⟨Z163,Z3512,Z163,Z163⟩,⟨(R (R Z975 u28 28) u52 52),Z4026,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,Z1827,Z2674⟩,⟨⟨(R u65 Z411 65),Z3708,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1155 71),Z4136,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z2005,Z2793⟩,⟨⟨Z577,Z3861,Z577,Z577⟩,Z1459,(R Z2270 u112 112),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z795 1),Z3943,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u65 Z1682 65),(R u48 Z2444 48),Z3322⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3570,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1000,Z4047,Z1000,Z1000⟩,Z1852,Z2690⟩,⟨⟨(R Z472 u90 90),Z3756,(R Z472 u90 90),(R Z472 u90 90)⟩,⟨(R Z1213 u96 96),Z4165,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u57 Z2072 57),(R Z2832 u53 53)⟩,⟨⟨Z619,Z3878,Z619,Z619⟩,(R u32 (R u26 Z1492 26) 32),(R (R Z2328 u105 105) u125 125),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z845,Z3965,Z845,Z845⟩,Z1724,(R u121 Z2529 121),Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3422,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z902,Z3991,Z902,Z902⟩,Z1763,(R Z2588 u122 122)⟩,⟨⟨(R u71 Z310 71),Z3620,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1071 6),Z4088,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u70 Z1935 70),(R (R u117 Z2747 117) u125 125)⟩,⟨⟨Z512,Z3791,Z512,Z512⟩,(R (R (R u26 Z1291 26) u28 28) u58 58),Z2170,Z2863⟩,⟨⟨Z686,Z3906,Z686,Z686⟩,(R u32 (R u31 Z1543 31) 32),(R u48 Z2385 48),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨Z88,Z3488,Z88,Z88⟩,⟨Z935,Z4011,Z935,Z935⟩,Z1797,Z2624⟩,⟨⟨(R u1 Z373 1),Z3658,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1116 7),Z4120,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u7 Z1978 7),(R u117 Z2780 117)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3831,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R (R Z1373 u95 95) u123 123),(R Z2221 u123 123),Z2902⟩,⟨⟨Z739,Z3928,Z739,Z739⟩,(R u1 Z1647 1),Z2421,Z3292⟩⟩,⟨⟨⟨Z189,Z3519,Z189,Z189⟩,⟨Z979,Z4031,Z979,Z979⟩,Z1834,Z2678⟩,⟨⟨Z425,Z3715,Z425,Z425⟩,⟨Z1170,Z4147,Z1170,Z1170⟩,(R u48 Z2022 48),Z2805⟩,⟨⟨Z590,Z3865,Z590,Z590⟩,(R (R Z1476 u95 95) u125 125),(R Z2275 u112 112),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u1 Z806 1),Z3949,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1696,(R u57 Z2490 57),Z3328⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3577,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1004,Z4067,Z1004,Z1004⟩,Z1883,Z2694⟩,⟨⟨Z478,Z3761,Z478,Z478⟩,(R u57 (R u26 Z1223 26) 57),(R u57 Z2080 57),(R u117 Z2836 117)⟩,⟨⟨(R Z628 u69 69),Z3882,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1497 32),(R u48 (R u46 Z2333 46) 48),(R Z3104 u122 122)⟩,⟨⟨(R u26 Z856 26),Z3971,(R u26 Z856 26),(R u26 Z856 26)⟩,Z1731,Z2547,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3432,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z911,Z3995,Z911,Z911⟩,Z1774,(R Z2593 u122 122)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3632,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1077 6),Z4104,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u70 Z1947 70),(R (R u117 Z2752 117) u125 125)⟩,⟨⟨Z521,Z3816,Z521,Z521⟩,(R (R (R u26 Z1295 26) u28 28) u58 58),(R Z2192 u44 44),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u7 Z697 7),Z3912,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u31 Z1547 31),(R u48 Z2389 48),Z3225⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3496,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z945,Z4015,Z945,Z945⟩,Z1803,Z2636⟩,⟨⟨(R u1 Z383 1),Z3670,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u31 (R u7 Z1127 7) 31),Z4125,(R u31 (R u7 Z1127 7) 31),(R u31 (R u7 Z1127 7) 31)⟩,(R u71 Z1993 71),(R u117 Z2784 117)⟩,⟨⟨Z561,Z3837,Z561,Z561⟩,Z1411,Z2253,Z2908⟩,⟨⟨(R u32 Z751 32),Z3934,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u1 Z1655 1),Z2427,(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3546,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z985,Z4037,Z985,Z985⟩,Z1840,Z2682⟩,⟨⟨(R u26 Z437 26),Z3721,(R u26 Z437 26),(R u26 Z437 26)⟩,⟨(R u32 Z1178 32),Z4152,(R u32 Z1178 32),(R u32 Z1178 32)⟩,Z2034,Z2813⟩,⟨⟨(R Z604 u5 5),Z3870,(R Z604 u5 5),(R Z604 u5 5)⟩,(R (R Z1480 u95 95) u125 125),(R u46 Z2281 46),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z826 65),Z3955,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1705,(R u57 Z2503 57),Z3337⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3591,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1032,Z4073,Z1032,Z1032⟩,(R u117 Z1890 117),Z2698⟩,⟨⟨Z486,Z3769,Z486,Z486⟩,(R u57 Z1231 57),Z2117,Z2840⟩,⟨⟨(R u6 Z644 6),Z3886,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1517,(R u46 Z2339 46),(R u57 Z3117 57)⟩,⟨⟨Z868,Z3975,Z868,Z868⟩,Z1742,(R (R Z2562 u52 52) u58 58),Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3403,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z892 u90 90),Z3980,(R Z892 u90 90),(R Z892 u90 90)⟩,Z1748,Z2568⟩,⟨⟨(R u7 Z296 7),Z3613,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u117 Z1043 117),Z4079,(R u117 Z1043 117),(R u117 Z1043 117)⟩,(R u6 Z1912 6),(R u117 Z2732 117)⟩,⟨⟨Z500,Z3780,Z500,Z500⟩,(R u121 Z1258 121),Z2158,(R u117 Z2846 117)⟩,⟨⟨(R u70 Z661 70),Z3899,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 (R u31 Z1535 31) 32),(R u48 (R u46 Z2345 46) 48),(R u46 Z3166 46)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3439,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z924,Z4002,Z924,Z924⟩,Z1783,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3644,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1095 70),Z4111,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u7 Z1965 7),Z2767⟩,⟨⟨Z527,Z3824,Z527,Z527⟩,Z1350,Z2201,Z2889⟩,⟨⟨(R u71 Z714 71),Z3919,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u31 Z1560 31),Z2395,Z3245⟩⟩,⟨⟨⟨Z141,Z3508,Z141,Z141⟩,⟨Z963,Z4022,Z963,Z963⟩,(R (R Z1824 u44 44) u52 52),(R Z2644 u123 123)⟩,⟨⟨(R u65 Z402 65),Z3699,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1146 71),Z4131,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u71 Z2002 71),Z2790⟩,⟨⟨Z574,Z3858,Z574,Z574⟩,(R (R Z1427 u90 90) u96 96),Z2264,(R u57 Z2924 57)⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3940,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R u65 Z1673 65),(R Z2433 u112 112),Z3319⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3566,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z992,Z4044,Z992,Z992⟩,Z1849,Z2687⟩,⟨⟨Z454,Z3746,Z454,Z454⟩,⟨Z1196,Z4162,Z1196,Z1196⟩,(R Z2062 u112 112),(R Z2828 u53 53)⟩,⟨⟨Z613,Z3875,Z613,Z613⟩,(R u26 Z1487 26),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3097⟩,⟨⟨(R u65 Z835 65),Z3960,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1718,(R u121 Z2523 121),Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3413,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z898,Z3986,Z898,Z898⟩,Z1754,Z2579⟩,⟨⟨(R u71 Z303 71),Z3617,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1057,Z4084,Z1057,Z1057⟩,(R u46 (R u6 Z1923 6) 46),(R u117 Z2739 117)⟩,⟨⟨Z506,Z3786,Z506,Z506⟩,(R u26 Z1274 26),(R (R Z2167 u105 105) u122 122),Z2857⟩,⟨⟨(R u70 Z673 70),Z3903,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 (R u31 Z1539 31) 32),Z2382,Z3199⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3477,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z929,Z4008,Z929,Z929⟩,Z1794,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3653,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1103 70),Z4116,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u7 Z1974 7),(R Z2776 u53 53)⟩,⟨⟨(R Z549 u44 44),Z3828,(R Z549 u44 44),(R Z549 u44 44)⟩,(R (R Z1370 u95 95) u123 123),(R (R Z2217 u105 105) u123 123),Z2896⟩,⟨⟨(R u71 Z727 71),Z3925,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2408,(R (R Z3262 u95 95) u123 123)⟩⟩,⟨⟨⟨Z164,Z3514,Z164,Z164⟩,⟨(R (R Z976 u28 28) u52 52),Z4028,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1828,Z2675⟩,⟨⟨(R Z417 u105 105),Z3710,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R Z1158 u95 95),Z4137,(R Z1158 u95 95),(R Z1158 u95 95)⟩,Z2011,Z2794⟩,⟨⟨Z578,Z3862,Z578,Z578⟩,Z1460,(R Z2271 u112 112),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z798 1),Z3944,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u65 Z1685 65),(R u48 (R u46 Z2450 46) 48),Z3323⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3572,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1001,Z4063,Z1001,Z1001⟩,(R (R Z1876 u5 5) u53 53),Z2691⟩,⟨⟨(R Z473 u90 90),Z3758,(R Z473 u90 90),(R Z473 u90 90)⟩,⟨(R Z1214 u96 96),Z4166,(R Z1214 u96 96),(R Z1214 u96 96)⟩,(R u57 Z2074 57),(R u117 Z2833 117)⟩,⟨⟨Z622,Z3879,Z622,Z622⟩,(R u32 (R u26 Z1493 26) 32),(R u48 (R u46 Z2330 46) 48),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u26 Z847 26),Z3966,(R u26 Z847 26),(R u26 Z847 26)⟩,Z1725,(R u121 (R u117 Z2531 117) 121),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3424,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z903,Z3992,Z903,Z903⟩,Z1768,(R Z2589 u122 122)⟩,⟨⟨(R u71 Z311 71),Z3621,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1073 6),Z4089,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u70 Z1938 70),(R (R u117 Z2748 117) u125 125)⟩,⟨⟨Z513,Z3792,Z513,Z513⟩,(R (R (R u26 Z1292 26) u28 28) u58 58),Z2181,Z2869⟩,⟨⟨(R u7 Z691 7),Z3909,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 (R u31 Z1544 31) 32),(R u48 Z2386 48),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3489,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z937,Z4012,Z937,Z937⟩,Z1798,Z2626⟩,⟨⟨(R u1 Z377 1),Z3660,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u31 (R u7 Z1118 7) 31),Z4121,(R u31 (R u7 Z1118 7) 31),(R u31 (R u7 Z1118 7) 31)⟩,Z1979,(R u117 Z2781 117)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3832,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R (R Z1374 u95 95) u123 123),(R (R Z2222 u105 105) u123 123),Z2903⟩,⟨⟨(R u32 Z745 32),Z3931,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u1 Z1649 1),Z2422,Z3295⟩⟩,⟨⟨⟨Z190,Z3521,Z190,Z190⟩,⟨Z980,Z4033,Z980,Z980⟩,Z1836,Z2679⟩,⟨⟨(R u26 Z427 26),Z3716,(R u26 Z427 26),(R u26 Z427 26)⟩,⟨(R u32 Z1172 32),Z4149,(R u32 Z1172 32),(R u32 Z1172 32)⟩,Z2023,Z2806⟩,⟨⟨Z599,Z3866,Z599,Z599⟩,(R (R Z1477 u95 95) u125 125),Z2276,Z3052⟩,⟨⟨Z814,Z3950,Z814,Z814⟩,Z1699,(R u57 Z2496 57),Z3331⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3578,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1005,Z4068,Z1005,Z1005⟩,(R u117 Z1884 117),Z2695⟩,⟨⟨Z480,Z3762,Z480,Z480⟩,(R u57 (R u26 Z1225 26) 57),(R u57 Z2081 57),Z2837⟩,⟨⟨Z633,Z3883,Z633,Z633⟩,(R u26 Z1499 26),(R u46 Z2335 46),(R u57 Z3106 57)⟩,⟨⟨Z858,Z3972,Z858,Z858⟩,Z1733,Z2548,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3433,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z913,Z3996,Z913,Z913⟩,Z1775,Z2594⟩,⟨⟨Z315,Z3633,Z315,Z315⟩,⟨(R u70 Z1086 70),Z4106,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u70 Z1950 70),Z2753⟩,⟨⟨Z522,Z3817,Z522,Z522⟩,Z1322,(R (R Z2193 u44 44) u59 59),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u31 (R u7 Z700 7) 31),Z3915,(R u31 (R u7 Z700 7) 31),(R u31 (R u7 Z700 7) 31)⟩,(R u31 Z1549 31),(R u48 Z2390 48),(R u31 Z3226 31)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3498,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z947,Z4017,Z947,Z947⟩,Z1812,Z2639⟩,⟨⟨(R u1 Z386 1),Z3683,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1129 7),Z4126,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u71 Z1994 71),(R u117 Z2785 117)⟩,⟨⟨Z563,Z3839,Z563,Z563⟩,Z1421,Z2257,Z2909⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3935,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R u1 Z1656 1),(R Z2429 u112 112),(R (R Z3315 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3547,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z986,Z4038,Z986,Z986⟩,Z1841,Z2683⟩,⟨⟨(R u26 Z440 26),Z3722,(R u26 Z440 26),(R u26 Z440 26)⟩,⟨(R u32 Z1181 32),Z4154,(R u32 Z1181 32),(R u32 Z1181 32)⟩,Z2043,Z2814⟩,⟨⟨Z607,Z3871,Z607,Z607⟩,Z1481,(R u46 Z2283 46),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u65 Z828 65),Z3956,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1707,(R Z2511 u53 53),Z3339⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3593,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u117 Z1034 117),Z4074,(R u117 Z1034 117),(R u117 Z1034 117)⟩,(R u117 Z1892 117),Z2699⟩,⟨⟨Z487,Z3773,Z487,Z487⟩,(R u57 Z1232 57),(R u46 Z2124 46),Z2841⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3895,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,(R (R Z1528 u90 90) u96 96),(R u48 (R u46 Z2340 46) 48),(R u57 Z3118 57)⟩,⟨⟨Z872,Z3976,Z872,Z872⟩,Z1743,(R (R Z2563 u52 52) u58 58),Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3405,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z895 u90 90),Z3981,(R Z895 u90 90),(R Z895 u90 90)⟩,Z1749,Z2570⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3614,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u117 Z1045 117),Z4080,(R u117 Z1045 117),(R u117 Z1045 117)⟩,(R u6 Z1915 6),(R u117 Z2733 117)⟩,⟨⟨Z501,Z3782,Z501,Z501⟩,(R u121 Z1260 121),(R (R (R Z2164 u105 105) u110 110) u122 122),(R u117 Z2847 117)⟩,⟨⟨(R u70 Z664 70),Z3900,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 (R u31 Z1536 31) 32),(R u46 Z2346 46),(R u46 Z3168 46)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3441,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z925,Z4003,Z925,Z925⟩,Z1784,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3645,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1097 70),Z4112,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u7 Z1967 7),Z2768⟩,⟨⟨Z529,Z3825,Z529,Z529⟩,Z1351,Z2203,Z2890⟩,⟨⟨(R u71 Z717 71),Z3920,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 (R u31 Z1589 31) 32),Z2396,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨Z161,Z3509,Z161,Z161⟩,⟨(R Z972 u28 28),Z4023,(R Z972 u28 28),(R Z972 u28 28)⟩,(R (R Z1825 u44 44) u52 52),(R Z2645 u123 123)⟩,⟨⟨(R u65 Z405 65),Z3706,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1148 71),Z4133,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u71 Z2003 71),Z2791⟩,⟨⟨Z575,Z3859,Z575,Z575⟩,Z1428,Z2265,(R u57 Z2925 57)⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3941,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R u65 Z1676 65),(R u48 (R u46 Z2437 46) 48),Z3320⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3568,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z998,Z4045,Z998,Z998⟩,Z1850,Z2688⟩,⟨⟨Z460,Z3749,Z460,Z460⟩,⟨Z1202,Z4163,Z1202,Z1202⟩,(R u57 Z2067 57),(R Z2829 u53 53)⟩,⟨⟨Z616,Z3876,Z616,Z616⟩,(R u26 Z1488 26),(R (R Z2326 u110 110) u125 125),Z3098⟩,⟨⟨(R u65 Z837 65),Z3961,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1721,(R u121 (R u117 Z2525 117) 121),Z3355⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3415,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z899,Z3987,Z899,Z899⟩,Z1758,Z2583⟩,⟨⟨(R u71 Z308 71),Z3618,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1063 6),Z4086,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u6 Z1924 6),(R u117 Z2742 117)⟩,⟨⟨Z507,Z3787,Z507,Z507⟩,(R u26 Z1277 26),(R (R (R Z2168 u105 105) u110 110) u122 122),Z2859⟩,⟨⟨(R u70 Z676 70),Z3904,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 (R u31 Z1540 31) 32),(R u48 Z2383 48),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3479,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z931,Z4009,Z931,Z931⟩,Z1795,Z2621⟩,⟨⟨Z368,Z3654,Z368,Z368⟩,⟨Z1105,Z4117,Z1105,Z1105⟩,(R u7 Z1976 7),(R Z2777 u53 53)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3829,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R (R Z1371 u95 95) u123 123),(R (R Z2219 u105 105) u123 123),Z2899⟩,⟨⟨(R u71 Z730 71),Z3926,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1640,Z2419,(R (R (R Z3263 u95 95) u123 123) u125 125)⟩⟩,⟨⟨⟨Z187,Z3515,Z187,Z187⟩,⟨(R (R Z977 u28 28) u52 52),Z4029,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1829,Z2676⟩,⟨⟨Z421,Z3712,Z421,Z421⟩,⟨Z1163,Z4138,Z1163,Z1163⟩,(R u48 Z2016 48),Z2796⟩,⟨⟨Z579,Z3863,Z579,Z579⟩,Z1462,(R Z2272 u112 112),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u1 Z800 1),Z3945,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1687 u105 105),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3325⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3574,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1002,Z4065,Z1002,Z1002⟩,Z1879,Z2692⟩,⟨⟨Z474,Z3759,Z474,Z474⟩,⟨Z1216,Z4167,Z1216,Z1216⟩,(R u57 Z2076 57),(R u117 Z2834 117)⟩,⟨⟨Z625,Z3880,Z625,Z625⟩,(R u32 (R u26 Z1494 26) 32),(R u48 (R u46 Z2331 46) 48),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z849,Z3967,Z849,Z849⟩,Z1727,(R u121 (R u117 Z2532 117) 121),Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3425,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z905,Z3993,Z905,Z905⟩,Z1769,(R Z2591 u122 122)⟩,⟨⟨(R u71 Z312 71),Z3623,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1074 6),Z4102,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u70 Z1941 70),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨Z516,Z3810,Z516,Z516⟩,(R (R (R u26 Z1293 26) u28 28) u58 58),Z2185,Z2875⟩,⟨⟨(R u31 (R u7 Z694 7) 31),Z3910,(R u31 (R u7 Z694 7) 31),(R u31 (R u7 Z694 7) 31)⟩,(R u31 Z1545 31),(R u48 Z2387 48),(R (R Z3210 u110 110) u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3491,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z939,Z4013,Z939,Z939⟩,Z1799,Z2627⟩,⟨⟨(R u1 Z379 1),Z3661,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1120 7),Z4122,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u71 Z1988 71),(R u117 Z2782 117)⟩,⟨⟨Z556,Z3833,Z556,Z556⟩,Z1409,Z2251,Z2906⟩,⟨⟨(R u48 Z746 48),Z3932,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u1 Z1650 1),Z2424,Z3301⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3524,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z981,Z4034,Z981,Z981⟩,Z1837,Z2680⟩,⟨⟨(R u26 Z431 26),Z3718,(R u26 Z431 26),(R u26 Z431 26)⟩,⟨(R u32 Z1174 32),Z4150,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u48 Z2025 48),Z2811⟩,⟨⟨(R Z601 u5 5),Z3867,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1478 u95 95) u125 125),(R u46 Z2277 46),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z821 65),Z3951,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1701,(R u57 Z2497 57),Z3333⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3579,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4070,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u117 Z1886 117),Z2696⟩,⟨⟨Z481,Z3763,Z481,Z481⟩,(R u57 (R u26 Z1226 26) 57),(R u57 Z2083 57),Z2838⟩,⟨⟨(R u6 Z638 6),Z3884,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u26 Z1500 26),(R u46 Z2336 46),(R u57 Z3111 57)⟩,⟨⟨(R u26 Z860 26),Z3973,(R u26 Z860 26),(R u26 Z860 26)⟩,Z1736,Z2551,Z3380⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3434,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z916,Z3997,Z916,Z916⟩,Z1777,Z2606⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3635,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1089 70),Z4107,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1952 u110 110),Z2764⟩,⟨⟨Z524,Z3818,Z524,Z524⟩,(R u31 Z1334 31),(R (R Z2194 u44 44) u59 59),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u31 (R u7 Z703 7) 31),Z3916,(R u31 (R u7 Z703 7) 31),(R u31 (R u7 Z703 7) 31)⟩,(R u31 Z1550 31),(R u48 Z2392 48),(R u31 Z3227 31)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3500,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z950,Z4018,Z950,Z950⟩,(R (R Z1820 u44 44) u52 52),(R Z2641 u123 123)⟩,⟨⟨Z391,Z3689,Z391,Z391⟩,⟨(R u31 (R u7 Z1130 7) 31),Z4128,(R u31 (R u7 Z1130 7) 31),(R u31 (R u7 Z1130 7) 31)⟩,(R u71 Z1997 71),(R u117 Z2786 117)⟩,⟨⟨Z568,Z3840,Z568,Z568⟩,(R (R Z1422 u90 90) u96 96),Z2258,Z2910⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3936,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R u1 Z1659 1),(R Z2430 u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3550,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z987,Z4039,Z987,Z987⟩,Z1846,Z2684⟩,⟨⟨Z443,Z3724,Z443,Z443⟩,⟨Z1186,Z4155,Z1186,Z1186⟩,Z2049,Z2815⟩,⟨⟨Z609,Z3872,Z609,Z609⟩,(R u32 (R u26 Z1482 26) 32),Z2302,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u65 Z830 65),Z3957,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1710,(R u121 Z2516 121),Z3341⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3609,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u117 Z1037 117),Z4075,(R u117 Z1037 117),(R u117 Z1037 117)⟩,(R u117 Z1895 117),(R u117 Z2727 117)⟩,⟨⟨Z490,Z3775,Z490,Z490⟩,(R u57 Z1234 57),Z2126,(R u117 Z2843 117)⟩,⟨⟨(R u6 Z650 6),Z3896,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1529 u90 90) u96 96),(R u48 (R u46 Z2341 46) 48),(R u57 Z3124 57)⟩,⟨⟨Z875,Z3977,Z875,Z875⟩,Z1744,(R (R Z2565 u52 52) u58 58),Z3386⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314263 ok2314263)
