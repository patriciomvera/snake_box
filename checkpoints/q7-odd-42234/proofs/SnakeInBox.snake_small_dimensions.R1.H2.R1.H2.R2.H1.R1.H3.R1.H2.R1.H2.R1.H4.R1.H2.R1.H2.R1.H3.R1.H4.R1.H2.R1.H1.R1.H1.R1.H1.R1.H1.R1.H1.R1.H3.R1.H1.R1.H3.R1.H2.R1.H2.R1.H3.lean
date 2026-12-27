import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2476683 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 1089553) (lf 548869) (lf 548869)) (lf 1417261) (lf 16040845519) (lf 7449976881)) (node (node (lf 927837191354318982) (lf 14630469649) (lf 927837191354318982) (lf 927837191354318982)) (lf 101167217803412) (lf 9224371956933029675210) (lf 210015244632126)) (node (node (lf 7969822186296669536392) (lf 126458467762266) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115691405487) (lf 140202833862875) (lf 3326223)) (node (lf 106113677910169) (lf 14027382981) (lf 131407277777095) (lf 3359063))) (node (node (node (lf 565253) (lf 15033475168) (lf 565253) (lf 565253)) (lf 15906250925) (lf 1744981) (lf 16712130791)) (node (node (lf 945840594210685075) (lf 116558433779736) (lf 945840594210685075) (lf 945840594210685075)) (lf 136902151184537) (lf 68725987057749) (lf 9445881521099734106302)) (node (lf 4093878299) (lf 1441187619047702560) (lf 1585320401457348640) (lf 3277089)) (node (lf 1351717) (lf 6107553867) (lf 15638257833) (lf 3490145))) (node (node (node (lf 9740061023700435124228) (lf 1474567) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 11879702695) (lf 6375923735) (lf 1153058410315055288)) (node (node (lf 7822230220957885309060) (lf 139649252048936) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1548349) (lf 123709890928845) (lf 1157564759124410560)) (node (lf 8117414157133615939732) (lf 1597507) (lf 8302034753247350751392) (lf 3424567)) (node (lf 6912598055) (lf 6241755205) (lf 892973) (lf 3408241))) (node (node (node (lf 253969) (lf 16912449543) (lf 253969) (lf 253969)) (lf 4362477613) (lf 16711884953) (lf 141304224768237)) (node (node (lf 1261025489527685128) (lf 16912957564) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 139101174472885) (lf 69825498701915) (lf 3547567)) (node (lf 12819095703) (lf 1614019) (lf 15906709669) (lf 3260741)) (node (lf 101716168335497) (lf 5436465223) (lf 8523735119) (lf 3416479)))) (node (node (node (node (lf 1597573) (lf 11275378728) (lf 1597573) (lf 1597573)) (lf 4094042157) (lf 6510223437) (lf 1657385143260479536)) (node (node (lf 401425) (lf 15435874321) (lf 401425) (lf 401425)) (lf 516119) (lf 9224362949183415074970) (lf 141304358985951)) (node (node (lf 155033153011739) (lf 126458870415456) (lf 155033153011739) (lf 155033153011739)) (lf 140200686117023) (lf 140202699612367) (lf 3277077)) (node (lf 123705863938201) (lf 15638077637) (lf 8781695141208057757862) (lf 3490135))) (node (node (node (lf 1613957) (lf 16644087928) (lf 1613957) (lf 1613957)) (lf 8707709976289488486564) (lf 1531274456545656852) (lf 25233924200)) (node (node (lf 99516071190675) (lf 136349643374616) (lf 99516071190675) (lf 99516071190675)) (lf 1116994424494424216) (lf 68725718556749) (lf 9408965512754617893054)) (node (lf 4093878293) (lf 141300197744829) (lf 141302345490653) (lf 3375401)) (node (lf 99517413499043) (lf 120410282221763) (lf 2040041) (lf 3408231))) (node (node (node (lf 368657) (lf 12885426183) (lf 368657) (lf 368657)) (lf 12819226795) (lf 22951804950) (lf 16980599003)) (node (node (lf 204823) (lf 14631207002) (lf 204823) (lf 204823)) (lf 1423205656064000028) (lf 139103322218653) (lf 3162371)) (node (lf 6375612447) (lf 13356277955) (lf 9445746396616225063072) (lf 3178813)) (node (lf 127005338443943) (lf 13758980293) (lf 8389500973) (lf 3252619))) (node (node (node (lf 647199) (lf 10200743953) (lf 647199) (lf 647199)) (lf 106114751783081) (lf 1558297154291458122) (lf 141304224653533)) (node (node (lf 119309428007063) (lf 123158187999296) (lf 119309428007063) (lf 119309428007063)) (lf 139100905971869) (lf 6510338079) (lf 3227913)) (node (lf 1318945) (lf 1679557) (lf 129757943185572) (lf 3342663)) (node (lf 8560081976655523119240) (lf 6375989319) (lf 7449927727) (lf 3539325)))) (node (node (node (node (lf 1335443) (lf 1523845) (lf 1335443) (lf 1335443)) (lf 7315365933) (lf 15101206733) (lf 2056439)) (node (node (lf 1450129) (lf 16912449553) (lf 1450129) (lf 1450129)) (lf 106115288703145) (lf 68725987057755) (lf 141304358953151)) (node (node (lf 120409073885339) (lf 136354877866086) (lf 120409073885339) (lf 120409073885339)) (lf 1144019871287689390) (lf 1144036915530023070) (lf 3424537)) (node (lf 8264866511433774596240) (lf 1044953874766020804) (lf 1908841) (lf 3440987))) (node (node (node (lf 319495) (lf 17046741118) (lf 319495) (lf 319495)) (lf 4228259887) (lf 121510330785941) (lf 25233924200)) (node (node (lf 117110136283283) (lf 12483625000) (lf 117110136283283) (lf 117110136283283)) (lf 103916399583387) (lf 123709890977997) (lf 141304358969569)) (node (lf 12684861595) (lf 141300197728441) (lf 141302345490641) (lf 3195179)) (node (lf 11611218085) (lf 1679437) (lf 199018987487306) (lf 3539303))) (node (node (node (lf 1417361) (lf 14630469639) (lf 1417361) (lf 1417361)) (lf 16040583343) (lf 136904298930389) (lf 16846119099)) (node (node (lf 86871620378758) (lf 16912908412) (lf 86871620378758) (lf 86871620378758)) (lf 139101174472891) (lf 8265136760400524181660) (lf 3227907)) (node (lf 6375596055) (lf 13624729795) (lf 15504007363) (lf 3375425)) (node (lf 1035923583082487942) (lf 14832771277) (lf 1957999) (lf 3449251))) (node (node (node (lf 1433745) (lf 1474577) (lf 1433745) (lf 1433745)) (lf 864788446912512144) (lf 138003676373211) (lf 1153060609606910172)) (node (node (lf 101715094446217) (lf 139650862661696) (lf 101715094446217) (lf 101715094446217)) (lf 1564735) (lf 8523604059) (lf 3260685)) (node (lf 35736342732825) (lf 6912794691) (lf 1892455) (lf 3178833)) (node (lf 1400875) (lf 14027448519) (lf 69826438291503) (lf 3441023)))) (node (node (node (node (lf 1089541) (lf 14228168788) (lf 1089541) (lf 1089541)) (lf 12684992683) (lf 14295916691) (lf 2056403)) (node (node (lf 14161191059) (lf 92369177608216) (lf 14161191059) (lf 14161191059)) (lf 136901614280873) (lf 51133398294557) (lf 140204578824383)) (node (node (lf 837756402579759250) (lf 139654620758136) (lf 837756402579759250) (lf 837756402579759250)) (lf 1581121) (lf 53332689952801) (lf 3244315)) (node (lf 11208532131) (lf 1044953874766020744) (lf 8121032745) (lf 3375457))) (node (node (node (lf 1368199) (lf 10200743943) (lf 1368199) (lf 1368199)) (lf 4228243495) (lf 990910679573217428) (lf 141303956185273)) (node (node (lf 117110136348821) (lf 123156577386536) (lf 117110136348821) (lf 117110136348821)) (lf 1126004373065261210) (lf 139103053766869) (lf 141304224751809)) (node (lf 14832378013) (lf 9445602264933595545760) (lf 141302345474257) (lf 3457325)) (node (lf 1368103) (lf 7315497035) (lf 199018987208746) (lf 3441003))) (node (node (node (lf 1417373) (lf 15435874311) (lf 1417373) (lf 1417373)) (lf 3288719401) (lf 136903762026649) (lf 208915598770236)) (node (node (lf 13745439023113) (lf 14631256154) (lf 13745439023113) (lf 13745439023113)) (lf 139100906021037) (lf 9298167940976408625308) (lf 3416479)) (node (lf 14966595743) (lf 8338874188302428700867) (lf 15906660549) (lf 3506497)) (node (lf 10920940892388331929636) (lf 15906611405) (lf 909359) (lf 3187075))) (node (node (node (lf 1695879) (lf 12885426193) (lf 1695879) (lf 1695879)) (lf 101716973625493) (lf 121510733373595) (lf 1153060608667254972)) (node (node (lf 119309428072601) (lf 136353669906516) (lf 119309428072601) (lf 119309428072601)) (lf 69823350956079) (lf 8523604047) (lf 3211535)) (node (lf 87045020344130017658339344) (lf 15503777987) (lf 1612345848116068390) (lf 3391829)) (node (lf 102815948431523) (lf 14966972619) (lf 139654017630382) (lf 1105925))))) (node (node (node (node (node (lf 141841429217284) (lf 1187973) (lf 141841429217284) (lf 141841429217284)) (lf 3288703019) (lf 8781650092566125297862) (lf 7449747505)) (node (node (lf 1187857) (lf 14630920282) (lf 1187857) (lf 1187857)) (lf 103366241058964) (lf 8191345281055680184474) (lf 210015244501054)) (node (node (lf 7969822190145161576584) (lf 136354072559706) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115691405471) (lf 123710025195679) (lf 3178773)) (node (lf 123705863954585) (lf 14564253893) (lf 131407143526599) (lf 3408215))) (node (node (node (lf 1122437) (lf 15435874309) (lf 1122437) (lf 1122437)) (lf 12684992677) (lf 186923151433796) (lf 17114783975)) (node (node (lf 1220629) (lf 119856968712216) (lf 1220629) (lf 1220629)) (lf 136901614182553) (lf 53332555767837) (lf 9445881521099733975230)) (node (lf 2214830101) (lf 1441187619047604256) (lf 1585320401457250336) (lf 3195173)) (node (lf 160531650748420) (lf 6107521091) (lf 16712016103) (lf 3514795))) (node (node (node (lf 11342651529) (lf 1474695) (lf 11342651529) (lf 11342651529)) (lf 12819243183) (lf 22952001606) (lf 1121531562716496056)) (node (node (lf 1237015) (lf 1523892) (lf 1237015) (lf 1237015)) (lf 68723839311917) (lf 139103322218709) (lf 1157564759124213952)) (node (lf 1302559) (lf 4765294659) (lf 9445746397716005191840) (lf 3473719)) (node (lf 10847144907794660253702) (lf 7315497029) (lf 8389501005) (lf 3441009))) (node (node (node (lf 385041) (lf 16912539772) (lf 385041) (lf 385041)) (lf 4362477609) (lf 1117015867454554264) (lf 141304224768221)) (node (node (lf 1261025489527668744) (lf 17047175294) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 139101174472877) (lf 53332690034719) (lf 3383707)) (node (lf 14966579351) (lf 13758931139) (lf 15637979301) (lf 3342661)) (node (lf 101716168319113) (lf 6376005711) (lf 8523735087) (lf 3441021)))) (node (node (node (node (lf 1204359) (lf 1474565) (lf 1204359) (lf 1204359)) (lf 7315267629) (lf 12396644407632502292496) (lf 1657385143260282928)) (node (node (lf 663569) (lf 15436226662) (lf 663569) (lf 663569)) (lf 319511) (lf 9224371956382669815962) (lf 141304358985919)) (node (node (lf 120407194837147) (lf 136354475212896) (lf 120407194837147) (lf 120407194837147)) (lf 140200551866543) (lf 140202699612319) (lf 3326229)) (node (lf 123708011454621) (lf 15638143173) (lf 9076843046387410583718) (lf 3539287))) (node (node (node (lf 1105927) (lf 16912449541) (lf 1105927) (lf 1105927)) (lf 1433647) (lf 1531274456545656852) (lf 25233924200)) (node (node (lf 117108257235091) (lf 138548666662936) (lf 117108257235091) (lf 117108257235091)) (lf 1116998273120665752) (lf 68725718556701) (lf 141304359002361)) (node (lf 6241624093) (lf 106115691389089) (lf 123710025212065) (lf 3424553)) (node (lf 11611185315) (lf 120410416439491) (lf 16712016041) (lf 3424615))) (node (node (node (lf 630801) (lf 12886007872) (lf 630801) (lf 630801)) (lf 16040452267) (lf 188022797156374) (lf 16980598971)) (node (node (lf 253975) (lf 15033860192) (lf 253975) (lf 253975)) (lf 106115557187765) (lf 139103053717709) (lf 3187075)) (node (lf 4228112411) (lf 13624713411) (lf 1892579) (lf 3195197)) (node (lf 127005338427555) (lf 14832738507) (lf 16980484301) (lf 3375481))) (node (node (node (lf 647215) (lf 10201735192) (lf 647215) (lf 647215)) (lf 106114751766697) (lf 1558297154291458074) (lf 141304224653501)) (node (node (lf 88520954912905) (lf 126456722931776) (lf 88520954912905) (lf 88520954912905)) (lf 7084401006900703232156) (lf 69825498701903) (lf 3178765)) (node (lf 35736342749209) (lf 1745093) (lf 127558517031076) (lf 3162443)) (node (lf 8560118005452542083208) (lf 7449731143) (lf 8523735119) (lf 3359103)))) (node (node (node (node (lf 1597587) (lf 12885426181) (lf 1597587) (lf 1597587)) (lf 90673421238059478307651620) (lf 1008921229322190992) (lf 2023651)) (node (node (lf 1712273) (lf 16912621692) (lf 1712273) (lf 1712273)) (lf 106115288703129) (lf 53332555816989) (lf 141304358887647)) (node (node (lf 102815008776339) (lf 138553901154406) (lf 102815008776339) (lf 102815008776339)) (lf 1144019871287689374) (lf 1843297) (lf 3490073)) (node (lf 8265006124671624773776) (lf 972891882010476680) (lf 8121032807) (lf 3277149))) (node (node (node (lf 581639) (lf 1187847) (lf 581639) (lf 581639)) (lf 7449485359) (lf 121510599237781) (lf 141303956300009)) (node (node (lf 99516339658901) (lf 105564391079976) (lf 99516339658901) (lf 99516339658901)) (lf 105015911211163) (lf 139103322218715) (lf 141304358969537)) (node (lf 14832345243) (lf 141300197728417) (lf 123710025113761) (lf 3244331)) (node (lf 12148088997) (lf 5436448843) (lf 199018987487274) (lf 3211625))) (node (node (node (lf 1679505) (lf 14630838362) (lf 1679505) (lf 1679505)) (lf 8781505959783715651750) (lf 123709622493337) (lf 2072701)) (node (node (lf 86871553228934) (lf 17047126142) (lf 86871553228934) (lf 86871553228934)) (lf 103916399665325) (lf 9298167940976811344028) (lf 3260675)) (node (lf 6375858207) (lf 14161600707) (lf 15504007331) (lf 3408193)) (node (lf 1035923583015338118) (lf 15906513101) (lf 909415) (lf 3473785))) (node (node (node (lf 1695889) (lf 1474705) (lf 1695889) (lf 1695889)) (lf 864788446778294416) (lf 122610379350171) (lf 1153060609606910140)) (node (node (lf 119307280490633) (lf 119860995244116) (lf 119307280490633) (lf 119307280490633)) (lf 4362592303) (lf 6376087583) (lf 3293453)) (node (lf 53328528777241) (lf 6912860231) (lf 57731273252903) (lf 3211601)) (node (lf 3154485291) (lf 14966989007) (lf 140203773452495) (lf 3473791)))) (node (node (node (node (lf 73733) (lf 14630469637) (lf 73733) (lf 73733)) (lf 15906218155) (lf 14698569923) (lf 1859795)) (node (node (lf 10403111059) (lf 12080840728) (lf 10403111059) (lf 10403111059)) (lf 136901614280857) (lf 68725718605901) (lf 140204310257855)) (node (node (lf 981871590655615122) (lf 139654889193596) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738356260913) (lf 53332555735073) (lf 3277083)) (node (lf 11476967587) (lf 1044953874766004360) (lf 1621361843598311464) (lf 3408225))) (node (node (node (lf 1630343) (lf 10201653272) (lf 1630343) (lf 1630343)) (lf 7449468967) (lf 972894631594852500) (lf 141303956054201)) (node (node (lf 6641530511650192507012) (lf 126455112319016) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 9224227824150619963546) (lf 121510733455517) (lf 141304224555201)) (node (lf 12684861589) (lf 9445602264933595480224) (lf 141302345474209) (lf 3211569)) (node (lf 3154452519) (lf 5436448837) (lf 1941613) (lf 3457387))) (node (node (node (lf 1679517) (lf 15436144742) (lf 1679517) (lf 1679517)) (lf 4362477615) (lf 16711950553) (lf 208915598639164)) (node (node (lf 10330320810210796666888) (lf 15033909344) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 139100906021021) (lf 1826911) (lf 3449251)) (node (lf 10671579287) (lf 1613893) (lf 15906660517) (lf 3522881)) (node (lf 10920940892388331929608) (lf 8707854109071898132676) (lf 8523735143) (lf 3219847))) (node (node (node (lf 1433759) (lf 12886089792) (lf 1433759) (lf 1433759)) (lf 103915996881045) (lf 122610245066955) (lf 2089087)) (node (node (lf 6789122479188201341064) (lf 138552693194836) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 69823350956063) (lf 8523603999) (lf 3244303)) (node (lf 87046200935750735069642768) (lf 15503843527) (lf 13208364209916567142438) (lf 3424597)) (node (lf 102816082649251) (lf 16040714443) (lf 131407076245678) (lf 1089543))))) (node (node (node (node (node (lf 1204357) (lf 10200743941) (lf 1204357) (lf 1204357)) (lf 4094009387) (lf 1712209) (lf 7315529777)) (node (node (lf 139273) (lf 15033171985) (lf 139273) (lf 139273)) (lf 846777897163456660) (lf 9224371956933029675162) (lf 1720444884026638398)) (node (node (lf 7969822190145161560200) (lf 138553095848026) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 140200686117051) (lf 140202833862863) (lf 3195157)) (node (lf 123708011454623) (lf 15637995717) (lf 9076870068535266394310) (lf 3424599))) (node (node (node (lf 1220741) (lf 15436128358) (lf 1220741) (lf 1220741)) (lf 15906218149) (lf 186923151433748) (lf 139654621749478)) (node (node (lf 46731190542357) (lf 123155503644696) (lf 46731190542357) (lf 46731190542357)) (lf 864792845361676440) (lf 68725987057741) (lf 9445881521099197104318)) (node (lf 4093911069) (lf 1441187618913386528) (lf 1585320401323032608) (lf 3227943)) (node (lf 99517145063587) (lf 12175256455500821782594) (lf 136904835915945) (lf 3539297))) (node (node (node (lf 6198790635083801870468) (lf 1523719) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 16040468655) (lf 188022797156374) (lf 1153058409375531192)) (node (node (lf 2080579607) (lf 12886376512) (lf 2080579607) (lf 2080579607)) (lf 68723839311901) (lf 123709890928797) (lf 1157564758855778496)) (node (lf 2214846487) (lf 5033730115) (lf 9445746397716005126304) (lf 3506487)) (node (lf 96218610196643) (lf 7315628109) (lf 8389500973) (lf 3457393))) (node (node (node (lf 647185) (lf 17046683655) (lf 647185) (lf 647185)) (lf 91880723694654925561987088) (lf 1794139) (lf 139105067180253)) (node (node (lf 119307280507029) (lf 116561118134336) (lf 119307280507029) (lf 119307280507029)) (lf 139101174472861) (lf 6510338127) (lf 3178761)) (node (lf 14966841503) (lf 14295802051) (lf 15906414757) (lf 3162439)) (node (lf 128105521160357) (lf 7449747535) (lf 8523735143) (lf 3473789)))) (node (node (node (node (lf 1335431) (lf 1474693) (lf 1335431) (lf 1335431)) (lf 4094009381) (lf 14027448525) (lf 1657385142991847472)) (node (node (lf 1187977) (lf 16643981329) (lf 1187977) (lf 1187977)) (lf 4228177943) (lf 1810525) (lf 141304358953199)) (node (node (lf 102814874558611) (lf 138553498501216) (lf 102814874558611) (lf 102814874558611)) (lf 140200551866527) (lf 1008928926708908190) (lf 3375385)) (node (lf 123708011454617) (lf 14564237449) (lf 9076870068535266164902) (lf 3359067))) (node (node (node (lf 73735) (lf 16912523388) (lf 73735) (lf 73735)) (lf 3288719403) (lf 119311307530389) (lf 3080313)) (node (node (lf 99516339626131) (lf 139648178307096) (lf 99516339626131) (lf 99516339626131)) (lf 105016045559979) (lf 105180088500219139439820828) (lf 141304359002337)) (node (lf 10805813403) (lf 141300197744825) (lf 141302345490649) (lf 3457321)) (node (lf 12148056227) (lf 113263389532354) (lf 1908905) (lf 3457383))) (node (node (node (lf 9887797121271134814212) (lf 14227767303) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12819226791) (lf 188022797156374) (lf 17114816731)) (node (node (lf 87421443301523) (lf 15436513382) (lf 87421443301523) (lf 87421443301523)) (lf 106115557187757) (lf 139103053717661) (lf 3195139)) (node (lf 6375596059) (lf 14161584323) (lf 1859779) (lf 3277117)) (node (lf 783718705347707014) (lf 15906480331) (lf 16980484269) (lf 3408249))) (node (node (node (lf 9961593105864873607174) (lf 11274616849) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 797232803100295312) (lf 1558296054712582170) (lf 141304224522429)) (node (node (lf 101715631349909) (lf 136352327729216) (lf 101715631349909) (lf 101715631349909)) (lf 9298023808194401632412) (lf 69825498701855) (lf 3195149)) (node (lf 53328528793625) (lf 14295867589) (lf 129757540286628) (lf 3244363)) (node (lf 8560118009301034123400) (lf 7449862223) (lf 8523735087) (lf 3383707)))) (node (node (node (node (lf 1597603) (lf 12885991488) (lf 1597603) (lf 1597603)) (lf 11879686315) (lf 14698586323) (lf 2023635)) (node (node (lf 10134659219) (lf 17046683665) (lf 10134659219) (lf 10134659219)) (lf 136902151184565) (lf 51133398294605) (lf 141304358887615)) (node (node (lf 120409073901723) (lf 139653412798566) (lf 120409073901723) (lf 120409073901723)) (lf 1144019871287591070) (lf 53332690051153) (lf 3522841)) (node (lf 8265006124671624741008) (lf 1044949476048404616) (lf 7047274537) (lf 3318163))) (node (node (node (lf 1122439) (lf 1105937) (lf 1122439) (lf 1122439)) (lf 3154468903) (lf 121510330671253) (lf 141303956299961)) (node (node (lf 117108525703317) (lf 116559507521576) (lf 117108525703317) (lf 117108525703317)) (lf 855787295844155546) (lf 123709890977949) (lf 141304358772929)) (node (lf 10805813397) (lf 7121298999747529801888) (lf 141302345490593) (lf 3309867)) (node (lf 12148121765) (lf 5167996997) (lf 1630363545496010794) (lf 3359083))) (node (node (node (lf 1286277) (lf 15033171975) (lf 1286277) (lf 1286277)) (lf 1450033) (lf 16711885013) (lf 68726792364093)) (node (node (lf 1253401) (lf 12886425664) (lf 1253401) (lf 1253401)) (lf 103916399665309) (lf 9298167940976811278492) (lf 3326211)) (node (lf 10805829787) (lf 15235342531) (lf 15906709731) (lf 3440961)) (node (lf 1384489) (lf 14832738501) (lf 1040495) (lf 3506553))) (node (node (node (lf 1302663) (lf 1523729) (lf 1302663) (lf 1302663)) (lf 103916265447589) (lf 121510733439179) (lf 1153060609606779068)) (node (node (lf 119309428007061) (lf 123159530176596) (lf 119309428007061) (lf 119309428007061)) (lf 4362592287) (lf 69825364451407) (lf 3326221)) (node (lf 53330676293661) (lf 12027736546106338197510) (lf 1612349146718330950) (lf 3342673)) (node (lf 163830319906859) (lf 16040730831) (lf 140203773452463) (lf 3506559)))) (node (node (node (node (lf 172037) (lf 14630821978) (lf 172037) (lf 172037)) (lf 11879686309) (lf 14698569875) (lf 137455464104146)) (node (node (lf 14161207443) (lf 12483493912) (lf 14161207443) (lf 14161207443)) (lf 106115288604825) (lf 68725718605853) (lf 140203773386943)) (node (lf 1286173) (lf 35738356260897) (lf 1585320401457348688) (lf 3178785)) (node (lf 11476983971) (lf 1663051) (lf 16712016103) (lf 3440993))) (node (node (node (lf 1122313) (lf 11274616839) (lf 1122313) (lf 1122313)) (lf 7449600047) (lf 990909030104334484) (lf 1153058410315186392)) (node (node (lf 7822122132367603810436) (lf 136350717116456) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1126003273486385306) (lf 139103053766861) (lf 141303956119745)) (node (lf 14832345237) (lf 9445602264933327044768) (lf 141302345375905) (lf 3359031)) (node (lf 56628003282983) (lf 6241787981) (lf 1024109) (lf 3285391))) (node (node (node (lf 1679533) (lf 16643981319) (lf 1679533) (lf 1679533)) (lf 35737416605737) (lf 15101272217) (lf 1711436585126035516)) (node (node (lf 1261025489527685140) (lf 15436562534) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 106115557138605) (lf 6510338139) (lf 3482023)) (node (lf 12819095707) (lf 46734412128323) (lf 15235326117) (lf 3547567)) (node (lf 10920940892388331913224) (lf 1695823) (lf 7449927759) (lf 3375485))) (node (node (node (lf 1695903) (lf 14227767313) (lf 1695903) (lf 1695903)) (lf 103366442524836) (lf 122610245066907) (lf 69826438225983)) (node (node (lf 7969714099905612644488) (lf 139652204838996) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 8523341871) (lf 105785658228184424664121374) (lf 3260687)) (node (lf 87046201075363972919820304) (lf 127007486173379) (lf 1612349146650951718) (lf 3490133)) (node (lf 95669055742114) (lf 14966972615) (lf 139654017433774) (lf 1106053))))) (node (node (node (node (node (lf 1335429) (lf 10201636888) (lf 1335429) (lf 1335429)) (lf 3288703013) (lf 6510223439) (lf 1657385143260479568)) (node (node (lf 270353) (lf 15033573472) (lf 270353) (lf 270353)) (lf 516135) (lf 9224371956933029609626) (lf 1720444884026638398)) (node (node (lf 1269787) (lf 139652607492186) (lf 1269787) (lf 1269787)) (lf 140200686117039) (lf 140202833862815) (lf 3227925)) (node (lf 106113677893785) (lf 13356277897) (lf 9076870068535266394278) (lf 3473751))) (node (node (node (lf 1351813) (lf 16643981317) (lf 1351813) (lf 1351813)) (lf 15906349229) (lf 186922681532436) (lf 2039929)) (node (node (lf 1243008891927830532) (lf 126454038577176) (lf 1243008891927830532) (lf 1243008891927830532)) (lf 1116998273120764072) (lf 68725987057693) (lf 9445881518900173848766)) (node (lf 6241394717) (lf 106115691421881) (lf 123710025212121) (lf 3309863)) (node (lf 11342749859) (lf 120410416455883) (lf 15638257833) (lf 3359079))) (node (node (node (lf 237585) (lf 1523847) (lf 237585) (lf 237585)) (lf 11745452199) (lf 22952001558) (lf 17114833147)) (node (node (lf 2080579607) (lf 14228553812) (lf 2080579607) (lf 2080579607)) (lf 1423172670715166748) (lf 139103322218701) (lf 1157563659344150720)) (node (lf 4228128799) (lf 5033746499) (lf 9445746397715736690848) (lf 3522871)) (node (lf 127004935774371) (lf 14027432139) (lf 8389501005) (lf 3482023))) (node (node (node (lf 385055) (lf 17046757502) (lf 385055) (lf 385055)) (lf 106114751783085) (lf 52233044189259) (lf 139105067180221)) (node (node (lf 101715094462601) (lf 119859653066816) (lf 101715094462601) (lf 101715094462601)) (lf 139100905971885) (lf 8523620447) (lf 3211529)) (node (lf 8191210140627843104918) (lf 14295867589) (lf 129757943185604) (lf 3227975)) (node (lf 8560118009301034123428) (lf 5302214727) (lf 7449927759) (lf 3506557)))) (node (node (node (node (lf 1597575) (lf 1523717) (lf 1597575) (lf 1597575)) (lf 7315234853) (lf 15101206735) (lf 1657384043480219696)) (node (node (lf 1319057) (lf 16644186232) (lf 1319057) (lf 1319057)) (lf 170428463366166) (lf 53332555817045) (lf 141304358953183)) (node (node (lf 120407060603027) (lf 139653010145376) (lf 120407060603027) (lf 120407060603027)) (lf 864796144299262110) (lf 1144037465621381278) (lf 3408153)) (node (lf 7084274890716363292816) (lf 15637979273) (lf 9076870067985174806694) (lf 3391835))) (node (node (node (lf 188423) (lf 17046683653) (lf 188423) (lf 188423)) (lf 3288719399) (lf 121510330785989) (lf 25233924200)) (node (node (lf 117108525670547) (lf 12080971816) (lf 117108525670547) (lf 117108525670547)) (lf 105016045559963) (lf 123709890978005) (lf 141304359002305)) (node (lf 10537361557) (lf 141300197744801) (lf 123710025179297) (lf 3162411)) (node (lf 99517413531813) (lf 119860593516738) (lf 16712016041) (lf 3506535))) (node (node (node (lf 1286289) (lf 14228185172) (lf 1286289) (lf 1286289)) (lf 16040452263) (lf 15101272277) (lf 17114816699)) (node (node (lf 83573018345606) (lf 16644472952) (lf 83573018345606) (lf 83573018345606)) (lf 106115557187741) (lf 9298167940976811344076) (lf 3219847)) (node (lf 4228112407) (lf 15235326147) (lf 1859747) (lf 3350935)) (node (lf 1035920284480454790) (lf 14027432133) (lf 138554371571884) (lf 3424633))) (node (node (node (lf 1302673) (lf 11275477032) (lf 1302673) (lf 1302673)) (lf 864788446912544912) (lf 122610379350227) (lf 139104127525053)) (node (node (lf 119307817394325) (lf 138551351017536) (lf 119307817394325) (lf 119307817394325)) (lf 9298023808193998979228) (lf 6376087631) (lf 3244301)) (node (lf 53330676293663) (lf 1630279) (lf 129757942939812) (lf 3342667)) (node (lf 8560118009301034107016) (lf 14027448523) (lf 69826438291535) (lf 3408255)))) (node (node (node (node (lf 873787397950718084) (lf 14227767301) (lf 873787397950718084) (lf 873787397950718084)) (lf 11611234469) (lf 14295916739) (lf 2056419)) (node (node (lf 10403094675) (lf 17046839422) (lf 10403094675) (lf 10403094675)) (lf 101716973658265) (lf 68725718605909) (lf 141304358756543)) (node (node (lf 120409073868947) (lf 138555109113976) (lf 120409073868947) (lf 120409073868947)) (lf 1144019321196232862) (lf 53332690051105) (lf 3162395)) (node (lf 8265006124671490523280) (lf 1044953874094915720) (lf 66527500754985) (lf 3342687))) (node (node (node (lf 1237127) (lf 1187975) (lf 1237127) (lf 1237127)) (lf 4228243499) (lf 990910679573217476) (lf 136905775325369)) (node (node (lf 117110136316053) (lf 119858042454056) (lf 117110136316053) (lf 117110136316053)) (lf 1126004373065261226) (lf 121510733455565) (lf 141304224751841)) (node (lf 12684894365) (lf 9445602264933595545776) (lf 141302345474265) (lf 3326251)) (node (lf 6641602578041397330052) (lf 6241755211) (lf 199018852991018) (lf 3391851))) (node (node (node (lf 1679493) (lf 15033491552) (lf 1679493) (lf 1679493)) (lf 35737416622121) (lf 14564368537) (lf 208915598770268)) (node (node (lf 18143619768341) (lf 14228602964) (lf 18143619768341) (lf 18143619768341)) (lf 139100906021045) (lf 9298154428528259072156) (lf 3350935)) (node (lf 12819112095) (lf 14161633475) (lf 15638225093) (lf 3473729)) (node (lf 26940786663433) (lf 15906480325) (lf 909391) (lf 3539321))) (node (node (node (lf 1433735) (lf 1523857) (lf 1433735) (lf 1433735)) (lf 103916265447573) (lf 121510733439131) (lf 1139548160517701820)) (node (node (lf 101715631349897) (lf 126458065109076) (lf 101715631349897) (lf 101715631349897)) (lf 8523358271) (lf 69825364451359) (lf 3162383)) (node (lf 53330676293657) (lf 13893165251) (lf 1612349146718330918) (lf 3375445)) (node (lf 102816082665643) (lf 13893198023) (lf 139654017630414) (lf 3539327)))) (node (node (node (node (lf 303109) (lf 15033171973) (lf 303109) (lf 303109)) (lf 12685025453) (lf 981901281160872082) (lf 17114800375)) (node (node (lf 14161240211) (lf 105563317338136) (lf 14161240211) (lf 14161240211)) (lf 136902151184553) (lf 53332555767885) (lf 9445881521099734106334)) (node (lf 2214830107) (lf 1441187619047702576) (lf 12986944728738600452128) (lf 3211553)) (node (lf 1017906985415508131) (lf 6107537483) (lf 1908967) (lf 3473761))) (node (node (node (lf 9739988966106397196292) (lf 11275395112) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 11879702699) (lf 990910679573102740) (lf 1153058410315186360)) (node (node (lf 7822230220957683957892) (lf 138549740404776) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1126004372998013082) (lf 139103053766813) (lf 1157564759124410592)) (node (lf 14832607389) (lf 9445602263833815416992) (lf 9445746397716005191888) (lf 3408183)) (node (lf 6912548903) (lf 7315529805) (lf 893005) (lf 3375473))) (node (node (node (lf 918828892453732484) (lf 16644104312) (lf 918828892453732484) (lf 918828892453732484)) (lf 3288703017) (lf 136904298930329) (lf 1711436585126035516)) (node (node (lf 1261021641035644936) (lf 16644522104) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 106115557138589) (lf 53332690034767) (lf 3514795)) (node (lf 14966579355) (lf 1459208065340948484) (lf 15906709701) (lf 3178821)) (node (lf 92919941079177) (lf 5436465227) (lf 7449927727) (lf 3391869))) (node (node (node (lf 1695919) (lf 14228267092) (lf 1695919) (lf 1695919)) (lf 103366442524820) (lf 122610245001371) (lf 210015244632158)) (node (node (lf 7969822190145161576596) (lf 123159932829786) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 8523341855) (lf 123710025195727) (lf 3293455)) (node (lf 123705863954589) (lf 1035941177349128326) (lf 128108608643271) (lf 3539285)) (node (lf 102266259734699) (lf 16040714439) (lf 7449976913) (lf 1187845))))))
set_option maxRecDepth 524288 in
private def p2476683 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x234550808f157a040c435864109b61234039806f0c3e143c2888a9909661e0444986e30eee1f742128aad15870b0432d4abd89b62af4294887305360a6414a886b10de21ec06484470f121b7c3a285a90c7a188430f888b112e06fc17b828e958306fc55fc26303b52af626d848d110e21cc14d829510d621ec55dc0c902ee111c3c086e30f321482558c1770a412a9e2238985930a1e02550c87f091a136c439808f011a01bc41b8aa1154e223c068829b02092a9e0618093011a111c3c086e30eee1f2c211835b0c5e16441cd4aa180de20dc04a80d2953f11bc54f8aa715422ac255cca0f0f952ade15c8876956b110c559c36f07252ac630c807100a207f415e8876955b028c13f8872954311bc029804f09a2149c26b806f00e614443568a9f0c36185443f84db091a19bc550886b155a190454c888f0f021b8c3bb87cb084618bc1ad8aaf8b22159a556ca9910e609d43c086e30eee2aae2118aa986b615b2553c06f009e027c08d4aa190fe024c047808d106e200c5508aa701fa027400b8353069a0e4a550c08f011a01bc41b8aa9011e0234051842504ee1ddc08186e301862a82554c0fd013a034a553c04f1006026405f4aa58eee2a8e06486e315431e042234a9f802a0044237841e953b098c3044a9b883a046254cc0c9088d2a5e14c863e8dd701341d2876b0dd52a5622a888e95271924259867495230eb4245475b8c8e19c2370c6e10eb52a3e2f285748cbb1284212892d0cb92a3632786a095171754544c4e70cfd2a1e2f28576950b123421e4a8394c6224a540c88714ff128432b49a785ee269a53ec6ab0ce129ee1b783948d9b1f6c3664a7982ee0c9237cc6f900d929de1b784488e6f032422446d78e6e0e9436b876e94eb08341038324877316e42d983b9074929ce0b782f5064529c614c81ee94df05dc2914a6d837e15da535c5e5145929a60df886e94cf1bac0264a658cb626ee4dd862c94c718b4530c5bd125f24bc3e74a5f8d02297617882b694b7116c447493d8d9624f252cc45d10d5295e2c8835b07291dae3ec876a94ab1054242499f85ca267a529c3d3079e159a526ca4d14a3131c2e58670949b270433886730992267a171c2e30b9617345264a4f8a9615aa526c94100be292e172867485c719c433982e3128312fc4a04a4985c209fa523c37b0b09291636c879b0a41290e3e6862a94831fc451fc9df0c5128f62dd85669477010c0814a39902e1df44da4a3789ba148251ac36b087d28ce4cd87cc8efb1df431586df0fa928c6111805e945f010c0804a2d85ee1a02515c29b0c8128a64cd842a944f1b8c3c08442944b195c511c9910fb928862d48644943f16ec3054a1d89ce286250dc2f7063d286617b8682942f27cc50ac97b0885284e3e88784942311843224a0f8fda1e02506c4610c85282e2d486428e971f6c3a54a098b7a19624f4c3e313d1281e38a86310dc21f5a502c2cb04f91c0603686d70e01180e34283230c06148a501c4dd08d5280637187eb13ff175433f49fd822e0afa4fdc2e10ce917be2f7867e8e571f4439549f98b5e190a4fbc36b0acd24b6496877a93eb26d440b49f389ce1a0a4f8c5f30d3d27be4c8879893db093404049eb8db61e724a2c9450fd527a61f2867e93cf277433f49e58f461c4a4cbc997124d278e4ed862a8afb17942be49e1924e277e36d87ce93bb264c49347178fb21c5a4edc7cf0fa21d524ecc1650629275e2f5868093ab139c4e9c5e50cfd274622183eb0cfd273e2f0867e939b0b5c15c49cb84f615b24e4c45b0a8d271e3e989530aed271621b86190ce11cb61b6805e8dbb1b7439649c38b5218f24e0c5cd00bd26fe2d2829f0c7d26f6318865b13771f344dcc7e10fbd26de35e863c936b008400e842693670a5431f49b18c9e0c1449a49af8c9212124d6c5af133126ae2d7863c9313262439649a9930a1cf24d3c7eb0d0126962d7863e93471de436c89a18f9a18b24cfc2e300bd267635c864093371f843bc49998532190a4cbc7cb0dc61fac4bc49958c621a044c9c7cb13231fb43f5498f8c6215d44c6c96f0f95262e3e787d10f8526263e387d2930f1fac4c2c6e30f9618b2392c7c90e4908ee11d868093071abc33849818b3a18f24bfc4550c7925f61b9844307da15d24bdc7850fa21fc23b3c7c90ecd25e62f2868092ef13bc1b9844292eb152c2cf858a92e70b8419f49718c8e1abc170867292df1fb43d3495b8796256a116c22d03e925b61a283b5074a0d7c3b587d90ebd25961ff896492d717d41ff808092d3071c2d2858a92cf188430e47b58fba1fb43da496584a202024b1c553002d25861e6821b00bd257e0fd82be92bb174c484472983b21e9c3f6872892b70f34338495983ee0aea4abc54f0c392556065895092a71f1c3d64951838224ce4998002929f028c212494d822e12124a5c303057125264a28780928f19cc346861c928b1b8c3bb4943883a106c00b4941897a017a37cc6f90ddb0134367c6cf0dd924fe2e98576927b1b24001493b8006013436487d90dd524e63f6873c926f1e0437187cb0c5124d616582b886ef0ddc1d58358926701b436687db0df124c637c806c925f195c496c6db0fc524ae1b5856a925302dc21d49278b2618a2492c1b30ad5248e2c988cc9243164c47b491f86d610da48ec025012e04bc08c806f00bd) (ReplayFast.packedGroup 6 0x161430e87770bfa10743f68713017a1cf43c08afe8e231f443884b1d963a1fca320c6b30c812c8e0bb8b2184c60c8a58fc5e514d91d1e3ae8746963b254c2ba471385e21104324887701d21c4c3514a6194c2249a58dca610c552c66547888a962f0bc43404b158baa2652565c67f0fe21f443c28acb08852c4e22185751623254c3c34b0f8c522c364c9867e948329043414b0b8c562c263e787d10fe2274a583c6cb0cfd2c162d18642956b195c3f187d10f0a110a319c5d50d01110607480930882023c02780530c6613542a38ab5112e258e4b18876960728fc3f14ab5888218cc029804f09ae220c27887ab156a16442d4867f1482223a55bc5a90f552ad63d5859f14b3176c4454633956a198c3368633111e220c2468a59112e18b427887cd0f9e1f843e8878f0fe22ada52cc633111e110444180e90126023c046804f00a6296444384d106d61eac1c9859106de137449bc93708852ade2358683020e0bc455b4ab58c66223c220888301d2024c047804f00a6151c26887ab0b22024c0478547110e023426e86310f961fb43c0836b156918ce2d4863294d3191c34f49738fe618343e2c7c70f8918ce3198441009e014c31e86b709a21eae1b58093011a0e6a319c441110603a4049808f011a013c029861f0c42225c44585d509e218cc2a384d113fe1fc43e887ab06d60e6c2c885ab14d215da319c613009e014c33486330d6e25cc2b34b0180e201cc2a585fa95fb18a454aca330845296e2cf856694b31ab42a3497386d61342497c54b036616842b54441952a110452d47ad8122023c14a89728ef3004400a841e88832a5429b80e9009e014c2468afd125e21fc26b888309e2225c32384f309de18b43e687d30f961f843e387ed0ef21eb439e8781084a028c220888b0c461a8c1788a5915ff1124147836f037221cc43b82d70ce60a0c2b0855b0b1511062c98aff05e21a942e88b0108820a342bd4b019066020c3ff844906e225442bb4aff9066020c3ff8a5908920a3c1b8895094b3032452c46fb8df601b2497c44f15291a9e49786288d4b1a9430886a695fb2a54316845d15f71f2c3f6878115f32a644354a959106013c02984d108ae2a5443588870c5a1f2c3f6878115ef137454c4aed8b5a21ba571c9ef0a4127ae0bb89eb0a411e863d187a092c71234029804f1126258c26a86b1158b298c44746d98db21f7c569496392c61ac44478893091a298a4b1c7130d22193c029804f09b210544b1861c955718b444749638c9e013c02984d9082a03a4039805315c220dc4018ac48e27193c0748053009e1c4c55586ab0c3e1ac435484d512c60ae2555c88f0e26193c246807100a22bb43098623056e0ae444581f115c607f42e9819b15ee224c33484b910fe249c3e686d90ef22aaa57bc5bd15eb195c3dac7b50b652bbe0d982aa95c701c40378051009e2b8a576c7130c9e03a4038806f00a2013c35482b70572258c571c11b002207f24b1c477022e258c30e4ac986f20d62389c66d05822b24358871311252b26336864f01d201cc029804f09b2135420a8ac90c3e1aa430e896315c3004c08b8a9092c701cc03889630bf52b26336889305821c4e564888e8dbf1b7c3898adb81920372564c48d14c91a260fe82b681d32b240748aed111e2b8c57084db091a01cc0378aef0a521a5c34488870a1a11cc43d889310e62b6c3cd86d90fbe196c43b82c105712b6e047808d0a4205dc435845505362b6a577cac910f62b84576888f0c3e03a426d848d15ea2bbc31e4af595da2bce2d4888e95e316f43044aef88b211444358abb110d2b265708ac915c22bb444786b30122023c19e829510e52bb64dd8ae311262bae2468ad295d326ec32b4ae7941e1e62572c5910c552b8e074807300de12e4261850c95c303a4039806f0a1e12bc2884adf92de1f723dfc7ed0f7d2b7632b8a010fb92b6e05b810495b3288c32d4ad78cae288c33f49e193c21f8a56ac9ff0dc71fac37187dd15a716f432b4ad18a42196c4dc879a959f174c2ba49eb93d618a2566c0b105050c7618e852095970dbc1cc4aad854e02dc1554aa18e8218a254fc62d0e8328043e546db8fa21d02365c7f10d931f443d5452793461092074c07300de03a4293850e81d3014c02780e909b2140426b40e990fe136c2468527110e2a84074861f111e118c31680d510661ffc3e587cd0f9e1b8c36c86db0f021de43ce8443084610941a180030d921b2c38180a702461482522c5a90c7d03a654f8aad0c3a01bc03985270a1a11cc55084db091a0244047883710062914357854d0a9e005c5668463159603d407480a0959b01bc41b804f10062b34150829501a203040504acd8d5e02440478acb867a2b261828876958f152c30e4a458c3a21ec563888f0a9621fc4438073106e15341bf8093011a11842d4886b072a05dc1ad8423148a1de24a4c4431292108a563c87f0c5a20dc40187cb0f9a1b8c36c87810ef2111c21280c301460284562c54f0a9a005a4b1c837100615444b145278a4e2a82556c07300de014c027847109ae191c2884aa190fe2ab44478aa109b612345628aa390d618b455187ca958b024c047808d01fa028c21287770ef21b8c36c87810f9a110c317836f0b220e6255ec1770c5a14844f5c9eb0f9d2ab6039806f00a6013c55685290a1e1aac26c4aad90fe)) (q (ReplayFast.packedGroup 6 0x2736125824f033d25a60e5858e90cf058c068486387fa0dfa42fc91510b7174c2d8485782be0462429c07300de143a427c0271665212e03d850e908f0d9c1c948438aa2161241fc0c9114520ee41b84d5086d20de21d813d086d20d620c861c905b02dc07f48258f1212443ec481d807600e42c747fd83361ff2403c5990c551fee3fd865690071154582480188aa282a3fec217036d1fee46d849111b11fe635d8a4c8fdb194457040179032005a3f0c8150fc11f6e41687da8fb320843ec47c990521f223e3c8310f8d1ef640687bc8f47201c3d14795904a1e523c7c8090f1d1e36408878c8f1320743c447618c9627323aec62112d1020640180808e9f200c3b0403590021d72011c023006900ae3fd802a803300643a740458046011201fc085007d01060428040807f00b401f4041805a0102040c7fd0101003e0078080801b0034040400b8016020200bc84f002d1f8642580168fb7218c00b47d990ae005a3e4c85f002d1f1e43380168f7b210c00b47a39076005a3cac85b002d1e3e41f80168f1b211c00b478990a6005a3b0c837002d1d7641a801680ef01dc00b407580ea005a01dc03b002d00e601c8016806b00d400b402b8056005a3a7c7f9002d01e603c8016806f00dc00b404d8e9e0132001c74f00051c2e3a7870a80db1e5403646f18f7a1bc236ac7bd0da91b4e3de86d28e731ef43b046d18f921b42383c7c90e0d1ba63e486e88e631f6c39847238fb61c8a382c7db0e091cbe3ec872e8e2b1f843c746ff8fda1e3237ec75d0e291bd63d1878884271f1c39c821280db1bfc03646f18dfa01b2026c6f500991bbe377804c8dab1bc402640038daa000a369c6d300051b46368800292ab00bc4aa4951806225424a3c647128d2b8620e8ae096ef192c33a4b7585462dd25a5c59f16952dae1518b6a92d700ec4b54179810e05e20bec08702f905ee043817a8347007c0d141c38062070a1bac03306e90d7e010835e92db00844b6440b8116102a4b4c55312d100fe00d803e8083006c02040a7803a029a5abc6b916ed2cd614a8a048f5b0a445ab44138d721eb21bfc03b06fd09ce04984128177009405d40bd804a02f205fc025017d09b6048826c84e30244138422d812209ca0c7c08f031d06560478194808b00d40224197811e065a101c20304590646047819092cb00ec4b240d1806e0342067c037019d074601c81d0839b00e40e640d3806e034a060c025018109be048826e8327023c0c941cf8072073a0e9c03903a506de01381b6965b0f24596478196722cd239ec0c90c5a1f2c3f6873d0f0229de14781b914ee16325d3c13f09b22e9602e82ee974718b44ef87f10c652e864c38680973f0a7c4d24b778c962dda5ceca9911412e6e0218398932b0bc44ca47bb8f8e1eea5ccc2fd0d012e5e0218104972b06e41b7858a937f18844df4b9386d2293a5c8c2c10fa316f45c447cf8c5a1f3c3e887f115112e3e27888f2971b06c42b447b78fc21eda5c5c62113492e2631687df8fbe1f325c3c15f05711bde37b806c970b086c0fe4b8385fe2e06276868296ff28fc3e146f3809a1e543794b7d892223ca5bdc9b90f052d8e5b18291118d1b3636680028e77124456946cf91ee179447e426584ca0134367873a96f301ec0fe4b7785a219ca5bac5af14212dce02180fa96e30adc5b7c21703f92db60ce82b696d7010c230810296d3124432b4b67819222825b2c97b15312d8e5ab88c696c327fc5afca230cb11f7e3f087df0cb12d76208854096b70f342e74b5989b62c3a5abc1b314091efe16086588f4f1efc3d34b558bca23da5a9c6090cb226e43e04b5186d2159a5a7c5bb0c1d1d963ec8764969b1204113813112b6017a5a5c54b06270dec2c54311862601ec1884b498fc61e74253865b024a14825a3c2ff168b13ec3414b1d963a1a025a1c24b03f92d0626684cb00bd079626384c900bd078e0f281e307352cfe1f08442967b016c02e82ea96770a0413e813b01792ce63268b378ca2238a59ac9070c9e2362599c0290ad52cc60d3856893db00e44f64b2f90be02021abc485090e0d5c1d646f78fb21bda596c34b07592b2e22a890293930094014843c8fd71aa434f83050d8d1dee3e887cf0c591c4e3bd87130126023441b807315951dee24680e90e26272422084b3110e12e43bd887e8f0b030c07d886a8ef7222c03880730bf6174c594889709ce19fc3f887eb0fa21fb43bd87850f32111c290846110d62cae06b842496531aac30f8a68964f098c30749c9956e2722559c093011a2aca592c2790ad52b7630f8896939303a4049808f009e014c26c89c90e26024c046883700e614dc565c5a907360e641b0837e956f115455b492d8cae24b421149638fa21dea389c5a30e26188431e86210e262b2c220848d164a21fc2578963110e224c2de889709ce2b72592c6210e262b2c44985bd00a6013c246842109b2195c35886bd0fba225c43d89a78fda17544d34acb8882024c04684b3110e18f435588970baa139c56547138a96014c389804f08b6115426c4aff8f121e8c3fa867e8e2711042ce84b3110e188403880730e261aac44b85fd09ce17542c289438cfe0dbc50a47138c421104324859d0c7e200c41b887305361c4c2b581ad12861872389c86b0192110425c887f0c9201c4027880300e612341ad83830846) (ReplayFast.packedGroup 6 0x1e2467882c100aa204428080570f9218b43eb86e119d200a202bc64f0c3e1ac451586a30a860c340c74029800a001c004880d0f1a33bc3ed86590b7614043278811102a00a402b8027064205a42b685410c3612041f783ac99e320340128027050533be012802719d70b5c1414cc1901a00940138ceb1982338641087e30fd2277c370862d105202046704ced81920a3a675c0050012001c4068811102a00940138ced0fc61fa44ef86e10c5a20a4140828305320a6c1608cea99db20340128027198133ae3c78bd90f4533a62de8009000e001404087c90c5a1f344dc880d004a009c3df8282810300140048007102220543c682f71062193c30f86b10101339e24b865a99cb191c30e4ce3892e1092670c80d102220540128009000e0014013828105060a641608bd30f1d337e160828299bb0c2c15b4cdb840e0c7a040c0550012001c00282f10d461a843c685050a0e140404049db8c5a276c1904b338b4a190a040cb330102092c15f4cd98d7a116c3224cd7839a163a66ac62d13932ae422448258012001c002882113922092669c41508793346270868308d60bc408382b88e9b1b543a64ccf8952195a4e4c009000e001425089c9082a005a193c281064e0a0a666c3450749332e30f86a09993185430c869e998f032c2234811901a0094013828305962042662c6d50e9a0b1a198c3310505330e2508ad299832b0c1414c9580f632524e3c1bf138e201a65fc2e1050532f616582b6997716b42b54cb9848a09b265bc2f1196b136c35441258646049418f4cb38d5a29a2658c3bb077a108a657ccad0642049c0918424995b04ac655c129084932a626e851c994f1784275867e994b14043514ca389ba111a4e4c009000e001424684a11392005a650c1bb1261327e0f581ef048209ba64ec6bd1937116c31e4c9989e22862615c39718560e6a64bc251061e325603e85fa99270c1435986a299230fe42444c8f844a09f2646c0b704fd322e2248c89962215e2643c35307e20dfa499c37106e624ca642c2e705d2017a518c6730ce215a409f8a309907136c221434986920dfa640c61105720afc10c82ee98ff0ae410c82be96ff2dfc3034235846a07d263ec2b9057a09245c24c7b836615a263cc2630b32183263bc2c502e20c9262ac6590cae0b1416183bd18a931d60ac818e98e7221c006800b0fb131c601986ed18d931be1498a0498db0fa4635c15312611cb621c843b027e1cb2634c5ad00860e5a633c5610ac60f6a632c00d001e00da631c025005210fa630c5bd16a5317e3ee86ff08d1317620a84af0871292e2648674909f1af422d80e90b5218f43098611109e1fe42648a4a98b70d6c051842698b3022c044860c9383172c4e040e998b2023c04980e90a91316604780930a8d315e019802f08913156205804d0ee9314e22784af082a247a628c4a50b8e195a627c5c904be183a595ca1312c62cac2234c4d8ace312e1ad842298931fc43fa8bc192c6284c3d084251782111a623c25f188b17043044bc58b3e2f12621c415184d310620483c30c0d30fe20a84b9123d30f6205860a987711845054c3993721cfa61bc9b9141130d62d48568986710545d64c3184be17243044ba981162ea2617c2a1160b18845824c2d8186111a582c461160930ae1f88272900718844014c2788aa247a5dbcc27090105e6290851d028a05e42048bb6985317944894c2782be1222612c1790de21c82611cb2d0911308629183bd0a41307e097809701752f0e2f18bc2983b171432c4c1b90e6002c007800d0f792df62508b7c98330dac527479388aa1e4a60bc15309ca24c23c9c48d123d12b625686d50f253056006878e982700343e44c118c5a21725dcc7a10a4127a637689e9126117ae2f586f693d313ac5ff89e9094a2ee429140df803a006c06480de981f0dac2b74a1586d610ea1b2c365086d274627c89d087d70fac22145ef89f228542f74bff89d62ffa42bc649097219c433a841510ae2d32606c5db11992fd6324867517ea19ca605c54b0ad130262738446980f136c54f4c058dee24c437d86d114ce2f8c1ae4c0388c2270a600c085011207721aec35d08452ffe4f4851c97fb01343b1835e97f7176c4754bf98c9212fc5254bf788c226025fac5cd12812fce32482e297e3003c005803897df0dac21e4bed965a10f242bc2e5133e256c1eb848910ae10f25a6c6490cea19c45a6848497d70fe45964857812e215a5f4c5db12112f9e4b1835b084d2f9612a860c97c7128c24f86ec97c306640e64bdf8bda1a025eec19b0ad92f6e44488590df106f60de89328ecb15ac2b38225036d1d7e3b2875e97b3098c53c476b8ed6299a513ca270f952f5e1af80a70e161d8a5eac6e10fed2f4e131831e97a30a843224bcf8b3a18844bf4bcd8a96167431085849797105c1b28358979317043764bc78fde27fa5e2c54b13ed2f0e12c860c9783035c29049818c4226025dfca9911592ef604580870a45220e441800f001600343c4400386be000c3b14bbb8c5a240a08fc145023e04225dcc179176f1b543904bb580660f9c1ba80030ed12ece2d1863e976313744644baf91ea13744794bad975a139c27888fe975b243c26e89069757242c248890287e70fcc1fe83989753102420386f8889703242254b3382be046a570c90f0922241a526c36d0ad9))) (q (q (ReplayFast.packedGroup 6 0x128424b88870a02220a53eca1b111e01c4037807300a6152c2a6854f11160eb43a7859314fa18a4280844f0f9a220c43f8b019372206624b8ad2869f286c447834f06b601c403780730a96153c4458b2d0e9e164c53e850111060dac40c887e94fb186c30b806f00e634cc2864a1b8c36024c04680730e26286c2a5854d184e116c2d4887f06fe221c1ca835b0ab22c044298a7d112634de250892c94fb185c53e4b019a6e152c44585a9012602342a6807314360dfc1ca85590ba62c042ae835b0e26186c613887f08b6221c230886b00a60eb430b809100e201bc2408883091e24b44498b290ce219dc44b863b0d720b0433f81ef10f61fdc43786e117b124b62de892c9a6f286c22d888700a601cc2a683ad0e26186c30b807100de34d626d84dd1a5934be24b86569437186c3898a1b184e21fa696c4811105286e2a7854d0e9e014c03983ad1a5a1c4c30d86170126023c038806f1436224c2de8d2f110e150435884db112e27fc3f789b90cae125c4418d3390ee34c608b84889a5f286c44985a90a96222c2e9854f01260244046807109422b4c3f1839b07321b242ae836f1a5e21bc0e981e89a5f16542ba4a1b8c2634b42d486430a96222c38986170126023435c86ab10f6225c697886f0b2a098c1cd83990ab20dbc33b8a8f05821ec43708a1a9a5f01c403780730532306a696c613138534ae5b681cc9613028c2934ab3811e023403781048b1b184c2c649858126023c26d84e70a82221a082c103020a025406942398472222c049808d0b3e1eac1cc839b10fe0dbc1ad89850126023c22184db09ce221c2a085f1891a15ee4d18422847308e4584857b0c5108e62bd862904721f2a2bdc5710126023403985911a4908e64b7899109ce221c037807100e613c4441808f09b6024c2a084af10fe12cc449848d09f213ec41980830ffe18a457e87cd06b6266c4dc8ab3084a195c32d81290786084437689310be215ec11c86809a5308f44994d27816e10e2692c39906920e6a691c2f70d09348616b82b69a3f2c7c4714d17850209f409d8d169a3b09f468dc2d305aa017a68cc54f050209f42b4856b02760f5c68bc22700bd2f7e1188bde9a2b16944cc42198c220ae415f813f0432017a689c96f0ae9344614c829b0089343e02283949a1b153c2b64d0b87b204fc02f4d0985b219ca683c43d0aca0a0a682c3090d45340e35786470bea0c1c3504d018d6626fa4edc9bb0cb6145c4ed4cff86f200ea648c415192229523d1c86b001a003c00587a299fb05d42518520990f0e6c643839699f704ec05d4cf984c21be267bc34308853216038806f00e6105422184dd110500160028c8498cb001463249c1800a2702518c00514611cb6002872c969b00145a64bf5800a2fd25f8c00517e1215e002885680ef001403b4075800a01d201bc005006d01e600280788073001401c403b800a00ea40ec00510392d060028b4083cb00140f24bf3800a2fca59dc00516750b8e00282e28ff300143fc499f800a267a4a0c00512812586002896080bf001402f4cf5827e04cc15d4cf389e219fa678c457017533be10f826e961b1dec3aa4a5f826204623c4c36d0879198e3c680050cc62c3435787c70d761f64170874f0c96281413f87890fe2258c52f867718fa04bc4e04a5f800a028c32580750e9e123409e8a5f02360af410b8b41084a005a52fc0050e9e06d44a047898c96297c33b80050c961d3c2ea89ff0d0213841788789056e085c4a04a5f8c96175452f4663800a2c34170807705260cb43c686630c960adc5c286768cc700143b080750e9e198c677813302360adc4a08217050533be0028075027a02f425c811b19e12c3600282e100ee2c34677829104da0884339864b0f1933be58682e1000a01dc13e821d036609b2670c1b304f92c360028b0d05c201d403b8cef13f633843394cef8c8e33ba586c2e1066e0cec14a829105261f243c78599161a04b4678c7610f192c3600282e100ea1d3c0c889c115261e2433986470f8e18ac2ea84f1161933be325831699d304cc08d4c6b87c631aa670c0050e9e2704332866f026631f43c64a5f800a01dc5c28a5e99bf139c28e475b8d5a1d6a660c44907d2111a631c0c7088e052406e4bb988b626025c8ca33084d29de1f2840a906313c44ff48298d6e326a412c4dd0885208606384f3088d075e07081d70645206624b8afc902b0dbc2028394902313c4223480d85f61be23acc4f10d05181625084228103051c0a4868280530fec1d640278ba61822012c5ad0add002611c822f063d001e5c88282800b2034012802719be0024003800500521f24406878d19de1f443ed40578c0a0c92014c029101a204440a80250012001c002802705020a0c14c829b0c6e18ec160878f0f46098c02b82f105ee02043c68831104233bc32781770fb61a8c192882509b62ee43ac4057902220540048007000a2034012802705020a643c7826305060b0418f8753137200240028007101a00940138283058200a43c68cef08b6015a404c6db142629da02bc7db104a196a014c005000e0024406878d19de1f6c012802705020a0c1608a0910222054014883105ee20343f187e913be1b84316831f1052098c14c880880ab1fc406486db051d00a60028007001220343c68cef0fb633042468c63103212844108ce1092e) (ReplayFast.packedGroup 6 0x1ffc6b482c105da35ac30e8d6d05020a6c435817714f2109421185250a420c8412b825d014a0eec3768c6a9adb013c13b8099187602f26b5c009110e01c403780730c9e194444b8603110535a643f894f0505359e0618c08950314dc43f8009150135963bc861c9a5314dc43f8009110e32ee2508ae8923b16ac048808d123914de038806f00e614dc60d4c85816e0a5c140453786d614dc0d9834f197529c64dd848d0cad24760d98a7090a706cc148827c8e7f188c327861c8a6f0024443834f00e201bc039805310de34a42c8873f11162adc447836b0a6e0dbc1bc83ad0c5a1f343e589b9141e195c642848d092210f4441891d0902214c6afc6230c392476004806f00a201cc029864d0ca2143c48e84828e7f165c39f4d2990de2adc4478d5f111606fc31587d312a615e431587cb141e24e43e98953037e34a26b1c20d04120762694c36f0012221c4198093011a020c3ff836b0726115c4358a99019213a41478d290aed35863e5899113a9357e329805100a6173c5e24d5d8b3e161a6adc0a313ca038a6acc59d0c42190a6abc2a313f1354e16b86768e9b1d341644d518fbe18aa69fc64d0c3e351265ac2f1196a148269ac3050d4134ce14c89a493f7191c35789fa99f30dbc004888700e201bc039837f08860d4c1a88d3499430bc41474c71802602ea55ac4e709422ad25fecb7b0cad2bee105821106492ace1e283bf0a492a8e3f88a13088d2a0e439861c926f194415b4873883a106c3a7460389c22862220c2f70f16284c370879d0fe2180a004c00910fe110439fcab7111d110604784410126002443f844f0a82136c046873f06de21cc1cd8591126d21ce004879786d621fa39fc093001221fc227808d06d60e4a27ec12706411106004887f095e110211dc683029e111a033c59910dd0026004845d00cd075e16284ab0cb5019e033889703ae08e444741d78012117c074829b156503a6038806f00e6306a033c0091546224c049808f00ce123469980d988ba1502063c25b19f1019e03386b1111e2a8c54140678012117407440098012019c55540099546224c00487cd13722bec26d8093011e1514246899b10d6108c3e58a0f019211241a18425014a020c3ff865b0cae0f0c1088bfc80cf34fc004c86b1546224c210834f00e201bc027807301b212ac24b84a91106019c44786b10d7a225c43d831510e6002416088770ca20ae415b8117017a0a0c13f819b0c6a1d3c20d861c80130bdc064834f1066020c3ff8009137219642dd85c90dda16a463d886f04c60c7c3aa87510db6284c4e8828f018e3282004c2f701921c3c39f87530f061fbc147831f153211246608681001209842ed81d680cf2a8c44980d90952125c255886b0a2620cc04187ff0c5a1f4c3e587d50fae1f144c88939141e279437080c9153211246608d510caa354c161804d0dde1e5c368837103ae019c17984fd04760a3a0ebc08310661ffc37987270dda31c4498828f02d6075c0e14d53819233042898833010621ec35a8897018e354c1048d550df61c0437886e90eea1c84205817d0c1e03842cc80409aab178c5cc4d539066020c3ff804d0dda1dd4498840b0bc62f7c3054d519546224c5c48aa30b7a224a6a7c7010f2e13f26a6c2c30b922e22063c0c709f6111a58cc5c90cb2082430443eb87da0faa4e8ca0f13222742579c41d022e19442424949835a0a0a06cc0d91292225c3588aaa929303644a489858b2218a4579494981260234316888f0e26116c4c2839b07320d6c1b7894881b321ac5518893069e020c3ff87cd0fa61f2c4cd89b90dba254c50784250846196c32b80a506b60f0c43982110b7601343b1856d0ace06840d9859110de036444b859106be167c1a18b1881b31ad443d826303ba0d7c06c83430891352e3f887ef12c626e46a4c4231a8f195c1ad8a3c9a8b0d3c30e4d43817a0a0a69ec2c3063d2b161f183ed0c0d2a8e55186b7111e1ab469e4aa39a7e2b14049808f0a8a03a422e888f09b62a8a6a0c263064934fe22d80e8869b0d3430e4d3d8d7621ec44b8aed8baa0bdc5d04ac58966110253ec5991539015e02b852294af0d541bf4a1b8d5a19d2300c5bb0c0219dc160831e8ab312e42204537812602341b58394869f014c039854d075a152c1a788930c36185c049808d00e201bc53e87f115da123450d848111062b141bf839506d6156443f8671091e14dc4434a1b8a96136c50d888f1116020c3ff8a570ba618a43e987cb1626254c5078d3b86e234e61b985771a5b255422345379436223c02980730a9a0eb41a788930c36185c038806f0d5a225c4ff823909b613c429b8d2c95db152c2a6807306fe2b1452b8a1b111e024c04686290f9a266c1ca835b06d6108c43f4ac595da16442a5888b1436223c2e989c694fb277c50d888f0c52295e2a5888b1436164c447434f9436223c049808d00e60d3c246854b14fa21fc2a6837f158a1f8c4b189df0846295c3144ac595d60d3a53ec34f00e615341bf8a1b111e1234049808d06d60e542c88b1a94b3045c15e434f80de01c403986170c360d3c029854d075a1204441854f0e9e296443f836b087a02c460d4a59892e286c562457f9512225a1a7c34f1436223c44b84db0a9615fc4f3888a8aff152c52c434f869e024c0468a7d07360e4c1aa857f10c534ce038806f00e6)) (q (ReplayFast.packedGroup 6 0xa7c32088d3140e23342ed8a230c2618542d786450d7a1ae44f688cb11a220dc54a88c6906f00241b5891f0ace15ac41b83d9044a017a511c29f13f1281e3108b3293db1af454488ca8c83187c32049c78c4216942c349a3834e27324c2c5f50d5121ee0ad887a9307044415e488b82ca222a4b4c39306de2b3a236c2c304c20c7a0a6c46d08d20534084493386120c1c60d491d8cae288c50c489796561482449c1f10b65223e0e381ea911713fc60d488789161204099811890ff016426c487b8136046243bc00900163192439c5d3119921be5be88f5092e23fa435c3cb075920763ff848b090204cc1e884d88fff0fbc1e38272832b064c0ca8135145d1eae12885fa8f2f0024006800f00161f6a3c2c35b072d1d3e02181ee8bf3093c037c00900dd17de5be86568b1b0024097805e8b1316342c444d38bee01fc2fc44cf899e016c2694179977a05e2389c033126506f601881bc8c6f021c612457f90462f6a2acc3471769104e0198c6c869f154c4b442398c96348207dc54d1795024e004800d0016003c3ca409187fa168c2c2408f80120034005800f0fc102365238072810700242f9896b00e2162a039c0090016003c006881c80e300244f6406f801a2fc2033cc0912350026039807100de002460d405385a22dda028c35b0add009e013862a809f16644e340278f96264454540098012221c1a7802710f6013c20985a9052a224c3cb87771322283c028844300a60dbc31085850c7e1744359857e80a7013c013887b0826224c2d487970eee283c028834f010616ec2b38093011a01cc1a4839908c22be2028c04f0b520d3c013887b0826224c04185bb0ad206b4004888709ce2b743ff404f809e167c44585d3009e223c2c8859f111616b44e3886e809f223c013887b0012013c44b823900a20dac1b0887f01f6118c3a782930c5a06b45198c5a80a3002444384e700ce2a82027c88f004e21ec004834f01260244047808d00a2014c027839b0ace173c4fd82e10ab21abc2318293067d013e013887b009e27ec44989a30f2d013e1b5835b0012013c029898309b103ee447802710f60024443808f011a08e431684630f960a4c0548a0f1ace03ea12bc0a304fd009e01387f113be2aac12b8611004e1fc44ef89850d92284c55b87ab10e6222c38984610c6e21ac59d87ff15311c4e48e886f037e024c046839906de15e212bc257111e1eac38980270fe2277c4c28a1312c6024c0468cf90f2e0e6444984610f0921ce3d5888b123a165443747ab804e1fc44ef898512c6188431b87971876224c3c2cc6b10d5095e4c3802680cf0d3c2b581b300cd009e12b888f0012221c1a78785004e224c0418a1d0c5a16ec44b87cd0fa6188c4cd86dd11161e5c2c885ad10de098c0df81d9034215b41ad836b0c0a21fa013c7850c22095c4478aa50f5621fc31687cd0fa6266c3e2802706b6108c213848d014621dc2b28a82804f0024443834f0ace15ac0d9886f1516098c2cc8897004e188c44547ab954a1e1430a8009110e095c447834f06d61eac2ac843d0ad6115c05181b310d621bc0bb80c90b32281c06e478584ae2a0444988730f0a21fa439ca8111262a9412b888f069e024c046862d0f96283c439856b072a06b41b787ff088521ce004888704ae223c31687cd13362a04449834f00e201bc039835b0846109c24780a31106192430e8873035a21de43b8282954b095c447834f0b2216b42cf863110de222c3e687d304c606fc4cd87c50dba076401381a10ada0d6c1b5838b10fe08e42118897091a191c541c8770ced1e5e04185bb069e159c626879684af2adc2d4887f0c6e095c61d863f10d62f0463581ad11261ffc5528c4c8c6f16a4049808d00e62a0c31086371a492a0e0048887053621ac0bb8ab710fe16a41a78c6b1126020c62685bb133615a43cd81ad150531ae3898009110e110444b86470d5619d443bc2d710ed1106064817709ce1104604478586d60024443888f06320d3c2ac8c6b0ace15b42c885ad0f0a18c4437886b0fae098c0bb86e1064a0b0433b86790c8e1b12635c36b0012221c1a78a8b112e191c30e8835082e1d3c0d6856b0b2216b42cf863110de222c3e982630f8a009e2dd802698b70d3c2b58c5b050131360048887069e020c25085bb18992f061a7805100a615a413e866b0b9d2cee00881ad16752a0e0048887069e01c403780730ffe1484250848f1126220c3248a828fff002444384e70ffe225a54ac4a11a9510ae051842a950316f40414983891a15643168a9510fd20ce3fe82b68fff0024443807100de01cc26e88830c9a21cc6a24785835a02dc21e8419082e1d3a05dc011017514de323898281d31f8c5694083810634a444740838a6e21fc004888709420d3c04186210c3e222c44b85db0b52352c5444083810603a414a853710fe002444384a1187616a4435863f0d66225c32b84e70fc62f043f3408395021f8c4ef8aab01d2194c29b8009110e21fc250887b15021f8c4b18a130fba26443f387a10fd21b8412b8083035a01c40378073084a028c50e88970f0a09fc14d886b0192328c44188731a7d1e160d68009110e0d3c047808d00e201bc028804f00e60bb413a864f0c3a21cc44184dd19462a643c242578012221c30f8a1d112d020e48e886f10f621fc0048887069e20cc0418051009e) (ReplayFast.packedGroup 6 0xa0a6fbc41b083a1e32188c64d0c390c3e18783109be308a402f40df81be2012187c5570c9a0c3c20a8df10d3618726f8c64d1be10c3e2d4830f0d36155c280864d0d2e19c4156835b0b2237dc30e4df9953222726fbc41b083a37d63ed80170fb236e43e44df386c201da187c2ad0c9a37c420d841d1bc601d41874df1890a12040ae8b2d1bdf01fc187434b965a0d2c03c4ddf80fa377a6f6c29704fd335e2d2862119ad37ae0df893e9bd314246f3c4811bcb106c20e807886530ca433b4dcd812e37326ddcdbb122d378e20d841d00ed378602d805d05d9377e0b2815d165a120a6eec24d1bb707ec0cf4dd986160c34006453792f21b2c58f42ad8aae0ab42b18b2d0a6e375e0b2815d0907120c30c84868a6f00340388249033d0ab61568537062f01f403f83169b9b04bc08c45378a6e1054156807d002219346488119025e0e2c21c4537855a01fc03e835b0b22153c2b18dcd073a0fbc1fc8c350716167c2d68537062d0cbe29f832f0a8114de29b853f0d6a0c3a630c911117a23b448b82630ba631826e8cb910c5114de6e88537061d02fe0808103026a02fa6e8c1d11baa067c0f88dd09bab245c45f89131ba7174c0274dd19b7618a43e687b70b7a16da6e7cb3311713736156807d00fe0c5c2b1854f055a01fc03e80111b96046402c859f0b5a07fc6d34dcb8c9a14242434dc9852632326e3c07f00fa0c526e2c919123623f46dc890e9b870a6413e4dc19236139c4864dbd89ce24226dac55312cd0ab62d482ac97ab245447589091176229c5458bd51645369e0e8819e961b246c5838912855b0dac156865105e20d6c2c88b0d09fe36b42cf8026961b0ab4178835b0b222c341c583850712167c6da8da7004f36f448d8917004e24326decdbb0c521f343e5899b132236f46dfc68113e625726dec90f0c0a23f26ddc8f91a6e242a6dcc4a115f936de3288daa9b6b134c2014db3833e16b40e84da78a7e15041978da69b63139c4854daf8fe61f142ea86089b5b19dc33882d10d8936ae312861c9b5309f4141829701790ab62848b0d0b520ab2586c651161a0e9c6884b0d8ca2121c1578676855b158c2a785090ca201fc15689f10b5a07440cf82b3090e12141fd8cc8855b158c2a78509060a01fc17886c707160e242cf85ad06d215040e88169033e0ab40fc805f026a0a0c46288cf115e098c586832293e3188c4f84da7874e369632885a91a221b024c1c11102760af20adcadd1305026e0ad809b01a5368e48984971201253620e894c9b4306cc1488284949716f42e985930aea16cc3db87a88ff31aec52587f89b1300346c44d9f879e0f542a44c23882a32446114bed897210545fa8671138204c409d8c9117da12226cec05f05be35ba6cdc1a5111d36662278d8c9b2f152c2c2858f0b4207326cac1af0509364e35286a90c8e1b1a6c8c54b0b42161a6c7c24d0399345e2a58d169b1b152c2cf88369b17166445c42e58a6e19d417289c09ab7356c3ea4d898016003c3e3420d841a09740ee4d8791260ada6c2c137031d360e24889ea9b03166445d4d7f8dca01024f1c59913c62c8a137c1ed03d608741374d7d93722da26bdc21d04d935e622984c5087135de0d682809ae72454460892f11a519961ec86650d7235cc19d813900be35d610d82b69ae70f64332822100be04cc15c45ed853e0cdc19c826b0272017a2f5c5ed0bd535c618486a0939327243144d6f816609fa18ec4e7094226ec32d862d0f961f544c887a1063a27ca16fc2df05ba017a6b6c41b083a1e5250dc4c30c8e286a63ac54918ea14fa6b5c64b0c3935a60d3856a960f17945838a869a8b06b42b64d3f89861d6a68ec5f50d41293668e82e705d2293268ec619050634742188d29938219da690c2bd02ba046a68ec0b90505346e354859f0bf5346616782cd00bd345e2cf808c9a2319dc687c2db05b2017a66dc6750ce20b6c4e0492b8b5a24aa37cc39f0df1293630d805f13822932556c27d155a0a0a106c20d19b5342e0fc82b699f31a84351824b0802002a004c0091a1533a60048d108433002410c4c6d80123472635c0091a1d31960048d18800b002400249c180122702518c00914611cb6004872c969b00245a64bf580122fd242bc00910ad0036004800c80170024005400f8012003a5a0c0091681079600481e497e700245f942e380120b8a3fcc0090ff1267e004899e928300244a0496b801225aa4b0c00912c10116004804492cb00244b2405f8012017a62dc2111989313615e82b702ba33a2523c0090c961abc18286a10cf20adc15c86a30496100452384730016046a612c00900de002c007800d0076162260ac009097612dc02f4c138c8e19244834bf18aa615443e44bdb8a9a153c3e44bcb844a0a0a5e0c009001e304a597c0090a12142c5974bb580122d042e74b87801206cc63d856b07ae345a599c1bf12112cae3098615106d2be64c3875895bb002468d4ab7827e0bb24f4c6290f96283c60487d50f4226443e689b91336277c27384a11512195c57e84250a422d24341865b0786035c11e821113d12aae00485a3072a0e442308044954b002420d805f12820ea42404a958012003c60a4a8383660a02540c64f06160adc12586a8948f05945c34a33849e0732262c0090982131402f4a2f896e1222503c009001a002c007878c93db)))) (q (q (q (ReplayFast.packedGroup 6 0xe2c105447b8f9a1edc23d47bd8baa246a34dc2f711d5082e2cf820a88f716f42d9434b8f6e16ca199c61b1c41082e20a80950ca20da46888095004e16442d68369066610741ad8df506b6318430a8651069611ec23e82b904160afa1a5c6150ca21a8c3f586c71c02121c088805f059a342a199c41d01f21ef41b485630aae03e404a8651004e164434d833309fe140c23e895f00190cce1c480950ca2009c2a0853f1b4a0ccc0c5834a8d37185432885010d523804243811100be07e415b819f058206e4712891712261a6c4934e25919e30de3158c370f99388e1658dc89c2f0db46dc40f986d603e21a5cd0b00bd03e604a8651004e0d6c2c8834b091a0f5456e85630b520adc15c8283022e385c2c640ef81de03e46bb40f5850603d413e4e21801a07146ed4e1f88fa0afa70cc1150a06120a1a5c5a90695082e15881fb0416372c70c4e1d9bc607f21a5c59f0695376e6ed800c9c33142c0064d43859631bc6a1434b812a009c1a583290ac619442d6836915ba36e415b82b90b1a07e43e4878f1ba61e521a5c65107922b742b182b7057236e408b858d03f20d2a425c07f1095382e56f8ad29c0729b445740958b5202526fdc8f71b8b38644894db1850609f414d80bc994b187c32686b11949025604a836b06b6164446f848d1c15347e2298d26824f049c1924095812a237c2cf85ad0b2218a43e989531a3d369e48c89151ba623026a0c8e11c36236a68dcdb1123105562818155090531866dd86291b8a1f4c3e585d51637254c4c88a891bf905560aa85448453099c114487b89ce236a153c64d090a12242848b2c812b193404a82a70ced0e3e54c88a6854f0da4701420b8c9a1aa47008486820318341058606812b009c080809483ff23ac6a088ba8203142c03d807d0c9a2cb424086151a3502561b5864d0ac6155c01380950a02040430a841d0d520c3c0ff848707f6281a0ffc119025a0e2c1c4854082030254280864d0ac616442cf84851b9a0e2c1c783890b5a2c6c2a086b5025a063c43d81011baa0a9c14182c10fa2318204ac027012a107430a85630aae0d6c2c881ff0a120e146dd809b0c5200343e687d3139a0d3c4cd89530b5a37546fe860511ee37ac45a41ff883a185432685630aae1aa47008487023201642cf85ad061e17ec0ff8da71bd12ef649f8908861f27346f140fd977a221204dc509061e1f6a04ac027012a0d6c6dd85910c521f543d087d312a61f344dc859f0c9a158c2ab861d07160e3c2d683691baa37f4504809b165a14242428dcd1bf6230a04dc2c10c9a12042448db709b61a3c04d8dfb01fa05a42908e1b8942235a07ec33901fa0aa204ac59f0d8e38741ad8dbb0b2218a43e689b90c9a158c04a8e1a9c3b2cb470085090d49386e6db82831185025616085ad1412375201bc095006d386625089089c1306bc13e4e078d8215140aa818e9c030fec5964df185ee23526dbc4810912057c6e64b1b87160e2429f447580160462013c5a906c2009a156c249048608a2076c31502ca37c2013c36b055a38242c88557070a0e242cf85ad01da009c259848d05e209c458d8dd4804f0d6c6db841d08ee11d42378651091a0bc426980270806250416c8bf5057a1b1412481f9060638545e0453782c221da138c919117a14dc48840ed855a16b42cf8389071e158c2ab838b1c121644185830504e219441ea848d06b6380428084b50966017c076841d1c32381c4674e1995ba08a470bc1f91c2a1f22076c0ed1baa1a4658d88ce81db0c1456e8c6d0c3a0a0c155869101da151a700c30b060a09c41868651091a0bc41ad8e19083a11dc0698e1b054e385c05f89411c020b6411481f90f91386e1ea848d06b62b7470882bd00be07e470387c89c3319441ad8e1712820b645fa86910c39385e2468dd5163636ea70acafd002d0b8e35c82e29c2712d402f430f80ee0c3a193c32705be02f4149827c9c2304f409f82829c130dac7044e0f81922272706c2df1b4138262b18557055a16442cf85ad1c11382e57e88d686570cac19685469c1330d4246835b11be381e3168afd0fa623dc45a89531bd5381632686af05c5380e00288c29c032bf447a88b51142278c4724df180fa0574596848a9bbf23ec57e89169b732b74141430f80162f0400780170a0236e463942ad861e19441568a418cee0b6416d836900bd0ab61b585a905590c463e3878f0a6e1e52156c2ad0ac60c3c6f88ddf05e216441888e0109b634c41b087c914821f1a700c651129a37fc30a841b1bca1f243e3803b0c521f2c4c8868112f217446cb80929bff19444a6834b090137c6328807f0492090c6f18b2d0652122403b82af02220d8c6f84d3180160fe4194c651083a34c2188cddf06b60c2c18885090a022cbc007800b0f2e31cc6dc801686230c2c3288ddf06b625341a58de90906003c5e082af002e3744051828318350c3e18783110c920ca4338431186d60c426fbc2df15990c462d48310865f244c58f88be86230c4418782f10b220cbc26d88e31482237a197c59f065d347e46e8d1f116101ce2fe8072865f0bc41ad8591004e0e2c1c4832e931b176c46e469b931a24fa188c2ad06d619342ab835b0b2237dc18886230c3e1a6c3488481165a0fbc1c585ad0a7e36ec6ea86290f9a1f4c4cd89531bfa181446b4dfd921237ac45c4dfb85be) (ReplayFast.packedGroup 6 0x1f344dc82c509fa196a12ec25d1a792d4e1e18656963710542278dde901b075c40643898ca20e2258bc4ab195a196a547c12d031d02562d68da7012a194446f80950b5a19445474095812a16b46d34b158162334a193c39d0f8e1f3204ac09511be025458a427180fa140c1ab40958b5a0c9c04a89c105b604442ea85cb0b76164458b827092b31eec3f94271922222f41388deb05e2155c3d4895911271edc4494b178c561f2c4c8863305e20ae2193c5ad1b4e2c5c19388de9253115c4944b17864e2c562d68a8e95cb02cc1424a8f8baa2892494c41512510fa656283e90f861b245474a2591ba013c45849959ada187236bc415017238e20a8c151029203822aac415095e347a23dc6831b5e19fa209cdc113fd0c9e20980950ac2157c2aa85910b5a0c9c36b855704e10c9e19385cf00b60f341ec832908f6350a193c2cb00ba016410d894d14b20bc41938303060210540e8819f06220ddc00746d7932a173c02d83cd07b20f4c6d385d516b2369c2ea84830dae18a43e98b1b0f952656169821b056e0bc458a8da688f710546d54413812a16442d685bb1b4e104c6ea88cf0baa18ac3e689b90cb20b0415b81f108f525361668d7490bf1fbc1ce87c78f6e16c2398c953127d1b5e360853f08ba381a2abcdb3123111e608882ee87b70c2c1868c1a87570eac6f443b3801a07f204dc2d9128102562d68da7012a164404d83b317b616b408b83db0966354c46743db9b5a250470a8c7e876716b404d80950b220ecc6d6894105b217544ca8557186d0ece2ea84b30ce21aec1d984db1c410ece4a68c368137026c04a80270ada097c467409b8b5a0254013856d04be175426985910ffa026c0d58199128219c46d686770d760b6c116805f0c5610443e583db13220e9c58b8388813715b412f87fd0baa134c0db82230cee2fd452c84b30d8a2d4c3fe81b70446296420d837701360c0c180800e87130afc12981150019097e6a981b51281026e0db821d0ffa026c08a8e2e84172b7415c40958b22025448c891b041615342a787c7148616f44dc87b715a6217c246839d0651082e46980270ada06cc6d340958b2211942ea820b012a186c2ea825f122e2f6c2de8e29129a0bc42468347944a1a0212fc5d50b2216b430d862b0f96264434082f11c5230da105c5d50b221194105809589b627fc3f887ef0fe61b244ef87b70f8a2b9448b80950b7a342c2d885b30c0e080c1ef83b3068e1b5a105c25f004e15b40d681b50b221cc448b85bd0712185420e820a8713245c71b87c91c6638dc3e4848d071211e432b83590fc60dbc36480948e6317542c889950e6138e660a843c9c6f045c1c4894c8e6306b40d985d51c6e106c20e87311ad938de0d981ad1c5206d42ea8e37090a1204088805f07522d4a71bc591091a384c31487cd0f9626e44c889ff15a6370212fc5ad04bd38d620d8e33890a120408883a900bd38c6246839d0901097e2ea85910826097c30d8c37022e38a415f82b909b607c416089ff0fe2277c31587b58f6a245a61bcc3717b538a608b894d18fe0ae42458c151c2604fc1e584d8986f153c2a68b538f2a1cc6027878e84bf164412f84138baa265470a425f9c5216443fe85d5056e0b0461b888d117a245c50485bd0fc61f745a987b50d92264412f825903ea02544ff86810e62104a61bc2c11baa164461b4e2f839e094c007437786ee01e2714c0270ad93856178827081371ff404d81b69b3b0a4c6ce4bc180162f0267accf509b1384e2588e129bbf12bc21b4947882a004408b894d01620e2425b81b51b7121fe63f8c1487570eac03c46918756003a2abc1170571100e02e887e8713122c1e58add070b0ae415e824903f9082e5ed861d0ada106c0d687c881f3088c177409b84460aea04aca8f1221009e2cf802706c20252013c5a9004e026c07c89410452194463f8479041508a6328847718fd082e11480f906d60e241c2809b12820b64328855704160f542468027128e0adc20181f71bbd08a62d482288ac72b746d842298ca2158c1b5820b01360f54246802701f2250425f84b305b22fd43628229070a0e2426986911bbf0d84328835b0b221fb470a4691880611e463f40f981360d8407c836b091a0d6c2c886911bbd385670a81151c5201d270acbc1001a3852716c1bf116938ae10f82529c0336e410b8e0092b3346415d446f85b22562105c3610136009c04a83d508e60864238846f041538a60fc82be9c4f10042fe4e2589fe140c00742299a3208a402f4d1d8c463472710c62b0f9626445878daf0d05380656e82b69beb136c550422983ee08a204dc361013536ce17b88ec9b5f179434d4d118c3e1a8a105c5570c39026e2d480950ca2082c2ab861d0b3e026c31242a78ca2120424283c90222017a04dc0950ca2082c2ab809b0c3a158c2cf802706b6164415381151a22120428485010d1e376c006867116da0714160836b1b7630dc6ea4d11854e04442ab856307922cb402f807f161707e46d9409b812a082c6ff8beb06521f242cf879509b6164404d8b0b0f8d026e10580951bfe19441ad8591054e142c08b811106d60da404d8d1100bd369608a82be9a230b6433b4d0b9b5e27fa630c5531bb6072c006419f83f2067a5eacbd51229082e2d4820a97ab1a6c5ea47b58b7a1ed4504438b80ee01e403a80728417)) (q (ReplayFast.packedGroup 6 0x282e22d8a0a9a8f12844cd89b91a8e1812757c5ad170d39d673a88de9d3f0a5c63280431d0307bc0f5824103a539d673a88dd11860a541718eaf11ae3a0474f88e29d5f0a54753c5a91d3539d646e88c311b6235443a880f0692136c75388e30bb60bdc34287f114261b246048a99088622741b983711cea255445885950aed3a9e46a834909b6187c7578ea71a813abe46d8abb07fe2272756c7f114263022755c99f11653aa64aa893e9587266c4dc8ac31d0d3a9e3558a9a9d4b0a7c7364ea1854a1912740c8db11c6176c4708d41151216a47508d4a8c830a8423086409cdf002c0078e6e9ce3187c7384e7588c2010c2d783f30a1e058c0ac8b6a9ce31aac6014e6f801a005a736c5ab0c8939861e982729c6b19243fc43e387da0f8c3054d5f90fe357a332c66516ad37ae3288e3494a31944714499f8b2a37aa3fcc6bb0ff229444cf4c55811631525adc54d16b527a618e89e89ca7008c7404e438ca231fa6d6c64b1b591fae32787ea8bdf0dcc2f74d5f8c9239b2337c5531abd1996337866490ff39bc54d447188e221fa1bbcde506ed380602e8e009953123c65440838c46020a523c2d1148d37a635a8e429a0b141c682415b8ca2056a1d5c64d075511be325846e9abb19346f44d319a622bca6a9c54b1ab92ed61ec8bb49347153c4d14a2f882a28ba552c6491549261631189849a07153c7384ccd8a02398264bc6491ce929663288a5885c71924171430f8c360c3a5f6c64917d931063258d5297e70ed46664a758c46340a004c2270011146614e874e841f31041af4207840e083c53a85190c1d27860438089064905be0b785208bd3278450444878bd207042bb434991ba397c1a48bf3192e1adc72988c311c60a6c61d8613170e236c45884e7037e121a729c349192e1adc5f98e5311c53a8e465889b01923022729c8db113a33662738b651515121e2ca8b0682ab19242598e53152619c41138155167a121c1754c9786922a6c4614bf386921aac3248bf3192d2d6e2b38b5b06b1207663281b303de07ac13481d28693397c1a488c3052a336440e4e8f879a159a40ece5f11860d2414a8e9b1d1e244c48d8dc11d0a19fc3f88963142623ec486844306e20dbc430882b153222ac61d84610c2a184440e839106b624f421184270e06128c0534e9d8b2a22e2747ce9d1cbe0d2446188d7052a3a7c46d8e8f1d43184c61d4c65835a319274fc8dd11b6227427385db16ca19fa74ece5f0692230c14a88e31d37187c359863e9d1f12846a5898d15110d261a488e0956f117c55b434986923a3c46e88d711c63a6646a82f70bb61a043f789b903ae1edc3f886c9108a21d44078ad3095216f450485b305861bcc5338735127a08d41b8857c9d2f26b414c8613170d328622f829b0c892a3e2a28a8f09052ade15186448693238446e834911b6350447184e711aa16f448e43498c3e230c1a483ff853630ea1a4ce5f0c3e0ffc46b8d410c9a22740648ab70c36107420d878d035a2cec2b5829919d20d6c4588349084606fc31d87771a2224e46504ab79cbe187c1ff864d192e2adc31d8ce906913a5630288ca87ff193440e861b14a609cc1fa8de086930e641cd834907fe37866f786a8956f19346f084850916100c1e584d9156e04f413f4e938a9a159a748c2a318753a3e72f8e8d8c3e1ac464d4bd18d7a117c5e84e8b8c3e1ac431e4e6386de10141c84de19d1209fc1408de11cc53a2604b812f01793a1e4a7827e97f3004c20e80290915121e098813706ae121c1f78544953719245fa8e750009055654984b30c922fe44cf895b07a6055454d4e538c921adc2598a930ce200141e683d302aa394a72fc5a91cbd3a162ed891a88eb01d403c807708e9325e30f8d11192e1a7a741c2950c813a0601d80791c2939fe20a84af08a210da73ec7f10d9229b273dc6e3151536be6d7878a9cf3066401c4e7780fa016c25883a715351df63be84249ceb172c25e86709c7f325471f4e5f9cbe237a739c30706122f02738c5cd035615b2737c9410cd206d42b64e6d99a61b5c4e089cb0ced39ae2a6861c9cd312e47254e678c9a1ab42598e61192a39a430a841d15261a8c52f8e670f5539a625986ad1699399e1fd8482832704b40c94def80fa37ba732c373159d398e111813100bd398625986ad19922d3272fc5ad144939761ff83fb06b201e2682c6b51a09396e02788be944b28942e988dc9cb30dc44aa4e578a7a0412081c15702c2040a72ac26b0669394e02d83d915353946326830d00ea38a620e8e289c9f0e9c02f4e4d8796122a725ca551b9a334a724ce45115121fe239887e8af30a2c2bc4a9191de243472288aa88eb11d40078a909c8f1a441d64e4582ee2b6a721c501096a062c2a246d780b21b5a720c939051d38fe184850b0d4928fe51f87b89c7b05140bd4e3b9b6e334a550cdbd154138e622b84369c67139c6914e2f8d762a4a710c3a707520dfa70ac2730725382624684050a81381e2528656930736a44c182829bbf12c4208853e9a4f115c6934db384920ae254dc4811536121a6d7c747051d36ae0fb82b698e7003c6394da7802202f2514ca290f990ee611a83b89adb0b4c704415b82b6017a69ec0050ce9203617c880c986f021c0448322952b002c54a4b59800a19da275c4eb09da24c437684a7058a196a27ec7d70dc2) (ReplayFast.packedGroup 6 0x3a840bf807f1a4a14e42988af304dd05fe0cf818300aa33bc2d481d102fe14d20cfc18300aa16a4328819f00f603440e2841d022e02840608db2838b071429ec54d0a9e01da0e2c07b00fe14f403b81c5034e376a29ec3611d76384c6f584db11a611ec3f88a131532226a177ca99113d067e02a818319de16a4328817f183613fc528853b03a60bbc0d38d0b056215ac5b68369033e017a29dc54d0a9e01e2177cb3103a50ac668587d883a70ddc1b0807882ff33bc2d4865108b6140c08a8a51019e059c0bf8c810c7a14ec29e82711c320da471083908307015467785a90ca2074c0c1807f04de004c08b8db318fe0afc177805b1c260eb4158426f8ca21f846f981fb056e0afc13781110fb215a26f9cdf30ec9060e22d85a919de060c0e8853499df12cc75b4535983613fc52886510fc233bc70e8e4306c20da42b2853500f1390e419856a9c3b20cc2b44cef99de15ac2b38d0b01f133be1b0836900f209bc2b48535833e173a137c6510ffa3b0407c41838a0604540c183c71c86384a0e9c5a90ca2015422d8043156e0a8c35b81d300f6041429a8a5101a602fa0e9c26f03a6069c5b68cef03dd0ac632881fb056238742444b5f96be1a0a76bce131bd53b563288ec9057d086630a865104321212764caf303f607dc6f580769d6f194435b8eb70ce93afe75d8567079a017a2b1c1b50ac53aee2b582250acd28b62ea8a2c878f04543288e190a820f1c138409b8ca21adc2598a930136014c16d8d0f07a6256c2a2853f1c32117c0c740e78c86039c1cd4ea7860a1a8a6fdce890505370e1ec85ce8bdf1ae42f74db39b660af2604c399072e0f3c1394685931a37c43424b8d80de09ba435c48b10d61212599c52313de274a060c13b01812c763d3899e954712fc4a089c117191f6611382ee8ccb0c1435985ef8cca014a02ac05518120a5475380551812189c73a87ad0bde37ec47b45ef80aa0b8c3138e7518121eb459a81ad036a0a54165827f0ca20e1408b85ef148a028c6e18aa3103e2154442890f12ba22e43ec85bd166616541a0854d08360ea41b18b070da20d6427d83e90df60dbc17e8b1c95471284212896301d117be489882b1236370444888bf0fb617bc5518595068225545834e3393aa2efa604c8c7119a232c02a82e31812187c35988d1173e128456987e30d92267c4574c0980aa0b8c3138e751b8630245b18dfb91ea22d447e859509ce38b45834dc3921224544898dfb1cf5302602a82e31812232a551caa313a5302646985d509ce19fc3f789b91d9126961508c3a87f306cc6e1425f8ca23afa0f3cebb1229015602a8ed51c6616a42a7854d0c36189c73a8c0904be3b5c0f389a5053609dc02e840306522bcc1fc83ac934b153c2a6861b0c4e39d4328828104fa31b405482d31c6e0da4431856f07a631aa0f3c1170c3e19446e18299134a0b4c71b85090a161a5c00582bf047e091c0f34ed78a9e153401180390fc20a640f54e339daa153c30d86271cea302402a825f03663b5c3f0c54f0a9a1f6c3c787e11c661e5276bc1b50c3e189c73a8651022e38dc1c2850b04f602841ff80d09dab189c73a8c0900aa097c30f86511da2187420e8995035a16a46df4d0b80b6342a6dfc5690ad60f5c2b18d0b80b2173a4cac41d08361f6c3c789951c661f825eac4a1157509de3288e37022e219c1c282770141291656e865100be04441c240558c4e39d4604825f0d8636fc5228bd51d76015447a88e5116a23ec27385bd0b2a342a75dc8f112362304719c5bd1b9f174c5f1c595133e1e9c54e40558d8636fc5228be311d20bdc02a4a4585323b443098a4497c736fc36184e713fe1fc450986c917c6184c522829917aa2a644cf889897c7139c4ff87f1142617546df84e717c62a64719889e9b7f1b0c75d4055921e373c45280551b7d3b4e14d8dc49da316ac14c8b869c67139c7198abb0fde22ac2d48d469b8b2b74636827f036a02cc02f4a118b5228425f1c6c31b8a12844778e851b822f8c3f88a13153222ac75dc5a90536284212fc65115360b5c75d8ecf0cd212f425f894104be36c4636841d022e296431c876103ee03b6076856e9d9f0b5c3288c411382172c2e6811102b61d8463e81fb062a059403e83569d9b15b4013856898133024466451b891a0c7c19182c10a36287c33b4c098ba63022614cc291235302660488ca9a4731fc0fe4c098c4e39d46918ebb18121f8c76488c69d970a9431f4d2398121fc46914ec999862342763c2f304b60c8a691c9d511a52f8e48d8dc11a4504065f185150201302660488c49aff187c7484c09942635fc46588d309ce302422180c306de16a476485951d8e22ba764c6c91c06284c46584e70b52110c1b78c0901863b1e75182a3008611845b58c69073206541b4807d04e535fe30f88711082232c6bf8595115e3a4444d817714261b6c38880c91532112466080e109d215cc020828f0dca0bcc37b4d7f9afe1b247014d7f8d92232c762861f1d2207544058841113605dc38880c9127a35fc0704ec586e215d2761c2f30e253b0608882be9d7f142c75ec30d0d45342e1318d0a9d771aac75ccbf51d6f325c6874eb582e61482759c2f71b7d3ac612d860881371944338809b0ce53a662de896d10b5288622d8a2086930d2428088dd1186235c4718eb11d322382758c6b71535))) (q (q (ReplayFast.packedGroup 6 0x1fc03e809b0ca218841898199062a2db419582b10ad1134e07b80448807103c37141e183c20f2e2d180c083c3059c060865101f2379403f862106260c44245811700f20df42c283f5039a188422d839903c2190a07cc167018203e4127c6bd177104de3108c9a81f303042d183cb0ca2030431080f9026e318403d81150bfa0af40ce8586826f06640cd858707160ada07cc0c10c420f2c127816708b60054008809b01820cac15885690ace06ac07c83811c2604dc2a043cb8182168c06086210ac6093c67f83b38ca2045c1d98af283a72e9c1ab805b1749059e32880c102ce01fc269861b0aa2154c03c811715e6122c1e581d3027f100c26c81fd027e29620e9c1670ca2134c30d80c10aa6154403c811709162bcc1e5807f00fa074c6878a59170a2d5c18a44d382ce074c17880c10bf21f843ec85a3018201fc03e86210626071c0cc8b3506f602342e883f515560d6c61784d30d021fc44b18a1311a2232c74a84e717391f862fc80c10c4235ac3ec853508ee194425e89411a1e07e415e45f982ce01fc06086210bf20fec18883f719ad17e60b38de5018218842fc86510902122c2018111022e017c03c836306fa0d623ecc1d31b8e059a2fccde51ad5059e2fc8166876739343f641678182168c0e983b302ce0304310807106061b0c31e838b049e161c1c186918332293a1d9c0c10b46030431083b30ac7106c20e8038876719444b380c080e309dc03889650b0d059e060854b0182168c0e980c1071618842c38071022a059a1c5c2510bf9059e06081670ca2067415e8d0f097a094a0cbc5b112b21a020b3c62102ce065c20d838a832f18846b54167883a35aa067c0cf032e059a01cc0390076162a0e9c6510182074c2f785f907661a442b146e386f62aaa348c07f080618842ce83131b8615a42b3819907aa07f467a45f98a9603022b1c3b30182158c2d180c10ca2188419985fd04960afc23b8db48ac703040e985ef14a218841c585a30c420de412744798d7226fa1d9c1d30ca203043108af30766158c23c838b0ca211e457980c10c4216741898e7916da15ac1b48d188767030430d85510aa60ecc2d2828a8ac703042b1841b0c422bcc1c581d30a6a19442ce832b066626942fe824b056e0b0446988d114121f8c5098ea28ac72bcc32880c10c4212042b18db50715158e31083510b3a093a29ac6b900a5134e47e890f1a6e246a23cc07f00fa106c3488480849f162c2c2824f0bf90ece06085530aa2186c3288af3090237fc01d87ff15550d262ea890e866719442c381cb033a3694612428b8ca22bcc2408dff0076008c3ff839484ef162c2fc858483a703042ce854b0c4209dc3618a510c7e0a2c189837b1806074c3ae81991b7e0a92145c0c10b3a188413b86c30c7e29442a5865118060a2c152896708360cae2ce854b0c4236fc0d6838a851709dc36180c10c4229442ce854b1a660a2c2018dc30ad2159c0d3836107150a2e52880c10b3a152c328862104a6045460d81830392255c240858b06a201da13bc0c10b3a152c328862104ee01f403f831306220dec68b83f506560a2c5558af306d2074c6878b6c8657152c55181c71bcd0c461fd83f70b090a2e32884bd1a1e34aa13bc0c10b3a152c310826f128208a46b5426f8ca2094c08889c11482159a129c48306ae0f2474740c181820154124c61f0d62116c4e1421f87ee0e420e7c65107120adc15f821f08f1030602a80c10692230c076c6bd039d030602a80c10d7a03b40e7c295144103b602a80c101da0c0435e845b1d4a2884445830106060bc4195840f001e00340058a9501261654188419f8ca227f2076c05501821af422d8ea50ca216a45e8804501da13fc2818d25082214cc68c833b056e08fc10a83b281db116c35e85a90c7a184c75286511bbe346410c82b702221ff402f894d1869030606081cf033e015467780ed1a16092456e85cf0ac6086c52c424980aa03040cf81cf01da16ec67781e7038a16a4178865108b60ec4258841106d20f34137839106520c541b7824900fe18541bf84810682136c14540ed99de16a432882530c26186c2a787e107fe282c08b827705a606d46d980ec851718cc3f887ef14261b244dc8b5f0cae04ac29a844d051615f20e7c19f0182194402a845b0b5233bc26983330c26094c365841106d20e6c02281cf03cd1b2e56e8d750b9d094e2b48567035a06d41b48a44839f0ccc30a86130b52194402a845b1da60a6c02d805d096210441b48c65045a3afc2b38391039e12042dd886309b6389412981f10baa19fc1a587ee8a6b208c42c888911d60b0c49d43c78b2a2a72199c5a90ca201541ff8a0b0492004420e811718fe09da124c05519de19443f0861d132a06b46df41c59226246c47788bf145a1b2c4cf419f8182015422d89ad02ff184c768410394262a62060c17f05e2015422d85a919de030446888d303a218cc24687ef04de26e418a807f049216f432c82c114b21f846f980151bba0dfc0cf81ab0222017c20883690721030602a8cef0b5205fc178845b0206234446981d1091a09bc18a80d10492060c0e2811714b20304050426f8a06055c1e341d18dc618ca0cfc6511b65060e03d807f1bc6069c199410388b6010c1518103062a01fc22d85af00862adc1518e571a4905fe02a845b0b5233bc0c1819f008a) (ReplayFast.packedGroup 6 0x112c15d8c150976123420a83b30322184c133cebb0b221a9a0c8c7eb192a17ec3d5885703221a8c75d86c70b5a0aa4133444b857612e460a836b1226174c72d82cd836216b475d856f0a9e1534004821b14b21f6a15dc64d0c462e920b9c415090a2bcc0888cee81f71934186811518fd015e10f80fb00ae237a0b6c5ad10b622f43dc86c9133d015e10f80fb12162cbc1b5850b082a1934185805712521b5c0b988a90322334c58a86df1046028c48b89110b7a174c0b68e4511da0b2c22582b682db1c3c4dc87b70b6607c43df82b680af087c07d8b2f061611c410f80fb165e0c2c485836b082a193448f8cd30576115c0518c1f03e222a4244839d104636cc48882c10ba61ed410f84db1c0a23b40bb8adb0e1e1c443db87550f3a015c2da40fb86d6142c28484db01f6123460a84b7097205b449481b502e60b3442b8df7159a00242b785910c521f344dc8ad3113a24344f588ee90af15342a7854b0a7a024c53087da859b06d475d856d0b2216ec31487cd1372195c470417388e612dc60a864d16622e9c1698db308660b320b6c0fb182a080425c848d0a16142426d817312c2215c005822b0c5a1f343ea89b90f422b4c4158861121a05b445548578a16142460d836b0a7a215c75d496182e603ec25c84b7091a0dac20a8457087602ac166853d106e215e2c8862b0d271f344dc8ad311c10b362858509132a0034729417381f6142c28482cd183503ee1b5850b0a1210543268cd302e61b5c58a86df01f636dc1ce87ff0d2e34ac34983951d7e153c29e8a508d27164431487cd0f6e23842de885b11b903ee20a81730a16247c22b836b0dae064458a85090c9a208c07d830505961eb415b844b012611fe6e98a94889714f411f861d0d1e0cea07dc41502e6208c36f891f08ae0dac58a86d719a6028c285850909b61934225830b0a7a03ec23f82b9057e09ec4b0856c889731cc3d18693011d03ee31687cd0f961f544dc8a0f13ca2a441858a09058207ec15b807703e203ec1b78a4b0896229a411c54b0e7d1b7e1b58b150dae142c2848d5f138214f46208a0682e7230c326841506d6334c48f8457183e122436f81731b660b0467a89a08dbf142c2848995001633fc1d646978c46167c64041738c9a10541b58cd3123e115c60f84890a122fb434781730d2e39ac1d646978b96215a349c62d02ee1b7c3ea41738c9a2fb434b836b057607c420a8cd3123e115c60f84890a161a4c347895702e60e7431687cd0f6e21cc2dc42bb833e0aea0b9c59f0a96354c4118d1682db1474290817302da2ea215dc415086e334c22b8c1f057534de3e98953159d34ae1a8886287830f041dd851c9a47188c67248578c9a215c59e867699ff016c1b38cee99f715442a9807699eb26e4678ca0911a133be20a843719e2334a66bc415090a307c6694475959a11d2028c1b500a132962a781ab0ad1326e4e0805f0cee088c2b44285816e0a120fdc00d03f6376415b4c93852e2e1a42bc6af10ad322e311864d148932062a58311165a159c6858ebe98c315442a98074986b22fc54e88ee8abf157c0134bf98d3e0c1c3634ba781622cc2166c30b08e1099e166826706692db6326848115e62db23ecc6230aa21f625b6c62316d92e9620a8ac696db0c442a983aa96bf07246c8421f843e105422a8d8c966b0de41c84b319b720b4c10b82bc90870d444214a458be637824dfc4150026045c72880d115e610cc05049958a12142c007421f937e265435884150c9a11542d4836b106e2914284853b022e122c3ff821e95b31e9c1e34ab785ea1c4c6454a518016003c01149bf88aa294472f89950d6226fc30f84150c9a309c1b58a45106e12dc21d807d1bde14ec6e68bf90d5129464ca86b10a1216a4522c41508aa309c1b58837096e295c1398390948311544d64a21853235b215dccfb057527f6326850913e1270e1838d1c937f1acc4cac61f12cf16a44bf49598d6e18f20aac6b702a9074e188835104ed04fe2fe8588819f0304310865100e604fc03e850b061a045412f8c93194a1aac71482b903a60b544b280ce827f03042d18073027e14240608621066625624b2c29b16090cce2a9800d1bb217d419949598ca20304310854b0ac6259a411c1c90ec90cae2fa807706f2210a09fc32b00e61944060888b027e168c411413f81821944039888b0022107408b8af30016122c2f983a7165204fa445c30b1309208e06088230aa601cc310800d0be60232411c0730ca20304310854b0fc11fb61e882728fc300e43ec8071130a003a3ecc5f306fa1612195c0c10b4601cc65286510182140435889f106163764007800b0c42152c01c4245848e067a039c0c10a9601ca04dc07b09b1024656c867e80e7026c03981650182024403d807d0bfa188419540738182168c04d8651018218842fc807300e2059c70f80c10ca236d40608621013617e412246e385ee23ba2fcc3fd08021612195c5a30665024606085a30656026c42580c10ca2024404d862100e604540b284d99a460afa195c0c10c42024404d8503048b01c413b807302ce067c67f41e1848a09042c34167848e092c2c340918182188404d84010121026e060854b013503e603b80750bfa168c612409b8182059c04d85a301f104de1148e1281f31af409b80c0813703042d181e1002a0044060816701f2)) (q (ReplayFast.packedGroup 6 0x164c2cc84711175083e1858145063208b412582390ba207ec1c782a7119a0c2c11c86290fa61f1462c89531d8a1f2c5078c570f9a266c4da822b12fa232c080c4e90e0224c43b1820f02022bf2153c1fb0c521f543d0838f06161f343e98953133626d43e58a0f088603f40a28319045a174412582391a762332116ceb9061601fc32686a90c2618541d985090cda0b6c33582d91d920a9c552856d00ee06641c481a704591426326850a83f707ec01c838f11ee23e40a289210a11142e0c882671281142601c830b0ba601fc31487d312a615dc284824b033e14f42388e2c8a130c2c03f80390c9a1aa4716861308e316b4551826e88df0dc4238438f828a193431189850bea09346a941458a1614240a2800d132a002c01d838f00720304122c61f0b3a09121c7c1450a12142c1c78093165e26542858509001600342c989270fa6254c01a801909b61f2c507846e87c3254449f438f828a142428589950667188c195c00b001a00ec037897481af12843e687cb0faa277c4cd8a0f0f422d242128443088e315c28e852107c2035a0a2c0390c9a0e3c0a280c10d66270a0a2c38f09b600e423281450656244473a8333069f245c47c890b1b7616f466187e30fca284c3dd844310b60dcc4b6432b828a0e3c26d832b069e0f6c23ec59308eb242448983f79376330a1edc6290f9a1f4c3e587d512a6283c3d08447088603f41a843779986244a1a8c99b136a26e41fb8cc30d26244a1a7ce05071d0cce357830705a20ddc5bb432b8072119440b887d11ea23dc49085d3131e0dcc1b88e0511f6249c2de87cd0fa6277c4dc87b70f8a2d245698a090b622bc425282090dd505161c78a750c46142c28484db028a0ccc48589170b7a128432b87e314260caa199c62d0c46142c28484db0f96283c195c44306de167c122c54b04ed05160a281fb8072235a0a2c38f14ea193431183070a16142426d8351028a07ec48589170b7a128432b87e312c6284c21280a30b3e0ccc1958117185a02820fdc62d071e17d4311830709b61f2c507844306de0d3c2cf832b048a16220a2c039071e29d43268623060e142c28488f916c623ec45a85990c521f344dc8a09058207ec2a5859f02ce067c19540d7828a035c31b438f871e00e406085f50c3e11f21c7c50b007219341ed858d071e244473a830b06a211d42c8859508e622f4309868f036615a42b58eb906d21b2a23ac64d0b1a00e41c78e7506160d4447c891112160f6c28584db08ea26e4239868f1d72330c48b44738c9a187436b8bda871f16341ed84db08e616442c98599117606cc31687cb141e3a7c1c744738b1a11cc26d86290faa1e8407e83db04561a5a36bc117033e1d843638cf88d2f18a43e58a0f0886111c3e6899b136a1f4c4a986930c521f543d087cb141e1f4c3e2890911d60e3c67e8697080e175c63c860d117609540d985ad052e1d3a34bc6290f96283c22380cb1532315c22189310df61c143b380a706ea33dc6e844738b1a00e426d88f70ba6263c1b98371124e21f440b87d30f96254c50784728d2725f41b88ea88cbf23744be8ea88b1b17d4311847d8c9a152c6a981cb1bc618721edc3db119d11d62e98b1306e20dcc44688270f061ea4239cea9088d0f6e1ed892307b6136c31487d30f961f544a98a0f0f4203f44058873119a3b1469c8d1288e30dcc696444b889623aa1fbc90907ee2ef2237c443088e112e49f83f786e639621edc8c30c9a0c2c1a888228727289c3164377928211cc237435188fa257c6f1428b884a23d210fc28b091506ae0048bca81f72fe435440578b5a35a201ccc5306d6087c07d805706a21b5c20a864d0072397c0d586131d7e3aec60a84808357397c36b84150c9a255c0d58c15096e06d475d856f0a9a002423a41ab882a193424281ab1c9500e631186970b3e152c4ab8ac9106a00e21a8c21f01f6015c20a864d097226bc73483510356184c6af43518c9a12e458a8e6918c2357a10fc36b043e233c02b864d02da03ec25c848d0d2618b215dc59f0a963aea145c3f706a221aa0d5cc9502ba1aa20b9c29d1475046602d83a900ea04620b6c4151c72335a07dc057043e1054326817306d6251c15d86d706ee03ec240828b073a2f6c48889170b7a05b475f40fb86d6193460a84b7036a0b4c07d8267035636e40fd800f0866394a145c05702e60dac15d864d128e1054240848519a60454145805d05a6099c0d58e46851704542c683a7079a0a2c0d68d0c851737ac03b87950516174c2d6804f15290dde25c89c11881099e1858daa832319347648cdc82e7015c10f84150c9a0dac0b9848d182a12e415d8191122e24442de8ad30ba61f8c3f286c90f76267c2d888bd073a16b42458ebb022e2f6a0c8c057057619341b58173182a10540c8843b04ce06ac08b80ab09161ffc1fb8391072616b4022426786d6015c3268173089616f420a805707660644326836b02e6112c25b8c15091a099c59580fb0b2218ac1ed87cd1372197c16082b703f607dc0078e5284cf105402b83b3032219341b58173089612dc60a848d12ae394c2a682668323015c15d864d06d605cc25c8c150976123410f845706ee06ac23881910b76184c4fb856d0b5a1ff411183db056d0dde22b8011137d06ae03f836b0a760ddc75d81ab161511c622b80570c9a0dac0b9821f0972) (q (ReplayFast.packedGroup 6 0x81a114c101033e234447081450c4603ec3f582cb0be60e3c3cb420784a6120c1ab855f079a13645ee82be8347067c08080390c4603ec463820700fa068a103c03911f619340a2862301f639bc18486a30a96298c246859f1902094c5db856318ca06b41498e890661067e01c819f040e23e4080890b08de1e0c4888229122e12842328cc30fc61f944b187bb1d32108a1edc56b07b618720cfc207033e237a237c917007223e41f0c9b919850f6e0d68de4871f193408a830d05710b260888e4e84df06b42b1420780720404103826f0b2611d4490426f8072040431487cd1372081c23281fb06ee09bc31487cd133626d43e989530f8a26e42e98acf041a0dcc48688e90b7a0a1e62a8606840f04040cf88db0072235c1fb88e0833f193408086c7028a188c4f880fb04be081a080ce050201014654d848d128219a40288afc8203051407d819f020200e473a8287122223b448582c90e1e1ea44cf88bd119e0b5c1c742c987ba01f401c8e75122223b4485899b119e0b5c16487870f16254c37e899f117a0e3e0d98ceb04fa028c14b8e488593233c16b8039122223b4485820f0592165445e81b319d609f4051829711523a240648e450ec2112438682f10ae639021a8c1b3052e09f2164c8cf11da00e447c890b111a21744138653028a0b241788351023a128c4e084251882028c4a081b519d50d462e983e10f621b2437087c303fe142460285bf04b61d3418f42c99d7200e447c87610cbe044434689c108e611dc62042878bf60a1c5e0422986e60d42080c19f0072040446b8229045b164c46e422984de236c46e820d8c521f4c3e285d318b21f2c507895312fa3b1449f87cd133626d411641ff84c23112080c19f071e0b5c08085930b3211c447588bb0c5a06cc3ea8ceb04fa279405182971c8a229a080c38f033e00e43188a390fa61f2c3ea87c512a6283c4f2822904de11f40ff88eb10f2174c762893f12fa0704080869683ff00e451c86310fa6254c3e58a0f0faa2794114847d0f8a07fc4be846e83ff00e451c86310f9a1f4c4a987cb141e1f544f2822908fa1f5c37087c51336194c07d814511120f6c10783dd041a07fc65785090b7e17043a680c7063d07fe16b82f10a161d8408e8175195a045c0ff81b31b51083631887cb141e083c44487d70dc21f4c36e87cd133600e451c8653028a19342e885d912621bec382874b0dd21c9432f82f1195e14540e18bd313c60b2401f820c8a2b18c43e6899b0fae1b8465787cb141e083c49c87d30f8a0a3c36880c9014e149c6e8848d093e33dc30080c70a2a183a32fc7611b26044430989c118821234625887e88fb0b5c484888512ba37f45de8ec512fa06cc4a88ceb04fa028c14b8c63114908a616b88f511ee239449f8e2d036608a2237c5d318b211ba116c1c112aa08b21c7c19f12460e3a1edc5fb050e024a1c7c19f028a18b43e989530f960e3c4658a0f18ae1f344cd89b50f8a03ec1ed83dd08fa3164466846f959e3b1449f81c108dd0f8676283e08a1731644da820f05e624c428485bf1791142662c89b50c12181c65880c688fb067c43943db8bf6306c143c64d050d0e3e01c88c6850f045418686a90c2a086425e8484833f38140cf41a38be6345a0cfc1a3033e237a0d1c19f03462352103c54b0c46002c006859f0fc1068e1c7862d0fae1b843e58a0f0fa61b743e2854b0c9a067c0a28623148a03ec46d884510ea281c461861d07b6106c20e88b10f1a16640d681a313c62f4c44e82c10506028c0598dd113822aa20d1c2630b320a1c179828903b2111c1038c170e46068a1edc54b0b422a8c63d8253021627021c7c039033e235a1a8c4e5088509be019802f1391067e31180fb033e0c3475c86951a2d02362a9808c849b154c0e38312845333ac13e80a3052e3914450419f8c46051432686a90be6067c30d859f04de08a44a0419f8c46193456340fb807203ec06085f5028a19344c2824d0c3e354a07dc22b007211940cf838f01f624441a7c91711f2242c446885d069e36ec66185bd09ca13a43f287010f761dbc5f9885a81f7193401c8145033e0e3c1a88e5f08ca07ec23a822b01f617441ed89270f9a26e466188da87b722444158861121a164c49387d307b61f144a984e51d8a040207dc0fb0c2623844d08d4711b50e2603f8ed5090204445968ebe86a30e240cf838f08fa0d42238c59312110d460cf838f06160e2411586290f9a112c31487cd13720ddc31487cb141e1f4c4a9897d0ba62b3c762835088971edc4dc864d121a16f44ae844b0b660b040f882b688df040423743518c521f2c5078c570f9a266c4da87d312a61f1462c810106a2111a225ca0912190dde1bb89088713067c1c7803908ca07ee47a81fb11f50a9e2bc8cd4841f13a466341fb91ee21f440b8921124e16f42e987cd0fa626e43db87c512a62b4c504885b0c12181c76284a5094e08241ef86ea833f067c0fd8e0511a907ee0a2838f033e07ec115820f11d623a443c8849102623b449385930ba61f4c3e587c512a6283c4be8acf1d8a112c116c101088d083e1688508833f0e3c0cf88db11ba00e41c781fb1cea249c3e58a0f18ae1f344cd89b50fa6254c3e28593045621d42e9897d1d8a040432f8446833f05140cf88cf05ae14220cfc30b06320e3c03f8145045a092c0cf853d041e) (ReplayFast.packedGroup 6 0x299c38383890bae33041d985991162073c497835b0192029c21343b3958a2cfc30343898b7a031c37b85d9054f315430542878b8e333a138c9b903ae1bbc3688371054d0866103827104320f7403586b50072144c2328287071223ac43c88130b7a164c2e98927131e1f341b889b90f6e2b4c504885b0b6612ac25483a5040a1daa1c4c2070b7a19343168b890f9a0b043db83890ba21a546c34389807201ac28982070d6a08641ee8271050e18b43e689b915a612a42de8b89058a3534280864d07120bc417982f50d5215fc30a82cc8713060c10c807d040e00e431687cd13722b4c2468d31075616f45c4806b0a261ad41ee8271050e12a43e58a0f18ae266c4da87d70dc224e43e987c5058a0b046a68653186e1bbc392853b18aa0e242c885930b32248c45d81ad071f36a46858c7a87132dfc3078b270ba6176406381c301960a3a143c81711ee239449085bd0ba6249c3e687d313721f141434271830609c410c43738be6188c68b434f98aa2c9a138c5f30c4601f468b421980d61ad410381830a02193423282710bf60cc4186811504321aa2198c00b001e00340478093003200ac31685930ba61f343e9898f1a9a254c1984271840e060c138862d0f9a26e4157ca0905820e3a138c6230655081e103827111c2060c1038271055d0b2670984810592121212fc06b0a021934186811504be086610c861509621212157c2af122600e447d806b0a0219341a78927060a38fc3e686a30d4a38a43cb899b0c2618541fd8481091a12c470984231a320d6c15b81f91cb90abe03585010c9a188c4fe86a30f2e0c34470427180d614041388e6704e201ac66681830bf607de03585010c9a07dc35184b3199a0fec6e582af15250d5e1fd83f5151e117429f427184e201ac25981830a0219344fe8eb900162a4c52f848312b60d5a138c06b0a0219340fb86a3096605746eb895b04e1081e03586b50d5a081c1a7c9130ba6164c31487d312a623bc3e281ff0f9a263c430882b08ca0cc62bb837106e61edc36887330eda0ee2103c20700d61ab4470420783060cc434a85f3069d04de03585010c461ab43268207190204dc245434f80d614043568797022a19347148c610c46081c09b861c8663060c03586ad0c46193428086a9061a1e5c17883310e7a22ac468808d0fb201ac280864d1bca01e45b68117015238dc2588b308663060c03586ad0c46193428086a9061a1e5c01c88fb0d6a23bc31687d70dc20bc446885a7117e098c5e98323058205a42c8862d0fa61f14311806b0a0219342a5861d0abe37940d6827d050615b415580a30b7603d43be8e09164d064632682b70596233a0c1c1910306237a133c6530a26073a0c1c18300d61404289864d061e099c32980390322073c18386a30c2a23742c98a43059b16f403585010c9a26e43db8ad31c62216a0c8c2670c9a01ac2808183061e0c2c35186a50c2a092c15b82c1032224442de8a090fca1eec42d88cf073a2b74258848083230644133c267059a2382187c6230bea1a7a166c06b0a0233342fa8e6684cf060c03585010c9a0c2c44586a30d4a184c30a81f71baa01ac280807f07660c2c32689a30b5a01dc1c48ed706c20b320fbc61500d614042598b4c834734dc31541838306237c2c68183122201ac2e986ad122e16f4280864d061638a40d1868d03ee2a043f187e50d921eec4cf85b1117a233c1ce8add05a612c476b848100ee069418741838b1a00e403586ad0d6a144c0c181cf833e238446e862d0f9a266c4da862d0f96283c3e989530f8a1f344dc85bd0b26174c46a860712fa31520c1c183032316f40c841838c9a01ac3568501061638a42c681a30d1a14f46ea81830c39068e185864d00d6140435486150d5a38a40d18247056e073c1228009044e173c1e68480848b184c76641cf80d614043268e79048a3b5a0d1c30b0c9a01ac28086ad1c521ad403f81a3048a3b5c70980771d9206b40e742458446099a0c8c62d0f9a26e403585011712064432b41f780d614045698a0903231234160819083470c2c326806b0a021aa4309807b00fe376c03b8ed704ce07dc715419f902e23ec47b88e5124216f431585d3028b1f343e98b7f1372254c7328c5481f7067c26c406b807201ac06781a31a8200e403581a3019e03ec2de88e081f700e403580c1034619340a2859d0c3e033c46b88e10cae1f8c4b180fa84530d6c49640fb8a96236c302835b01f6230a0fdce111b610466005886b110e002c08c83ac834700e403580c1028a19343558d1113e2068c0ae859d0a962fd464b8253001228c20d1c1a3007201ac06081450c9a1aac4f88244834700e403580c1028a2ca432686ab13e2344430f858312d616040ae863d07060aec4a08252833f0054435419d833a0732080c1bf03b501ae0d1806b11bd03ee2b38c81149e3aec6e181ad0ac61202035c1a3020200e423280fb1222245c47c890b1b760d3c661806b0fca1eec74c40fb8c9a05140cf8305034603ec31186a90be62f0408a8935119d068e0d18229020200e423281fb08de2382114c0390202067c0d1846503f608a418283f71212249c22587cc8453218448689130b2608320d1c1a304520cc4237c3f711b50cc611481a3028a067c31181010fd617cc182854b07ee0cc2195c00f06550cc607d81450c9a31cc08a85bd14e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x151c09c818e8a33028c05b842511f914561d085e70b61143e35e845b1d49143644080391129142e3278ea689ab016426a450192361384482447d819e241a237c46f115511de4f7860288df11bc47744758aa6318467d8079184911ce570891a88df246c6e08b651431112e45588ef123624140bb84e115c6180a206c4e7142d0fde6f888e287bb383c14743db96ce0a3a1e7c2f711cd0ee6477849711c90eae472817711410e9e48d8e850cfd0e763288a54871f37c4340438987a2186c613435789263ad2198c86f120a243424788fa85b3192c339867105b20792188c36f0f090b4e18883ac859b109c47e42c986f20d841ca41ed80be27045a840cd819a07b402f82cd05910ace0548662819b033414e80b3030e2dca157c369073509ae28680390a1d07b60d7826b0b5a14620c0c3d909a1025601c809481cb0acc21240cd8592039414e80430b4e07b4066887706f60abc05480d2819b169c14e80431b3603940668161030201d45cb837901660e641cb83cf05be395402f40e581ca0b4c16441ed839209a40f6432b86f610341ca42d39c1a0b361b4892e848b123c26e82448593010c14e85ad10390ace437848f12090abe14e8043172e0e641cb8187079e0b7c6ca805e84e300e428686a484cf004c069425f8a96296a122c7cd0f961f544cd8a0f0f42108c412851d06b62052112c67107a6152210fc129127508662d48455165508360df872914d9081e35b86730ce2131c00241cf8972310a0d4c27f18da02e4112805e833f144c4838bad09222aea046c6211aa501ae01c88d880a3023402889170072246426d89ff0fe21b245098e35119e0b840358911133e214c45e406b89b600e42a5859f1096389c2218a9906de22a42c48293026e31940e64051811a136c01c80511c6a06a2028c4db007206a40cf808d00a216442c98599180e00e448a88c10a9607dc1488b8680a337d4035803910ca243c47e81cf007223f431487cb141e0b8432484db0b3e01445df8677052635bc4e041f78072234a0e7c20d1229067e26d8039033e06a654f891a833f301c26d8039121e067c01c8915124e1f2c4c88a0f0072245461f84571c65067e01c808d0a96234c25c8649082a0b846af867717d6308c4e08565050604446db4191922604662ea89e6811b136c01c808d12362a7c48b408d811a237c26d8a9f023104de14b8eae823300e4471408d80723ae4362852d0a6214a4767808d119e164426d8599153e136c01c88c10c5a1f2c5078443177e0dbc5cd408d919e01ae31587cb1322136c01c89ff11a500e601c806b1d1a023201cc08d00720f2a07dc1b50ad103d62d08c7a81df35340d4408d81ea237c07a80fb011a27f409b89170b7a24442e9806b0a02193407788ed060a1a8c352861507f612040c8848d03e22bd2077c0f501f6023409b89170b7a27f448885d3033e03d407d808d026e245c4fe8911119e0c642de85d300fa01ac28081190fca1eec42d85b303660e740f8840f039e2b742588ddf151e35740778544823300e407d808d026e03d447c891713fa244403e888d10ba209c08c413793fa01ac28081f71ccd023607a806b011a24442e986ad122e16f435a88ed026e067e5f188bc826f03d407d806b0d5a245c0468911119e237c2e985bd0c9a04dc3f287bb0b6607c42d681b3039e0b4c56e819f06d2186c30a83da839f00e43268a591305060e39a81f4826f03d4413888d007223e407d806b0d6a23b43568917011a244446788df00fa217408cc18315a6282414381d7091a0b041618d3114ce0eac397893d034a0dc408c859117b60e3a08cc5d30b7a2b3c3d486c90f6e1f0c2d9820315e1023631180fb0be601f40c1859f011a03ec3ec806b0d6a188c32685010be61aa46f780f5030637943e48117043e365a07dc0f503062f0407d825f11bd03ee07a88df0232060c07a8bc1061a045403585010c9a17ec354861501f5046607a806b0d5a245c0c18bc1055e1934280830d1c5204542de86b511da188c5f886a90ba204dc3f287c50b222a742d388bc81eb081c0e780f5023208644fe88dd00d619342808e77007218b43e688c3059a103c16f85d3009e10746f28de9116206946d4421981ea01ac0e7811913fa081c01c8266823303d41388183039e0864326806b048a185408c8e3f11a9046603585010c9a003c006811884e30864326806b0306188c07a824591aa341450342198306081c01c80f500d6144c18c83888353164c31687d312a61f344dc828704e1067e03585010c9a0b220adc2cb16e2350a07ac183040e073c10c864d00d6140412f85130072119419580f502b60c1435186a50c2a0fec24084b11c2634644a682b7042e09120adc5bd0ca6067c43c881311d6174c49387cd13721edc5698a09050e16cc0958205198903d6232806b0a02097c10c832b0c5a0c6412f806b0a0219343e689b915a6282424682c11a620eac1988cc90d4a1214166848102220acc46683ef074e056c2a2853f035203d40c7433180d614041ab432b8bf60cc418286a48433097c31189fd0655073e10c81cf00d61ad446a425984b21bda0e7c21900d61ad401c82070ca6060c28981cf077201ac35a850119150ee603586b50a2600e41c4c5bd0ca62e243168d4d058a1f343e987cb11ae203c4228875140e230c4cd89b90f8a283c0a182870dde) (ReplayFast.packedGroup 6 0x152c2cf85f904ed01e62d0807888ff195c48d430386060ada218c30300150ace2a885530566292220fc587062617f21fcc5a707f1106e20e841b00e90fe614880798a962e1a03bc6b9136501d603a807900ee002a1e0c8fd092e241a1aec8f9092e240a1aac4f112090d4e1de8b26869b1ad44e14215842a09b21a1c7dd132220c2199c44f123d0ca63ac897b10210b6e60a8d2685ab23c401c88e684c31b341a18426842f305471d42018cfe08f434141fb8b563a6a0fcc5ad13ed07ae32582d91382132416d867483530a5435e864482b716a4346836b0432259c674839b0a72309c21f861b164904fe1ea8a3081f321a44368b75111902f66f786a108021a8a049c3d7086d00ee05e80930022005c35b80f9027e02f407c80170d6e00ec16b83f9008a024c0868097138209fc62086390c7613441e883d5073504fe16b864b057a0e1402c805d0436134462040f98126005c16b841901622b3413f81b50c762d0421c40bd8126005c3558073027e2bcc1948beb1629024e00b82d7017a09fc31d8092817b02f462085cd05ae03e406780170076192c7448385002a2cec31a841f12ad024e01d82d707f2011405e8c41002e192c13f8ceb0c7218d40d685650ab6024c30e8353072d03e605e8c41002e0b5c4e085cb017206a4675863b0aca10fa05ec0170d561ae435b803b05ae192c334813f189a02f45a084cd1442132c10b81f9008a09f4141853b012618ec31a843101f235ac03e83551c2902f60fd819b042e024c05e813d04fe153431c8635069a159a05ec093017a017c13f83d50c723a4a09fc4b900e500ee16b864b0536323413e827f019e02cc054803b042e017c09f867307b219d209fc2d7053609fc054827d191a033c059803b0336085c32586b90d562de407cc11b1b660c5415c409380f201dc03a80f880770b5c325803a811f0af46d9806f83362dba01dcd210471009e5098af6802f0b5c32586730cea27042e681331c2206b41c2400f93821584572400b802e024c007800b06663622005c0f9178218b43e58991145a002a006c2870dd9002e07c8bc10c5a1f2c4c88633001619ec2fe400b801600340078017012600ec6cb801701260034007800b007601bc2c48c1b05e2023c50382cb01f22f0409f87970c5a1f2c4c886110bf624d415b8c7305aa2e1408880271636056a09fc5d501f22f04005800f001a04fc047862d0f96264433f878d0c961fe42738c72827f1b7c4d387ca806b0f04211402b8ba60f1a00bc0f91782005c23f4023837e1f4c4a985970aed0066311813e802f0034007800b0056005c60d81b30032184c495401980de0034007800b007604fc04980f9178218b42d687d70dc21f2c49c8c1b03660034007800b0dd6179c04780350046006403781eb03d20a5c12a87a3064605ac06486cb03820a3a09fc5a10a96162a015c13f1b120034007800b0072220c01584970fb6191c2478c730d5a123460d875b0cea05362e58004805703e45e085e7011e18b43eb86e10f9a149c375820106420c7c0918261027e362401c88831336108c38a800f001a002c01a80190056053437e420181f22f0431687d70dc2149c051800d001e002c38287db040204fc6c48039110603e45e08527025218b43e68705001e00340058019005605343874201858204fc6c486470dd6179c04782010412306c1918ded0f4605dc63986ad03ca19d20a6c99b08461c541ae83b5029a1b4438c470f8a4e04a401a80190e991c1609f8d890072220c07c8bc10bce023c007800d001600d400c802b0c5a1f344cd89b90e2a108c0eb86570cb608441e186fd94ce1bbc38b814d068a1b42344c9c10b9a0b6c34446eb940e04fc6c4803905e2193c16ac00d0016306c26c811b00b20b5434446cb941e03243898448827f1b7c3e589910bce023c17b813f0d951b7e07c862d17811b2e4bc80928c6f2ffc31b85208bcf306c006800b001e01bc0118291036616b40f5413f801a003c005867b007601bc2d3813e81f303e46c485e7011e0bdc006800b001e00ec3658a950b5215cc04985db0b2a1b5e73e86808d97306c2f3800f001a002c01182990b562e3207cc0f918e6116c07c8c730d62003c006800b0d961e3c30f89aa8d9703e463986b10c3e1b2c06487a31456306a365c6cb012606fc2f3808f001a002c00785950072220c01a80190dae1bd4224844709e61b7c39887428dbf3b0c14746d7837e1d1414782f3156d1b2e07c8c730d6226022f3c5e701f231cc35e85a90c8a0a5460d4697902213c457f45e781f2116c63940f981f2187c289800d001e002c01d80230b5230242f3808f0d6626cc60d45e781f200e4441800d001e002c22a8017091e118434787a281f30034005800f1b1203e404985db1b12139c33f87f11426144c006800f001600ec01185a9181211842f34693891e1a3e26e8aba8d1b086440046638822211a32fc4c30871193627885db12e619fa301c59f0b11180622784c3123d17ee54485d109ce2e0c33d800b001a003c01a8019005600ec03786270c4a16242c8862913d21f2c00b8a0f1b92179e54c87a288972434198844a8b1b13045ae458391fa128448d45819af60cd22b9c6210a962f342afca330b1514f630a80b91a0d14ee1ea82831c2210d4268452d87ba1b6c3f889f28417184410545299a4a01f41f9818f8a7e)) (q (ReplayFast.packedGroup 6 0x11842898d570546187c05f8d6711c50fb64c88b8280d701ac471423387da08cc37b475d891e2b4a3a7ca4d035a02c2052c0a50a4d15ee31687cd137212a45a9857a8e4f075c1438a67101a17ac34045e385f62d1217cc5e305f21a02276c4ed0102148221cc5050d45070e39381c282371ad43a740ab88a610e408d80aa86cb237c32889030c9e246441887ef06ca192c48b875d0f460d9430c8d8c8f47237c32889030c9e246441887f10d921fbc1b2864b122e186430b8911133e22f43ae85ad106d1d764dc85bd1206113c5b4890a8833216c233865686cb237c32889030c9e2464325891706ba0d0e1a18ad2843f1aac3238cca81cb1084072401d803a087a10bc415042d067e220819e8137044c04d42db882a0b6a08dc41706c902c620b811a80eb02c403a410d821a01d2089c11300e902ae0558074815302a403a4117822e01d204fc09f00e9026604c80748237106403a4097812e01d204ec09d00e9004e009811a8023004408d40d38022034a375c8b70dc7125c45a440d881a2b4a2f3c49711ad0ee61dc88e682df123c0b743bb892a0eec57e45838ab60cca2b1c4f3198d140648284dd12190e9e28083a68a8b1b8c48d452d921a23bc0bb88aa88eb150431d8544883b107448d891511fa241c46088ad019206fc24b828f1872195a20ec41d0bb61a043f787f313721f1423a8595078e30d44738d2f11c911d645f88b51a5e22da20ec91311d623dc6d1867112390f2614a83f711c623841e4840d91ae125c46c43cb9b4623da1e4c98d068d090e19f824306710e1e2ca88b68627160c48742e391c6386c27386570fce1e843f188d7112e22720f0c03911be07845fb410f821e01d2169c361166903660c680d884df0f6419c83370272088402f42538c8e27ec1ec86728487090c6bd40d78f96035c4c8820083d312442f341e1985e1b0a0b2c2a102c9073e182833882cb11840b241cb8c422eca0b2c5a30c8905560b280708263231417b88d280e7116c0464029805225040e780c10c4219242ce854b0b9a32942b1861c805300a40e780c1007201cc085c965118502363108d14805300a420e81cf018218843248ac680530b8c0e780c105a6188401c80730c92167401489c1193619dc2b4861d04de2cf2014c1cf0182167416980290c4200e403981e9002a02342fc831302aa120c0dc8e79025e04c41fb828311c614b4465408d8072073c01480c103d2167431082d300e6192404682530216002c0e581ad1185023601481cf01820b4c0f48015070e16740f083c9007201cc26d826b109605640858e27028202341fb88e311ae028c73c8683149e2f9c3f843c9839e03042ce8039026219ac241856910960664713808c83c3073c060802905a607842ce862115363b2a1c3c0c1049b1adc5dc41e98b3a0b4c310864903d107860e780c10b3a1884324803903c207a62b18489176e120409885f917ea1adc13541e18b3a18840d3824d038e1d7402b89c7070e17f40f081e885a715442a9807483a729ec2064029839e0304310803903a600a402d83a900ea154c1e486ea83a7073c1e540298052210c23a82d280530fec2fe802900f633ec0e947978276088c13d82ea8f2b0a8c5c5430f9a2227c4187830d00151e3e2918ae715311e3637c8b410b9a3422081c1eb02061be23c2cc0311451db635b81ea8ed715c446288af11a6303417b86d6832b065447e46f98c96336a1d0c3a10df1028605080748ecf1a840b28a688ec70c2419d475b8c422332338c4f1120104fe09f86708eb3193c30f86b31a6904ce1ec800902651d3e0c6845d0a91157e2af8584841b1654106474b8e2a2f1a0c0c675030219ca3a2cbb109ce07da3a1cead15151c5e064869683df152c14c81b301ea07bc11081b3193d1c162d483ff0c2603ec38282e90e2d081e2a581b301ea27043358ae4829b1adc103814d0df91cf62a781b68ac319cc33a89c10ac23842399c73d05ce0ba44e087328e7b191c35686fc8e6707943ad473184c6083229dc53b0ced1ca65b384488dfb19cc33a85cd03c902b6056807481f7173407d45058a0a1bf2392c77912ad1c8e14d845f1ab11c6632387f88d97344436586a0880310041354717853635ba387c339067e090c13647058b5207b237ec50700151bae2ce8ebe8dbf157421e400d8eaa1f8c23681d7001919b646488c511a6231c2788497123917b6221844909ba20fa267c2a10d190dfe150899c832b123c48341938326234a05fc461008616bc05f8b6b0026065403e837f1811064e01d88e28207033c26785ed0d56040c01d819311a6226c46584411189064e1518b05019e133c2f6866d0d56040c3258192862b0af415b815d0629064e15185af0086118436f807d00fe0c54082819305711b7e3f68d248c6b176c67945ed96ea17b408180cf099e00ec24688cb0c6a226a365c401192a09aa31cc7791b6918d655d88c48bf70c34185800a8bdb033c267803b1762232a081c0cf099e1ae45ab83d905a217b41828bad0bf6033c267803b0d722d5c1ec82d10bda0bc418281030fe21a0c46945fb819e133c01d889b019e133c35c8b748bcf138456b413385722534099805e815f02bc03a439d895e0e721d3c3a71225169e2488c5f16d1156e20c841700ea186c29cc36b00ad072e2a981cb139a161a264c419082e01d40d68c1884ef) (ReplayFast.packedGroup 6 0x1d643f6c9070f62239a3acc5710eb22f3c3f686b30fd51fb62b8882f0b4d1d6626e85710ba217dc3f18a13001a1fac3ac8c2f177d1fae40985a68f4701dc31085a90ba21e8c01c800d1aa61a4432787b50e4a07323f0c0770b521744348c6210d22354a3edc0c902ee2b4c3f187e710121e8465a476394261d8a3dfcabb0b7a20142d388a28f6b193c03f807b04d6222a3d1c21f0632194c03b85710baa20bc1a485bd0d862f3c2d3847d11c5087e2ea821f007200a448d421f8f4601dc2ea85a90ba2152c5e6837b032618845948155043d1e8e2e885a900ee18844158861120a14045e68d5306de1a4447d833108861e0c4cd8715084611a41da83a300051a4622a8d8d06d61a44058476791561a3c47745a789ba2da42d387e3142615642214763888e32dc40446df8a9631ea05ec2a10f4501de2ea872d0ec6187c2d486df0d56174459486470ece092403b80bd10e501de30f80770eb2230a3b1c5d50e5a17442e987630f631d6400647638ec61754396824912ba00e43d889010f6a1a3c45347b58baa1cb430f85a910e60a6c50647b192ba12442e989008db31b643cd47a78186041c050476b852a3a6a05ec03b017a09aa3b1c5d311d51cb62e989148dbf174c489469385c2090c13e4685852620b221cc6230d6a270c21c45e1850206d4396827e85ab137427382d484e70dac2d4845507360e5c1f8827289eb178427a8b0e8cd31a1433487f08d0b00e423d88f08cd300e447880c1142619a473f88e909ce24a4177466986d6030221acb4105ce10d2321c54f0f7d10d65a081b505062d040da84cd138210d4321453d8c961e3429e8b41097219a40da853b0506190e2b68d030f7d14f6325878d0e9e31044e085cb0d8a02e429e8db90dbe339227ec64f057d097632188cf1136231445786850d261d8c468862d0f96283c3e987c501922a644108cc11022230c26d88d30c46193c12e82f10d521744131859915e1097606487d70dc21f343db88711016210414784fd04ba06ec03689310e6a1bb41d082350b8616da3b1c6850c86233c44d80c911861d8c469813106511d8e32586230ec6232c356830b0be617d42828ebd00151d8e06488af19461bd43ea88068d27190c4d488ce8d0b190c46788c91352226c06488cf0072234c34285d102620a3c0dc862d0f96283c224836f0c05190e152889b118a190c34946b1819e0032321c6210b46200c321863f118e116c46584410e8a234c5ea86ab11a11a4e152889b118a22bc46686b1037e231c06088c901921a4c30f88d3026236bc408469394161a4c46546b1854a1a32342c67b02622e821dcc8cd115e19ec2ca868483cf079c2ea81d10dd60ee41e5826315e21e9c58f41d183a21a6c17b8e0b1d551a163b588cc8ce3254c4cf430b8c9e2a3434f830b0a09179606788c71a5e232224ec49d137916c617d8b80847713ec11d44cf933603920c2c6210182187c30889b90f6e196432b82c1025617942d985b103e2081400683b7030a206c44086f3198a1cd418c81f504560c520c2c3b7092e0e8c43e884d102e24ea0bec6210182187c48a8913079617543388ad6821706143b14081810205f2035c40b0c1d003626785a3099e188400688c31366042c707800d0d661af4471874311b5003646a810b113a1a14267806b11b61ac43ed88d70216383c3d888e10d0a133c47183f7001a152c6a547b191aa042c44e8685099e1884035882911b51e4e22f89588e7b11444db46b18d622ee236dc2f502d60c8a035c4410d1e01aa342c8c30d0a235c3ec873d0db6238a39ec8db0d0a235c267803911b2124447086ab179d1b6e34288d7099e1b6c46a873d11c21ae45e7473d91b61a1446b849111b21054342879311ad1b6e46d87b50217042c26741b7833206da342c4210d0a144c24787b11a811a16267862111b6230c2d1896508b6256474581a911c20fdc4718e0f001a1fc436d8a1307ba11242a58b94801b23542678621101e21d442285e305f20e3c4eb89310ba22024006464189f2273a267c7db11ae030446c85a9099e125c24788e111b61adc22d863d0c22053446144cf8fb6030446c84cf0e7a236c320879d142613746fc46418fb6030446c873d11b61a1446a84cf0c811cf634285a911ba116c74588e30bb6230c1c787f10d921c1474b88b08e0b165453646858b521a1422d81a911851a16342829511851a163ed88d7099e227446d85a90182236446e8e9b11c62eb46248634899f16a43428bd1099e236a342c4610b521cf434288c307fe0a6c382861f0d86191239ec73d11c6187c1ff88c28e7b1f6c06084f111b11a1646a8685116223742ca84610b523a2c47185db1cfa2862139c36b1cc209cc4fb856f00ba1cf23edc8c30fb61154346836b0b5233a41c4c39b072e0fc47308273071227da3edc8c30fb311440ad47c98432259a3dfc54d00e91ed6220889c8f6300a446c4641913a05dc51b437f88c20dfa267c8dd099e235c06087b10c82238a3d8c8d90542176c270867f0fde28444dc86b90ebb1d7447047a388b2190a342c6851afe1e8a342c6851afe238a342c8e10f7e236c3da88d9054619ec34287b10fde11644dc875d11ad1e8e47187bf11b61ed446c82a30d0a1fc4509868d0e0a1e8a3dfc45f054627e40bf88c28f6b1eac06047b18d8639b23d5c2a30d191a1627086848f47))) (q (q (ReplayFast.packedGroup 6 0x1eb46354387967211ca195c313075612342398415086e115c1a1838713ee1cb42e983c7079a35cc0ea804506562cdc1e5cbb704d612021e4c6291316183a1e3c5671d76173a1d5c37706d60c4a1c3c54b0e590dde48d834995d22462153c91911e20a9c1a4837706d60c4c4dd847e86ef246c48c890f0c5a1f343ea89b913ca2da448388d30cae12341898cd31252028c72288ac86930a9c2de891a8687167c04a42ef81722702171c74f06d610d421e8643017227044e5867882df138c0b742a791c61b1400b88d2844702c42198db7012e32441d6421f844604ec02f41e19156032434b81e083a702f42d480f702fa06140e986b1043e0abc5d6833115aa0a9a157c45b03510a9e45f88ab120a244c2788a991622267a10fc17d03a60a5435885a918ca02f42ea824f175a250c2b941d381ee02f400680cf11a2231c13988c882fb1ac405e85d501ee074c0be89050e2e22aa0bec0f703a602f410f85130baa05f45c782af0d021fbc3f989b90f8a206445b881b09f216f44738263054d0abe27883ce82fb02f407b81d30b5227fc3f88a130fde26e41778ad30dd612343fb86e10fe61f14022821f08b6175413185bd14120f1c30582c1081a05f41e582f7080a282c2a58323073205a41bd84750a2205540af807b056a067420f421f8662112c5d68ad483cf104415741d3830a03de05e85a905c600a42ea80f703a6087c0f388cb118e123c41f8742843f00a407b8bad017a0b8c006864b0baa074c4ff87f30fee1f14370821f11960d0c47288b505ee098c28d4343891e232210fc0f705c6232c230802901ee2eb417185a9017a27fc3f887f512c6284c3d088c70417108c1ad851d1cc6110a0f3cbad008a232c33f89450cfe1fc43fa8a130f42148428e8443080a0dbc1ca835b08460eaa0e9c00d01ee00a417185a9017a1ae45ab85ef05a214d42e689c105e2123409c85d5175a1a1c38787f10fea0a844b187a11196147420288c7008a108c1ad81d281ef16a435b884f01ed074605b85e0831f05dc07040f7849202f422d863d1772063c07b840f082219141dc86110c2a184c0068add0ad2159c0d681b504f20d8402f810d041636cc29b80a0831f063c650824917720ee4469418f8b7603dc208845b0c8a09240c78bb90c7a3a843088d3d0f9203042e783c9083a086c1138a5c831f03dc22d863d1d4218445dc814d08221f240608d0b09ad03de22d80f7008a0ddc0c7807d03cd03de124818508b6191407b853f0a92134c10f40f78f26184407b80090df903de22d864504920d0c07b853f0a8e12342698bb90c7a184c3088529194228c41a440f788b619141bb804519d203dc2a4898103a20b6400641d18492234424681d086ef116c10f434388b6191412483430736011467480f70a9212342638bb9069323440e8c1d111a50d0e02d845b0c8a0f546cf853f18ea03dc10fc3f303cf116c5dc8d24838b01fc03d8510830b061421081c503c206140e280bd03ce10842d48c2f17a203044378e7b11fd079e0c28421038a087c0f389650d6216f433641e78182079c1c38900843f3a44310817f018223220f0c905019e23820c2c46103c2087c0c288fb0563056c46841858b52078410f8bd1017a061434682a308c216a45e8836b02b602f42d483b9178a36343488a4f080600341588619071620ca0c2c07711ca16f417b8681001a1fbc4dc85e507fe06140be421f832623d20f0c0bd00ee144c0c981e111f607a447941c5817a087c05e81c504e7125c1a141c591a202f42d483ff12ca0a6c0bf8a1104e624345e881c484e710842de849715a605f40e887e30d7a1b244cf88b8843f01dc270821f11a207a62de81e8843f144c1ff896502fe27fc3f887ef0d9226e46618377117e165419741e18c4e030406781e0817b02f4469419384321f2413989a50d8502f610f83ff017a11540ad819304e508a64cf8914817b23f41a4821f07fe011445685a90d62087c05e87e31426241c54c80c9175a112422d895906de246c1cb849704510d2610f89ad08b6064c10f8d330d861eb4006421f817a1f8c36486130c4224544cf8ed1118102f6469821f11fa1f6410f88fd032602f4139c7c90d1a1b0c14a829f008a09ca05ec21f032623f43e485a9043202f436142e38076003210fc21f0326246a126c1690a91087e2de842105c6195a03bc5d5043e092412686530b7a1f8447e807705c611fa03bc7e31426087c12485d50ba216a403b88d30c420d242c2836f0e461cdc45643498a9601da171c8e3092e11f2126c5d5043e092403b824d1235087e03b86210baa16a410f86530eb218fc17186c3152e234a171c63f0baa01dc10f87590b7a20bc1a486210ae20a7c40185a7120e033c4d282e28c7f17442d48077043e1d6431f82990546340401c83490ae217543d180390c42174444d8763092223223b1c68f0f021f6a31fc5a900ee1d6401c8349043e18842b885d50ba2200c43787b10ec63a4431f868b0f7e13743ed88a28f6301dc3ac85d11a0200e410f83490ae217543d1c5bd0fd61fb23b1c039100621bc31085710ba23a443df84db09ba1e0435443498eb2087c03b85a90692188401c85d11d22229406488cb148221bc56987e30ec6193c46d4759843e17443d185bd0eb20d243d888e88eb301dc2d485d10eb21a443584759843e1e8c03b85d50ba2) (ReplayFast.packedGroup 6 0x16643808775081618cc178867d17ca0cd2069c62d0f96264407e868280a3189c02884db153e034a07ec2f10c5a1f4c36e80f3066a22c412a8aa70b320a340ed40f98b3222d2079c301126e08fc19a40d38c4e194c149850309b6155422e818d019a23041d587cd0fa60e4c553899b12a60dbc061899f01fe245405182cd068609dc1ad82bb18ca18545ad80a8817f001c31687cd133628e42bd809d995a316a045cc4f0dd902262478526810f10442588540810b063405b8dc904460b740b182671af2034c04e4033867e08843874031831a033414986bb0d2500be1b0854d0b3e0de4529839101e60e52016c08b005a283c62b402d806221642d1802d109200bc1578840805f00b4424803110b2168c017876b108100be42a802d109200c442c85a30c42219442082951366200c42684e70066110c50987f1005a21243cc86b910c2128455a8a890bfe337a016c70d006221640428855005a20e44b28840805b00b4017818e810b00c442c86210492116c42089ad02b6074a039cabf0dba1f4c4034031805e00cc043885100620214432808b0112092430f844d10aa284c3ce80730d561acc43088490922165441e8e91156220e2039c08b010a219430f803100e602fc2ca883c817f2a5c420408b98ae1bd43ea8c1080cb303c0d88b408063021c4288031005e00cc032885d01123224226408989e2137405e824910a9021e01c8865010b00c40198c570f0e254c2be407380e616a442e40738b22019601981a280c7245c48d83550725018646b88e119ce2362025c7451195012603d8314808f24343b38904800f02144468073000e22040608c5300e6001c286806100c601240328047009615fc043808b110a04045994007800e021c0458279010a223422d8085111a092444a8089000e02144468249112a0324194887105ee06a443c4007810a2234003886d10d20a8c05f888508be27e40bf8870817f0214446807310d20f2c0608881017e2254278887d01fa2244003886d011632a43ce8963142616bc23080430c0a0c4422140bf90d20f2c43e8085111a01cc0608881000e21b4151808b0c3e0924442810119521e7407c8a1308c226b435980be8113164404443cb810a223400387ab10d90226030806300920194023804b00e615fc044808b0c9909e61e5888481fb02144468871007621d205fcc2d017d01ce13c867b00e6221407e810114021e62039c085111a001c436807310e109e6003886d010a2234043808b112a0924442827911221aac3ca8869079704043c742798a1a0214446889504922214248827910f2001c43686210d1e3a444344279912a021444686b3010a2234310800710da169454b8870810b0184031804900ca011c0258279000e21b42a5808501ea21c2042c08510e109e613c857e810b21d4003886d036616ec042808701160f2444485a10a9624bc64983d710d236e46ad862c8793164c2e98b7e876710d421e836d000a0a0a09fc6470d5a04fc12f42e98ab63632173c55b123d0b66321843c84f3164c49387d30f8a174c62c405385a218440298133826619ca0d7c6ad05b106963168b010f99040626e84e70a19036e06d8c85034a02c206dc0b7190a06bc6bc400782022234030806300920194023804b000e15fc2cb862b0fa61b74030806300920194023804b000e15fc080888d0b2e036a080c06100c6012403280470096001c2bf859504f204043e142798112022c03b860c82031cac030806300920194023804b000e15fc06dc089010a0402003c0070342075406d82790766223213cc87d0112021c04581d300ee19ec124850d110a123c26e851f0f3a1e7c4b187c508460d6c50f825e81b7167c003854b06d62f1475d8bb501b622344018455087e09e443840db978a16ec00381a10112022c2cc8c010e561f0c307400790e2001c44680db05020a0c14a82c110f227843ab87c505d1036e003888d01460b9c43482e90f861c4404280870192036a174c0770112022c3058c590b76164460542e7800e25944464007800e22442a583cb0112022c2c885bd0791001e003854b01460214043862d0faa27940718869016627042cf8568800f001c4488cbf050621e416082e705d227843aa89df0c6216442a581ec81fb221444a84e701f90f2e044808b0b320ecc40381a10fa615a43e28b4e8767166440389891801096630483b304b10eae4038918870f188c35a8439065617cc739432b8d421a7c183850482ab17e40aa4271867609b465c807f00f609c202cc05d00b2135a193c35f0ebe0dd20fbc1b1181d025601c81f7012a0c9c48d8941097e0cac0da88d2812b00e405e8094864f00e405e848d007207dc193891486930d6c215432794c224620fbc54b007207dc19380bd06910c9e193887e869300e410b854b091a00e470984b3036a246c76685bb017a0d221bbc0bd12310cae19389c10add0c9e01c80bd123218b43e6899b007212e447e848d18950456328811512950c4e20384df0a39088e22b8684842f246c2de8216843726ec5b4421786ee0eac48c848d08e60c4c20a8cd3086e0d0c1958327042e0f1c2e786170a9a153c113821b0446025c15e4327882a334c2b38bc50c2e15342a78915012e249c1938488842f017418983ab091a11cc20a843708ae0d0c66982a7079a0f4c1c38a2f042e12041e58c1f07fa)) (q (ReplayFast.packedGroup 6 0x74602e84d480c702dc03181d0854316444fb428d887e10ec5a08d0301610a26078804483c70dac1ec83d103c6303a13cc61b1a8a02c2121c1b30b5a303a117c7970ad903ce464823911b100062c980010bb60fa433f87f10fde1b243db857507ce216a000c59313ba27fc51f8593045e265c0a980f30ede04042ed885b0b662c0c32c8657025608141db8467013a00041d2422f8bb608bc3f9863317be08dc1218af0845f176c3e289530c1208bc543426d8a9a153c05442678ab62fba132c6510836045c24442618b8a170c04542599216346c26e80391205090e1a587c0847f04d405a82a90e1d08ce0d68c6e80a71abc1828052843b15e4224419f91fe067c4734033843a00ca10cc9b906622b4a105c19303a5053608280fe8067053430f803311a2188446580bd0c26303454487ef032616a46a388c68067187c019814d175a02f4310800d00761d6c4658c0d119219fc3f88a130d922bdc44d846104161ae415089ed0c8a1644701420b801a00ec0a688cb0066232430f80bd0c4230345d6867f0fe2284c57b889b08c21fd43d08963077216bc10c88c7091e082a090c1210e3508862d48bd0829b053410c861f0441088e4b78a6c8443143c0e9414d8c3e02f40a682f7118a087610c861f0c2608720a6c61f0432184c10e814d0442086430f80bd0bb61a043f789b9118623442de85e4829b05343b688c2829b18440a642218432187c3108613119a087676881d281270bdc0648329119100b630a84c50126017a003c007005a0e8210ac007005a08ca0edc02d000e1c9a0e7c02d04c100760168007003906f601680071a9d06c6016850881df001c01680ee800700b400141a9800e0992063c02d000e031a0d1c0071989065601680071019063e003802d09d5061e01680070bd506060038c5a82ff001c3a64169800e1c4a0b1c0070959050e0168ba8824300b43694115805a1b32082c02d0da104060168007126103fe01680070df503f6003802d0ded03ce01680070e01036601680070de101b6016800700d9033600386d48187001c379404d800e013205fc0070ddd027600386ec8117001c5334061800e06f202cc66900a30b5447440338c420864060403180fe0c5c2c0400f819a0a4c007803900a2016417080310c8e1abc0c08673030e00ca02cc00f00a20334149805900c1021e054827e80c318b43ea87a10f9a1c544dc80390662018404582cb13620c143278107056e021419a81690a4211ac47f4085847e0852030c0390a0218b43e689b9133600e41988319175e196c32b82870139016601c8051019a0a4c0c6845d0d6a021431680590f9a0b044dc806080b300e4387824300660ce402c82ad0a0a150a042c2cb039d014605b829308ae372404282de801f021c00782db05ba3722007c08700a20a4c06a800f018618b43e687cb133602fc507899113a203cc47a80d9121903ce27389f30512111a06cc007005a2d1c06a89b5095618cc17e82890dee24c42248703014e0982069c7cd0f6e008c2ac85b8817f18b43ea87a10f961f344dc89df063202fc06982c10596196c47040d38c5a1f344cd8e86817f264447a88fb07da139c05f40c3800e00b4066808700a218b43e58a0f13221f4c3e2864905c2003c061848d0cee16ec31982ff0baa2a2c45c8d8b13a209643038771077a102a061c051010e003c31687cb13221f344cd82930186028c52440c395160a2a007c0c30c5a1f343e9899b12a6192417080cd11820a4c4cf89150566034c2468677001e03ec2e58d9c81a70a4c28c8a488187189c10b40bf805a08045a486368117236446b875d11b5021e028808705ba372414980bf01160874502408780a22eb40668627010e18b405f808b0f9609b44c88301047e08e44ff821681172eb4149862d0f9a1f2c4cd89b90e2a264404582e1017e192c52480a30166030c06c848d01a60a2a06cc64b1a51034e2938cd111e5030e48781950a3102fe3168bad0e82238a045c6270d7e085c34182f1066e0b041658060810f0a4c22b80b71b3a02161b3843b00c735dc0584051819a063422e80510062022c02e83b10822018c06c84db038a09b40428293063218b43e5808713220b2c0618335017e0bc434183c0818718b43e58991120a20c448d40bf8c5a1f3438a89b9133602fa031c031011610441d8805108ba033418c8627091a13041ea862d0f9a266c4dc871501a60e441b78063017f196c32b80bf01f2027600389b5013902fe05f80c281a718b43e589910f9a1c544dc899b0632164406180bf06aa19fc2cf8c28817f001c4de8657017e205c5c788f318b6048423540bf817e26f2061c007105e246c47e847f013a26f204ac77d11f5022e22e82df1b9201440c682930c5a3714043c7cb0f9a266c4718087018603fc05188d711b2338c4704087941e204446c405188ba0634028808705be38bc2aa8513019a18b43e5899101a603cc005840f0a8203f40458b47012903f60c6805108ba021c1498dc481e70b7c0a18115011700b4003862d0f9626443e987c50f9a26e44cd88e111c6203c45888d71aaa27442bd85990e0224c43ba840b162e022a069c45d031a014404382df1c5e0a4c03d8105007a0a4c0c6845d010e0b7c07985550a260334471829305be03cc0698007005a08ac31687cb13221f4c3e288e11162235c5a389d10af6) (ReplayFast.packedGroup 6 0x23843d688d0829b07bc468414b80ce011c22a880305d207840c9815b030a0a92033c033042616a402388ab0192052c0a6890d03c21154060806714261fc41d341e18b5205340198a23041505360198c9c8297011c48d846f08b630a415881e0808f00cc01c8249121a0534280820d008e3a440fd88ab157623ba023c039049205341068913006622fc0a586b3008e084e1ff88d083a300cc61d8461049200e41b582db03e603c40e8843b176a0aba106c48d066207ce22a8288829b05344b288d0833b091c0ce414d829a1acc2d48249121a00e401988ab0a5a07cc280820d14821154022878f080a0dac1cd420d8492053435980390662011a0f9c249007207cc198880308aa053435982e9054907ce1248039029a1acc023414d849200e45e7833117ee22ac2d48249121a00e4072868f11de1dac468414b807203942d48249121a20ac01981bf0c7a11542308501066223ec4558af711a21e0c3c58a130ed6266c38a87470f3a23bc296842308d611a4676851f02960d1417983df029903a600a837d0c46365a02ac26b0d521a9401986c680a301440748bad0096074c02a854b1da103a6015803309b61acc285800c80a3194c0c9804b00561154741402b80960834015865310de12341458063008a16a41b58455184e186c12b402b81d20834072802b10de119c02586530516088c031804500a216442ca828506d611542a5825680a30a2c11180510b7a01dc54e87c70f8100ae2de80510516088c131807715a61f943e2860b04ea0a2c11180510b7a2b4c3f287c500560a144b181f312ca012a0f9c20d01ca13cc145822300a216f456987e50f8a00ac142854b0b52098c1f187e90dc2194c02282fd18ee07cc1b5845504ad07ce40f8baf084632c41ad840b0ad61dc43b981a101fa027416181f304250a2e10680e500660bac14284dd00960a640d9830f12c60a0440080a310de0a2a187c5bd0f721f8c20c42eb809607be0d985a5006626640f7838d149d0836106865300721b0a142c2751211088e13a88b8841b00341068033044625fc06742238066136c5d6822304ea24244bf803310de2b4c3f186c91196267c54b88b884eb139c26e80bd00720392106c20d04ea139c05e4275841a00e426e80e4841b0144106865304ea2eb40c980ce84eb168c2c8803309b6193c34f85d10b7a16bc112c90911722b646fe42238c9e0c3a106c5a31cbd0566243816882370a4c142402d8cce19ac261813b044e017c11283d30a7e05641eb8437082e02c4016811b1b0a27ec05d411b8a7e056409d805f023602dc07582eb0cc60c2c4b58862833f0b0c57d8b8882bf178c0ed4143964e0f9462a40ff8dd203fa072c0e511ce00340a187ad1191050e0af80e511ce050c35981d28287057c07288e70d7a1ae4359819281cb00cc313819f017a092446485a907fe088c02280e515960dac1c440e582be067c05e8223116e098c01988c907fe01142d482490d56039431d814306b60e6c1cb825707e239842a5856f120201dc0d0820c8287206c0af819f017a1aac482824911fe00cc46483ff1146088c45b833111e6108c13181770efe266c370879b17b231dc36d8ec70a4a0b0c0a142579d76159c1cd8a530b9d039613a85a9033e02f412488ff006623241ff88a311e6057c3558331044622dc4828d4715a61d4c3f18bd912c60b0412b80e484eb067c05e8249119223cc0af86ab0662088c45b89050a96240456185bd0f8200aa111c03311920ffc2d4819f017a092447f815f0d56241418c89ad053206cc5208b3b19c223cc18b82c1071a15bc14085bb014619720cfc31902be088c33d86c304ea0cd40cf87231191067e13a83190cf601140cf817d066f16a422a82da866b24042ed88b70b2a0f3c36b419f84ea19ec0e9819f08a2356413a831902b60a920cfc8a30632088c33d819f12090c5e0d985ab053207bc7404275919200cc74888a30446241433d82991482282c67088ff06622eb4160817715a1088e464803b11b1057e0af80bd062e239c111890105ee00cc2ed86810fe21b24382833484470ce4451815f017a0c5c4738441177223fa0afc275049223fc18b88e7066e0ce4451815f0066344448082f100ee088c19ac335116d088e591859504461d4219cc03318050cde0af830f0019057e0af82758cf61e020afc337039600cc2a5859d02aa092418b86a108022fdc0af83350b3a152c152800d057209d456e8a4f07ae15a219bc67b0f02240412488ff062e239c019807705360bc419b88b70b2a088c3a88b230f090cde01983359a66232218bc3170b521dac464431780662e7c3e481d284e3050c593426b80fe01ec135426f8c8e1abc339867504de29d41c38317138217342668139066a1a7413883f9119d0cd631180391ae209ac1fe8d970ef219ba003c5d9000d0c5e31189f11ce61a8a137c6af0c8e19d4339826f060a237a137c6470ff21abc13789110ba600e4481890b119e0a4c14888a9117a165453687af0dea2bda10ec96f141e0872188c6230bea354a14fc0bb087907ee14f81fa85fb228c26e88a485bb136c2418bac85b70dac1cb839b07e2295c643883685ab098c159c8cd10e62c74578429b80661b2a031c4590536018a144c36b0d1a309c2d48c87087e156c14442af8c3627da156c6ab0f9101962d684cd13820192151c0b10879)))) (q (q (q (ReplayFast.packedGroup 6 0x55401c82f11b2216145af8d170372071c1bc8157061a01c404c8cc9044600c42cf854b124a06cc63d813706b60e041c182830cd6002446b85410662108c3bb893907b901c63118b5f1a2e0c340ab816102ba167c2a5858506f236440e3803102aa00e40388925158e0d6c1c0838301423b44323868b0146235c2a38dbb0662149a038c62316be088c68b40318062086c1b5892f0b3e152c038883708ae11546cc82bb13ee16ec5da8267183e04ec07580af10463afc0f682dd042e03c405a82c116c2234205ac2b50572184405a40f18b3e152c038883708aa0dac018892f057627dc5da8267043603ac05781ed02763afc1328d991046085c22b8c1f05ba16ec17886830fe21fbc4ef89b911a2195c3168baa81d704ec2cf854b00e220dc22b836b006224bc4fb82bb176a099c60f821b149e0de45648c7101d605b407881df16860fec15a8019071505b6018859f06d6293c1bc80eb03be162209dc36b006224bc46141358c5a237a078c13b0012099a05dc4db175a194460a816c816b059c0fe40318a9601c405a8d230b3e152c038883708aa27dc05a89c106d60aec5a0843d0172172c22b804501d63664527825d01720aa43fe8135043e307c5a0823f0cc20af401888e3075a0b7454f88de816b02ec05a40eb80e236641b5859f0a9627dc1648ac907de398205dc59f06d6293c0d680710576152c4fb8bb51a1610f475f8ac900e902d62cf854b00e220dc22b836b057627dc3b28bb51a160a7a038c36b0576167c2a589f700e202d430a855b06d60aec2cf8a4f099206dc2a5858b08aa115c227836f119e105431687cb141e110c22480c905f902d65da843e80e310b430a855b06d6167c52784c90ffa18642a589f7017602d460f8071057e230a05dc42d0ab6167c1b58a4f09921ff420a86190c2a152c4fb85bb0176095c02280f1187601c411240bb81d6092405d40eb8ab618542cf84c9085a1054058861900e208c405dc42d0c2a156c1b582bb0b3e293c26481b71aa62d2c20a80b10a9627dc2fe8d0b078e071405d81e701d61632118c59f06d6293c3fe82bb036e152c4fb85bb0622342c1e380bb14a60e6c07582250a0a1632112c8d1119e18b45c487cd058226e415b87fa80e3156c1b582bb0b3e293c26481b71aa62d2c2a5807104a217f4111c30d1185086e2a78538834f069c2d0888e84330fac2ec810084273474282420d808a0cda105c79d0fc62d2428e86570cb60efc0c041fb916e00e44604147828e126c24b88170139051e40d88f309520272093c5bd01ca240c3ef892680d308c4192401b96fa166440382630fa61f5c3e286dd0dc2006c00f812700d20c7c2368655013a2a74593877314ed01a613188070fae1b843e987c50b32049c0348af0824f0b1409340698b32201c3e987c5003e098c36e801b0fae1b843e689b916fa07ec0348147064a19541a7401f8b8e0d4a00dc01b003e07720fdc23d100e1f344dc85d701fa022c1618a0883df201c3e987c50b321f5c3708263063e195454e8b2707ca1f344dc849710360d3a0f0c71f03a305ec19241cd8b92358c32c416584da0a02090c8eb024223dc02a891302ca39c44534165849224240bb803900aa244c35586471202123c01982850536148417887a5119a1b846998b23117504864758165114e0ab4124890900722404489849102410596738814d8b520742090c913049224240bb86d900a2148205ac9c1016a0a3207fc91304362422073c39f092a11a2060c7d50f421f2c4c884ec81272bdc44f40558842015435880e480ab00cc02a8249017a194c210845b03a607840608e9108ca2314049889a818300cc4d681d281371b24187409181fe00fa02ac055029a014401c8091094200cc1ff85a90136109421180a306b6039c06083e10f05030621084a10ca6030410c879a81cf01146748a82818314742028a7b0885026e073809080ab026c02a80330182231474888cd115e165416a409b80a2053401c80e50122128444d880b15321e0c4cd8715084611a41a283b5000501560a685bd0136015421080510072024425085f70fc61f9c4b18a130f42108c28e835b080a2aac1b785ec81cf258c3f18cc281370154028814d012216942a581fb03de048202ac14d013600cc748805481371acc0b2405580a202440a685a308c200e407284a10066015430d85530aa22b4c3f187dd0fce258c37f87a1084a18142358ca901460d6c083840501ce028202ac20d029a168c4b2820b084200cc32980550be617d400581cd0abe0de404d88c2839b05340198421041a00e46b24055807201542c38d65039908360a689650c9e230a105c14d0072039404884a1084200cc5fb868b0d2a168c7488051041616242c38ad306de0de430d85530fc61f744b18a130dfe1094222846b01461e9a105c6391b1d0616270889b118a11dc558414d812202f402884a115a9048644d8d470f062a62048c8cb084200cc1ff8091007221bc090414b921222e42ca80770b7a0892090c5bd0241024601985a90842194c0e98d3303660a6467086c305be2e4c0484121914a01445fe8a988213048408440c180662692048c091121e16a43b588ca8123108406080e5092e19ec5f481d300a2024446582c110a50366023803308b616a44ac406782f60364390404d881601343ba4047808e052c03381d3029a) (ReplayFast.packedGroup 6 0xdb454240dd80d202d4072827f050606cc06e82aa81e3024448280e51206232400c80b511ce206c47983310c5a1f344cd89b903ae196c32b82c1058603c4051827f050606cc15580d508460f0c05f8707014d03c60728903003223fc31684cf0f9903ae321855d1c2d037622b8a1481b7186c21a836d05b1024646c89071192005c0728019016a0b5c60988e7120618b43e987cb0dba283c06d88a306a222dc131859901ba06840d681b5012207640df89010c461ed4221836f1b2e1a540fe80f281bb0b5c14180b304da270429d856c8123039448180b511ce006447f862d0fae1b841318a730b321f4c36e81a103b203740dd84e5012103762cc81dc81b703944818019016a232416b853d11e6239c47f862d0fae1b846098653103603540bb80dd01b6082419182f105723a246758aef04fd037605a88e7003223fc0bb80d501ca240c31687d70dc20c845ec82f1116e0ae40d98dfa81b7036c251849f02fd036e31681770faa1e843e6899b0a4a1024655817e80d301a405840d38c8e1abc17240b5816a2322062c6710fa502d606281650169031606287ad11b1031646c80e51206003c45188b7003203c43e58a0f11fe083c2f68a99175a193c1828cbd03e206741b780e501e21f4c4a989031036034c2e8860302b2240205ac90101ca164c4814069818a239c0728903003202d4482862d0f9a26e406e88c90cb20b043e58a0f103623fc06d8069088e252405b883e81bb02d42de890480d31394274806881b7039448180b514c62412034c62d0fae1b843e687b7094e129428b819f01161cbc07e80690caa036c1918215040616ca06dc23d038901a603489da818b236430c80b5120a031406d88c901ca240c00c862d0faa27943e689b911fe0c1465e8e230596066c451828301462b6c28b8ad281b70394481862d0f96283c22388c9107e02dc1498d76818b03944818019016a241431687cb141e26443e689b913be185430d88ff1036241c61987cf13aa08ec0628b49088e110c2e88901030e0dbc46482610b1e196441f81990582046a062c991079e1a0a05ac74f1191013e05180b71c8a228a00dc16b018a037200cc0e5120618b400d87cb132203ac00c81c91209006646480e51206036c02788e70c5a1f344dc801b0a26006445b81ef15a50066072890301b6206c02788e70c5a02d43e589390f9a266c00d8127052e20fc1478cd503720dbc0778019120102d600d804f11ce039448180db0c5a1f5c370846d0f9626443e689b9120e178c17c80b48037057c072804f032a1b0433d890501b6240c31687cd13720bc4210801b028e16442cc8593116e24043118a0911920b0420687810dbe1c9415b8a811709051e0728903009e239c31687cb141e053c0ca89050fa61f140a3825b047a2bc20a7c14f02a6111a0a3c0e5032a2414481862d0f9a26e45698195120a057c072804f0d8219ec06d890311ce18b43eb86e10f96283c2108513103616f4254813b020203f40de871d153212ac0638147058607420afc15f120a06560e4804f079e241a0afc0db01ca240c02788e70c5a1f344dc82f10842006c40d815f058a0b0c18d81c1091a16f425481470ee6077c2e885d70d4a065448341df8f96283c3e987c50036144c30584050a7e102c22e883f198107060728a631205057e07287d11205055e4e8815e82a32b741b6856d035a09ec15140db91e6055c48085d301ca240c2c989270fa6254c3ea89e50f96283c40d898f14da15dc45b81c11d8a23240b4811501b61b9c451804102a22a620a2c5ad03ed03ae3198906816b0394481881b03ae020a00dc0e51206051448385070a0a02d426d80eb0fa61f2c4a98a0f11b2006c30a8a990616228c298839306de086c13b88b7133e240200dc1df120a05144838505016a03ac3e689b90036079e2278aeb123d006e0a281df120a0394481804f11ce241c28280b501d623643e58a0f0f9a26e426d88f315320e4c451836f03ce0c2c298821b003622da10dc45d008616b41cc41e7920a0394481881b009e239c0a289070c4603bc48041df828a0724483414581ca301c48140b58ba2013c473851301ca240c40d80b5120e14142fa89010b26072448285bd028a18aa0e4c7331191071e3a78600816b174426d80b50cfd071611b85b2809f013c46440eb81ca240c49380eb100e24040e488b6836f03945d1890282c30c0421840eb81ca240c4038927116e24043118d90816b264c0aa404f82c20c6405a8907009e24040b280e5120618ac3e987c50f9a26e440d85d50b7a28245698af116fe04ac10483bd0345013e0728903016a241c2ed88d90f5a013c45b40b591b202d431180eb120105b631186b5069a341419585f30015059607289030b320fe445b4161920a1aec00b88d8826f06cc0b2813682bb0bd40804157806223ca0aac0e51775006e00d8ad282771f2c50787d30f8a0fac5628b3f16fd049e0d9828104fa028c1608427024e0d6c497890081e30394315890281d700e407289030cf6174c02788c90f5a07ea05ac0390cf61e0446c83050d6a142c3508505049632f446440af922a00e448040838c5a1f2c4e880fd0af6022a038c0310b3e152c01c862300e21a640418309061a02bc49281b318f61c941b483610c3a02641418005044e342c17640af8b3e152c0388223010501c62a5859f0c46)) (q (ReplayFast.packedGroup 6 0x1f5444d89e50f4205dc07180a3017a28dc2468266826700cc0b28063018a231406981330c6201842d687d50f421f2c507851300962094122836f118e0e5422b840514de226a030c16500c6031446285130c621f5c37087d50f421f2c50787d30dba23344058033115e098c025882512ee0dc40bc8457113605dc53c882113d60d5c61080610922358c0bf41798a26012c03186310faa1e8446380bd091e02246548afd19fa0eec06a8bd6826700cc0b2806301a62334099862b02ca23343e987c512a605e4202896882f322bc03180c5118a21cc63c413380c6144c01985ad18560e6c1e882e7118e091449340d380c60d6c1b588c7091e2bf2062c21b0faa1e843e58a0f0f9a26e44ef80c511960c64405803300962bdc65180d311a2011c5b48b490cb608440bc40c58266031410d4133860e0c24499813306e60592099c13303520312099c62b00c5034e0d486af0c8e034c46182d1026506a618288c2818b1c6435a8319006603140ea821f0d4a174411188cd02ca23443e989530f8a1f343db89b9101616f46788ad3090e16cc578812b040a126c0d4422391a21f344dc803315a6125c110c031118d031646887d30f8a1f344dc86b500c622bc2cc80c50d4a174401188cd0bea17cc678800b15e20b0412a810a818b22bc3e58a0f0f9a26e435a84db0a0a2a6444d818d018a233467882c106760904188421f8a0a136c1348221053a087a110c505060e1ad426d833d031a087e44d8a990dea1f5410dc62d00c5085e31487cd133632c2016c02d1a7d035e27380d680d31d3c03440018b7a0002074c5f301d106563578194842b1194268401188ca0042009c4650025083e2328778841b11941d7401989120062105c4810031081e2428018822f045c00c410f821e00620fbc4b7003107ce25d801883df12fc00c4111822200620f1c4b90031077e1d4801883bb12f400c41d98a0600620e9c4ff0031074625a8018839712cc00c41c9896200620e2c4af0031070620d8018837b105400c41bb8c9200620dbc651003100b60168a1a812b0254046419f844e323a0cdc64b0d1101a621a806881d301fc074419980620b6a024c3030091051e16b814680430a5c10340038042000a0cbc6290119042e35a810a832b0b8412941938b3e0b4a02bc54f00ad014e0298a46826f0a5c09b40f58a9603d20c8c47101d9063e327888a830b28e4072417d924201da0b2c92300c5057e1b08c6882b7120c00c41558916006209ac19101190036006813482a7003412c414f801a09ba0a6c00d054d052e0068216828f003429e4127801a0d92090c00d0aad046e0068aac820700346d640f7801a0aaa079c00d0d8103c600688bc81db003448540e5801a209a06cc00d11d9033e00686c4817b0034231408d801a245a03bc00d11f1018e00688ce80b300344544055801a1892028c00d1221011e4688491119500ee24b86a6807300e43e8800d06ba24b447c402788ae0b6a006c027001900ce01c80188057284c105402992123a746fe402780c600a401380d900aa2394228815b118900a601380d900aa092405e802b0066088407688cd118e114439e89ed0b2222bc0df8b0709b613c400c8c5d183e0e72013c063005600cc01388eb118a23a401d804700aa16f44728a4100b23aac0468018804f01dc01980e5017a0144014803b0032232c679837f0fe2009c44d405181ca03cc023805101ca02f44ff87ef137203dc02a80cf01e223ca07bc2950d1903ce02380550326231a072c02b0c9e1acc182829a811b35f43d44063863200ac31380f306ee048431380f306ee00e4124808d01ca018c2d5802b08aa07cc346836b0ab6078c41d40638c4e03cc1bb80390032092404680e5008e00ac0a584910d1e03dc10682630b2a189c0798377011a0394023802b00c60aca07bc02b029a2262072c64f0d561e32046c62701e60ddc0468055008e00ec01986ab0632040c2d48e711d95023601583190c4e03cc1bb8121023600e41248baf11ea006401980470662039455d808d116903ce07b80f3008e00ec06c83190056231c4658127077103de18c80f3008e00ec01583b900ca07ca079c5bd05ee18cc3f789b900aa0bdc33d802b0cae196409582c301e6033c36788f3102e065c24d83a3020a02fa079c7ef1372195c246802b03e503c639d88f481cb1cec56f899e805700c40158055008e0394355810301ca00ac02a80470d56199401d80f281cb00ac02a804701ee02f40158055008e00ec06c80cf08f22eb407880e4824f033c02a80470076036400c848f01c900ae0158047023700ec46340f397ee0a940e5408d9d222282015c8c7024e22d408d88e5019e006404680f311ea1cec3f18965142600ac5ce41278ca6046c47280cf003200cc0ea88c702fa0ffc12488a111ea0cc4347411b96c6033c00c8033134a074c12788a10cca23d457b804716f61cea079c249017a0bdc06c805508be2d9c19440f19196006405e80f114321fc450984470066123c7488b6681e3239424788e881cb033c00c803311963a440c240dd801a237a05ac64300d102462ec8eb080d310f41d9836d0aca2d62027c0fd009e2d24610808a809f063c5598e06803302d400c83cf036d006607888c9016a239c00c88ff02aa1f544f2804f1192024448280f100d223640aa87cd137203741608add0cb6) (ReplayFast.packedGroup 6 0x1f2c0ac821c802b00b400a80cf01ba005c031402d805a261c00a8170805b0054067802d002e057c316402d802a033c37c807303de2702010ccb10099005601080dd0242001403b837701b20394329802b0baa18cc3f887ef0fee284c38a87b70dc2018c00a84f101ce2a6402c813701e2098c092831f02fe08142d94021804223c42ea862d0f962644418838f0c660054098402180422bb4471402195da20bc31687d30f96254c5078021122a164c5678487005a158c0b4402195da18b43e58a0f005a158c4698571000a23f431687d70dc21f2c50787d30f8a1f344cd81eb0a260b5c09985bb1382008453e88c11ae604dc1ad808701460b32010c11d05ae17442ec83eb043203f438e802105e205cc3b0812f1292021c6f6810d033a0de43014021800a23f407180d5004205ec59088c081c720bc45680870192028c0e78448805b234c00ac1cb0c960b5c01680e3057236cc63e85cb13b2371c00a83ad02b506661e183c50845063609086808307076400540cb89f6032c55340a589320292016c02d01c505de6d38e8918f9009e0e08176800b0014025802682f31cbc045402780620014013814d001a0ee206dc175092628da016c1111381009e01384c3089e00b451a4027800a234c06d80050062009c1dc4165930e20c206dc00500c6113c00280db001a01140cc85910c62057e3e589911062234a06dc4c3037606f421b865f183e0592063c3f7132218cc47140b5863e0c840b580c6800b02d400284cb01b5024e474862d1572024a05ac0b502bd05ce178823907ed059600c8beb040d057e0b2862d038e057c3e5899103c620c40a6415f8f9626440af817187ee18cc0a6415f8c96057a0a3c30d002501a6177806881b7001416b874f0b960db406d822f087902d621a874f0c8e1ccc03480b5028e02e44e08b590cee0db411741658e9e18040a380dc82bf033c33a40c782e2031a0aec2f302b900de0c6845d006d010e4c889d1168e040201bc043172e05cc0d3803706f2057a0a2c1b90c0504d630a820a823300c448a8599154102ee2ca859301e101960e281bd066500361b585ad00ca2494031800d00ca0dac2d689250062156c300811880cb003430b80650ab602d401886010176046602580ff82ca233446988cb1ac218c205dc617001a01942ad80b500c5003601880270ab605e402580bb0666099c0a58c1f0baa003430b80ff0056014404680ed034212444ea885f003103fe0a5862d0f9626444ff8dc1000236f2006c031004e05e405d8267183e012c2ad8333029616b41b581f9147a0f1c1e682dd13fe04d43f887ef13be26e432b862d001a03b424881b7003102ee0bc804b017603fc48d80bb038a00c40bc804b030603fc48984f1023102ee0bc804b03060dac05d40ff82f2012c0c1848d038a13140a285bb0d4e164c07f4183891a02341bb81a115aa13c40e240bb83060514316814b0f9626444ff84e70176236a0c1c48d029606842dd81830c590686046815315a9060e0a587cd0f9626e44c88657082505e62d6855b06d6090c4928643087a06ac6e140ff8062156c31685bd0f9a03fc4dc81e6804f16b40188043004d05de0db8117040d04fe0e481d100bd0426397822b03e9038e0e58c40805703740718077005616ec2de808d021206bc1bb81210c661fc44b180630267310424681e5098e06d44a78db8821303742de808d0c9600ac2dd82d10d7619ca071c02b089e16ec018836b00a216f404685d3098618044e2861b0d7603641b5805103f215b455780f103421cc2043c27f050606cc07b4073836e1be433981dd1a1d01c60f7807280b709fc13e80539d12023a015c05300ee00ac06e8063028e038a029c02b01b203b40a9805306ee00cc247805b12c6284c21183c319ee000a02dc033091e1e443ce846b08d233f40b783a301ca0422029c5bd00c600ac33d808d01ba033c00b40498b8216fc045402b81ba00ac2dd806318de0b2c14982331b8a021c02d80e30c96014c33b804900e2023a015c06301ba16ec0158c4101c716f404640d39b4e2522015c05900c60c6407685bb005602344b88cd906ed00ae246805901da03940a9802b153101ce0ee805e809301ec037804880e3004c0ee404b8096011c4688063006601cc53140478096011c465803d0c46191c356807104261a8a025c04b0b76011c465803d01a616f446840d38b3e152c09f404b80c622bc2cc80c5007a152c46280471196188c2cf88070f9a1f4c3e589b90f8a283c54e8b270ba20f942c2804b06de320c659404b90163154468404780c6144c019804b008e298c468404b8436012c3e640a786ea029c38587688097266c38a80c500c6231401e803301a6038c46380890846012c3a280e680970d6c2a5851300c6167c15d81ed023a012c55e8469014e0e8c384873906bd038e018803c81a700f4019848f044101ce468848d092e011c2c188c6807b233406288c500c6202c0b28873007a23442de8073124e0f2435382c505861f343e983bd0f6e1f1406185b30122060a039c8d100c617a4466403d807a232c35681eb11850186161809c807b04cc0b28063018a231403080d3115e00f446681bf00e5034e01980d3018a018c46280430b5a226c0bb86310f961f5450787a10a26012c4128e630a450186099803d0066059403180c5118a144c03086310086))) (q (q (ReplayFast.packedGroup 6 0x17a007c00f0c5a031c3e5400f800a00f402380310b3e0fe400780330c5a1f343e5899b1372283c01c85e70cad00e6002854b0c4616ec51e856906b606b401c855f0caa0dbc2118728808f001403e85bb007a03141fc800f0c5a2e243e689b90cae04ac07f8513008e238a026c0d30009011e026862d0faa279406f87cd1372195c46b84a9008d01f6062862d0f9a26e403e881911ad01f60028041007a152c2cf83f904be15a41b48361036a06b402f81c1015a043c050886701a201f403d8b2d17c20554308841e818b00c401e406380c618b201ec06b007a00cc06280e1834a235a062c00d14490026002836b016e115c50a843f016209e40048948810704dc002402d8ac600b2031c7cd137205ba01ec06b007a238a012c00503660092020c00f000900f6116862b0f9626440208a0f11ae08ec3e689b913362c5c3e987c5101e237401e804b9aaa020a020c8dd0f9626440a7863500c900f62ed8b18802f05c447a400580c6012c4698005118a039c405803d0062231c31687cd0f9635344dc899103ae0be400b403d807a018c02088d2815704d40b04041800a23340988996800b0014031403784e601da010c0b10155001606280e7006e234c45788070f9a26e44cd85991016059400285130062231c2bd8b17004217240234037806e234c44d862d0f9626443ea89e50f9a26e44cd816503aa001428983191aaa19045a380fd0e3a1b9406480310082231c0708b17010100de0b28037000905c658b8016800b0014073416f96d205ba002c0c5000a059418c862d1196035c110416f9a5e23d20b4cca70202314404e416581ce233401e800111a5047e5018ca3023e28da0b0c9970179057e09a8af882b30d8c1ac414f8f96264443d898d0cfd052e2488a02827b061c5cc80fc800b00140a54095800a025209cc0050f7904d6002854482670014586412f800a30d208ec0051a15046600281968207001419740ff800a350207dc005105503ce00280f2811b001404640e9800a23ba073c00511a1038e00288aa819f001447d40bd800a244a053c00512190266002891a80e7001445f406b800a2382034c9d3160e1fbc11a834a80b70b1424e40538b8e126c353401583160052021c09d0085008631687d30f8a1f344cd87cb13a200845e18016808f18ac3e589911aaa1f344dc86590fa61f1406589d1002e03f4104877100d5005e31687cb141e264411d8082802b0b3c02d4005800a005c35d801500e5005e023801700d2192c00a80dc802f005406e801500ee03b4023801701320ddc0538107017a033c02940bd891e13843a5846a814f192c00282e10ec2023c1968a0481330014168814e808f011c031407383d60372038c0dd0f5a018a02dc1610675005600280150e32001400a8071008e016c35789fb032a00cc10a8139013202f402282e112e2191c2b08e110aca30aa038c005002a011c35782e280b7001400a8047032a25c4148805b033e017a02dc005002a011c4fd82e1027a3682023c047002b029c02d88c10b3218a43e9895304520014071800f0a96039c0dd80a700b6230403980150b3218a43e58a0f01c622b402280bd1532032426d89c906de167c07d8c09073201c403e807f0ffe0fd409a8d1681cf029c02d88c100e600542cc86290fa6254c114890f11fa23042cc86290faa1e843e58a0f0f9a266c2b8803480b7001402d80e280e7038c00a80a700e623042cc86310fa6254c4cf811881c7234c053c0a701c6003c00240cf800a0a4c6e285cb03ba040a053c015014e18b43e58991141e038c41880cf00a706ec00282e1002e014c19682b91d12044470089c100e2040a071c62d0f96264454580151195029e00a80e305c601a430b864b0376198405387f113be0a843184069886a001417080690ced038e00a803101fd036e54c88a480a70014170864b140a014c52440cf90f637e2053c9ff09c2236a04cc00505261a4a039c00500b70b844294015802a001435d81eb11c500de14e8036809b16644584015800a1fe40b281ba800f16cc00385b6800b0054002804a806b123c189842309ba209467b8035064d00be07b805a800b013403980dd009a03b400a8033000a01dc24780d902a62aec02c82d706a203c4015802f0113373c028402f809a03b400a8033000a01dc24780d902a62aec02c80db1046033c10780b3013200bc10a40738e660052026c04d11aa039c00a8033014e038c31687d50f4205bc3e687cb141e01cc3e6899b136a164c016404d81ce029c07180150c8e00cc16b80890c5a028c3e68ceb0e2a0132073c0e7002a00cc399881f121218b43e58a0f0ac6064401640e7814e039c07488d5002a029c07380e3006626842b8862d0f961f5450787a100e7266c212842309ba0c4c67b807281d3005401980cf01460222073c0150e66029c07185270146236c067c54b0e66191c16b87b50e7e33ac4a4808f00de027c067823881c7005424687330066029c247862d0f96283c40f856301c60644016890881c7005439988db01b7152c00a87330c8e00cc00282d718821ed439f85cd1382083c1c2819b021a033e07485fa814f001400a8733006618b43e58a0f0fa6254c47a864715ee2094450836f026e22d44cf88f70c46152c2cf855f041e255a039caf7104a036c053404d811e041c5014035893e00d2016c7d312a6) (ReplayFast.packedGroup 6 0xbc40988e890222061c0b7805f0382045c0ef8158804f000431787cb132202f404c802714d603a2013c0010c5e1f4c4a98099001e053c08140178062000404c80bd002e04d44cb40178002003c0a78073017a026400b81bf09e204ca00bc035001d000600f862b0faa279406f87cb141e1f4c3e287cd137200f400088ad11e2009c47e81d70b7a2824048813b0582010c0208c62800300f4000801f0c561f544f280df0f9626443e689b9133600c400b89ff0a26012c2f184f91a9a18cc0ed80c68097007c06f899111ca227c4e88b17019604f4130871d0cb20204160804115b500f6000801f0c561f544f280df0fa61b743e287cd1372266c18c803d009622b446080c9004e23f458b89c906de282414381a3186207342e8814480970c6431587cb13221f4c3e287cd1372175458c8641168e2824569813d02561d2416340278062000200bc01f0faa279406f87a10f9626443e689b91336277c01382f91a9a005c65385b1009e05d40b4402781422392000c62b0f9626443e98953003e003c025863313fe0bc400084db00aa03fc0a784e709e200a40db81310222009c02681c11cd6045a013c1c5004d012e31587d312a61f143e687b7137220bc48a85bd0e5a1a9c32c893f0b66216c58c812b046a0edc0bc400180021a6a021c0fd020209843538b890952018200dc01f02d60bd400d8321058201060518086804f06dc0de81a112ae1534013403f80ba039c0ab403b8786060201ac1bd00aa06840758183035210f2017c1350c65008e0db8db3008e081a010c4f705fe1a0a00fc01f0042018c2cc80c100e5008600f800f00820084074803b0f96264464c80990c9e008c05e8623104600bc3e987c5018204bc2e88073164e1014004820f019e283c3e6899b0faa1e8401a80a70182354c22e819d1b1e064c04f82be8047008c01d4021803e01040198021013204d403980d300f20582017c01f008203a407d80d5001e16ec041807304c60084017803b0f9a1f2c3ea87d70046266c50787a10dc202f42a58823007e033c2b18199006a1704021817f013a0782021c0cf093232b404a8123064900fe05b80b1033610bc0a881868077007c08c4023803e020c0398021008203a406a87d30f96008c36e8a0f0bbe1774560803f0dca158c07e402f803e020c039802100820342010c041003e03a413180d50066046409a80990f961f5c4c886e113ae03a404c813505f2178c50e812500ce0c8a00fc04b003e00842c88009005e152c0b8862d0f9a26e432b85990dc500be00480210b22012c017800f0b76152c0b885670ad20d6c1b4836101ce03840af80a900be06240868599028217c445a4021803e00bc28980410b7a008401d818511ca18ac3e687d313721f1432c82c1032e22d40a18a7c803f012c0178041001e0314035801f0b22152c31687cd0f96266c4dc899113ea010c2dd86590b3222cc45a80ad03f5010e2b3856906d2039c0af813f015e017a00fc06b005e031401985130082035431687cd0fa61f2c3eb899b13721f1450786e113ea16f435386590256007c143804311e207ec1618a7d04c6033404e83eb0e420574191817b1c7a05242234043805e010403585bd0d4e031431687cd1372196428987d30f8a266c4fa801f050e04ac3e5899101660be41618042816722cc0d185d5186102be08880b30312050200fc12b11ca22d400f82c302c501ae060804b805e144c02080630b7a020c077804b11ca205c45a88f70c5a1f343e989b90f8a008c2ee834e8097012c03185bd0075012e0778083008200cc31687cd133627d40cf806b015e03bc02080830c5a1f344cd89f5033e1f4c3e28063009635345fd8c3080d701ac47e40ef80c600862de802f001e02dc22986a7091a008421f836d02bd02be47880ef015d012e3e6899b13ea1f2c4c889b9008211ec0358b1709f6012a035c8f716aa008a031c08300f900be0048063005e01ac57440c181a601e2035c02f008200cc0a680090c5a29943e687cb0422266c4dc899113ea355400b80c102d206ac16288e4805f00bc2a580410066053400481a70b2216640b8806a834f16f40048041006605343148d51030a1f343e987cb058204ac4cd89b90f8a26440cb8d5500d6069c47482c3002d06ae020831d014106a60fb81f302ca039c02f41a7808232ec27389f311ca080417d82c304e106860db81bd0c3900be004802f00c716f4031419f916622d407788ba805f00240208033029a18b401787cb01422644759402f808223dc0638996800b00bc002419b84f20012043c087000903ae0758004832f0d44002415182a200120cac925000901e603c8004831732f40024187929200120c1c643000905ce4d8800480eb01d400240a98152001207ac0f5000905c6649800482df380400241659b72001208dc11b0009057e56e800482af31b4002415598f600120a7c7ad000904de4978004817302e400240b7816e0012059c0b3000904c649a8004821f0a0c00240ff85960012073c1b5000903860d6800481af06cc00240d3852e0012068c15f0131031e17b88e4818b00140e281bd1a3d02b616181568143035c474407d8b263602035c8b311720c7445a404783a6060a01ec3f90009003e007806a8043001405b89490041003e01e8031001e03840194039800a16ec51e856906d20d840da81ad021e)) (q (ReplayFast.packedGroup 6 0x1c1bb8005001a00da002c0070012000400d801101b20ddc2ea8121031a1fbc4dc8a0905860d1c006807700261ecc25080ed058203740db87f70dc21fcc3e2848d01e6002c2cd81d504c60014305832308ba1014126400b8002001c005801b002203641bb85d5024206343f789b914120b141618347001a01dc254808b0e5e12843f987c50f6e2bc4303820318aa0f7c2da40118036000400781b701fe0ddc2ea80110fca1f743dd89910d020bc46c340118002001c005801b001a01dc18c83770baa28245698cc3050e04ac0d18205041216cc000801b06ee17543dd87b70fe61f043208b47027a0062007c00101b900360188002801315c4001c001000e002c00680770012036402885bd001e03c40418059002200cc24b86570fc61f943f489630f761b8428a885b07460e7c08a800302ba10a4236801d01690046003800100a2174c2de800d00ee00241bb8121068e037424b81b7002d0036000800d001f001c00085bd0012022406c4009800201440048007000216f400880f1017600042e98a6d01ba1ea432783051126062a004c001000e01441bb85db0012004407880bb163e026c0074011800201c2004c001000e002402883770bb6019403b801b01ba053c07880bb163e1ea44a986c913721fcc3e182870cae355461880108013001c000805106ee176c07681e9000203b402883770012001c00085db0b7a037407f81b70029002600080ed00a20ddc2ed800900b2054c5b28a88801b0034078401b800200aa00bc001000e002c06c807706ee04840c683470fde12a425589b90f6e19642d982c1058607c4045810906290056000800700ee128453f83470fca0bc43dd8d868023001c00584ab0026030c39a801100d1004e003800b095212ac04e401189f613e4080400f9cfa19fa005c00101c9001e0468001801e00042c88007001616642a5807302aa035c09b801307ae05941ad80cf01462e44316400b800e00042c8854b002a18b43e6899b1372002c24b8d488017007c0058011000e18b43ea89e501be1f2c50789910f9a26e44cd80150026152c0008591001e06dc01089d11a8e08ec025800503b60b0460e4011803e0c6400a862d0f9a1f544cd89b913ca037c00b849719ce00446714017801e03fc00a8017004215ec00d4021801600042cc81fa8037007c0038b890632005431687cd1372266c58b87d513ca037c0d182090a9600042c88d470f96283c4c887d30f8a274411d813d0baa00663b88c3c802f003c0db8001000e152c2c885bb0072023c2b440158026002c07c80008017001c00f800f0016193c06b80f5026e004c1eb815f02ca04740bb400b8026003c06b800701ea04dc1eb81650146007c0a7862d0f9624e44c887cd1336057c0ea811d02ee06dc671800a802700c400340118cae108c094803a8017007c003857111ca23f406382f90bc60f6c4eb806d0385001e00080070b2602f2003c00700fa0002003c0070066000406b800d02fa125c3bd87e319ce0b04584810e800f00040078007017a02642cb8073029e02aa003c001000e05f40d28007000201f406b817d0016007c00781b70022004c24681c903a2057c0b2817701460094316835b1451004e00781b701ae00042c8801f0026057c0b28e891b660ae401180471b8e186c0ad8b2d0ad5004e00781b7000216441b4819500ae009430d854d022e0f3400c4011800201f406b800702fa0644250862d14ca32ec3e682c10b76266c08783490049002e000800f029e01f2003c001001a01f2000c01f001e0004019864f000e188c411801501f6038c00880cf002603a431787cd0fa61f2c4cd87c5141e083c4108a990192136c2778449031e0dbc6cb80a50ba217cc0ff81b10bf6002c2df84d9022602fc1a08104802b000400780071046007c32780330022004c31787cd1372083c50482c1010e00147448c7d01e9004e0088001001e001c327801f01fe05cc182816d056e3a240c3816f0f6a07f2008c031000f001c000862f0f96283c01980bd01f600b2003c00f0002193c01980130022007c31587cd1372282416080871d120af40f880a30fae1b843ea89e50f6e266c06f8ce31142239402d82c3003616f400340138022007c00780150026186c0758183010e10f4260815e8027005400780110c561f344dc8017001a004a00bc2c102be196426085bb02a100560008011003e18ac3ea87a113ca1f2c50787cd0e2a277c019809301be016c6a68053019a1c6c00a801709ba0c3c4844013801e000400f80f7007e193c0198087023602e40708013011e051c04b40138c9e00cc15b82b903fa025c03d8012802f0004019801f1b06036a00ac01f114a124408f4011801e00043278033003e03fc0b98305029e062c022808500223a240c3810f02de01bc5a1807f00f6005c35a801506761a94009805f0a6614bc295820d18ce3492008c00f029e00043278305031602140b980ff0066005c35a810b067604b40088013016201d40b784c50f12017a00bc00f029e00040b98107006618ac3e687d30e2a254c0a580288003000404c862f0f962644017801f0002038c00b80cf0c5e1f2c4c880991aaa1f4c3e280fb001e053c039802709ea029401080fd020204e40248c470c0e085c04e4027801e03fc000801f01c6005c31787cb1322009c2a58099036e03244e4836f0c66) (q (ReplayFast.packedGroup 1 0x258c093800f1046083c006855f06f60de42fd809f09b2059c27e400d8002001c0018009006201dc24b8c4b026d002e00286230005002601980058002) (ReplayFast.packedGroup 0 0xe000400480050006002c2a5859f006201dc24b8ad30fc6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476683 : (runProg 6 (evenMask 217) (s2476683,get4 s2476683 0) p2476683).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h25 h27 h28 h43 h44 h50 h53 h56 h58 h59 h61 h64 h91 h100 h107 h114 h120 h122
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u89 := (R u25 Z1216 25)
  have u36 := (R u100 Z1799 100)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u57 (R u25 Z2927 25) 57)
  have u41 := (R u57 (R u25 Z2928 25) 57)
  have u5 := Z3893
  have u69 := Z3894
  have u26 := (R u57 (R u27 (R u25 Z1220 25) 27) 57)
  have u29 := (R u57 (R u27 (R u25 Z1229 25) 27) 57)
  have u17 := (R u57 (R u27 (R u25 Z1231 25) 27) 57)
  have u9 := (R u57 (R u27 (R u25 Z1232 25) 27) 57)
  have good : Claims4 f s2476683 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3901,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1057,(R u71 Z2004 71),(R u56 Z2863 56)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3997,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R Z1319 u89 89) u122 122),Z2323,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z577,Z4134,Z577,Z577⟩,Z1562,Z2411,Z3390⟩,⟨Z771,(R u100 Z1826 100),Z2626,Z3716⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3924,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1099 70),Z2117,(R u121 Z3027 121)⟩,⟨⟨(R Z417 u89 89),Z4021,(R Z417 u89 89),(R Z417 u89 89)⟩,Z1420,Z2341,Z3259⟩,⟨(R u6 Z641 6),(R (R Z1610 u28 28) u64 64),(R (R Z2458 u44 44) u64 64),Z3472⟩,⟨Z845,(R u53 Z1866 53),(R u114 Z2677 114),Z3762⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z3947 u26 26),(R Z164 u36 36),(R Z164 u36 36)⟩,(R u71 Z1142 71),(R u43 Z2188 43),(R Z3101 u122 122)⟩,⟨⟨Z473,Z4047,Z473,Z473⟩,Z1481,Z2366,(R Z3312 u120 120)⟩,⟨Z682,Z1640,Z2483,Z3575⟩,⟨(R u27 Z916 27),(R u6 Z1923 6),(R u56 (R u53 Z2757 53) 56),Z3827⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3975,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u56 Z1178 56),(R u100 Z2269 100),Z3186⟩,⟨⟨(R (R Z552 u28 28) u44 44),(R Z4088 u29 29),(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1520,Z2385,Z3339⟩,⟨(R u71 Z729 71),(R u114 (R u100 Z1722 100) 114),(R u114 Z2580 114),Z3637⟩,⟨Z985,(R u7 Z1965 7),(R u56 Z2814 56),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3906,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u6 Z1071 6),(R u56 Z2025 56),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4003,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u27 (R u25 Z1334 25) 27),Z2327,Z3240⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u29 29),Z4141,(R (R (R Z601 u5 5) u9 9) u29 29),(R (R (R Z601 u5 5) u9 9) u29 29)⟩,Z1570,Z2422,Z3417⟩,⟨Z778,(R u100 Z1837 100),Z2643,Z3722⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3934,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1105,(R (R Z2142 u41 41) u58 58),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z450,Z4029,Z450,Z450⟩,(R Z1425 u91 91),Z2346,Z3263⟩,⟨(R u6 Z650 6),Z1617,Z2464,Z3508⟩,⟨Z876,Z1883,(R u114 (R u100 Z2687 100) 114),Z3786⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3953,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1150 71),(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),(R u121 Z3137 121)⟩,⟨⟨(R u43 (R u27 Z484 27) 43),(R Z4054 u26 26),(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,(R (R Z1506 u26 26) u29 29),Z2371,Z3317⟩,⟨(R u7 Z695 7),(R u65 Z1670 65),Z2487,Z3598⟩,⟨Z931,(R u70 Z1938 70),(R u56 Z2768 56),Z3854⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3979,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1194,(R (R Z2297 u41 41) u61 61),Z3198⟩,⟨⟨Z563,Z4094,Z563,Z563⟩,Z1526,(R u43 Z2389 43),Z3353⟩,⟨Z739,(R u114 (R u100 Z1731 100) 114),(R (R u114 Z2589 114) u122 122),Z3651⟩,⟨Z1000,(R u7 Z1976 7),(R u53 Z2819 53),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3912 u29 29),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1077 6),(R u100 Z2048 100),(R u121 Z2935 121)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4011,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1412,Z2332,Z3244⟩,⟨⟨Z616,Z4155,Z616,Z616⟩,(R Z1582 u91 91),(R Z2434 u107 107),Z3434⟩,⟨Z787,(R u100 Z1846 100),Z2647,Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3938,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1118 7),Z2150,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z457,(R Z4034 u29 29),Z457,Z457⟩,Z1462,Z2357,Z3296⟩,⟨(R u70 Z667 70),Z1626,Z2469,Z3519⟩,⟨(R u114 Z884 114),Z1905,(R (R u53 (R Z2721 u49 49) 53) u61 61),Z3792⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3961,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1156 71),Z2261,(R u121 Z3150 121)⟩,⟨⟨(R (R Z525 u91 91) u107 107),(R Z4061 u26 26),(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,Z1511,Z2377,Z3321⟩,⟨(R u7 Z704 7),(R u65 Z1679 65),(R u121 Z2528 121),Z3614⟩,⟨(R Z949 u91 91),(R u70 Z1946 70),Z2806,Z3861⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z3983 u26 26),(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1214 u120 120),Z2305,(R Z3205 u122 122)⟩,⟨⟨Z567,Z4101,Z567,Z567⟩,Z1534,(R u43 Z2394 43),Z3376⟩,⟨Z751,(R u43 Z1760 43),Z2594,Z3689⟩,⟨Z1004,(R u71 Z1991 71),Z2824,Z3883⟩⟩⟩,⟨⟨⟨⟨Z35,Z3918,Z35,Z35⟩,(R u70 Z1091 70),(R u121 Z2100 121),(R u121 Z2940 121)⟩,⟨⟨(R u65 Z403 65),Z4015,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1416,Z2336,Z3252⟩,⟨⟨(R Z627 u69 69),Z4166,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1587,Z2444,Z3445⟩,⟨(R u65 Z821 65),(R u100 Z1850 100),(R u56 Z2665 56),Z3758⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3943,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1127 7),(R Z2166 u122 122),Z3096⟩,⟨⟨Z466,Z4040,Z466,Z466⟩,(R Z1477 u89 89),Z2361,Z3303⟩,⟨(R u70 Z674 70),Z1636,Z2475,Z3531⟩,⟨Z898,(R u6 Z1915 6),(R (R u53 (R Z2726 u49 49) 53) u61 61),Z3805⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3967,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u56 Z1170 56),Z2265,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z529,(R Z4081 u29 29),Z529,Z529⟩,Z1516,Z2381,Z3331⟩,⟨(R u71 Z721 71),Z1687,(R u114 Z2573 114),Z3618⟩,⟨(R Z973 u28 28),(R u70 Z1951 70),(R u56 (R u53 Z2810 53) 56),Z3866⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3989,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1309,Z2311,(R Z3210 u122 122)⟩,⟨⟨Z572,Z4120,Z572,Z572⟩,Z1543,(R u43 Z2399 43),Z3384⟩,⟨Z760,(R u100 Z1775 100),(R (R Z2618 u49 49) u59 59),Z3708⟩,⟨Z1035,(R u71 Z1999 71),(R (R Z2854 u117 117) u120 120),Z3896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17),Z3902,(R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17),(R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17)⟩,(R u6 Z1060 6),Z2005,(R u56 Z2869 56)⟩,⟨⟨Z315,Z3998,Z315,Z315⟩,(R (R Z1320 u89 89) u122 122),Z2324,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z578,Z4137,Z578,Z578⟩,Z1563,Z2412,Z3412⟩,⟨Z772,(R u100 Z1827 100),Z2632,Z3718⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3927,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1100 70),(R (R (R Z2138 u41 41) u44 44) u58 58),(R u121 Z3036 121)⟩,⟨⟨Z421,Z4023,Z421,Z421⟩,Z1421,Z2342,Z3260⟩,⟨(R u6 Z644 6),(R (R Z1612 u28 28) u64 64),(R (R Z2460 u44 44) u64 64),Z3489⟩,⟨(R (R (R Z870 u17 17) u26 26) u50 50),(R u53 Z1869 53),(R u100 Z2681 100),Z3763⟩⟩,⟨⟨⟨(R u100 Z187 100),(R Z3948 u26 26),(R u100 Z187 100),(R u100 Z187 100)⟩,(R u71 Z1144 71),(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),(R Z3102 u122 122)⟩,⟨⟨Z474,(R (R Z4049 u26 26) u29 29),Z474,Z474⟩,Z1496,Z2367,(R Z3314 u120 120)⟩,⟨Z686,(R u1 Z1644 1),Z2484,Z3577⟩,⟨(R Z921 u17 17),(R u6 Z1924 6),(R u53 Z2761 53),Z3828⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3976,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u56 Z1181 56),(R Z2272 u107 107),Z3187⟩,⟨⟨(R (R Z553 u28 28) u44 44),(R Z4089 u29 29),(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1522,Z2386,Z3341⟩,⟨(R u71 Z730 71),(R u114 Z1725 114),(R u114 Z2583 114),Z3641⟩,⟨Z991,(R u7 Z1967 7),(R u56 Z2815 56),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3907 u26 26),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u6 Z1073 6),(R Z2033 u36 36),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4004,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u27 (R u25 Z1336 25) 27),Z2328,Z3241⟩,⟨⟨Z610,Z4144,Z610,Z610⟩,Z1575,Z2424,Z3420⟩,⟨Z781,(R u100 Z1839 100),Z2644,Z3724⟩⟩,⟨⟨⟨Z88,Z3935,Z88,Z88⟩,Z1110,(R (R Z2143 u44 44) u58 58),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨Z451,Z4030,Z451,Z451⟩,(R Z1426 u91 91),Z2348,Z3291⟩,⟨(R u6 Z653 6),Z1619,Z2465,Z3510⟩,⟨(R u114 Z878 114),Z1889,(R u114 Z2688 114),Z3787⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3954,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1152 71),(R (R (R u43 Z2195 43) u44 44) u59 59),(R u121 Z3138 121)⟩,⟨⟨(R u43 (R u27 Z493 27) 43),(R Z4055 u26 26),(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,Z1508,Z2372,Z3318⟩,⟨(R u7 Z700 7),(R u65 Z1673 65),(R u121 (R u114 Z2516 114) 121),Z3599⟩,⟨Z937,(R u70 Z1940 70),(R u114 Z2796 114),Z3858⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3980,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1200,(R (R Z2299 u41 41) u61 61),Z3199⟩,⟨⟨Z564,Z4096,Z564,Z564⟩,Z1528,Z2390,Z3372⟩,⟨Z745,(R u114 (R u100 Z1733 100) 114),(R (R u114 Z2591 114) u122 122),Z3661⟩,⟨Z1001,(R u7 Z1977 7),(R u53 Z2820 53),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3913,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1079,(R Z2061 u120 120),(R u121 Z2936 121)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4012,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1413,Z2333,Z3245⟩,⟨⟨Z618,Z4156,Z618,Z618⟩,(R Z1583 u91 91),Z2435,Z3437⟩,⟨Z789,(R u100 Z1847 100),(R u56 Z2652 56),Z3746⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3940,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1120 7),Z2156,Z3083⟩,⟨⟨Z459,Z4035,Z459,Z459⟩,Z1468,Z2358,Z3297⟩,⟨(R u70 Z668 70),Z1629,Z2470,Z3521⟩,⟨(R u114 Z886 114),(R u6 Z1909 6),(R (R u53 (R Z2722 u49 49) 53) u61 61),Z3794⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3962,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1158,Z2262,Z3158⟩,⟨⟨(R (R Z526 u91 91) u107 107),(R Z4062 u26 26),(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,Z1512,Z2378,Z3323⟩,⟨(R u7 Z706 7),(R u65 Z1681 65),(R u121 Z2529 121),Z3615⟩,⟨(R Z950 u91 91),(R u70 Z1947 70),(R u56 (R u53 Z2807 53) 56),Z3862⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z3984 u26 26),(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1215 u120 120),Z2306,(R Z3206 u122 122)⟩,⟨⟨Z568,Z4114,Z568,Z568⟩,(R u27 Z1539 27),(R u43 Z2395 43),Z3378⟩,⟨Z752,(R u43 Z1763 43),Z2604,Z3690⟩,⟨(R u53 Z1008 53),(R u71 Z1993 71),Z2849,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3921,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1093 70),(R u121 Z2107 121),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z405 65),(R Z4016 u26 26),(R u65 Z405 65),(R u65 Z405 65)⟩,Z1417,Z2337,Z3256⟩,⟨⟨(R Z628 u69 69),Z4167,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1589,Z2450,Z3446⟩,⟨(R u65 Z824 65),(R u100 Z1851 100),(R (R Z2671 u36 36) u50 50),Z3759⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3944,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1129 7),(R Z2167 u122 122),Z3097⟩,⟨⟨Z468,Z4042,Z468,Z468⟩,Z1478,Z2362,Z3306⟩,⟨(R u70 Z676 70),Z1637,Z2477,Z3546⟩,⟨(R u27 Z903 27),(R u6 Z1918 6),Z2753,Z3806⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3968,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u56 Z1172 56),(R u100 Z2266 100),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z548 u28 28),(R Z4082 u29 29),(R Z548 u28 28),(R Z548 u28 28)⟩,Z1517,Z2382,Z3333⟩,⟨(R u71 Z723 71),Z1693,(R u114 Z2574 114),Z3619⟩,⟨(R Z976 u28 28),Z1952,(R u56 Z2811 56),Z3868⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3990,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1312,Z2313,Z3211⟩,⟨⟨Z574,Z4121,Z574,Z574⟩,Z1544,(R u43 Z2401 43),Z3385⟩,⟨Z761,(R u100 Z1778 100),(R Z2619 u59 59),Z3710⟩,⟨Z1041,(R u71 Z2000 71),(R (R Z2855 u117 117) u120 120),Z3897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3903,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u6 Z1065 6),Z2011,(R u56 Z2875 56)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3999,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1321 u122 122),Z2325,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z579,Z4138,Z579,Z579⟩,Z1564,Z2416,Z3413⟩,⟨Z775,(R u100 Z1828 100),Z2641,Z3719⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3928,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1102 70),(R (R (R Z2140 u41 41) u44 44) u58 58),(R (R Z3050 u91 91) u107 107)⟩,⟨⟨Z434,Z4024,Z434,Z434⟩,(R Z1422 u91 91),Z2343,Z3261⟩,⟨(R u6 Z647 6),(R (R Z1613 u28 28) u64 64),(R (R Z2461 u44 44) u64 64),Z3501⟩,⟨Z873,(R Z1874 u5 5),Z2682,Z3764⟩⟩,⟨⟨⟨Z188,(R Z3951 u29 29),Z188,Z188⟩,(R u71 Z1146 71),(R (R u43 (R Z2192 u41 41) 43) u44 44),(R Z3104 u122 122)⟩,⟨⟨(R u27 Z480 27),(R Z4050 u26 26),(R u27 Z480 27),(R u27 Z480 27)⟩,Z1497,Z2368,(R Z3315 u120 120)⟩,⟨(R u7 Z691 7),(R u1 Z1647 1),Z2485,Z3578⟩,⟨Z925,(R u6 Z1925 6),(R u53 Z2762 53),Z3829⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3977,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1184,Z2276,Z3192⟩,⟨⟨Z557,Z4091,Z557,Z557⟩,Z1523,(R u43 Z2387 43),Z3351⟩,⟨(R u71 Z732 71),(R u114 Z1727 114),(R u114 Z2586 114),Z3642⟩,⟨Z992,(R u7 Z1968 7),(R u53 Z2817 53),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3908 u26 26),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1074 6),(R u100 Z2038 100),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4009,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u27 Z1339 27),Z2329,Z3242⟩,⟨⟨Z612,Z4145,Z612,Z612⟩,Z1576,(R Z2430 u107 107),Z3432⟩,⟨Z784,(R u100 Z1840 100),Z2645,Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3936,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1113 7),Z2147,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z453,Z4031,Z453,Z453⟩,Z1456,Z2351,Z3293⟩,⟨(R u70 Z661 70),Z1620,Z2467,Z3512⟩,⟨(R u114 Z880 114),(R (R Z1901 u69 69) u117 117),(R u114 (R u100 Z2689 100) 114),Z3789⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3957,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1153 71),(R (R u43 (R Z2196 u41 41) 43) u59 59),(R u121 Z3143 121)⟩,⟨⟨Z501,(R Z4057 u26 26),Z501,Z501⟩,Z1509,Z2374,Z3319⟩,⟨(R u7 Z701 7),(R u65 Z1675 65),(R u121 (R u114 Z2522 114) 121),Z3602⟩,⟨(R Z945 u91 91),(R u70 Z1941 70),(R u114 Z2797 114),Z3859⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3981,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1212 u120 120),(R (R Z2301 u41 41) u61 61),Z3200⟩,⟨⟨Z565,Z4099,Z565,Z565⟩,Z1531,Z2392,Z3373⟩,⟨Z746,(R u114 Z1736 114),(R (R u114 Z2592 114) u122 122),Z3665⟩,⟨Z1002,(R u7 Z1978 7),(R u53 Z2821 53),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3914,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1086 70),(R u121 Z2096 121),(R u121 Z2937 121)⟩,⟨⟨(R u65 Z396 65),Z4013,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1414,Z2334,Z3246⟩,⟨⟨Z622,Z4157,Z622,Z622⟩,(R Z1585 u91 91),Z2437,Z3439⟩,⟨Z790,(R u100 Z1848 100),(R u56 Z2654 56),Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3941,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1122 7),Z2161,Z3085⟩,⟨⟨Z460,Z4037,Z460,Z460⟩,(R Z1475 u89 89),Z2359,Z3300⟩,⟨(R u70 Z670 70),Z1634,Z2471,Z3524⟩,⟨(R u114 Z889 114),(R u6 Z1912 6),(R (R u53 Z2724 53) u61 61),Z3801⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3963,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1163,(R u100 Z2263 100),Z3178⟩,⟨⟨Z527,(R Z4077 u29 29),Z527,Z527⟩,Z1513,Z2379,Z3327⟩,⟨(R u71 Z714 71),(R u65 Z1682 65),(R u114 Z2568 114),Z3616⟩,⟨Z951,(R u70 Z1949 70),(R u56 (R u53 Z2808 53) 56),Z3863⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z3987 u29 29),(R u71 Z308 71),(R u71 Z308 71)⟩,Z1306,Z2307,(R Z3207 u122 122)⟩,⟨⟨Z569,Z4115,Z569,Z569⟩,(R u27 Z1540 27),Z2396,Z3380⟩,⟨Z755,(R Z1769 u36 36),(R (R Z2615 u49 49) u59 59),Z3696⟩,⟨(R (R (R Z1025 u5 5) u17 17) u29 29),(R u71 Z1994 71),Z2850,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3922,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1095 70),(R u121 Z2109 121),(R (R u121 (R Z2945 u89 89) 121) u122 122)⟩,⟨⟨(R u65 Z409 65),(R Z4018 u29 29),(R u65 Z409 65),(R u65 Z409 65)⟩,Z1418,Z2339,Z3257⟩,⟨Z633,Z1590,(R (R Z2456 u44 44) u64 64),Z3469⟩,⟨(R u65 Z830 65),Z1852,(R u114 Z2675 114),Z3760⟩⟩,⟨⟨⟨Z141,Z3945,Z141,Z141⟩,(R u7 Z1130 7),(R Z2168 u122 122),(R Z3099 u122 122)⟩,⟨⟨Z469,Z4045,Z469,Z469⟩,(R Z1479 u89 89),Z2363,Z3309⟩,⟨(R u70 Z677 70),Z1638,Z2481,Z3572⟩,⟨Z905,(R u6 Z1920 6),(R u56 (R u53 Z2755 53) 56),Z3823⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3973,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1174,(R u100 Z2267 100),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R (R Z550 u28 28) u44 44),(R Z4084 u29 29),(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1518,(R u43 Z2383 43),Z3335⟩,⟨(R u71 Z726 71),Z1698,(R u114 Z2577 114),Z3620⟩,⟨(R Z977 u28 28),Z1958,(R u56 Z2812 56),Z3873⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3993,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1317 u89 89) u122 122),Z2315,Z3231⟩,⟨⟨Z575,Z4122,Z575,Z575⟩,(R u27 Z1552 27),Z2406,Z3386⟩,⟨Z763,Z1784,(R (R Z2620 u49 49) u59 59),Z3713⟩,⟨(R (R Z1053 u69 69) u117 117),(R u71 Z2002 71),(R (R Z2856 u117 117) u120 120),Z3898⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3904,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u6 Z1069 6),(R u56 Z2019 56),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4000,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u27 (R u25 Z1333 25) 27),Z2326,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z580,Z4139,Z580,Z580⟩,Z1569,Z2418,Z3415⟩,⟨Z777,(R u100 Z1829 100),Z2642,Z3721⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3933,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1103 70),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3052⟩,⟨⟨(R (R Z442 u9 9) u26 26),Z4026,(R (R Z442 u9 9) u26 26),(R (R Z442 u9 9) u26 26)⟩,(R Z1423 u91 91),Z2345,Z3262⟩,⟨(R u6 Z648 6),Z1614,Z2462,Z3505⟩,⟨(R u114 Z875 114),Z1880,(R u100 Z2683 100),Z3784⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3952 u29 29),(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1148 71),(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59),(R u121 Z3132 121)⟩,⟨⟨(R u43 Z481 43),(R Z4052 u26 26),(R u43 Z481 43),(R u43 Z481 43)⟩,(R (R Z1502 u26 26) u29 29),Z2369,(R Z3316 u120 120)⟩,⟨(R u7 Z694 7),(R u1 Z1653 1),Z2486,Z3579⟩,⟨Z928,(R u70 Z1935 70),(R u56 Z2767 56),Z3830⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3978,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1191,Z2278,Z3193⟩,⟨⟨Z561,Z4093,Z561,Z561⟩,Z1525,(R u43 Z2388 43),Z3352⟩,⟨Z735,(R u100 Z1730 100),(R (R u114 Z2588 114) u122 122),Z3645⟩,⟨Z999,(R u7 Z1971 7),(R u53 Z2818 53),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3911 u29 29),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1076 6),(R u100 Z2042 100),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4010,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),Z2330,Z3243⟩,⟨⟨Z613,Z4146,Z613,Z613⟩,(R Z1581 u91 91),(R Z2433 u107 107),Z3433⟩,⟨Z786,(R u100 Z1841 100),Z2646,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3937,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1116 7),Z2148,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z454,(R Z4032 u26 26),Z454,Z454⟩,Z1457,Z2356,Z3294⟩,⟨(R u70 Z664 70),Z1623,Z2468,Z3517⟩,⟨Z882,(R (R Z1904 u69 69) u117 117),(R u100 Z2693 100),Z3791⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3958,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1155 71),(R u100 Z2260 100),(R u121 Z3144 121)⟩,⟨⟨(R (R Z524 u91 91) u107 107),(R Z4060 u26 26),(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,Z1510,Z2376,Z3320⟩,⟨(R u7 Z703 7),(R u65 Z1676 65),(R u121 (R u114 Z2523 114) 121),Z3613⟩,⟨(R Z948 u91 91),(R u70 Z1944 70),(R (R Z2803 u117 117) u120 120),Z3860⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3982,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1213 u120 120),Z2303,Z3204⟩,⟨⟨Z566,Z4100,Z566,Z566⟩,Z1533,(R u43 Z2393 43),Z3375⟩,⟨Z749,Z1746,(R (R u114 Z2593 114) u122 122),Z3670⟩,⟨Z1003,(R u71 Z1988 71),Z2823,Z3882⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3917,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1089 70),(R u121 Z2098 121),(R u121 Z2939 121)⟩,⟨⟨(R u65 Z399 65),Z4014,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1415,Z2335,Z3247⟩,⟨⟨Z625,Z4165,Z625,Z625⟩,(R Z1586 u91 91),Z2439,Z3441⟩,⟨Z791,(R u100 Z1849 100),Z2656,Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3942,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1124 7),(R Z2164 u122 122),Z3088⟩,⟨⟨Z463,Z4039,Z463,Z463⟩,(R Z1476 u89 89),Z2360,Z3302⟩,⟨(R u70 Z673 70),Z1635,Z2473,Z3525⟩,⟨Z892,(R u6 Z1914 6),(R (R u53 (R Z2725 u49 49) 53) u61 61),Z3803⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3964,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1168,(R u100 Z2264 100),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z528,(R Z4079 u29 29),Z528,Z528⟩,Z1514,Z2380,Z3328⟩,⟨(R u71 Z720 71),(R u65 Z1684 65),(R u114 Z2570 114),Z3617⟩,⟨Z957,(R u70 Z1950 70),(R u56 (R u53 Z2809 53) 56),Z3864⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z3988 u29 29),(R u71 Z309 71),(R u71 Z309 71)⟩,Z1307,Z2309,(R Z3209 u122 122)⟩,⟨⟨Z570,Z4117,Z570,Z570⟩,(R u27 Z1541 27),Z2398,Z3382⟩,⟨Z758,(R u100 Z1773 100),(R (R Z2616 u49 49) u59 59),Z3707⟩,⟨Z1032,(R u71 Z1997 71),(R (R Z2853 u117 117) u120 120),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3923,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1097 70),(R Z2112 u107 107),(R u121 Z3026 121)⟩,⟨⟨(R u65 Z412 65),Z4019,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1419,Z2340,Z3258⟩,⟨(R u6 Z635 6),(R (R Z1609 u28 28) u64 64),(R Z2457 u44 44),Z3470⟩,⟨(R Z840 u89 89),(R u53 Z1860 53),(R u114 (R u100 Z2676 100) 114),Z3761⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3946,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u71 Z1139 71),(R Z2169 u122 122),(R Z3100 u122 122)⟩,⟨⟨Z472,Z4046,Z472,Z472⟩,(R Z1480 u89 89),Z2365,(R Z3311 u120 120)⟩,⟨(R u70 Z679 70),Z1639,Z2482,Z3574⟩,⟨(R u27 Z907 27),(R u6 Z1921 6),(R u56 (R u53 Z2756 53) 56),Z3826⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3974,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u56 Z1176 56),Z2268,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R (R Z551 u28 28) u44 44),(R Z4087 u29 29),(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1519,Z2384,Z3337⟩,⟨(R u71 Z727 71),(R (R Z1716 u36 36) u50 50),(R u114 Z2579 114),Z3632⟩,⟨Z980,(R u7 Z1962 7),(R u56 Z2813 56),Z3874⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3994,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1318 u89 89) u122 122),Z2317,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z576,Z4132,Z576,Z576⟩,(R u27 Z1553 27),Z2410,Z3388⟩,⟨Z769,(R Z1798 u107 107),Z2623,Z3715⟩,⟨(R (R Z1054 u69 69) u117 117),(R u71 Z2003 71),(R u56 Z2862 56),Z3900⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476683 ok2476683)
