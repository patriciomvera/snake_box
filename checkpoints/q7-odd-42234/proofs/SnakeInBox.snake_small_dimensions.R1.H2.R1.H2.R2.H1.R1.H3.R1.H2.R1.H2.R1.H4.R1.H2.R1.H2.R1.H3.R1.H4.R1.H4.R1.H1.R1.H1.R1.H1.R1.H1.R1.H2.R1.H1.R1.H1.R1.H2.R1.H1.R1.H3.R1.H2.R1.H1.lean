import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2471488 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3178809) (lf 155653) (lf 155653)) (node (lf 8338730055520019054755) (lf 128654940913716) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1581121) (lf 6913024067)) (node (node (lf 253959) (lf 3277149) (lf 253959) (lf 253959)) (lf 129204227498147) (lf 40136939708425) (lf 7584194637)) (node (node (lf 117110136348821) (lf 57349) (lf 117110136348821) (lf 117110136348821)) (lf 1532083) (lf 62127843418185) (lf 25233924152)) (node (node (lf 4093911069) (lf 16643981319) (lf 4093911069) (lf 4093911069)) (lf 136902151184565) (lf 1558296054712647754) (lf 3260685))) (node (node (node (lf 1597603) (lf 3408193) (lf 1597603) (lf 1597603)) (node (lf 810742502000967812) (lf 119859653066816) (lf 810742502000967812) (lf 810742502000967812)) (lf 9445602263833815416992) (lf 1603340847549022244)) (node (node (lf 270353) (lf 3359079) (lf 270353) (lf 270353)) (lf 7315365933) (lf 129206375243971) (lf 1080994218401956012)) (node (node (lf 31337759301653) (lf 12885426181) (lf 31337759301653) (lf 31337759301653)) (lf 11363464596172608782372) (lf 680003) (lf 2072701)) (node (node (lf 1302559) (lf 14227767313) (lf 1302559) (lf 1302559)) (lf 103916399583387) (lf 999920078253801626) (lf 3162391))) (node (node (node (lf 1122439) (lf 3408201) (lf 1122439) (lf 1122439)) (node (lf 8486285992611741450374) (lf 14227865684) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 14161633475) (lf 132506789404841)) (node (node (lf 5570256915) (lf 3285391) (lf 5570256915) (lf 5570256915)) (lf 96768768688294) (lf 6241755205) (lf 1657386792527724592)) (node (node (lf 7969714099905612644488) (lf 16643981317) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12416508055) (lf 1531274456545771540) (lf 1153060608667254972)) (node (node (lf 53330676293663) (lf 92369177608216) (lf 53330676293663) (lf 53330676293663)) (lf 35738221977629) (lf 68725987057741) (lf 3211553))) (node (node (node (lf 368669) (lf 3473749) (lf 368669) (lf 368669)) (node (lf 128105521225897) (lf 16912449632) (lf 128105521225897) (lf 128105521225897)) (lf 116561924366468) (lf 130307900137643)) (node (node (lf 29139004497941) (lf 3408249) (lf 29139004497941) (lf 29139004497941)) (lf 132504104607913) (lf 5436465223) (lf 679987)) (node (node (lf 120407060603027) (lf 12885426183) (lf 120407060603027) (lf 120407060603027)) (lf 66524816023577) (lf 990910679573102740) (lf 3293443)) (node (node (lf 3422855203) (lf 11274879016) (lf 3422855203) (lf 3422855203)) (lf 139100906021021) (lf 1135028616763637916) (lf 3162411)))) (node (node (node (node (lf 286739) (lf 3359035) (lf 286739) (lf 286739)) (node (lf 3557072931) (lf 105565599039546) (lf 3557072931) (lf 3557072931)) (lf 4362543137) (lf 15504007363)) (node (node (lf 1302673) (lf 3408225) (lf 1302673) (lf 1302673)) (lf 129205167022243) (lf 12101424440460528091144) (lf 8389501005)) (node (node (lf 1237015) (lf 139269) (lf 1237015) (lf 1237015)) (lf 12550824083) (lf 101553901283135817486237712) (lf 141303956299993)) (node (node (lf 6241624093) (lf 10200743953) (lf 6241624093) (lf 6241624093)) (lf 106115288604825) (lf 1558295504352788506) (lf 3211535))) (node (node (node (lf 172037) (lf 3547567) (lf 172037) (lf 172037)) (node (lf 1324080283297005574) (lf 131954281152576) (lf 1324080283297005574) (lf 1324080283297005574)) (lf 5570601027) (lf 6912794663)) (node (node (lf 1319057) (lf 3506535) (lf 1319057) (lf 1319057)) (lf 12684992683) (lf 129207314800843) (lf 925803)) (node (node (lf 31338296188949) (lf 14227767301) (lf 31338296188949) (lf 31338296188949)) (lf 11363464596172608667668) (lf 14698586323) (lf 208915598639164)) (node (node (lf 2080595991) (lf 786449) (lf 2080595991) (lf 2080595991)) (lf 103366643761306) (lf 53332555817045) (lf 3293463))) (node (node (node (lf 40134926082057) (lf 3539273) (lf 40134926082057) (lf 40134926082057)) (node (lf 89462576903014139050622984) (lf 136353669906516) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 46734412128323) (lf 1117024664621465768)) (node (node (lf 12013707411) (lf 3441009) (lf 12013707411) (lf 12013707411)) (lf 62126769446957) (lf 13758980293) (lf 141303419347121)) (node (node (lf 1269787) (lf 139271) (lf 1269787) (lf 1269787)) (lf 1107986675349635222) (lf 121510599237843) (lf 141303956250817)) (node (node (lf 53330676293657) (lf 10201137176) (lf 53330676293657) (lf 53330676293657)) (lf 68723570810925) (lf 105180088500219139439820828) (lf 3522851))) (node (node (node (lf 1286289) (lf 3408215) (lf 1286289) (lf 1286289)) (node (lf 8560118005452542083208) (lf 138553901154406) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 56629748359235) (lf 129758144315562)) (node (node (lf 83417800140907063963435012) (lf 3506553) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 8855301943827497287824) (lf 647239) (lf 2023603)) (node (node (lf 120409073901723) (lf 14227767303) (lf 120409073901723) (lf 120409073901723)) (lf 12953526453) (lf 188021991850006) (lf 3449251)) (node (node (lf 6644097059) (lf 126455112319016) (lf 6644097059) (lf 6644097059)) (lf 139101174472877) (lf 14966964382) (lf 3457325)))) (node (node (node (node (lf 1204357) (lf 3522875) (lf 1204357) (lf 1204357)) (node (lf 3557138469) (lf 12483035194) (lf 3557138469) (lf 3557138469)) (lf 141300197728441) (lf 1053968771877191842)) (node (node (lf 1433735) (lf 3514795) (lf 1433735) (lf 1433735)) (lf 1417261) (lf 1663051) (lf 132507057873101)) (node (node (lf 87421443301523) (lf 10200743941) (lf 87421443301523) (lf 87421443301523)) (lf 31339638579221) (lf 131955422773392) (lf 141303956185273)) (node (node (lf 14832345243) (lf 12080021521) (lf 14832345243) (lf 14832345243)) (lf 9150449853405299277976) (lf 121510733439179) (lf 3326223))) (node (node (node (lf 1220741) (lf 3178821) (lf 1220741) (lf 1220741)) (node (lf 127004935774371) (lf 14630469704) (lf 127004935774371) (lf 127004935774371)) (lf 6644392003) (lf 127008828350631)) (node (node (lf 1543675923) (lf 3457387) (lf 1543675923) (lf 1543675923)) (lf 15906250925) (lf 1679437) (lf 876647)) (node (node (lf 10330428900450345598984) (lf 786437) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 103915996881045) (lf 14698569875) (lf 141304224653533)) (node (node (lf 10805829783) (lf 15704342545) (lf 10805829783) (lf 10805829783)) (lf 35738222026805) (lf 51133398294605) (lf 3473689))) (node (node (node (lf 684626317392527492) (lf 3260747) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10920724719606218145800) (lf 128657491050586) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 5167980613) (lf 1925227)) (node (node (lf 12013756563) (lf 3359091) (lf 12013756563) (lf 12013756563)) (lf 11216124835161333661712) (lf 14832771277) (lf 1153054011597586640)) (node (node (lf 50031738740763) (lf 10200743943) (lf 50031738740763) (lf 50031738740763)) (lf 35737953542185) (lf 121510599237781) (lf 141303889133760)) (node (node (lf 106113677910169) (lf 126454038577176) (lf 106113677910169) (lf 106113677910169)) (lf 106115557187765) (lf 121510733455565) (lf 3227943))) (node (node (node (lf 1417349) (lf 3539287) (lf 1417349) (lf 1417349)) (node (lf 32438613270563) (lf 136355548954736) (lf 32438613270563) (lf 32438613270563)) (lf 6912794691) (lf 7584194667)) (node (node (lf 99516071190675) (lf 3375485) (lf 99516071190675) (lf 99516071190675)) (lf 3557187603) (lf 13893198023) (lf 135255098540210)) (node (node (lf 981886983952629915) (lf 786439) (lf 981886983952629915) (lf 981886983952629915)) (lf 12953526441) (lf 16644776148) (lf 3383707)) (node (node (lf 11476967587) (lf 138549740404776) (lf 11476967587) (lf 11476967587)) (lf 7084401006900703232156) (lf 1585320401323032608) (lf 3195187)))) (node (node (node (node (lf 1335431) (lf 3211583) (lf 1335431) (lf 1335431)) (node (lf 99517413499043) (lf 136351925076026) (lf 99517413499043) (lf 99517413499043)) (lf 1153027620096901296) (lf 7315431461)) (node (node (lf 1695919) (lf 3424613) (lf 1695919) (lf 1695919)) (lf 4094042157) (lf 12175328513094859710530) (lf 139104396091597)) (node (node (lf 711652314142883974) (lf 12080021509) (lf 711652314142883974) (lf 711652314142883974)) (lf 33538930286629) (lf 6107603027) (lf 1153058410315186360)) (node (node (lf 12684861589) (lf 12885426193) (lf 12684861589) (lf 12684861589)) (lf 3959840795) (lf 122610245066907) (lf 3178773))) (node (node (node (lf 73735) (lf 3162439) (lf 73735) (lf 73735)) (node (lf 11745419427) (lf 16107044936) (lf 11745419427) (lf 11745419427)) (lf 14161584323) (lf 9076843046387410583718)) (node (node (lf 1812127763) (lf 3309933) (lf 1812127763) (lf 1812127763)) (lf 8707709976289488486564) (lf 7315497035) (lf 1974385)) (node (node (lf 119307280507017) (lf 15704342533) (lf 119307280507017) (lf 119307280507017)) (lf 828761849185206420) (lf 51132995624981) (lf 140754468831452)) (node (node (lf 14966579351) (lf 16643981329) (lf 14966579351) (lf 14966579351)) (lf 68723570860085) (lf 68725718605853) (lf 3195163))) (node (node (node (lf 630801) (lf 3342673) (lf 630801) (lf 630801)) (node (lf 128104447402149) (lf 15435874400) (lf 128104447402149) (lf 128104447402149)) (lf 117111747289283) (lf 7181459531)) (node (node (lf 15944596496403) (lf 3506547) (lf 15944596496403) (lf 15944596496403)) (lf 132504104607919) (lf 15906611405) (lf 1153054011328954544)) (node (node (lf 87421711769747) (lf 12080021511) (lf 87421711769747) (lf 87421711769747)) (lf 66524279119913) (lf 8117540287063797563540) (lf 3219847)) (node (node (lf 864779649611399312) (lf 138548666662936) (lf 864779649611399312) (lf 864779649611399312)) (lf 103916399665325) (lf 139103053766813) (lf 3424553))) (node (node (node (lf 1679533) (lf 3490139) (lf 1679533) (lf 1679533)) (lf 1342130966965354539) (lf 113263053914246) (lf 7315742765)) (node (node (lf 117110136283283) (lf 3473789) (lf 117110136283283) (lf 117110136283283)) (lf 1482931) (lf 1712209) (lf 2039929)) (node (node (lf 1946378261) (lf 15704342535) (lf 1946378261) (lf 1946378261)) (lf 16711622825) (lf 16644776088) (lf 3326217)) (node (node (lf 12013854883) (lf 116560312827956) (lf 12013854883) (lf 12013854883)) (lf 532539) (lf 843875) (lf 3424565))))) (node (node (node (node (node (lf 286725) (lf 3211577) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 131953475846196) (lf 1351717) (lf 1351717)) (lf 4362575929) (lf 6913024035)) (node (node (lf 647175) (lf 3342685) (lf 647175) (lf 647175)) (lf 129205167038635) (lf 44535120453641) (lf 7584194605)) (node (node (lf 6641530511650192507012) (lf 1105925) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1466531) (lf 62128917192781) (lf 25233924152)) (node (node (lf 6241394717) (lf 16644104312) (lf 6241394717) (lf 6241394717)) (lf 101716973658265) (lf 1558296054712647706) (lf 3293453))) (node (node (node (lf 873787397950718084) (lf 3440961) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 810742502202318980) (lf 12885688384) (lf 810742502202318980) (lf 810742502202318980)) (lf 1597507) (lf 195720318058532)) (node (node (lf 401425) (lf 3408231) (lf 401425) (lf 401425)) (lf 90673421238059478307651620) (lf 129207314784459) (lf 1135037413930401964)) (node (node (lf 18143619768329) (lf 12885991488) (lf 18143619768329) (lf 18143619768329)) (lf 11363464596172608782356) (lf 679955) (lf 68726792364093)) (node (node (lf 2214846491) (lf 14228267092) (lf 2214846491) (lf 2214846491)) (lf 102816351084699) (lf 990912328639266970) (lf 3211543))) (node (node (node (lf 1237127) (lf 3424585) (lf 1237127) (lf 1237127)) (node (lf 1384489) (lf 126458065109076) (lf 1384489) (lf 1384489)) (lf 8338874188302428700867) (lf 136904835915945)) (node (node (lf 82814444134824463330082835) (lf 3309935) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1450033) (lf 7315497029) (lf 141303419347177)) (node (node (lf 7969822186296669536392) (lf 16644087928) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101167016493206) (lf 1531270608053633044) (lf 141304224751857)) (node (node (lf 35736342732825) (lf 98966247473176) (lf 35736342732825) (lf 35736342732825)) (lf 68723839311925) (lf 68725987057693) (lf 3277089))) (node (node (node (lf 630813) (lf 3490133) (lf 630813) (lf 630813)) (node (lf 128104984289417) (lf 128658296356966) (lf 128104984289417) (lf 128104984289417)) (lf 1630279) (lf 129207851638955)) (node (node (lf 46731190542357) (lf 3424633) (lf 46731190542357) (lf 46731190542357)) (lf 7084346957107568115856) (lf 663631) (lf 203416228479026)) (node (node (lf 120409073885339) (lf 12886007872) (lf 120409073885339) (lf 120409073885339)) (lf 66524279021593) (lf 5570617367) (lf 3326211)) (node (node (lf 6644080675) (lf 116559507521576) (lf 6644080675) (lf 6644080675)) (lf 106115557138605) (lf 1135028616360984732) (lf 3195179)))) (node (node (node (node (lf 548883) (lf 3391803) (lf 548883) (lf 548883)) (node (lf 29140078370853) (lf 12482838586) (lf 29140078370853) (lf 29140078370853)) (lf 4362477601) (lf 15504007331)) (node (node (lf 1433745) (lf 3440993) (lf 1433745) (lf 1433745)) (lf 837765199746654370) (lf 1477220814650114056) (lf 8389500973)) (node (node (lf 1677910035) (lf 1187845) (lf 1677910035) (lf 1677910035)) (lf 1482805) (lf 101553901350691461298487312) (lf 136905775456473)) (node (node (lf 10805813403) (lf 10201735192) (lf 10805813403) (lf 10805813403)) (lf 136902151184553) (lf 122610379350227) (lf 3244303))) (node (node (node (lf 303109) (lf 3359043) (lf 303109) (lf 303109)) (node (lf 1324114368157466630) (lf 136352327729216) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 6644342851) (lf 1612345298024710182)) (node (node (lf 1450129) (lf 3539303) (lf 1450129) (lf 1450129)) (lf 15906218155) (lf 129207314768067) (lf 925799)) (node (node (lf 10330320810210796666888) (lf 14228168788) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 103916265447603) (lf 14295916739) (lf 1711436585126035516)) (node (node (lf 253979) (lf 1187936) (lf 253979) (lf 253979)) (lf 846779546229620890) (lf 53332555817037) (lf 3375385))) (node (node (node (lf 79790579942186610048679940) (lf 3162443) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10920724719606218145828) (lf 138552693194836) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 5167947843) (lf 131957033582760)) (node (node (lf 14161191059) (lf 3457393) (lf 14161191059) (lf 14161191059)) (lf 62126769446953) (lf 14832738507) (lf 141303419314385)) (node (node (lf 32437539397651) (lf 1187847) (lf 32437539397651) (lf 32437539397651)) (lf 135252279607446) (lf 121510330785941) (lf 141304157634800)) (node (node (lf 87045020344130017658339344) (lf 116558433779736) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 68723570810909) (lf 105181121531399715726917660) (lf 3195173))) (node (node (node (lf 1417361) (lf 3424599) (lf 1417361) (lf 1417361)) (node (lf 8560118009301034123400) (lf 131957099724906) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5302198343) (lf 1062978719843958954)) (node (node (lf 83418980732527781374738436) (lf 3539321) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1466419) (lf 14027448523) (lf 1859795)) (node (node (lf 120409073868947) (lf 14228185172) (lf 120409073868947) (lf 120409073868947)) (lf 12416622761) (lf 22951804950) (lf 3482023)) (node (node (lf 6644129827) (lf 128654135607336) (lf 6644129827) (lf 6644129827)) (lf 139101174472861) (lf 53332555735073) (lf 3178801)))) (node (node (node (node (lf 1335429) (lf 3277117) (lf 1335429) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 126456320278586) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 141300197728433) (lf 7315677253)) (node (node (lf 1695879) (lf 3539297) (lf 1695879) (lf 1695879)) (lf 3020251173) (lf 58829979623499) (lf 132507057873069)) (node (node (lf 10268893331) (lf 10201636888) (lf 10268893331) (lf 10268893331)) (lf 33538661834789) (lf 131955422757008) (lf 141303956054201)) (node (node (lf 10805813397) (lf 12080783412) (lf 10805813397) (lf 10805813397)) (lf 1531963) (lf 121510733439131) (lf 3358995))) (node (node (node (lf 1351813) (lf 3195205) (lf 1351813) (lf 1351813)) (node (lf 11745435815) (lf 786504) (lf 11745435815) (lf 11745435815)) (lf 97322144410151951708749891) (lf 1108013067185963206)) (node (node (lf 1812111379) (lf 3178861) (lf 1812111379) (lf 1812111379)) (lf 12684992677) (lf 5436448843) (lf 876623)) (node (node (lf 10330428900450345582600) (lf 1089632) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 6936804533563976614036) (lf 981901281160872082) (lf 141304224653501)) (node (node (lf 14966595743) (lf 15704662122) (lf 14966595743) (lf 14966595743)) (lf 68723839311931) (lf 68725718605909) (lf 3490073))) (node (node (node (lf 756683911430455428) (lf 3342667) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 10920724719606218129416) (lf 131956025983066) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 5704851525) (lf 7315742795)) (node (node (lf 14161240211) (lf 3391859) (lf 14161240211) (lf 14161240211)) (lf 97318524526761) (lf 15906513101) (lf 1153054011597586608)) (node (node (lf 50031738707987) (lf 10201653272) (lf 50031738707987) (lf 50031738707987)) (lf 35737953542169) (lf 119311307415701) (lf 3162371)) (node (node (lf 106113677893785) (lf 128653061865496) (lf 106113677893785) (lf 106113677893785)) (lf 106115557187757) (lf 139103053766869) (lf 3309863))) (node (node (node (lf 1679493) (lf 3359067) (lf 1679493) (lf 1679493)) (node (lf 58827831877675) (lf 138554572243056) (lf 58827831877675) (lf 58827831877675)) (lf 6912860231) (lf 68727060930667)) (node (node (lf 117108257235091) (lf 3391869) (lf 117108257235091) (lf 117108257235091)) (lf 3959840803) (lf 14966972619) (lf 16712130791)) (node (node (lf 981886983818403986) (lf 1106016) (lf 981886983818403986) (lf 981886983818403986)) (lf 12953526425) (lf 14564360344) (lf 3178761)) (node (node (lf 12013838499) (lf 102266661453876) (lf 12013838499) (lf 12013838499)) (lf 9298023808194401632412) (lf 193520556703776) (lf 3277107)))) (node (node (node (node (lf 1597575) (lf 3277119) (lf 1597575) (lf 1597575)) (node (lf 99517413531813) (lf 138550948364346) (lf 99517413531813) (lf 99517413531813)) (lf 1153027620096901280) (lf 195720318304324)) (node (node (lf 927837191354318982) (lf 3457381) (lf 927837191354318982) (lf 927837191354318982)) (lf 7315267629) (lf 12175328519692063703115) (lf 139104396091565)) (node (node (lf 1253401) (lf 12080685108) (lf 1253401) (lf 1253401)) (lf 33538930286613) (lf 5704933443) (lf 1153058410315055288)) (node (node (lf 14832345237) (lf 12886089792) (lf 14832345237) (lf 14832345237)) (lf 11584825526706189451290) (lf 122610245001371) (lf 3195157))) (node (node (node (lf 188423) (lf 3227975) (lf 188423) (lf 188423)) (node (lf 127005338427555) (lf 16643981384) (lf 127005338427555) (lf 127005338427555)) (lf 15235326147) (lf 1108013067185733798)) (node (node (lf 3422740499) (lf 3342701) (lf 3422740499) (lf 3422740499)) (lf 11879702699) (lf 5436448837) (lf 7584194641)) (node (node (lf 119307817394325) (lf 15704563818) (lf 119307817394325) (lf 119307817394325)) (lf 846776247694688404) (lf 46734814781461) (lf 140754468831420)) (node (node (lf 999887088878043286) (lf 16644186232) (lf 999887088878043286) (lf 999887088878043286)) (lf 68723570860077) (lf 53332555767885) (lf 3244315))) (node (node (node (lf 237573) (lf 3375445) (lf 237573) (lf 237573)) (node (lf 128104984289447) (lf 15704342624) (lf 128104984289447) (lf 128104984289447)) (lf 112163408068740) (lf 13355929156955920744490)) (node (node (lf 29138736029715) (lf 3539315) (lf 29138736029715) (lf 29138736029715)) (lf 106114751766697) (lf 8707854109071898132676) (lf 9445818463007429755056)) (node (node (lf 102815008792731) (lf 12080701492) (lf 102815008792731) (lf 102815008792731)) (lf 66524279119897) (lf 990910679573217428) (lf 3227907)) (node (node (lf 1335331) (lf 98967321215016) (lf 1335331) (lf 1335331)) (lf 103916399665309) (lf 139103053717709) (lf 3457321))) (node (node (node (lf 918828892453732484) (lf 3539291) (lf 918828892453732484) (lf 918828892453732484)) (lf 102816082665643) (lf 126457193447558) (lf 68726792478797)) (node (node (lf 99516339658901) (lf 3506557) (lf 99516339658901) (lf 99516339658901)) (lf 12550840499) (lf 53331750412361) (lf 3080313)) (node (node (lf 4093878299) (lf 15704580202) (lf 4093878299) (lf 4093878299)) (lf 16711622809) (lf 1794139) (lf 3178765)) (node (node (lf 15235080355) (lf 119858847760436) (lf 15235080355) (lf 15235080355)) (lf 532511) (lf 876643) (lf 3473717))))) (node (node (node (node (node (lf 155655) (lf 3277113) (lf 155655) (lf 155655)) (node (lf 29139809902627) (lf 136351522422836) (lf 29139809902627) (lf 29139809902627)) (lf 4362575921) (lf 7181459523)) (node (node (lf 647199) (lf 3318163) (lf 647199) (lf 647199)) (lf 102816082649251) (lf 44535120437257) (lf 68727060930637)) (node (node (lf 7822122132367603810436) (lf 1089543) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1466515) (lf 62128917192777) (lf 25233924152)) (node (node (lf 4093878293) (lf 16912449543) (lf 4093878293) (lf 4093878293)) (lf 136901614280873) (lf 1558296054712582170) (lf 3326221))) (node (node (node (lf 1089541) (lf 3473729) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 126456722931776) (lf 1368103) (lf 1368103)) (lf 4765294659) (lf 1892455)) (node (node (lf 663569) (lf 3424615) (lf 663569) (lf 663569)) (lf 11879686315) (lf 120410416439491) (lf 1135039063399170220)) (node (node (lf 31338296188951) (lf 589829) (lf 31338296188951) (lf 31338296188951)) (lf 11363446580124630417428) (lf 6107586627) (lf 208915598770268)) (node (node (lf 2214846487) (lf 14630469649) (lf 2214846487) (lf 2214846487)) (lf 103366643826858) (lf 999919527894007962) (lf 3227927))) (node (node (node (lf 1368199) (lf 3457353) (lf 1368199) (lf 1368199)) (node (lf 22542605918217) (lf 128657088397396) (lf 22542605918217) (lf 22542605918217)) (lf 1613893) (lf 136905372803241)) (node (node (lf 10134659219) (lf 3342703) (lf 10134659219) (lf 10134659219)) (lf 35737416605737) (lf 7315628109) (lf 132507057856721)) (node (node (lf 7969822190145161576584) (lf 16912449541) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 135252279705766) (lf 12544200348022960848916) (lf 141304224751809)) (node (node (lf 53328528777241) (lf 102264782405656) (lf 53328528777241) (lf 53328528777241)) (lf 68723839311917) (lf 68725718556749) (lf 3293473))) (node (node (node (lf 630829) (lf 3539285) (lf 630829) (lf 630829)) (node (lf 6789194545579406164104) (lf 131956831289446) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 43435608825923) (lf 129758144512202)) (node (node (lf 46732801155093) (lf 3449251) (lf 46732801155093) (lf 46732801155093)) (lf 8855234388183685070992) (lf 5302214727) (lf 2023651)) (node (node (lf 102815008776339) (lf 589831) (lf 102815008776339) (lf 102815008776339)) (lf 11511056563710483300376) (lf 22951903302) (lf 3350935)) (node (node (lf 2886000675) (lf 119858042454056) (lf 2886000675) (lf 2886000675)) (lf 106115557138589) (lf 14967062734) (lf 3244331)))) (node (node (node (node (lf 548899) (lf 3440955) (lf 548899) (lf 548899)) (node (lf 3020234789) (lf 116560715481146) (lf 3020234789) (lf 3020234789)) (lf 11806208974138999439392) (lf 15772442819)) (node (node (lf 1695889) (lf 3473761) (lf 1695889) (lf 1695889)) (lf 1053937981860438178) (lf 1477224663142154248) (lf 110016824881924623630434348)) (node (node (lf 2080579607) (lf 1089553) (lf 2080579607) (lf 2080579607)) (lf 33538930286643) (lf 132505178595533) (lf 136905775456441)) (node (node (lf 10537361557) (lf 11274616849) (lf 10537361557) (lf 10537361557)) (lf 136902151184537) (lf 122610379350219) (lf 3260687))) (node (node (node (lf 565253) (lf 3391811) (lf 565253) (lf 565253)) (node (lf 96218610196643) (lf 138551351017536) (lf 96218610196643) (lf 96218610196643)) (lf 5033746499) (lf 128108608643239)) (node (node (lf 1712273) (lf 3359083) (lf 1712273) (lf 1712273)) (lf 11879686309) (lf 981897982156300482) (lf 7584145487)) (node (node (lf 10330428900450345598996) (lf 14630469637) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 103915996995733) (lf 14295916691) (lf 1711436585126035516)) (node (node (lf 253975) (lf 15435874321) (lf 253975) (lf 253975)) (lf 102816283967642) (lf 68725987057755) (lf 3408153))) (node (node (node (lf 79791760533807327459983364) (lf 3195211) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10920688686960707141640) (lf 14630518874) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 5704818755) (lf 136355080093864)) (node (node (lf 10403111059) (lf 3482023) (lf 10403111059) (lf 10403111059)) (lf 11215908654132547092496) (lf 15906480331) (lf 141303419314353)) (node (node (lf 50029725442067) (lf 1105937) (lf 50029725442067) (lf 50029725442067)) (lf 135251876954262) (lf 117112149942421) (lf 141304157634752)) (node (node (lf 87046200935750735069642768) (lf 119856968712216) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 95507501207548606221221916) (lf 105181121517887267174711324) (lf 3227941))) (node (node (node (lf 1679505) (lf 3473751) (lf 1679505) (lf 1679505)) (node (lf 8560118009301034107016) (lf 136355146301546) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 56630151028807) (lf 129207784521898)) (node (node (lf 83418980840616371454885892) (lf 3187075) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 3959857203) (lf 14027448519) (lf 1859763)) (node (node (lf 837756402579759250) (lf 14630469639) (lf 837756402579759250) (lf 837756402579759250)) (lf 12416622745) (lf 188021991850006) (lf 3514795)) (node (node (lf 87650737709102135901454371) (lf 131952670539816) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139100905971885) (lf 193520556802128) (lf 3211569)))) (node (node (node (node (lf 1597573) (lf 3309885) (lf 1597573) (lf 1597573)) (node (lf 95119098552483) (lf 128655343566906) (lf 95119098552483) (lf 95119098552483)) (lf 141300197728417) (lf 7315677221)) (node (node (lf 1433759) (lf 3375461) (lf 1433759) (lf 1433759)) (lf 7315234859) (lf 58829979607107) (lf 139104127639757)) (node (node (lf 10671562903) (lf 11274616837) (lf 10671562903) (lf 10671562903)) (lf 33538661834773) (lf 1728595) (lf 136904835801273)) (node (node (lf 12684894365) (lf 12482723857) (lf 12684894365) (lf 12684894365)) (lf 4094124083) (lf 121510733373595) (lf 3391763))) (node (node (node (lf 1613957) (lf 3227973) (lf 1613957) (lf 1613957)) (node (lf 127005338443943) (lf 15435874376) (lf 127005338443943) (lf 127005338443943)) (lf 13356277955) (lf 1108013067185963174)) (node (node (lf 3422724115) (lf 3195245) (lf 3422724115) (lf 3422724115)) (lf 15906218149) (lf 5167996997) (lf 843855)) (node (node (lf 119307280507029) (lf 15435874309) (lf 119307280507029) (lf 119307280507029)) (lf 846777897163571364) (lf 1744981) (lf 141304224522429)) (node (node (lf 10671579287) (lf 16107044881) (lf 10671579287) (lf 10671579287)) (lf 33539064504365) (lf 51133398294557) (lf 3522841))) (node (node (node (lf 237585) (lf 3178833) (lf 237585) (lf 237585)) (node (lf 97318121824421) (lf 136354072559706) (lf 97318121824421) (lf 97318121824421)) (lf 5704884293) (lf 7315742763)) (node (node (lf 7748434236364146507923) (lf 3424627) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751783081) (lf 14832738501) (lf 1085497268139327664)) (node (node (lf 10404224882845128286226) (lf 11274616839) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524816023605) (lf 121510330671253) (lf 3187075)) (node (node (lf 725166411895472272) (lf 131951596797976) (lf 725166411895472272) (lf 725166411895472272)) (lf 106115557187741) (lf 121510733455517) (lf 3375401))) (node (node (node (lf 1417373) (lf 3391835) (lf 1417373) (lf 1417373)) (node (lf 58827831861283) (lf 138555109113976) (lf 58827831861283) (lf 58827831861283)) (lf 98531217785703672605851654) (lf 8389501035)) (node (node (lf 99516339626131) (lf 3416479) (lf 99516339626131) (lf 99516339626131)) (lf 3959840787) (lf 14966972615) (lf 2040055)) (node (node (lf 1286173) (lf 15435874311) (lf 1286173) (lf 1286173)) (lf 16711688377) (lf 136354006204568) (lf 3211529)) (node (node (lf 15235063971) (lf 105565196386356) (lf 15235063971) (lf 15235063971)) (lf 9298010295745849426076) (lf 1585320401323032608) (lf 3375413)))) (node (node (node (node (lf 1335443) (lf 3309887) (lf 1335443) (lf 1335443)) (node (lf 774711505958748292) (lf 12885491776) (lf 774711505958748292) (lf 774711505958748292)) (lf 1153027620096835744) (lf 195720318304292)) (node (node (lf 1187857) (lf 3506533) (lf 1187857) (lf 1187857)) (lf 4094009381) (lf 129206509478091) (lf 1135039063399416012)) (node (node (lf 18143619768341) (lf 12482723845) (lf 18143619768341) (lf 18143619768341)) (lf 31339638464533) (lf 5704933395) (lf 1121531562716496056)) (node (node (lf 14832607389) (lf 589841) (lf 14832607389) (lf 14832607389)) (lf 103916399648939) (lf 999920078253867210) (lf 3227925))) (node (node (node (lf 319495) (lf 3342663) (lf 319495) (lf 319495)) (node (lf 15503515811) (lf 16912449608) (lf 15503515811) (lf 15503515811)) (lf 13624729795) (lf 1108012517094375590)) (node (node (lf 5570224147) (lf 3162479) (lf 5570224147) (lf 5570224147)) (lf 11879702695) (lf 6241787981) (lf 7583965233)) (node (node (lf 119309428007061) (lf 16107044869) (lf 119309428007061) (lf 119309428007061)) (lf 846777897163456660) (lf 51132995510293) (lf 140754468700348)) (node (node (lf 1318945) (lf 16912449553) (lf 1318945) (lf 1318945)) (lf 68723570860061) (lf 68725987057749) (lf 3277083))) (node (node (node (lf 368645) (lf 3391829) (lf 368645) (lf 368645)) (node (lf 128105521160359) (lf 16107044960) (lf 128105521160359) (lf 128105521160359)) (lf 116561454579844) (lf 130307900334283)) (node (node (lf 46730922074131) (lf 3252619) (lf 46730922074131) (lf 46730922074131)) (lf 132503030833321) (lf 1695823) (lf 811091)) (node (node (lf 120407194837147) (lf 12482723847) (lf 120407194837147) (lf 120407194837147)) (lf 35737953443865) (lf 972894631594852500) (lf 3252619)) (node (node (lf 2617548835) (lf 102265856147496) (lf 2617548835) (lf 2617548835)) (lf 139100906021045) (lf 139103053717661) (lf 3506473))) (node (node (node (lf 253969) (lf 3178845) (lf 253969) (lf 253969)) (lf 129204361732267) (lf 126457663250566) (lf 68726792478765)) (node (node (lf 117108525703317) (lf 3539325) (lf 117108525703317) (lf 117108525703317)) (lf 12148170915) (lf 62128917192783) (lf 25233924152)) (node (node (lf 6241361947) (lf 16107044871) (lf 6241361947) (lf 6241361947)) (lf 106115288703145) (lf 51133398278219) (lf 3195149)) (node (node (lf 12013887651) (lf 12080382004) (lf 12013887651) (lf 12013887651)) (lf 483359) (lf 811075) (lf 3506485))))) (node (node (node (node (node (lf 286727) (lf 3309881) (lf 286727) (lf 286727)) (node (lf 2751766563) (lf 138550545711156) (lf 2751766563) (lf 2751766563)) (lf 4362575905) (lf 15772475619)) (node (node (lf 1216014782356914182) (lf 3375457) (lf 1216014782356914182) (lf 1216014782356914182)) (lf 129205167055019) (lf 1477224663142154308) (lf 68727060930605)) (node (node (lf 7822230220957683957892) (lf 1106053) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12550824099) (lf 101553310987325458780586000) (lf 141303956300009)) (node (node (lf 6241361941) (lf 16912539772) (lf 6241361941) (lf 6241361941)) (lf 136901614280857) (lf 12765561280206010400794) (lf 3162383))) (node (node (node (lf 73733) (lf 3522881) (lf 73733) (lf 73733)) (node (lf 56627600613411) (lf 128655746220096) (lf 56627600613411) (lf 56627600613411)) (lf 5033730115) (lf 6913024071)) (node (node (lf 1187977) (lf 3457383) (lf 1187977) (lf 1187977)) (lf 11611234469) (lf 129206509461699) (lf 7584178279)) (node (node (lf 18143619751945) (lf 1089608) (lf 18143619751945) (lf 18143619751945)) (lf 11363464594523139899412) (lf 6107586579) (lf 208915598770236)) (node (node (lf 270367) (lf 14630920282) (lf 270367) (lf 270367)) (lf 103366643826842) (lf 1810525) (lf 3277079))) (node (node (node (lf 1630343) (lf 3490121) (lf 1630343) (lf 1630343)) (node (lf 26940786647049) (lf 131955623329876) (lf 26940786647049) (lf 26940786647049)) (lf 4899512387) (lf 136355549880550)) (node (node (lf 10403094675) (lf 3408241) (lf 10403094675) (lf 10403094675)) (lf 62125695672361) (lf 14027432139) (lf 132507057856689)) (node (node (lf 7969822190145161560200) (lf 16912523388) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 135252279705750) (lf 1531274456545656852) (lf 141304224686273)) (node (node (lf 53330676293661) (lf 105563317338136) (lf 53330676293661) (lf 53330676293661)) (lf 68723839311901) (lf 68725718556701) (lf 3359011))) (node (node (node (lf 9887797121271134814212) (lf 3359063) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560081976655523119240) (lf 136354877866086) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 4899528771) (lf 129758144512170)) (node (node (lf 46732801187861) (lf 3473785) (lf 46732801187861) (lf 46732801187861)) (lf 8855301943827497320592) (lf 647243) (lf 2023635)) (node (node (lf 120407194820755) (lf 1105992) (lf 120407194820755) (lf 120407194820755)) (lf 11511308769138242289688) (lf 22951903254) (lf 3416479)) (node (node (lf 3422871587) (lf 11275075624) (lf 3422871587) (lf 3422871587)) (lf 139101174472885) (lf 14967062686) (lf 3309867)))) (node (node (node (node (lf 9518817198302440767492) (lf 3506491) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3557105701) (lf 119859250413626) (lf 3557105701) (lf 3557105701)) (lf 106115557171377) (lf 15772442787)) (node (node (lf 1302663) (lf 3490145) (lf 1302663) (lf 1302663)) (lf 1053944579064422562) (lf 1477224663142137864) (lf 139104396091627)) (node (node (lf 10256524826167014998022) (lf 1187973) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 31339638579237) (lf 114912791199888) (lf 141303956185305)) (node (node (lf 12684861595) (lf 11275477032) (lf 12684861595) (lf 12684861595)) (lf 136901614182553) (lf 122610379350171) (lf 3293455))) (node (node (node (lf 1122437) (lf 3457347) (lf 1122437) (lf 1122437)) (node (lf 11342766243) (lf 14227767368) (lf 11342766243) (lf 11342766243)) (lf 6644359235) (lf 128108608413863)) (node (node (lf 1204243) (lf 3391851) (lf 1204243) (lf 1204243)) (lf 12685025453) (lf 1053955576194228418) (lf 925775)) (node (node (lf 10330428896601853558792) (lf 14630821978) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 103916265447573) (lf 14698569923) (lf 1711436585126035516)) (node (node (lf 10805829787) (lf 15436226662) (lf 10805829787) (lf 10805829787)) (lf 1548349) (lf 53332555816989) (lf 3424537))) (node (node (node (lf 79791760605864921497911300) (lf 3244363) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10920724715757726105608) (lf 126458467762266) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 46734412161093) (lf 136355549880488)) (node (node (lf 14161207443) (lf 3506545) (lf 14161207443) (lf 14161207443)) (lf 11216124826914660876304) (lf 14027432133) (lf 132506789224625)) (node (node (lf 50031738724379) (lf 1187975) (lf 50031738724379) (lf 50031738724379)) (lf 1515577) (lf 121510599237829) (lf 141304157569216)) (node (node (lf 106113677910173) (lf 10201333784) (lf 106113677910173) (lf 106113677910173)) (lf 95509714830349899919622172) (lf 105181121531399715324264476) (lf 3211559))) (node (node (node (lf 1286277) (lf 3490135) (lf 1286277) (lf 1286277)) (node (lf 1400875) (lf 138554169589866) (lf 1400875) (lf 1400875)) (lf 6912811079) (lf 1941613)) (node (node (lf 86321931657363) (lf 3219847) (lf 86321931657363) (lf 86321931657363)) (lf 3557187619) (lf 14966989007) (lf 1728691)) (node (node (lf 981871590655615122) (lf 14630838362) (lf 981871590655615122) (lf 981871590655615122)) (lf 16711622837) (lf 136903762026649) (lf 3547567)) (node (node (lf 11208532131) (lf 136350717116456) (lf 11208532131) (lf 11208532131)) (lf 139100905971869) (lf 193520556802080) (lf 3309873)))) (node (node (node (node (lf 1204359) (lf 3162431) (lf 1204359) (lf 1204359)) (node (lf 99517145063587) (lf 131953878499386) (lf 99517145063587) (lf 99517145063587)) (lf 869298094524989600) (lf 6644342821)) (node (node (lf 1695903) (lf 3391845) (lf 1695903) (lf 1695903)) (lf 3288703013) (lf 12175256455500821782594) (lf 139104127639725)) (node (node (lf 10671546515) (lf 11275378728) (lf 10671546515) (lf 10671546515)) (lf 29140480991253) (lf 696403) (lf 1153058410315186392)) (node (node (lf 14832378013) (lf 12483436602) (lf 14832378013) (lf 14832378013)) (lf 4094124059) (lf 122610245066955) (lf 3424531))) (node (node (node (lf 1105927) (lf 3342661) (lf 1105927) (lf 1105927)) (node (lf 15503532199) (lf 15704342600) (lf 15503532199) (lf 15503532199)) (lf 13624713411) (lf 1044962122311188646)) (node (node (lf 5570207763) (lf 3244397) (lf 5570207763) (lf 5570207763)) (lf 15906349229) (lf 6241755211) (lf 1648379043383132238)) (node (node (lf 119307817394327) (lf 15436128358) (lf 119307817394327) (lf 119307817394327)) (lf 846777897163571348) (lf 51132995625029) (lf 139104127525053)) (node (node (lf 14966579355) (lf 16107315312) (lf 14966579355) (lf 14966579355)) (lf 33539064504349) (lf 68725718605901) (lf 3162395))) (node (node (node (lf 368657) (lf 3211601) (lf 368657) (lf 368657)) (node (lf 92919941079177) (lf 138553095848026) (lf 92919941079177) (lf 92919941079177)) (lf 97926090784102505085681668) (lf 59930565173291)) (node (node (lf 1220629) (lf 3473779) (lf 1220629) (lf 1220629)) (lf 132503030849705) (lf 15906480325) (lf 1153054011597390000)) (node (node (lf 10404368998033204142098) (lf 11275395112) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 31339638497305) (lf 990910679573217476) (lf 3195139)) (node (node (lf 864779649745649808) (lf 136349643374616) (lf 864779649745649808) (lf 864779649745649808)) (lf 139101174472891) (lf 139103053766861) (lf 3408169))) (node (node (node (lf 1679517) (lf 3440987) (lf 1679517) (lf 1679517)) (lf 1342130966025822242) (lf 127007486173379) (lf 7315742797)) (node (node (lf 117108525670547) (lf 3441021) (lf 117108525670547) (lf 117108525670547)) (lf 11289668610479358230546) (lf 999913480378728646) (lf 2023655)) (node (node (lf 2214830107) (lf 15436144742) (lf 2214830107) (lf 2214830107)) (lf 12416524441) (lf 136354006204568) (lf 3227913)) (node (node (lf 11476983971) (lf 12080185396) (lf 11476983971) (lf 11476983971)) (lf 9298023808193998979228) (lf 1859683) (lf 3391797)))) (node (node (node (node (lf 1597587) (lf 3350935) (lf 1597587) (lf 1597587)) (node (lf 810740302977712260) (lf 116561118134336) (lf 810740302977712260) (lf 810740302977712260)) (lf 1153027619828400288) (lf 195719646969892)) (node (node (lf 139273) (lf 3539301) (lf 139273) (lf 139273)) (lf 7315234853) (lf 120410282221763) (lf 1135039063399415980)) (node (node (lf 13745439023113) (lf 12483338298) (lf 13745439023113) (lf 13745439023113)) (lf 33538661720085) (lf 745555) (lf 1153058409375531192)) (node (node (lf 8117414157133615939732) (lf 1187912) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399648923) (lf 999920078253867162) (lf 3277077))) (node (node (node (lf 581639) (lf 3375433) (lf 581639) (lf 581639)) (node (lf 15503581351) (lf 119860995244116) (lf 15503581351) (lf 15503581351)) (lf 14161600707) (lf 136905372803303)) (node (node (lf 3422773267) (lf 3211631) (lf 3422773267) (lf 3422773267)) (lf 11745452199) (lf 7315529805) (lf 62129722499121)) (node (node (lf 6789122479188201341064) (lf 16107217008) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12416606375) (lf 1531274456545771588) (lf 139104060407996)) (node (node (lf 53328528793625) (lf 16912621692) (lf 53328528793625) (lf 53328528793625)) (lf 35738221977645) (lf 53332555767837) (lf 3178785))) (node (node (node (lf 630789) (lf 3424597) (lf 630789) (lf 630789)) (node (lf 128104984289445) (lf 16643981408) (lf 128104984289445) (lf 128104984289445)) (lf 954875284410613892) (lf 130307900334251)) (node (node (lf 46732801122323) (lf 3375481) (lf 46732801122323) (lf 46732801122323)) (lf 132504104607917) (lf 5436465227) (lf 811059)) (node (node (lf 102814874558611) (lf 12483354682) (lf 102814874558611) (lf 102814874558611)) (lf 66524816023593) (lf 990909030104334484) (lf 3260675)) (node (node (lf 2885984291) (lf 105564391079976) (lf 2885984291) (lf 2885984291)) (lf 139100906021037) (lf 995415378645057692) (lf 3522857))) (node (node (node (lf 647185) (lf 3195229) (lf 647185) (lf 647185)) (lf 102815948431523) (lf 44535120453701) (lf 8389533805)) (node (node (lf 117110136316053) (lf 3383707) (lf 117110136316053) (lf 117110136316053)) (lf 12148170899) (lf 53331750395977) (lf 25233924152)) (node (node (lf 2214830101) (lf 16107233392) (lf 2214830101) (lf 2214830101)) (lf 106115288703129) (lf 51133398278171) (lf 3244301)) (node (node (lf 15235113123) (lf 126455917625396) (lf 15235113123) (lf 15235113123)) (lf 174826644258846) (lf 811043) (lf 3522869))))))
set_option maxRecDepth 524288 in
private def p2471488 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x89412748198d322dea35fc0010292042437a8b6112322ea4490837516d20d1c1a5891d05d61bbc5898819072e2e541ab86bf122a1dc44508ba2903300ac0148745126225141dc832710322eae54187f8975305241a98b95075e0e5c48e8ba786020e9a581c02d004e0d4c1ae8919122a2bac11b8935124a2e8c2378b0311512e3e2de8b8f16cd2e96541885e9747089411b8935124a2e862378afb8bf218aa35fc34f0dea20fc35f891906ae2e7c48a46bf912a20fc3ea86f5005a00ac0138aeb044a1c645cf8915049a2bec49a863f124a24f424786bf0c452bee016802715f52e7e016802716ae2bec49a4b9d8be614144924b9b96ce24a25ccc2370c692d96016802b004e2bac112824f16ca24925cbcb7d0fad2e16014802717092e560158029004e04cc1948b9397061eb25c8c76911152e3e43187290eda23ea5c6c36f0e352e2e1128aea9713138c2f94b8787021c6a5c2c1330f661db447486fe970723d43fb4b818a0a24f25bfc84116fb23d444b4b7b8d3601ea5bcc8e916ef22443d94b758dfa2dce3b488e28f6f23b43db405d91de1ee2000c1a90212049402e86ad00012db61808b72800306f40004395805a00ac013824f124a2454245846f16ae24d2000c931124205240158029004e00044a086f506ea2d841a3834b12320bac377830106062c4c48e8395128a0ee419287f70ff21d9c3b487d711ee206420f87190586096c5b648198e921c9c394893d0b4e16b4339892d127212ac2d143959216240c3a2841b083e1c641f482bd04b60b9431f8240800324840158029004e1bfc47088e70ece1dac3fb87db00020e5448c8329075e106c20e837105862db21cacb3f06d21bdc20f8935164224541708b4c800324841ca805b00022dd40aa87b90eb220641ff4b75928a1bfc47087670fee1be4485802b004a0e4c5748919167e0be41b486e50dee0d0c49a874b1642245411982e1045e1ac420b893907c60f941458aae872b05241ca8b7112322d0c17582ed123a2dce1eb83a6872b016c484802b0052000448087470dfe24f447087670fee1aac3578935010e1bdc3c48b3f0eb224643dc832506520e540aa4b7187ce0da420d4b6f86f22db6124891496d70f741d34b6986020d1a5b3c02d00522d8a5b2c48b122a11bc11b893496c7145c2a14b618dea0be41b7834696bf0ecc3944b5d8ed61f6a5adc6e30fea23fc4684b5988b2155a5abc64307161c625aac5bd0a8d2d4e2ed873896a323845a7c8f511e52bde016802915ed2d36355893c96830e0438c4b3f85f20da41a34b218056009c57acaf5049d2c5658a87da80bb0424092805d122a0894590894106f21bd41a54b21922a089459f86df16412cfe0158029164a24d437b8b3f16811ffe3b787fe96970e2c170826a96932d2442e4b41968224625a4c767168f238437f4b4587d201ea5a1c02b00522d0638088e111ea1fdc1924b3f85f20dac1a44b3d8a862cee3b6886296731d9c59bc8970c3d2cd63a2871a9667150c598c89b119a2182597c325165b218c44887fc965723d442e4b29870a1c72593cac30ff52c962fc8b2096472b9c46f4b21805a00ac30f8b1f95a61c0258ec8e311ca232258dc5ad0e512c662fc861e962f211458ac8cd11cd2c4e4818025060a0c0c0114b079212000c480808704561e2c3e8c8dd0fa12c163a28af386ea1c6202ec225024a0424015802700ba250437a8af304a61f5c3b387f7160a1d7448e4b0595d62c3448c4af3844a2bca57cc77110112bce37a8b068ebb0c041a6405d824a00ac013805d16091ab60e4893080bb04940d4805b1212000c000890100ba021c3c4878b0eb21d743dc87d10e0a055c11588df0ee2219c28f86290ac901760d48b1308162bcc0d4805d00b62424000886715f2055c3db87550fd61ab41684b1380b6000c000890104561f3c3ac87b90e0a055c46f851f16231dc44338b0f89d21592586c2ed161700ac014832496130dd438d4b0788160d2c1ba8920960b094c57acaf50fb52c0e24588478eda211a580c38115ff1d2438c4afd8f1620ee46e883a95f72494237848a95f3147c239856495ef14642a14af58ed6239c3804af38ee22bc646f870095df1c04568cad10fed2bb61f3842095d70be437a836f06912ba617683b906412b9e47f88a095cb114c30f4ae38bf21872570c5190dc52b5e2658ad695bf0a243364add8de61bc2456c8ff11592b6e305802295b30d341a2837b02312b5e266873895ab11142214ad3912e2b4647a88e0959f273c07289fc959b23344534a899512003a565c0d70a812b260ce83a6958f05ac2cf4ac5889a186a561c76b11352ae655c8866958311bc5194abf8cbe1bc255ec6070de12aee3ab800e95731dc442d4a9b801e084454d4ab78a6214bc0114ab58bae01ea559c3e1152d2ac6183830900452abe333866d056e133403d4aad8f122aae0338aa98eb21df2553c75501be2a963a9800e95471834255866a954318343078022953f039c54ec00f1537019c3a988ed0ef52a663c388ed10a92a5e34b869500f52a5617d83d1074d2a4e33f8a9187861c9a547c4f50bd12a362298a32951712942214a89810e1d5c4778788950f1e240434a858e4a2a0e3b488f69503234447f88de94ff10ec21b866494fb085c19c4a7b81fe157253cc16d002201ea53bc031018e06340b6808900f5) (ReplayFast.packedGroup 6 0x15dc6188c428aef2aec4c7820f132630cc1b6857698ab16f43924c5385f20cea628c66f0e7d313e2de89aa989b146c28e8a9c848f091c625c0d717a1312617c8334848f0ebc1f38247133531162fd867708aa186a123c36303921c1447188e90ed21db441187b3081a091c0994c33912e26cc2fd8c331889311e31f87430e31311630d866f0cea19c44df8c3d987a26da621c5fb0a2e30dc2a180d7067131064df8c3f8cea1c9a619cc33133d30f605680ab0e861b5a619cabb131e114c4d1820f1326080c6194c3b8392266a61bc2eb0dc530ce2b78089129e0dbc17c833901f204645b04abb840602ac0538c29135e2aec4dd864318652aee61489af112e080c4d980ab014e2aec61b8c32987317ec338861a986f17ec320861b0ce226da55dcc29135e1fdc101894b121602ac053809d0dee08dc132834f06e20dac1bb899f0e0a266c4c9898b08a2111c46f88e9041208443b8876d10ce1ecc55d8c3700ce1dec3aa8753001e148c06d8569090204ba61bc1c301c204b255dc94b12160274084810b001e1d4c3aa877b00ce03841e0832305d60d323abc8ef0ead1d663ac844d157530d60e38aad955a021a619c23704cd30c6229899e985f1a8c36a4c2d81c20c8a5b1c0e516c5228645087711857237c37d4c298d6226ca613c37904d930961aa82ed07620c82611c77b00cd30861e18355183f303c3944a85950a238a60ec517183703942a04c1988a6186a60bc35b0dfd2a963aa8aa4982b11bc2b24c13950a217a608c8e916761502607cb7511ed30363928c0b97b623ca604c3c30e51301e0728322980b114c601c61b18032a1444c4bff88a6186c598853e97fb021c35b878f110a230a425c8ed10952fee21b84c908bd0d060f7834106712fe6294859e96a71d1c5fb8b450d322d4a5fbc73d0e76177440c4bf586e22fce11b826a968b0fac5a24bf1847618d25f7c37106892fb626a845e97d72f9c34d8699156a01ec5f4c3eb0e792f9e39c873b07d22ad25f2c357009204ca55ac5d915692f8e1f3833697032e043fb4b7b832e13645bd4be185c210625efc3550dfd2f7656986fa97b71d9c5ecc8e10df52f5e5b986fa97ab23344224bd384362f4617c8338979f21143b588e70df52f3621a85569797089431e4bc98cea24e25e2cb2b11c12e7e1c3871a971f0e1c38c4b4d8c0e18ca592c941173e2d3437a800112222e3c592834f0e352efe1128348964b00b40138b24971f0d3c0008911171e1bcc38f89350ade2efc494892510b6145c5d9c46f172b1dc44338564971f0d3c38c4b4d973e25045e286f5069e0424016802b0052009c5c78b4d12421d143a48931128a24f45b4891d05da0ee419387f70ece21045d94b4d86a224543218645169a24d25c7c34f000224445c789210e8a1d244988945127a2e5438e4b8f869e0004488871d0ade2efc4948925126221743b38889171e25143a1893d0a0a10242f94b8f87862e3a5e2c919160e25025aacb550c552e7e4a08b9f17892f1e3b888a10c552f1637a800112220dec01680270e321c6c592cbbf124a24c442e88610ece1dac420889b164a123a5dfc56f17352e7e4a08931177e2c1c48c8109178a24843a28749128a24f45cf802d0056009c4928505091e2da4420891d0ece1fdc5744bc5977e2f0c18083f912392f0e37a8bc182120d1a5c0c8f50fad2c965928b80977f00041bd8910977b23944354bbb957215925d4c8ff10cd2e7e37986ab12692e562b78929124a2d9c2de850510be2e442f64b6f8dea1c625b2c2cb04a52d565738894964b18fc356cba312690006084800112822ea43564b21810e0ffc3c688c110351ab600086ad12821bdc59289348d5b00044a081090d5a248401580290dfe23843b387f716aa2c8448c4b55967e2482356c001128200a401386ff11d21db43d986ad02652c865868325123a0bac5b48371069a24541128b20966f1e8447687be960700b40148b548fb70bec1e883348f230df417084168ecb021c3b2879080031bd40848001024a1f6c5818921160e24641ab8915005a00ac5cf8b57108224d43b385f9166d2c1e0848b6090131bd438d47db869e1bd4015802916c224641a989210e8a1d245b48931128a24f448e82ed07720c9c3fb8767124a22241cac5050be500060848001021a20243ed8921160e24641ba86f516d22474176802b00520c943fb87670fae21041ca822506952c1e0848001021a20243ed8b6f12411f6e356802d0052009c09987ab0f5a1ec43b887670ed621cc42e87db108a2d9448c8b95160e0ebc4a2873d0b4e151c49485d3125a2ee628f8582901320244984b0787862e52404c6f5160e072449087450e920dd44a2893d16d224744048b6f1231202601582ed07722ba43fa87f90ee21da440488f707361c9c13786a90cde0d1c49c8b9d8dda199a5b7c6f5167d2c1e013802902661ebc3b4888b160e24843a48b9d12792c1e013802902661ec43b587db0f5e1da444586f500562d8448c8b9507860ec44a2891d0e860c0449e85f3080a13f43558347160e2dba5dbc85d11ea22225dac6e10a852ece4928505091d2ec61b7871c975f05ac1d64bad87ce1cf23efc76f0fbd1f6647287d8970b2eac39446bf96662b92000c00102121afc4a08b8517530d6c1b0891912422cfc37b89350df623843b38897174700b40158b189627)) (q (ReplayFast.packedGroup 6 0x26cc37a89af0c0e32e4378866d15632ac465a4cf7931626ac4cf8bd7192702b405580a90b4e222c65585ef136e07244cd8747192533d60848cf50347252c04e85a7023615bc4dd851f0ace21a443388f511fe21d444388df0b0617bc2f681770346138c043878d0e0a230420487c3039533d608485a71316147c2b3886711fe221c46f8cf5137602ac05485ef0392266c3a28ce299eb02ac05485ef182e07244c9899b19e70f9c1b484169927324c36b4c5f86c6317c4c7488f9122223a629c01f02d6314a678c6ef09562a8c1d185a499df02a405383870ade336a676c46319d704242b54ce98676339e101861c99cb337c2f74ce386ea107a670c3b90e51337e5d48886950b1bf433f8a8499bb0ebc20b4cdb81fe051a66cc0ab0152107a66bca850df91da61dc8c1e8ecf19143a4898f133e266c024835d039217bc444888b0ece1da447987af0e5204c41e18cd582122d844c94cd3878633462f78729199f2d3c4444ccd86020e92664c0d71991332e20385ee999311142ae4c9999321bc2663c20f15c53316107861e99872e9c4cb4cc1815a02ac36c87310da932fe05680ab0e8618fc36c4cbd874e265a65dc6ab135d32e6045806b0042183433686f1196f0c041454cb586060a2a659c66f0c352bf657e8086996332ac5c886fa995f07242f74cad81ca0c92655c5050bd932a647288a4964f083c1908b2715c9329e5c68992994b0394651cc110e01328643988d10b021b8c24885f70cb219944d94c9f8c0e199264ec2f9074d326e1bd85729933007400f8610992f21a447a88d29573145c23784530aca2ae429f4adb929e243c3048ada992b02a4053834f06c205144c54c938e6e1072648c34f191f035c5a48c3c991b0d840e486ff0bde2e465c888e299170ebc394486386f6262a3b6c3250ffa1db44318c3c97772eec61e4c89841e0ca2643c049041e2d92642c46f133d320e04680890bd132061b1870098ff0db40a34b8d8dea2e3263ecba911bd31ee044806901a605ba63bc089129e033c08c47718ee2042463b4c7980d2243c065810698ef219c2b34c7588a614fa639cb070acd31c605680ab0db131be1d7832098db169c39c4b6f8a2e14fa3b5c3790ed51a8e4d980ad015601b403586a9136e312436a86d90e861a8a3b5c0ab014e2fca2bac247136617ec06b857513161dac4d1899f0a2e114c35f489797ba2b923b5c0d70ed626fc2fd80ad015615bc07f85511376264c37d88e10ece1fdc44b861d0cde19c44db86b10daa1b5c4d786410e8e263c4cd835f06520ebc39f476b8bf619d43b589a30ade31944dd476b933e145c44d4575848e15d43b58c6d16de26ea621c3850e3130f628b854096df26cc036806b0d4602b40558c3d0e1e1aa45b74c3d9366310c036806b0d4630f2636c9b318d717ec632cbdd0c39317e05580a7069e2fca540c6e315021c02624c63f18bd1dae624876b18ca318c39e4c698df626ea633c23d0c79318e036806918c5319608d876b18920234044806d00d2243c39e8551020a007c06580c7095e17a42d24c638aa2177a630c6ff11c21d9c44b861c989326cc6308c49137531865ee8575048e26cc620c5fb0c3915d63b5811b136619bc33a8671137e26dc62087430e7e15442ba4c53895e1692620c66f136619c44db8c3d815a02ac36b476b936630f433a89bf0ed60f741f3899707f2266a3b5c76b13760ebc06b8247188130f63b589bb075e035c1238c3d1883264c1ad8aef065130f61d789b30bf6187444b88990ece1da447088f718820f9c4cd8c3786c21c0244dcc1908a62cca3b5c3af136630dc3b5866f0ce230f23b7c76f104d1dae1d78c37136631244d9876b0d6226bc31f8c428ed7091c4d985fb0c3a226c3b587fb18a61c643798c5f8d6226ba629c3af01ae0d3c1978329132531263a18c438d5226da61bc247136617ec4df8675187e2f0e47b8769113218725b7c6d5136d211628b85bd0e5a1502123c9b3048e1d9c3d6884513762dbc6298bc28e5b2e943964bc38bf6080c624898f041e264c62f80d71786262c2b781351346267c28b84530a86216c3b888d1186e31825e1c99b131e317c06b835d18860be45e14c618dea0d1a62fc20317a1314e42289bb18a60dbc4c94c57950630fa629c20f06f2263a5b7c84513762dbc1c58381131e083c4c94b6f936621144dd8c5316de1aa43a489b698a721144dd80ab01521c3c20f4c498156029c13686450c8626dc35389ae95072a0c44c4c33875e309e1b78c4897b714143604abb8156029c613484597b6091a3d9c46f0c551d5605580a7046e09923a9c3d7132d15de1b48420848f2aec4c7820f1326091c2bb8369133515de4d988f31576263c2bb820f13260ebc61f89bf07ba0fe44cb45779576263c123820f132615dc1b6898a8aef2aec4c7820f1326080c6298c3313762aec4c78247069e1c04474876d0f66239c3b58845041e264c103820d112e26cc2fd894b1216027406b8c5702160da44cd85770266070c4cf8c5b001e1d4c3aa877b00ce19dc62ec4510c35316e2238467091515de55d8577131d31662908aa498af0d3c621c12f0aef01244cf42479576263c1078993040631241d782031576263c10789930aee310c4c58c33137623cc62082471355310e07f8bd0988331044d945779576263c107899311a6217410189b31346) (ReplayFast.packedGroup 6 0x35c191483391de20ca6aac3d70e7521ae472886b0acd354e231856a9aa3031c0c681069a9f15ac23186369a9b07c41104d4b837a105a6a4c1f903ee0e926a3c5ad0e4935162d385ee91e723d447987269a670a9c1d24a998a122a640434d3185120e92450c1af03160752433c3711a620d0c11288670dea292437b8a430bf228bc23788a10c5534c643381090dea292437b8a431a4628ba433c30106e2219c5248d331a62291c6a1c6450e3134c618083711a6135061d787269a7f19fc3934d3386e234ca69ec6ab148d229e28f8a3e90cf0dc41808345046e290c1128b6902121bec47388df119a23fc4538867145e11bc31586dd0ad134ee5a788c69a73089469bc109068532661d683a5031e2aba34fc3d1082d1a7634e80790d3d034e0698c98907323b441c4d358c3a188c2fe84569a671bd43a48a471a631aac5218d2f846e0d12696c23d069934ae03b80750d4134a629485d30e7a2fe41a5c59d056e063c56b807a86870d2c37483429a4f1bdc5cc4d2388de348c37d4d258dfe348e63e856a9a0f23dc44585c31a0e1ca2690c12f025a07244f380491465347e23c84ed0da934762ee85db00f5346e2d48c8c9a3310441a24d1780ee01e41f84b238dfa2c8c3154d1586720cd40cc81049a2704541a34d11942a0ecc5134bff8bf22ffa678c2eb0de1338e3228c4291a7234c3714cd988a628c266ac031006a157265dca0d1416283c653c51918e92b862298ae10c362b0c46b4c978bf217ec5314c71831e168a3c3c8ed0f0d30ee21b84ae956300c40cc881895431b8c64b856491c700c401a855e917b26ac0d189bf074626ec04e890b0b4e1bec47088e311ea2394479888b0e521c942f685ef03020a8433f86750d12138c3bdc0670d6e1dec452c8ed1179068e0d185d31346145c1d189bb0b4e30c465a486385da0c8242ec53f1662187a398c11d18790e8e0d187310ba6268c1d189af0b4e1d9e55c899e8e6321744db8731135626fc1d189af0b4e1d9c2b7898b133e229438a870f10c6336461d85ee90c7222447a88f310c5229623789bf18e21d244cd81c90bde222c44488e511ea21ac479856b181233523b3c85d136e169c64181a307461cc44d58767137d226633a872490c702b405586d70cde1c923b3c76713361d245844767935e17e405680ab0ece1b544cf866f08de1c9447b88f311ca23d443588a5111215ac31585ef021208940e486f510c60d2a3b3c6b1136614a405680ab011601ac487894f0c8a263c3b38aa10cde1b0c39288f711ca22646638ca695431b5c3838ab08ecf14a405680ab121e253c0368aa10c1a116c2ae80f3018e262c2d2865d0ece1b5a56cc2250c552ade16586c090bb0e8c65d473180d201b42f143a383460e8c377890f129e2adc29886f3011208f456c43a383460e8c2e9885d0d46181c3798c830de2344425585a519c633c43988c9b8e2e326c38c4d118c0e1bcc68843a390ba1a8c30381a30de6320c034806d0bc614a437883a30c0e34464a7808d08f218ca1d1c6070956169467183a30cd9304e33f8c1290bf239442f4d0f87461bc2609c453182614fa42ec63f10ba01ac03686a50d46181c0d186f3011601a4487894f0bc614a4558485d933e18fc0d185a70ba626ac4d1851708a614fc42e88f5111232ac4db4bc397861c92686c8e511311ebe47287ae9a171d245c34d098dc21502662c5f91989210e47288429a0f06042f74ab18de2199433384ab156133e633183ac99ef1aac35489af0c0e26ca671c08900d2330e182816c99830be43784c938cfe1c9263dc4530a8d209e47a8cf88fef07242fa41a380d201b42ef85a71356209c4dd81a319ed1ee610783248347209c4dd8d07135631ec4d381a3129602a4053809d0b4e147c6608641131e267c37d88e111c6237c47a88e511fe1fdc43a888b1926219c2c085830bde262c2b384e7017206a40bb8109010e05043c4878d01fe23bc46089930f721f0c1078155184a072a660ccc11a0d3286566886c98f731ec41389bb1a0e269c2d387350e62328263dc9af1a0e30a605680ab0d621b5c34789b2904f341c4d58d090346169c4138abf136d2c2605580a919c52afe05680ab0dae32fc3478c29135d209e413899b16121bcc65d4827957e0ebc37a871b069e0dec1bc898b131e0724165840d104e20a444985ee957f1ae4035806d0e761a841fc8cc3132e31ec37a8301157e0e92684cd071356269c3a2899b0e8626dc39a85a70a3e267c28285ed111223d443a85830292330a683c06900da1782682c67f1819340e0a0898a9a0302b40558cff8cde1b5267ec049049d33ee37b863299f323cc3924cc387f2330a650c6fb0a3e238446f88f511fe21d46504cbd98fa1c12650cca10b060bac0a48399197933de4db8cb1133d33d646688ca997314142434cb58df62f1429f4c63890a094a576c67118811e2e05580a907022bb2299c01d004214ca381c78b010d152623785688347269c05480a700d201b44d585df0bc2318c67a8549027e0d3c2b789bb0236068c2d3851f035a252c04e870311c2237c47a88ff10ea219c2c085830aca139405c8c49810e1e3446087a7021d15264d585490b4e33dc4dd899f196a1d0c05680ab19821b5c3478c49136532d628f808b00d6243c4a789b70a0a17b4445888911ca23d443588750aca1604354846f0922))) (q (q (ReplayFast.packedGroup 6 0x16b452a4dd9851232626ebc94114be26044dc8a7113ae17bc2f681c5037e13f628184fd155937565a88c3e9ba704041f283369ba30d8c02482529b9f06cc0ea423b847618f26e6c2891afa199a6e5cd7d0cc937262bc855a9b8f02642798dc58cda241c1454dc389ea13cc2214dc1836e05b26dfcc971b7b19d430d4dbb8bf6186a6dcc67f0cea29aa6dbc0950bd136d601980310671179e30782fd0de117962f380970bc936ce049808f0bd136c636186649b5f14ac30686f09b5b06e408c4dab8c1218ca6d4c337067a0bf410e4041814e01026d3c943137601ea6d0c60d0c1e008a47fc8ff1b421c926d2cda50bc2155a6d2c55d0336155a6d1c2ff0a5a1bc24b1cc830ba2258a6d0c727077227f42d689fa9b3f0a943334d4d90fe16b446b4d2d886e11644b7495f803a0bfc4af4bed8c9e18d24c3c3b90cfe259c4c1cbab0e4d25fe0218045068525ee2d1896f00ee05b24bbc03300620cf24b9c047008a18f24b7c665120e1a924b5c37b1385259e1078ae892c716342ea890700f5257e07c895b86720cdc4abc2b30439254e22d855691ff23fc392494f85da0d441078320929b12ac22149078cca0aac336490383920d7420648ff942216b450748f5841a2b8a011c93f0045237649588dc91b7248c46d48d9928e236246bc93311ad23564a188d491a724ec46948d1924e2342466c91b1199230648988c0916b24dc45a4891922e2242442c91f110921fe497887e91df1bdc696409b921e026a43cc90f10f121d64868874806f241401b481f804a207a476c0331a99239615d8bec808300bc0204051805e0142026c09f0099012e04f804a809f027c027404d80720132025c0390095013e01c804e8137241c04d401b8036026a00cc0190135005e00b809a804725fc01148dd92d6008a46dc963004523664c3802291af25cc01148d59306008a469c97b004523464b38022919b256c01148c192a6008a45ac977004522464ab8022910b257c011487f92de008a43cc94f004521d64a6802281230244011408f811e008a023c047004501160228022806f00dc011481f9206008a049c0930045010e021802280cf207c033400f903e003a3bcc81f0ef1021e44280868ec322143b047c5910a1f123d4c8850f511e0646087808ec723043b1475f91821d7a428c8c110a11d6e46e875a8f9b23743e647a591ba1e923cec8dd0f391dde46e87768f2723bc3c9487391de22d2437c8ef10fd2136477884c8fc723bc3f147cb91de1f2a3cdc8ef0f35205e47688168fc323b43f047a191da1e823f4c8e50fd11e36472878c905f23d4469479791ea1e5a061c8f5018520b647a8874901723d440547c991fe1f223cac8ff0f291e3e47f878e8f0b23fc3c2482991fe21ca0f6c82903d9204641488108f6b20a43da482b912221e23f9c89110dd10ce46684328547233415146e391b61b8a3f8c8d90dc51fa646a86e28f93234437147c791ae1b8a219c82f08651e5e41684328f2b20ac21942f78fe60bda3c9c7f105ed0a8e3f482a283db1f240f6478f8f8e07b2061c79501851e363cb80c28f0b1e4c06140878f1e021a3c0c78d010d019e3c280668eff1dfc03347638f02019a007c763001d1d863b0800e8ebf1d7c007475b8eb6003a56fc60f15bd36762fd8ae0978719fc5e14b7b81522dea68fc0471a3d034e06880d2994b0d6c6524c538a62314a5f5c74717d52c8e2fc8b2286830c0c1a04d2d860634b26c9c6f71b2534be37b8d2e9a270dcc6894d9b85f62daa5f8c60b17e10b4605182d09b33181c33642cf81460b3a0e5c0a10395073605081cc81d700a407540ed805203b2166c0a30599084e0158212821f00ec0874229807a08a2115c03d045511d601f847488af00b422b4507814a141a026c0270099012e013804a8a1702942854509814a1422027c027009d03a601480e89a9b0a9c6a64d978e8a35526cac3810fb52fb60558d948f171d143c5476b8c861daa288c03517d911f6056851088f3011c23c447b808e11ea22ec04708f9014e01a845c808301040294513815a144a287c0ad0a1d040e0188102820b00c408241078062041a172c0ab05c90b8e05582e285d302ac17441d981520762028c04100a1075605481d48233010c08c42e781560b9a111c0330445075e05481d684830114120445f806a117a22dc03508b5118601a8460844300cc110421d8066087210fc033043d228605488a09aa300c46a84c3b899230ea5fdc03517f5365615282e69b270c046974d91833a178c6c7c07907ed36366558a2e9b171a3c39d4d8989de1b626c3c4a9193d22c646688b09b07360c37f4d85832e177a6b7c6610b451fe647287f8915f23d44574b578316106a3c4c6f316ad1df66b986b3010e1e24477877d1ade19f433d80669b0723cc4704d8183220e9a6bfc1b7074d2dee39d8b7b0e7935f6348869300f535ee54b873a9af30a0c1d24d77830e1ca23c3c787010d35d6241856a9ae7170c6b8c3cb0e5135be393872507960f242e080669adb03841e583229a970b0c6a54d6b830e0c8a3c1c067110a1e0a6b4c51f0ac9359e36e861a9acb16b451f4d63888a121a465c41908360b0c0de86c10be6232c466888c9ac306cc20f4d5f969e21a26aec5c10e491d5e3ab800e9ab70b34554c06715521fb25cecb9d074920d646e88349ab30a1c1d24d57875e) (ReplayFast.packedGroup 6 0x17dc5848e03126e385c64b4e1d8bf617f42fc851f10d222242b28567035a387c70e85ed09c2388601f8afd010e32ac46186b69c3b147c43485670aca16bc4448e1f035a17f42fc8e1d15fb00fc2748afd08e9387e05280a10be538762d38463007e222423585ff0bfa17e42fb83f91c3a24dc4d78c971c2e289270ec6f5035a1be459281090c6618fc701899914521e0454385050f861d5c2f9810b0395380e47786f516120dd41a386ef060a238c39e89731c062d1270dca61126626ac4fe83f905da288c70b8a5b0bf62a843548a5d1c331bd41ba8719146611bc31f8a589c2f383c2ee85db1c2b2a5c5a2873a9c0f20b42c18e070b01384e4d3801b002e006443f4cbb85da20ba3b6c38d0e35137e3b684df1422283450785a91c262cac65d4def9bde0552703c5650ace381c0d4882f02aa0bbc3ad87ba9c2728345088a0f0a3216a44ca895d10d222242b285670bda17bc27081a50f021ef4705858310ee217c65d4e0b834a02e40bb81549b0b0dec38c44df89be27e44fe891912b226444fd85a90a323614595882d0a7e160c2c0844d02a2054c1cc84e7150e20bc2ff87569c0f17e42ff8e069b0b27e44fe85190b5226444ac88691112159c2f781a507f237e470589f489bf0bb426f8a4b07f2287c51f851f12d22684494892b13463614416882f0bfa17fc2fd8a451c1e169c2c1858102a2054c3ab84e7150d38462728e070932114425c86229c1f1ce439e8e0d87d62a5a6c2ca3f0a3e24ac4d18d849beb089412844df9bea146426f89e70b523834595853f08a62782706c9e70b5225544c6851910d222242b385ef034a0fe46fc89df1c171bd41ba811b0ae61c6a6ffc3030481137e10785190df2137c530893313560fe45118dff1b0b21a42b2856708c6042437a8375068e1bb43778303060a25fc7018b450e7a361420d4e0395ae110c26b84d50e7137fe5be8b2b1466114c7014dfd9bfe188a371c66f0e71137e28c82ed0b52137c43488890aca159c2f685ef09c22c940d286e306a20d5c59b858310ee217c70287e8966f06940a7815303962cdc08746e3814a138401f820f0a321b8c2fe85ff1c0a216c43288290ffe160c2c08863029e054c2598dfc9c0b17fc2fe85f9007e14fc61e845301be3812371c0a5041e146417687e90fe21b8c43b8b3b0ffe160c2c08c3d129e218c0a784b301ca0ed4704c1cb0ec61f0a26fc5a90a320bb45958b83105a20bc57b853f187a253c2c185810bf217f42ff85fb08a6115407380e501be054470385651752221c2f685ef09be21460e5849910a21f0a703c03f09ca381623a800f107937d6526896d134a279452b83f9041e145c6fa834f06ae1bd438c8a3108a6381443488890aca11bc23583fd149e1e0431f87c314a6141465585f30b7e072a702cb7d1656380e311853f1bff19bc6364df587f2288428b820f134e24bc4d2896d125a37cc3eb8869111215942b3810907fa13a41ba876506862164112824b049e0b0c20f8419037a2d142f984b10d7a120c2844df385da2cac5c1882f064a218c2fe85ff01ce037c1da8aa5184637c62dd8deb88aa14fa6f2c75b109d377e2fc882e8edb377c5248a5f13de295453a8a0514320fe451582ed0b52083c4dc89811376250c4a08df5069e0dcc4eb80e50ed9377e6ef8a11141a25744ca89f3141e16a428c86fb11c2237c4748b2b105a2ea44478c3d0b0616042b385ed01ce037c6f94ddf9bbe10046f2834f06e61bfc47088df11d22cac5c1882d1752223c1fe8deb05da2c346ff89e713c626344aa89e50a3e37c26ffcb831bfe26844b48a3f1396083c28f8565064a20bc27480db1bdb17f46f64dff9bfe380607287b89bff25444c489cf1bf227326fec3b5153937966f28a491282250c4dd8a5f13de26044dc8a55143229d450283f91bea28aa6fdc7bf039537d61fc82ed0a3216a410783fd1bea0d5c6fc888b1112217c5de87e9105a15042b285fd0bfe160c05984e9151137e628c85a90bda17bc27187810f86072c0bb817f1bef160c2a0885f10ed37d66fa888b11121fe44168ddd10c537d61fe82ed0bda17bc27181bd150e106c42683af168a218c25887f510521f242c085fd0bf612626f2cde5142228344ae8995141e16a428c86fb11c2237c4748b2b105a2ea444785410b0616042b385ed0bde05fc0598df38352055426f8def80ba2a1a6f2cde51bde279c4f189db13ca0bb428f8955122a26341fe86fb1be316a447088e9165620b4417888f0a82160c2c085fd0bfe17b405984df151137be1ac89f913fa27ec2d485190df6238446f88e9165620b45d4888f0b0605446f54de59bbe1bfc47088df11d22cac5c1882d1752223c1fe8deb05da2c346f289e713c626344aa89e50a3e15942d485810ace20bc274853f0a82109c0588ded8bfe2a226f5c9f913fa25644c889fb0b5214642b285410bde160c2b384e902fe02cc08e8a870f3603a26f4ca87109a12626f2c6ff11c22e0c58682ed11be0ff4474888f1752239c5ae820f06420ebc1db83b5083610640de82c30496094c112803d013e0d0c0848de5147e379e28f85669bcb378c52685190acd378e2f78b890b762ab26efcddf1bc337841af835513b537864ef835913e9377e37f88e1170620b41fc8a1f13be27d45118a210a2e0bb410783210b5237761cb8582929f0ec44a74ddb94be)) (q (ReplayFast.packedGroup 6 0x331a4d3c5fb134d383629485d311c6388c72e835906a226ec7068a2a9cbb388c2e9873d075e0e4c1fc8e5d1d6e3ae61078aef10c53ade29485d311c626ec706ce0d17d63ad63548a709d6719bc22286229cbb174c39e8739056e19bc2948a2b07e206642af84450dfe23845be8e2b841e188a711c5d30a52238c4c783f913be385c5f58e2b13d534a626f857b1a52292c4f883f91c460d5c4ec856f1c35388e4f88a4b07f228b410782ed0dea0dd43b689d9147a012471183250ff61ff45ae8b77049e34e40974e2394960fe451686f50eda27641ba8a3d009239741fe820f128a26f44c280e101b63acc1d788630ff62e0c5ae8bd51c46093c62d84e30a0a39d4539863f14d13ace20d8419037a0b0c12987d70fba2e0c4478863076a3ac64a289bd0bde17cc25e806711061732694cd291d550d2e39e87390696167a757cc4114893ab61fc8a1e9d5724ac4d183f9143e2fac52386a9148a385670785d70bb23852694c3931a5231c2754c4f3187534a62e9873d0e720adc1c9806916120fc2638c5d30e7a1ce415b852911c634a4638819900f62b5c2d180c71b8131c615b85290ba6238c2af84d708b601ec21b8c709d4f083c6f94ea58b7e16ec5554ea386b2399e1768e669d430c9474fc6dd0a76187a74ec5ab15553a6e66c85469d3316a428c82ed06ae039460d885b10ca20a43ff8583072e0c8a74bc45310be14fa74ac357165f03945978c1a9d27146c28e8aa49d2316ec7364e8f99562752746c5190b5231d2745cd8d148d3a2635489ed07f218fc57989de9d0f149c3ad4e85841e17e466386b51d07187c54384c315553a065be820f0bf2331c355861f0986387c73fc68d00ce22ea722c20f0bf60d6437e88e116fa2e0c30e8e4510c539f64d68975155939ee23f85ec9cf31814292882e9cef072c2fa4e75844e2a22739c4f90dad39c66118e6f8b5639b627f85ec9cd706f420e4e6994ce38a44f44e67876a399610583209cc7094c12881dd045520e641c88309cc30b2c48141518a4e14940a88a889cbf29ac2828a369cbb0fe45798a2c9cb72edc29f4e59972a237a72bc88f0bd939563548a5c9ca729143548a469ca30fe457989f49c9f290c726c6b11489392e0ce85de99bf337c6554e498d56293a723ca5d1c831aac52c4e3b81ca16a42a04e3187f228b2701ca730d5629a2637c3f914452bce37a8af2925f28dc493899f1c2d232e4178bd889bf0e4c26f8535119624bc52b8a61140e29d44a289f10a3e38a410783f91c81269e30e8a870cee2aaa497c92f123225644c88a0513f6147c71886fb11c2237c416882f17520bcc17a85650ace13a40d683990e061624216875a925f0bb471d8c6f1c0624b44b689a5125e27944d38a55041e0fe41ac8e291442238470b8b7d1706294430e83211c8b1acc33b8679076e390e1fe8aac9c070bb428f87c911be380c37d89ee9c7f1bb41a34e0385da147c3e488df0a6a083c714894105da147c1fc87f110561fcc3e487f5110e380c5504e2986b21bfa637ce3b0bf631bc49789a714a2385c710c3f9144131be2fd8c6f131e245c7144c6f8dba14d410783f918de28ac4908e429c1b250c4dd8e1714d931be1fc820f0bf61b7417685351c8a38345c1882d1c42385c05480ab137610741ac8c6e9c4300944a183590dfe237c71f88e89c1b0ff42fd85fd0bf21b74434888911c2159470f84e91c42169c37d873d0e72250c4dd8e0c9c8b29b449c8e4386b21bfc720c8e111be23a45c1882d1c7f2ea444785651c07380c2b34e3b85da24cc4d589e7149a297c1fc851f06b2288c37f8e1711c2296c2fd882e9197232c49789a714ae0fe45108e171c76294271ec0eb0ebe1e7a554caa905a138ee35486b114a61bd41ba8a4f1c7318fc38c4e358dea38d270dc6f50e360dd41bd89c69197147c4658e1a9c6f1bd42b78e3586f61c6a465c8cb140e264c48d83f913ea1bd41ba8e170e322804719c6a90d62280c31f89fe9c63264c48d85fb1402385c717c3f913e938b60a98a9c9197232c4f8898f122e0fe44ef8e1713d62d4c715c6a913d938a64f58e171c230fe44ef4de59bca38423b6c56f0ed9232e10782ed0a3e1be429a88cb0f921fc455088870fea1fcc415894f0ace2c947014e258f3a1dfa701c1ad1c3e00fc27487810f0e1e7c3e18e030b0617bc0a78e249c070bb42d785ab18460ed4193886301620d5c07548cb841e0bb428f85f90bfa17fc7018985137a251453483f90de628b41ba871b0e3215bc31f8a3d13b229cc28283570092388c5c1882d10c60c941d783b5072e036c4658aa5076e160c2628c229c471f5c44482530be6387616181bd083d380e2ff85fd041e0bb428f85351c3a2e0c4168e030dea160c0a78153072e0c9c4318029069e0d5c38d80eb0ade1e644a88aa49c07169c4a785fb0bf2083c28f86f51c0615944368bd51c461cf41d78863069e0d5c38d856f138d388e37a8b0906ea1c6c38c856f1c52385c39e8913075e388a714ca63146e274c31f804914d6389e282848c9c0717ec1fe894f0bfa17e4107851f1c4e380c2b34e27807e0ff42d585af1752221c70f84e915fa021c3b287811186214c3e186b7093214142c485f31c4b0e5c0e58e2386ae218a701c5ab0b4e1be4592810908c600fc2fd85ff0bfa13a470189990eca2a1c4298757093202e42c44e038bf2) (ReplayFast.packedGroup 6 0x14e4611877f0eb61f243db87e10c0a3c160ab8f0384ee0e6a780c3f907fa1c841c985bd19c223ec4478eeb069e0d641ab8981137228ac779c5ef0bda06f4271841b083e1e1c15787bf07ea05d40e54eeb8b7a338447d888f11ee2dcc3fc885f07fa0bb41dc88631c8a399c5858323040a037c37f89811372137e75e87871dd62a1a18dc4df06363bcc5034eff89fa17b277ec6f30c793bee2fd8a009df3280c77bc6ab13fd3bd607181329de7264c48d83f913ea2fac70a8ef194063bbe3548a009ddb1e1c5438ea51dda38746514eed81c60374775cc2308921d5a694c5ff0bfa1d5a18dc4df07260c6c53089ab1a5231c45204d2993ce34a46374ee994b237ce3588a5a9b0b1bd46c24d29935624cc176820f17ce38543378a5b0bf6187444a85170f911dc652e86a914b50c6e694877113e20c6c4ec8e31041e37ca771cea51836387628d851d0ead37ce07282ed06ae37cc53a8ee306461ff45bb87fb16ba0dd41ab8a3d00922f9470e82529dcf1ff45bb8b3b0ff62f5456180e50092114c76e8be50bd6123a771c20f06ae039417683250ffa2ddc3fd8b5d075e0d5c1ba8a3d00922f9412981bd058610826f9c357128a26f44c28c171be62382753c6351cd707dc145431b93e23a9c1ac835114ea28b418d811b137a26141768ee315e6145c51e820f064e039c06f8e6b10d215942b3846b1dcb0ff46244e6b88a625144de898516fa2cac4178edd0c4617fc2fc85fd0b7629a43ad863f0efe1a0c539431b93e23a9c1a88a2d06360c641d78945137a26141768517147a114c2a1885b10c22cac5d487c9158633d444485650ace17ec2fc846b035a39aa753ce3113e2083c7718ea710c53b8e3fe8b3b0fea2ea408d89bd130a0bb428b85650ace1f241fe842f09d2189c7644ea793e23b8c53a83af0a2e0e34200811b128a26f44c2841908360b0c70d81370686089475387d704953b8e37f88e117063b8c516820f18493b8e4a289bd0dfe23845c18e670802261408d83fd11d2223c7228de28ee334a43b884de9dc3039c06f8c230efe2a943bb8227009a093a755c2c51845369e44a861c8ee31dc46d38ee113de3aac6f04ee19b4e1dc41ac8351145626ec4a18ec317d62f9c5388a970d5229b2764c7650e0620f43d2810f01be11d46fec4530a85369e3b88dfd1d56083c6d386ff11c2239c5ae8ee09bc73b240e58de29dc30bb45c18b0b1c0a37cc01c803d049d381604f80a304a5369e1fe89bb1286369c3578beb14e1369e10789b9130225041768787010e2a1c3e988c31b4e1fec3fa87fd16ba2ea459d85170aca1f247028ea51dbf1f242fd85ff0bf208ac35b82c70495369e4dc89bb128625041768e451cce218c1928c23075e039425889d706e6106c20c81d31b4e0ac45f34edd88a614fc36e8ae49da31bfc4708b2b1da13b6e37f88e11656328c2a38e9308aa308a76cc787150e308c75284550a8d3b463c38703150e308c75284491d821d6a6fec7711bfa38426f9cb8316fa0bb41078ea11be53b0628e80df1945112628d84490a7d37f617683fd07f228ac4cd899912c2248437f88e111d22df45c1888f1c8a399c6f18ec9039603946fe83231d820ebc39e4ec98f7e1f043c38ea51d7b138c2f64dfd924225844cc80e5064a0814764477185da0e4c75e8ed1069e0d441ab877116120bb475e820f1db237f444a889d17522cec44783fd0a2e2d9c2b28e1f0f9200fc2748627085e17fc5438afd0eae114c06f85429db31cec39c83e90b4e2ad4493851708a62ae429f8edb165624fc769c88919553b3623f85f29bfb19bc76186230c3a114c2fd8927152e28da3b8cecd138e1bd438c8041143a145c6fe888b041e114c76c85a70e7a1ce43378ed30c4606640ca88950ee204fa76ccab91956289431f8a289bfb145c4908d0d10be2ef43f4856508d6083c2298dfd1c093b4675e820f1da22c2475e8ed90cde3b7439e83af10c61fec5618edf1c1e3b5c4934edf8c3a188c2fd8453146d3b7675e8ed90b4e1cdc28b8375083610640de82b10bde2ad44448025120a24347534e6b876e0ed47354edb97d624dc31f8af29db31cec39c83af0b4e218c3fd87f50ffa2d745d4888f06ea17bc0de841f0586092c11283431dab042475d4ed187263b3475e820f1da20fe476985d90e7a0ebc43187fb15860fe476a4ed788a6188a76ac66f0c46114c50e4ed39246206454b8ec69da31cec39c83af0b4e218c3fe8b3b07f22874767c45316dd3b36034806b07460fc439e4ecb8d562892764c73b0e720ebc2d380e506461ff459d888f1836151c2f785ed1d26071425d8c229d8f289c3548a289d8b2f944684ec38bb22fa2760c66f0bb2248c54b8a270bf6083c30e4ebf8c1e0a043334ebd9c223aae48b898f17d627b43548eaa9d77145c2b34eb799562782755ce1513d5391617683b71c1b039c1914d2989be34a47068e449d07006c00b80449cd72a1c0438aab11861adc34085030c461b0426082c31cd617c25e5cbcb049d391652589f107f239145164e8180ba1f8c13b839b0166055a72ec049091d391653a852906b21bf44708b831d4623a44478b7d128a26f44c282ed0726083c75c83251c8a0ebc1db80d714de3a0453486f70c0e1bc4181830511b212ac33289070cda19bc14586230576111420c855d06e615e2706ce0d1d55388e10785f91d06)))) (q (q (q (ReplayFast.packedGroup 6 0xa4c13b8aab08a219447448dbe9a7324544c683b91a713d5e35786b513da18fc4f44f558af63ccc1ad83f91ea70ff460583b919c21c9c2e08d7312aa24544c68f191e2f1e8c78b8a87177a3d462748f3f8ad6159405e810e9e67255448a898d07f20ff417683b91e661bfc4708b4f1706202c6708d730e4e218c19185c1053e036c3b18c230f7a1f843be81571e7b0e6c10482769e67255448a898d07721bfc47088e9169e2e0c4478ce11ae61c9c43185c1053e195a0f2c6050636079479f8f3306ae0d3c70dc3f912a20ff417683b90e420e4c70d856f1312271c48889c91e7a23dc47d87f9177a223c77985c10b86195c7a1820b0f363d3e79783269e7b24444c483f907fa0bb41dc8ce11ae61c9c2e0868b15563c5c3fc8bbd1e793cce0f28357069e3cca7a6ca830e4d3cce1fc8a1f134224a44a883fd05da0ee439083931e6623dc47d87f9177a223c77985c10b86195c10583271e5a03ac3cc87a10f0e043c274856a8caf2aac32b8a869e670fe44d0892912a20ff41dc8ce11ae61c9c2e0866f0d162aac54389a112521df47994f4b8cfe34d27a4c6b114cd3cfe18d83930c0a07941ac835707f228ac4dc898112820d3c1fe82ed07721c8479d87f9177a3cfc47d888f1de617042e18f489e7f0d641ab8f3e9e9328ec7a18f478f362aac7978f4584160c9a7a1c7c1150e072c7a0c4fb0be53cfe1dc872719c217046b98f3b177a1fe44dc898112820ff41768f3d841e1a2c1938aab0ec62a1c3cf84e901d602c42b54f3b937226044a083f907fa0ee447b8d071e2e34e667087270b823c620f2c1e508c920261ba880883cb0fe40f280a1013e028c4cc89a106ea1bd43b689891c3e222c3d787d9026234e412841e59e26079232bcebd09c6170470485f28cab195c13b41e58af6203444588f709121fec3fa87fd16ba2ea45bb865503ca3ce601f803b0ad507960f28f378052009c000812e83cb2ea41dc872719c217046b9857b1e6a138c27486af0be60fe41fe83b903ca082c14d856b0493048c12941e585da308c3c1877f0f6e1fbc168820f0ad6159408581230a42055c124875b03ca0e6a799cf3314893cd61fe8f1d9e3a2a1a799c4dd0d6a1abc5218a470c0e18fc36886651e63131c287465587f219544a8c96112d23c844a8465591ee33842e083b90e4e35cc1fc83fd1e2e195478e891112423c8637a876c9e3b33842e083b90e4e35cc78cc68b155519562bd89291e31122647b8ce10b820ee43938d73101a0ff41768b0b10c6399c78e82050ca9119624488f716e6119437f89b888cb122447b87f911f6223c4788af916e62ef442187d908c92d0e27185f088cb0ee4176832308ca170c0bf85ee88cb1bfc1dc8863040a0bb41918e670af62d0c2d385c108c92d0e4c083f907fa0bb41dc8ebd0f02021c54387c30fa61fbc74085ef0d52072c09386b105a208ac128448999c235cc2d385c11e422d0c3fc8843177a2dcc232cf2105da2c2c73387630f3e0ee419180d715560ff437f8a49130214a4543855f088a28ec27d8f2f01b60124794846509113cbe0758f2d816e02c42b34f2185da0ee44dc89a10a52027c05286ff11c2239c5c18bd50646035c2af84451cd3123c4ce4b4385da2d0c7348029004e000458587fd16ee04ba734c80d19c217041dc87271ae60ff42bd82ed1cd2001c4c086ff11c22e0c7338f1d0cab1e0c1cd87e70caa09da734cb4307721c9c67085c11ae60ff42bd8f2b0ff61ffc5ae88eb0dfe1df45368e6904160a6c1298049147539a6406866f07f20ff42bd82ed15562a1c35a8e690c0e199c1378f2107353cae4068ce10b8235cc1fe82ed0772218c7338f1d040a1e0c1cd87e70efa09da791c3f907fa3c8a5a1c2ed1a4a3cac5a189409a4b00fc01d8d2513013cae67085c107721c9c6b9857b1e313ca64318e671e4f081454e4f19901a0fe41fe82ed1e323c5c5558e67052a1fd41cd8ba902ae3c9629180b90acd3c8e37f88e11706399c5558f169e432aac3b187cf0fda2a1c3de86b50d5e055c1688009041e3c7e115824a9e3b0bb473383230ec602cc3de81569e2f222c3e08f17150d3c6e5778ea29e33222c3de87b70f021efc78bc4e3039617ca78ac1a70bdd3c4e3fc89669e231a2c6114f0f81be0c9a786c9e70772297c785c3591d713c261768e450646037c0ab4f07840a3872780c51d01be1502302c31b07fa0fe43028f0113ce3c1c1ab8517126225c417683b9041e3c242e285c71e1623dc3fc8bbd0fd20c9c2ff85fd01be1d5c3d1810f0acd3c2e4d4893112e21c9c345867f184629743c38a2315e618fc35a8a589e13083c67088f71a1a217c76e8a329e0f279c4d4893112e20ee44b387f50ffe2ea447e8ce10e4e17142e3868b18461e1c28b8b0e9e030fe41fe83b90b7a338447b88fb10be1fe44478f011e0e25544c686f91d7a1e1c4008c1d06cd3c1e4aa8915131a0ff417688631c8a0c8c06f82090422137a780cf0106ae16f467083b911f6223c75e88f7177a1fe4176820f064e037c28b85671c3e00ec7724f018b7a338447d888f11ee2ef43fc885f07fa0bb41dc8b0b10c639147338323040a037c28b85671c3e00ec26f46058c0a279c4f785bd18163382302c3fd0af63c044b889311352297c1ac86ff06b20bb41dc88e111be2d3c5c1880b19c21c9c75188631c8a0c8c262820501be) (ReplayFast.packedGroup 6 0x2a1c0438aab118623d435b82c717b53bce2718f209c3326444ac89190d1619fc70c41b3875e0eec20d8aab11422a1c5fc84dd036617a25cac99112b224644fe89db172a270c77988f711f634344478e5107fa38cc75e85ef0bda27dc5438087038a13fc65588c315561adc7afc68b11e93bce4c8895912321ca439283bb077a39441fe8689192638665558a03150e18fc35a89fe972b0a8c71b89f887eb0794502831b07260a8c4fc899112b224644fe89db172a0d8c37f88e111ce237c4748b73169e2d745d4888f1a0e0ff41fc89f51d72169c2e08e1913fa1c8426e8b890d6a13a435986af037a27fc5008a030c0e3bcc1d787270cde199c15483f5031e2fe42f48095037223bc1454ef38c0e264c48d841d05b20b7c753856b021223bc14586671b3235f4255815d011e03dc0cf4eb987fa1ca439285ed1d7a0eec25f8aac9c3726444ac89191c332a1c55583bb0e4e0a6c14f8dd113ed2e565028c0b1322256448c89fd172a17042e183fd07f23c5c5558ded877635963458726972b28144c88959123227f4394872516be0eec1de83fd12a1214647b88f11052160c2c081530732139c6f687e88547276c4288d6513fa2e5447b88f911f6223c2de8ebd10be0d744fa834f1322256448c83fd150e38642f783bb037a04a4106868b083e15041618e1d04e20a8a5cac9fd1c362e545024d6593fa386c50285bd0e420e4c1fe83f9172a23ec4478d649c3721444fe89db06be0d8c60583fd0b7a26444ac89190e521c941dd83bd12a32f5c445895090a327f44288e1b14093a9e4c98017003600644664e1b8b7a26444ac89db0e420e4c1fe83f913ea0dd45ca88f711f223ec686885f0fb2223c6b28ebd0e061e1c3e888550bde17b40de841b083e0ebc1618e1900ca08343458edd0546142413886ab1e3d38662de85ef038a25644c88ebd150e24645558e6d13ed35964fa8375132225647794b9587f227d41ba86f507fa16f44c8895912320e4c3948725075e0eec1de866f08321a245558a870d6a1acc35789ff1402280c31f86070cce0b7c16c8ea690a327f42de86ff11c223a45a7888f0e521c9475e83bb077a21424a8cebd0f0e195c3df84bf1ced21464c8895912320ff45438689155507960f2839306361c84007885113ce26344aa89e50b5a33841fe83f911ee23ec4ef885f177a223c4a889e3172a27bc71b89c10bde04946f34b9593be279c4aa898d069e0d6c7794951869e146460d8ef290a3003c1ab835903ca0bb418d83fd10a225c449889a9149a297c4e78e37148216cc28c8ce111ee23c43f488290b02160c27381531bd92146007835706a20d3c0f2831b10a2254429a8e1a92a3003c1a7835106b20d5c18d81e507fa0e4c3908ddb130226e45158ce111f6223c779485187fa0e4c39081e319c223dc47888fb1052223c4a88851134225a47798a1e90a3217c1fe82ed0a321fa42c0858309ce1964218814f0a7e17bc2f684bb10a125464b689a51de628820f1c5bd1ac9003e0f282ed06360ee400789e7131a24544aa89e50b5a33841fe88f711e223ec3fc8bbd16e620a4447886306461bfc4f781e313c638dc4e085ef023a379a0f1c51901be1fa42c081e31ec1003e0f2831b001e29341fc8a2312a2147c4c3896714ba1fd470c8b9492a30ee475c8a5e801f079418d800f07260ff47af89510ff61ffc5ea88fd11fe33846b984c50b5a24b44b689a51c6e2734518804917022aac7ae4951801e3d7c1fc83fd05da0ee458588631cce0c8c1028f6b0b5a338447b88f111f62ef4414888f12a23d6406d8e1f0bde3d9c08e803f0ad5254667088fb111e14d44a88dfb9c3e3af42f7878702fe37ea7b5c9a51e2612227afc3f907fa0bb41dc872107262bbc2d68ce111ee23c447d87f916e620a44478b0b10c6399c19182050dfe26044dc8f5f1ed33d6406d8f679d7a17b45438aab0eae12cc29285809ebf28ac4dc898113ae303e1b98ef295df295460789a512da24b45778b751e55003e0078a3f0b5a3d7c67044df9a7a290a007c2ed077216f467088f711e223ec3fc8829111e2c2c4318e451cce0c8c10280df09be14642c087e909ce19642188f650932214c0338949001d3d9625985ec89bf037c2de8ce111f6223c47b885f07fa25b44d284de9ec73bac51f8a490ed316b43b44f6189ce10c45444f5d950e3d5627d8f2188d61232302c1ad034e04c20f2c6050af60c6c0f289e714820fe45118f5506b20d5c52f8f21139d3d561fc8a23148226a44988f5514be1bd43b689cf146601247ae8f5f9e2623da7aec2ed0772338439384c5170217240c181871ada2e4e5c981328b9317243b188809703082c733829b1702094a7aacc0f077226a449882ed19c21c9c7aa8f5b830e3d5e57783229eab13142e488831e36019a744c0191121389600c88d484e7389407541e58c0a15ec18d83fd07f207944f189df1eaa27bc37a8af30eda27044f08e8904e6170c6b981c51a7323ec44785ee84e725544c68f57010e230c3c087bd150e245417683b91a7223dc47888fb0ff22ef457c888f1cda2aac1398211064d09ce17681210252036c2b585f302ae11bc282839b04e61ada736c5c11cd93a264aa898d05da3d5c3c08087150e1ef43f38e891eb335b43fc8d069d1324544c682ed077234e447b88f11a1a1fe457c88630646036c0ab839b03be)) (q (ReplayFast.packedGroup 6 0x12ce0d9827102a212ca771c35907f20ff471488e111d22dcc5c1888f181e3c8c2d585ef1d7a38660e587810f8512ce1fc8e1906b20ff471488e111be23a45b98b831752223c5868c0f1c3e3c8c25987810f86072c6fcc5f3097a17ba259c4e91712072c3df87a11e7d05461ac83f9182e079447088e711d22e0c4168bd5111e2c346168e1f1dc6386478d8eff1bf20a8c55585ab0bda12cc2c08585072e054410288629bf337e4790c0491de53c7e11f863c9e37305c474888f11be2ea44708b8306b20bb478d84e9171215ac08e87b89e370fe42e98529182e23a44478e1f06b223845c18c2d161a239c5ea81e502360a8c5558df90af213fc2ab84451cb93b8e1ac8c1711c22e0c58688e9111e239c5ea81e50d5e380470f8b83185a2df41fe82a309fa2aac77185ec9a4b042c3ab8521105e10bc2b2480d86b2349437e88e111d22e0c4478b0d1d46387c4064f0984720d1277fca210e8e294a776cc1711d2223c70f88df175223841fe82ed0a3e20bc2b285fd0c4e2bf274ec6f716993a6608d85789c67063406381029c4f3bcc721480d8d5e0fe41fe880c981f0fe41fe82ed076e303c6fd8322901b20343c08c0f0f863a5270cc97d0e8e2582700c03f0072389c4b24df9943a1d1c51c4d6b81d60c92607c2ed1ad5254610789a684e30bb40d9827114c2279c52f8a4106b20ff41fc8a230e8e297437e86af0d56238446f8b831752380417689a912e22cac28b85650ace20bc215c42f1d910fd670c8e2884e30bb40d9827107fa0fe41fa89f1131a25544f289ef13c6277c28c85a90e8e27b435486af05462134652842a87eb0fe41fe83f506ae25445258929134225a45248a3f143e305c3a381e511c223a45238b83111e1abc61682a3155613f42d585ec92a33a647198a5487eb0fe41fa8a4b125226844b48a49147e287c1ac8747148e1abc37e82a311c22e0c75189510b5e3a724a8c951149120361fe86af0f021f0c1fc82ed1d2a37ec1db832287eb0fd42d485bf0b7624b44b689a514aa0d647148b731e450fd61fc83fd05da0fd453a8a55130226e4515874714e21aa435782a3109a10ae28c8df91116222442f87e9105a14fc2c0842b096a12621face2907ea23a44478e1e84e30bb40d9857b101a0ff41fc827113e2263448a895513de278c4ef85bf0e8e27b43578a8700ba3a94776835b182e2b446074eed931a0ff44aa86af0f021f0c1fc81cb0a2e1bec6f1c6ab07fa238446f88e9105e2ea46f14c0f876a0bb437f88631e122384149880b073509c61fc83fd181e0d5c1388a4b125226844b48a49143e305c0f2874711c2291c5be8b830d5e30b45438aab1dc7131476fc4c11c5509c61ab83f907fa15ec17685bf1c6629d44a08981137228ac3a38a710d5e1aac5438703010e017475287d111860ed410582c71cce1fec3fa8b5d15f209c41cd815700123c7a138c981128209c470e8ede981f0fe41fe82ed181e292c49489a112d2292450f83590e8e291c35786fd0f02238447487c31706223c7518e951ad70edc6b54e95839613f42f94c0f87f20ff417685bf181e29d44a08981137228ac3a38a710d5e2a1c3c08ea50f860ed410581cb0a2e394419380df1dca159c4348d29105d394635583fd0fea1ff45d487c91bc7223c2b285f3085e141457e4c0f87f20ff41ac81e51c5223844748b83111e2c3470f8d251bc523d6231848d133920362bd82ed036620341fe83f911ea27c44c6891512aa27bc4f189df06b6305c072874711c223a44f68b83111e391419185ed076a13f247ac3f907fa0d5c47a8a4b125226844b48a49143e305c0f2874711c223a45238b83111e30b477f48f586ae0fe41fe82ed01ca303c47a8a7512822604515874714e21abc151805d1ca20ed41058e671d2a1fd428e8e1d15f209c41cd806102ad39464c0894106ae0394607811b1bae222c42f87f91dc6081419248f586ae03946078c1711ea23a44478ebc985b0bb41db8c2c9c6703941ab82ed182e38664708b830f71303e05280a1013e17d409987af111523d6072835705da305c0f288e111d22cac5c18b77161a0c941028eed007600e4097480d836623d44f8898d131e245c4aa89e307fa0fe44ef874713da1aa435786ab13d61e1c40689e8972b141437d878711ce1dcc5ea804b091923d60d983f911ea292c5248a1f0e8e291c4a8ccb1145d23d64a889b911ea387a4a8c3f907fa0fd453a894313762604515874714e21aa435786ab14da1e1c533880d8f7e181c406885f177a3c047728eba901b0bb4406888b0bde072c0ba83b702ee2a5c1cd826f0ccd0fd61fc83fd06b207941fa8e2911c223a45c1888f161a378c2f785ed130a25840e587470f8225f42818aaa91eb2e4471443f586b21bfc5688e4486371d1c49f41e586b23c6a0d9c31b03ca06cc1fa89fd13f616b44c8895912320e4c72883fd0a3e214447f87290d120ef470c43f593b628144fe89fb0b5a1c841c983fd07f20fd447b88fb16e6223c64089f5132225644fe8c0f13850fd64fe89fb07f20ff450285ad1322256448c839311fe1ca415083bd07ea0d8c37e8b911d710fd6502899112b224644a889fc85470ff454341b383ca0c6c15189f907ea26444ac891913fa276c5ca85a70b82170c72883fd07f238cc71b89f513860dd44fb80490366386439388f711f234344218cf51de6) (ReplayFast.packedGroup 6 0x1d1470844b38a3e20ba215c151036612cc4bd8a4b085638c2406c5170ac910ae3a48a73080225144de898505da0ff435786ab0f021f0c51e880d0a2e2e04445885f177a1fa475d842b0ac925ee3a2874312f63a52758c42f08e939de54387811d4a1f0c73b4e959ca20bb41fe83f90d5e1aac50f899912c228743c387030f7e1e9428b8b811116217c5de87e91d7610ac79f4b818a0a17cc0f281ca92f739441fc8a1f124226644b08a1d101b141402483570d5e0a8c40687f91086376c2278e5c901b141444588c919563a941638b810d8112ce25988111c62054425988110366295c4bd874914e625144de89850a6a147c51e880d096e07945e5c829110d25ee1ab874914e625144de89850d521abc3558a6f0dea0a8c5348607147a0124282897b1796376e1ab8c2d1cce2aaa408c3f9036605443a287431ca2376c29a8a211242248c4cd899912c21aa43558a27144a181c4084e5187f228a26edc1b31bb60542713c5f31cde378e0df8aac9bb71bd41ab87430e8a0ff41fc8a211332258451486a9144e1abc35582a3144a181c50e80491bb614145e5c7fb16ba2f542468463041e2f2a6edc961133224841ab8c2d1cce2aac27e897b9cde222c42184511cb912ce0a884b30365251e17683b51e8912ce1fc83930a5212cc2e883a30baa174c4a38a2d00f61d2437a8a730d521aac5378a690c0e1bc44838305060612ac46c44b38a52238c4bd8a2d0e861bd451486a90d56289c512860709661bc418283031ec2236a67ec1b70bd125ee29487490e8a29cc35486ab0dea29bc53486070de20c1418188d90ed312ac4bd84659dfe16720a8c1b302a21c843a684010ed227bc232835719fa292452f85bd19c223ec44788f70ff2217c1dc89b91302250452f82ed07fa375e6fd8ebd064e150478382a299fb1da44f7815103661c843a6846514be0d5c20083b919fa338447b88fb0ff2223c1fe898105da37ec692c20f064d33f63b481b302a21c843a689ef08ca0d5c52f85c30b820ff429a89b91302250420083b905da3cec78b87f9177a3d1a232ca5f13de11944dc89811282297c4f7840107720bb467e8a551bb633841fe88f711e223ec3fc8829111e2ba41918e67040a3da46fd4aef8eae0a8a3b4c1511e1a1da40d981510e421d34200835906b63d4a3b4c15115de34943b489e49a4b15ec7994aef82a22bbc232cf631dd61192577caef02a133f629a846495df14d4232876915dd303e28b856508de28ea5f6c5bf01ce30f257ec531060a1bc225bc5af096d09c62fd8a6c83cb141465581830be50546138815103ca29824b1c3030493183c37841e594be279c1ac89a912e206cc1fe83f914461d1c52e86a90d5e1aac37e8a5b05461c0c52c88e111ce237c303883b0dee2d745d481e5049112de0a78582896b160c25b858884930ff438187a51e7e07a6231864f0c6507964f38a5912660bb41c981e50966293452f8359126225c428f85650ace20bc2178d2508ea08140f48cfc82a309c429a81b307260fe40a889ef14ea25044a189bb130226e4515874714e21aa43558a6d14ce181c12484b514aa204628f8811101b0ff435787810f860fe40e5851f054621343cd86a905da20347288065076a082c19380eb0016054c796849910d220b42c4481185da05d42d783b7029e2a5c2c1866710f609bc408839a901b147c1fe87810f860a8c1fc8e951556222c44485ab177a20b42c1856702a63b9225ac6f70c0e14a42e984b30de20c141818f6112e509261c981b307f228ac3a38a710d56299c3548a6d128627bc0f284b314aa0d5c53889b905da147c40684b504160b1c73387fb0fea39445ae8ba90492159a406c2ed038a394461644b58a3e046c4c089b914e21abc15186ab12820ff427e8aab0b56375c445888910862ef43f4882d0aca16042178afd096a3972259c6f70c0e14a42e986f10b3a0c1418184ab12e507963a385e50dee181c29486f1060a0c0c259897282a309c429a8151130a26f44a289f1101a3b8c1ac89bd130a0fe41fe86ff03ca238446f88e917062ea44478c0f1d62072c3df87a11ea21e1a406c15113e20d640d9874b128a26f44c28271182e079447088e711d22e0c5ea888f185a20344b18a571dda01247378e2692c727c41ac8c1711c22e0c61681e516fa25144de898507fa2fb41ac8b83185a2df44df8945128e26f44c283fd12c61bdc29486070de20c141818973095616742ea8dca901b20342f24dc98092122a406c15113e20d6460b88e1170630b45be81e5023625144de898507fa09c44068bed9d0a29a2406c945137a2614406896394de25463598950901b1bdc29489470c0e258c3788305060623642558dc91c66168a0a8c3f907fa09c417681b3072605444c6895513be1d1c4f686a90d5e1aac4f5878113d21f0c37b8607101a3dac5f689e50df6147c1fc83fd11c2378c41681cb02ee16bc2c14f6b8bca181c37b85290ba61bc4182830311223d866e38f2389563c6e2f48eff836e168a406c1b307f2277c3a389ed0d5227ac35589e90c0e1bdc1768393182e20345f689e512aa24544c688df1752238435782a30a3e20bc2b3810b1a512fb629485d30b3a2fe437884ab01a20c0c448480d8e8e179430386f70a521bc41828303112212ce255866d120e0a2c11f8bec82a309c40d98151101a12ca73bc4fd1ced))) (q (q (ReplayFast.packedGroup 6 0x308a78cc4550d0238aa70dc35906a228aa6fdc1b300c2386c6fd87491c5d3c5e379863f0e393c4e7728f0f18463c462e086850e493c3e2e18f0d877a1ca2784c3031e11378e2828cab1cda17cc2e18de29ddb20d43bf4dfb80c2276c4fe8dfb140627dc35785051322256448c8eed11f223ec67a888f03ca39b472186871e0f0b1c3604eed92b2264435789191dca324c2e085c31c853bae4458d071cda308a772c3bb1dc71a1c3934731977a217c3988eba9d6f17b474ecccf0e49386e6fd872100c206cc70d874c9d17111c3ab4e1b87fa1004502899112b224644fe89db13ee1bec47088e916e62d3c4478d071cda386c6f686569c371bec474888f16e6341c4708b4f1cda239c5ea8b5d07fa3c8470d4e3d8cfa1c9a6fdc0610366281c6fd87451c5d37ee0308a0700c228144ed89fd1c7a1bec4738bd503660fe44fa87471406193c2828dfb13fa1414024848d08c61aa43558a011d3a27fa740c4371cef132422d4e3d80c227da708c8331556083469a4dfb9962018437d88e9111e25644fe85f307fa1abc0c18eea9bb7333c2f84d399a7233826ebceed090d349628c853e99d7119c4bd4c07838e061c2f746559e5a38f20a8c5290ba6156a030c1b302a2016c030874918dd07ae0f586548ed30ee469f406180b629743b4805b148205440d9806114c20ee44f389a9126225c41768ceb180e23dc35782a3148224c44b885170fd2083c7878d28980f0ee45208971126226a46034ceb87721ffc47e8c0799c21c9c35785c50b8e1a1c721476982a206cc02d806114ba29841dc89e7135225c417686a90d5e0a8c4268a330ed2273c2b7820f0cfe1c9c47b88f11a1a1fe44148e2b0c3a0c9c222844708a21b7406b85610aba12642d385290b0229323b4c9e706ae261a215cceb068d01863a28c6e80b705440d9842b00b601844f185bd19c223ec44783f913be1d2475b89ec80c3016c0a881b307f2277c3a4842b13da0fe44ef83750dea018467088fb111e3ada030c7210726169c2d689e50a5227b448b86a90d5627ac4f486070de20c14181876912fd016e21581510366016c030494797563382030c3b905da0ff41fc8061143e24844cc89610b7a338447b88fb10be1fe44478dd710a30d5c60340618e920182244cbab064501866ed848911f6223c772848911f6223c77188f7177a1fe41fc83fd10a201844a38dfb0b7a291c35782a30f363cba428c48911f6223c77182ed077223dc3fc88511c223a2c73b80e71a4939de17683b90ff221441fc83fd1e0e3a0473b8a389e0f39b432b4e118b863842772c96912fa16f465589649dc726842de8b809d031abc51c4e118b8216f472186af148d12261dc8ce11ae612226edc3fd07720bb41ab8f591bb623dc47888fb0ff22be4414888f10a22ba41918e67040a039406d89a112d2291c35486af0546390c74085b71ecd376e17683571eb20ee467084898e4e17042de8929134225a452386870d5e390a02dc42b0e4205440d9805b0e9e12241dc82ed07fa0fe4490899912c2271c37a856f06f61c7431f8a25041e17e435a87871dc623dc68687f90fd2187c193844501ae14542ae448985da0d5c7ac83b907fa0fe4490899912c2122451085ad1c223382244c57b07f225844cc892105da0d5c7ac83b9143a122447b88fb0ff22ef444783231cce39b406d8e431e5213a44bdc5210ac9122602483f912c22664490835709121fe44bd448999c2170402483fd06ae12246ed88431eb9395e51288ff8d62289a428c02900560c9a407c6f50e391f0e237856a80b710ac02d87c3007e00ec4b685ad19c2147c47b8bbd0ad91f0e42886af07fa1aa40a8842b00b606cc4078401077223fc47b88f111f61fe457c888f0f862e0415187e30bde3b9470c4b81814a02842f847c391fe23ec44783fd0b5a26943c08a310f862e0247fc39319c235cc47f85c10b5a1a1c49689a51c8521460d981510856016c3a4897d127a26d452985ad19c20ff428f8850901f1d2472b86a90d5e203c4b689650b5a3a566558ccf19c1203e1fe82ed06ae3d6474a87af0ff23cdc73384fd101e16b477fcce11de7333c2f6480f934a203a74ac8f71d2a16b46704e5785da0d5c7ac83b912fa24f44da8a530b5a33841fe8e1191ee23c447d87f91052223c1918ae91cce036c1028f6680b705440d9842b1c22016a27ec0a509f9016e3a48e5700b53bb65d4883e9dcb0184176817f02ee0c9c1cd820504ed016e20083750e923b943578eed177a1fe4686805a91e7118c79f405b8a6a0ee447982a31de620cc02d80630b8635cc47d888f1956083c7a548f39c3e19fc47988889de70ee417682a30f3614d41078f4e9ddb1abc1fe83b9111623dc6b987270d763bae70f8e190be53b964ea856f07fa14a41dc82ed008228e47728d0d0ff22ef4107832701ae050c2ae8109088a159c36e861e9dcb26d449e83b9111623dc6838f431cda3c643934ee3877233846b987270b823c42708c57b02a206cc3a4842b1c22395e01f803b12fa38062b5886d17aa3802708c357130e3842407c35715d2081473383b905da0c8c1fe8f59054613f46ed8e810b82395c4074e9587fa0bb41ab8f590772222c47b8e1f19c21c9c3c384890b821a1c3fe8c2316ee3cda708c3571472012478989b5127a25ee47b8f2b0ff62f547798f34885710ac0d9815113e2) (ReplayFast.packedGroup 6 0x2d3c67089768367004c00a801105f232dc46e8fe511b60cfc46a803500621bbc2af85a712661bec474888f0bde06f420f841b05c20f5c0d9891e9feb0fe44bb4ff386b2083c7f8c5fb18c132de00a801300220cfc46a8fe705f223343768071005e00cc7f788e116fa3fc41ac891705c232dc7ef4ff18026004400a8fe71fde23845be86ed00e200bc0198ff31fe20b8465bc64104ca249c45a84530bf21ac430d88d30cde199c15f8cb69fe3004c008801505f23fc27f9c2f91fce3f7c00a801300223fc6466800f12ed3f7e01780331fbd3fbe00a801300220cfc37d88d49fdb30644684feb841e31827f4c1b707513f9e4918fe586023f8e1fc891e9fc304240de813e9fbf0b841364fdd809223427edc20f121a24140128f1913062b927ecc5fd0bfe2a92773c20f1dce0c92173c071005e00cc134826d057a0b9a7e7c20f1f9d3f5e28e851b15353f3e2298ae5064a1b745964cc5802a004c008863f0c8a22d466288909f870b2c1254d9d9f36224266ac6dd0a85260e2fe85ff153925de18088849023260c191433f8dd21bbc0378035006200bc00a8013002224cc6ce85a71f86236419f88110e3615743a287351256248c4bb88cd1fae244c597c147028606c40eb4811867e24cc0088013002a3f0c46c8d9d0b4e2044495851719aa008c7e78937124e32ac4458bbd0aca118c7698b2e9f9f24cc00a80130022008c49588d119bf145c66f8c1499ab24ac37487430e323b4c49348119266004400980151f8623646ce85a70ba615bc43f89271182147c4088cd5116a30544348bbd105a222c2c084910dda00540098011195624fc35888d31bd31a3c3324cd58a3e2434482801500260044597863f0c86008c448850519561abc024888b1112210c5de882d1cba316c2b385810d5211440868de8965f1ba437686329023004400a80131b3a3f0c46c85d310fe147c49982eb005e00cc23c847b013213c417c8301119a247c6e2893b165e3dfc4088890965f005400980110c7e190c0118e1111210cfe0088013002a3f0c46c8d9d0dd20bac37786ed165e174c66a887f0e2a249c28f8fcf10d220bc2fc8937067e18d27e7cc150aca24dc2318fce9faf072460e8fd5976e17ba597c92b0a2e0d3c2d382eb002a004c008837b11820be44668b2f06f2083c4484fd385f2246a769c517002a004c0088ab908a624dc29f863f16563b4c0114fd188a6083c42e4fcf8dd21bb419f87150c713f1e23c863c9f8724cc6ce85a700de01cc39086ef0bc6335400a8011002615bc4608fc71f9e23ec4478fc3195e248a7e7c0150026004417c8fc3119a30244914fc7924e005400980111f8e18fc0118fcd8cfe3f227e3c0150026004445a8fc70c8a3f2e35580229f933a746554fc7802a004400988b50bf2249c23782eb11222a8429085230bf211bc4868905004a1ad47e3888b11ee341c2f78e6d0e4a06fc3458aac9f8f24344828025177a32a42b58fc58c563f060868e749b3b24cc377801500260044471892b0a2e367446c8fc111b6004c008801505f223342de85171f863f14448820f124e114c42e853f0bf2218449b8ac30c7e38ac33f80229f8b16f400a8013002219140118c13124d3f0e1ba8301123e004c008801505f21ba401780330e321d240118dfb0d563dfc49b4fc18602247c0098011002a24ac2de8b5f11ee217c29f8fbf88a623427dec4551f77113454e4fb98b7a1ca274bc7c911e13676180891f1b3a0fe44914d9d8dde238c3a288090ae61d1439c866f06ea0c0437788e31256004c00880151266145c37486ed121e01c40378073124e074453c8fb90b3e21fc2d48e9717fe367449b84791e3e026a6cec09905d6005400980111b3a37144694e9780220054009887f0922160474b88769f731bbc2f285e91f6f13cc2d141d1806200bc0e88115027d1cbe34583c50e5d31061088c409f6b0e1c7d9c0ff066d3ec61d7833a9f5f15a4650cca10c553eb6238847315113eae1f683ef00f53ea61ef83e11a3a01ec26b87389f4f31c42e9873d0e720f7c1f084d700f53e9628c8e3a9f47058c2d14fa191ee1c9a7cfc3a705520eb27cecb1d0df93e6e1e183511f33083c7ca4f978bee1bac7ba861a9e872df44634e118bf63d0c57645078a0e384442b4f959a1a1fe47c9c61d1f231b7c1904f8f86de1bd41a24f8d9356006400b88d69f1717fc17787e89537082454d4f89844a0d126b2c3c91ac93e1e2ff82ef105d3e161b783449f07182430588d29f03148423385689eff08dc1bc82689efb036c17883229ef70f0c1a987f91a1a0ca419080e101b61b7c177861d0c3e1a243458447153937163768dc49ef3006400d804295df119c2358aee9eef00c401a85609eeb11142ab4e69814a027c7344eaf8cde1a3c7574f738a32160a7b8c0c502053dbe06b8f5695a3147c2c4429381ca305c568832284ef077c14982769edb302c3934cbd8a2e21c665e85668f6b04c43da88709ed719fc3604f698b4e33827b3c5b70b72390a7b1c8f11052160272cc6fd0a2e39627aecb3b0fe13d6628b89e29ea70adc1f84f518a2e03946fe4f4f8cca3d2e21e84f108f12bb61078aec965b2cb42a14f478d523d163558a629e872b0c3e34f3b807200f4107824e9e6b114c61c4f33841e3812479c7a511e53cbe01f803b0ad13cae16882529e53019c42c4aa7954e)) (q (ReplayFast.packedGroup 6 0x4c008803304d20894819862aa09f145c2b4504d92460d54825c339123534fe1d78d3ea09312a46c190478cde19927eec015002600447ee8131208b072449950438e4e2d3c4105041836a046281fc3af07ae218c48f503d83ce0774190503b89c2142a66ac45319aa306281cc46f0a1140de0078031006640d61ee833aa06711bc46850318b661ca2817c5190b661502732c3bf1cc940b62de8c08a0570a1c1d65029857e199a793c20b1e4d38361e08e0ca04f11ac2b250258bfa1d6a811c6430e3940861e18292a03f0f0c07285bd06461fe480ec8f718113b9e0728ee69fff3ffc493501b80de00d401880730aba3ddc29485e094f329e401150198c8a3f7a80bc6b30f0d20c64188773009a039422b50158d1238ac809c4c10e493b8e1e48ee2a0231bfc63ecc7d0ad106ce00a8013002224cc0d98d4ca01f00d4018900d8ba6402e294855ea013160c0a483a6a00f03944868025194a150c0c484c1200b0f3c3b18812a0072cac28c85430c2e20ba5f0c74717c1400623785f915413ffe00a801300221cf42d38ed30e321bcc55c88b48367005400980110b7a06cc29488dc9ffb139c21384969fdf322c1d348e38a52238a7f2c76310260f325cac00f006200cc19fc3e70675030e1e883a4801f030c2d389331fde23a44478015002600440078fe50045030e7fe8933002200540098301123e0be4466800f00460cfc46a86e90dda243448280c306b2245c1fe86ab0d5e24dc11b863d08c62e5449340c38dde238c4958011002a004c180891f1fde237c1fe800f0186008a7fec6ef11c624ac00a801300220cfc46a82f9119a0c0448f835b07fa004400a8013001e008c7f788df018723845c18b7d05f2233435780c29ff70d6c1494fe78312061461e40c3921a24145438787002a004c00880c3001e008c175890d120a00947f38d290d061a043e48c231c3a039c10483249ff314144684fe781860bac48280251a521f2430e8d6d8412387216ac39d0515030e00a801300220cfc46a89330186003c011870511d2223c4708b8305f22334180891f05d61bbc01a803105aa248c1d8832301be23742af85a71956249a16ac011002a004c499800f00460be44668301123e016c16a8a798d5622d216ac011002a004c1b8833f11aa24cc061800f00461c144738cf506021bb4038802f006608dc13282c305aa249c14585050d8219bc338866711a5243e1dc8d82818724cc008801500260d3c19f88d505f223341ad8913006200bc37d88df1752030c09f81091fcd030e474888f11c22cac061834f002600540088d6d11b60cfc46a82f9119a0d6c48981d106b2245c00780230dde00d401881bd026e3fe404d890f11ba157c2d389270a0a17d2487c90f00de01c40398011002a004c180834f1ada236c19f88d505f223341ad891303a229e43778f010b4e16a443f8fb70b3d3fe611983428187004400a8013069e0cfc46a82f9119a0d6c48982eb0dde00d4018802f0aba050c49581090a3a037c37d88e111be030c5d48f249fcf148c2b34fe5995623427e9c015002600447df431f84220efc190400f802a004c008800f063e23643a38fe6863f0c7c4994d6d802a004c008833f11aa0d547e9431f802a004c008833f11aa1bec18f88e1169e1ca4180891f07723f4a65bccb70bdd184e254809a8a770a1c333431f8dde06ce00a80130022169c2de88e311b9003e7f381b3069e00540098011067e235417586ef121a2414012800f11c624ac18f88d90dfe238446f8b2b169e2e0c29d891706fa0e2446688c11aca03946b683251ff208242e28eda8a7700540098011067e23541a786ff11be23845c18b2b16fa0bac29d87c91fee3f942e385c50bfe17f41a782eb121a241401287230d1618543098c230642150c552891b01ba0dfc4894ff7969e3fdc392453b802a004c008833f11aa1bfc4708b83169e2cac5be82eb1ffa1c94394868b0d123fec30c853b064a3f4a7fdc6dd121a241401285470c3e06147fd4ffd8dba243448280250b8a171c29b861b0c3e1a2c7fdc20718993fe61a7890d120a0054009802500220df41c488cd118235940728c23064a082474987c90c2e150a7f2c2eb1fa638ac107832b8a7a0c9218fc00f002a004c008833f11aa06cc5d68739119a19bc347893b06e23fcc448400f8b4e0054009801103660d3c175890d120a00947f288e111be2df45958b4f001e24ac19588d90e4a1ca415086891fee3fe430c8547030a0c7c611891b1d260df410388909ff3004400a80130dba2b944684ff7965620bc309853e865700540098011067e23540d9834f1fca237c007892b05d63fdc39d83af065623341b9829311813fde1a78015002600447f288e116fa19bc347893b0bf63fb27f2c0150026004419f8e798dfe2352007c5a7002a004c008833f11aa06cc1a782eb121a24140128fe511b2174c43f8933001e19bc39b868f12761bfc2fd86b311c223a43e48b7d1cf2223c29385ef037a069c20e8a8705c21d5c44882070c39003e00a801300220d3c39d8d550656247c4668371001d3f962d380150026004419f88d503660d3c37f88e111d22dcc5a7888f0e4a1ca415086890b4e24344828025126617bc75e8d07196f069c55649778a3e16020d9c0150026004419f88d50dde00d401882f9119a32dc46e855f0b4e06cc46c86fb11c2) (ReplayFast.packedGroup 6 0x4401984530c9238ac48d8b950666350446c464988a6005400980110cfe1a0c46c8b95119a083c57286dd0a86037c0738fda8893089459142e780e201bc224905307e241340098011002a414c17388cc8893003c01880150026004401986490666233482682e791a2112400a801300220b9c46a8ad91256248c02d802f00661c144708b7d16562e0c769891704d208dc7ff88b4977f04245df504d8026004400a8033001e00c419988cd11a22b64495805b002a004c00882e711aa1bfc4708b8316562df437b88b50892248c01780331da611bc48b8b23206708941344ff9982a2342324c6490026004400a9037119a112417388d515b224ac491805b005e00cc37f88e116fa2cac5c189271da6245c1348237206624da324c00f006200cc038806f06720fda224c00f006200cc825805b002a004c00882e711aa1c144738bd511c22e0c5958b7d15b224ac4918905004a192449f8ff9122e190449388b508a617e430d8ae5053e082480f80df01ca039c82684bf098a11242478aa50ee6012a826c90d120a00945558c230eea2a94025902d88d2122a80fcb831656243448280250a86151c3708e93098a38346114ff9802a004c0088ee19da62342418c44d08aa083c4868905004a03944188ee10536094a7e0c20f121a241401283251cca03947704ed3841e2434482802508a62b9476e8e2b0dba1b7c2ff85fd098a150c7068e65154d192602d80150026004417388d50e0a239c5ae8923001e1ae476988910c92083c16586f71f12092a769c6b905ce413432342e785ce24ca6cecfb91b3930762de8fc085cf004c008801520a6233437a8ad91256248c00782e711820d1c0e480e500b6042409687ab17523aea371c5a70dc6186a173c0110026005460e88d90dea0b9c38c871b20a6233456c892b124624344828031005e009482b8927027e114c0848ed31d76169c2dd85bf10d221b45de8b7d19ea222c6628739004619bc2828bdb0be60b243578fe183822ab2173c0110026005460e88d920a6233437a8ad9125600c401787430046145c7f08913205a415c3878927027e0b9c229810911223aec4348b7d165638ac2a1868301be3f6c0c3853e9fc300540098011183a23643a18023124607247f085f3002a00440098ff89fc32b6449580130022005482988cd1246072407286f500b6003c44587af178204b260ec0130022005482988cd15b224ac49185bd181223dc47d885f177a223c60e4fc1a03e1b8460d4c1d806200bc60e8ebb0bde3f844894ad992460054009801120a6233456c830f11823f0449981c920b61d0c46c81b319a5416e00a80130022008c4918ad91f820c3c46086f503921d3c807887f20b63fe42f9505b8a3e003c4458bbd1782159a7e0c0150022004c18788c10dea414c466805b0e3224cc49381c91f82008c28285f31116222482d8b4f0a3e2a4c43f900f11b13f0649981c900b6243448280150026009400886450c7e224445a820f009241742f7888b0f5e1f64421905b0262093c62d8f55017a3f0282ec015002600442d381b311b21ce4358868f11a5416e00a801300221f645de8c15126e3ee431f8891190e008a82cc3fb15592b6600a80110026235456c88c1124624cc64685a70af23dda5bacb751045412602d870495b3004c008801520a62334491805b001e00c40178ad9126e1bdc8168bdf11c2237c5a78ba920ae04fc08481151bce21fc80788d9078630fc4698607068a08fc824809aa0af003c09b8346a05b01bc018802f165d2b660378031005e2cbc02d8031005e249c2378b23044a2b6409f81091a452b6609b834280b700540098011069e016c46e902d11aa414c4668ad906aa248a56cc0150026004482b8ad91169415e1a780150026004402d88dd205a235482988cd06b2245c826c00f1a5d2b6600a80130022016c46e902d11aa0d3c82988cd06b2245c01780330bf21bec4738acd209a249c170846f15b20992826c5f90c4a00bc01989270c8e11bc56c8268a05b0d3c00a80130022414c466830f11820d5c1a9891711b640667dc901914f1406e404874520350c3e0378031005e38dc2b78147028606c480d874503ad016e02d88f7177a2dcc37d902c80b7016c434830f205b250c1a786f5001e3b541a34fff8bf2003c1a383450212089428b846f1f5d3f2e2de8b6e80b7004c0088015069e0c3c4a19053119a3f2c4488351041e236c499805b110a40b446c874507ae3ffa816c93316562df42de8edd124d3f2e1878943069e003c00a8013002234bc82688b5205a3f2a82ac7450e3140b61a78fdf205a248a829c00f1b6940b637a800f002a004c0088db50e3223343a18933205a2362826c0150022004c7dc88b50bf22cac5be834f001e243448280250c8a008c493845315ca186c14f86811b6a2334104831d0a8e150c7498c230b7e24ca7dcc02f00663dfe3218f7e861f1bec470834f001e00c4019904d12663ee41a7801300220054019800f00620ccc4668359122e2cac5be890d120a00946979053116a1b7c37082f105de0c3c1888ae30c3e1504262844d0b7a16fc3ad88d90efe2f8434180229f730d3c00a801300223ee44668359122e414446c83d7123e0bb4829c00f002a004c0088d2f116a17e428b882e9f730ebc00a801300222e547dc88d8a0a30ebc7dc50338bf2239c566802f002a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdec460812d124607241b788cd112221a45de8b7d1116331c2f7866f0b4e16b47bb88d90e261ce2662c0150022004c0e8883106f623041b78eec906300d428a80150026004446a86fb11be2ea47fc4035802a004c0088891006a33146b588d50df623844738b7d17aa20c476288c09ad700d4499801500260044448812d1246074402d836f06f623346b588c0806b24cc00a801300222244096892303a200d401888dd1f020dbc1bd88cd1182157c10781c90b4e249c2378fc111b2403c43f851f19ca15927e0c0150022004c0e8837b11820dbc466890d120a00947bd901c9f03004400a801311ba24cc448812d1246074402d890d004a235437d88e111be2df45a78b8317523e0443f900f11b23f0408d836d119a083c66383c30d121a2c19483211ae60bc41394fc1802a004c00888d5124623040d98c8c9f03005400980110a3e3fe2662c12d1246074402d8015002600443eb8b5d11ce1c144a1836f06f6233446080e5198920c600a80130022224409689230bf2074402d837b06da235446686fb1fd6083c4708b1915ca2e0c4184f69858a08341254eed912204b4491805b119a039466288411d8b23446dac46f08a637226b5c1c901ca33143d68ec490633314261844d10623ffc7e04cc5841e2df45c18cc716320ca419282a107822b625e1c04920592e562dc872895b3243401284c3089311347ff8c2286670054009801111b2403c49580e5064a0ca437082ed200d04b600a8013002207441ba88d50df6237c5d488e106d223341b988c1121a2414012812d10fe147c6f38f870aca0434187c10b1f5904b600a8013002207441ba88d50df6237c1b488cd06e623041b88891041e17e402d8feb11c21ad45be8b19098623a45bb8ba917062d3c486802506660c3c08681a71a4615ac75d812d08e2115c0708eec86670054009801111aa17e446688911fd6083c18786ab06650c3e00a801300220a846b2832911b203941874333921a241454388730d62083c58c84c3004a388c34682e78796038419441d186660054008801303a21bdc45a86f511aa0b9c02d86ab127e112456c8890889300bc01982e1124e0994237844895b3074437b86f504861932199c0150022004c0e886f7116a1bd446a86fb11c22df40078db5119a1b9417383331122331c3378ad906860424691892695b300540088013116a247c358893a923f40a41204333805e0054009801100662b62187d00f11b9074602d8031005e00540098011124e074446a870511be2ea4187892b126615c419989131daa050a199c45300b61c144708b2b16fa0b9c4868905002a004c0128011066623645ca88cd01ca33542a38543098a16fc36e8fd715c90cce5a78b2b001e00c400a8013002200cc2de905118f60ccc07288cc91c7106c20b86cd0e950c3e0078bc1061e0054009801103a2235482988cd00b61c14474888f11be2ea44708b83169e2dcc4938f81023614d402d890d120a005400980250022379c43f900f11b235944998d730ace3bac73687630dc2148c552879f041235aa187c015002600440e888d500b61c1446f8ba911c22d3c173800f061e042408c81b5123e2db446c8de710fe238c2d38fee923f004c008801520a6233448f8015002600446f3887f201e238c7b488d8861f003c1a341d183a2249c173805b002a004c0089053119a2f0c46e830f20361c3c7ef8cc51fb62da4030891e9fb701c40098011023202540d88241083e18fc1724cc5801e0d125e1c9330026004400a9053119a114c7ef8891041e145c5e1889d113e2cec3ff853f0b4e16f446c8745207e1cf25e1c453002a004c0088cc5130e38ac01180e701be1a0c7ed4987841e3f3c36f8ae483a30b9c0e8894315fe0044009801505ce415446c9053119a3f7c448805b0046261c4428b690d5624dc084867f041e06cc5e187250bee1b7447b8633177a118c2b44fdf802a004c008901883a30b9c01780150026004401981d1122e2b6613482371fbe29e20e8c00f006200cc825892703a2016c38288df1752239c5ea8b5d11c22e0c5a78b7d05ce00540098011041e4134324845120b62b8c30e89370bf62b644698d6520ae1a3c46c505b841e003c00a8013002219bc82d893b0cea23643a38345044a092c16186d2a0b7004400a8013124e003c82b88b5068a08945918481049d415e00a8607169a18d4112824b0586347a56cc90d120a0054009802500221b7436f85ff0bf217ec1908325126e234c0c28b4d1846118c55280b10ad11926107801500260044715861f163219bc2fb85fb126e234c5a6863508c60894243824b09f20b0c36a41d18486016c38288e1105a2e0c5be82e7002a004c00880230c92237482988cd041e2b64340867f0d06236480781d1209b111c2fe861e83a3004400a801310fe2364466904d03a20c9419486e102f606242c141d180de00540098011030a03844318913110a07440b78b6ca09b00440098015119a24340128c230ec6204c7ff8ed306413ffe482802505e20bbc5524ed3880237ec1e74ad9802a004c008802300b61c144708b7d20a6233410788df1752239c5ae8cf51706243401286230c3a111c22886df06420c940c28ad918460a6412984850d812b661078b8316fa187436f83250bfe24140128f2d1549192602d870511c22d3c5958b7d05ce003c01880150026) (ReplayFast.packedGroup 6 0x224402d820f0e0a23845c183210dbe3fac33786e1065202d443f83731246309401a89370c0e20b4486890500e60fec3328491095a16042c484dd030e37ba017c1d1005e246c1b48923009e00bc48d800f006200cc7d880150026004446c805b002a004c00881d1005e246c1b788d50e0a23845a781b30e5104b634583c50e4d013e81b8fe2805f00d449b805b002a004c008804f11ba00bc108812d104623dc18d8923077e099c49d85fb0cf20ccc63088d48667005400980111f72224449982c512050c6e1088035126e1bdc0e8805b002a004c008837506e22354448870511c2239c5c18b5d1d46221418d8d6511b10c6e007806f0022403c1eb8b6d02de06d40d7834d044a092c16182c706361072096c1d100b60054009801116e604b446d83751cf104b65b98bbd0ff21f64017821100220054009804f11ba046c01a893700b60ccc6b588d9201e21fc37f89431f7222441628de7023e094a017c011002a004c01a893700b604b40178d0d0f5e1f644218b731cf2004400a80131f72224449985870046321c46845878392005400980111f72224437b890d120a009431f8fdd124e04340248be50c923d540708451155900be00880150026046c096833311b2222c133893b0c2619c4337893f005e1d0c49981c918da17ba017c267002a004c0088587075e0ec4017888484cf208c01a89370dee003c1338ec5069a0044009801502360ccc46c8401061600d449b81d100e208dc11f839105c62af449f868f0c7e1d0c3694ec580220054009804f11ba00d449b811b06662364303900f00e6046404b84ad1d8a250c55e8de9127d3b160848011002a004c807887f00b61bfc46f8d9d9752379a133c011002a004c027800f006a24dc37b811b066623644458401061607441d783b1110a099c1c88237069a41041d342678022005400988dd04ce0742309c88b00220054009804f11ba046c096833311b2074430983af076222140178267926607242f785a71eee1c4c39e402f8022004c00a811b06662364200830b03a201c40398391005e1a843a8873a805f00d449b8237001e01c401780130066190413382d7051a0e92309c93b0bf6004400a80130c2633163548022957b005400980111f72224473089328c27222c00880150026013c46e811b025a0ccc46c900f10fe00d449b805b121a241401285871f722244499820f0392249c73785ef00923d0430e85af113a308c5bb86050f0d161e411811b08020c2c01a893703a2016c0178033072208dc320826705864114206433388020c2c01a893703a20ccc2c388f71521161e0e88035126e0c2c200833300b60054009801116e639e400a801300223672199c01500260044337867f0cea24fc4698607066611263208d268667181c37b8071002a0e4431f8b4d0c6a08fc1718d1e825b004400a801303a2016c486802511b60dd41b888d51122083c38288e116fa2e0c09683290642038436f861d0c3e130c199412d80b60054009801103a2236c1ba88d506e2224438288e716ba23845c18b7d041e013c01a89370dee003c4868025025a0c9407080db0892145436e861d0c3e130c2148aab0efe1fb441a84571ba20b445768abd11a5112602d8015002600440e888db06ea23541b8870511c20c2c224882f120a00942ff85fd0ec22054769444980b60054009801103a20dd446a837111221c14470882d17062d3c5be820f006a24dc4868905004a112430e85ff0bfa405454e4449802200540098967110a0ebc007866f0e4619d446983a7074a181c0a482870cca12442c3887f02d2184a096c3af00b60054009801103a2236c1ba88d506e2224438288e1105a2e0c5958b7d041e243401286df0dc20bb430e861f110a19bc261812d07960cce6118fff209a2342096c013002a004400788d9066621fc39f85a72011013e0e8805b002a004c00880e5009e236c1ba837111aa2244107870511c22df45958b83064a0ca436f86e105da18742a082a10e46401a027c0e500b600540098011009e35ac5c188e1025a22446628b3311a1013e072805b121a0094027820f1d8a21844328ac30ffe0c9419486df0782112430f4ec580b603940278cc51fa6150a599c4531666261a662c20f0dc20c943fd8ac31f9e249a48bc90d004a2cac5c1832506521b841e0854308931154224404f80b6245c09688e111d22ddc027412d802a004c00881d106f2412446a404f81ca0054009801116562e0c762832504123efc5958b7d002a004c0088543203e1b747f6403583a2016c00a8013002204b4491803504860de41bb836b11aa230446686fb11c223a45958b8316ee331449580e51ad63b141928011002a004c0e8803506d62334096892306f223541bb88c1198a24ac02d82430df6238459588e916ee2e0c0728d6b1d8a38348108b7d0bf22434482802504123b6c027901f0c35013e486802508aa114c55587630eea220402781330392400c2e54ec581ca243401286e10a861154229844d1ffe1dcc611804f038604ca6b5c3bf04220ca2662c015002600440e8803506f2235437d88df175223845c1836b119a0ddc4608243025a248c02d8905004a249c2378b23106221fc80788d907863df481e82290f9e1d5c2908c149063147c60a40359266004400a8013006a14547fc8011002a004c01a8cc511ba14a443f81d11062)) (q (ReplayFast.packedGroup 6 0x340a62fc0a9014e317a65bccb713461bec28b88df1752159a65bcf7514ee26bc80d85670ad6145436e852308c6353c11b8cb7131d353e6a7863b8dca18ea80dc7f311d21bea7baca77135e01b445e86fb11c2237c5be8ba90ad6159c75d85150dba148c4d18cb7131e19044db86a91366155c222845b196629fa65bca77135e1bec45e88e116fa32dc2ab47b986b21ee265bc99f12960274485806d088a116c30f843b041e081c4c98aef132e0bec64cc6f70de1317e1a7814518be262a53bca770b4e068c4d58c77137d29de37d88df175223845c1808d011202a4053808b14ee262c80d8c990ab6035c07f8ea71eea04240a2834f006232da7bac6fb11be2ea4642856a9933321464c4cb7990a2ea44a5809d121615942b585230a421ad463fc75b035a1c0a53bc6fb11be2ea4044808d135617a480d8c7f196e3dd408d86fb11d2223c4708b7d16e617e44a5809d01160224485808d0c36187c337829f203a384c53b89bf0d56341c34486b500ce2aac42c8a87035a069c691901f8a1217ca53bc06b00da1cfc5fc8a7707ba38ca80ec6fb11be2ea447085f912960274485851f1bce20bc2b2810d021607847d6501b9346145c80ccc850ac932de2ad8c7f8df6237c5d4894b013a242c28a852d0a5632642b38879021a042c0ed8fac98ef252c04e890b0df623844748b73169e223c68387250d6a1a2c3448cb6861f31fc4c58c77061e156c2d38c8d13550c3e4a5809d01160224485808d0a2a14b4294852b1c2621e46f381db0aca0fec1874c77935e22f42ad852d0a5631dc477887898ff02a40538c7ea01f03fc2ad50078c3e1b7c1925003887a19927ffc6ab136d3fd66428b228d3f02ac054869e9fdf3fb40c68a949fdb0da419b4fe385c21b4a7efc3eb124d3f7637a86451fb70de438c4fd787ba0bec1d24fd38a820c4437f4fcf833614447e2c01f02093f06144866a9f6f0ce419a81991f6d3efe17d83351f730f641ed807a9f6f0adc03d4fb19d76145c0d6856509d22ff27d5c56509d211d2594c64316513ea639287290d0a0ef46114fa78dd20e9c1d6819d055201ea573cae7175215942b586b50dba14842918fc49f030c5c7bcc615105d3dde26c819d00f53a1e2928e869ddb20b42c08f7309ce06ac05981790f021c0c54387bd0eb634a40aa82f3105d2a6637d88e111d232d4416888f08aa114c7b98ebd0bda06ac54c4def8b1216040d5817d1bdd3b863de81549db71cf439c83e110313b4e49383ef0e793b1668687f91f22187a11ac2350c6931763448c5c839f1d24762841b039e01ea762c7491d470b7c20c4e8387720f2440bc3ff102e308a73cce6d0bda17bc27d81811559385e016802b0c45385630a8f909c1f03e4080816e9bb314a47db8bf89b9b039c6e58bb7187923064c580190036005c46045038a0616ec2f64dcb838e36ce2df85ee9afb1bbc6bdc6e70689355e0cc81029a3b0ce406589469a2b0b24556497b884a25ea64cc5150ac9003e0078fa6990f003c7d44c6d801e3eaa5fbc00f1ef12fae0078d7a97cf003c70b434b801e0d2a5e2c00f1c292dee0078be696a7003c7414b45801e383a56cc00f1b992af60078dd88123003c0484ab5801e36ca559c00f1b95023e007808e8087003c021497f801e25fa049c00f012501160078044808f003c0234973801e25ca557c00f16f52a9e0078d1c9537003c64c4a97801e35f24a3c00f1a29250e0078bf69033003c40c493f801e2d4a49dc00f168924de0078bea9267003c55a407b801e01ea495c00f155d249e0078a969247003c559491b833a06441d449178dd21bbc2af876d0205244e26b845a921b116c2af42d585520b5243fc87f00461ba43768266920b063c0b6487f801e21e45a98ff511b5099e00782668e3f1364350464988a632d2309c19703a9161e1a783428667003c3478023008a011c35588b50637181c37b863c84cf1aac4b988b483a30cdc19d8385043906ce0078043008a2baa04dc00f008a010c1b4834280e311542268a9a80df174c294873f1aae157a02dc10d0acd013e1068207153900d628b8543041e00c4226832506521b7c1788fe70c3a1d6c150877e80670dc46c9403184120bbc192402f86e20d0a012cbc50a8500560728b328027191438f4011928e2ba2007c90d120a005400980250022016c0e8802f12260dec1b6837706e6235446688911246083c38288e111be2df44168ba9001e24ec2fd8feb0cea19e446c803111ba403c43f8de70a3e194c0d685890b0205f44a8403196fa187c48b8e9f01ce2b64417400f8022005400981d1005e244c1b688cd06ee2244107837312460dec46a805b0e0a23845c18c25110a2d3c5be8035126e003c038806f006200cc3378d8700e6026c0b4804f074e237480783f680e7181c29d404f805e244c00a80110026016c0e8837312460dec46a837711221c144708b8316562df41b68ee1119900ce107890d120a0054009802500222a4430e862311b21b7c2ff85fd201e3994190832512560f0422a8aa68063004400a801303a200bc489836d119a0ddc448820f06e6248c1bd88d500b61c144708b83184a221401a89370c0e239c5ae8b4f0dee003c037807300620e9c0b78097022a12b41a6822504960b2c49f86650cde1a3c54888d880630ebc00a801300220744017891306f623541b688cd06ee) (ReplayFast.packedGroup 6 0x2eb2037c06d0ebe01ba12ec34d04ba0d1a331c6fb0aeb2b4c30f406f8112022c046806f1c2629dc4dd86eb028226fc0d185570abe15d430389af0df6237c5d48f7480df05044df81a30dd6157c2ab85750c1e183443c80f3131629dc4dd808d0116022407c8ea706b61bec4708b83018e1bb42d1865d0cc601bc17683ad132d05060a089930c4a22f24c9c9ab135e29dc4dd81410b4e31da3f0c16b075505063f086eb00da2bbc4d585bd0282035c53b89bb132615045e6cb2b17b1264e53b89bb0282320c4d585bd0a6a2f5c47b86eb0116022404685190e4a384c33a859f136635dc6a841418fc226ac53b89bb0dda1bac2fb855b134616f40a0898b179a0d3c1ad8993066e0ce41d782030e5235dc47b89b31a1a30c633a861c979b1f844d586eb0ab6268c2de8a771376145c37f88e1165614fc61889a2828302a43f086eb0ab6268c053814702820d3c084811315b626bc53b89bb0a2e321480847e1811602240468cff0c1e183443c80af0fc20d3c5e68ea71a063e044d14fbb8d121c927c0ca7713761bec4708b2b17062d3c6b28fbb01ce145c4a5809d12163e040388d4e9f032df42fb861b1f02187a7ddc517129602744858031187a150c2e385c51f75340e046808b011233fc3078d0314ee26ec30389af0df6237c5d4860d10f2320c375855f018e2fe47ba8e12a03b16dc3924f758a3e4062681c06d0ebd2f3653b89bb19fe1bec4708b2b0c1a183c43c86eb00da340c5e68d778c1a183c43c8a7713761bec4708b2b1a061f845a78c830e421bb437580ad0156022c044806b00d202344d18f75043a0cec1d790311c2616746bb865d07e6104439386d70cfe26da7baca7713761bec4708b2b1a062d3c64187210dda022c044806b00d202341be8d4f04060cec1d783f31aee40c47094d778dd62b1a6a7ca7713761bec4708b7d0bee353a3f0ca7713761bec4708b2b16fa183430788790dda1bac2fb87e11a060ce4101861f088a157c4d18d4f95ca267a681cc830dd6022c044808d01ae031c07c859f134640bc70947e194ee26ec30389af0df6239c56688e117062df4475860d0c1e21e405786510dda1bac37285f701160224035808d1d4e088468186890d16353c4c7824106b2259c107861f088a1f840f6844d1346157c062834883db242c04e877f129607b4113c2270eb51f865c18b4f079635dc19441ed92960274485877f18461d6c3f082ef04f207b26a7c9af0bee02ac0538265044a1ecc4cf4d0394ee26ec30389af0df6239c56688e1169e2df4306860f10f202bc64186eb0bee252c05580a7013a022c044890b011a1c94632861b198e084410484450982263c13282250c5610945528c230b8e16e44d18e130abe031c2cf4cff94ee26ec2fb89b3048e19d46324cfb8dda1b941b88346996f194c2c04c4f90ae1422617c67f180530162d9872494ef29dc1d186ed0dca01b467b89b7189e30142ba860f0c1a21e40628c2f19f61c541a34c2f811a022c0448c4f00da0e8c53b8c050aea183c306887901f23a9c0638c2f135e267c237875f0dd6197465b85a3112a384c5d48d6899f702b405586d4989f268c4cf86a319ee26dc6278a770e1e17dc05680ab0dae19bc34789bf0f7226aa627cc2f135e33dc4db86a30a2e02b405586d50cde1a3c5ff8c4f137d32de4d7860f0c1a21e41d186ed0dd61b942fb866f0c36331c229898f1346157c0628c5f86f20d1a617c6070d4530163758bcd8ebe157a53bc3a30dd601b453b8aef93461d7c2ab4a7794ee33dc4db8743137e26ac4cf85bd15de2ae44d74aef815a02ac035806d0c0e18fc6174abf82d6168a53bca7719ee26da53bc9ab07461bac2fb80ad015601b44cf875f0aae268c55f89bf0f7219bc36b47b98b7a30123afc43b08b5158e21d89128ab3118c5a6430f860236bc378852d10f1048665b875f0ac6148429186e10dba145453b89af179a1bec46f88bd11c22df44cf8b2b11ce2d745ea8ba90242268c0d68b8301160224046830f1d4e2bbc27186af090e26dc22286410ab2263c06b87b895df252c04e890b150e1c0c3ab87a504123cfc30f835b088a00c406b85588ebf29dc4d786fb11be23843af899f196e2ea40d68b831296027404580891216023481385650e06118c23386f7061e18f475382371f0e263c3ad8359041e02c41788324861f29dc4d786fb11be23844cf8cb71656239c5ae8bd5175204844d188e916ee042437b82f9069a0d1c59f8225046e0d3c1b6899b131e262c187804904a2035c20581328243042405480a70a2e114c813853f0a86340c06b8187132605044c58121021a047c24784bd05f21bdc4a5809d12160d3459f8a87044a08dc4cd8aab1ed2263a3afccb70212267c53b89af12960274485806d0bee1bac3048adb117a116c05785570df6268c47088df0a2e114c5be8b2b175215944178d030c3e119c0f08aef05ef1d7c17b4bcd996e04244cf8a77135e02b4055806d18be1bfc4708b7d179a17dc37586070c1226cc45e845b0aae1aa44d189b719fe30625e6c99f14ee26bc65b810918be1bfc46f8ba911ce2f545ae88e11656023445e8d4f134633ec23c852b1799353e084894b0152029c04e890b0a2e114c2b2853f0a86118c23380d7030e3cb40a0898b023e123c37b84bd0c72089411b898f009e093a681c0a9014e145c2a180d701ca))) (q (q (ReplayFast.packedGroup 6 0x234045808900de3a9c4d5809d121635947754141811a022c044806f1d4e091c46f8ba9133e33ac32a8535023605041d146559752252c04e890b0dc20bc41778b1118fe159a1d1c24711be2ea44708b83011a022c044806f1d4e04844cd80ab015219541d1898f041e33741904655811a022c0448ea7129601ac485820304420c8419281db030a19521d1c069137602ac053875504ca26bc1128ff4828304841b9899a80df01a44dd8bd90242266c1d189a3028226fc4d5806f129602740458089121602345a786a30b5a17042e18e130a520da434f82f9132e1bc437b89af0d6a37b472146a3969e04844cd8141137e1ca41d783690242266c05580a9082d0e8e090899b07460da434f43a3828226fc4d585bd132e26ac4a5809d1216091c47088e9169e223c7878eb8848f01a463441418242266c05580a919e502b61bf82f91f6501b60d18c5080d302b44d183a30242266c035806900da091c37986a30f7226cc43c87450e922aec4db86a50282040a4d9c5610ab614ac22d41418d5226cc046808b01123a9c379838d0e3a190c0308141132d2aee03683a3015a268c35187b919de02244a9c11916c11a8e05689a31356091c379899f0242266c037808b011202344a987450e921c3c4df89b71a023f242d686a31c2618cc2948c8308f1254e0908b091335091e090899b135e091c58448798eda2e1c08147b9803e14b44a9478b803e040a123c12113361d247ff40ad935602b44d78247137e34042de872511ee343442f899f08a61dae6b3853e848f02b44d7812113361d143c4878b015602a41ba842107ae412a056c5f90242266c4d580ad01561aac61489b7137e1d2436b866f0f72267a090c1210dea26ac03780ad0156091c4c5899f0ed6263c43c87cf134626dc55d89af0c7e32fc31986d5137e118c33787669577252c04e890b1b691dae4cf8121015a02ac053876b06f226bc35585f908de26dc3228abb0daa09ac101866f044a2d5430e48798242267c4d58247131607241d1894b013a242c4c7905106ba01243e789b718f226bc358846f13662b9c3d5883f07f204cc245899701ae111443c855e98f31bd41d1806f015a02ac044808d0c7e1b643198479086a007c29581190aae1c4c1a347cf80920d740e482cb0a0a17cc445888d0fb2210c67a82531cba18645ed42478242091c4d7876b20a21bd41bd8c85136e1aa44d98e991346145c4c782cb00de1bc44cf87cf18e626ac09086f506f6091c4d78c85136e14143b590510d5226cc74c89a3131e0b2c357894b013a242c4368bbd19ea222c5ed85f31b96140c3418fe08f9f268c2298517129602a4053808b0112242c0468ea718f20d44107813f1666042406f8ebb10d221b45be8b5d0c3e092c2ff8d290f9e08aa74cc6f500de33bc6fd8ecd132d32164d5806f015a02ac31f8cbf0daa18cc4df866f08c61d9c4d188278ade3c5a3b3c5170b7a209c2b2424782420dec4d586f50d5630a44db89bf048e268c2de8766848f02a4053808b011202342b78cef0e3a051c0a28ea7133e191406b8109078611bc4c7856b06a2083c4348b83065104864dd81211d3226ac4dd8247135e1bec474888f0d6a1aac46f8ba920d232142f983fb1296027438187650f4a216481c8f3e990b26ac4a5809d190941a637d88e9111e237c5d489ab129602746fc8c858392070438187a5190a3cfa833c4551969411614d82a1081917d626284bf0be915c61b68334848f26ec37d88e9111e237c5d48121048e26dc357899f136e26ac37b806f1296027428285790be6046c0e087030f4a3cfc23186330c7a08dc32742479376048420090450c8241444cf85710af2046c37b806f07f2265c1238ecd90f21bc2123c3fb024226ac37d88e9111e237c5d488e116fa252c04e890b1366091c2fd86b30cc6187438186790f4a269c79f81c71d9941164dd80ad01561b54822866f1366091c6355065843a0cd2831c223040130761a98c1ca0c30be47c24d018cfe26dc31f8d00a0bf19d42fd8c3f0c3a41761d782030669416e2d68898a0af07bc10e505386be1bf2828c30105f2412e6fd8996a0931a0c6114c298d5626dc3a18c2899070e8c2558c830b39411e136826b03de0882822c0ad01561b6436a868f0e9940fe347873890f3023403685290a5a14ac2568adf10f140de4a5809d164140b600e816ca0532ea4810c1ad0acd209e4138868a033145c65a5011878e3e6e2e38728889f1714227853e9bff0d1c6ff83429f0312448234db59b6a3dd62378ae7107d3b2629786f09aef2a447cd88f69aa30dc46974ac78a622b1a5b2c04906ba2d926a7cc0919ef2e948174aef87661c9a56dc4ab0b3929de145866c885f145c5d485650ace252c04e890b0bf210bc35781ad150e34a40858ec8861f0b2c206414180de1aac33389af05121bdc187406f80de268c4cf845314ee26ec57789af0c0e26cc0a089bf034617dc4a5809d121626ac67b89b715b61c1447088e916fa223c622861b0cde19e439c87471336372c681cc23192b0fec80b4adb9a062bbc4d78adb14ee26ec6a7899b192a0d84089898a9a9f33dc4db8141137e0d3c05580a90e8e107a681caef135e181c123806f1a9e268a67fc67118c92ed619c80c5128d0a4e1ad829301ca2ed263bc1bf0bdd2bbe53b89bb00de268c28b86fb11be2ea480c49938e8e) (ReplayFast.packedGroup 6 0x6c442504b80c2175c2ec8c6d17d541060308ed30e7140e603087451789408e379902280270e2c3a48012895b13c421e84aca06f0084253828ca04b1bcc32186349fff025404c84791feb007c08c4a998b5214643558a989ccb06d47324feb8bf23062243c453090d3f860b183aa9fab03dc06a4f318bf62a0236cc6d90da613e43378eb689d713ac7984fc18a2e304a088c111011d3ec66fd89f29f5b1aac5014f8f854a0b8a7c1c23317dd3c7611f86349dcf1ac45004bfd905216042738bfc9d9b0dd41a24dbd8bf636f2759c4cb095d3a6628b8e839d2e1c9273ec20f13b939d603a85e29cd719fc50b4e65819a05b265cc45319712fde030801717ed388e2fc861a83c7078c52085b314992a7e28d8209153d38665fd85a50b3a064426a85e2983707247ea8c1a9c0f08cc1a24dd783320fda6dfc379075a07dc1204db58a2e11bc22985051bae30526b3c0610032006c00b88d89a5b19bc3328db89a0328d40368a64935701844d54cff83c61c92642c3c3190933ce1858c8299df0d5c7734cdd8ca236fa620c679188118ee030818d00f518de31d8636997f147c7034507814a141a642c3cb1d05320e1218dfa809f00ac0274071805601c263fc03f1f5931e61858dfa98d300f473a4c3586023e3a617c3591fd530a60508e1897eb10ec6964bb5926a39f25c3c3511cc908ee305823a96ab183c7e041eb852a07aa16ac2bf1cd507f60fe82d496a7181c7c14b0980c2006400b801b11692aee0308019002e006c46d49bf819a41024ddc061002e006c00c8972936f27bc11b8a66935f03cc06a49ab80322d4a4d1cebb1495267e1eb873c93370ebc06b8336932f21cc543498f860e1bc24c5c1c11869252e7878e429217069c73c48bd8b5a17b243ccb2b16dd205e024835d04a5204623c86388f73007408147b385f22ed41a3478586de0cd23aac5bd19ad1d4e1dc88108d471bd4378469f81fe19561c1833889070dac19a442f81fe15e2214c3b90e4d0e8e1be8334848f15bc1c7880e83db0a7414c824a83bb10f46e2414183e20872090c3dd0e7d02ae06b833c814f0a24333409d96562df43b5408d845e0d12045cb7d17063e4a044c2cf081901be00e81f903de251a036c4530b7a30ba035c5ff03ba1872034c5fb19fd018612388e716ba23845c1808d011602240378ea700d226ec090809d121605044c5835b00d6263c10780610dba1b847f5866306420c9465682a1098610a41d780e100ce1e0c03688370fde26fc22b867f05a23742030c08d011602240378ea700d6263c10789ab048e23845a78b7d129602744858061137e35cc6b290151f0e1dfc05382f10eb641344cf40a79216027403489bb011a022c044806f1d4e26ac0a0898b06b6091c4708b4f00c226fc6b28d7316fa01ac4c790150efe3e1c1078b8312960c9441780db2049018605388bd00d226ec046808b011201bc753806b00c2265c4c7820f0282262c1ad824711c22e0c5be812113360f5c0558325195a035c4d1873f1d66068e2bc8560815704844cd806913760234045808900de3a9c0358061132e0f5c4c7814113160d6c36f806d1fd502a62df8c22814f0234045808900de3a9c0358061132e263c12388e116fa04844cd8cc70cde029c4df81a307ae1cfa053c0a7048e23845be808d011602240378ea700d6263c663820f1632130c2fc8141131626ac474888f169e252c04e890b1ae635943558f87105e308c03382f1154a216482686b51c4614240df85f2814f091c4708b7d011a022c044806f1d4e01ac4c78cc7041e01a44dd8b19098605044c5835b0bf201845c188eb0dc210a41908325075e0a8407080db03da01b433a89be80d7091c4708b4f011a022c044806f1d4e26ac090899b1296027448583a307fa029c03580a91e3a26fa054c371015602a4355841f0e8e26da035c9af0242266c03489bb048e0e8c05383fd011a022c044806f1d4e0bb40a0898b06b623845c18b7d12960274035890b06e21d541018221133e0c9482681db01b62a22053c0ab014e1ad44d786af17ea19044db43a3811a022c044806f1d4e26ac12388e9111e23845a78121013a242c4cb842f137e35cc6b283a3010a3af42e08816874701a44dd808d011602240378ea7135605044c5835b048e23845a7842f137e35946b9824311d2223c5bb88e7159a2e0c090899b12960274485869f0caa1a240338783155621643e9837106020e8c69783af135e385454381bf0be6142430284850906198c3158209045119561ad86548d3f01a44dd808d011602240378ea706b626fc090899b0cfe19566c183af074510be090899b07ae0e8e05580a903e70dc420b41418282268c12388df17520234045808900de3a9c09085171d762c440f981ad05da40da0f9c517048e237c5d488e116560234045808900de3a9c4a5809d105e17e42fd842f1f61050612388df1752239c566808d011602240378ea700d226ec05580a700d6267c675865502820d3c1ac898f03e60e8c0ed85ff04421d5413289af044a1eca0f9cba900d6148c7968f25182a1e144d781090dee08dc3aa834903e608821d1c06913760234045808900de3a9c0a08359069e26ac12388df1752267c675811b11ce2f54090899b1296242c55287570ee6012c7aa83a3137e252c05580a9013a0a8c3a984168747091c4708b4f16e6)) (q (ReplayFast.packedGroup 6 0x2f5473486630c3600ac14f911919ba25e450a8a6314b61ad46838e42a3733a0422d84d50b3946de7188a1aa36b28541fc8a26a367083c50345118ba614428b2cac311ce459437d8a18a363083c88851af8e52226468851ad8a5e46ae21d86a386021a8a8d4c52f0876469a72eca371cba274a8d3c30119314696141866aa3271bb43079192a3030bec8c051a3945e29046558a46a343145c525519f86760cd41b68104a33b066c0ce833aa3370dac5e8513385f244ca8ccca0d18f227e25a4cb4916dd465e1b68bd0a2e70be48b9519587720ecc4fa519381aa023a8c8d0b5066d300e6fd8a15143619d4601518f846e18f2635c67518d5463626a845aa317006c00c801711a619d48c4cbdd1b75461e2fb863d192d461626a8460a3070b7c8a94c03992e300a8c0cfb9067545d656391750b3945fe00b84f3157f14c455f4dc9946e27ac5318dc913a545f628984f6a2f744f45095179a16a0cea6e4c46f1b913cde79b8910961b2c3448e51778e9a1b5c3235175987610dc0494e7d9cfa27ca5bfcb7f1cb93b9e77389fea2e70da44ad51718cea360a8b7c749101145b6294916b9d0216728b4cdfb0bf628528b3c43508f1459647388f90df62bbc5154ff39bf6285450d8a1913ba27cc33a8ff2a2c7457c36b870f0e9945861c18336a2bf133c287515d802e008a8adcad319b9456638386f0a2af0be45f151558a5e14c404951538e8e1b5a8a8c9050e7d44e60639138a29f033408c9139028d45366dc8726a297299c8a4c6ab14e1451e03b807907e5451636b84cf08b544fe6dc913ea287343461851418d5229ca89fca6f0ce229ca641c9ef1906286289ec6ab142d44ee18191330202086403d5139831a05b289bcdfb1435009601286fa820f050c0a28193020d44d628b8a46a26742d4898c369066944be28b8a0ca25b0dfc7d9512b9bc21c12894c6fb14cd3d267a48a6ca24f0b8c3a686d6a0e342e48385125870a42927a3cf47223d448e1c28334a243182c56e511f94ca44763588a6aa23729942378a38a23329bc88bc6b114d1445653589ed14e23fcc50151138e7e1ce41eb8750a22317ec331510f94e644363548a6ea2172bb44f1510995221c9450f91078b7a288a882c3e100f5099e13386ab0d522d4c45a5103897a1722880c07b09462aca87fc2fb0cce1a4454b8fe19f723f8287ec1b5075943ee1078351049d2b6e2978adaa1f319fc6324a9f95ca3c042a38a9f0a7d43de49983e90bb22db40b490f5883210741b981d4a1e70fb434d873aa06b0bec81a50f18a52376461d85a29edf3dbc2af50bf80f642d485f50ef85ea1f227cec6ed067138b67ce8bda829f053c71650ed82260e42875c305060621fa874c1691611439e1b98342a1cb1fbc04450e383920f0c5498088a1c3157c09a85569deb24ec3a041c383863bd23e6c7cd0efd437e1d78b1aa1bb12ac33250db85f20dac69750d985f20dac85d4c518b4e314281dc48b2076123a86bc2f906d6381a86ac60b0c12010a869c947020a434603a821c96f30d8c024870516f204ba867c36300922bd2866c2ad05c9432e2768478a193287c5068a430066278a67ec5a319fa1672863c5171541246e26c87451236107420c8197071a01ec15588a10751246e26c82b100f6064448d83a705760c1c172868f051943161c5841908360b6c0cb807aa18719a433281ff051543061b98b6898fb145c63e86faa17f03ec19b50bd87ba048419b80fb103142ee11b86f7069142e62de90b90e52100c37f88e9111e332a85cc5bd11ee23ec5b9888f216f1bfc20485eea16b0f941f1807aa16342c42cf50b38a522fe4858c59d02c642be251807aa15b14bc29888b4971f192c5c750ab87be35e2850c943214242a639d87390bb631b272dc5a908a6396c2f6471f87ce1ba419a873b175a0ad438f50a78e8a2f9a852c2170669428e39e873921431a646364b5b929e17e45ad4f6791c22d3c35783fd1dca3d9c3c38fa8a13f1bbc10c83ed067542761ea83d300f5426e39f909987c2425e1ef807aa12b0f7c553509380f60f7c848c27f07493f7e52f85a914a901860308fde839f01840e74f7780c23dda7d3c0611f4d3ede0308fb69f7f01847df4ed380c23b4a76dc0611db5003e030800e990f01846434c6d80c231b25f5c06117d52f9e0308be6869701841a54c7180c231c25e2c06117892dee0308b7a968b01845a24ad980c22b6255ec06115792ace0308ab28033018400c401780c2005a00dc06100352a9e0308aa69537018454d4a9780c22a5a558c0611561250e03089429033018440c493f80c224fa49dc061127524de030893692670184499405180c2014203dc06100f524ae030892a924f0184493492380c2248a847c2a11fc9423628b8a80a117084457182a1064142260238636a10f1a3c334508580c217542e8807aa10703fc0ca81971f661bbc2ad4c318bf630c2840c60b0c12235283fc06118da1cec15a833a9c4b018400d8e24a0fb1d5c55582ef170d41ee37584d709b2157a7dcc0611f7141e61599077833a0fca83ac2b7056a0cf2839c0fb06fe36a2838c6fb11d2223c4708b4f0a2e16f46b985ef194a3af40d38c28a0df16f444c506d8c12182c4484e8980c2249c33344fb80c2006c744446d88da13ec246506b860a0074575836f018a256a834c5d10b4541460308019002e) (ReplayFast.packedGroup 6 0x492e068822d2396492c22d84c9193f327c2d1459b96aa166c6994cf98dda166c67c524b845a49260688d31247b116c03b807909922afc022804322021b9491dc6ed069934c61838d30a3df48dc26492370b3634cc91c83ad05060a1c03d819914f247bc8bf5239873a199a133c6650b360e9c3748266a46f168c1d0866a9a670c1c69951ef8372035273bd1cb1cee1672116d2370d72263c8f791cb01a2096c22292391d52168c232923d0e4248ec121845b00a612c439f893f190e0ebc1d086cd045a0064923c4dd1e92325c37d88e111ce23ac5be8bd50ede39a4331861b053e265e77392450d6225e4513868d07f6265a922c97514b228941aa83fb0f0e2ed43f581c7011108b611682c0a48727a4920c6b113d548f64c791ef03b6111488c8f490df648f4908cc970df6238447388e916fa2f544478e690c36198c66e868b0e4600ac4bc8a372422296a91fd1190df648f647088e711be2dcc5a78bd517521c9c73486750d1625e45318939146e296c6918ceb182a3bac05e8aa4a477263c3265239a39646e291bc98f0c8d48d65368c5714e948ce60a86dd0c5548c62ce859f0992058c03d51ef931e472c06891751d52470655f88b50d62234a113c2270efd161e02180450b0d46ce0b483ac931f472c4c780d12363181c8d342678612099c011498fa39603448d88e8104b6190455f898f088a22428d8d1cb01a2014c878816b245e263e37b860b131d462e27a863ca2ef09fc100515b8dd20c1c4b9489191aa233444891b111a5449e8d989f09eeb48645234d3385120eb212dc0d105f6014c12d84d50aaa42147dc8d332301096e029852901a20bec12d8f750aa61c543858e8123720ce43788abf03ea2ad27bac25b00a614a4807855b1d0203e49164dc9936225e451b8a631272274c4f58f751b91096e06880530a520bec12d85531d02116c8dc8abf00f2133c89380432381449e294846502420bec2bc85e90132420489382170ca9449e893864ea1030bec1e8912c993f0e8433442618cea289a12dc0d10242014c29484450ab603e412d8e8108ca09843208c9f234e182c840809111b2024c8c5426184b6436c327425b80a614a42ad80f902020344090844522b613242ce8ab501a2014c29484450242403c2ad810101f2456c264906911421934267864705f6085c8f7825b0f220cd4130917684b719341e8832f22ee096c1a1515b85f63ee403d83a504fe0a0c46a88d911a6456c37d522f998a234a915c6b114dd47462de8a4498af315c66e40d181a2014c8e886f30c7e190c740845b09aa48ac91287151d0201dc26a8cc300f20d1431682d50cce4832915ce8108b601dc26a8cc300f2190c379922f0aa61c54915522f8a52156c07c900f245b47bc5b04db7813236da915c33920ae3e128e8c0d100a63a0422d807700f2135429492250e1616742d184651b8217a400e91d101a548a61458668a44b14a48e7855a8e1b1ba4386922505660cda913c23f06894896374870d0671488e29491cf21e230ec910c097227147be8f78118a43f27a4512894f13fd487617c836f17a21bc40fa895aa437458c521521994e616f452e5163a2c629a290bc37b068d485619d8335070e0412661c6ef0b461194661521394320fe451552119e2a39e2605cc0b0e514656394919513e6302450451e3a32a478c4f9520f822a2fda906d1fb0d5247e2875c6f721d61bc2905c3f91d954826505920787f22872901c5a1240605b2894d20722521bec3588a6ca40f238459592050d6229a45218fcb14b148165378a5b1f9629128ffd1ff2369480e298859ca40326ac5fb8342a3ff1ac48e451fda16a0e8a8fdca1718f2280a8fcca1518f228028fbc0cd008547d66fd8a10a3e728543588a12a3e3286c50885bd141947be0dc81b50b4147b60c58cc2a3d7238c130841ca3d312a43324ecb9d9628a28f3cabb07f24142241c2f90905479637786e7069a26ac11c8044861f289418789e8a3c70f0c5044b0b961624624bfc37112fd2d5e0c78b56a3c3305450942398dde1b9c11c834ca3bf290c60a8a2e82c301d40b08091051547760728024a3b7387c4d451d9883210741c488a0a3af198c30d86830f9b1f3410949bb804a061c65a423b937608ec4b9425d8de2097430791bd818a010a8b1c5bd14b103468b180d1237a191a8e8c669237f026414551bd8c0e3a043325163a39603448c6805322da43c40db845b0c8e01dc7328cc3237d33ee10d833497f710a44fe4511a2da43c48e1855a81a346f467d851101a21bac294903f17f636c267dd1cb231a458c8de91d108b601dc26491b90b4637040668cfb0cc947561dc839aa2c746348b151d38c1e0a043355163a37a474422d807700f2132402991b90b46473c6e0801d0cd20a2c2ad809905ae458a8e6c15d02ce473403d50ed869a0d148768042a3a3327c8de51cf8b3a470c2d14c9f9d02327c32651cd9d7e023a8ded1bd239714a402951c99426471e1fc8a24a38b0d1c1a2804304722fda8e1c1b7227146f68de851101a345ac740845b00a6168c03b873f127e37047328d17018e03448e0d1bf0c9a0dac8cd8259068546fe37b86f10c5a0d3288bc8e116fa337488b51bda3721114740845b00a601dc25890691b82399406891bd0c8246ea8dec64d0dee0d343168da31fe546ee7a48c970df623844738b7316fa)))) (q (q (q (ReplayFast.packedGroup 6 0x123425d850aa4230ebc7b643d387a60aac1d25205a13a2e9a8fed08517f147be8f58a3c9abf357c60451eb945e16f4519517fa2fe2b1a8e8c46f14791f8618487e0a39742142af519f82d62b1c7cf83a70b4a42140ce84cb0bc542fe1bf90be9c4b005c7124e3d879238f22cdcba90d62166a8c6c3c90e51242e2d390850e5217bc148890a885f155c217855ea30b3e7c84251758f0e1fac168515185664212894c4a5003539d603c8e74a12f46748cf4ff396222ed253fc2b307ed062e0b58a9481a30e044ad40ad8a2203440c584d508c217542948e81015a16948948e6508b629fc31f864322e9303647b8d0d22d5238e297801b02d21692068c18b01a2174c8c240d18a2202b40c5912901a229fc26a852f086e16940c8801f02da06bc2d38445181a19047f99097216a238a894d1290a5214440c584d50ebe469a288c511225346140c54dcf94560f0c5024db18dde164c7cf4d0f948214145174c0394023024513470da032290a288c5110e1a034421b843b0cca3d1a386c18b0a223d1c842870d05062a8a288c511015a062c26a86450ebe3a042e985d50a52169c22285a51b9e1a8c7328b6118052dee8c082fb054e343a288c5110c8d1c36842870d0dda183c7cf816b14f11c368d282830b2a3e7c91c83a88a23062c2e9855509aa169c22285110e1a29fc64b91191e921bec4708b4f235e1c9433a8663144e080c60491811dcd14460c585d3210a14a405685a7088a1c3421b843b0b4a193428882df154636c415491d88e1b46340c5458b855219aa2a7d09d07510a3e5058a11141a337c50941ff8e8a2dea056c18b09aa11840c5828f015a162c2aa908503fe1c3437986430a9e46ac90e920c8a9f062c2a79084a22f107438884168e1b062c842828f0a9e3d1a0ffc18b0b1e07fa2a7c18b0b1a29fc334828301a107fe0ff80d0851f062c05684d508c2174c84285550a9e116c01086450ebe18fc2c584451b6e373c351828f222e1c3468591fea22f47fc10f8dfb05be0ae489b83af22a1373e0c584d508bf29fc22d422d98de2842056c18b09aa118422f818b0b4e174c606845f0316174c89485d509aa08b488b86411fe642d447180ad1b9d303689f910f181a0a12894c18b0b1e42141808f9e8a2344647a492111815117e53f818b01a2135422f858f210a07fe0ff8f9f06122ad20ffc30704fe0eb20c5c1ff003e14bc21b843b031644a4288859ca2eb2d8490651458ade403a894c73f0e72168c2329159073e2412288d129228a07fc21b843b0cca062c28891750042007c222910f227e1184906807700f20be410e919f075e1c9c47b8d0d10be36ec90251c18dea4182288c4370a5e007c28851bb843647f2288c5a308ca473c2888dc1120a1c5403a91751b5248328d6c2fb0de146a68e88a5aa2d745ac6dd8a00a2eb190c7a3516b9b7638ac4f55165874a0aec20c515f85b210728a2c18b03fe007c29784370876199489491450c7e47fa8a2c749228a118403b8dc10b45454662b8a14a28b489438a85a316ae3702894c1ff235a062e0c581ff086e096e297859c831707fc21b852f003e096c0c585a308ca454288bc445212f46dc8da85fb0cea459430d422d888a3d248dd91190df648444708b4f0e521314393418b83fe10dc29785a304b610ec3328465045a062c222910f227e0a1437d88e116fa2d3c3938dbb1a21062e00f8dc103162414327874b23d508b60ff825b0a5e10dc232843b0cca168c00f89051b82062c471807523fe19043a6822d013217a278fc6f71e3d238e47190970c820da47f950978c9a07ce17081f284b707fc21d852f04b6469c323425b83fe10ec133825aa12327e410789e29d6b1cfc22c909684b71ae40ff84370a5e096c09087210876199423284451d6a12c4326824321220ebc1eb92470bd1166e2cd8a36a1231cfc12d4eb583fe10dc29785a302c6096c84b873e84b707fc21d852f234e096a687cfb907490a1675a8a6c84b7191c0ff84370876199429785a304b646a4142498f8d6e2294775428582c6111468783af246a0a147dc8459131e315c88c4e7784660b02687c2851e920bec1d284451a1e11644c791170df5343e17d807b054e1d348fe864c931f28dc80d859b948a298c207c51718290a1664b84451e921bec88c88e124222df491f861f04123b9a116c01b05c608b212dc25b235207fa133c52f234d096e0ff84370a5e168c232843b0cca058c32682670036457c12d4267888a44a4116845905ba01ea12dc2d70dad08b627786d683ff472c8dc81ff04ce08b48e580d11d522afc2d1839f04b61ce43a18ab522423d1a12dc0d1239608b40ff82671d52168c1cf828522423d1c13380d104b6472c11681ff050a3aa42d1839f02c6116c03c83f70e92451420786a30dca07ec1a242859d52166c68741ff84ce08b48e580d103fe45d49188307212107fe7548465131e343c1838d49074a0a140ff801909ea3bf47a34d0f9d522afc917498f9d52166c18383a503fe1a8a2cdc63f2381099e8e5916b01a2166c133898f01a2166c8e58e81157e48dc3038a78993f2ea4919498fa4920344698822d23963a0455f85a314f21bcc3038d0f0cd5099e91e80d0845b08b44c791cb01a239dc925826723de33e464f4267931e492c068822d1cee166c1338cf9157e29e2133c22d2496034473b859b04cd) (ReplayFast.packedGroup 6 0x128c83484db0cd20e8436591d8973b42143498b9c92d349748ed852913fa233448584ab1f464a624a5c18b0a52193494190850a2210ba459c0a5013e11bc24645118a223a047d18a96850328f41408a0b146a26744b2892517ae222c47b8ded0d6a28cc787894b0b823ae2140c64d147a28d40c586b9050227dc51986fb11c22d3c8098d651ae624944ce8a3312ca1ad437d8b9124ad1e5e18083a3a13a43a2140c529250642149398691015a10ba0c5c6510af60a044a089811372299c51d8a7514921ad40c58a05074621a46078a488747114c2fc8b7d169e2b949278d651f360824611877f10963a4c24d882f05e21d6c2348796831729d45248a3b03160e8c52485f914321ad45be8b4f249e37b44dc89811282252c52f418b94ea28ec0c583a390d2103a0c5ca3b0bf21ad42298b7d169e2b94927861b053e19bc4dc89811282494c93e818b14550a06328864d04861ae41d192551166194492a85f912d225144c28a3d14962f7450d8a07112e0a7c17686fb04124a1c47084c5105e0a0434649698ca249bc35a8db312d226844948a0d13f21bec734c2ed077223845a78b831016404c6708ded0546390c3f1818702fa3cf41934db38bf21ad422988970df600ac47088e711be2df45958b4f20262f545668c191cd249743458db324be27ca937c92512ca26745058a2f13ee1bec4708b4f202637b47cd926aa4ab26b449a8a35148629a44ff86fb11c2239c5be8b2b169e2f546b28f9b1ab2308c45286b7090f13a427184869ab3317436e844e9167194412186b90bf235644a28985137a28f45258bdd140e114c44b821104124a1c262868d116622e4749929a9ab317e435c86fb11c2239c46f88e916e62df45a79013159a223c5d1925d0d6a476c9378d5910ce29044fc8a1f1a0e359482c4d598d6a404c5a78b2b16fa17e4229889718320a7c6ac8db324aa27f2937d26f145d49e61e1835518120fec2e490e5810e060c8724db39f3608246118e930f921c3618b85428747194435c83a30e1a26144de8a69147a292c5ee8a1b0bf21ad444b86fb053e23a444782a310e62984748868c8e1b0e8c38689ad12ea24d451a8a4314261bec47088e9169e223c6f683fd22c6296473c87288e1b0e8c18585f90e1a1ad437d88e111ce23a45b98b7d169e404c566888f174649748ed8db314822834933cded129536ce8098b4f16fa17e460c868b1ab24954933470d8bf20e8c1858a0b145e26744b289250df628cc47088e916e60fe493c8b4f111e49521d1c3a3147a292c37d88e9111e2f7453485f9112e0a7c4de8985128a194435c86b514c23a4434688b311721e1c3c181a71b650e8e1d18a351486114c8b1870c874719342fc92a50d6a1bec47088e711d22dcc5be8b4f2026223c56691db174649741d188671482287c683812d20b10e8e2fc86b505f60c2c44b86fb040600ac47088e711d22dcc5be8b4f20262b344478c1924ba1a2c6ac925514460f441d152a58df628bc4ce89650bf21ae447088e916fa223c35a926fa3de49bc51952a398822a0c6b24a9f88a62df45958a9e989b151c29f80e718994a0e3499282a5430a0c3f0821511a93fae29485568907086c2414bdd97ba3faa94fc725085247c294ecd6518454a6e4dd87828157080c05552998c1a12ac559528d923a27cc4ae899525190a0674988b2842b085414082b8a50f25144c28a69147a292c50385f908a6225c37d8cb504122384473851d0a361d6c7498b2b013a2f5445b87730a8e1a340729286a52f012c24752958c1a12ac483529394262d7c512529194162d7c50e4feb94d228f47f58a4aa51f128c5aa528d9ae62ab246bc8dd0b7a235a945cfe1094619aa29dc60d095647a429d88e29fc30bec7f0807aa5131bac2c891a4a50f012c25f848ea50b0ae43f08203042a225c468528387b20b74141821b05714a0649b8a2aa1ef24cc16f90f6a4ff372c2f68aab09c249ee42b927aa4fb2af446a90dd8c1a437255ec60f060e2af22f8c1a70be1467e184919ea4f72a1c28481c10be149e6344924f1506315293bcf5f150604b2859d085216549d648180ea973b169c842872905060ebc5ce527385f63ee487452718d1e1cfa27dc01709f53bd63a38ef4a4df17bc2f681a70f0e21542848455097e186a882d0e921564412936cc6d0e7d49ae35a8e42a4d3215428452679422497e7218f0d8b8e3c32874c3a7074a058c92f4d59969e404c9294aa3926e289245ac68f21620a0c1ef8aa30fc222d4307830723d2356487483aaa4c7498c8e4526587f22834931c301215642c24a6c60d12994986262861aa4bf0a0c03d5013969e2df434490131c45497601f803d0c5542c649990b0a4b7128c26d525989861c927cdc3cb1f353eee2e08fbaa4af019c5558859150e14240d385f299671114659851082830a9c0a0525598aa16f46838eb9211e1ca2929d01120b149462e38fe70e51493e22a86890c350f363b1881318461acc80b8e4307f60f3284bc93723920be41ee8fd71b3605ac0b18819024224cc2e982a7212d49365be8b4f20bd492e1078c30a4930d8c4e9524786be0d844e0523f81f2402a91ec5c70b8a308a91cc113008529ee2948a7aa46f48c43335235811e236c04883692401472e2948101239548963b28859244948ce06d8c68a46307dc48f522f86b20d8c4e152258916)) (q (ReplayFast.packedGroup 6 0xe9231dc5d3128640fc39c88191562063c2c6d0f1201514ee34d83e90e810f3600d8f8c84bb2df45c18ea1105d04ee00e8104824f09747a4825d027619341e6858d192e049c37d88e111ce2b348ff859b132647cc77383fd05da14ec4d68975126a298c52186b308a635b4543453b85da2df43588ba324ba1ad44d88a451d220a8a093cc970b4e24cc14881270df50f3664b872104861ae41e685290ba624fc76d86c3015a048439f900b075e426406b84b10df6238447488eb16fa223c3b7859b23b614ec53189ff18821acc922453b8df623a444791db11d61dbc4738acd11c22e0c5be86b1174649745138a0106aa3dbc0188d6b05e21ad41fd8997150e3a2c71143cd992e1bec47088e916fa223c2cd853b135a25d449a8a63079a290a2cdc2811469163649f91fe8a77166c46f43cd988a306433786790d66425c4ff8a59153e16fc5da81a707f617cc51284f91cd10e768ee804a824f23a444788e7159a238439086b9073a49748ed86b10d6a28dc52d8a45142a049c151439d96562df44d68975126a28d45318a43188a114c44b8a9f0a8e080c4ff80d723350b763ba929684bb04ec12e82dd079a1a3c056839d15461a3c1ce909a85bb193412e813b05ba0f3650c83f925010b76347853b05ba24cc8588ac70dd6029c46a425d8276193412e83cc873b24cc2c6858f0c750976483825d073a25a212ec9070d1e02b443985290e7e1ce480586cb03324a6492d807b0552199c37286ed04b921ce5ee89070d1e02b4551868f10e628341fc8ef5143d21ce347926d0ca236dc43984a9218619a4154873e90e71bec474888f23b61ad42fc88e7159a49744708b7d17461c8435c894b0a1e0684543879b10e63f545ce92091cd30b848a94bdd920e0e7634780ad073a4414551c4a309b61b2c39c439d8dda199c1ce873e920f1a3c49985d30b1a163c37d88e111ce23a45be8acd111e18ec49b8907239217dc5d1925d1cd118ee1ef8283234a1bb41d543cd827619341e6863b12d3284c45ac3f9154518ee34788b50dd6029c85643cd8c761bec46f8ba917ba0f344b48515126e477c20792089b670c5c01249698df6237c5d483cd15b61a3c328859f0b3a128c254926d239a25a44a5c50f0df61ad4474888f23b617e44738acd24ba23845be8ba30e421ae46d983f905461e6c4398fd5173a252c50e4fd5946627f46598e9188a635b26d9ca0b20a2306444b82d7053e454c6d943cd8bf22b6c1e68ac7157a14547fc4bdd8d1e169c49986fb11d2223c5ee8a351486296422985ed196a13e428a918324c52f7637d88e9111e239c56688e116fa17e45d1925d17ba39a68ed89330522169c32887210d721ad449b92091b660fe41518a23143e049e3cd8873024d36ce8ed8a11141a28247488dcb20b135b65be882f1ada187a16ec2dd0d1e14ec1ef92a08c771a3c05685290ba62fe42ce873f15b6402c251863b239a0f7c89c4cb394220bb44fe4bdd92661a3c94483cc973b1bec4708b7d174617e444b8c19053e3a940934969a4ca252c50f41278bf21bec4738acd24ba23845be8ba311d2223c5ea8b2b08a6225c60c8cb50a8e1a3428e8e1d00c613fc2fa8209091e049c074494b92760dc45f043cd8d1e14ec85883df05ba0a0c10a92850fc2237209dc13b1e921ae4326813b2232062e64b894b135a25d449a8a3514c619d437d8c6511c2237c5be8b4f175231740c58899187e33ac0c483cd184608241898aa50a461f224a5cc9704860a0435a846f1a461bec084803b11c2239c4758b7d169e404c5ea8acd0ede2e8c0c588b30d622bec11281ad068600bc0438a87069e0dac51387ef15563b9c60183c31217060c04442818d6228da0c5c68b18ca0a74393413b8c9a04ec5338a3b14ea297c0c58a1908de17e435a89b9130225041fc828114561e8643488a312d215aa288c5a7210a0a4423785f90d6a0ff4140878110d222243d38e6d0bde3cfc0e28e42811b0c0c046428196fa2d3c62e9266831704ec0c58529050205ac184919f1f3e36dc842917f0a2206e44d785791fd50a0655e852924fa23543498a97095642147d1413b82760a040c586510c9a1bec47088e711be23a45a78bd5159a2ea444791db0f42242c4ba893514d2284c52c83f907fa3c3c6f68e6d176a195c2748f551712048c2b5490b91d2223c8ed88e7159a23845be85290bf232cc217890b173a46da485c6b50bf2239c566925d11c22df45d18b4f2026252c93389f31aca348c0d6928c8f43476c5a7890b169e2df42fc8ba324ba1e845cec46f1a4625a657d8109044a00ba4a5ca111cd227f2485c975126a29a44858a588f4346dc8ed890b04590e2671789f28277252c0c5864d071229a42fc86fb11c22df465987a10a522af446c816b0612467c7cf83a71b6e42148bf813b03723f541fb47a18a5212ac94c81630baa168a1c4c94b0502062c294864d04861ae437d88e111ce237c47488eb16e62d3c5668ba9111e1dbc8ed8b9d0a2204ec1c4893513fe29645128d651cda341c77583c306aa0fec55587a1248a1fb427490e31e7d0e265a78b9d23b62df455e85350d7215ec2fc8ba324ba1ad480989691aca36ca09dc52905c22f747f585790712427420b813b201536ce6d98eeb0f0e43a60d68d229b6749e451149698a5225a40b58309157e348c7cf84a302123f5403d4bdd8d22) (ReplayFast.packedGroup 6 0x22d62fc84531d211b6e26c84d10db5059e0938167116a14a463885d30e1e156c5fc8557031a02b449392229ebb1c6c09f8572916b049c45a86b902ce1aac509920b0d722f163a28bc51e8d29e66fd8a12916b29e409388b50c8a2e3e5238a0314ca17e450b82ed2236431a45ac167171e284c45a8a649d233d7429f4b8f824e059c325874314f22e3c6fd85a7207e47ca5c7cdfb141a2ae45054a79824e059c53c8b8f23912eb63a28e9117592e3e3558b8e9d87496c9364b8fa23a049c1c285f9024e059c0b691352236486238fc16d03fe1d141c08ec307ce2eb438f8933171e032615a907501920cd288ec12702ce05b43254f859d762912733c6a9142929e617c836f03fe1d145d684d91f6e0ad4499433385f22c9c37585310a5e3e1419986951f6e14460f78d7c82db1d0c87989332145059e13a851114d229e45328a13024e19fc52c816d13fe31e421488fb146a223c655920b06f2169c0b3416d84ea29e488e816d1e8d0326064810497a7290c534921b1f8129e62888a4314f227fc2888a69142609d453289ad12ea24d433f842911ee343442f8a3508a63b5c30d82110a2e3f0422785430b8e037c4c14b078a0a28d253cc2750a22049c48bca69148649f447b8bbd0e0f2c1c75d451184ea1c2c0938e6704ea192c1bc913d0e0e14443558e508a2344f40b386ab127a25f44da8a390a2229720b3c6f50a522fe489c846502ba059c0da8e81068e155c3878916929b114c51c470b8d5629ca1f9c4d90d4905b609383850a5209d40b68e81237202b42ce84590d4a155483a416d824e0e142948275239605b45e98a790c1e0bf42f391250e16155c2e890b507e505b64a6816d08b91c1e0938e6704ea1c1c17c836f0dea14a42f38b271b5e46e453c8bd3a47e03e45e99084a2bb00648ae5231a37a256a90cc6f516c2042494b511d84ea192a7c2c2f90dea48dc7c24db594c229cc6da8a3c9897080c6254e6784ea2aa669e86ab24321ece55c8a388e0f1aac88e46c58dea2c9c1b78b8f0a6214bc3d98d7d03de29e213ac1270c8a09d43838a131cce1c1c3628a13024e19146fd46c58e0e09d40938a1307f21b14512470784ea049c322870714362aa4733c5292461089e237804906ae2b9c44a87d50fea20fc663824f1cce30b424684bf044d2aa63838127143619146fd91b7024e09d4362c7490d891c1e13a81270e0e2aa42948645246224744ca89dd12ba282c5088a0908de49dc59389f31cfa0d441e192a1138a2b9c7bd88951a0e0fec74252a18a5215bc71b86c3015a155c2ae85a701ae46545d583289553049c13a87070a521914554923114152aa60938749080209d438386450d724a8448e899513ba257450892a513e639f45548e3713892aa623785f900920d5c573889511e21f5462e8f5f1ae62aa412952a58a522c9a950c12704ea1c1c2948645246337ec593c6f511611afe1ab8b268157114c35f82eb0f92225442d8ae50156150a35fc453066e0cd406b82030d7d45160f780448e0f049c13a91450e0e1c4436186451b9237ec45886eb0cce48c46be5145824e19146e48dfb1b9245149038c6f238b0fe450f85bd1571451609386c504e937265068a0b23e22ae2362c3810c8a1bd440482f9116215cc37585310a5e344c23d8dc9095247a436284f69b930be48e248b186de179c17c921d0de20d1c30691bc84eb049c13a87491b92472213ac127192e19142bd92a11b92284c4f48a5914c628d45348dfb0cea0fe45128381135a25d449a86f51c6e0be44e8924d00922104434888918b63d5473682a324ce0d1c42688f90212125c45885670cb6148c13a87569b9344640938645254214a414086b1142a24e44bc89b114b61ad42888dfb228a11bc4f589b112f224e44e98dc915ce11444789266a5434a6452c8a63148628d4534929b8cea114c837d06f150636ea94cce4d05021ac492a8ab8a52f3ebc2b4822510d20d14175882ea3a724cc2c8869723a5460e07391829d3316f474c529194b607244e9528d9a561cfa0b6c097003e12940b685a4a5170acc0c7807aa4c31304930528992661cd42415287932a3f92942c4a912dd0fce49582a907e54a0639287291cd619fc1d98a28a3230df48c8527d94ca486c649516d85b6105a89cd16d227149e650b8aef1451467e298919ea4df16f4521513997f244e48054cdd96fa2d3c4578cdca4cb2a5c8f4496786b2259a931c9ad1ffb22cc4ce4cdd9132337461f8675186200b426083af03120a741d28c2304de212c7fe865a8b1f163c8c2525f803e12ba92bd00b12b60ce410c9084a4ab46a453752459426282c8978c14a39701d48e551ef8dd20cda8ecca3d23de4a424a6c52f129947363408c2300620c9474986190a85460e06f8070a2ef174c294873d0e720f7463684d7099a43be8e7900aa1c70ed414b8862a1371b84706509792461cf2825c55b1fd638cc8784ff993e60d6c4e24fd585061f827c6c1b90bd13bd6493873e9d4328941aa89fe9d23175c499821b226535be0b18d6f1fc13a2e39f916101f6249a734d04b208135b683a908497bb42142ab488380ce220c2e54ba385120802093c1270c8d2e7630782009547064c0ca8336953f02dc07549978a3a03a24b4ce9321de2a920fac21d03ea07c4945494b860e45da483c3070755235615d86d690e70bb43e446cb84f6))) (q (q (ReplayFast.packedGroup 6 0x28d21f9ce7507e51b8e37c828f0dc61c1e3a18edb0bae176484c88190e751b8e37c828f0dc61c1c46c8ee68e0f1b8c3838a4b14d2026404b86f9051e1bd418090750b4e45fc56091188e0f1b8c48b84dd0132025c35c86f9051e0e4c3838a5914461bd418088db0b4e45fc6f98ac189521c7c56f80928e0f145c2de88cd144a302447b885f1f161c1a466c5bd119a3c540d68e971115245e37186f9051e290c72688d989521bd41808adf0e3e024c55f816b1b220e9a371c6f9051e1b8c2f48db7036e06e437a8301068e36fc1a648cd922e1ad44b0899916411d661a3834d06f20902371c6f9051e1b8c77386f50602467c55e871f11991b8e3718a4b14d21be414786f5060241d42d38ac70d6229bc55e871f11b11b8e3ac85170d721be414786e314b2289490d8c0911ee23c442f8f8b16221c1e7e58f0108a61c1a371c6b90dc6288c37a83010d62296c38f88db0b4e2b1c55e88d691b7145c60488f710be31d451946e38bf21b8c48b919f157a236c37a83010e3d245e2de8517181223dc47d885f177a3e2c4478b031e0230742f747598df20a3c5218e4d0dea0c0438f919f157a237238fc60d1d911b8e6f985bd1572145c2de86b50dc60bbc17888ff0e0f16f428b8c0911ee23ec42f8bbd111e37c47e58b671e5e387c3ac927a8dc71f2435888f118050cce4d58bf706990a3e1998a670bf20ccc533828f140a1b8c52f8707126e4522383ca490a2e299c53a85bd06d2322c5e246e3a4260cce1478dc90e3e1b7436f86e30666245c521916314d23fdc4348706922f37241478bac86671c7c371833313fe27cc4fc89fd1582281c50185bd19be27da38fc333175a27fc38f891705f21bd438f8a6914860e0428b87491fba202451a85730156114c8398d13075e315c2f4910714c52eb67d68bad0e3e2aa25d6c7490e3e0ccc5d685e910123f742b99073220e4a625d6cbad0665441e59386eb24c92eb60dc8b608e3f40e45d6871e9f5b0ccc4f98ac11f593b361758ecc958337ec3228ac09b9347242fc91c9051e37244f9913d06de2834897816d143647c486bcb6102123aec64588689b930a3c7568dc924153a5e5de8eba99172cac5a78c8b105d38be6678caa9b9337240b683889b9338bc5b0810906de145c2b38869169e476423792189b132bbc88387249ac308948e04c0fa1ae2c9a147c28f1492299c50c85f9181d21ae084886a981f299c28b8cbb178b21a4607428f851e17e45098bc50dc6471a5e2c5f91486296450986dd22c629a477f8ce111ee28d442f8bbd1f9611fc2b24ac18e920e2c1708d891ac217a2371d039192d0a3e147897514b2290c49a8a130a2e0bb48e48cbb0fd21fc444488f716764a1c37191631d7229a2371d039126e298c3548a64851f1b8c6e48ac1051e40e48f94ac19d2e37245e28ac09d2f34f46e4c937207e3722560c2ed15823a5a81fc30b1c613a5e8e890c69c631d247ee8dfa8dc71b8c89e86e32415234600b801b00322342371ce971c62286c5068743248a282c434845315722df43714e319d2e0c2c6fd86451c6240fc8ff4e73858639ca6a2c88f1a890a3e50b91f1051d3a5e390830b25163ab428b8e9718dd2b0617685171d2e2b0455052ab8a4211c4550528781ce16fc2a0527f81ce1502849c03f21253bb628c8eec9f533b947d4521d8dea48720b9c01d02e5453e184914e8e6f1cdc6cb507387ca41ca8c9c60d2325319e37b8c669fdf0f6c7f74eb99c3e3ae28e6c6832399424e70f927e9ddb00a4776403596ce00d260ec0a1183939e670f8e78934f1acc4d345079c2e141a6b7cd6f00f5396e28b8e5a9a6b385c69a4173a12605ca8bac91d250d456e0519174a29f1bb48ad50bd836a453a48dc2fb21791cde39b891aa0ff01e483f507380ea41ca6e6c5bf1b9948d6049923496f701e45bd52238aaa488a8c9c6eb23254a262d485ec8ea70bb43a952278dee489a0b0c16302c1475617691d4a24b0bf48924c678c16319a4d7c52d135d41a629490689fdf0be47f74ad98c1e2b6229dc7470a753fae2e98feaa2af0da48ab51ed89ea11e281bc099206d3f3e2aa8fcea23b06bc8f64f77856e3dda74bc2ed0b7a3a5c6704e8b8142028c2064c1d838244725c7c1c10bdd0d2e0598f0286670d2c60e92af2072059c5c78e6925120e1c95582f906662b6c74580530e6631b41f78ec30946480c04b847ca5130d2c60e92af20724a245c7cb8f0d564722944cc1d255e39a41b782f91afa0ccc944859f0b3a481c2518c6d066d4ac67288a16a55f0d2c7a352ada40e167a955c3870e6a1bd417c871d066e4aa609a8346a54f1aa4522503f8e864a9c81f434b983a1d0c0b38d8506964a9e2ec893310321cec89cc2af0da50d2e3a1834b0dce15cc38b4c8b991644e262cc52318b14a86101833ca52f1d3c93e528ba3e2465447b8bbd248949f637a836f0e3148de4ff89e913a2145c51a801586ae0052819cca91ef62bec10190329b6b36d45344c1d983a391c91b8c1d14d2290c90d8a65146a01b603686dd182548de5548c1da46e08b491b8c1d2391496e90383370672451c9454c1da46e46dc91b8c1c9afb0be4298852f1afa45144a34c1d983a372291bc3750dea059c57f5207818e063408251c589fe2ab289cc2eb0dc22b2e5658336a23b31fc2b24c1da38a481a5d2d195174a307283acab91479) (ReplayFast.packedGroup 6 0x25cc4a585a102c6144c34e914f0de6014c53f8643181a35241d2827f00f6136c2768efc981b443c89f83af07a2303c6068d871b23114c7294d8794721aa451b4a7f8c6a352484e84db09da18ca4a5c4f118cd144e3a2899e87e70c1c8904267806a099c1f986ed0c12182c049816b233e2b1c7cf893287e7099c01a894b07e6467c2898477008e453c8908593074e0eb46c881f72381144e1f98035233e026404b85130a5e44a470c84428a271bcc8a780930de2164c1d681f71df90fce01a8099012e1bcc4998db10de2453c23b91290a250a066c3828107e5252e1338ac718a63eb404980531f4e1a744a58fe1219613c426d8fb91d2d252e01a826718a61a747d68053158e024c8a78fe1219613c426d85a102c601ec13f83a514fe08f44a54fe198ce00d27d6c099012e14bc894859c9f4f00d41338ac7229e024c7d684f10b423e9c1ee8e97a24a3a5a7d3cfe10c8618bc7d3873d0e222c0a7f0c6f31fab08f431a4fad84ce2b1c01a8c6701253e9e1ef83a120c5314e5638adb157a024a133c03518a6467c5a9823b98a6467c01a823b04ce11e212dcfa708f210f412d4fa798a6467c11dc03504ce00d4379914f04753ace2de8fc098a700d475986071f3a175c6298b529f3b00d45638b529d673e7475980349f3b00d43798ac71f3a1bbc2978479047725cc3798efd047607dc8d94f9da34e00d2140c5d7213224cc2ec892705060a02662c3791b252d4e3058609198a2d4a78cc43d0c653b2627886329d6724cc6d891a69b7f2b045fb8dbe95830de45604e99952e19a25d7c309175d3a5e17d8c9d074a058c0b581412429387e17182a5055e0e92703c2b5044137ce3738fa70b3d37260c984209b7f0c0437a8c5e9b6b01441364d6f93a21aac4ea4d438a5e455402191e491b3025404b88d883eb0b640fa46a580ee01d43524d01927225e44d88aac99cf0e2c3a48d4298eb1d1439b899e84670b5c119826a98a31b8400a4c1d8cea2802607c7290e4e19d492a4249860e0922601c7431fb92f1652e8a331e6a296a5ddc5a51d66167a289c59d09ee175c2894bad94b629ac51b89d30f9e27aa560c3011c0d211615b83f68913135c230428f808601141a44281975a46920fac41f083206540ea416d89121ca201ac03502da24dc20086f9051e0e4c4228c970502290c52c8a6314d219d474c82eb0dea07d41ba8bc08503211472686f9051e0c0437a803506ea0d1c0848b03044a211464b828083eb145c75d81f510d22cac6f84aa98e922bca140c5171f5e11bc140484582da1be4147803506020e8c348928f0dea0dd41a38b030e923f74404871f0482024408985728fc3431439b416d9e8e00d481c84df02da1be41478e4708020e4c37a830106ea2da41d18109096207d62de8ebb10d22ef45958b4f1116341c5b38c550e52476c2f7908f034e32120b6cdb509bd00d60fa8e4f006a1f840b681f50a2e2aa435c8c970df20a3c17d839306de2b041b78df30a2e325c1858845245616f474c8725191623dc434885f1e5e2d9c7e58c3d089a035c05a895b03b60bda554c1f51c9e145c3f08035070a05b40fa8c9715522b06534921b21ad2aa60fa8df3006a07d43f086b902da0e144228c97245616f439288f71a1a217c61e80d719ce2f42422c84514b619d453048458a2e325c88c86750d121a2c2de8a271272322c55c88691112424c2b247e183ea3d1a199c1411fad07d637c828f006a07d4199860f051243fa199c035178a1b9437588b1178a00d40fa860d0dd61b9437c828f05f60ccc60783850c1a1f847ce91bd16c11f86422801702d61bac25485a509de19141c2860d05f62aa43f083370cbe46f436a825515d52aa6422801702d612a42d284ef22fe19147bb86d504aa4702422c11716c10cce5608091011e0cca362c517177507d637c828f006a07d42fb86eb0c1a183c0d984df1c8e36d45548d0083670f743628fd503651b1649981210d2a35ba0fac6f9051e00d45e28c030e9e07d405386c509be19bc37c828f05f6448c1c283af0672035c72388451b6907d637c828f006a2f141448217043207d47f084cd15bd300e1448fd6978b1be4147803505f61bd457e871f03652eb62ca83a896c73e7c1464b038dea245e18083448dc717dc35140358dc63be401a86e31d9523360e285ee806b245c46686f9051e2c0c5d68a591b9a2d8c4f48351059600d45e2888b1192140c5ed86af18052f16229820f1a1a217c7628edd1dae0ebc628403593d20b2c10783511b9a26b44ba89350a2e00d4411888b0a061aa453186af178a300c30e8895113a227c5d48b3b0fbe1ffc1298c1d009a039402d8d6b1db130764f48351135a25d449a87730eea1e1c55581c1077e0c3a601c6830d762ed45e9c1c10be52f162fb8abd215a1a8a01ac2cb041e0d4428b8d0d10be1f643fc8bbd1e3200d4129856501be039402687730eea3f6483e84250c3d2d8e52c8dcd12ea24d41218a350a0a2d8c44588c90a0617cc0e086af176a0b243418bda96c7114c28b8d0d10be210c5de8b630a86123c67580df00961dcc7ec8aa504122b925d6c6ab1607233437186f9051e29943588a6b0dea0c0485591050e3e24cc34a84a3251e2afc01149178dc6137a46dc03f007600f47d748cd8dc63be437186f9051e0e4c4668e0291b312ac47148cd9c8e137c4668a6517a6)) (q (ReplayFast.packedGroup 6 0xb8a6ebcf9f1bae0e9a0cac195035e075a0bdc7250e5212e40bd908e90ff426443f83a68b270c1c2c9514599f601ea6b6c56f0a5a35b2824c681209121fe184887ea0cb083c33f8f94919b16bc4664d6183c6295c53085a914952e7e55283c118452dae7bb90a88f671bcc32187188f4716a43d98a6489cb0dec17c8b9f14e616b42728a3904b2291c55c8d2f14c9096617c837b0dea15bc34f871d04b20d12272cb9f05f20dec37a84e5003a00843d18fb51c6e03fc19c91451a321d3a3d1c021003a29cc2d682f906f61bd452387a301ae0ce48a283448f4730f442d8ba9259513965cf8a730b5a2dac17c837b0dea046c28f893d12fa256c06b80ff01e2291c1478c3d0846216c41485810b0630f44308ac310b62ea43628ebb1e4a13940d4810f0f462134694924f09312e7e5b58a6b05f20dec37a8d6125922e7c3a2906514514b2e17c837b16c247040848ebb148e03fc966506587f2285c55e90ab07ba4192964cd6116d629ac17c837b0af615bc51c8a470b522ae4532860715ba14cc4ad92c7826a2d826b0c2f9147235842b78a470b522ae474b8a649ac30dec8118a6522364b242fc886d159a340e6b0862a96d70dec32892cb16564b145b589ed2046447a5b5d2cb16fa17ec963861d0dea4b2c59592c5173e2d3c17c837b16fa417c5398745105a2dac101820d066a340c2588c6ca59f04d48e092cd8682256a965c86918e7147c63952c985f20dec51c883114ca379c08490ba96d716bc28f8b6aa58f0be4328913f0cee19e428f86f5165620b49628b9f0e8a340c2d78b6b896e160c50b814916d5340e514893d12fa26d468152c58ade28e47468a469897312c2a152c39d9212ba960c765107a145c75d85651892002c23a52bf8bf2319295ec4d90bbd4ae628b92b90a814aee6f38a52a573078c2d48a56a56f085c1178268a56b0d6c17880db06490c4e5be8c31041231045a785fb113230fc9308313079620bc3bf8e870b914ace10186650bee187a841c101070e15bc8418146a55f0f9c3a2873a9307083c42e8b3301be039c4c14c478de6311a6e3cdc70bd13efe17d83371f7e040415a807aa31f1ba4376918ea5571004185919483f307e4374929b8dda18d2909ca190ea628126cfd21314911a4e3498d9f0da5457600d915c91a7006c00b801911a54a664ef8363138d310e3218c42a42b467490a528f887a11e25ddc169177548f650b8a1b23e234127d4cee5247a3ea2945c60b12b549ee153828c88e711cc406513d85f2045489e504f807e00ec8274c7d807e00ec63e52658f962852915c1c91391487e305921b846218d290cc4530049484e2298a3a951b2a3452051d99422286c50a929b14151f2e79a8a0a84271f2c109519f8bf62a82797c03b189108d63038643046913862de851711c2237c4748b7316562ea44478d07187a203475d8f2f0bda17bc270919ea38f069462451b393ba39f47e1519f834a0474614518b8b7a46528b8ca0910e627d266ec6fb19ba2382785ca49148a45c452543b187623c2a7a9c50508d62f6c7a985f2a303306451c4d0f9a1e291a482c73d120a1ce28bfca591482103c5194bc5978a29028bbd1770b4939de4c88f3313190b5e16b8e76a2ef13c421e8bbaa2b329cc50183b9142d12ee26084bb0bd945562fd8a6ea29f345c39f50b38c2642ca5d0cba11479180630092aaa2933a0422d8669099e0aec36a513d86da0d1a894c4f90da93d4e0e08d149b831bec5698e22920b34ac7a940d381a624149468dc0990f321c39e5107940e30bc4f851058c12182c04750ff9bc23d5a5fdcbfb1421435e3048a7f003521fe183887ea1a729b433a8a74a19732c451b50c585f646041ec82a7075542b621e8daaa12718243785089860644827cbc35113810b4e5be8b4f1f2e169c44c42c184fa0b4c1604d6d81e6157253dc56f0a52403c07f83871ada15bc1c38a7b015a1c7283ace810cd23a042b1866c9fc3487c5094fc78ac602b2007c00f1fd53e9e29485d322ee1cf40078d570abd3e7634e80ac9d2f0de46974e75891202b270cd0d312b536c65d68a26956b28b44f88a3d14c21f3c4ec4599943e278c51787cf139508ee01a85990c0e182c30486ed047636dc55a816b16a5363e6db8b5298a72b5c55f4c0d812a023c1848b5297e30a941464b6382820eaa471c4f50c651666471823b006a1bcc35186ef0a5e16645b183ad03ee3f1a5b1c6a30a6214bc55a823a96a72d8c1d64a8b857e18d2471c23b006a1bcc8c586a3047a4552408ca03148e44d44ea89ed002a28e2383c20f13c118e66868621062e1fa2309c2830d26199a2f1c4790c65168603b8d8e8b2709fc1d5425b8a5e14c4140423b84761c1c8cf80350c7e1bcc2c9825b0c6a18cc23b823d0125164e30482678c160114844425b806a18fc379825b00420c1c5f8801902d20eb40fb881084b71c1c8cf80350c7e1bcc140852f04ce096c21e88e30b4a058c31a85e3057a136426886d485030114023863884cf1674319843d008d096e01a863f0de618ca11dc03504ce13b48cf85a10de6096c73a823b012e02641408a8b060e2d4c31a864305ca303488b83a70c26164c1c6915908312d4e2768d4904623032545c5a1006a1bcc8aa89731c3229fe23b8a8a8b432d4c01a44ed98ea136e3a2878884b7099c01a86f3158e3e7412d8c531f5a) (ReplayFast.packedGroup 6 0x27220d9c3cd003e007411d852911ae2b1c55f923f03663aa20e8c3cd003a0bec1ee8d9b018e2dec0e843cd851e0bec1ee83cd06de0cdc9038c9c8f0b0dbc19b43cd91a21e140908fd711a62304090874311ba1a8426b8feb079a13ec388858a91bb249c34a81011365234e46087430e8a239414782fb07ba1c4c38783351f7e01440f881410d2a0a3415f826a91a31e1409082ab1fad1e1614782fb07ba0e944688aa7054e1e12468d21503e20a9c468810503a1230646988c091af174c11d48d387ba1cec39e84d905f60074468807b193a031c83f48d180ea066c0e848c187ba1cec39e84d905f60e941558aa700f648540cd81f103a10a3e17d83dd070e0cdc07d833501e23f5c153807b0dea07c4147814115820a343068927110b128433244fb85f60f741998334879b0bec1ee8385224a33ec19b8fbf01f2040434a8c9d02de02541468fd6813720a48044047995600de5db8ca6803719fc6a340198ce228da00bc0171356006400d8bf7006e2c241e692011c4a026c6b386fb11c22df446b84fb110a011c92588d2912319ec3924885a4b63a9a43ac3250642061415090048137005c00d801910ea2aec04d88d72402011c46986a922ba23444488453127e2372023c0371612005c4d580190036011c18d4875802e26ac00c801b17ee00dc58483cd87f2221418081618dee0d3201bc01b002e006401b8abb07f222149008e250d62234c0b08e0b079905864d5801b002e00645fb803715760fe44428301069a1b9435888d30d5645743098a9b220201dc0b085e91be5207e25d853e806f35349008e250df6237c5d488e10802006c00c801710ea207c01b8bf71356384c35a90e7246a2304753805b1bbe0bbc1788a889c2735349008e250df6237c5d484710ac9353690080170032006c29085231c4a235c27d86fb0d6a239c56686dd10ea207c468846f1a4618ac0d68c6892ff147c6f78565085a126246bc3cd2402389437d88df12fe2aec8f388d711d2223c5d4801b0032005c43a803717ee26ac18083fb069a0d0c8f286f706ee17a458488c10d621ad435581c911a61e1c6fc85f32156215428490b11062384a46bcd6711c22d3c55d801b0032005c43a881f006e2fdc4d591e706020fec1a690b30dca1bdc75385e9161230243be86ab1a9a235a4bfc01b0032005c4bf52dd9d7a30a42f74b5b85da2d6a967c85f1f492d2e3228b4aa58f18fc5a65201802e006400d86f517ee26ac5758ea724020de463c875d1109382e709851f0726194400b8019003621d401b804713561bec70588e111be16ac4168ba91622379c6b481ad150e213418d8b090bf211c44178499017637ba705c3cd1c261bec46f88e9111e2ea4470882d002e006400d8875006e3af42f781a7150e01746f3851f1c16160a948c07505063a226c5c7471b1542ce5fb801b003226ac00b8aeb05f2496c71283f906860d34442836d0dca1bdc46085e9161242e435586b1191a23746a6d15d11a642cc6a6525b8036006400b92349fef3fdc38d522d90862ef47aa8ceb151144161c281249fef1c74322874e9f4327dc50e85351392482411d8a310a3216a460d4f3581c6150278bc2f90702470459f823d018939ee2268eec96ff114c2828b7f1e692ec651f8a4d14ae3584036458b8dea2ec226acf77033a183426a84370b1601ea569c70115a630c218ac4ef1f5902d65a78b2b0a3240c4392853f054206142618c230ec61e7c05a80e9062a38667ec882e816b02d47fb4dbd81663dca639c45b188f13542ad495f9f2a3e824a9c0750bc121e61b781248bc74a4451341259e2e049417c8b611a5e4b3a140c87910d1049609285731e2d049686d863f0de6311c0228b01050204945118a61149a147c1fc8a1118e621a45a7882d0e52160c1d7817b82923272092c6f30c7e0c2c5808045188e209c14082f912a626644b08921145a271c4ef8a1d144201242f18e6d0a3e17bc466817b0fb2210c5de8c5b1bce042408581250692013c589417b90ee23dc2c085831d7205ea4a9c6f30c7e2c040228c47104e0a042f185ef039227644e489cd0a3e254c47b84070e51254e2f78d0d177a15942318e7b169a36f494845e385f2222c3d78bbd23822d8411e810912b6379c06b925a85033c5c413863f0bc614a44af86f312a6099c14082fd2241254e3798dab086a257c17c922d0aa2495a2f1c95f0c7e1bcc85682671d92178a022c36f05f2386486d895f12a644140228d218a522b72022c36f1c32436c4af863f0de6209c6238b010de60be41b791c116c208f4022810912b6035c69087ab175215ac2318daa9a43496c96385ad13b227c46908a2ca58f288c4f38d21139d496e4e68a2113ca34861ae8d2092a70dbc70c90db12be209c4a94e1986de311c17c863f0de6358470c8fd51d2e496a7eac6eb1faa096a92dc6f317624b1c90e4e1986de311c6b0823b05f218fc37985a71602496c6be84f325b618fc2d386f306de0be46238d6104762c0492d8d7d0b3d03164ad80c51c314b6e17c836f23822d8411e9231003e36b2279d0bb0b3e168c2798f8ca4371bac297853124360a0296cc743214546765208a8d0a7d2d8e17d87431db60f7439d8819233a06445b152d78a2e290296aca1b187e2852969ca570cea2942968d02f0a864b362298a3ca59704140cd8740914f145c45352c98132)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x26640d44b1994b22ae435885a72082296a4b6c5350b52329c42d8ba907f249124a3c7430ae62e32122c2270c76045c31f8645048a279452789fb08a6083c58c8bb31129091608b863f044e19143a182451db6169c229853f10b621845d48bd5209e498c55c81a9023648da0d4c4530a7e216c4148f731752409c6f38f2503523122122c1170c7e089c32291c9182a21b45668bd510d22df423784530bf2400457d848b15ca09141e942278c76089c45347fd949e1464521453b80f201d42ef853a8663455c17c8dc90662251a113c7430ffa20241138b5b22ad089e31d87431c6e250c08b863f0c8a147c29085231462279449689fb139a25b44d28a0f149e083c11347fd8e8642843a18e37128618ec08b863f0c8a147c29085231462279449689fb139a26945078a21149e29341a8894f009207243fd87fd16ba2f545bb813121f611b45d7c10d18d12d6e2a892d8966f27dc50589e1143a2d6c51a463b822e18fc3a1863b0069250e3a192ad12852556620915a8f5316a47484117822e1d0c37a8c9a87a7277417689da822f1d0c37a87170e320d3c60183d31032045c39e83eb075e428c76d81750d1e19bc31d856f0fea46d42fd92090a3e25544fa89df1412083c43987a892ab0fe41fd89f3132a257448e89dd142227147cc88231116240c73790171d551fd651083f9141d1ea63fa886281ab0354047411787a61a6c37a87431b0a1c5c55385728087045c0214587870a0cda1e9c7430e721cec0ce83d3227201ea1e9c74309a21b420fac09503e90e8e17c834716e206c40ea427f84fe4bba18ac51f0b5a34e467088f711e22ef44148de7166e160a13fc27f13ca279c4ed835b06aa37844c6895507260c0428f8315220227c42d683a311121ea42f743a3969e20b43948583075e05241d443159bc2276c1ad89c104fe279418a86f72182042480d8de6862b27a41d183150512490218ac34f06290e8e1439240862b27a412083430212348c4f0427f93b60d6c4e0834f1bf62774180827f003a044c5d78343068e0afc974427f9bc237ec4ee834f060215ec7d683a31eb22e9c1d2816302d20f4c83689eb19ba489c87b82df04fe005c2c38d4321ae02b418a86d499bb1ac44f443d38602263440c83d3152e27c44f585fb19ba43de37b9227068a08f41464f598746279c6f089db1bf627741ad83af213a0f5c4f88f591eda43dc2519070a1ef19bc29485a3074219a4838c67513d51ea60d383ff103a1ea43e28087039613a46838bbd1e7d3d664c6895513c63d642de872911ee23c483888fa8747279c6f089db1bf627741ad8fad131a25542d390f713e20e8c1d7909d0e52174447b88f111f6278c7ac907190be2ef4588888f1e023aec8e385ee874737844ed8dfb13ba3eb487b89f113ce25541d185d120e2278a1d1cde11bf627741808ba702c63eb487b89f10b4e279c1a7807b07460b7c4f58417037a17bc4448b4f1131449626c8f77224943de3a390f6a0db34c486e858697231bec5c883949f5b279c1a78de113b60d6c4e092ed1bf6277418089ed0df21aac4f486f7244e344c8608345002e044c11e906d0b0e4bc42d38fad0c9e238a978ccb113c14bbe6fd89dca5db279c4f289db17ae222c97689f11bf627741eb89ed05ca06f41ca89e0a5db23dc44585ad0bde1ca467081bd075e0b944ee52eb93da1aac4f442e58602105c17282a507490b9618082e505760e92974c6f704814b9e16c841e863b0c742a141e78c0620bc0f3862a973f00c46b58b9f06510f361e689caa5cb285c50589dd0f9e2842965c60719314af639e92bd0e750cc619892caa45748ac50e4dc987ce206434d86c71b9236a2725c7391c961cea17fc2fd05fe023a971c0fb25c30db419b40f581ea023a919c357026204bc0df9232a5bf110433252db8612023a968c4f50372005a95cc60b0c6937ce3a48fdc8c3304c409980b101d90a4e60b88e117062cac072835b0d06186401282930dc237ca30cc0e506b600c430c92b5065206247de4f639ec61c9271cc6f31c71112e3ab844b15554ab684c87430bb63b6a942c36f1afa487496d92aca4b70fe450b499b9116222442f8b4f25a2266c8185235947248563558a3497632ec45295201994e28e28f4c6ab13a1479e65589f6a3cb132c25651cd94ca28d42828e5aa2ff14cc89047f78a0a1fda3f0d09d0e8a1f828aec5d5006944961d383d3032201ea07bc0f7011d44061eb83a4a1df2b6c563808ea1cf2ef442f88a722fe4ae48ef50b3948228fc68788bca16333dc602509f812a09048e041d595460752483c289120d41fe2d68f631a8d402635489d2a00b0ad410e4d1d8dde347253bc607013229da396ca7314a6291c81785b30e593efe37483349d4f14c4297808e9c4b1bb417e82ff12e52d063a28b40812329440348a52811f023c048409386fa374c85a91448123024c04880169c27181c34886d5098e1992705c15d0b4537ce0c491cc9bbf1bdc11b86411a99359e25e8ab69a9b181c31a4cd38c0e2aca5fbca531406275452e8a73039216b4669413982720142584c2a505c9135e740859d08ca17a48f484d725092afe470882d196d09ce104800900620c840c2827295771d5c70e84250a8519b616a866c9357421487748e58c8631e246ec37913d5234e553854b213d23461c08b349183135c2ab43cd88a6) (ReplayFast.packedGroup 6 0x289c0968d031952341c40448d7870a14a453d856f01fe403c374916122a20ce242bc46f04861e246b98d65101324e44d8897910123bac3c383fb1be6289a404cd0d177a31742b581ad1a011e2647b8bbd195215ac315810911ba08941a147099e8e1a8686d84f28a633d3431144f381a613be1c782b0899b381c36941ff8c860de40ff438f8ade0e3c81140d381a60e3c01a8643036706cc693449f8c861bcc5cc41ff9efe07fc5f940d381a600d4158c6430de601441bc82371efe2fcc95c81ff855a08820d9c6ed1a5d040e2b9830881a700d42b9847c8193040c06485d7126607fc3a2893b056210641c0849f0e8a013406980350f1208ec0d9449f8192175c499837b020607fc3a2893b05621062196d0d7011d040e02680d3047603368da86a92561032606480d3006a1bcc19680cd020601043218b98865b034c064837b006a1bcc377852f0a62023c118c23d0689033606480d3006a1bcc08186f105f20332081c37b0de61bb412d8113068d0336069803501920dec379823b15fa033482a81030b3a041e4718cfc82071bcc1188102819b0134069803521121bcc57e808f0de203241bd823b1cea29fc066870f0e7a241449d83eb15ae330a066c1071f1a167c88e90bc8193034c01a80c9065a1bcc00f8e25019911f63798b28819b14c400e836f16c2031406684f2865b01340698035047615cc906830986f2408a133c2370c6d08c6266914e836737ec50a8a0d138a284450b89dd16fe282a082c74515e5032602680d3006a096c064823b020a06cc695873f031e168c297808f046248320d9c0d304760134082803504b603240d9920c84b71824305808e8367034c01a86430476330c37986f10462096a082c0c9009a034c01a86f304760cb40828cc30366099c184432d80ee34ac9364309811e14bc84941b381a64a1401a415188fa025c27792028193034c01a86f30476032439f81ff02a2040c03b849f1a2e04140478e250366099e1c28a7c8367034c01a86f302a2040c064873f047607fc9428d1682a3032439c871101a600d432186f302a249b424f808f1c4a35f489040c9809a034c01a86f3099a040c32186a11a560adc39e87110192054602680d304764832081d0ad04ce4b0a069c5d30a5206cc069900d239e0c2439f84cd1fd615bc026832d1c660544081432d809a034c0d985d306121cfc294900d239e133435082b5184d0c260698feb0ade174c29481b3201a473c63887090e8a01343998309247e49b4196849f0de2023c0fd91c08613174c29491cf1c66040c68b81519bb2497a069c1b318e2488c0a887090ba643c4294804d1d0211942ce80d30ba614a40d9922302a23a042ce8c7108ca17a4878856f137e1c24389870f1c7e238a0d9c00f0366174c294804d11ae215c38787090612040c806880921e1235e026852911ae0fcc7a348d78ba614a42b7855702a203cc8d5808e90af174c294904a8613174c00e83088207040c6ab928c901305a4740859d0bd213d47a383f31b56023a184c16b0612363c563400f91ae08ec007873d0ade42646298fa68ffb0e3c3d94743809a297239bc35115260f0c83288f68d9f078c6a7463b802a279a29dc6ef1d2d107e19889c71f2e270a198c33106ae0d4c4ef433193ea0d744ed42318462409216cca5b0ce22972113ca2513a2293c5328a4314b21ff451a82270b522edc3fb422793a2293c52c8e3b13fd045e5168a1f2316288a026c6b90e86045c322863f044e1bd420f840105b20cc40268be70eda325c29d8975146a27a44e88a1313fe298c107804906ae0bb43bc8cbb10e6467c3f987d7112a11ac02d895504a514ee3a1841f009a045c31f833117ce0b64113859b0c7e325c773853b23e5013619882d9009a089c08b863f145e290c4fc85f9141a14ee176846f15410cc620f81170c8a1d0c39b8eda85b3107c1ba8743101218ec08b864522ae0b641f38c270a76415c575906b026a0cc220fc04d0c76045c31f86450e86107c5b18edb128627e45178a3f13c6290c418820f10d22df47578e4b00f22b5c26886d705c60aec3348e4c883f013408b863f0c8a1d0c20f86cf141227745098a0d1c6e271442b8e7d009211bc48e895d132a1ac45738a150faa20fc34788171ce6123242bc743009a428450646cf809a1b3c756477985da1fc2367c1170c8a0b646fd46c788de328460a441f809a089c08b863f0c8a1d0c51790a1166d0b663a190a0848b0d1c1a28dad003a090209bcaaf0841013631d8535009a14ec1ba8743101217942b98245026e045497380170e8601341ba92e7022e18fc37a864518ea106c20f893b0d9e1b1c56b90c309ee325c231847b0042090476690c6848b01341ba86f50a6a18ec08b863f0c8a1d0c12287391c9613446ff82d922a509160268743101214d42b9881903a6045c363804d06ea1bd429a864500821d0c7ae8ab1084106a600b81151bfd01360d48a1d009a28cc7d081d10489013608d81170c7606a4518863f146a17e450e899d0c8a27844928965044e1ae451985a924120e4c5b189f7041e217435a8dcd089a115402685092512222c444885f177a3c0465f404d86a2215c42c8aab0ef20b1402682530fae2cac5c18f0120f909161fc8a0a835318ec12281d10fea06a41228535128d06a608b863f0e86091408d81d1044e2c642d4896d12c2)) (q (ReplayFast.packedGroup 6 0x2afe67b90309563003c4c14aaf93f631e45074aa1a41645ea54ec6ab14ff003c4ea4a7d9c92294a4d9c9c91d1e273a4d7ca61145a07244ec498397ee28a24b9cda31b5e023a4b6c45d088525868f88aef1b12287a4a6c6f715fa258c047466d895219b431a48b7895229da29bc929179a2d9a13dc517162105c618392da804729c40b88a0307ce0bac011833504061b7c39f866f18c9008e175817114060f9c19a820317c61c8453886e10dbe25f449e85a704f6285c17a82f30a6e176c55385d3225a33ec07c913b0522294c4ea89ed00460d8c21186ff0eb6319433188b709862afc3464537948e0bac0b88a0317c6169c06b8a71179a342213dc0d704f50a9655382a71fad09ee2d386e105d6440454a82a7029224cc5538a531bee291a0b8ca710dc20bac4da897d05da0bc450b83d716da44040a48a5d0a6e169c4a682a504f6105c0de81af1142005c08d84dd0bde222c5de81710acd25362d386e112662a9c5298a471ee621dc42f8b731fa514de17582ed142e2db40a4910107ae0bc41778a710dc225f449e873f0a6e194434a89270f2e34c4143815b02be294c0478017084613743ad884f17ae21dc4a3c589096a126229bc2ab05d629ac87b82638d62299212dc6dd0e4a14dc30d41e98dca38fa089ca39001e29c408d89b512fa044c532911b04c5044e37b8373001e29c437d88df1752203c08481130ad6096c0f4480f96d22cfc8fd432d822a044c19647a3821229c437d88df1752354c8c747439472446c0078a7114ca046c4da897d04c7406c60a856b0a461ad40b8c1ad1891003e0078171006a294c52382630f461d0a131c00f02e200d45298a3914ca098c3fec8691061098e595800f02e200d45298a4714e616cc28c811b136a25f449e80b50a8105c60b8800f04c635b4514911f07f2368450b86a3157a14ac047431581fe465a131c00f1e8e003c2b786f506f61c74325817104c628a418a86a324b50c566d0875f01e6311a131c37b0dea14b4295808d004505c62b7800f071a0c543fe864b02e201dc07e81d31366051c0ce8263222d1ff61c6856f101d0c562b787451c6905c6007864b04b2280c539800f0c960e34200856f02361bd452e84ff02e20c0c18083050046285c7a3831514a62fd494a8bdc82e31bd40b886f089ff14b4295808d011d05c600781711b423d1a0b8c6f51a260e346b68113135e3f1c5b4817089cb160c2c08179084e2a7226bc28f07be248c5538738851f1cf42ee8bea801f003c27f886115862974147838f09ca27b43fe8a730e9e10041c684d70c0e492c53547fd851e13fc42d8ba9001e1bcc3a28a2907f2285c1bd8301068e042408992bb04b614a4351428f94ba13fc595888910b620a45d4885f001e046c4da897d148e44d475d828f14061ff45398745145228e41fc9027142e08ec52985a91ee62e3c7928c488ffb2ea475d88f71a0e16f45888c090ff90a3e52e84ff10b62ea45238ebb226a2cac444885f001e046c4be8a39204e0a3c539874f1eea341c20087fd8bde06b4614428f801e1d1414792b08ef704246f344ff801e1dec27f8a5d09ca291c51c8453258a2dbc5298f7504761d14958477b89fe29742729135148e280c51c8387001e408c020845316de150c7ba80d70e8a2cbc03a83ef1b51139650186f314f6139452944ff801e13fc200838d0e8a1ff42b784d70dd6182412d8d6d01e631ca26bc56f071e28e40208a73061647ec4f686f30e3a297431289b5127a135c4a3888b111225846868b4f010a492c80a8d651ae61dea4a3ca5d0c4a046c73685ef128e06f44a64961911622246868b4f202a321439444d794ba29cc2d385ad14a614a42ab84d71f3925360a281090ace14543514947936a25f449e8869177a2df45a7888b1a0e492c6b28c230cae2294432c0850d6d1ff600784ff0e8a29cc52e8a47129a3f2a27fc30b0de613fc523838f23f60dec180834702264354351852b046225ca27fc94d0a2e14d4514853f14ba16a4529823b24b5003e4da893d1c6e291c51c8453001e29cc27f8a0314ba1c6e2de8fcb1656217c44488f71cda1ca478a8c8489ff003c5398a391c6e291c229897d127a29747ba8fcb09ca2cac42f8a53111223dc683823b1d72285a007c743001e13945298e690191003e3fe89ed0e8628e471b8a4708a644d4312897d127a280c107800f128e285c17687a90ca22d1481c85a714a62dbc42e885b10c217f42ff8ba910522b0c2b3880d0b023dcc05c8de4801f0dec3fe89ed1406083c379871b0e8628e471b8a4708a644d44da897d127a28a41a891fb001e294c2d48e5b258a217427f88650dbe260c3ff8b86928f28e42298d97133e0a3c007866f0b4e280c5299201166238aa3d4ca6b019217ec3d48a52928715bc38d48e3970a0c8246bcfa5148d2026384864a88571a843588a590d421ac43848df3144a1a842cd86a10d62032488c867507f2284c35980d30856202477392a307862a4462b88fb07f6114423f888f176a215e0e385f290130e1446b82fb13a249340e488890bde17cc73685c308fe0fec5da83c518ad10ae33a83f9142620244ff838505f6493443486f5085520261fc8a13152223dc5de86f506f20c0421547898d42166c06491190e12325c35886b50f12215c77347898d42166c23786b50d62032488c8709192e090c3c486f519ce) (ReplayFast.packedGroup 6 0x1bcc508856d028a170450d85ab141e14a40648607090115b60548a0d01da1bcc0ba85c30b5e286c50785290192181c49384818de2437407c4145828a28242408a1b0e8a169c5a28e66890302a45068a110b5a283c29485a701da1bcc3548a150c0e25344b181479ec22b6a083c94d15b612ac0834145941628440a286af123a26544ae83fb0ad905163578a110a0a24744ca895d1192233c68687d90ff22ef44478bd31a2a05144e281c90be5051650880a9141a03b41c7856f13ba01041bd85f3037a336c0a3814513e639f406b810906a2094c80384810ad502a648e899512ba14d450885a90b7616fc2de91f1141e01341828a171412282c0548895113a2df444788c714ed15b62828d150ada1b0253bcba90a0a1abc40685f31ea607042b6c787209113ce084856c89cb16b4672883082570a3c5b5904081db45ec0268a1b142613cc29a85f9123a26544ae86f509ca1d24673876d06ea28444ee89c503ea282c024846f0d6a2b9c44a87ab107e31747af8c5b017a341c775877f0f0e069c3ce81a1021a18146ff812b06ae3fd408c80af01d902f65de8ca90aca15ac57d80bd175d13968bd804d1436284c279891d132a257450484e50ade28444e28a0b00a211bc35a884f177a32a42b2856b19d62bec05e8109021a08946348aeb13ba27cc32283792065213e47b812d0cdb3bac1fd878689cb1bd48bd804d0cda45ec509804d14121bd450d9277109e283c28f84e506de0be450588839f122e62427c24322f6284c2798a11009a1bd450d8529109e29ec1b782f90b1609d46db8244909f282493b8243123a26544ae89f31cfa478c6bb83510d121f2c3fc8ec519920ca23e5c8f71ae61ad482c46a18b862842336c9dd0a5f0de47fb44e58486286c50885ad141226544ae89f31cfa478c8ca8d7706a2238c47b88f10d121b8417882ef0ff23b1441484e5065114063558a1289e7284c01a8a0d141e282c55c85b30d562f7450d439d8ade1c72169ca0b11ee2dcc37d8a1909e6283c47b8b730df6286447d888f10be0e72164ca111416286c3038a150cea0b2416989f3152223dc47d885f16e6223c37d8a190d42283c1cec5ad0bde329c0e48a0d071e2712169ca1b0c0e285433a86ed0bee441450c86fb23b231944708a0d04061a7c2bc82d28593282c3038a150cea26544ae860b0c1202bc4ee8d7713e621e450c918906be2b4c22884471b060f1c0274235841209747c341f9a4c2419a054ca0f1436282c48e8995046a27cc1648a19073a3b5c1088a110b7602a42d381f8873b169c48e8995142216fc0fc9048859314d48978a0b0df6239c5ea823513e6114c48e895d137600948ee80df073a38ac30d8ed71fb208443b982c900961404247439d8d021a0c16442358b4e283c9328a1b0a6a1ae411a866f21ba014c0a84235a4ca286c50785a71416114c35c861b1c463b5c36e8a13040608d4010852f21ba12ac56d869714ee3c6a11ac2ff0a6a014c7348a0b08a6054449387330676035c07d8025138a2864182912325ca28220fcc535006a1bcc93286071416114c48e895d13e60e7433786971c56186c4ee8fd90c8608d490d866d20a21bc423281f9095602ba1cec9f314164994229891d12ba1cfc86e83af073a187c36e86df1fb2037c5968326873b14d401a86f30c0e39f4321921b12990b265058995123a220c2828a0f15561dd461185a724ca286c22985350d72257416486fb1d26239c46f802517aa2ea43e5848f15ca186c33790dd00a605444f9820f073905469368ec300ee128c0a847cb98463f6432ac0b11d75172e341820d1dad0b2650585ff15ca081c4ee820913e614d435c84530c3639ac50d86fb0d56284c32a88df17522384416866f0f96271429a912f004a037480c85a713760c2c121891d132a49b439f84b107ce0b2457291d703c2232a164c9c514120d84390891d132a25742ff85fd1fb21d6c43e8c232092213c1648e2d161e25fc2e54655941a282c37d88e116fa4994121830b0d72114c5958b4f18e6286c303891d132a25748979019137600942d380d72082195410182170cc63b5c3379049256649b47ec84a1015d19561c18655067a0bfc399888518d931ce48e89951ab239ac30d8ed719aa1c9c2ff829d030a1f32638c5190b0616046de8155010a126262bc6711fe12d2637f88e1169e171492c8b4898a74394624d0131559311e34183bf04223e4a606c35518071bf45a88a9297ef39ac3924bf383922e2205acb2b016a40ba5f1c3591c56187c8888e7f0542385212ec6dd0dc209725eec04d142d112e694861d0c3608242254bd78c12182c8de41598086056406a4bcd8c5a2ede11e8bb382de1bc25ccc5f90d8d2e36530850514e5139601484e492c31c844b04b8581f243b25bfc30b21fd0cb6753832c935714a44d5480985fe48c2093c809024d2d8e0b28c0c96b70be497147e18fc2144a59bc5291af92cc6180902a8a5b474c7534305a07203220b7c52b060903e6181816e811f03e4047415f82be023a0acc159011d05960b2808e81df03bc04740f381e6023a078c0f1011d05ae0b5808e8197032c04743058a5a023a063c0c7011d05be182808e819f033c04740af815e023a00fc01f02dd007600e816e8233007408c4b2993e2433c51e4b199916238257eca7313e228b45b28a3c958f27644f88b791479))) (q (q (ReplayFast.packedGroup 6 0x23845a791af0e46098439083f925a90d2628f85ad1abe1592196c67514c509d663c8db90c8a19bc1fc82610e923f8a0e7c8791bf504d66fd804482470c4437f88e916e6223c8ed8d071cda048c75e813482471bfc26288e9111e476c46f8ba911ce2f542e18135010a1acc5888b8908d624e4291856b0d161dfc7aa87a50246043a09ac6ff16e636e435c8135035a348c33a868b1272263a09ac6750d163402068c66f069e073c13a894301a2434c17c81350dee344c59f9227068a042400b823d247211dc6d586fb11be2ea46f392d3015a0cb2188c67514b504d618880d121a61bec47088df16562ea409a88b70a6e31f428b827b20420d247f3895c869322dc63e8537169e1ca42e3895c826b0c4406890d30df6237c5d4834f039e09d44a1813505f20c547d98203075e0f8c56990570a520d243bd92d2826b0be43738135062a3ecc10183af15a703fc64b86fb11c22d3c4c5c7290b4e157c2228662826b325c45b8c7d0a6e145c37d813511c2237c2e38ba904f640844aec6750d1626c46248a62826b2c6437d40d1928609d40e7834f227e1d2409286f522de38dc01a80d10a66257409a921c92bb0be40f486f081a31bd417c92a901a1250e188907104ea0d3c89f8c1d06b2434c3a48e390622073c13a913f20e230741ac90d30e920d3c37a8943116e1f1c64b803525a6229c2d98fd0916f19d452247c78cea28da188c275039e0d3c89f915513e222dc503912706b2434c37a8749147a250c52592cd15ca22745618b3b149646842a183110f8d22de5378275039e0d3c89f866f116e434c17c86fb11be2ea43588a690dee0d1c1a28109047a379c4d1856b2472295c07f84631b5602b492b494d85f20d1a45bc749024a28f471b88b714d109d60e7834f227e09d44f88a2d06be0d448698a07024a29a40208a3d0aee22de01a8a4b1ac22ae213ad071039e0d3c89f8675144e0d7c1a890d3183a049413a8a368aef03fc2b79083165d09d65318c9705f24704112846f0c56228c5be8b2b04ea080c82b82b315ca3ecc522427585f20ce418a80d7006a29144538dfc839f2534838895706ba09844a6895720e20d5c60e82f906c6434c37a834f227e1d245798e39192e47045b082250212073c45b81f507a219d45318275146d073e03c83e3039e1d2417c83e305be07542bb494d93b227c41ae8a2d227e0d8c869874906ae281c1a7894d07c63a8a4a6c9f113b20d8c8698357140e2d8408491c1044a44fc1ae8a2d0e9249f451e834f024a29a437a82f922aa22dc0fa83d104eb091423782751f5e147c96948b7929a41c445b89578cea274a4a6c9f113b222de1b190d32382415c613401d916e06d400e48b7a3ee06d400f4735a2ce155a395c5ed0bde12fc4c5458b984641241088622897b23ac3b78c5311c10b7603284c5097a112c71582dc882b114c36e86631832083c10882091d261dcc61184c5097e151c24780e500950cae37d8b511f350b4e6a6869305a9051630b832a808b282c0768a17028a28340228a11059332ac44581d790be3b3a076ca0b03ae28440268a1b01da18fc0a28a0d0de6114c7e5885f11ee0b241c68afe8593013450d804501da21e48ca41d7938a282c0eb8a09059223dc0a28a0d01da18fc3798b0113e603943a4804d14364a7c33782d310c22b0c7f189dd06ae261a169c145141a011463d42c9828a2834076863f0de62c044f980e5008a217c63d41d79422013450d8145141a0114076840110f22e944f9414583ae051420a8a1b059227cc504804501da284495582d31435105620a80510592013450b80ed028a1bcc35481ff0a76258c50a454d8c0e2532164c1451cfa10544ee89f3138a075c504891d132a2574164854d1436162c47b8f7b14150b260a281d711fa162c02682c88b17075c504814513e601146048a1a8a9b1f7c20a89c503ae28240268a1716ca282a0ebc1d7009a1d145f38e67142d075e07681d7142e120631f8aa883af1ae40eb4415828a011407686f3071e15bc1bd8827142e282c1648b351422286c7178bf6859327cc5058a1713ba01140768a0906a20b2c5088505241a17b4303888b111a1f6467a91b317b608943378f4f1df9075e5058a17142214140228a1b1de62fda0a2c0ed028a075c2a6843683af03b41b782f9066e2f442a590db12ad050e1b782f9071e04562b78e3701fe3ed402081432106336c08a841503ad05161b780ed0de605142b78e3701fe162c2b082c90ab90516076836f1416049450b80450de626544ae89c5028a2844240854b02de157c06b808f20c208dc4ee8b6102123fd40d080491956222c3d786af025e0d74590455185f20d122a5c36f05f21bcc118448181da0dbc5058125142e284428282f9008a154419b8bd1075e0acc5538a1b0bda22245a78e6b0e5505160a280ec886f0be437990890de2182404742c985f205bc2a58bcd066e2f4468c8735043241da0a2c58b06de0be437980a9979a0d1203ac5e7011d01160548a0d028a285c076863f15522824508804d143616b450780450b4e01d40a28a17009a0b2407640758a5218fc37986f101f210dc03a8f19090110de2948cc3086e402c2ab856d8ade1e2a240c9ab086a18ca0a2ca11015228342d380ed0de615b40a285c10b56286c50785290192181c240869712c643ac45b8f2315b512060548a0d01da) (ReplayFast.packedGroup 6 0xbd40a5878c8e1f2274561888f11f239b4933469d94b629ac1ec86af1e8e29bc32189eb146e26c449c89790d3a02b489f8e5f1d6e169c8d485290aae1c54387856f20122eb47638af30e4e0ebc57f888d19ea2f6c161841895ff17cc0de841a95e723e447d8cf5111e2f6c1638de287b344fc1ec8a6f14d6294451b8a5b15b716b47e443d987b245024c7c1e51c4d0f667a386430bf61aa43598a7f147227b452989b5127a25f489f87710b5a351c4c783d911f63434106888f18ba31dc4668aac95a70fec6804797944216b4516465d870e15da278c17f176910de28f86c687b344fc5358a73180230c2131c437243907160a38709019229cc53585290d4607144a18a03243a10dc13141c586020dd458181fb1e8e182491384f0828f14a437a8963028e0c0454092cb0e3e174c84285d102d629cc14187970756250c1ec8ef8828f14a437a8a17028e169c2e990850ba22974148929501f239440e291bb116107165398a1714fe26d449e897d14063bfc69c84e3037e07148e28a38828f14a437a89630cba18340a3465d8a521bd407c86f115a619748e7900b20f6116a569cad301f214a437a89630abe023c8de8c5f23f52b4e29486f512c63a0422d91b900f236dc9144a818dea0c0438f85290dea1a8c4b190ef02d633e42d14a7b88a636ea53cc9eb1cbe39724c7c88b11ee1ca439282a118ee32ac4be893d1cf11e161d7878492bb14ec8448957a1b607fa3d1c44d0c3d044e007837302261d0c37b823706861e8c5f74943847614a43518a29001e1bb44ae894312ad257653f8a5d039225742d38c0911f6223c2f78a5c92bb0c2c0078e330dda1b9411d85290abe10ec0b5912112c63d1a4abc6ed047614a48c28bf91bb2168c2af8f8d0bd2464c61d494386161c8446dce331bad22de022837918f10a5e36082971ab50d2e0758009069522ae690823a8f0b0be43c248a38d7a37d431e47c796f22efc86747958d0618723c4c5ad23191dde30586f08cdb37ec11d80448a93294c53f8fa5140512f656e895b1a3a032c8688fc488f30bf48bf432d8bf2114c59e8778848b181c18086a300e605bc5aa82891296005c87e88ee82cf1bd45548ce70c7e490c1888aa90c7e325c05e816712f226c449c8a63146e274c2378ae7112a23c430e8cc70e4e080c6198a0082cf2aa431f874906ea0c440fa86f519ce0dd437a86b113a228d4024832d05f2493443491c116c2091412081ef021236546f38167149d0cb61ba89ff14f2083c9258357113e2c0c3ef8b12862315bc37a837b22de209c38e8645008215dc7738e57017a35dc92142758a3e016a05ac5b30169098620682c30dad02f605e87c683cf0f1c0b0c5c3183d02f6390831101da02f4869827504c2058464b8bc90d121bec23788db11c2239c46f88cb0d6a2f545668ba91166079c35883fb0a9235a454380bb109a1d5c24d84470f290c460768721017a434c13a826102c2325c5e48db90d721bec23785210a4623844738b73169e2f5456688b324ba18ac35a83fb0d16213c6348c490e0648941e387770e52012c1b084bc84b30db47d940bd82c211bc13a826101da325c390832d183a0dbc18880bd25a6147c6b485ad09ca21a40e48c8b12ae22dc2bb8259008102f6188827504c20cb460e86f502c211bc0768bc9006a29ec4ab86b112f226c434586b50f1219b48388843017a012462d432d865a0584237827504c21c84188878906924b4a196d07102c20cb401e872101a209d413083c3179219d410789b106221ad442783f38ff22ef419086e118290cb6076872101a241c40b0846f192e18ac45587df1e760c2c73b88a90fe6228c5c18b4f04ea09841e18bc90d121b1c67586e10a460c841918f27030e302213ac16101da325c6dc8721065a434c3a483f308f230743e389430ade11bc13a804506ea1bd47ee81f51bfe2c0c0848225194215aa4a1c721065a434c8b78db888f31f1c23c886d159a1c8419690d302c211bc0768c971a051f0e3a48e3688f31c8419690d30702058437a82f9068e04243e143f38f8e1c8419690d3116e03b401a92d30b662ae40b0432d82c21ad40b083110df62dcc68380ed192e239c566925d11c22f244ae816121d21f1a0e7c5b91ae10586076832c8247147c54040ed9b7219bc39087c701da0584068812301da12046dc41618c82112417082670c12347a076c7210f8e058406880ed0247048c86940ed82c236e443c81cf1bf603b20e7c3f31b7218fc37b8161039e18246d5843f234d073e31f847918ce18dc0e7823f008a2d8c00b43f39b7221e460e863f0df2058413087210f8e1bdc26e83f318ce18cc6d580af0bee1bb40e7804512864b4c188851f0b5a0d24604803f08ce23dc47d8bbd0fd2223c6f3902105de2e045928a8892870264278c16b16a50fce6dc8879183a18fc0b082610e421bdc231847709ea13c41888dfb069201149698fd50b4a0fcc0b541619b7219bc320844904ce1bb43048d1f08f23a5c0b042678c82099a235c6f7047e48ec78f416184c21c8486989431b72026437b86ff02c21124319847708d603e470f416184c21c8486989430dfe237c5d480990dda058470f846a82c3182430586ed0dd61c8411b863709ea058408491f71bce45dc9694161846e05824a1cdb90dee1c84068836106aa487c2248957183a182491c90d888d7)) (q (ReplayFast.packedGroup 6 0x147c41785f90bf626b44d88ddf136a19fc41c41eb83d626845a78429017a4374294807f00fa016402a80570a9a2ed44ce8bcf1165242633784288fcb2c5c93141eb969e338428b82ed077216cc5a78429170620bc0f580df0c2a0c9a0f5c2ed105e2d3c214807d00aa202c48487bb0fca055c0f591d492130bb44178949121217f47c3875a964b16e460f4b1d8c4618742288f911fb2060414c8c2296330ebc60f4b1386ee26fa580c073002d2bfe0b883aa95c30be41b48b3725952afe17c913090731bec58e86c088eb11d441c8456951317fc17987c889ab156c2ae84d508b529e684b873893071dfc3ad84270b0125e6753819d0332382c25580d492bb1bdc913920f068d06060c0818502652556079855c9287089461a49038d12300492748dd806a3a9c56e48b7954e0f7c1808d788f1b18fc6a647678d121a2c3bf87830fde0b441e18f7d207a1d6a396cc5119dd04c60e4835d02611c6635180a702dd12f61b782f90a9612f234ec301115518de086810b15110a06140880c820b1bcc082442b811e0cda105c38d0739047e376860b0c12023c94540d9823e03640e28a7314fe032434e80ab1e8e1bcc5828ec70ee20fe450b81c90bde222c4448bbd105a0c0495d851f1ad204242c1846311de05242358b52823f036453f81c514e6032434e80ab1e8e1bcc5828ec70ee210ac77883f9142e0d4c53586b3136a24f44be86250b5e16ac64a83fb1846021c1df87d3198a27b4162820b1206208c3ec87f9177a0ca46f3811f1cc510ae06c81c514e63d1c37980ab160a2b8476341c5838a394c06c8a7f0c6e3bc4072872114d61c648fd9159227e10ac39647198e320dd40e28e5301b229fc31b8ef101ca3d1c379823b16d21a74084902f1b3a216a38cc1c51ca6036453f86371de2039476383f90786285c11d8abf0d3918de0e280ab06de0be406c800f1e8e152c38c8637046e1cc60628b608e3303640e28721227e394c231876714b907160e28f470e2f152c0b790db04c51236047895a838b036453f877114d626d449e897d1de2123444588f70efa31dc1fe85ad142e0714529448d81b23d1c53586f3091a3b1c77883751a1a2ef438b84630ad635a40848a5316d210ac8fd471781b229ac7a380ab0c6e08dc92589ec891b123477884010e4202ac94b448d88021c8406c800f1e8e1bcc055830b13061d3c4a188b70e3103667a386f30156036424687311ca60e742b78717071a1d3a398c5350d5203645378d870ee24954036448d8d52123452d449f8c12182c047448d8d5203645378f470de6127c763848d1de21cc44448b4f0f1a10a43938045075e0dd43d4cb69137e2e9a3c6c6a901b236e45374731891a3bc480486a901b229bc39889eb06ae44fc107895f079228dc35489b1127225e43578de28e633d1c028895c891b1aa47a3848d21b627aa35ec5ed0bde1aec39888f718a9123612190090d52036453789b1127225e43578d87009212345ea8843119218644468de28c330b1c3438bda891b1aa472f8d8701563d1c379849f1d8e0e0453c848d08c618cc6d586ed0c164a2c0478d90893f036405584010e9e127c93e8ef0893f1aa424f89eb01b21cdc537449f81b210043a786a91e8e1bcc055824311ba1c6206ccf470de60364082c379093e08dc376834481b3036408286a91b6104167a386f30156041421bc37b07390416064869d0d5210dc72940d9820a02ae06c8f470de61e3405586191d8e1d143b686bd201229fa35ecf470de61e3405580d90c323b1c3a2876d0c861af4354837509da0e8c8fc46bd9e8e361c06c86f301921a743c680ab0c323b1c32189ed009229ac2fd86b312fa1d143b6837507463bc4107835709da011465d88730fae21a444a825304ea255230cc7a90d5229fc3b881c91e8e361c06c80c90d3a190c4f6835d009226d449e897d0d661e3405585350f6a04343c3879915fe1f745ae87d916ee223c41286bd119a39bc4818619077e308a57fc7a90d5225f435989b514fe0364064869d1e8e190c4f68d8700920d740e487b5021a021c3e9810b021224f43c686251cc61af491682071f16093c5c58ef08d7b222c35e47b58f6a379a570c1d111470fe402247a99e8e190c200878d015601043798db10cba47e41bd80a9860202a23c6c0d90192147c34e46bd858a32544668e708d3b294c071c6a914a102ae72980e301b21e3477881d1008a1b7c6c3836f01560f9c1fc8ec68b972df45958c4b0c3d038e7298f470c860364064878d1de21a743d48a6b12f224e44d88a5113d628dc4e984530d7a2df4595882f0b96150c2fe85ff01ba1d6c29f80e30b621dfa35ecf470c8627ac51b869d13a6012422980d90192294453586f30fae2104247848b0d7a1aec2318ae10bee461c451822506ba0934763820307ce309a3d4ce531e8e190c06c80c90d5217ec49e89b514fe294c4f68a39105e2b840248453108219e433b87a91d2240ec2da8f288d3b1a74007480f9a564af23c6c30b1e8e190c3c6800f10211e36729869d81b203243548a51086f28dc3b88e5f1cb50f662d49200829728e4532843714a5036634e86a907b2036450b81c50475036634e86a914fe28e47a3864313da01244da893d12fa1acc8a085fb0de60e4c8fd877107f228a41c0870f18623174103820d24ce23dc1fe880f1c8648b4084852301b2) (ReplayFast.packedGroup 6 0x2844dc8053014a21e44da40a58d720362050c05700b201f403f805500a607ac4de80a51a021bec0a888e9075e2ddc19a80d7013e02841a7813306da26220f5c1eb014a035c04f80a10df623a44758b770ede04cc4c48571075e0f9c745899883d70d3c1af833507ce2662052c1eb13120d8c0fe89bd067e0cec4cc83af014907f60f5898906c6014c19d83af017a360a0f5c1eb13320d7c37f88eb0ede3a2c1d7836d067907ae1bf833882a3375437d40a596ea3a2a029c6f702a226f402981eb03fa26e404f80a50df6239c5ea88f5169907f605180a510f226d48ed888d19ea3daa0f5c151137a028c05281fd136a19fc3608151137a264410782d313721bcc051809f1192231c3ec81eb1e6609344ca834f044a245a0fec1fd1322090c16a86f313720d647148b151ced0b560a889bd00a6353411284c7087a26641e182d4887b05444de80531a9a089426387d703d626541808b5d11ce181c5d38e29137222ac1ba874916d20d2e5ab801c85ab2d7441283511d1507f61a5899100a6181c37b82d5151607f216ac2a900a61bdc6a682d500a605444de83af0dee353411284c716ba239c3eb8b4f0c0e38a44dc88ab134a1c9c818866f048a26821a5c99102a226f40298607087a13341a584c6899b1f5c0f58a9b132910f60298151137a1ba45a68d4d1b3210f41128171098e265400287d6898f083c051809f049910a64c882d386b2094637e8b151c0905460298607048605444dc86f3160a2664128835113220be44ce80410de23f54266425180a605444dc86f3160a266412881d107f22652128c05302a226e43798b05133209444da86070486028c05289911cee1f5c5ae87d917062094464894f1d161b044ca83af0cde4a4439f86330cca24cc8f2425180a6090c02689b904a21d1c4cc835f05a50d2e11286f71a990946303868f0cce199436986d10d260aec26382e31276362a029c25100a626e2128c34b02a309441a7860704860d7c1b18359133226244c883e720e60be419a81411d11014e1a58251069e1bdc30382430c7e267402084291322074417c86f1099a1c7c59b85290a5a39a40298151124e1ccc5ad44cd935202944d284cd13320d744c4865d1cb62682266c3e7214e4abc3a29157257a066c7694429933a26a41a58251014a0d444cc90a7060a268472d89a48697028c4de89a9065a26e431f89b5133a19fc5ed834b119d0cb637d834b11d109461218251073639da128c0a3013e0cb4112825107371f741a5c88f23b50cb616991c113710b4e37b80a3013e1bf44738b5d17aa09441128607013e029447a863c853f35a452942958abe1114959426d8bf243e20bec2f91fd9045e17f809281830df43ed40b781ca0cb2056c38b0e920b843228b4b19c609b40f784cc800f12ac0b84005816e202c5a783b905da10a439480050b8605f48ea81df12e20a52002cb4f08520ee439484c5016e0a7c01581eb10160bb43b187830f7a1f9c30a882f000a02b4003800903be15341cd4007816e2d3c214829f07721ca426281eb00561e0c3f387630f7a202c1768c3f1e06030408b4005800a02040038971163630fc7824295853e00ac4058b4f187e1854781882f0fce148c2908760815b02dc5a78429053e0ee439484c5005607ac2dc80ad0efd055e0218016816f2e0c17683b9064e2d3c394818708521314428802910c6004c0f580bd05a614e405b815701d60d6c1ab898113de35946ef926b14cd055e5a783b90e5210a426281eb10160bb43cc879f0f6e1d8c14a839b07fa15fc0ab42d397060bb41dc8327169e1ca40c38429098a00a4431801303d620bc169835b01b626047ec929c85a70bb45a78429017a19445c183b9064e2d3c1dc8729030e10a4262802903d6202c1768d651f0e1d8c3c187bd0f3e1f9c1a58f030b660b4a428cb8305da0ee4193802910c6214400981eb10162d3c538897d08521ca41ad84c5030e02f46b286510ec61e0c611879f0fce0d2c29c80df1c3121465a7876885a72d3c7cd80df022f06ac0ab40ad969e0ee4394842910160bb47bc857f1d0e077c8ea4013822e0fe45c183b905a602b451187490026218c4288fdd13cd21461ab8e37139d004e101820f0026279a056cb4f085202f432883b90e5213146b98b1b05a6045c1fc81eb1aca02b44968a210f061d8c3a487e70f3e2144101820f00262792428c53510162e0c1dc82ed10c60c9c1a583571fba2792056cb4f085202f41dc87290b4e19bc169811717060bb41c9852921ba214419380d70abe02b422d8e81229201dc03c906908ca40b4145907490a32d3c214866f07721ca486e81170a52359432884c51ae62c6c0f5880b05da00ac10487830ec61f9c3de8f030dea258c057854d87fa055a169c117169e0ee43b4914d14ba2c6c0a38a52822f045c5a7876910a21d245a7876910a2153401a83b90e420b4c3038c0e90a31c847ba8ce085a70bb41dc8b830a9a00d44848b4f0ed2214437983b90e420e4c2148c0f0cde0b4a484c1170a9a00d43798b4f07721c841c984290cde1da46078a470c0e1d2431f82d385a6199a428c63f0c8629fc42889ec822f0fe45a7872106160e4c08b454d969e1c846b08ce083d707ac1fc89988027004c322838b05c215bc6da41eb83d626e45a7903f0ed226d20f5cb4f12122e0c4b3898d0146029417681eb134a)))) (q (q (q (ReplayFast.packedGroup 6 0x29d24bcc169074e3e7c2518d3312f201ea33ec28917390ace07c82b304320db4078923923de0d1a33dc67d0cf614b254cc5890b0a21242d78576951704b4808852c8103222c0404a878ade274253bc1410ccd26f638f86e89373293c60a8a30936b01342fc8a64936317e452149ad8e0614b2029c6c50a5900ee029803b163926a60298e08930700ec0298982882b00ec029841485bb00ec02982dc934f014c88140b58076014c05a46378076014c31b429780a60a5a2c5c0530b151c3e029803b0e1d1cae01d80530e551d9e01d80530ecd269601d80531929268601d805315e5263e01d8053131d267e029803b14ed26760298be28897014c01d844a909f014c01d884e933700ec0298b209333014c01d8c488f97014c01d87ca8e37014c38d499580762aea149c03b00a60a4a4c8c05324652636029904884e7014c139498980a600ec5cf49858076014c776497f80a600ec4bf49818076014c960497d8076014c7de431380a600ec189487580a621d23e6c0530f9925d6029803b1ea525c60298fa892d3014c7974967807631624b2c0531ab525860298e7e92b300ec0298d1492a300ec4b4494f80a600ec933494980a600ec8c1493780a63f92499c03b00a6494a484c05300764892480c053007631320a7c03b00a6053a47ac03b1fb123b601d8053202d233e029803b1ecd22ce029908e915700ec0298bfc911b014c01d907c90c7014c01d8a9890a300ec0298dee909300ec743484380a63212420c05300762b9a413c03b1cf1013e01d8053009d01c601d805300e1202e0298eea9013014c78947e580a631fa3efc03b1c391e7e01d8e928f33014c752478780a600ec4d34783807634a23c0c05300763a123bfc03b00a63b423bec05300763b62151c03b00a60a8a3b2c0530076390a2e4c0530b91195e01d80530cad1d8e01d8c2889fb00ec27e476180763ae23adc053007625423abc03b0ead1c7e01d875a8e0700ec55246f38076014c54346e98076014c38146c580a600ec3c346938076014c3b246738076014c3c040878076014c043463580a61d8a30ac0530f05019e02980668aef014c3bf454d80a62aaa296c053184513360298c68898f014c01d877c8903014c01d86b50b661ac41fd876510a61204362880d050239ec434448180a600ec2fc85b308e2240c24c8f630b021a2c41588fb24a510f64b0872485ef00ec17b40ed81da335a214ca191cb2283215dc3e70835020e15d8b08810300ec68392dc807f17ec259403d84062afa01dc03b13021bec46f8ba91e7100ee4b2803d007600fc7008970807b014c01e897512fa25c402689850106020401d8901007e15ac4348bbd169e222c73688791a0e25646b28aab190a22fc61f86b6807b00f401d803f08072bec45487f30ad50cfe0628346865b0a24141816502b6128403d42d585aa1a3c3a3873b0d1e181c332874715ae24ea16ac04d0d1e1d1c51d873b009a0f5c50c86b9126e09443a38be71492146434782d3140a0bb42298a670bf23f7c74842d387ce1cea128ca53009a2952126c67f15b507f64768e070ccd00e62e28dea804f014c01380391559014e02991db1116210c931405380a626341968105137107761eb8d8a81431bac31a409f87ae1ba44cf91250e7501fe0af807a80fb0d14589834c80b3077407c40558d3e085c0b7405380aa26e402987e50df5015e17c83e72261015604f89bd009a26d403e805700fe015402c80530d562ed204fc05324c6027c4cc80a11322210442480050fbe26541ba8b03044a131a0a8c5191335028603e805700fe015402c8053176a17e44ce91c1044a22cc2378bc7107d027e03e805700fe015402c8053176a090c200809f132202841a7835d131226740208577134200d44d28403206223dc42188b28143027c4c880530486028474583af07662654052c2fb184e47040f78241057e0e92050c823108601f402b807f00aa01640298ffd1769027e121830b06a20f0c74588230fb239da029c07f00fa016402a805700a6340404f8991014226640fe89b9014a01344de867502a102960fe80a5137107f604f82d51321028604f8991067e027c4c880a100ae01fc02c805500fa014c680848105a507ae3a48e38813f0be404f40a1813e028404f81fd1372015c03f805900aa01f40298d0106a2266412687450e9226f44da867303d5093604f81fd13720d3c0298e3901b107f61ac80a185f2264204fc05700fe016402a807d00a634040fe809f137202841018429049a26f404f89b90142080c128835f06c626644c49157126e035c07f89a5135226841cdc6fb0b521464608424d80ae016403e807f00aa027c4dc80a10406014c6358d00813f014c0508203013e015c03f805900aa01f46808e050fae2df461889bd0147013406c409f80a6027c31f80d8813f0e6c1a780a10406090c051809f049a089421e860b0c12087c4048aea887b1bcc31a420b8dee0d12050c0a11322082c19fc2d513710b4e16989b485ab0d64107825085a73ccc5cb8aec8417082c4de804d014b26d402980a48417028402982d30c7e082a169c99100a6015c03f805900aa01f4680867502a22664554820b80ae01fc02c805500fa34040fec6a9136907ae029815113320d3c1ab898913521bcc0f589a10416209c05541eb8b7a3a745c0415187860d448218e8a8143) (ReplayFast.packedGroup 6 0x1c85391130cde29f401d8a3910622992003c5290ba63bd40b18fa3000e0e9a030c93f1df224fc853860500c2452c37d88e111d22df45c1888f02ea24f451c8a5d13aa299450b8a530d6a0d6c4668e6f05da422c3b2417597ce429c49f8605229648542808dfb00a2191c01d866f08261cfc2d38cb11c8d018630290a7127e10042e980611dea1cfc0ba866f229645ec77c86fb11c22df470b88e719ea2e0c17683eb1472275453283fd0d6a0d6c6e0908b0d8a114429643eb87d60d6c8f443eb99e6391c1fe86af0d8a1fac1f586c10d562c1a1f5d0e3059901865f38061127610441f584a320d2199473281e8807724fc5f390a71df2191c302805123d200ec20992150c3200ea209c3e90826104482346199c8e141441c8b9106e2352a01dc35b0df623845be8e1711d22ddc5c186ab14b228d44f48505041e012441c92b50075181649f87430236429c20086ab14b2299c51a8cb11722060c3578593834e1d8a276c1ad133505ce2ed8aa70ba642640b9859288f33afc55343f586b20fd21f9c2d10c2a1fba156c7a50dd109ae13482ad04d50d2e1e290451b05094607186fb14a9075e407873a81c701b452640c38dea0dd45b4834b174d029617d833502820e92036c06d014a01146fd80c314a602ac51f806d0dea038c4e6856f1609038e37c80c304a2295c5298879149e01b44f285f9014a01144968a3108de1ad4420870f11e23d7c62e8f0f0ec902960618a5300da038c0eb89fb10f20f4405241d78dea02ac51f80c314a628c403689e50e921db44e680490df2094452b892d041e0d5c0eb83f31a1a1f643fc904d049e094c17382250ece331c3c68a4e87e702ac51f80c303ae194437a8a530e921db44e6806d13ca0d5c1078a310092100437c825114ae24b447b8d651ae63eec2a687ed117e3cac3eb87dd16fa2ddc4238f550c0a1e0435b41d794a61be4128816714ad038e37c80c304a2295c03689e51442038c4fd81d725a635da0ebc6f90186094407180ab147e01b44f28a2113f60d441078a57125a28c46bb866f0d161a241228a4f07860fcc3e540e38186294c43c8a4f0d6229440558a3f00da2c9c55e816e818702ac51f806d13ca075c52b80c314421cdc4fd8a31008219743e789cc818701b40618aaf0d56293c0558a3f01c6181c23c816f0d4511e655e80e281871aac52780ab147e01b41c0811f01c611e458480c288f328c403681d714ae1aac527867f015628fc4f2892d008a1abc0a189cd134220241fe86c4873b186469d8dec85931abc37941d7815628fc0eb90a701c5075e03689e514422c840eb89cd0f9e28c215dc30103a21bd4303824517661a5c11e828920c5075e18086b9015628fc03686f5086e0dec3258bcd1605065e3a2838107ce0aec8208197257902ae29a806d13ca1bd437c8a3108a602ac12886ab0a0a1aa45278a510c0e075c4fd8aaf0e5a0c0437884ed139a14cc51083850cde0b221c2cab71e8638aa164c37b06021bd43788665088248e41a341d78df209443558a4f0c0e01b417c836f097a2b7423c80cb92b603ec065892725bd02ae2298535125a295c6b08ab90e362ec4527887913f501b6055806d198a1fd2055c6f903ae3924128406d83ae013403685a70dea0e2c3a29055168a02aa0ebc1d71ac201b20ebc1d7139a091c3228a53071e39220ebc2c9149e075c7ee87e085931bd40eb811b18860ac20ebc2c913f6436c5278a4d059227ec37a8a31070a295c237892d14fa1d2451086b503ae41821c2c6f90d560942164c11b06160b241588a4e85931f84526892d009a1d2452b8a2106f21fd45188b0308de1ad40ebc225109e32a457d406d80da190c52781d70fc101b637a806d1fb5075e7ee806d83ae27ec0368a3f05920134322874914ae28845268c0911f6223c1238caf13990b2652982c914ae1d1451086ab07f2293c662804483af075c37a806d147e28c41c28b2d0c8a1d24882839d149a288452789cd039211bc1fc85ef008a222c654894315f52cb60eb82c914ae07443a28b219c420112164ca5314623f3452641d78dea0e143d98ce314f901b637a8a4d00da28c40eb89fb1886338c5278cdf14a5075e5188453149a0b2452b892d0e3501b651882c914ae01b4529874914422c84527910513f630240eb88f696432ae4518406d8592295c526806d14610b2652686f904a20b2451847e18d56294a289c5131b2e13643f04b1d89fa2ada061c2fb0185066e0cd83ef066d08a637487d104510e8e1b7874507452c5e3a2876c95fb2bf44ec4b1586060d12589c08f213e3fd2584c6f505f60a245d94b059a16010432e4aad955a12624a9c1ab0b05234e469816e8eef01e44a942fd85fa1dda579c21723352bb617c825895d7023c2ad426384c6152c0b74ae7814243aa56dc6ef00a92aee40c87411d462a9a556c84d0de5028637b816f047a0282287c6d10da64b242874aab87f227724bcc1c112b12366307866a8b9327ec7eb8a0e850b0364142458f842e0302232c1890b910cbe2c7832f0a522364255860d08ca421414191a5056e3fa22c7c32f004205a404a830116a512be05e8724865f05a419791fd02e23e7a197c32f02e214a40dc858f12f21192197c52902e2025c5dd858f08ca12bc03b8169075a2d8c0fb90f11afe06e42af8557065e1ee409e8342865f0cbc1a14aa5987e)) (q (ReplayFast.packedGroup 6 0xe341ba89170c5e18b411e8b690476179407183010d46033c2208d2d12de19946a384d311ee23ec27b885f111e2574140438d815a14d439085bd038a0ccc09a823b114e18945588c9311ee23c447d8b11177a223c8108cab0d7a26021aec5350e421bd41ae874f19350d761ae860701b10d7629a81c506660dd41ae823d0dea1c742b98dfb008a0c04860895d247211dc319435d960604d2199c6f50e420de411b86430f661d3c94d8bee838b0ccc86d85350e420ccc1b782f9015a0d740e28b6123822574303823d11ba48e407185e5094e11dc27b84f902a222f21aec36f05f2152c39843338a6a00d407180ad061316f491a8ab923990a06071854913663e948f3426b816605e40aa4103a1b600d2056c535066602b41c68309020607ac01a41038a6a078c1848535151a040c51986f504d618fc2ac8280861329741848a5d0a6a08ec022867f14662a344988fc10d5e171c2e2876501a60eec4f3820d0a61040e52d8a3304d6040c72a426b8a6a00d452c81e31571040e1998749015a0e3471c40ad8a6a4b5c29a826b01c600d405689fd06662b840818a5d0cfe28cc29a80ad13fa296c5e285fb1586226c47c80d70f0a1c9a135c10304d62972081c333015a27f41c08535139e28cc49886f50d7204946738a8d006a29644f380e303c617e40248519233a21745ff885b10c2080c103868917aa365481d8bc3008a254442a40ad8a6a273c1998a3306160d7420280e3006a08ec0228cb30772040c05689e70dba1afa202c33306ba1464056435d94ba14d41358e4101c608ec022810318f102b602889cf14661bd4056863a866714d4511835d13fa101456783330a6a1b3c071440582360d744fe8a230a6a4b5c19989310a6a038c36780b501be0fec4348b0f12d2379a1aeca230a6a0d7401a8a5901c6078c2fc89030a3214d4498919d10be23dc35a83fb0d8a2a2a1aec535144621e452e826b01c60cce11d88a28613038c135c5b30a32304c5194269877a1d92127c78b122507660c981d8848f21a45958b6f0a8211344c2416582ca0e9a110c6f5169a03620fac4550b622dba09ccf2d11e902e61fd86f2815314645b7885b175220a41fd8de70b0602e44b44037806e04e40fa80a914964b3451e86f51ac22ae41408a6908c64b1a01bca3d015207d401b80e283ff08bc33e4139a23204e41278a6e827328f40548a4b027227c48aa81f501c614645038d611fa104e61108a1b06020de41239119061214ec85d9121027207fa123c2472231088653782212232093e43c9140848f07d40718a3d015221e401b42218152292c0fa915501c614649668a0705da358474841f58152034c336836f05f202a401a88790dea443c303823111b900de5398a4b1ac200dc32e41318f061bca054c0a914c1043654b8283066502a60988a69048e02a44ec89450dea28f48e886b5021a28b43a48ce706ea27c40fa804910821eac41f8c5b1bfe04242b5886d159a2bec11289912382281a086c13114d228f435a91d10152014412389d9128a10040e4810d13e2191411082251742093c6a288a884430de437a8b1504d609a48e08220849f04c45348a3d0bf24464363851f14ae2a048db410d83920d740248841110e1f543d5883f1bf218140998c5b0216043460384cd009e093a098c405026227c2271c8ed0a59101612380a9220a0ac2198c4e30d8a49a2098c0a913b2091c5308879140e18fc5548a2d07f2286c1219127066226bc4a28a3d014204c408586e3080a1b84177869d112a2ea45888ceb0c6d1a7605489d90092091c43c8a070c7e2aa451683f91436090c8938331135e2514826861f0c3a1c7c228866f048a29bc620857701c22e4c4c44405848e21e450380a913b2298431f8aa9145a0fe450d80a10dc626bc1218331224e28f4098810d128a1014024889d113e2ddc423888f0ffe2f947aa8df9180e2e1c0294405815227641238a610c7e2aa451689af10f2090c1989127140e0fe450d8a3d026204344a2861d0cde09145378c41080a2f940708786880b1eb43d88b8316ba0c8420288168263012409887b50f5a1eac3d78a5716fa2ea4445869d0ad617cc2fb847f0c3d091e70180a90dea091c4f8870f8c86014490f8956848f29cc0548243156a090c70186f9050a181c123869d04c604d2123ca730d5e090c05489d914c2251437a80e306ea28f45c682471bce04245b4894d0269091e4368bbd19ea222c4c786831e0d045622b861e815302a41c78a69048e191438540a98152045489b83010e1e14a43518a690dea10dc2b78fc70d6229bc6d7896312a91c3e054837b01c629a437a851f110628f208ac37b05f20452054c0a91c6e1bd421b863f0e9d02a61bd86f5086e1c3c0a180a902691c3e2b7916f1c0519a605889688cbb29846b08caa8c3307bc1204605809204c2209c18f0039104606f80e713590fae9528034866719a40b584a91662005a153c67f14b905d60038175124e04048ab4175800e0f9c39f8aa702ea0a9c02b4175800e0f9c39f847922ae023c30686668077429c49f82fb0076444c030d0ab154d00ee17d89270d2a040404983332069001e853893f229624fc723893f0c0a01841eb80070df623a4447803b0b4e2a9c1488175196248520bac93d147229744ea8a6514a639bc63b86b5119a014a01dc93f00c20f5c37d88df1752) (ReplayFast.packedGroup 6 0x6be0d784010cba28c40718a55149a1bec4708b7d069e0be49268a511bbe293c2fc8c5d169e090c185892d023642047d98365141e0ebc4028f0f0e4e1a2c31a41af869e197417c869d141e0f440f98a95035e0752351c8a103e51a7632e82f901c629341a78a55125a1bec4708b4f249a3c3c6f68a5107fa377c527867d8d6a2662136c65d069e038c52a836114421f6c6c9820304da293a32ec0e314aa27ec1aa835913ca27ec0718a2114aa19740718a5514621bec47080050d6a13b62768d228633187418c87268cdb283c00288e104a119765278033141e19660028bd88c8b061449b464381c61bfc52a463b8dfe237c5888b4900a518be1838ba28c5b292c5248c21143d18160b78aea8bd723a444785e11d7a266a040cb730bc202022b0c22915f50e5e1cb8e60802330245d580108a630fe4359853080230f0c471801106521b8417785830b0205e4273853089e3222c47b8d070bda1c943948761097e22ca223c2f925950ea630391ac870b0174135430fa48e4a620bfc5c50a9905164df83a8821b1a146b34027821a009c533410d84860c2c200810d17062384895410d828a19bc10783510b4e1bf408688e111be29a45be8ba9126a1cfc1d783211f221b8417782f10c3e0fec2b38b0f12f618dc4b4410d898a0d4437e88e117062df4107893507861a2c1908f9106520bbc178861f030e15dc38f84471469009e01385a70802013452c8a6922c616b452180e3021a1fe447b8a91017a2a048e4410d804e0134534840114b216b407191631486090c1858fe1021a02f40a2c0270b4e083c1a88243061610040a28f9511ee0c3c5c188e10e4e44ac0bf430f841e0d447c88c2f1aee05fe533804d14d105161d783c314d201345338c2f24e2325a013c02714ca296435d85eb041e0d441218401126a05140c483bf07f613f20a2c30f1f2a208a013ca6504860d442d38401004e05143fd8cf5156e19bc33f84c50d0629a439f83af061e1abc1fd8183176905160138a650596083c1a885a7126a05fc3608385119211142608d0d16e63e5430e86fd03120efc36f85ff0bfa05145338577064a1c7c52180d701b62a1c2b0417f841e0d4412185a7080219bc33f84c50d0629a427888c90fb23f0c39f83af02fd13c610783510486169c55b84c50d0613c20bfc935061e0ca481e817f0c0708ac3e8857689e319bc200873f075e0c3c19486af07f613c2013ca650596083c1a885a7104620943ec87f919ea094c55b866f0cfe13143418a690e7e0ebc19486af030e0fec01345b1892616c42c045e191d2223c78a42d38e8e0b4a20dc4170d92106a2acc311006903ae0e38cd0801302e43cd8c0911f6223c47b87f9078614c400482ef064632bc07545498d6a1acc5314531981223c441483fb078602e4374805d1092160c135816d0a5f0bc40aa444f8bc2064456442498b822242119cd650a5901b67658a250156287c511830b0dea2874227856f00a211bc297806d049201146fd80130c8a21a42b591ff02120de4119808d068e03e42558dc48493288c297806d04922892297c0ab143e113c2b789c7143a2894511883109ca1ad443481bf0026266a227ca1d144a24845118721089e038c3cb883109ca21a45de81a7169e222c3c488270e51113e2278a2518f20114124cecb0156287c47f810d86020cbc29486f504922a046d7915d021a4212227c6f50e4214ba1eac3fb0d6a1b121ccca0101ca274a02dcba91052210435a805b0b0211c4556438d9d924a3a1aec60b0c1203c4945430985f2152c46e42f79782379a0e2cbbd1bcd05463338f8f0dad053e2d98fc081d320a458880b90b0601740aa40c38dea0dd40618347068a0f5400e8d3316620902069d073156502ce53f8caf145102b60a782f68157071405685bd0dea02ac67380b31bf60c22059c0ad0a6a07140558aa90c7e00d407186f519ce1d241ba87210b7a0be40a885ef037a4b9c0598619238102ce29a81c5155218fc01a80e306ea1c846138bd1075e035c81890e711ed02ae05680ab01a6038c1ae836f061616f41fd80e9111217bc75e84070dd240c43ce80b281d314642de8b4f105a322c39284af0b0217dc7c040b38a3223dc47888fb10be20a444785410b0632bc6e580b301d10d761c680ad0156034c07185bd06ba24644ff839920223eec09684318a9a101635a80b8873323dc42f8ca713ed0d7605680ab01a6038c1fc835c871b02b405580d301c60fe41fd835d0c4a02b42de80d301c60fe402283010a32071435c838d195e22244438b4f113222aa1c6c5190dea25ac1a38109048e3aea069c1c50a6a034a055c1c5015a14d41c680ab01a700d411d8879008a034c6fd438d9242071435c80ad0b7a14641c68393080a20a41fe85810b06139c0a983990de61f2432c84311156180c3ab4405815a16f442d88f10e5246541d782f908090e3605685190b7a0114140830110b623c439483af071a27d4202c36f15950e3605685bd11e21c9439482a1110e216c28c89211f4a35cc50e844f0bde069c4d4435d8a3216f429a8c0911e220a41fd85810b06139c379805d04d61b3a199c8290d6a160c0d5899a861314d4022823b01c61464200874901860ebc81888f1050320a42c085830356139c4cd41c5815a071429a80350612038a0e2c0d906ba1c8429a80ad0b7a071419981350dea))) (q (q (ReplayFast.packedGroup 6 0x38c0ad8a5714aa06bc0038a4f0dfe23845a7803d13f60c0c6b9892d14a2092471e806710b218543f785770fa213b40028a0f11d2223c46f8ba911ce2d7420082d1091602140d385f3035a00cc28489e51aea398a181c03d13f6056c52b80e314aa06bc00386ff11c22d3c526892d0ca235cc27684bf06061c9c1e4861511862194421430382b600f44fd8a5701c629540d786ff11c22d3c6b2803d13f6056c52b80e314aa06bc0038a4f0dfe23840028a0f0c0e19bc33284fd1ac20c0c333865d149a12fc5a78d73080224b430a881d07fd13f60038a4f007a27ec0ad8a5701c629540d786ff11c200145078b4f0c0e1c94394866f075e1994333828900fe2e9a25fc15b14ae038c52a81af0dfe2384474888f169e29342e08725097e17b2276c15b14ae038c52a81af0dfe2934474888f09da069c1ca8a3089db038c0ad8a5714aa06bc37f803d13f623845a78ee3149a35cc474888f125a0b2427e854d0b8217b2245c8e1169e131a0adc0e314aa00f44fd815b06b227940038a4f0066038c52a8d510dda11242458c2a82b7038c52a803d13f6100437f88df1752056c37082ed091f4084234cb111335056e0718a55000e293c37f88df08d2294c3548a510c0e122c1eb830116da0e94698807f0cca038c52a846914a6001c527803d13f61bfc46f848b006627943548a5106020f5c1d2828716da2ea4496866f124e056c1fa8c2f002e3cb436e84dd0f064084379448b94a61aa45288ba9000e293c01e8aaf046e0c6c676802e88d311a449f8a3e88d3038c52a8e5908c611a452885fb211911a60038a4f007a181c6ef868f1bd237ec6338667141e01fc5b643f380ca08442e683250c3a04e443e418180fe37a2003c18114ae001c3f083d71b160752003c18114ae189401e83f3000e28fa1f9c0e314aa1bec5188453149a038c52a85f9141e00f44fd892d11c22df4572821104120fcc3b987750f3e1e6465a43f38bf223845be8ae5041e239c5ea8b831656114c1f9804b06b64774616841487e717e44708b7d15ca08241088c1911ce2f545958453091e122c25f8469120210442df84150a85001e00381d58d6229420c0c03d13f619b40718a5514621ad41c9840109d904be1e882fb06760cdc1be821c807b00f452b81d50302436c0974181807a29340718a5514ae06bc37e8b7306161004496818083ab0be41b4803d14ae0c2c2008a4d125a293c30288e116e62d3c35a83f30d5613c40978a530b82253c507899b07a21b8c0d081d50f2100f601e8a510d92294c12888df17521aac52784470dee14542b38109167d02460588756807b038c52a86fb11c22df45a7809114ae30fc61883af007902460718a550df623a444785fb0ca229341f380570406024463287470cde1d042d385ef037a2dc2371c3d105f606bc39080e314aa0dfc8408337147e358464746c987ce362a2a8c3690aa101560718a5500aa295c0d786ff11be0c0c28a86e314a101560718a550a2a0c0c52886c9127e288437188df00a91b8e5d486b10ace293c367c10911dd1b263548a5282e717740b940558dfe2f7c4fd86ef01c629541af836113ca01544e643038606293c52680e314aa24b43648a57035e1bf44708b4f0d6a2af45078ded07fa3c3c4cc46c98d920c0c3078e4914a61a3c33346c98606293c1448a0f07f2288449f87e08d8f37b44cc43038c1e008437b830311de08f40848345069e1b2452b86c7157a283a364c0e314aa43ac28a88708d8f0d3c0718a550dfe238400289fb06d2388235fc6ff11c22e0c5a78d65041e14b495a88f521f11af60d68eba8d3f30f46b5854309821134296871f05e23832165c2cb1c56083c6318ab68c5728c40718a5519d624b452789b91a4611bc35a86dd0a4604243158225099a0d0c1b589e488270c041d2841307591a76291882e865b0dcc180895c80ff0a1c141832d002e127481b807e8cbb0a1c14181a1002e127481b807f240918160d786428c071a242a643f381c629540d786ff16e61c844968a4d03033584278401d967e3fbc00e8a9482c309ec81081f2825f100434e8a4d13ca28c4302820302c242d40be80d7025d05860718a55035e29344f28a31009218141018af502c21bfc4738b5d1ba2100425880790406038c52a81af0dfe23845be892d043a076c0c08d8315c60a643014181853619fc1f941618dfe23a45bb818102c118160718a55035e1bfc4738bd511c22d3c1b4892d0fb644cc50784b11e42253a0d8c36905f2105c0ea81b1012a25341a186f70c3104be0718a5506d206bc02490cf190208944748b771a6e04ba288cbd104da14442ad426d82de2d6430241f38d8a25c20d7c65d035e038c52a89e506c60d7c34e8a3f069e1c846b08a4d0df623845be8b2b03e60ebc136469d81c6295417c8a21139a29344969081225a283c85a84b10df623844748b73169e223c6838ded07fa195a136c5bd181506be07181af147e295437d88e1169e2cac5be87211ac219741a78729075e07ce66c853f0a8e035c9508e9e835f28c432e824301c6293452a892d05f206bc52986fb11c2239c5a78cf503e627341b0826d1442283c0498f0f1dca12c430a87ef0cfe0b345ed41f38cba0d3c69f8fb2835f197417c80e314aa0d3c37d88e1169e49345288ddf149e17e40d78a2106c2273407f8fb30d3e01541d782031315) (ReplayFast.packedGroup 6 0x20a420f85ad0296147c140414b8b5a052c65789c2829716b41e1848b002216b4107820913d627044668530819f351c39389fd0786288a054c9fd13ce35dc5114015802a007639080090dea21e400e874f1886098a052c0090cde091405e40158e42002418086f9050a091496586a502de2114698400984760e4c00a80370156033c0a58009029a27e2004c0a50dea08ec00480a905ee0c041b7833e829b00dc0558a431252001c6b084bb1481052e0528015006e033c20086f50476002405582f713c6181c0a588790c2618fc4fc8f1d0c660b8c70984ad0cca19bc6bb414b806e02ac52384bd0409029600a8037019e08ec00480ab114e0bdc003837b029605345238205014a19fc1d7872711ee21ac5b042058156278c39b89f8829b02ac37a88790c7e27e45208b4d08c60d220a5c37b002a00dc06786f50476002405480ab05ee278c18083472472183437884410296184c332821d0cde1a446bb8fb713f1052e01b80ab09bd033e11d8009002a00dc05582f70602287c06780c30e92137a067c6f5047600240548015006e02ac50f837516d2033c91c83010c1a1bc421f844103d60cb4332896f09a6179427b40cf8dea005401b80ab143e0dd45b4823b114e001c1c989bf174e0ebc6b08281014723c43944009872608ec17b8015006e02ac4538a4513c624a40038d611482394c051800913f221e43588a4281470a0447884ae801330241a888f110521acc00485830b02004405c814d092a08143ab4015814608ec37a80150152013417b851303a208ec0a58b0306f6033c408414b85ee08ec18086f5044a0904143841315360d1c2fb837b0296033e3558226815314cc4b1401589f60c04965823b0a66229c28981d1009a0bdc00383010dea179411080a9019e0dec40880150b52166200ac9fd1482279c5198015139d033e18080ce8153001c8d1824714ba288c4fe89e7151a28cc00a86af0151091e00386f50bda02cc28289f7143a091c60d8de71366042490b4221809a222c5de8d6908c6088227dc4fb06024b2c27e8a790c0e08ec2938d812579149e84c892315ae199227ec23b0a66013418086f50e221794067c3470c0e0c04067843f088213f4332895d0d2a45f227ec9bf074e248c33244fb809a0bdc32544ed9d76290a17bc2f7198a13b411d804d06f20c04723804d000e1bd48e68345044a1aac4da814a89db331452182f70863013469e42f786f20c0469780370156219c520823b1ac224a450f800706f20c0437a8a4305ee3eec394872f078e10c217bc8f7177a0bda25dc3c319a21ad40e384090011122e014802b06510c7e37a80210a562ecc21d85570ada157a15dc04d1e8d09e666282ba8453011450c403f8dfe00ac104820f045200fc46f82790f9217e48e442798a4a149c3ab91c90d6a02e41518a08807f23846ef803f236908a655589de83ab0d5418f418192c21a340e388b907f63d0404340e38bda215c930852c80d70ebc84c840d0962071c29640558a9a313a003c0e314aa001c510818113f6015452b8c2101c629540038a21030227ec1aa805514ae01ac5288c0314a612ec507874d149a24b42e185c10c8623845a78a91025a0fec337852d0d8a1ad452781af8c0e377c039866509d60542035c18113f6015452b80071442038c52a8a4d125a0d5437f83fb091501560718a55000e28840c089fb06aa12ec0d788e111be2df45c183fb00aa293c35a86f30fc617e40ea865100d608a417782090f1e422c13c40a78c1e029a114c0e314aa001c510818113f606bc035892d11c20fec02a8a4f0bf20d5459187e505e21a72035c1d50ca2038c52a8055149e29340038a21030227ec0d788df07f61ad437487a511d2223c5d488e117062df4390892d0d5618a4035822910823cfa035c5f906aa0bbc018820900d6422c60386630697130c4b041d580aa07545274055800e28840718a55030227ec0d788df07f623845c18b2b06aa24b402a8cbd0a2e09ec7c386c50dd21a7c3d280df01ca043a02ac0e314aa29340038a21030227ec0d788df0976283c18083fb11d2223c5d488e117062df44968a3f00aa469c965860b0c12294405786b30de628c4181c35519d61d5c62080310412301c3c341af81c629540038bdf144106060038a21149a06bc4e681c901c629541b0892d07f6060452b86ff11d223ac5b9888f0ede0afe5c4834b036b1b146838df90a5906060d7830b0976283c2e48d9b137e06d437286f7149e1ac43558a5114a62af40c041b58976283c6cd830b0b920f740d782fb036a0d341b58d49057e09041819207093e01548d34303828240d20dac337068e481c0da8e0e84a317d46ae41af835e0db425d8a0f09f606bc4f280071442038c52a905311c22d3c5be836d0976283c17d830b14ae0c0c07f905f12b62af452841af86da12ec50782fb01c629540038a2104a2295c0d786ff11ce237c5668ba907f634bc31543038606295a128c00706da12ec50782fb01c60f745ad833704b2035c51f92bd0ea2246c2d3825111c22cac74d43039ac20c0c39444bf85f231b45ad91448977001c71040258dba185c01243038236038c52a8a3f000e288449681af03c61bfc1e283c711c22cac5a787250d1215dc3ce8cd90a7e265c2a3424981fe458202ac05502dd056e25d8456810b1cfc1d78f6e807b0bc438f4007949a)) (q (ReplayFast.packedGroup 6 0x1d246718125006e26c44f180351486078c00386b509e2343462e8f5f016e23ec44788cd0ec902de004894f008902ce009806d0dea02cc1d180368167028c5238a410166093400340b3806a01b400986f50ae611f478b4013802601b40048045032e02cc05b80130012011437a8037015627e45238d0f1482001444490b3233223943548eff243629142d38607020d02ce05b804d006e02ac4fc801300da07ac03680090166011205bc01309de04d2009c06d0dea004c6738134802702dc7a38e471df201b41828037006a028c2008009008a0bb400983b91112231c67983fd028e32ac0f285050d561abc49a86c50cfe1efc2e085f3129e0a5c0e588f712be1fe40948326816f02dc0e881050862290a0e8c06d020a01348538f46820b01b40048045006e38c400381050d56028c0048045140600143fe4105800e04142d680a3001201144ff8e9514c9041677480b7000e028c0368009008a29044fe8a59214e147c01b800510d2305205bc007014601b400480ab0a3200dc0268745016e297452c8cb30d4e296c5a285a7116902de00380a30b5202ac01b804d0a3200240228ca7165622246558a6514fe02dc50140a3814628bc0558037009a28e490a8009008a04140518a2f015600dc036819789b637ea082c06d014628bc0558037060a01343a283e701ef065c0eb40b3871631e2051ca3300da1bd40518745162e24bc1d180b30d6228d2059c009008a27dc176806d060a001c28f804d1472136c70889e08147028c05986f5071e1c3a059c0a30012011463c826313ed028e03686f501461db43a49234814702cc4f08a35006e249403683750012011437a89c9246a059c3288dfb038a0fac58a81ef000e44cc613851f0b5a12c41d7805b014502ce51a806d0dea339c3558a3880db0024022806d020a03da036d20b001201140598dfb009a00dc0558009008a3ab403680b309dd01b602680b3001200dc1c48009008a0fe403640f7816604d200cc019147102ce0598009008a0fe45128a1d08de2d848e08109044a100a065c1c712f1032654c85ab0b0902ce0e88009008a1c5c06480b3006e35840558879143e291c5af88fb111e3632059c717009a032400381d10196291c2d480b31116217c1ec40cb8e2e032c00480450192001c0e8857308fa16642d480f711162224449885f105a1dbc5b78f73079a114c4f08397143907ee376835c8197013417c80cb25960362065c717009a032429980d90a761bac17c83870195032638b81fb0192181c18441fb8012011401b80ab1d5907460048c6f0089071617c86f512b62c4c1a34135801204d20afc5b704d105363068664824f07c493d40f78bda17bc282922a8187287c2d48a22815313644604011892225da004c6f5060200240088529015236bc5408963210a05ac7cf40a98022002418080c901ee0dbc1ba837b11b602a47cf90850b1902a600880c9006e0c0400486f50a521bc407b837506f60dbc46d80bd0186058c4df834d03f605ac304843b063e09042ae85a701520af438987150db2036207bc0110602002437a85290de203dc305860902d60c049138b5281ef004406480370602002437a85290de20cbc0f48b0303f618447fa84370622049a061c6f515820de400880c9006e0c04662808d068e2d4c3848559137d01860ce83f68023004401b800900c201340af4061802200dc0048301057601840048011006e1bd418080c3057636bc5d9816f029a3bd439f80f70ac6157a0a6c009029a004401b80c30dea0c0415d8daf08f6135c389856f0bca05bc84c8347137e010c8de8b31002e157c24e84cf09ed05360088037057600240e28011006e030c45b80090dea0c046d78ac102de156c8de814c838b004401b80c3001205bc28981d1009a0c0437a821f0c9610dc15d8daf038a2a9c2ad8e33237a2cc40a641c587be1a5c14182b90d960ba2061c009002200dc02680c302bf09e406c40c3802200dc0268014803b183c3174015957a3d1a008c0150022002418086f5003a339c0b387490185007600a8011000e391c2d686f506ea2da4200800906020e4c06c851f1b5e0a044788729075e34c48fb8ba6802b00443908007001200547658e470e9e16b471b8d6f039217bc4458889177a2d3c6f38c0902122d8477c4015802200241808393002a0c4400e414b969e351a00ec0bd000e3ba42d68725003a01d647b81090389007605e86f516c20d1c1bc80cf11ee23c447d87f9111e052c774401580221c8400483010dea36bc00a801d0e32183c03a85a1074a0e9c14391f7029b1bd43ac40a589ee005a03ac0090e42007438c860f0dd60c0403a80a5029a113c2af414d80121bd41808daf237a0d1a052c0091b4a1bd41808daf06f21c5438986d30a1e0abc3bb82830756031c2af407580121bd41808daf08b5007654b80090dea0c046d78abd1766057c32f83ac802b005400486f5060236bc00886eb0c1e01d445885870bca11ec7dc8b61008636fc24e850d09ed00560048b0908262d82008c0090dea00441ba891703d608f40b791b101b1004600483010dea005431f80111a9a181c5db4011800e029400e80cf11f6223c478882911ee1fe468680090dea005431f84370562107c1c9814b13fa24c44f38a23139e296c1e1820f1efa147c35985fb0022188417380b910a216dc213888c8297) (ReplayFast.packedGroup 6 0xfec6cd88ed0252113c3f5852d0b5e071c1e081790a3e160443b887b0ff21dbc236cc890111113e094834f040a06cc0f1444b87f20712220c1670ce2059221fc60b0c120be41b69239217607ea1c0c38113b110ee2d5843a819714141ca80cb10ae0704362898d17b510ee2d78958819714142f98e6f01950446088801685af0c2c1ad82d7000a2762118c6f704610b76464899e80bf017c16e400385de000a067c5c3019d01160538044886f15ec2ef401f8af6007a218c57b0bc9001e2d18006885f167400344298b3e001a0b5c16b000d107e25280068827174400344118baa001a201c5d9000d0fde2ca800682bb0574003416382c6001a0b4c169000d0fae2cb800687b3164400343cd8ba6001a1d8c5d7000d0eb62548006874712ac003439d8946001a1cbcea7000d0e462948006871f00a44c142dd89820b72139c5b318e102de2e080b68007000c139438d9c2e112a172c37305c90e2e3908c0e870f3eec4a740f585fe03d2134c3bb04d10e06594814a86ab0d5462341a986e606a21bdcac702950de633a906e86eb48f4114436fa20e052a1aec5190b610cfe014841082b303e40ac432f884a11d2000c0010c6d0c7e016897c862300ac3e6430980f24312183c6fb02950c161b684be83ff0c1c0ff42f786d64ada03fc28900fd05ce183817285c714dc0e842d79ff208a213fc27f03c50aee6f0834f05760d5416b8a2505c628a437d88df175208dc3548a2705ee04242b5846306350bde11b834285d31bec6588b9111c223a42e185c1169e223c77181a70cad0b8e6f082bb06aa0b5c512834f03650b5e35a82bb06aa287437d88df17520d6c6918c150a4606b44b442bd834e266a15dc9f705760d3c15e89ff1bc20d3c6c98388857b34dc69142bb9bc2089411b8ea113ee11bc37d88e711be2b3464f42b98b4a001a156c6fb08de237c5d48f3f0d6a0ab20d9c641036503d603d80f522f2464410e400980123d22158c0090c590abe0048aa4834700240d1429f801210a2138c00904e1008e0048022852f002490942818012367a13cc0091e15098e0049114849b002486942478012373a122c009085d0906004914a847700245c242278012320a110c0092225087e00489b6840b002470d41eb80120e420f1c00913dd075e0048a5e83a300244a041c5801228aa0cbc0090ea1059e0048a6c82cb0024538415f80121d2a0a9c0090e99052e0048a74828f002451d4143801215e209ac009149104a60048a04824b00244eb41178012299a083c0090c8d040e004864e81ef002432640eb8012297c53a8a490b7a250406783f9045203ac0038103078a03dc03b84b1094614b466983d514cd04161fd86c48207145c2de872919a223dc47881c90382217c5de8b110a82159c796896881ef002420092731b9d03ae28b85bd0ca21ae41fd80eb115623c44438ccb0e5103ae00485171282120206cca070b5a27f2067c3c701d502de344814b20fe22247b240b39bce147c05d8f250fe220ac2c140ad801229d450d83b113e102ae1c686328147054c3c1406d817a033a026c17102c90116333807f0cc900de34988c4806b002453a901b0ac9004e14382d6801f02fc24a849301590026051800700da003c05590a7006e00d42d68009008a147c0098869169e20b46ee8b1a8027004c03683810dea028c0038de70212253201ac00f002601340a1854b00da0e0417c8e9712b6023c21180a3000e00d44988a5d139e1abc05b8bbd0166379c2ff8636816f00d4036800f14ba02ac8538037001219fc35789310146001c02288f70e4a37b40af87268167013400780130012050c2a582f900da028c003851f139e00d452e86af1d2e24c41c0895b011e108c0228bbd0fd2379c17986368147028c055c03501b1028e009800f009a050c570806c809b003c02680070a5202ca026c6f500da003c0518037162e0132051c0ab006a299452c824d014502ce01a800f0dea004c0048f470bce02dc84280b31d0241d48df8cfc816f003c0368013070201e494a811705fe1232059c00f0026472c00490af135502ae01a80ab048618943258625006a391c051846f0dea01b40098b41006e189405580b30092090c01a8009008a1aac49e884111e220fc23680b71e8e0ff436283eb1016001c1dd8b1a816f028c23780130156090c3128035177a0a7c1f580d8816700d454e40ab815600d435589ec815702ac00780350a3e001c38486ab028d02ae00991c1044a2e64051404d8dea01b41d18012806b00d4026803700da004c1c081250e921bd4671800f07d6059a01ac0070a3e01b400780130702049400386f5009a00dc3e1874919c61ae41858401006a274452c89350b5a059c27881c50ca22ef458a827503de22ac61388f121bd00d603686f50026003c1c0812501461f0c3a48ce3038a2c541128b98801f01b4009838100120114007804d024a00dc01a80ab000e358445389291482477c4348bbd169e20b444584b70ec1003e0368013001e0f9c3a2830501ed003e01b80ab014602cc007867f148224a40098009008a1abc05b810313c60e7408287271f7609a2082c0a30012011447d888f03ca39b43b240b78166003c01b80ab0cfe290467f8ccf216502ce03686f5002602cc05580370ae62342059c0a300da004c1c0830b0802002402286f5125229044e580b3009a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd1c37b91fe808309641b68315001e31b42ed80ff07de0f741c8855f031a0654732813f0686095c02044398d2a176c1c8839d085e36dc8614259801e31b42ed84b107ba04cc054814304da076c21c86ff11be2ea422e865104b228744e3851f1bce2c44675800084b3237c5d488e1105a09f412c845f89d235a222ec8df175247fc3bd88ee8873176c1c880110bea156a13ec3f9138909661fd83f90de621346f3810b12fd00461c880110ab5069658f86228347252c6cc418d800e3aa4214417b8e7a063439f417791c220b428f817b0b0504ae264812080230e4425584a90aad003e576800f03460044553869711a6176c0a1845f0ab9004600781a3154e177409581970d2e11e40478177012e18347e788d3079a169c09980a905f24b2c37f845d11c2110c416801082ef18345598e89094e09f400b400f95da068c2d3813301520be438288e9111e003c22285550676080c12c85ef2222178a007c1a311a6003c0a1855c801f068c553829111a60f342d380a902661c144748b771e6e223c46f8ba911c220b41858439192e3ba42f7851f1bce178c0d28f31016616042c18493001e05dc31a8a891dc110e617c86f7093e1bc212cd11114b5068e39f873d15da068c27f81968347050c0d14133838a04cc1ee84a2826709640e280a90bce051c57681250d1e075c39f81c90b4e2a9c24185ef03c6222c02487af02660fe406b8b7b0451096612c81d7038a2a9c1f68aed024a072424181e304e2169c09382f9015204940eb8147009217bc4458d0d0f5e04cc06b8ce884b310e412c84a488730a140a18605103204040d1c1a30ab610e44894605824212922fac39d0955179e0cb812a8bcb0e7400345d9995e04922ebc9c906c22872264c73d031b20640cb40a9869e0634264830f0bae0a942ed8051028609b4054822f042e023417b82650dee041c36690a88993175c2ed82f9069e0c5407f8aed09920a9410b855f08b248e406a8195027e095c1a144c98bae176c07f818d062a080c12c807905f20d3c82b85d90d3235ec2af84450992177c2ea88e122222df49598a268bbf0d7c55545d98bae0c5417c80ff069e256c0c685db040608c42ec855f088a065c0958c970cc517662eb82f9069e0c5403c90571af5175e0c682f9069e31b45768337066a040403d821b061d13fe080881884bf1b4436b825f01ed0a9637384fe831b07141a782f907f208a41ee8259193a3f5c19b8335137e06340a082a521b23bd400445d58df607122e9c23d16290ede1768f57076e26341fe86af0d89174652d812714d60c2c33791f90442169c86545c9946e289c49c8a5b032e1ae40c045b18e72425439d45a593aa30e44e945a394f6051a2d0c077124e181c2a7459f90e6369a2cec8df0d6640a44cd45999d02157a2cbc5cd0b2b18d44404591875a10ba1a2c02102e21bdc11e8345069a0dcc08c44978cb61acc24b42ff85fe4294047442b8dda183c306842a8b1b0e74335458782c615bc56c816a8adf0e8c0a643ab87ee1bb4306816b0755153e1ce866487ef0a0c8d283f70a9d05760db815d085e45b42b7457b8b7e16ec1e78635102501360398607014e19941d683a3073a005c84e804c8af335cc2e18dda8a77181c29d45738cca15be1ce807a8adb2464503867f0a95159e89485ec8ab3186c31185ff053a0c4218ecb7d16560c6618e8ed6833f2df45a7831881df058c483819f072e03bc14cc3a3000d084e14c8965059a317422887ed0bfe084c311454b8a0a1bec41c8d0511c2170c2e08b4f12ca0a6439344218a0a281c0af86fb107223841618b4f1a82108229dc3ad0cc914de2d680808a670e742174531872a0794295c6af07fa1d8a294c163000d149e37d81e51722237c5d486af1d7606943b1451386160d6413f450f86b635ba286c16b0851142647b893289fb08dc01744fb8b022f2c2f744ef8d52059a26dc3af07861cfc0a541918806064225fc16b000d12b6588810488eb14242f644418dc209364b48566824f19bc1268441095a08a409387471aa907c61d2891722ca10646a48bf083230ec403d4127895a093433781670cee19e423a84bf05d608a40b384db09de04a409083dd06da3f5c6cd8191066a0cdc0a0812703e20c1404a80c7003e0ec2277c1c50dc2075c0e883fb0d661b142969287165622246e544db838a0fec29a86e105d608a40eb81d1024a134c0948c1b0f321acc37944d387ba3f5c6cd9207066e0cec1b58140897f11d40b384bf03ae16a42fd85190fd221dc65b44bf88ea059c220824d0cf219dc2fd81d703a219bc28b87e9111612fc0e283fb1b96138a256c66f02ce09342208475095a17ec00486f709a604a428b87f10fe63aec08483f9167e0712269c6790cee17ec0eb81d10d66145c3bc8b3b250e1d9225fc747097b1cec39c83b1127512ee1ab8124896f16fc79a44ad88960bb4169812888eb11041268135127e093409a847509021292255c42f2386001a254cea91876488421444a5838a128e1fc8228892b469c246c60b0c1203ca240c3cd07220c040b386b1022e469c305860902d62d4c6db842884b30c041ee825888fb071465781d68383071c0e0805288eb059c33c867708ea194c35981d7038a07441fd88ed0a5a16bc2c2882d11121caa23ac1670ca60024126844b0452075c0e284410cf219dc33881d10292) (ReplayFast.packedGroup 6 0x2e0c7c381d50ac2002c01e425785e20c7c386861e849b3104296423f8a3216d493f42398bf62912117c927022201e493640bf8fca1bcc05f884d128d080626184c516dd076622689bc837717f419f41b784f62b4a0cccfd721b6134c0a0857082f72df4595882f0e1a2b920b9c6ef053203e2048cba90a2e33ac75d92191512024209fc23702050446493857281fb08dc18d40f782c6241a01bc0370d6d03ce5238a6b0bf603ca00cc61d112e0062079c6fb11c22df407988cb0032225c18b921881e703cc3548a3718322912079d181148d03561cb850c807b0bbc01e40c78dfa237c5d48830815f075c09281c903a2051c7a081c90fee10ec206405980b2463a054cf4b15bd00fe10486628017002c2168850804f058c1d3400f801e00fc01384a5072205bc15d86ff11be2ea46b4920908c611bc63391c8804f00fc0b786e7001e009c0e2812901520d3c1a8808d03c502a6013803f001e04a40e2816f02e6095c76d839102de1bac55e81270012028447784490d8604240f184db1bce083c0458868804f00fc1c98515001e0aec37f88df17522c44810867310360ffc01f816f0722003c15d86ff11be2af45d48de7021202a43738d6908c623a444781730dde14540ca8239069a319c76d82251a9208bc773859b0e6603dc9218e1f1732009c2b340a991de3ba202cc96300b21bc2052c9a518821acc29681c10b5e17ba042c5ef1bf2165a01fc0a5094a02a4057868f010a029400782bb07121bfc47088df11d22e0c5d4888f161a48241168e6f018e00fc1908325075e061439f85a7154e3af42f0829100a5031e17586e105da4b2c8f040af810a02940078535094a0aec1c486ff11c2237c4748b7d17062ea44478b0d236a1acc90485fb188202bc2d380c7023608b473785ef0bc2000c0e086e9109245c2063c2591bce147c6758f87000102be052800f010a129415d86ff236a0e244708b7d0bf647fc05480af0ab6157c0a184450c3e083c1e98377036502be0528085001e12948ff83890dee02a406b83ed01fa12340bd84490de20ebc1758b7e810b02141e680a50152003c347873f1a2e063c1f882a9027e157c2ab84ab02860e8c079860f1255021605284a5014a0f3400881430152003c15d86ff11c22df4042855f088a3a040c6842f036e17a48ff84f504ce37ec8b48e7d0c3d021600782bb079a00442a980fd103247fc1c486f7091a33c404240a5814a22dc05281730bb617741e685a7001e04440e2814704e2075c28f80090602469c304875f015e031c2ae8143023648e406a81490b0621dc4168bbd0fd222248138b8f0881031e24a80c6822302941e68aa707be169c00782bb0dfe2384416851f0b0605245d340c79c661e2c43f40a58152003c063868f0e7e42641f0812308622af409e8171014a156c2af81431d02133c83a8cd3050e0e8423d80d509ee0442052cabd01e6029209ec60d110902960a181d91c661e2c7b8855703763a04267907519a60a1c23d80a482470e742c38006818f048c004813d0862469c30480c70ab6157c0a18e810ebe133c14740c7a34e182c30486f706022f5c063834d047e2d4a09ec4810247003c15d86ff11c22df409e84310332156c2af8143088a3a0408d82010e7e0ebc84c8459099e0a3c64b8ee70a92093430f831702450a3e18091a70dee182c5b19239069a08fc31880a4840311143378563234e325c30d4199801e035c0cc811b01fa05ec1d784950a9209320ccc0d7001e0aec37f813d11d2223c470882d17062df40548edb07261c840a18e330aae111418083a7075e42641f084b108b21ee47b88b53015e02648b3846b192e3b9c2a4861f0c3608442e483230ca61b84428413d801e0aec37f80a9027a20640bd90990332156c2af8143088a3a040c68eb5099e10bc1cf83a102d647b46db8c67051e08041018c970ae90a3e70f80f70da908061178377011a1b941004199827a05ec1d7800f01ae066408d828f1d02063421781691b6e005c26e8495049b0aec37f88df175223845c18ee706461b84178902104990a3e0cc811b0576125477486ff11d2223c46f8ba911c22e0c5be86ad1cae15241fd859b1dce0ab43798f6f14c60bc41814199828638cc0c68556827b058c0c6855f0aae03f40a140a9832e02a409e8aa70bba033414782a91d12181c550413d8152065c007813d051e1ce468b82b7124e06642af845b0ebe008421a907515423c7c145413d801e2412054c1970b6202a45538f7705563332054c197190e157c26b80a90aae04f48708f4703d2469a054c197001e050c05483cd0bb60fbc066828f09aa035c1f684a487df02a42ed85dd154e050c0cb800f213216c426b82ab07de15743af91a71e8d0fbe719878b15fd02a60a18197001e156c2ab87390152249c0cc828e87a70f4c09143ed85761bfc46f8ba911c22e0c28f82591bce2c449048ceb071200c4000425984fa271a12bc16f157a0a120c7c199031e157c7408006849f2df46f38d690a3e361c58784671f0e00042d24195872205bc6f386cf002904fe740875f0cd504ce28f90210b060b2425a886f0b9d02a6695824e808306342af400f801e31b42ed813304b203fc1f683dd01520be41b686ff11be2ea4020869508721dec0f483470cca1b9c2cc4041815204cc00782590dfe237c5d4836d05f20f740208de70212)) (q (ReplayFast.packedGroup 6 0x3c0ac817707f216a428c83fb010a102401b84e709f504fe2d4851911be178409f41778196003c023806302420d7c0ac8519069e279c6ef8a590bf21bec4708a8d0b95056634781970df50486065804700c61a3c32886b9001e1bfc46f83fb032e14640ac822d01961bfc02380630d1e0f7409085a702ed065e470882d07f228340908d9b0b4e05245dc41598b5222ac1fc8084827f0214455411182b217a2065c0cb008e018c0e281110945032e065804700c604445048a23001e04fc51286fb11be17e435a88e9111e238450f89210d720472065c04700c6044400783f9045a0fec48e8a0d01960aec4f986ff032e23845098b2b170603cc2fc86ff11c22df435a8235021e1ba43bf803d04221e8a065c11107f2032c37d88df175249120cbc1110d1e04fc2b780f925960e5c14f846318cd032e3478607088e19941f583d924da01dc06586eb045d04fe34786071bbe19946fd839d088e0f6493641118d1e161c08883b1073a048c5aa839682230c0484c83a6821f17e437f88e10d6a08d446587df0de503a62dd881e810b16a420283fb00ba01c444488e1216d01c628c8b2b0109018e0318071001102c6358816680e3018c00781350a2e018c1388167024e18940078135038a011c074812900e221a48108ebb101a0fe423186b3045219cc2278267060206643d381e30236043c4c080b1166501c60e281d71b9a2df4417825905e201c430e40e9801e07141fc813f0451038e5be80e918822cac2fd82350f3e20bc178831f0a860c5c88840a58bf619e40714085905a15041358f7280c71bec03180470d72003c47088e9165620b44478085143e288c51380c306ba3a342f685e10661021646f806307f6011c35c800f010a291452d85190b52218c455408591c220b402386b90d6226943598855010a0d74052811114b10296474888f11c22cac2d48e8d08e9021635883f911d2223c4708b7d001e24a45208a43141a04fc4fc8a2f1cde0292031c0631cae1bec46f8063001e011c35c8c971c9e3ba40428a6311d2223c5d488e116563e1428b8473081e37c4095c3fb105e0cc405d85f3039225a2042c8e9111e237c47086b30d6224d41fd8dcb17522cac5be84ed0a2e0212031c0630baa018c51385fb1446003c50f8921008e1ae447088df11d2223c359811d97522cac28b90211d7620344178df10de6266c17a82f3012225a44ca8331023a17ca031c6fb0256018c46f8625008e1ae40cb83fb04f600da0cbc8e1165623a44478dcb11be0fe45d48b7d008e003c2fd83fb0d6623b433987a7032e0aec0f581b705d642320f5c5fb02363aec84680bb021d06de46f8ba903331bdc75d880d0212118c1a3826703d5065e2fd8b6721b604fc4ee912f1be20aa429680e3841a1872042c82f1be202ec15489691832072419885f280c704ac0078a450df6003c023872111c2237c47488eb16fa2e0c5d4888f0ede0fe41fd8a0d0d6619cc3d3813f057627e447687eb0d6617ec49486250d72310407180851e7e118c13389e321221d6c888806308fe0cba042c1c9191a02140c4818708d904fe18083dd033104ae52d81118bf61acc00792d70df61bdc0078a41008e238446f882f17520bac1fc83fb1d76203450881090176118c1a3896904ce046c26981ea81d3311412640cda14643cc0c840cb876214ca023c0cd0196059435581170c0e003c09a81d7038a0fe41148301004e16a40238146804f4a4408883e1004d032e06580e91d9503ce84d928681d3003c06580e90576391c37e88e116fa1ab426f8ef901e6032c00784df019a391c0cb8a6510c6482c50b8a7908060ec484c8bea81d3032c0668197001e04ac26f90410b4e1bec474888f1d7a0aaa065c0cb0dee003c50f86fb11be2ea40668607027d032e09580cb01d20a1a014c02d005200ac803891881d3189437d88e116562d9c474888f0d5e03a4341828e81d31bec474888f11c22cac5b38dcb11be2ea45be8b730d5e0fec362869301d220f40328517101a0b740db8faa85571bec470882d20820aac2d383fb07f20e6c7b9838501710aae8208403076231b45f540cb801e0a1c09580cd0c0e1bec47388e907f233d44478a0d019628ba147c6810d7607042f940cba5221abc4948cab1722032c2d381bd039204444e583e101dd0a1e00780cd0dee291c30386fb11be2ea409fc80d08c60c6c09f8632836f3ac4562412b94ba003c51180cd032e04aa02fc0df00bd04ae3578a4112624b5c1fd86f30d8a04ac4c68a8d137504ae37d88e116fa28cc4988c190c9248643c185a701be41044fe40e99b96140c29640cd850a03a406640f396fa2e0c1aa8b2b07f61abc11a86f30efe1f7c94340e9850e06dc28c8393032e03cc2d3812b051e0aec37f8ef11d82328c46f8ec701ce0fec074428f87ba1cea095c0f31a56136409541b7832e03cc20183b121321cec095c0f30b4e0a1c007866f051e01ec15a909905f60cec6488fb681e70a1c0cb800f025604843a083af213212c415d86ff11be3b1c77888e11706122c5958b7d01e60b6428b8bed055229ac1aa81b6855319e414cc4ad0a5904ae143800f0cde34ac095828f9d8e03ce15d8ef10dfe23a444788e717aa33d44708b2b16fa385c28b8bc51b0e03cc6f88bed12ea32e2095c3dd02550a1e0078e5284b32df4595882f0e1a1882005c6e9105a) (ReplayFast.packedGroup 6 0x2ea444783fd0d5e137c35585271301028e08d84010df6237c4748ba9111e028c064ced509f9028e2988a2e812f011c013805f012e002c2808a0d0df6237c35788e9111e2ea408d84010c4a149c35e8980808f009c04b800b008e37ec0ba80598016354411b84fd0dde03e402c918f058210d455390e0808f017c00580270df6237c04b86af11d2223c5d488e117060dcc2008721123a27cc3558a131336011c0d390210a2639f46fc86dd0dc221d46304097801610041c980710df601fe35788df13362ea40d68de680bf009c4fe807f1422025c37d88e717aa23845958b7d148224c408d92d714662a3465d92190c9226ec02f8064812f27f403f8a111bf6002c1b986fb11be2ea43578e41008f002c37b8607008e0f341c885a121d64b2c4b1893b074605cc217911d02ba371a023c51f1ad2011c231918e80ff002c18080710df6147c46f86ab17522c440238a5880e3002c1eb8b6d060234c4880807f01c9009e038800b0df623845be8b2b1706009c3b8809700d637ec01480cb00c63bc44708b8316fa01ac0148b2b0016100439086a9073227ac1fa8c89041e1b7c68487950af5025e03880270ee2002c7a380331cce3bbc04b835b2011025e37d83fd0d5e23845c18b2b16fa00a47298e450192038c4e9402780e21bec4708b8316562df446f800b012e01ac6fd80290146032c1eb8b6d060234c4880802700fe039404d84de81cb058c0b589270299032e0358e7d233227744e289f3195a03940f5402791be002c1eb8b6d0602032c04d80271395032e0b180ca804f002c18088df0d5e181c5d48401133609d401340a397062df40358029139e27f452089e701ca083c1fa825d0dbe06dc6524097801601c437d88df012e03dc05140c985da39140728ffb076a1df2051c6fb11c22df405186ad01461aac0648ef906b62742064c6fb11c22df459580a30d563be426f80c913a228d407283b719a903de00583d7060203dc04d886681470dc437b808d0c0e00cc11b863d1aa213f47a58fff1b89025e498812114810256005837100660252038c1f5014601c403591f91bf639f462b407180e204cc005837101461dc437b808d0df605bc474888f1aa213f407c8ff51b0e050c04b85050bda463c2d3873480e3028c7a381f501461bf446f88e9111e2ea4470800b1aa21bbc7788d87028601c40088557088a093a099c50f1ded025600586f7046e181c58a816f259643ac04a84fc8147028c0fa81331bf60836357800b0802266c0d38b91141504ce0fa800b026605d2000c6af07fa1b14355800113a104ce0058d5109fa03e404acff5012a016637786070dee0162064c6af0a0210046a884fd01f23fd40d0899a814707d44fe8cb31422273c29a8721028603241ad86fd11c22e0c61688df175220b449884b3026609d405182c883eb042c0fa820d00d507d6085820d0dfa237c5d481951e8e07d48d385f71dde1aa42e88c2e841b002c0198f468217002c1eb8d3102de46c40ba401996fa28dc00c86dd2431032e493800b0c0e08841d883f700f500065d488cd0a3e379c4c68a89021600044bd80ca813714642d4809a83eb1aa44f541eb9a121b7c0dbc293185d066600582fb152a42ac903812e832f09d44cd417187460ae20acc591085205a400b413f941a306450540f782b2002c1eb813f1dea03dc1cb415980160f5c20183b1124e01ec14182db042a0eaa09fc00b07ae1cfc77a8529074619840b8910082431bec4708b2b16fa29744e78a33151a27f4567854705263352065c7830c3503261e683910aae156c042ce81095501c62d38cab0ee101ae917827e80cb150c2c580df11e9018e52289f910ce442a023c4012042266c6a88c78804b291c72c8cbd09d206b401b400f867e0094192400b801e011c03180cb010a002c0e281350252075c0e886510d7203242518301072616a428c83fb00e220844448ebd0bde17b4082840b066201940fa885b01361024035407196563c0403840c98b521464746885b10c22cac561888907f63af42f78e6f115607042fc821115c901c659585190a7e11347c380708017003c04280cb008e018c390800a80bb16a4090400b85761bfc32886b902b2002c50f80c30241002e37f88e9111e23844168b830ca21ae41fd83f9027e27e40058ebd191a17bc05c8037038e101c02e879b0bf203243708a9f064503262c1852f1195002e35c86510dfe0fe409f89f9125223a444788e1105a2e0c2d785ab00161b842bf857d03aa03242a6800317e602e2005c5ab0b5e1bfc1fc86b90ca204fc4fc892907f623ac3b788e7159a23845c18197148626c435a840511961e6c2a682f11ad60efc00582c524e9065e37f88df0ca21ae43128177962200da0acc2bb0dfe23845c18b2b1262288c52089fd07f614647c381591d82150429f8949089a3094038c71f0f7601c20acca2307f2290415d86ff11c22cac0fa89fd047e146451183fb1262239c5668b8316fa1ae40ac8a590d6a10142a6800b042235ac29e899c82b3239c5ea86510d72189401b84871465021604281c50946032c0078085026a14640eb85a905f20f7404d885b110e150423e80d725c20492042c0cb008e018c32886b9001e021450f8a2301861bec090c51911c2237c47485e1165620b4455888f01d214fc2c086b5084e2ab2042c1210196018c32880470d72))) (q (q (ReplayFast.packedGroup 6 0x32e0008a07123227f44fb85bd0dfe1d54229864911c223a42f080bd0d161a2460f86dd0a3a146c595888f112e151c75e81851332013c4ff8ddf13b50326810899a812f1ae437f88e116562d3c5c180c91aca025c585800f00af015c37f40978dfe238436f86e1012d032600086ff11d2223c4708b8316fa25145348a610bf208d4064810f105e422c0d385e10f3e37e42df852c81931004064400f8dba17fc2fe8039001d032600086ff11c22cac5b386e10dbe23a444788df012e298413d811c81471714481409f8796171c073816c812f2df45958b4f046a20bc6b28f9b04ad0256433851280971bec4738acd0d6a23845a78d6517aa11bc03785210a462bec37090e913321b1448484cd00e21dcc1ad804a81231f942b0403f8a42148c01f407187963d6c60f403f80ce14b441b870308ae00fa037c6fb11ce2b3446f86b511c22d3c6b28ba91706232c7c3902105e21f944cc85690ac225a4107835905cd01a60b18059952e161a023c05900d217e437d88e116fa1ab402385171f0d01a649a8a350a2e114c37d832b0c92486447085c501be2d3c0bd88f50465016600091a1147a4b3453485f902f62384183405791c208d4023c6fb11c22d3c6b28b7d0656493c296879f11960bc418f8db30cc5007e00f86fa807700048aa8a1b10e62bc2013c00117062cac5be8a3d259a08d400089f1224e261c7158ae51dba41347c884c505420cfa011c6ff11be2ea4810863a803f02d447040118002292c05e8239185e278c13c890f078628344338a1e801710bc1d180d48003002c000801105f20da400f800b0e8e03344c982d30336136421b401f80160f9c3a38dd31575004600580010e8e011c00883d716da0c0401d809f004e0dcc4df88a1069a457c20e81f705be0a32008c011008e008c00f800b080237ec4f98a150a261bf428f859c808f008c0058001127e00440ee801f23ea007c00584011bf627cc506851300b1008e005800105aa04a413880110002002c16a81d70e8e008c1148b6d060224fc04f8149026a009c2d483731772049496788768047004428f800100160b5400f81e3041e049c2cf401180460006000816509de0004023801f0016015c1f3816500221aac08b4047800205942778001003e089c18081d702ca01c40818147008e141437b86071cb604d46d78ae680b316a42f586fe803f007c048805900d2008c28f806f14b2290c2d48649146901be00f806900b201bc01180911dd2218c727409180160dc4170864100161d1c048893b0d321b6c39c409180161d1c09b406f803e1a3c037800b05c21d1c36b84eb1bd2421c37286ed0c1e362c7c183e9051501be005837107ae2f82034c01f00160dc403481b3022d01a6005801f05aa02c202cc00b127e007e00f80478002090200fc001050a002c019801f00b2025200fc00b000200cc11481d703a2059409a82810a2e011c595854301ae455c09482ed003d011e43480c8804f002c1eb81f08047002c3a384bd0d3620640c88be8803f2df4595882f1be24a1c032401186d20be402f80a28003000400581130021006613d809105450046000800b13aa004417c8369004600644f68363003e29ac7988515226a3d1c08f8c98803f0004008800b00ae00641b4802322ae0f9c0518a650bf2232c28f80cb22690066005801100ae0f9c241800106d2008c10190db14ca1bec2fc92bf11be1f24337873f154e44d2008c00113aa297449e800b08021c845018c1706b6238446f8b2b170620b45d4801113da47ec6fd820f16da0524719801914d6098c8888677088a21d4370801f148e06542af85a717720f3200fcc1711c22cac1ad84b701c50066038810b11ad004600089d51406305c46f800b06e2008c00c8a6b0bf61f247a38033226a147c1e6814300210066005800106e2008c501801914ca17e446580472269006600089d5182e2384595809514723d4452340018016007c1f3802715da000402b820322ae035c37d806911c2006452240278002007c00580570406009c005801f00ae080c00082f900de455c06b83690dee01a44e989eb0f8e361a037c00b003e015c000820321b6009e0348f448003007c000800b00ae455c17c83e716b62bb44938ef5004e0504037821911b2132c85f406f828203c410e860d00f219ac21b83a280bf025c4ae402780160f9c5ad892700ae455c1828217027a03c2000c00b003e0da402b915707ce009c02f80a31c8e1bec47088df11d22df444786ad07fa1abc37980010196481c072806f02762c541a184030dce04640dc842881cb050417c9005018a07a433340cb80160f9c08083cd1de9028e1b482f90362489c86640978c0e050433381a32009017e013800b003e455c06b90db0df6238446f8b7d16562ea435683fd0d5e1ba4379883b008e1aac5218517012220342a184251f55011e0ba800a804f007c013801f05f2002c02b814100760834508403ba202002a013c00b00ae085c86d8501001600ec0cc401f80be011c013800b003e046c2008d87172232c40c1852a803f011c01380970146007c7a340a3a3f227cc73e85fb0ce2144c630401f8dee002c1b983d716da0c0417290c1122e344c0e9823d2472182400f8397234d025e023800b012e011c7a340978066399a02fc771008f009c005805f008e025c6fd80a30236100437d88df11d2) (ReplayFast.packedGroup 6 0x34d200ec00113e2100400e8056811300042288a3c803b000437e88e716ba27c40078291076a07b41118a1b044a00740b791b080af00040c289450c2a205467983ce808b00e40078535008a015c344868b0c4a1bf447088eb16fa2d3c5c1882d000a1dbc0e780290c2a153429687ef0f821edc04e83c318120fec2d686f309ce028c04481cd1efa055456840a3841e3224190826b0dc2162204ec68b0d121bf44708b4f039e15dc41a86150fde1f4c4738b5d17062df404b89de80af00040228039001e14d44f89127145a1bf405688e111ce23a45be8b83105a2d7444780a3013e027402b81c700c617ba051c4c3098a12e430f86dd0b01027e00086f7145a27c433782910cf23da41118a6f044a0074303831b200608ea02bc6fd11c220b45c18057013a0f04644832102f21b842c1409d80020fec4a284e312c1015e000894500c6015a022c4010072189400785350dfa238447388df16fa2d3c5c18b5d005201140e786750d161a2430a85770fa61fbc41a8065012f083c168824b0456003400185ff1ba20452032c62500222782022c0010dfa10040228dfb0bd62982022c001224e27c437e88e116fa2e0c01488e716ba20b437b84010cde13140318dfb143621d437082f100ca29bc4b08607014e0114039829b0cca4814125849d0942089400b80430eb90196359865310a1018e0c381890651015e2ca85ce80730004503800f0a6a00e433f8a850dfa23844738b7d169e33d439383af0312015c031806523c61aa404a8a0080cb0004503867f0e4e246401989f300ca1abc1c34065800200cc4f98a070776100412181890cfe24644d386c1042627da031c00111c22d3c48c8a07119e16dc4f9803313ea04b403140578002281c01c8a850cfe1bf44708b4f0e4e06244738cf51232276c02b89f5025a0434031c6af00b1015e000800f0a6a281c48c803913b6006c33f86fd11c22d3c39383af0d72057c7d88301174e0e940b48163010643d200dca850cfe1bf44708b4f0e4e062435788cf003616dc02b893700b3041429640578dfa239c5ae8cf511c22df414e82c70c461b0412984850a0d00e6000803913ea280c48c8a070dfa238446f8b7d169e22bc09680570486377c5008efb017a12bc6188c3f24c206242968311109600340f081df0f92125c2be865a80af00e44fa8625001e27f47d88057072201648d88001140e1bf44708b4f025a3eec48c8cd70b8614b41fd88ed14010166000800f0722281c8d880bc80af000437e89fd07f623a444788e1169e281c06c905b183e00dc2038b42808f23b400840399406009c00086fd11c22d3c5be84011406246450389db1bf627f47d88fbb060200e466b87271a8e170c1d78937074e02940b18059140100e60008a070cde02f4303804d008a036458c8ba680232ea428f9021204e00da007c011001e090401c8001001e052c00881650cfe04d4094804711ee343442f80570dba0a0430d4057826a051c1408318808f00040a5867f180a013a01cc001001e052c00881650cfe04d409481d1007207141238a9312be23dc10482111a1a217c02383fb0591011e3ef80470b8e039c04f854505e211343ab404782fe15341c6845501be151201cc00f026a00440b28001029604a433f803903a2013c47b885f0ff2011c114829715d2015c4a48b6e808f0004686814b0066011c0f183af20c9015e2e385c50ff2217c686867f15d21d4c4a4853900ca18e2027c001029619fc3b4872704520ebc04a84ee807314642d98c05216223dc686885f007214fc22689491f2a18741e485ff067d011e000814b006602540f1924b02cd003e008800f09be00440078047009d003e00080110c4a003c4fc8a4b148e303404b8001001e292c4fc8011148e303450f867f14822a1437e85ad11c22df45a780050e4e0dd41d7809500c5003e0008011009e015c00782bb0a2600cc32c837480af00440278057001d013e000804e812f0d6432c90c8812b46c4698839680af000437d88e1147a4b3453991a1063a48640bd8f870d021a0c0dd400f80ae000437e88e116fa2e0c01488df17522cac0078a3d259a46842a1817b04f6408406f813080af0004008804f940e280c33f89f70df6114c68288e111be17142e38b7d16562d3c5d48c1919aa3b5c39385fd0ab21954027403b82ce049c2d14011802204d4140800103ae051c0a5812903a21c6a013c37103650046000802713f2292c37d88e1000a2834008809505750046000802713f2292c5208a2f0df623840028a0d169e35cc6b289290d7200443288fbb0a9a00ec1588a1f221216b41fd866f0b0e34cc37983970d6a46c4521403b8002292c4fc86fb11c22d3c6b28d7312523eec2a688bf0fda15dc0028a0d11d2223c4738b5d17062df4200886713c64244795904d0092195c01e88650bc20c843918cc6804f009c15d8401069e00ec28981b3008d00ee0008a07123227f44fb85bd08a61bec324837911c223a42f086dd14022cac5a7809d111e028c2a387290d163af40c28937133237ec6ef89fe804f032c01d8027012d00ee00780010dfe239c5ea88e117062cac5be8945147a4b345308a2d01e608d420a92191be205ec36f85fd03aa0cfa013c0cb004e003e37f88e116562e0c5a78d65001e2df40148056801f1b7c00740278dfe238406580270002377c01991a10075)) (q (ReplayFast.packedGroup 6 0x23845a78b7d0d7214d4053901300c619f40d3804b0be643a402a40638dfa23845c18b4f1ae60f2c5118c1f0192083c031405780ae035407280e281cf1a242e08cd681cb1bf447085f916fa2d3c05380030d5a003c80986b501ca35cc33e81a7035a039a079c5250b5a12642c240f188261a4409140ef8b5a0cca073c8e9111e1ae42f98d2300a9039629a804a81c7015c06a86fd11c22df400186ad11d2223c5b986b901bf17e435a901313fa2df45a780a71a0e19f406cc067034e43a442c901e81ab015c007853500061ae4066c9ff126a296437f88e111be2dcc5a78d071f76359406586e10dfe23845c18b731a0e2d3c6b28fbb0a5a259c10483210dba185446188e9111e2df401f809718622194391882681972ea48108ff280af00040018a0714d2000437e88df1752238453086b90d6229bc01a85150a3e14842918057143601a4038c4010bd6169c2f2920480af000437e85f90d6a23845c18b7d128a0ff4151875704124afc30f84c300ad00d62fc882f1f0e0bc40008945006a40843f2404b8bf2012c03886e100dd012e35586fd11c2404c5a78d650095032637e88e10bf22df45a780a711d61dbc1fd86b50cfa021c1e387ef1216307a056c6ff0112237a053c68b0e4e0a7430e40a38dfa238403f83bd164901fe5a78ded00e71ad4809876480db004451a4031800217e44a282ef041200c40ea832115c6187c0c2834a80af00044a286930dd222ec01e908b0d19012e2fc804b007e01ba01cc3d50a5a0f1c592401d8dc20bd481087e50d261bcc6b488530eae126c21940038072007403680030486303433f86fd11c22df45a780051c2e015c2a58a0b0066287202bc67f181a2fec0198a22800700e400e806d0dfa23845a78ee316fa000c0078535181a19fc54280a71c2e1c9c23283cb0aee20d402b854b0d7e0ba2036c001001e000c00e86b9007214d4530806d048628f45c680010dfa237c35788e9111e2ea44738cf511c22e0c5be894503ca17b41ca8ceb034e021c36286e90fde263401e86c107e6102c166406d8002007437e8a61000623845be88e9111e1ae400780390a6a27c451e8b8d00021abc4a281e50bda0e540d386730d8a22044c68edf0b9900a60008a3c8007000c00e8039181a00a201bc6850b6e335a014c6fd11c2001403f4003803a1bf446f800300522ea428f856508c603f2014c0012219000e0008a3d003a1ae437e88df1752239c5ae8cf511c22e0c5be86af00721894007853518f227c4893802915fa28b408d835507f60b2c7e186e90d021f44001822a8053100428f80c8803b000401b8029001e00741c8803900da29cc51483c3183e169c1fc8d83142e19bc05e86f7046e0c0429d8073069a3e340ac409f8a762c02036c0370052007401c80a31bbe003c29a80bd00da360c1e1809f19ad01b637f88e1169e3594474888f11be2ea45be80bd095e360c5488921144e01b46dd40a3806e00a402386410dee08dc6ef830100fa34bc1a6921f04ce0ddc7ff8b52808f00048db4037800200a401c803714e624f44f68a290dfa083c1e18d7711c2237c60f868b0d122e0c5d480631f220c842bb866312f600f201bc0010052003c00e80390c4a14d40a98037013a1bf40238cd711c223a46c185c10b862df45c1888f07860f2470b89df0a5a083c9258c2f114a23d443292b50cad027e4908a230b82025a04ec66f017a181c333866509d623540a84037800200a451686fd11be0fec312803706de1b742fd8176806f000401c80291bf6286c37e88e9111e28f45308a2d07f6239c5ae912713e22514312809f013a00dc0c084c51d79027637e83fb11d2223c4708b8316fa1acc3ad80630e55011e37e8cd711c22df45a78e171522359439389df202a1192014c029008e00e2026c04d0d222a5c84e841103a603ba023c027008e1bf4470800501390196337804d0179015e3838d34805337ec00e8039001e14d437f88e116fa2d3c5c1805700ca028c0148097014f3eec80a89e6812f1bfc4708b4f0e4e1c940c48d6511be2ea45c18b7d0a5a15dc675803d012e187409c8324812f08244b3809681471bfc4708b8316fa00a437f88e1169e1c9c3928d6511d2223c46f8ba916fa01b4715861b13ce1b747dd8097a042210a036c189098211942bb883512f6056a032c6ff11c22d3c6b288e716ba2e0c5be8b730802189400785350cde02f4344804d142227745868d070c2a15dc3e987ef106a025a02bc0010dfe237c5d488e1170637ec00e80390c4a449c02b836f0dba17ec03240578002286c4a284010cde013453786770d6621d437080c8803b1bfc02b801d0072238446f8b4f1752028c0538ddf00d9029e6b281cf127a28a454883fb0d12153422f86f28147015c01c88e1000a0074013809d8066285a045c011147102265d4851f00cb2c44810803680af007402b86fd000229cc46f80011752147c8db86f7060208dc133834d08c613ca02bc00114e6009c00e40478002009c53940459752147c8108046803b00e40078045003a189429a86fd19ae238446f85ad16fa385c189806519ae16e437e88e116fa385c2db8b4f1aca15dc41a86150fde1f4c54888e716ba2e0c04b401d8002011401c8625001e14d44a289f1224e0dbc37e81a50dbe45542fd88e111be0fd45be8b8301160614044801d145a07542bb88350022) (ReplayFast.packedGroup 6 0x44a01fc2e9141500d66028a40804f1abc3798f110a990056357803700a5003e0088ef90022003c2878030801f004477c8011023610040078e470df623840138005009645ec1c88f47002a020403885a702d205ac30683a30232110c547842e804f00440b64013a45e12ec0944011802200f400982bb089d004e009803d0022009c13f812903ae03f4312800f041e06041148063006a059c6188a83010d004e01e8011004e144c4fe80f704fe0d8c03584010dee0d3c6fd89f3065a245c860823d2472182423b800f0df605bc470853716fa013420f806515aa45aa008c01103ae004c0928129007a0d4c0e2835703c6045c0e880fd001e015423780090d6a1e845a78005009e08a4379803f037e139202ac53506a607140e880fd00aa08a403780b080ab17e417680050772180444486b505460e1c41988f702b634343fc87e90a461d5c1048621064e038402b4013823600440eb81170252074407e803d001e051c23780090d6a037c0778205038a078c1a483f90452004c55e805481df075c07e803d08020d9c1218dfb045200fc15e84e481bf200440186c5009e23dc5de81ad0ad501be20085f90d7200fc0c385ad0a3e03bc344868b11e235cc027872900de0c343f440118d7200444ff80f712321bec47088e916e6223c06f4011807a0aec00786fb11c20d6c0ac8011017a325c0cf415981b604ac01440118ca21bec46f88e10d7200140ac8a13146a004401f41598df6237c5d4840102b200fc025815d906228ca0acca0b025743a41564127877a2e52088c17917b101ce5a78f0f00e503a62d68a40818f036c0638028808b0114057c67b203a14b203ec6b51656055408e880d081e03a4313812a80c328342708096809716b42f5403d8062012c01e8241001e071407e82470252059454988fd0ede0fec47d888f0e6e078c355867f12be080c1fc8229050a1bdc10f830103fe364c303807d0c7a0d340b7837716623e7c1d392d1015e01840ac405582de0c04078806902ba3e7c1d3807b033a056400383a3075a044201ec04b021600c407e8247038a075c09481d1007a0152082c66f035d015608b810b038a03f41fc82290dee0c0402a8d771522078c10f88f704ce0d345de8cec80ab19bc0d78126807b17e435c86b507f6015408286e91aee2a444af87eb11ee23f41088209059e32a43b78561081a11c43f281c1007a148c2e08e8280ab1a24345866f07f61ad408281c10de614b4027857911fa13e43b78260809f35947dd8d730a99012e018812900aa0594120804b09de04340eb804f11ee181c0b280fd00660c040f18a9b20ca020c1d78419083a2e9c1b988a0809f03f40b2867f1a8e013a025c16503ae04a407e8229044e001443483fd0d521abc11b86f30dd2059c18d804b11e5015601881d7025203f400780550c4a06041148063006a059c0c2808781fa3eec094800f0c4a018c01a8167254607446b9852d1096351c0bb83af04e2131c0d0802706022e9c1a281e3074a05ac925826f084622544568496806b1ae4328808711e22af40b780350b5a147c0c140638c4a1ae407e81d10cde049c33a80650c0e16b428f86650922160443b882b177a23ec6b98057117e2c3c35b4055825203f429a811700c6015405881878726100404388f1157a05bc01a85ad030d021e6a3803e80ab0e4c20080fd03a2049c04388f1157a05bc02a80350b86061e28f8332810f03f409381d11ae60156344868b0a5a19d41c986b908021ad455e86c502de069c01a84e500a9018e358806280ab015c2d686890d161ad402a80870de6221c2f8406f91161ad4037418591ee3434925802703c5060e4148953115506060138dfa800300042b6417f800210820bdc001070105e600082d681d700040754061800201820bbc001055d034600080d082eb000483c4173800245020b6c0011c05058e000837a82bf00044d7415d8002375a0aac0012341054e000837482a30004385414d800249520a5c0011ee905260009118827300041834137800247c2099c001227d04c60009162824300048a3411d8002268a08cc00117e904560008944821f0004537410d8002057a085c00102a503f6000814a81f3000451640f78002281a079c00113b103960008a4a81c7000453940db800229a206ac00114c1033600089f0812f000450d408790521a2434585ad00ce015c42986f3035603cc199406f80aa17c43794063800217e4094814b03a208a417683b90d6a0ff437480870de61e743f3804b00c61c9c14b895f11ee23c413b87e915f247540bc8a9e80c70ee4176868b00ae35cc2e188f102da238c57c81791e79012e000814b025208a41dc81d10096015c393829712be23dc06d82111a1a0e3202bc68b0c05012e1dc82ed0b8603840b6403f872200d60788069240900c60008003001e14d40188e471df21bf447088df16fa2d3c356803514d229940738d651ae619fc04b80cb0dba00fa01ac001000600c400785351df21c2c37e85f911c22df43568b4f1c8e404c6b28d730cfa01bc874803e80630004001800f0a6a1ae401880cd14d100c602b8003001e1bf44708b7d0d5a000437e88e1169e2df42fc8031140e27f44fa80a707f6079c33e403180021bf446f86b5175223845c18b7d0d72012c51683fb0de600d435885210a4600c43ab404b8dfa17e435a88e9111e)))) (q (q (q (ReplayFast.packedGroup 6 0x104c39382450cde02f474084590cca48e43728b3e817f0ff45a78f0f13a22444057c6b50d8d01fe4f38363139d01ae03f8a58802702f478784af0e4e16f42e083bb12521d92007c013012e01ac0098097001e0394014870111be006608a8018801f004c007807180020be46a886f706d2154459f823d021201c44ad80d702c500de4708b2b006e2bdc06c4003800a282c4ee800322e901160b780ac804b036429b89308027004c05e804501021bf44708b4f004a34443549278815b000437b8cc0808b004c0128045168e02f45be8b4f0e4e344405683b3143a29ec50f40ad8bf604fa022c0ad004a1ae400980bd001e189437e8cd711c2237c2dc8b7d169e385c3938d11015e2bbc1dd8045143902be50489a5078a02ba056c025002602f437f8d8311c234445be8b4f095e00042d383911b7611141224025815a004c37e88e116fa10045a78025001e03b405e86fd11c22d3c3938b7d1c2e05342fd92610d6609a2056c113002602f438088e116fa003c6c183af00021bdc57680ab80020da455f817d0406035c618800105f228dc4e987c713d5009605e8e17095e1c9c0c48a150bf649840324013804a02ac009800f0dfa23845a792810b662df446f86510c4a022c05888cf022602b44ee4037925202fa012c0370156003c37e88e1169e004c3288625004a037a058c67f1c2d02b6002891d003500de00080050156044c00786fd11d22ddc4708b4f11be100400986510c4a0be41b4823122e603fc79b808b006e02c466b87270b720ebc19a821d0522233c49b402591c22cac5cd88cf004902ae00786b90026194431280ac813b16cc0744013813a1bf44708b4f01562cac00780ef173604645048a0d225e04b400941198dfa23845958b9b169e4a045be811924f21c9c5778ee50312287c12d8022823319fc95840ab813a1bf44708b4f001e046433787270e4a0ebc2d381130206000430386f705f20da41188397200a0cf405584aa8227023c007409d801e04a408986fd11c22d3c09b810b013a10f209bc00f01df0e4407741298232000434890b5152e0be41b483370326106a08cc111001d044e6ef800e822300041b482f9002e14ec4ae40f78cfe052a077c4470001039e000836905f2017c19a40bf817e2832070c4af02961aa48d440df941a39ac60240d996e6013450888cf14b9010e0008397042e347200bc00106d20be437b853b167e154491389bf047a005c1cb8043037205c2065c6f70ba500f61c8803c817f233c52340b1919e39aa051c001249a285201acb510069023e86d8000810f273c62a89ca81031bf45a8914c80e3000407f834122e501be00f89ca80cb00140538936809b0014026400f801e0194023406b87f203e2032c00f2392003c37e85f911c22df45a780a70d5a0194039822c80cb003c37e85f911c22df45a780a70d5a28241fd867d078e1a8460f400f801e036c2fc8097022a019407281550e02238447388df16fa20bc5d4801d951217e435a82f5204207e435881d90039019600780db0dfa009e46f88e116fa20b435a8001012e0ff406d8ba905f20da46e985f9022a0524358816d152e009c28f8d6911962a2423880be804f00041b482f900d642d40499133085629da007c40100ca003c0138a430dfe138452c4027804e000449a836905f21bf447088df119e4934036402780020be41b486fd11c2493453188df07fa2d3c6f68ba916fa374c49a8a591e1e039c2968bb5004e032c2748a6512ce15ac54b81db021201ac1a181e90126247a035c0010722104c1ce84ab052a0ce2007c6fd11c22df4356806500d61bf44708b2b169e2df42fc80a700e6290496b800e80d71bf44708b7d0d5a17e45a780a711ce01cc5ea800101460e4435a90130d560ff44cc8693077a216460f850b0b4e28cc122846f1ac50196200917b14261ae42fc86fd11c223a45b98b7d169e404c44780a70d6a24745088d0701b2266a031c005206219148174055887a284409b872b1411014e52c926f2525013e5be86ad169e284c50889c5025a1ad41fd81c9036901362d684f08097012c0008b7d0d5a0be41b4803d192e00ca01ec00105f200f2025c00105f2282450986b1142a00f64b18daf011e45ca019c001169e2df49268a6314b6029c0394031944a24845048a230df623845a780119bda01ca002c30b000300040088005025200f41a7820503c6364c0028229000a00042254013a022008a008c04b000b000415d80308003000407e801102ca19fc01e804d0dee18940eb834f0252013c00981e3043e00cc0468229000a231c0a3828500a22f6c30382c303fa0992027c0010022059401e804d0dee075c1a781290802046c14286af0c0e013c08182270c662da41968abd08ee48e2027c1d101fa090c11b83670636118c06f404d8002012e0088240807f2ea44ea851f04ea11a2007d2510045000e34382c70e4e0a746e84001800203dc01f80f3001e0d6c001403f8002035400880e300521bec474888f0236100435781e50b260e5201acd47006900060088401009a00fc4fe8a030096004c00089f6809700fc0088a0313fa2464026834f0802046c4fb8cb1172217042e181bd034e26a4343817e807f013400785130066044401f8659142100fe37d800f009a144c019835b080223840258005007d0136001800e807f247401f404b8022) (ReplayFast.packedGroup 6 0x3ee4348858c809700040018069193900de00086fb11c22d3c00183af1f72302c1c586910b4e048a018c0b11279007e00f803100060434000837f07a210640418ccc806b2cac5a780628063023c00080030802420400f80250df5007e0008003210210041c9801f02aa04e446f8ba9091d007e00080030236420437d88e116e62d3c5958b7d0802000c1c9801f003201cc57b8928803f001405e84af0716385c8f58189235217ec0538c5d126d0066000800300d22a52008ccb5005a007a007c0350df5001e0008f6d20ba3192001c00f000e000c0088053003200c401980370a2e1bec17188e111be2d3c5d48160806f0044001800f14120d7c4ee40338096287a018ca2906be27b200cc001001e000c008830f01fe0be4029834f12b608c401840118002003c0018011000e436c009cecb06c235ba008c00121b6006408d800302b2004c008401d93c60d8c4e54019800e00748bd4003800e00cc0018401001e006402a807f00e21bec4708037169e0384088866f010e31541b189e280330004001800702a61004007834f02361bec46f8ba905f20094312895d09ba01ac072801907fa2602035c001001e1004001800700661bec17c834f004a25740fd88e1169e00dc07083ad1a5a3db41d780e6804b391c26f84e102d9000e0008033001e009417c80550802001c1a780710c4a1bdc37d88e111ce237c5be8b4f249a2d7403580ef011619fc68280b11eda16e42db88cf00062712038cd6f06c64baa012c001000e00cc007834f01fe00940a8807101b500960008033001e0d3c07f802500e3000417c823122e5009608d8007080200cc37d8025011a2382028cded0e4a049c2db854c803b137c37d88e111ce237c5be8ba90d5a145c02880db0bf20072028c6fb11c22d3c59588df24a22df43568b4f04f60ff40f980af14c900ce00090db000a0004019800700a20be42008e47020e1bec17b88e116e62df4356814302da13c427085a709be09b40494033800e046c2008e470df6056429b80de8043000426884cf0489001e000800f00660d3c003808f00a60c3c17c804701fe2bb418a895b024205d4010823d1af6116c1224047809e0d7c023406b80aa03446a080aa806700cc035809701ca1bec46f8019005101ae019800700d61bdc007834f00e2032c00082f9018a2cfa038c033000e100408d86fb11c22dcc5958b9b00e6000417c800f069e257421f86f70aa22cfc11e9239072e01c2039c0b5009a2902038c00108ee2d3c26e82f9001e0d3c20f84430912118408884b1014609a41c5406b80020be46a84033800e003c038808f0dee01ac019807e80d7000404782f9069e374c4ae80ff15da0c548b983af02821bec4a588e1169e3a64068872680ab03341b180f28067000437d88e108020be41a78033249a00f492489ea80970d7c4f1402793a20d845124007800e003c013804b00a703e41af80cc8097001c01380310095013e4ef89e72172278a025c00f0bbe011e37d8a2309c2287a018c001001e0c3c576831502ea048407f82f9069e004c4ad839100422432013c007008e012c01380070027000437d88e111d22dcc5be8b4f111e1ab4018801321be2bb2013c0270097001c37d88e1169e014c37d88e1169e10f45958b9b11d2223c46f8ba911ce2df42fc868b0d6a01540398a4125ae007600e88ca8063003c0188361009e02fc4e74027800e003c008803106c209f2008c001001e0d3c1528aed062a04840ba821b031e01ea003c0070052025c37d88df002200640724011800e036c01386fa800f1004007800700221bec46f8ba90066057452c403396e614dc02683631229004e5a78a11024e01aa008c0070486004452c8a11126217e437d851f1196239c46f86b515120bd456683fd0121004600384010df623845b98b7d0d5a0132003c0070802003c37d88e116fa2d3c356801300fe00cc07480bf06c600444f440338002003c00380130df623845be86ad05f210041a783910096374c372806100ee325c01980a280ef2a5c2a7406180020be46e990b5226601ec16f81b08027001c37d88e116fa1ab446f8ba9169e023400992d71482296450890211e1a02ba009c0070df623840468b7d0d5a2dcc200800f069e018400980d300ee0e7403c86e5156501e63488079027a430c04c80d881a7000417c90b501a60e8c1d680d91f7e0acc85f40d9800206a459f8f092471034e00090b50802034c37391ef01da12aa069c00101b21bac06940d9800242d420080ed095610bc19e85511b6e1862046c001169e1004007839100962bb418a86e5075e42d40a087270cde16340684007801e0d3c0038a59142224c437d88e1169e37b41fe867d1e1a290406c8084800f0b84200800f069e037c04280e90df6004c00380790d220e7404686e50cc9023600082f91f06430a003c00100860be485a800707460eb404691ef082e120c551813b01e9023600082f91f0602340ab8b3e802723845a780bd0026315435a8a42800f000485a88e116562e6c5b9840101da12ac8f7800681db00142d384f0800f000400389bf167d03a603086fa810b000417c82a50126104c0a18245010a144206fc00504861004007834f02360d9440188070df61f1447088e916fa2d3c44786ad01b201841fe8f0f039609446f6854c81b3000417c82a515da0c5404983af042e)) (q (ReplayFast.packedGroup 6 0x44a016c02d00060004009800f0df623845be86ad16e623a444788eb0ede0c3c765800f1ade391c0e483fb057d00b63288001001e00b4017851f0df6001c01a88e111be24a44e58a4313c61004809803300b500d6007800307261bec00388df1396290c5d48046805f000c02a8397005d0086007809d000e0084037402f806e00b600180250002006c32886b9001e0c3c37e88df00da013c4708b7d0d5a00b466b8c1f05420f1c013402d80060094000801b0ca21ae4007830f0dfa237c036804f11c22df43568b4f0b6e04b401c402787f619f200dc0ab0722006a012c0010033000c009c099199a050409b40078a3216cc00183930df6001c6058cb511c20f1c1e2802d16562d3c416902f0e4a130c033863510a61ef42c0842704e500060008243001e006401280bd192e009c35c92a700263b2c37e808119ae31841e383c511c2237c2e2812116fa2d3c0f0825b0f91009e0c580258002009426f802709be1bec4708b4f1656494428b8b7d0d5a237c00183930e4a302c10080fb05422c4449940278b7a391a012c01900021bec4708b7d0d5a194412186b9004a009c00786fb11c22df4356882d169e2cac0018393009e147c2d9902f206201bc80883c50a7e1c9406e84c3071e019c31a800d10a61ef41394027811a00040078043006d009600789cb143e009c5214021943e323452040198002000c20088670032325c05e800307261bec7b688e116fa2d3c35684af0b8e171403240198006000443384010df6001c00c8024800f1bec4708b4f0b66001c392400b80d20312003c5190b66000c1c986fb181632d447082a1005a130c01a40018002325c010800301560234003400180460084007802f0026335c7b685a7075e00042d68e468003000c1c880ab011a012c09c80af0002002c06c815d00f611642508dc312d900be00f8021011a000c055802f1eda080c1d780b4805f1bec4708b7d169e351c5718a588047000c04880c10132003c5d389bf005e09544508416804319fc121800f00060e4c010802313aa24f453286fb11be00fc013c3610191008e010800f00a6008c013804f06c204ac2eb404f8df6237c5d4804e80a7008405e86510dfa237c03680210dfa237c5d48023009e23845be86ad04860322027c00f00060e4c4e38a25008f1ad40cb4023817a000c086866f015602640488151012604bc09e815c804302f43378243001e000c00f8a650042004c49e80c91451008605580990122024c000854e803f0e4400180ab003703c403480f5074d003e03f801b003e003c00180ab00420394011816d00a61bdc5e08cbc8043006c010806a8047006c03c40218036046c00180d302b1001600289e2802b0fec00a401b8036008404e8003001e01fc05586fb1816238447483af1656223c05780d7205e468a010c00300421bdc08e801f0252006c007804f0df623844738b7d169e33d4018809f1eda1c940a58189008e04cc5118a4125ae0f140114133803e1d5450f83fb078a2c7204fc66f013e04ca094c08f0041034e0ad8129234d020e05583910de10086007801f0036137c72390b91d95006e0418003024e03d41d780d3001e008409d812902660a9c60585a70b5a157c1ce8459097d0016002801a800310ac000415d85fe00020adc43f0001055e4b98000825f04bc00041558aa200020a9c3a9000105462c780008287127c000413f85fa000209dcaf3000104e62418000818303040004137957e0002094cadb0001049e5768000823f047c0004123862a0002049c093000104860028310823b44f4000411986120002089c005126d04369418000820f09140004105a1020002080d0b5000103fe896800081f7001445940f59f720002076c0050f2503a66e9800081cf2cfc00040e186d2000206fc3e500010366080800081a703fc00040d181f60002062ca95000102fe17c8000816b0cd400040b1867a0002057c337000102ae17d800081470f6c000409987a2000204bc3e3000102461be8000811b0dac000407f86da0002010c00100060bec9088248801f007c010800f00a61bf446f807f003e03e41fd80e500522ea408d8155023a4864588866880ff003c010806b800203fc08d800305f60db418a895b03de082c0ac40338b66030c2db892913c600cc52192770071004635a8508801f007c08d8003021601fc046809d001e0044337806b017902360108082810f1c9408284ae8107000407f800305f60db418a8aed12b605041d781ef18163db46bd85a70cde02f42af8e8111b101fe00080830df623845be8b4f00060bec1b6807e8107008400080ff00060bec1b68aed12b60ebc02a80bd1ed901fe03984af20be46a2039c003006e01541cb40718df623845be86ad143e278c5208a4307f649dc067867c8043000401083830236000c6c9815880d706bc0384021803e042c035811b000601cc010809d002201c2010c001000601cc56d831515da0ebc7dc8f6d004219bc12f40118a320042035c06b00f3046c001815900e700041c18d9280ab0004034805480d700041c1800300d601cc000800305f61bec4708b4f095e49340a64073800600dc1cb804b8002085c0ff4037806e012a038c6fb11c22df43568b4f143e2904521812d0d6a0fec067899880d7000407f8adb15da2bcc7dc80f10826157c0c6845902d5015614489070c1e) (ReplayFast.packedGroup 5 0x29400880150a5900460088001000623b40874015801e003400080cd000e0394079800501f230dc4748b7706c2070c02480288023000400283fb01f1003604780010292000e000800701ca003c079800501f230dc00680e3000623ac3b780d51a3605b404780cd005a3982006c6b900061944000800701ca003c079800501f230dc06a805d00d2003406d8ba701ea028c1ce8cd2801b000400380e5001e03cc00280f9186e23a444788df01aa2ea403e88e0800f0004003800d02e6043a006c011000e00040b64007801e0004079801501f20d8400c800d000e043c00180ab07261bf446f8ba9011e033428f8de71e622c4405c810901761bdc1a680ed044a081c0bd4019801a000400380150df623a4447800f000603540af85ef0b4e00ca00ac021001b00040a4800780220004002800f01e603e41b080c7003d001601180188003005437d88e1169e0004257800d029a1aa40a54001804e003400780150df623845be80310ca20004003801d000a291a000c015001a000c00080251eda00b61d78094804b000c000809f02d22e9c1d780f7181500860018099001e1bdc07087a8802b000401380150dee00ba00ac027004200b405e800d00021894007800307260c3c37e8cd70102238446f85b90b6e2df40188025078a14b400a89a5011500be00780030132038409b8b6902820512010c02d006900460158002801b004401080bd005e1bec7b688e116fa2d3c70b84af031200342db80c30b660f1401b8a44801b008405e802f1eda1bec4708b4f095e06245be8e17115e000c1c9814d001a17ec0529261022600de4d2852c801b062405e8e17029a30c42fd829d24c214b4090884b001a077c24b402f804202f400886b90002189400780030726009c18786fd19ae238446f8b7d169e385c3938189006e16dc017802593be00945134037804200d605e8011001e009c1878cd70b4e0004001803387221bdc056813f028618240b58040805f0f1429689a50111009e0478000804300440078651005a1bec4748b77004e0c3c79b802100e600b60018001005702ac30386f702ae02a463340279bbe0002012c0a5022500460018001011e004a000c011005a325c05e8001001e0094187802f0e02335c6c18c6511c216dc2dc83c5005614b401389a514c5004601280330002003c187870111c22df401680bd19ae05340088c451c9d0046000800f061e1c044708b7d0d5a2dcc05e8f6d005e0f1466b8071002204c2019c02d192e02f4000800f07220094187870119ae23842d38b7d0c361114083402f8002003c187870111c22df43568b4f192e02f4001839319ae3db405392610312))) (q (q (ReplayFast.packedGroup 4 0x147c0048cd1016e221c1e2829880231bdc1c880ef010604fc01981430c12104c208816b023201ea007c0010452112c007800701c2047c0658044801f023c003400b8002000c0eb80110b5a003c005810b000e048c1018087005623dc8a181668023001c1c8815b0159003e00082290896002e00386f7024e048c047809720ae0552004c0010bb2075a003c0010012001c08b8001038a000c007812d0d6a00443928729078e002a008c003000a16e42db8058801f000447b8bbd1062051a005c003000a015c05c40098002001c0e2800b00120004075400b8016006c007400b80021294003c003000a0004003840103ae002c1c980ab0132003409a809b10b623c462a8fbb0d16018a005c001000e045c000822908020004001800503ae16b42fc851f009a1ad45de87e91ad202cc17984710eae0a8a003c0070016003e0008008801b041404c8ba70d46004a003c0030002075c00381350b7a045c55c8146800f000407080bf022e03a4003800d001e1b94004807700c1003e000803d0011003600080bf01c203a407f81230202025c10e80090c1e01da003c39101c202fc0498413010a00040a385f90246041c101846f088a2ce43d0400580020742001c0fd0003000400380e5001e03cc00280f9186e23845be8003021e311408a800d019a) (ReplayFast.packedGroup 3 0x1d4028401381de002a008c08f0015003e00480030002002c0a380ef026a003675981d68017001c00082408013001c0008164800f000c0008007001204d400585b30e4a23dc42f80030002002409a800b0b660a046924007800600040048007050219d409a800b0b66189435c8b6f0112216a005c0030002002c0e2800901d604d40eb85bd095e23dc686803a801700040018009026a001c0eb85bd0502002c1bc8167002e19bc62a88f71a1a217c3b5400b80060004004828103ae038405f8135000e35441bc816702222a5c02f80d101be02c2004c001000600140eb800f00160494003800d038a072406780110b5a)) (q (ReplayFast.packedGroup 1 0x53c09a400b80161bdc0508152800b00240008003000a04d40068146800b0004114844b0012004c35780090002002c00180050dee08a433f82a301ce) (ReplayFast.packedGroup 0 0x18001000e0a12001c00900060004003800f0022040c0a380050016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471488 : (runProg 6 (evenMask 217) (s2471488,get4 s2471488 0) p2471488).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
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
  intro h43 h44 h47 h50 h52 h58 h59 h61 h63 h64 h91 h100 h107 h112 h114 h122 h125 h127 h191
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u57 := Z2912
  have u121 := Z2913
  have u55 := (R (R (R u63 (R (R (R Z3232 u47 47) u59 59) u61 61) 63) u64 64) u191 191)
  have u31 := (R (R (R u63 (R (R (R Z3234 u47 47) u59 59) u61 61) 63) u64 64) u191 191)
  have u5 := Z3893
  have u69 := Z3894
  have u23 := (R u55 (R u31 (R u7 Z1130 7) 31) 55)
  have u95 := (R u31 Z1534 31)
  have u119 := (R u55 Z2806 55)
  have good : Claims4 f s2471488 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3581,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z840,Z4058,Z840,Z840⟩,Z1587,(R u57 Z2502 57)⟩,⟨⟨(R u7 Z292 7),Z3746,(R u7 Z292 7),(R u7 Z292 7)⟩,Z1037,Z1803,(R u50 Z2765 50)⟩,⟨⟨Z466,Z3895,Z466,Z466⟩,(R u121 (R u91 Z1255 91) 121),Z2023,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u6 Z647 6),Z3973,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1414,(R (R Z2297 u47 47) u61 61),Z3376⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3615,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z896 u114 114),Z4093,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1639,(R (R u50 Z2566 50) u58 58)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3784,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u6 Z1077 6),Z1884,(R Z2802 u114 114)⟩,⟨⟨Z530,Z3913,Z530,Z530⟩,(R Z1291 u58 58),(R u57 (R u43 Z2078 43) 57),Z3158⟩,⟨⟨Z686,Z3993,Z686,Z686⟩,Z1462,(R Z2326 u125 125),Z3422⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3653,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z947,(R Z4115 u112 112),Z947,Z947⟩,(R u65 Z1684 65),Z2680⟩,⟨⟨(R u1 Z386 1),Z3823,(R u1 Z386 1),(R u1 Z386 1)⟩,(R (R Z1158 u95 95) u119 119),(R u6 Z1923 6),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z575,Z3933,Z575,Z575⟩,(R u91 Z1356 91),(R (R Z2140 u44 44) u58 58),(R Z3210 u122 122)⟩,⟨⟨Z749,Z4015,Z749,Z749⟩,Z1493,Z2343,Z3470⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3712,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z995,(R Z4145 u112 112),Z995,Z995⟩,(R (R Z1745 u100 100) u114 114),Z2736⟩,⟨⟨Z433,Z3859,Z433,Z433⟩,Z1207,(R u7 Z1965 7),(R u57 Z2928 57)⟩,⟨⟨Z613,Z3953,Z613,Z613⟩,Z1394,(R Z2169 u122 122),Z3325⟩,⟨⟨(R u1 Z800 1),(R Z4036 u100 100),(R u1 Z800 1),(R u1 Z800 1)⟩,Z1517,(R Z2379 u112 112),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3589,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u50 Z854 50),Z4077,(R u50 Z854 50),(R u50 Z854 50)⟩,(R u31 Z1593 31),(R u121 Z2528 121)⟩,⟨⟨(R u71 Z301 71),Z3759,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1048,(R Z1821 u44 44),(R u50 Z2770 50)⟩,⟨⟨Z474,Z3899,Z474,Z474⟩,(R u121 Z1261 121),Z2034,Z3084⟩,⟨⟨(R u6 Z653 6),Z3979,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1418,(R (R Z2302 u47 47) u61 61),Z3384⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3620,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R (R Z919 u23 23) u27 27),Z4098,(R (R Z919 u23 23) u27 27),(R (R Z919 u23 23) u27 27)⟩,(R u1 Z1649 1),(R u55 Z2613 55)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3791,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1091 70),Z1892,(R u63 (R u55 Z2808 55) 63)⟩,⟨⟨Z539,Z3917,Z539,Z539⟩,(R Z1295 u58 58),(R u121 Z2096 121),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z697 7),(R Z3999 u112 112),(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1478 u95 95) u125 125),Z2330,Z3428⟩⟩,⟨⟨⟨Z161,Z3660,Z161,Z161⟩,⟨Z972,Z4120,Z972,Z972⟩,Z1698,(R Z2695 u114 114)⟩,⟨⟨(R u65 Z402 65),Z3828,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1178,(R u70 Z1938 70),Z2900⟩,⟨⟨Z580,Z3939,Z580,Z580⟩,(R u91 Z1372 91),Z2144,Z3308⟩,⟨⟨Z758,(R Z4020 u100 100),Z758,Z758⟩,Z1499,Z2351,Z3486⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3718,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1001,Z4156,Z1001,Z1001⟩,Z1749,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z442,Z3863,Z442,Z442⟩,Z1214,(R u55 (R u7 Z1977 7) 55),(R u121 Z2938 121)⟩,⟨⟨Z622,Z3957,Z622,Z622⟩,(R u91 Z1402 91),(R (R (R u43 Z2194 43) u44 44) u59 59),Z3333⟩,⟨⟨(R u1 Z808 1),Z4042,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1522,(R (R (R Z2433 u107 107) u112 112) u127 127),Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3596,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u50 Z863 50),(R Z4082 u112 112),(R u50 Z863 50),(R u50 Z863 50)⟩,Z1626,(R Z2537 u114 114)⟩,⟨⟨(R u71 Z309 71),Z3763,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1057,Z1852,Z2782⟩,⟨⟨Z501,Z3903,Z501,Z501⟩,Z1272,(R (R Z2062 u100 100) u112 112),Z3096⟩,⟨⟨(R u70 Z668 70),Z3983,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1427,Z2307,Z3390⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3632,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z928,(R Z4104 u100 100),Z928,Z928⟩,(R u1 Z1659 1),Z2636⟩,⟨⟨(R u1 Z370 1),Z3806,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1099 70),Z1905,(R u63 (R u55 Z2817 55) 63)⟩,⟨⟨(R Z552 u44 44),(R Z3923 u112 112),(R Z552 u44 44),(R Z552 u44 44)⟩,Z1312,(R u121 Z2109 121),Z3198⟩,⟨⟨(R u71 Z717 71),Z4005,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1482,Z2334,Z3436⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3666,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z976 u52 52),Z4135,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u50 Z1705 50),Z2700⟩,⟨⟨(R u65 Z411 65),Z3833,(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1187 u23 23),(R u70 Z1946 70),(R Z2906 u119 119)⟩,⟨⟨Z596,Z3943,Z596,Z596⟩,Z1386,Z2156,(R (R Z3315 u112 112) u127 127)⟩,⟨⟨Z771,Z4026,Z771,Z771⟩,Z1508,Z2360,Z3501⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3724,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1009,Z4162,Z1009,Z1009⟩,(R u43 Z1760 43),(R u50 Z2754 50)⟩,⟨⟨Z450,Z3873,Z450,Z450⟩,(R u57 Z1226 57),(R u71 Z1997 71),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R Z630 u69 69),(R Z3963 u112 112),(R Z630 u69 69),(R Z630 u69 69)⟩,(R u91 Z1406 91),(R (R (R Z2270 u100 100) u107 107) u112 112),Z3341⟩,⟨⟨(R u65 Z824 65),Z4046,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1528,(R (R Z2459 u47 47) u64 64),Z3555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3608,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z876,Z4087,Z876,Z876⟩,(R Z1635 u95 95),(R u50 Z2560 50)⟩,⟨⟨(R u71 Z313 71),Z3778,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1071 6),(R Z1875 u5 5),Z2793⟩,⟨⟨(R Z522 u107 107),Z3907,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1280,(R u57 Z2070 57),(R Z3100 u122 122)⟩,⟨⟨(R u70 Z676 70),Z3989,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u31 Z1440 31),Z2315,Z3412⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3642,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u91 Z935 91),(R Z4109 u100 100),(R u91 Z935 91),(R u91 Z935 91)⟩,(R u65 Z1675 65),Z2644⟩,⟨⟨(R u1 Z379 1),Z3816,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1105,(R u6 Z1915 6),Z2859⟩,⟨⟨Z562,Z3929,Z562,Z562⟩,(R Z1319 u122 122),Z2124,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u71 Z730 71),Z4009,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1488,Z2339,Z3443⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3696,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z981,(R Z4141 u112 112),Z981,Z981⟩,Z1724,(R u55 Z2712 55)⟩,⟨⟨Z422,Z3840,Z422,Z422⟩,Z1198,(R u70 Z1951 70),(R Z2910 u119 119)⟩,⟨⟨Z607,Z3947,Z607,Z607⟩,Z1390,Z2165,Z3320⟩,⟨⟨(R Z791 u112 112),Z4030,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1512,Z2365,Z3510⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3739,(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R Z1028 u5 5) u23 23),(R (R Z1794 u100 100) u107 107),(R u50 Z2760 50)⟩,⟨⟨Z457,Z3877,Z457,Z457⟩,(R u121 (R u91 Z1246 91) 121),Z2011,Z3052⟩,⟨⟨(R u6 Z638 6),Z3969,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u91 Z1410 91),(R (R (R Z2274 u100 100) u107 107) u112 112),Z3359⟩,⟨⟨(R u65 Z832 65),Z4052,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u63 (R u31 Z1538 31) 63),(R u57 (R u50 Z2490 50) 57),Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3582,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z845,Z4059,Z845,Z845⟩,(R u31 Z1588 31),(R u57 Z2503 57)⟩,⟨⟨(R u7 Z294 7),Z3749,(R u7 Z294 7),(R u7 Z294 7)⟩,Z1039,Z1806,(R u50 Z2766 50)⟩,⟨⟨Z468,Z3896,Z468,Z468⟩,(R u121 (R u91 Z1257 91) 121),Z2025,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨(R u6 Z648 6),Z3974,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1415,(R (R Z2299 u47 47) u61 61),Z3378⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3616,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z897 u114 114),(R Z4094 u112 112),(R Z897 u114 114),(R Z897 u114 114)⟩,Z1640,(R (R (R u50 Z2567 50) u52 52) u58 58)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3786,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1079,Z1886,(R Z2804 u114 114)⟩,⟨⟨Z532,Z3914,Z532,Z532⟩,(R Z1292 u58 58),(R u57 (R u43 Z2080 43) 57),Z3178⟩,⟨⟨(R u7 Z688 7),Z3994,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1471,(R Z2327 u125 125),Z3424⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3654,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z951,Z4117,Z951,Z951⟩,Z1687,Z2682⟩,⟨⟨Z391,Z3824,Z391,Z391⟩,Z1163,(R u6 Z1924 6),Z2896⟩,⟨⟨Z577,Z3934,Z577,Z577⟩,(R (R u91 Z1369 91) u95 95),(R (R Z2141 u44 44) u58 58),Z3301⟩,⟨⟨Z751,Z4016,Z751,Z751⟩,Z1494,Z2345,Z3472⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3713,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z996,Z4153,Z996,Z996⟩,Z1746,Z2745⟩,⟨⟨Z434,Z3860,Z434,Z434⟩,Z1210,(R u55 (R u7 Z1968 7) 55),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z616,Z3954,Z616,Z616⟩,Z1395,(R u43 Z2185 43),Z3327⟩,⟨⟨(R u1 Z802 1),Z4037,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1518,(R Z2381 u112 112),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3591,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z856,(R Z4078 u100 100),Z856,Z856⟩,(R u31 Z1595 31),(R u121 Z2529 121)⟩,⟨⟨(R u71 Z302 71),Z3760,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1051 u69 69),(R (R Z1823 u44 44) u52 52),(R u50 Z2771 50)⟩,⟨⟨(R u43 Z478 43),Z3900,(R u43 Z478 43),(R u43 Z478 43)⟩,Z1269,Z2035,Z3086⟩,⟨⟨(R u70 Z661 70),Z3980,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1419,Z2303,Z3385⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3621,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R (R Z924 u23 23) u27 27),Z4099,(R (R Z924 u23 23) u27 27),(R (R Z924 u23 23) u27 27)⟩,(R u1 Z1650 1),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3792,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1093 70),Z1895,(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨(R Z549 u44 44),Z3918,(R Z549 u44 44),(R Z549 u44 44)⟩,Z1296,(R u121 Z2098 121),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u31 (R u7 Z700 7) 31),(R Z4000 u112 112),(R u31 (R u7 Z700 7) 31),(R u31 (R u7 Z700 7) 31)⟩,(R Z1479 u125 125),Z2331,Z3432⟩⟩,⟨⟨⟨Z162,Z3661,Z162,Z162⟩,⟨(R Z973 u52 52),Z4121,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u50 Z1699 50),(R (R Z2696 u100 100) u114 114)⟩,⟨⟨(R u65 Z403 65),Z3829,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1181,(R u70 Z1940 70),Z2902⟩,⟨⟨Z586,Z3940,Z586,Z586⟩,(R (R u91 Z1373 91) u95 95),Z2150,(R (R Z3311 u112 112) u127 127)⟩,⟨⟨Z760,Z4021,Z760,Z760⟩,Z1500,Z2353,Z3489⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3719,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1002,Z4158,Z1002,Z1002⟩,(R u43 Z1751 43),(R Z2751 u125 125)⟩,⟨⟨Z443,Z3864,Z443,Z443⟩,Z1216,(R u71 Z1988 71),(R u121 Z2942 121)⟩,⟨⟨Z625,Z3958,Z625,Z625⟩,(R u91 Z1403 91),(R (R (R (R u43 Z2195 43) u44 44) u47 47) u59 59),Z3335⟩,⟨⟨(R u1 Z811 1),Z4043,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1523,Z2450,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3602,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z866,Z4084,Z866,Z866⟩,Z1628,(R u50 Z2547 50)⟩,⟨⟨(R u71 Z310 71),Z3764,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u6 Z1063 6),Z1860,Z2783⟩,⟨⟨(R u91 Z503 91),Z3904,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1274,(R (R Z2063 u100 100) u112 112),Z3097⟩,⟨⟨(R u70 Z670 70),Z3984,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1428,Z2309,Z3401⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3633,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u91 Z929 91),(R (R Z4105 u100 100) u112 112),(R u91 Z929 91),(R u91 Z929 91)⟩,Z1661,(R Z2641 u119 119)⟩,⟨⟨(R u1 Z373 1),Z3810,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1100 70),(R u6 Z1909 6),(R u63 (R u55 Z2820 55) 63)⟩,⟨⟨(R Z553 u44 44),(R Z3924 u112 112),(R Z553 u44 44),(R Z553 u44 44)⟩,Z1316,(R Z2112 u107 107),Z3199⟩,⟨⟨(R u71 Z721 71),Z4006,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1485,Z2335,Z3437⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3670,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z977 u52 52),Z4136,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u50 Z1707 50),(R u55 Z2703 55)⟩,⟨⟨(R u65 Z412 65),Z3835,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1190,(R u70 Z1947 70),(R Z2907 u119 119)⟩,⟨⟨Z599,Z3944,Z599,Z599⟩,Z1387,Z2158,Z3317⟩,⟨⟨Z777,Z4027,Z777,Z777⟩,Z1509,Z2361,Z3505⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3733,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1013,Z4163,Z1013,Z1013⟩,(R u43 Z1763 43),Z2755⟩,⟨⟨Z451,Z3874,Z451,Z451⟩,(R u57 Z1234 57),(R u71 Z1999 71),(R u121 Z3027 121)⟩,⟨⟨(R Z631 u69 69),(R Z3964 u112 112),(R Z631 u69 69),(R Z631 u69 69)⟩,(R u91 Z1407 91),(R (R (R Z2271 u100 100) u107 107) u112 112),Z3351⟩,⟨⟨(R u65 Z826 65),Z4049,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1531,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3610,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z882,Z4088,Z882,Z882⟩,(R Z1636 u95 95),(R (R (R u50 Z2562 50) u52 52) u58 58)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3780,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u6 Z1073 6),(R Z1876 u5 5),Z2794⟩,⟨⟨Z527,Z3908,Z527,Z527⟩,Z1281,(R u57 Z2072 57),(R Z3101 u122 122)⟩,⟨⟨(R u70 Z677 70),Z3990,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1453 u61 61),Z2317,Z3413⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3645,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z937,(R Z4110 u100 100),Z937,Z937⟩,(R u65 Z1676 65),(R Z2645 u119 119)⟩,⟨⟨(R u1 Z382 1),Z3817,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1139 71),(R u6 Z1918 6),(R u55 Z2862 55)⟩,⟨⟨Z566,Z3930,Z566,Z566⟩,(R Z1320 u122 122),Z2126,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R Z735 u95 95),Z4010,(R Z735 u95 95),(R Z735 u95 95)⟩,Z1490,Z2340,Z3445⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3707,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z984,(R Z4142 u112 112),Z984,Z984⟩,(R (R Z1742 u100 100) u114 114),(R Z2725 u61 61)⟩,⟨⟨Z424,Z3841,Z424,Z424⟩,Z1200,Z1952,Z2911⟩,⟨⟨Z609,Z3948,Z609,Z609⟩,Z1391,(R Z2166 u122 122),Z3321⟩,⟨⟨Z792,Z4032,Z792,Z792⟩,Z1513,Z2372,Z3512⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3741,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1032,(R (R Z1796 u100 100) u107 107),Z2761⟩,⟨⟨Z459,Z3878,Z459,Z459⟩,(R u121 Z1249 121),Z2016,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z641 6),Z3970,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u91 Z1411 91),Z2276,Z3372⟩,⟨⟨(R u65 Z834 65),Z4054,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u63 (R u31 Z1544 31) 63),(R u57 (R u50 Z2493 50) 57),Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3585,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z847,Z4060,Z847,Z847⟩,(R u31 Z1589 31),(R u57 Z2505 57)⟩,⟨⟨(R u7 Z296 7),Z3756,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1041,Z1812,Z2767⟩,⟨⟨Z469,Z3897,Z469,Z469⟩,(R u121 (R u91 Z1258 91) 121),Z2028,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u6 Z650 6),Z3975,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1416,(R (R Z2300 u47 47) u61 61),Z3380⟩⟩,⟨⟨⟨Z35,Z3617,Z35,Z35⟩,⟨Z898,Z4096,Z898,Z898⟩,(R u1 Z1644 1),Z2594⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3787,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1086 70),Z1889,(R Z2805 u114 114)⟩,⟨⟨Z533,(R Z3915 u100 100),Z533,Z533⟩,(R Z1293 u58 58),(R u57 Z2081 57),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z691 7),Z3997,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1476 u95 95) u125 125),(R Z2328 u125 125),Z3425⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3656,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z954,Z4118,Z954,Z954⟩,Z1693,Z2691⟩,⟨⟨(R u65 Z396 65),Z3825,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1174,(R u6 Z1925 6),Z2897⟩,⟨⟨Z578,Z3935,Z578,Z578⟩,(R (R u91 Z1370 91) u95 95),(R Z2142 u58 58),Z3303⟩,⟨⟨Z752,Z4018,Z752,Z752⟩,Z1496,Z2346,Z3473⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3715,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z998,Z4154,Z998,Z998⟩,Z1747,(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z437,Z3861,Z437,Z437⟩,Z1212,(R u7 Z1971 7),(R u121 Z2936 121)⟩,⟨⟨Z618,(R Z3955 u100 100),Z618,Z618⟩,(R Z1396 u27 27),(R (R (R (R u43 Z2191 43) u44 44) u47 47) u59 59),Z3328⟩,⟨⟨(R u1 Z804 1),Z4039,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1519,(R (R (R Z2429 u107 107) u112 112) u127 127),Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3593,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u50 Z858 50),Z4079,(R u50 Z858 50),(R u50 Z858 50)⟩,(R Z1613 u64 64),(R u121 Z2531 121)⟩,⟨⟨(R u71 Z303 71),Z3761,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1053 u69 69),(R (R Z1824 u44 44) u52 52),Z2777⟩,⟨⟨(R u43 Z481 43),Z3901,(R u43 Z481 43),(R u43 Z481 43)⟩,Z1270,Z2040,Z3087⟩,⟨⟨(R u70 Z664 70),Z3981,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1420,Z2304,Z3386⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3623,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z925,Z4100,Z925,Z925⟩,(R u1 Z1653 1),Z2624⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3801,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1095 70),(R Z1900 u69 69),(R u55 Z2812 55)⟩,⟨⟨(R Z550 u44 44),Z3921,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1301,(R u121 Z2100 121),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u31 (R u7 Z703 7) 31),Z4003,(R u31 (R u7 Z703 7) 31),(R u31 (R u7 Z703 7) 31)⟩,(R (R Z1480 u95 95) u125 125),Z2332,Z3433⟩⟩,⟨⟨⟨Z163,Z3663,Z163,Z163⟩,⟨(R Z974 u52 52),(R Z4132 u112 112),(R Z974 u52 52),(R Z974 u52 52)⟩,(R u50 Z1701 50),(R (R Z2697 u100 100) u114 114)⟩,⟨⟨(R u65 Z405 65),Z3830,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1184 u23 23),(R u70 Z1941 70),Z2903⟩,⟨⟨Z587,Z3941,Z587,Z587⟩,(R (R u91 Z1374 91) u95 95),Z2152,(R (R Z3313 u112 112) u127 127)⟩,⟨⟨Z761,Z4023,Z761,Z761⟩,Z1502,Z2354,Z3491⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3721,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1003,Z4159,Z1003,Z1003⟩,Z1752,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z446,Z3866,Z446,Z446⟩,(R u57 Z1223 57),(R u71 Z1991 71),(R u121 Z2943 121)⟩,⟨⟨(R Z627 u69 69),Z3961,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u91 Z1404 91),(R (R (R u43 Z2196 43) u47 47) u59 59),Z3337⟩,⟨⟨Z814,Z4044,Z814,Z814⟩,Z1525,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3603,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z872,Z4085,Z872,Z872⟩,Z1629,(R u50 Z2548 50)⟩,⟨⟨(R u71 Z311 71),Z3775,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1067 6),Z1869,Z2787⟩,⟨⟨(R u91 Z506 91),Z3905,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1275,Z2064,Z3098⟩,⟨⟨(R u70 Z673 70),Z3987,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u31 Z1429 31),Z2311,Z3403⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3635,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z931,(R Z4107 u100 100),Z931,Z931⟩,(R u65 Z1670 65),(R Z2642 u119 119)⟩,⟨⟨(R u1 Z376 1),Z3811,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1102 70),(R u6 Z1912 6),(R u63 (R u55 Z2823 55) 63)⟩,⟨⟨Z557,Z3927,Z557,Z557⟩,(R Z1317 u122 122),Z2117,Z3200⟩,⟨⟨(R u71 Z723 71),Z4007,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1486,Z2336,Z3439⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3689,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z978,Z4137,Z978,Z978⟩,(R u50 Z1710 50),(R u55 Z2704 55)⟩,⟨⟨Z417,Z3837,Z417,Z417⟩,Z1194,(R u70 Z1949 70),(R Z2908 u119 119)⟩,⟨⟨(R Z601 u5 5),Z3945,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1388,Z2161,Z3318⟩,⟨⟨(R Z787 u112 112),Z4028,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1510,Z2362,Z3508⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3735,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1022,Z4165,Z1022,Z1022⟩,Z1769,(R u50 Z2758 50)⟩,⟨⟨Z453,Z3875,Z453,Z453⟩,(R u57 Z1235 57),(R u71 Z2002 71),(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z633,Z3967,Z633,Z633⟩,(R u91 Z1408 91),(R (R Z2272 u107 107) u112 112),Z3352⟩,⟨⟨(R u65 Z828 65),Z4050,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1532,(R (R Z2461 u44 44) u64 64),Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3611,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z894 u114 114),(R Z4090 u100 100),(R Z894 u114 114),(R Z894 u114 114)⟩,(R Z1637 u95 95),(R (R (R u50 Z2563 50) u52 52) u58 58)⟩,⟨⟨Z315,Z3782,Z315,Z315⟩,(R u6 Z1074 6),Z1881,(R Z2800 u114 114)⟩,⟨⟨Z528,Z3911,Z528,Z528⟩,Z1283,(R u57 Z2074 57),(R Z3102 u122 122)⟩,⟨⟨(R u70 Z679 70),(R Z3991 u100 100),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1459,(R Z2323 u125 125),Z3415⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3651,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u91 Z939 91),(R Z4111 u100 100),(R u91 Z939 91),(R u91 Z939 91)⟩,(R u65 Z1679 65),(R Z2646 u119 119)⟩,⟨⟨(R u1 Z383 1),Z3818,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1142 71),(R u6 Z1920 6),(R u55 Z2869 55)⟩,⟨⟨Z569,Z3931,Z569,Z569⟩,(R Z1321 u122 122),Z2135,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z739,Z4011,Z739,Z739⟩,Z1491,Z2341,Z3446⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3708,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z986,(R Z4143 u112 112),Z986,Z986⟩,(R (R Z1743 u100 100) u114 114),Z2732⟩,⟨⟨Z425,Z3854,Z425,Z425⟩,Z1202,Z1958,(R u57 Z2926 57)⟩,⟨⟨Z610,Z3951,Z610,Z610⟩,Z1392,(R Z2167 u122 122),Z3322⟩,⟨⟨(R u1 Z795 1),Z4034,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1514,Z2374,Z3514⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3742,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1034,(R (R Z1797 u100 100) u107 107),Z2762⟩,⟨⟨Z460,Z3879,Z460,Z460⟩,(R u121 Z1251 121),Z2019,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z642 6),Z3971,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1412,Z2281,Z3373⟩,⟨⟨(R u65 Z835 65),(R Z4055 u112 112),(R u65 Z835 65),(R u65 Z835 65)⟩,(R u63 (R u31 Z1550 31) 63),(R u57 (R u50 Z2496 50) 57),Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3586,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u50 Z849 50),Z4061,(R u50 Z849 50),(R u50 Z849 50)⟩,(R u31 Z1590 31),(R u121 Z2525 121)⟩,⟨⟨(R (R u7 (R Z298 u5 5) 7) u23 23),Z3758,(R (R u7 (R Z298 u5 5) 7) u23 23),(R (R u7 (R Z298 u5 5) 7) u23 23)⟩,Z1045,(R (R Z1820 u44 44) u52 52),Z2768⟩,⟨⟨Z472,Z3898,Z472,Z472⟩,(R u121 Z1260 121),Z2033,Z3083⟩,⟨⟨(R u6 Z651 6),Z3976,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1417,(R Z2301 u61 61),Z3382⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3619,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z902,Z4097,Z902,Z902⟩,(R u1 Z1647 1),(R u55 Z2606 55)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3789,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1089 70),Z1890,(R u55 Z2807 55)⟩,⟨⟨Z538,(R Z3916 u100 100),Z538,Z538⟩,(R Z1294 u58 58),(R u57 Z2083 57),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u31 (R u7 Z694 7) 31),Z3998,(R u31 (R u7 Z694 7) 31),(R u31 (R u7 Z694 7) 31)⟩,(R (R Z1477 u95 95) u125 125),Z2329,Z3427⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3658,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z963,Z4119,Z963,Z963⟩,(R u50 Z1696 50),(R (R Z2694 u100 100) u114 114)⟩,⟨⟨(R u65 Z399 65),Z3827,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1176,(R u70 Z1935 70),Z2898⟩,⟨⟨Z579,Z3936,Z579,Z579⟩,(R (R u91 Z1371 91) u95 95),(R (R Z2143 u44 44) u58 58),Z3305⟩,⟨⟨Z755,Z4019,Z755,Z755⟩,Z1497,Z2348,Z3477⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3716,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1000,Z4155,Z1000,Z1000⟩,(R u43 Z1748 43),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z440,Z3862,Z440,Z440⟩,Z1213,(R u55 (R u7 Z1974 7) 55),(R u121 Z2937 121)⟩,⟨⟨Z619,(R Z3956 u100 100),Z619,Z619⟩,(R Z1400 u27 27),(R (R (R (R u43 Z2193 43) u44 44) u47 47) u59 59),Z3331⟩,⟨⟨(R u1 Z806 1),(R Z4040 u112 112),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1520,(R (R (R Z2431 u107 107) u112 112) u127 127),Z3524⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3595,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u50 Z860 50),Z4081,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1624,(R u121 Z2532 121)⟩,⟨⟨(R u71 Z308 71),Z3762,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1056 u69 69),(R (R Z1825 u44 44) u52 52),Z2781⟩,⟨⟨(R Z495 u27 27),Z3902,(R Z495 u27 27),(R Z495 u27 27)⟩,Z1271,(R (R Z2059 u100 100) u112 112),Z3095⟩,⟨⟨(R u70 Z667 70),Z3982,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1421,Z2306,Z3388⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3627,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u91 Z926 91),(R Z4102 u100 100),(R u91 Z926 91),(R u91 Z926 91)⟩,(R u1 Z1656 1),Z2630⟩,⟨⟨Z368,Z3803,Z368,Z368⟩,(R u70 Z1097 70),(R Z1901 u69 69),(R u63 (R u55 Z2814 55) 63)⟩,⟨⟨(R Z551 u44 44),Z3922,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1307,(R u121 Z2107 121),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u71 Z714 71),Z4004,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1481,Z2333,Z3434⟩⟩,⟨⟨⟨Z164,Z3665,Z164,Z164⟩,⟨(R Z975 u52 52),Z4134,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1704,(R (R Z2699 u100 100) u114 114)⟩,⟨⟨(R u65 Z409 65),Z3831,(R u65 Z409 65),(R u65 Z409 65)⟩,(R Z1186 u23 23),(R u70 Z1944 70),Z2904⟩,⟨⟨Z590,Z3942,Z590,Z590⟩,Z1375,Z2154,(R (R Z3314 u112 112) u127 127)⟩,⟨⟨Z768,(R Z4024 u112 112),Z768,Z768⟩,Z1505,Z2355,Z3500⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3722,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1004,Z4160,Z1004,Z1004⟩,(R u43 Z1754 43),Z2753⟩,⟨⟨Z448,Z3868,Z448,Z448⟩,(R u57 Z1225 57),(R u71 Z1993 71),(R u121 Z2944 121)⟩,⟨⟨(R Z628 u69 69),Z3962,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u91 Z1405 91),Z2265,Z3339⟩,⟨⟨(R u65 Z821 65),Z4045,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1526,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3606,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z873,Z4086,Z873,Z873⟩,(R Z1634 u95 95),(R u50 Z2551 50)⟩,⟨⟨(R u71 Z312 71),Z3776,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1069 6),(R Z1874 u5 5),Z2788⟩,⟨⟨(R u91 Z512 91),Z3906,(R u91 Z512 91),(R u91 Z512 91)⟩,Z1277,(R u57 (R u43 Z2067 43) 57),(R Z3099 u122 122)⟩,⟨⟨(R u70 Z674 70),Z3988,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u31 Z1431 31),Z2313,Z3405⟩⟩,⟨⟨⟨Z88,Z3641,Z88,Z88⟩,⟨(R u91 Z933 91),(R Z4108 u100 100),(R u91 Z933 91),(R u91 Z933 91)⟩,(R u65 Z1673 65),(R Z2643 u119 119)⟩,⟨⟨(R u1 Z377 1),Z3813,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1103 70),(R u6 Z1914 6),(R u55 (R Z2829 u23 23) 55)⟩,⟨⟨Z560,Z3928,Z560,Z560⟩,(R Z1318 u122 122),Z2122,Z3204⟩,⟨⟨(R u71 Z727 71),Z4008,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1487,Z2337,Z3441⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3690,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z980,Z4138,Z980,Z980⟩,Z1715,Z2707⟩,⟨⟨Z421,Z3839,Z421,Z421⟩,Z1196,(R u70 Z1950 70),(R Z2909 u119 119)⟩,⟨⟨(R Z602 u5 5),Z3946,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1389,(R Z2164 u122 122),Z3319⟩,⟨⟨(R Z789 u112 112),Z4029,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1511,Z2363,Z3509⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3737,(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R Z1027 u5 5) u23 23),Z1784,(R u50 Z2759 50)⟩,⟨⟨Z454,Z3876,Z454,Z454⟩,(R Z1237 u27 27),(R Z2005 u119 119),(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u6 Z635 6),Z3968,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u91 Z1409 91),(R (R Z2273 u100 100) u107 107),Z3353⟩,⟨⟨(R u65 Z830 65),(R Z4051 u100 100),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1533,Z2488,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3613,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z895 u114 114),Z4091,(R Z895 u114 114),(R Z895 u114 114)⟩,(R Z1638 u95 95),(R (R (R u50 Z2565 50) u52 52) u58 58)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3783,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u6 Z1076 6),Z1883,(R Z2801 u114 114)⟩,⟨⟨Z529,Z3912,Z529,Z529⟩,Z1286,(R u57 (R u43 Z2076 43) 57),(R Z3104 u122 122)⟩,⟨⟨Z682,(R Z3992 u100 100),Z682,Z682⟩,Z1460,(R Z2325 u125 125),Z3417⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3652,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u91 Z942 91),Z4114,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u65 Z1681 65),Z2678⟩,⟨⟨(R u1 Z385 1),Z3820,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u71 Z1148 71),(R u6 Z1921 6),Z2875⟩,⟨⟨Z574,Z3932,Z574,Z574⟩,(R u91 Z1350 91),(R (R Z2138 u44 44) u58 58),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z746,Z4012,Z746,Z746⟩,Z1492,Z2342,Z3469⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3710,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z990,(R Z4144 u112 112),Z990,Z990⟩,(R Z1744 u114 114),Z2733⟩,⟨⟨Z431,Z3858,Z431,Z431⟩,Z1204,(R u7 Z1962 7),(R u57 Z2927 57)⟩,⟨⟨Z612,Z3952,Z612,Z612⟩,Z1393,(R Z2168 u122 122),Z3323⟩,⟨⟨(R u1 Z798 1),Z4035,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1516,(R Z2377 u112 112),Z3515⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3743,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1035,Z1800,(R u50 Z2764 50)⟩,⟨⟨Z463,Z3881,Z463,Z463⟩,(R u121 Z1252 121),Z2022,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z644 6),Z3972,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1413,Z2283,Z3375⟩,⟨⟨(R u65 Z837 65),Z4057,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u31 (R (R Z1555 u23 23) u27 27) 31),(R u57 (R u50 Z2497 50) 57),Z3570⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471488 ok2471488)
