import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2471483 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9372026984762365821102) (lf 155653) (lf 155653)) (node (lf 6644129827) (lf 11275395112) (lf 6644129827) (lf 6644129827)) (lf 68723570860085) (lf 136903762043033)) (node (node (lf 385055) (lf 1153060608667254972) (lf 385055) (lf 385055)) (node (lf 128104447385737) (lf 123155503644696) (lf 128104447385737) (lf 128104447385737)) (lf 1153025970829459632) (lf 123710025195727)) (node (node (lf 7822230220957683957892) (lf 3227925) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040452267) (lf 126458199326806) (lf 16040452267) (lf 16040452267)) (lf 40136872591368) (lf 1053968771877191842)) (node (node (lf 4093878299) (lf 3195229) (lf 4093878299) (lf 4093878299)) (lf 12819308723) (lf 62128917192783) (lf 8389501035))) (node (node (node (lf 1089541) (lf 141303419363561) (lf 1089541) (lf 1089541)) (node (lf 29140078370853) (lf 15436144742) (lf 29140078370853) (lf 29140078370853)) (lf 12685058221) (lf 999920078253801626)) (node (node (lf 270353) (lf 141304359002353) (lf 270353) (lf 270353)) (node (lf 129204361732267) (lf 131952670539816) (lf 129204361732267) (lf 129204361732267)) (lf 15235326147) (lf 8265145767599913156766)) (node (node (lf 7895918115861830975622) (lf 3227941) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16174686383) (lf 136354475212896) (lf 16174686383) (lf 16174686383)) (lf 129207314768067) (lf 131407277777123)) (node (node (lf 12684861589) (lf 3252619) (lf 12684861589) (lf 12684861589)) (lf 66524279119897) (lf 5839167571) (lf 139104127639757))) (node (node (node (lf 1368199) (lf 9445818464106941382832) (lf 1368199) (lf 1368199)) (node (lf 56628003266595) (lf 12080783412) (lf 56628003266595) (lf 56628003266595)) (lf 17114325179) (lf 12839492374438441746460)) (node (node (lf 10134659219) (lf 17249018097) (lf 10134659219) (lf 10134659219)) (node (lf 3288703013) (lf 12482838586) (lf 3288703013) (lf 3288703013)) (lf 117111747289283) (lf 123710025212065)) (node (node (lf 101715094462613) (lf 3277107) (lf 101715094462613) (lf 101715094462613)) (node (lf 12148170899) (lf 139654620758136) (lf 12148170899) (lf 12148170899)) (lf 14832738507) (lf 136904835915945)) (node (node (lf 10805829783) (lf 12080685108) (lf 10805829783) (lf 10805829783)) (lf 16711622837) (lf 121510599237781) (lf 62129856897071))) (node (node (node (lf 630829) (lf 136904768684216) (lf 630829) (lf 630829)) (node (lf 31338833174565) (lf 15704662122) (lf 31338833174565) (lf 31338833174565)) (lf 17248542909) (lf 139103053717709)) (node (node (lf 46732801187861) (lf 3211529) (lf 46732801187861) (lf 46732801187861)) (node (lf 8707709976289488486564) (lf 15704342600) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 98531217821735768159698950) (lf 9445746397715736690848)) (node (node (lf 1270031589472165906) (lf 3162439) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 270246767524986900) (lf 6375989319) (lf 130307900334283)) (node (node (lf 10805829789) (lf 15704563818) (lf 10805829789) (lf 10805829789)) (lf 270248416591036442) (lf 51682885550102) (lf 132507192090799)))) (node (node (node (node (lf 548899) (lf 62129856946257) (lf 548899) (lf 548899)) (node (lf 12013838499) (lf 12483354682) (lf 12013838499) (lf 12013838499)) (lf 68723570810909) (lf 136904298930329)) (node (node (lf 1302673) (lf 8523726910) (lf 1302673) (lf 1302673)) (node (lf 8560081976655523119240) (lf 136349643374616) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1153024871049330848) (lf 140202833862871)) (node (node (lf 47830836387863) (lf 3227927) (lf 47830836387863) (lf 47830836387863)) (node (lf 8781505959783715651750) (lf 138552827412566) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1486230763086635074) (lf 7315431461)) (node (node (lf 6241394717) (lf 3277151) (lf 6241394717) (lf 6241394717)) (lf 12819259559) (lf 62128917192777) (lf 68726792478765))) (node (node (node (lf 565253) (lf 141303419347177) (lf 565253) (lf 565253)) (node (lf 88253503491431971867082756) (lf 16107233392) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 16980091037) (lf 122060489179290)) (node (node (lf 1319057) (lf 141304358969569) (lf 1319057) (lf 1319057)) (node (lf 102816082649251) (lf 102266661453876) (lf 102816082649251) (lf 102816082649251)) (lf 1017924579749298371) (lf 9371950412022486253726)) (node (node (lf 18143619768329) (lf 3227943) (lf 18143619768329) (lf 18143619768329)) (node (lf 16174686377) (lf 131956831289446) (lf 16174686377) (lf 16174686377)) (lf 5167996997) (lf 131407277777063)) (node (node (lf 1302559) (lf 1105925) (lf 1302559) (lf 1302559)) (lf 1515701) (lf 5839151123) (lf 1135039063399416012))) (node (node (node (lf 79790579942186610048679940) (lf 679987) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11342766243) (lf 1187912) (lf 11342766243) (lf 11342766243)) (lf 17114325167) (lf 139103322218715)) (node (node (lf 12013723795) (lf 3162371) (lf 12013723795) (lf 12013723795)) (node (lf 7315234853) (lf 123157785346106) (lf 7315234853) (lf 7315234853)) (lf 116561924366468) (lf 141302345490593)) (node (node (lf 119309428007063) (lf 3309881) (lf 119309428007063) (lf 119309428007063)) (lf 12550824099) (lf 15906513101) (lf 136355080093864)) (node (node (lf 12819095707) (lf 1089608) (lf 12819095707) (lf 12819095707)) (lf 12416524441) (lf 990910679573102740) (lf 61030076833871))) (node (node (node (lf 1679505) (lf 8389492828) (lf 1679505) (lf 1679505)) (node (lf 2066251531580122365960) (lf 16644186232) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 17248542897) (lf 9298154428528259072156)) (node (node (lf 86321931657363) (lf 3195149) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449485359) (lf 17046683720) (lf 7449485359) (lf 7449485359)) (lf 127008023109831) (lf 876643)) (node (node (lf 120407060603027) (lf 3162443) (lf 120407060603027) (lf 120407060603027)) (lf 103916265447603) (lf 14027448519) (lf 131407411765419)) (node (node (lf 10805813401) (lf 16644087928) (lf 10805813401) (lf 10805813401)) (lf 103916399648923) (lf 119311441649815) (lf 140203907735759)))) (node (node (node (node (lf 1597573) (lf 62129789829168) (lf 1597573) (lf 1597573)) (node (lf 15235080355) (lf 14228185172) (lf 15235080355) (lf 15235080355)) (lf 12685107373) (lf 1117012018962530456)) (node (node (lf 1433735) (lf 141304358756543) (lf 1433735) (lf 1433735)) (node (lf 1400875) (lf 102265856147496) (lf 1400875) (lf 1400875)) (lf 5570601027) (lf 122610245099727)) (node (node (lf 118207768879251) (lf 3244315) (lf 118207768879251) (lf 118207768879251)) (node (lf 11215841098488869093392) (lf 15705260138) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 120410416455883) (lf 59380205125668)) (node (node (lf 3394471143134332141588) (lf 3244397) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 104465954128038) (lf 123709085573325) (lf 68727060930637))) (node (node (node (lf 1613957) (lf 132507057660081) (lf 1613957) (lf 1613957)) (node (lf 99517413531813) (lf 16912539772) (lf 99517413531813) (lf 99517413531813)) (lf 1564735) (lf 53332555767837)) (node (node (lf 1543675923) (lf 17249067233) (lf 1543675923) (lf 1543675923)) (node (lf 837765199746654370) (lf 14631206964) (lf 837765199746654370) (lf 837765199746654370)) (lf 46734412128323) (lf 53332689952801)) (node (node (lf 2066179465188917542920) (lf 3195179) (lf 2066179465188917542920) (lf 2066179465188917542920)) (node (lf 3557187619) (lf 131957099724906) (lf 3557187619) (lf 3557187619)) (lf 6241787981) (lf 131407143297191)) (node (node (lf 6375612447) (lf 1187845) (lf 6375612447) (lf 6375612447)) (lf 1515689) (lf 51132995624981) (lf 1135039063399170220))) (node (node (node (lf 756683911430455428) (lf 2039929) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 15503532199) (lf 14362484822) (lf 15503532199) (lf 15503532199)) (lf 17114325179) (lf 121510733455517)) (node (node (lf 29138736029715) (lf 3227907) (lf 29138736029715) (lf 29138736029715)) (node (lf 12684992683) (lf 136351925076026) (lf 12684992683) (lf 12684992683)) (lf 47834058006599) (lf 123709890896033)) (node (node (lf 119307817394313) (lf 3244351) (lf 119307817394313) (lf 119307817394313)) (lf 31339638579221) (lf 8707854109071898132676) (lf 59930565173291)) (node (node (lf 14966841503) (lf 14362386518) (lf 14966841503) (lf 14966841503)) (lf 1531963) (lf 990910679573102740) (lf 69826438291535))) (node (node (node (lf 1417373) (lf 141304224653533) (lf 1417373) (lf 1417373)) (node (lf 252227970163589128) (lf 17046839422) (lf 252227970163589128) (lf 252227970163589128)) (lf 17248526521) (lf 69825498701911)) (node (node (lf 117108525670547) (lf 3326221) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449468967) (lf 126458065109076) (lf 7449468967) (lf 7449468967)) (lf 1035945575865442438) (lf 6913024067)) (node (node (lf 120409073901723) (lf 3342667) (lf 120409073901723) (lf 120409073901723)) (lf 101716973625493) (lf 14966972619) (lf 1071986469458493610)) (node (node (lf 8264866511433774596240) (lf 17046741118) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 855787295844221098) (lf 118761685827734) (lf 131407411994799)))) (node (node (node (node (lf 1335443) (lf 62129655382064) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 1785991) (lf 1351717) (lf 1351717)) (lf 103916399665309) (lf 122610379350171)) (node (node (lf 1695919) (lf 140754602934462) (lf 1695919) (lf 1695919)) (node (lf 10994520702001000833058) (lf 14631108648) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 6644359235) (lf 140202699612319)) (node (node (lf 10671546515) (lf 3277089) (lf 10671546515) (lf 10671546515)) (node (lf 11879702701) (lf 17047437438) (lf 11879702701) (lf 11879702701)) (lf 129207314784459) (lf 60480052543558)) (node (node (lf 14832345243) (lf 3211631) (lf 14832345243) (lf 14832345243)) (lf 104465551376534) (lf 1008921229322190992) (lf 110016824881924623630434348))) (node (node (node (lf 319495) (lf 9445818464107210014928) (lf 319495) (lf 319495)) (node (lf 810742502202318980) (lf 10201735192) (lf 810742502202318980) (lf 810742502202318980)) (lf 1432213954964602910) (lf 68725718556701)) (node (node (lf 1812127763) (lf 141304224686305) (lf 1812127763) (lf 1812127763)) (node (lf 1417261) (lf 131953475846196) (lf 1417261) (lf 1417261)) (lf 5167980613) (lf 53332488618016)) (node (node (lf 252219172996694024) (lf 3211569) (lf 252219172996694024) (lf 252219172996694024)) (node (lf 11289668610479358230546) (lf 136355548954736) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 7315628109) (lf 1071984270166769830)) (node (node (lf 4228112407) (lf 10201636888) (lf 4228112407) (lf 4228112407)) (lf 16711622825) (lf 50583239802900) (lf 62129856929871))) (node (node (node (lf 237573) (lf 136904835801273) (lf 237573) (lf 237573)) (node (lf 15503581351) (lf 15033573472) (lf 15503581351) (lf 15503581351)) (lf 17114325151) (lf 139103322218709)) (node (node (lf 46732801122323) (lf 3293443) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906250925) (lf 14362001480) (lf 15906250925) (lf 15906250925)) (lf 56630687883331) (lf 9445746397716005191888)) (node (node (lf 7969822186296669536392) (lf 3195205) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 33538930286613) (lf 6376005711) (lf 486447590205374506)) (node (node (lf 53328528777241) (lf 15033475168) (lf 53328528777241) (lf 53328528777241)) (lf 34638576050203) (lf 52232641372183) (lf 110621361574202983892762670))) (node (node (node (lf 253969) (lf 140754468831420) (lf 253969) (lf 253969)) (node (lf 128104984289447) (lf 10201137176) (lf 128104984289447) (lf 128104984289447)) (lf 17248493745) (lf 69825364418639)) (node (node (lf 117110136316053) (lf 3260687) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819243183) (lf 138552693194836) (lf 12819243183) (lf 12819243183)) (lf 44535120437257) (lf 15504007363)) (node (node (lf 981886983952629915) (lf 3162451) (lf 981886983952629915) (lf 981886983952629915)) (lf 846777897163571348) (lf 16040845519) (lf 7584194667)) (node (node (lf 3422855203) (lf 1187975) (lf 3422855203) (lf 3422855203)) (lf 855786745484361882) (lf 136903762043093) (lf 140203773452463))))) (node (node (node (node (node (lf 286725) (lf 9372026984762097385646) (lf 286725) (lf 286725)) (node (lf 3615787041520735256611) (lf 12080021511) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 68723570860077) (lf 136904298930389)) (node (node (lf 647199) (lf 2089087) (lf 647199) (lf 647199)) (node (lf 128105521225897) (lf 126454038577176) (lf 128105521225897) (lf 128105521225897)) (lf 1153025970829459616) (lf 140202833862875)) (node (node (lf 7822230220957885309060) (lf 3277077) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819226791) (lf 128657222615126) (lf 12819226791) (lf 12819226791)) (lf 43985364631560) (lf 7315677253)) (node (node (lf 6241361947) (lf 3244381) (lf 6241361947) (lf 6241361947)) (lf 12416606359) (lf 53331750395977) (lf 7315742797))) (node (node (node (lf 73733) (lf 132507192074449) (lf 73733) (lf 73733)) (node (lf 3020234789) (lf 15704342535) (lf 3020234789) (lf 3020234789)) (lf 12685058205) (lf 122060556427418)) (node (node (lf 401425) (lf 141304359002337) (lf 401425) (lf 401425)) (node (lf 102815948431523) (lf 136350717116456) (lf 102815948431523) (lf 102815948431523)) (lf 13624729795) (lf 9371954918371161194654)) (node (node (lf 1253401) (lf 3309861) (lf 1253401) (lf 1253401)) (node (lf 11879686313) (lf 138553498501216) (lf 11879686313) (lf 11879686313)) (lf 981897982156300482) (lf 128108608643271)) (node (node (lf 14832345237) (lf 3187075) (lf 14832345237) (lf 14832345237)) (lf 66524279021593) (lf 5704933443) (lf 139104127639725))) (node (node (node (lf 1630343) (lf 9445818463007429755056) (lf 1630343) (lf 1630343)) (node (lf 10846892702916925472774) (lf 12482723857) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 1564847) (lf 12839492372788570325020)) (node (node (lf 10403094675) (lf 17249018081) (lf 10403094675) (lf 10403094675)) (node (lf 4094042157) (lf 116560715481146) (lf 4094042157) (lf 4094042157)) (lf 112163408068740) (lf 141302345490649)) (node (node (lf 119307280507029) (lf 3178809) (lf 119307280507029) (lf 119307280507029)) (node (lf 1532083) (lf 139654889193596) (lf 1532083) (lf 1532083)) (lf 15906480331) (lf 136905372803241)) (node (node (lf 12819112095) (lf 12482723845) (lf 12819112095) (lf 12819112095)) (lf 101716973658265) (lf 119311307415701) (lf 69826572574799))) (node (node (node (lf 9887797121271134814212) (lf 1153058409375531192) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786663433) (lf 16107044881) (lf 26940786663433) (lf 26940786663433)) (lf 12819308721) (lf 139103053717661)) (node (node (lf 83417800140907063963435012) (lf 3227913) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1433647) (lf 16107044936) (lf 1433647) (lf 1433647)) (lf 118211393151171) (lf 9445746396616225063072)) (node (node (lf 102815008792731) (lf 3211591) (lf 102815008792731) (lf 102815008792731)) (lf 252230719546621972) (lf 7449731143) (lf 130307900334251)) (node (node (lf 10805829785) (lf 16107044869) (lf 10805829785) (lf 10805829785)) (lf 279255615845777434) (lf 423386199232135190) (lf 140203907735783)))) (node (node (node (node (lf 9518817198302440767492) (lf 62129856946225) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15235063971) (lf 589831) (lf 15235063971) (lf 15235063971)) (lf 11658617006051033448476) (lf 1117015867454570708)) (node (node (lf 1433745) (lf 8523595838) (lf 1433745) (lf 1433745)) (node (lf 8560118005452542083208) (lf 138548666662936) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1597507) (lf 123710025162911)) (node (node (lf 10256524826167014998022) (lf 3277079) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1450033) (lf 139652339056726) (lf 1450033) (lf 1450033)) (lf 1486246156383649867) (lf 7248560196)) (node (node (lf 4093878293) (lf 3318163) (lf 4093878293) (lf 4093878293)) (lf 12819259543) (lf 101553310987325458780586000) (lf 8389533805))) (node (node (node (lf 1122437) (lf 132507057856721) (lf 1122437) (lf 1122437)) (node (lf 95119098552483) (lf 16643981319) (lf 95119098552483) (lf 95119098552483)) (lf 139100905971885) (lf 1810525)) (node (node (lf 1450129) (lf 17249067257) (lf 1450129) (lf 1450129)) (node (lf 129204361715875) (lf 12080185396) (lf 129204361715875) (lf 129204361715875)) (lf 1613893) (lf 1843297)) (node (node (lf 31337759301641) (lf 3309863) (lf 31337759301641) (lf 31337759301641)) (node (lf 8855234388183685070992) (lf 136354877866086) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 6241755211) (lf 128108608413863)) (node (node (lf 2214846491) (lf 1089543) (lf 2214846491) (lf 2214846491)) (lf 12416622761) (lf 12470386349580669698066) (lf 1135039063399415980))) (node (node (node (lf 79791760533807327459983364) (lf 6577340466) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127004935774371) (lf 14227767313) (lf 127004935774371) (lf 127004935774371)) (lf 17114325151) (lf 123709890977949)) (node (node (lf 12013756563) (lf 3187075) (lf 12013756563) (lf 12013756563)) (node (lf 7315365933) (lf 126456320278586) (lf 7315365933) (lf 7315365933)) (lf 1630279) (lf 123709890961617)) (node (node (lf 88520954912905) (lf 3178813) (lf 88520954912905) (lf 88520954912905)) (lf 12550824083) (lf 14832738501) (lf 136355549880488)) (node (node (lf 14966579355) (lf 14227767301) (lf 14966579355) (lf 14966579355)) (lf 16711622825) (lf 120960776315028) (lf 61030076833839))) (node (node (node (lf 1286277) (lf 8389492796) (lf 1286277) (lf 1286277)) (node (lf 252227970163589156) (lf 16912449553) (lf 252227970163589156) (lf 252227970163589156)) (lf 17248542881) (lf 9298167940976408625308)) (node (node (lf 99516071190675) (lf 3244301) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228243499) (lf 117661971955796) (lf 4228243499) (lf 4228243499)) (lf 963883583311200390) (lf 811075)) (node (node (lf 120409073885339) (lf 3195211) (lf 120409073885339) (lf 120409073885339)) (lf 103915996995733) (lf 14966989007) (lf 129207851638955)) (node (node (lf 123705863938201) (lf 16912449541) (lf 123705863938201) (lf 123705863938201)) (lf 103916399583387) (lf 122609976533143) (lf 140203907735727)))) (node (node (node (node (lf 1204359) (lf 508967238280806448) (lf 1204359) (lf 1204359)) (node (lf 12013887651) (lf 14362001415) (lf 12013887651) (lf 12013887651)) (lf 12685107357) (lf 1117015867454570648)) (node (node (lf 1695879) (lf 140203773386943) (lf 1695879) (lf 1695879)) (node (lf 58827831877675) (lf 11274879016) (lf 58827831877675) (lf 58827831877675)) (lf 6644342851) (lf 140202699612375)) (node (node (lf 10671562903) (lf 3277083) (lf 10671562903) (lf 10671562903)) (node (lf 11216124826914795126800) (lf 16107913328) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 129206509478091) (lf 7248314404)) (node (node (lf 10805813403) (lf 3309933) (lf 10805813403) (lf 10805813403)) (lf 104465954128022) (lf 132505178595533) (lf 68727060930605))) (node (node (node (lf 1105927) (lf 141303419314385) (lf 1105927) (lf 1105927)) (node (lf 774711505958748292) (lf 17046683655) (lf 774711505958748292) (lf 774711505958748292)) (lf 69823216705583) (lf 68725987057741)) (node (node (lf 1812111379) (lf 141304224751857) (lf 1812111379) (lf 1812111379)) (node (lf 1053937981860438178) (lf 123157382692916) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5167947843) (lf 53332622934096)) (node (node (lf 144128933447761928) (lf 3244331) (lf 144128933447761928) (lf 144128933447761928)) (node (lf 3557187603) (lf 136355146301546) (lf 3557187603) (lf 3557187603)) (lf 7315529805) (lf 1071984270166999238)) (node (node (lf 2080595991) (lf 1089553) (lf 2080595991) (lf 2080595991)) (lf 1515673) (lf 46734814781461) (lf 1957999))) (node (node (node (lf 237585) (lf 141303956185305) (lf 237585) (lf 237585)) (node (lf 11745419427) (lf 1785873) (lf 11745419427) (lf 11745419427)) (lf 140200551866543) (lf 139103053766861)) (node (node (lf 46730922074131) (lf 3252619) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906218155) (lf 138550948364346) (lf 15906218155) (lf 15906218155)) (lf 56630151028807) (lf 141302345474209)) (node (node (lf 6789122479188201341064) (lf 3277119) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33538661834789) (lf 1695823) (lf 495455339820105802)) (node (node (lf 1318945) (lf 1785861) (lf 1318945) (lf 1318945)) (lf 34638710399019) (lf 1761367) (lf 69826438291503))) (node (node (node (lf 1679517) (lf 141304224522429) (lf 1679517) (lf 1679517)) (node (lf 252227970163572744) (lf 92369177608216) (lf 252227970163572744) (lf 252227970163572744)) (lf 12685025441) (lf 53332690001951)) (node (node (lf 117110136283283) (lf 3162383) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449600047) (lf 128657088397396) (lf 7449600047) (lf 7449600047)) (lf 44535120453701) (lf 6913024035)) (node (node (lf 120409073868947) (lf 3178833) (lf 120409073868947) (lf 120409073868947)) (lf 103915996881045) (lf 16040714443) (lf 1062978719843958954)) (node (node (lf 1335331) (lf 139271) (lf 1335331) (lf 1335331)) (lf 855787295844221082) (lf 999917878962077846) (lf 140203773485263)))) (node (node (node (node (lf 1597587) (lf 141303419363565) (lf 1597587) (lf 1597587)) (node (lf 29139809902627) (lf 15033171975) (lf 29139809902627) (lf 29139809902627)) (lf 139100906021045) (lf 121510733373595)) (node (node (lf 927837191354318982) (lf 1153061708313116862) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 10994736874783114616866) (lf 123156577386536) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 3615931174303144902723) (lf 140202699579599)) (node (node (lf 118208171532435) (lf 3293473) (lf 118208171532435) (lf 118208171532435)) (node (lf 132503030849709) (lf 126458870415456) (lf 132503030849709) (lf 132503030849709)) (lf 120410416439491) (lf 60480052543526)) (node (node (lf 10805813397) (lf 3285391) (lf 10805813397) (lf 10805813397)) (lf 1515577) (lf 1080978823360118928) (lf 139104396091627))) (node (node (node (lf 581639) (lf 9445818464107210014896) (lf 581639) (lf 581639)) (node (lf 1368103) (lf 11274616849) (lf 1368103) (lf 1368103)) (lf 1564859) (lf 12839492374438441812044)) (node (node (lf 5570224147) (lf 17249050865) (lf 5570224147) (lf 5570224147)) (node (lf 3020251173) (lf 136351522422836) (lf 3020251173) (lf 3020251173)) (lf 5704851525) (lf 123710025212121)) (node (node (lf 252219172996677640) (lf 3244337) (lf 252219172996677640) (lf 252219172996677640)) (node (lf 1482931) (lf 138554572243056) (lf 1482931) (lf 1482931)) (lf 3984911095072614334532) (lf 1071983720075411622)) (node (node (lf 6375596055) (lf 11274616837) (lf 6375596055) (lf 6375596055)) (lf 16711622809) (lf 46734747664404) (lf 62129856929839))) (node (node (node (lf 630789) (lf 140754200363224) (lf 630789) (lf 630789)) (node (lf 8486285992611741450374) (lf 15435874321) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12819341497) (lf 123709890928797)) (node (node (lf 29139004497941) (lf 3326211) (lf 29139004497941) (lf 29139004497941)) (node (lf 12684992677) (lf 1785928) (lf 12684992677) (lf 12684992677)) (lf 56630687948871) (lf 8302034753247350751392)) (node (node (lf 7969822190145161576584) (lf 3227973) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 31339638464533) (lf 7449747535) (lf 495454789460115498)) (node (node (lf 10625473221738958618640) (lf 15435874309) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 279256166205636650) (lf 51682885648454) (lf 132507192090855))) (node (node (node (lf 385041) (lf 140754468700348) (lf 385041) (lf 385041)) (node (lf 128105521160359) (lf 116558433779736) (lf 128105521160359) (lf 128105521160359)) (lf 17248493729) (lf 69825364418591)) (node (node (lf 117110136348821) (lf 3293455) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040468655) (lf 139652204838996) (lf 16040468655) (lf 16040468655)) (lf 43985364631620) (lf 15504007331)) (node (node (lf 1286173) (lf 3195219) (lf 1286173) (lf 1286173)) (lf 828761849185206420) (lf 8781650092566125297862) (lf 68727060930667)) (node (node (lf 2886000675) (lf 10200743943) (lf 2886000675) (lf 2886000675)) (lf 1548349) (lf 119311441764505) (lf 9372026984762366017742))))) (node (node (node (node (node (lf 286739) (lf 9372022478413690945710) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 12080701492) (lf 11208532131) (lf 11208532131)) (lf 68723570860061) (lf 123709622493337)) (node (node (lf 647215) (lf 69826438225983) (lf 647215) (lf 647215)) (node (lf 6789194545579406164104) (lf 128653061865496) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1153025970829394080) (lf 123710025195679)) (node (node (lf 1237015) (lf 3162391) (lf 1237015) (lf 1237015)) (node (lf 16040452263) (lf 131955757547606) (lf 16040452263) (lf 16040452263)) (lf 43985364615176) (lf 7315677221)) (node (node (lf 2214830101) (lf 3277149) (lf 2214830101) (lf 2214830101)) (lf 12819308695) (lf 62127843418185) (lf 7315742765))) (node (node (node (lf 172037) (lf 132507192074417) (lf 172037) (lf 172037)) (node (lf 3557105701) (lf 15704580202) (lf 3557105701) (lf 3557105701)) (lf 16980091061) (lf 999920078253801626)) (node (node (lf 663569) (lf 17249067261) (lf 663569) (lf 663569)) (node (lf 129204227498147) (lf 138549740404776) (lf 129204227498147) (lf 129204227498147)) (lf 15235342531) (lf 9371954918371161129118)) (node (node (lf 18143619768341) (lf 3162407) (lf 18143619768341) (lf 18143619768341)) (node (lf 132503030833321) (lf 139653010145376) (lf 132503030833321) (lf 132503030833321)) (lf 1053955576194228418) (lf 128108608643239)) (node (node (lf 14832607389) (lf 3219847) (lf 14832607389) (lf 14832607389)) (lf 1405154423310975000) (lf 5704933395) (lf 139104396091597))) (node (node (node (lf 1122313) (lf 811091) (lf 1122313) (lf 1122313)) (node (lf 10847144907794593103878) (lf 12483436602) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1564831) (lf 123709890978005)) (node (node (lf 12013707411) (lf 17248952545) (lf 12013707411) (lf 12013707411)) (node (lf 7315267629) (lf 117660227125306) (lf 7315267629) (lf 7315267629)) (lf 116561454579844) (lf 123710025179297)) (node (node (lf 119307817394327) (lf 3211577) (lf 119307817394327) (lf 119307817394327)) (lf 1466531) (lf 14027432133) (lf 136355549880550)) (node (node (lf 14966595743) (lf 12483338298) (lf 14966595743) (lf 14966595743)) (lf 136901614280873) (lf 121510330671253) (lf 69826572574767))) (node (node (node (lf 1286289) (lf 2072701) (lf 1286289) (lf 1286289)) (node (lf 31339370061861) (lf 16107315312) (lf 31339370061861) (lf 31339370061861)) (lf 17248542905) (lf 8265136760400524181660)) (node (node (lf 83418980732527781374738436) (lf 3293449) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288719399) (lf 16643981384) (lf 3288719399) (lf 3288719399)) (lf 127007486173379) (lf 1859683)) (node (node (lf 120407194837147) (lf 3227975) (lf 120407194837147) (lf 120407194837147)) (lf 270245118056103956) (lf 7449862223) (lf 130307900137643)) (node (node (lf 123705863954585) (lf 16107217008) (lf 123705863954585) (lf 123705863954585)) (lf 105016045559963) (lf 122610110881991) (lf 132507192058063)))) (node (node (node (node (lf 1204357) (lf 62129856716849) (lf 1204357) (lf 1204357)) (node (lf 11476983971) (lf 1105992) (lf 11476983971) (lf 11476983971)) (lf 11658900734477227884572) (lf 1008925627905638552)) (node (node (lf 1695889) (lf 141304358887647) (lf 1695889) (lf 1695889)) (node (lf 8560118009301034123400) (lf 139648178307096) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 4765294659) (lf 140202833862863)) (node (node (lf 10256777031044682629126) (lf 3162395) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 62125695688745) (lf 15034171488) (lf 62125695688745) (lf 62125695688745)) (lf 1486246156383641666) (lf 7248560164)) (node (node (lf 6241361941) (lf 3178861) (lf 6241361941) (lf 6241361941)) (lf 12013854871) (lf 101553901283135817486237712) (lf 7584194637))) (node (node (node (lf 1220741) (lf 132507057856689) (lf 1220741) (lf 1220741)) (node (lf 99517145063587) (lf 16644104312) (lf 99517145063587) (lf 99517145063587)) (lf 139100905971869) (lf 53332555767885)) (node (node (lf 1712273) (lf 141304358904033) (lf 1712273) (lf 1712273)) (node (lf 129205167055019) (lf 116560312827956) (lf 129205167055019) (lf 129205167055019)) (lf 46734143692867) (lf 53332690051153)) (node (node (lf 18143619751945) (lf 3326247) (lf 18143619751945) (lf 18143619751945)) (node (lf 1466419) (lf 138553901154406) (lf 1466419) (lf 1466419)) (lf 7315497035) (lf 131407143526599)) (node (node (lf 2214846487) (lf 1106053) (lf 2214846487) (lf 2214846487)) (lf 12416622745) (lf 1744981) (lf 1080994218401956012))) (node (node (node (lf 79791760605864921497911300) (lf 1859763) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11745435815) (lf 14228267092) (lf 11745435815) (lf 11745435815)) (lf 12819325103) (lf 121510733455565)) (node (node (lf 801725406134829203) (lf 3195139) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 11879686315) (lf 128655343566906) (lf 11879686315) (lf 11879686315)) (lf 47833655337027) (lf 141302345474265)) (node (node (lf 119307817394325) (lf 3277117) (lf 119307817394325) (lf 119307817394325)) (lf 1482805) (lf 15906480325) (lf 1925227)) (node (node (lf 12819095703) (lf 14228168788) (lf 12819095703) (lf 12819095703)) (lf 16711622809) (lf 118761551593620) (lf 69826438324303))) (node (node (node (lf 1417349) (lf 8389361724) (lf 1417349) (lf 1417349)) (node (lf 216195324652584968) (lf 16912621692) (lf 216195324652584968) (lf 216195324652584968)) (lf 12685090993) (lf 1826911)) (node (node (lf 117108257235091) (lf 3260685) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449468971) (lf 14631469140) (lf 7449468971) (lf 7449468971)) (lf 1035941177349128326) (lf 811043)) (node (node (lf 102815008776339) (lf 3244363) (lf 102815008776339) (lf 102815008776339)) (lf 99517816152213) (lf 16040730831) (lf 1071986469458690250)) (node (node (lf 15100813469) (lf 16912523388) (lf 15100813469) (lf 15100813469)) (lf 105015911211163) (lf 122060287959238) (lf 140203773485287)))) (node (node (node (node (lf 1335431) (lf 508967238280806448) (lf 1335431) (lf 1335431)) (node (lf 15235113123) (lf 14362402902) (lf 15235113123) (lf 15235113123)) (lf 16980091067) (lf 1117015867454554264)) (node (node (lf 1433759) (lf 140754603065566) (lf 1433759) (lf 1433759)) (node (lf 58827831894059) (lf 116559507521576) (lf 58827831894059) (lf 58827831894059)) (lf 5033746499) (lf 122610245099679)) (node (node (lf 118208171548823) (lf 3178785) (lf 118208171548823) (lf 118208171548823)) (node (lf 11216124826914660876304) (lf 16644784248) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 120410282221763) (lf 1892455)) (node (node (lf 10537361557) (lf 3342701) (lf 10537361557) (lf 10537361557)) (lf 101167016493206) (lf 132506252353743) (lf 8389501005))) (node (node (node (lf 73735) (lf 141303419314353) (lf 73735) (lf 73735)) (node (lf 810740302977712260) (lf 17046757502) (lf 810740302977712260) (lf 810740302977712260)) (lf 69823216705567) (lf 68725987057693)) (node (node (lf 3422724115) (lf 141304224751841) (lf 3422724115) (lf 3422724115)) (node (lf 1053944578930204834) (lf 126455917625396) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 5704818755) (lf 53332622934048)) (node (node (lf 252219172996694036) (lf 3309867) (lf 252219172996694036) (lf 252219172996694036)) (node (lf 3959840803) (lf 138554169589866) (lf 3959840803) (lf 3959840803)) (lf 6241755205) (lf 1071984270166999206)) (node (node (lf 4228112411) (lf 1187973) (lf 4228112411) (lf 4228112411)) (lf 2039993) (lf 51132995510293) (lf 62129856929895))) (node (node (node (lf 368657) (lf 141303956185273) (lf 368657) (lf 368657)) (node (lf 127005338427555) (lf 1786001) (lf 127005338427555) (lf 127005338427555)) (lf 140200551866527) (lf 139103053766813)) (node (node (lf 29139004465171) (lf 3260675) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879686309) (lf 139650460008506) (lf 11879686309) (lf 11879686309)) (lf 56630687899719) (lf 123709622460577)) (node (node (lf 7969714099905612644488) (lf 3309887) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 29140480991253) (lf 5436465227) (lf 495455339820105770)) (node (node (lf 53328528793629) (lf 1785989) (lf 53328528793629) (lf 53328528793629)) (lf 33539064487979) (lf 52232641470535) (lf 110620845065368920025317422))) (node (node (node (lf 1679533) (lf 139104127525053) (lf 1679533) (lf 1679533)) (node (lf 97318121824421) (lf 98966247473176) (lf 97318121824421) (lf 97318121824421)) (lf 17248526513) (lf 69825498701903)) (node (node (lf 99516339658901) (lf 3211535) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702699) (lf 131955623329876) (lf 11879702699) (lf 11879702699)) (lf 40136939708425) (lf 7181459523)) (node (node (lf 837756402579759250) (lf 3211601) (lf 837756402579759250) (lf 837756402579759250)) (lf 6936804533563976614036) (lf 14966972615) (lf 1071985919098699946)) (node (node (lf 2617548835) (lf 1187847) (lf 2617548835) (lf 2617548835)) (lf 855787295844155546) (lf 122060220711062) (lf 140203773485231)))) (node (node (node (node (lf 1597603) (lf 132507192107217) (lf 1597603) (lf 1597603)) (node (lf 2751766563) (lf 15033491552) (lf 2751766563) (lf 2751766563)) (lf 139100906021037) (lf 122610245001371)) (node (node (lf 1187857) (lf 140203706269886) (lf 1187857) (lf 1187857)) (node (lf 10994736881380318609451) (lf 126455112319016) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 13356277955) (lf 140202699579551)) (node (node (lf 14429642899) (lf 3178789) (lf 14429642899) (lf 14429642899)) (node (lf 11879702697) (lf 128657893703776) (lf 11879702697) (lf 11879702697)) (lf 129206509461699) (lf 56631426072614)) (node (node (lf 12684894365) (lf 3309935) (lf 12684894365) (lf 12684894365)) (lf 31339638497305) (lf 8855446076609906966672) (lf 132507057873101))) (node (node (node (lf 1122439) (lf 8892402629997261095088) (lf 1122439) (lf 1122439)) (node (lf 56627600613411) (lf 11275477032) (lf 56627600613411) (lf 56627600613411)) (lf 12819325103) (lf 12839366271999003951132)) (node (node (lf 5570256915) (lf 17249050849) (lf 5570256915) (lf 5570256915)) (node (lf 4094009387) (lf 138550545711156) (lf 4094009387) (lf 4094009387)) (lf 5704884293) (lf 123710025212113)) (node (node (lf 88520954929301) (lf 3309873) (lf 88520954929301) (lf 88520954929301)) (node (lf 12550840499) (lf 139654083887216) (lf 12550840499) (lf 12550840499)) (lf 14027432139) (lf 136905372803303)) (node (node (lf 6375858207) (lf 11275378728) (lf 6375858207) (lf 6375858207)) (lf 12416622761) (lf 50583239688212) (lf 69826572574823))) (node (node (node (lf 368669) (lf 140754200363192) (lf 368669) (lf 368669)) (node (lf 1384489) (lf 15436226662) (lf 1384489) (lf 1384489)) (lf 12819341489) (lf 139103322218701)) (node (node (lf 46731190542357) (lf 3350935) (lf 46731190542357) (lf 46731190542357)) (node (lf 15906218149) (lf 15033172040) (lf 15906218149) (lf 15906218149)) (lf 98530627489893313900199942) (lf 9445746397716005191840)) (node (node (lf 7969822190145161560200) (lf 3293509) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 33538661720085) (lf 6375989323) (lf 131407546245347)) (node (node (lf 10625756950164884652048) (lf 15436128358) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 279256166205636634) (lf 51682885648406) (lf 140203907735787))) (node (node (node (lf 647185) (lf 1153060608667254972) (lf 647185) (lf 647185)) (node (lf 128104984289445) (lf 117657945423896) (lf 128104984289445) (lf 128104984289445)) (lf 17248428193) (lf 12913153249393488019486)) (node (node (lf 6641530511650192507012) (lf 3326223) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11745452199) (lf 14631485526) (lf 11745452199) (lf 11745452199)) (lf 360328107062231048) (lf 15772442819)) (node (node (lf 2214830107) (lf 3277139) (lf 2214830107) (lf 2214830107)) (lf 846776247694688404) (lf 1712209) (lf 62129722712141)) (node (node (lf 3422871587) (lf 10201653272) (lf 3422871587) (lf 3422871587)) (lf 33539064504365) (lf 136904298930391) (lf 9372026984762366017710))))) (node (node (node (node (node (lf 548883) (lf 1974385) (lf 548883) (lf 548883)) (node (lf 11476967587) (lf 12482723847) (lf 11476967587) (lf 11476967587)) (lf 68723570810925) (lf 136903762026649)) (node (node (lf 9961593105864873607174) (lf 8523726942) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034123428) (lf 131951596797976) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1153025970560958624) (lf 123710025162959)) (node (node (lf 47830433718291) (lf 3211543) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040583343) (lf 136353804124246) (lf 16040583343) (lf 16040583343)) (lf 1663051) (lf 6644342821)) (node (node (lf 4093911069) (lf 3342685) (lf 4093911069) (lf 4093911069)) (lf 12416508055) (lf 62128917192781) (lf 68726792478797))) (node (node (node (lf 303109) (lf 132507191877809) (lf 303109) (lf 303109)) (node (lf 3557138469) (lf 16107044871) (lf 3557138469) (lf 3557138469)) (lf 16980091053) (lf 120960977551514)) (node (node (lf 1187977) (lf 141304358969585) (lf 1187977) (lf 1187977)) (node (lf 129205167038635) (lf 139649252048936) (lf 129205167038635) (lf 129205167038635)) (lf 15235375299) (lf 9371954918370892693662)) (node (node (lf 13745439023113) (lf 3211559) (lf 13745439023113) (lf 13745439023113)) (node (lf 16174686381) (lf 128658296356966) (lf 16174686381) (lf 16174686381)) (lf 1679437) (lf 131407277777095)) (node (node (lf 8117414157133615939732) (lf 57349) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1405189058262794264) (lf 5839151171) (lf 139104396091565))) (node (node (node (lf 40134926082057) (lf 811059) (lf 40134926082057) (lf 40134926082057)) (node (lf 96218610196643) (lf 589841) (lf 96218610196643) (lf 96218610196643)) (lf 2089151) (lf 123709890977997)) (node (node (lf 10403111059) (lf 9482770506747171700960) (lf 10403111059) (lf 10403111059)) (node (lf 4094009381) (lf 14631256122) (lf 4094009381) (lf 4094009381)) (lf 954875284410613892) (lf 123710025113761)) (node (node (lf 119307280507017) (lf 3277113) (lf 119307280507017) (lf 119307280507017)) (lf 1466515) (lf 14832771277) (lf 131957033582760)) (node (node (lf 10671579287) (lf 589829) (lf 10671579287) (lf 10671579287)) (lf 136901614280857) (lf 120960776315076) (lf 69826438324327))) (node (node (node (lf 1417361) (lf 68726792364093) (lf 1417361) (lf 1417361)) (node (lf 26940786647049) (lf 16643981329) (lf 26940786647049) (lf 26940786647049)) (lf 12819243169) (lf 9298167940976811278492)) (node (node (lf 83418980840616371454885892) (lf 3178765) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4228259887) (lf 16912449608) (lf 4228259887) (lf 4228259887)) (lf 127008023044291) (lf 843875)) (node (node (lf 102814874558611) (lf 3342663) (lf 102814874558611) (lf 102814874558611)) (lf 270246767524872212) (lf 14027448523) (lf 131407411962059)) (node (node (lf 15100813471) (lf 16643981317) (lf 15100813471) (lf 15100813471)) (lf 103916399648939) (lf 122610110881943) (lf 132507192058031)))) (node (node (node (node (lf 1335429) (lf 62129789829200) (lf 1335429) (lf 1335429)) (node (lf 12013854883) (lf 14227767303) (lf 12013854883) (lf 12013854883)) (lf 12685107381) (lf 9150593986187843240088)) (node (node (lf 1302663) (lf 141304358887615) (lf 1302663) (lf 1302663)) (node (lf 8560118009301034107016) (lf 98967321215016) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5033730115) (lf 140202833862815)) (node (node (lf 10268893331) (lf 3195163) (lf 10268893331) (lf 10268893331)) (node (lf 62125695672361) (lf 15436824678) (lf 62125695672361) (lf 62125695672361)) (lf 113813212455107) (lf 6577225764)) (node (node (lf 6241624093) (lf 3195245) (lf 6241624093) (lf 6241624093)) (lf 12819161239) (lf 101553901350691461298487312) (lf 7584194605))) (node (node (node (lf 1351813) (lf 141303419347121) (lf 1351813) (lf 1351813)) (node (lf 99517413499043) (lf 16912449543) (lf 99517413499043) (lf 99517413499043)) (lf 9298010295745849426076) (lf 68725987057749)) (node (node (lf 1204243) (lf 17249067249) (lf 1204243) (lf 1204243)) (node (lf 129205167022243) (lf 117659824472116) (lf 129205167022243) (lf 129205167022243)) (lf 4899512387) (lf 53332690051105)) (node (node (lf 31338296188937) (lf 3162411) (lf 31338296188937) (lf 31338296188937)) (node (lf 3959857203) (lf 139653412798566) (lf 3959857203) (lf 3959857203)) (lf 5436448837) (lf 127008828350631)) (node (node (lf 4228128799) (lf 139269) (lf 4228128799) (lf 4228128799)) (lf 16711622837) (lf 51132995625029) (lf 1135037413930401964))) (node (node (node (lf 684626317392527492) (lf 1851570) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 127005338443943) (lf 14362001425) (lf 127005338443943) (lf 127005338443943)) (lf 12819325087) (lf 139103053766869)) (node (node (lf 1220629) (lf 3219847) (lf 1220629) (lf 1220629)) (node (lf 11611234469) (lf 131953878499386) (lf 11611234469) (lf 11611234469)) (lf 56629748359235) (lf 123709890961569)) (node (node (lf 119309428007061) (lf 3162431) (lf 119309428007061) (lf 119309428007061)) (lf 31339638579237) (lf 15906611405) (lf 61030211084331)) (node (node (lf 14966579351) (lf 14362001413) (lf 14966579351) (lf 14966579351)) (lf 136901614182553) (lf 120960574849172) (lf 69826438324271))) (node (node (node (lf 1679493) (lf 68726725247036) (lf 1679493) (lf 1679493)) (node (lf 252224121671548936) (lf 17046683665) (lf 252224121671548936) (lf 252224121671548936)) (lf 12685090977) (lf 53332690001999)) (node (node (lf 99516339626131) (lf 3293453) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243495) (lf 123159530176596) (lf 4228243495) (lf 4228243495)) (lf 1035945575395639430) (lf 7181492323)) (node (node (lf 120407194820755) (lf 3293515) (lf 120407194820755) (lf 120407194820755)) (lf 103916265447573) (lf 13893198023) (lf 1071986469458690218)) (node (node (lf 15100813465) (lf 17046683653) (lf 15100813465) (lf 15100813465)) (lf 102816351084699) (lf 122060287959190) (lf 131407411994831)))) (node (node (node (node (lf 1597575) (lf 62129789599792) (lf 1597575) (lf 1597575)) (node (lf 8338730055520019054755) (lf 1785863) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 103916399665325) (lf 122610379350219)) (node (node (lf 1695903) (lf 140754603065534) (lf 1695903) (lf 1695903)) (node (lf 58827831861283) (lf 117659019165736) (lf 58827831861283) (lf 58827831861283)) (lf 5570617411) (lf 140202699612367)) (node (node (lf 14429659287) (lf 3211553) (lf 14429659287) (lf 14429659287)) (node (lf 97318524526761) (lf 16913219708) (lf 97318524526761) (lf 97318524526761)) (lf 129206375243971) (lf 61029808136231)) (node (node (lf 12684861595) (lf 3162479) (lf 12684861595) (lf 12684861595)) (lf 104465954029718) (lf 132506252353741) (lf 8389500973))) (node (node (node (lf 188423) (lf 132506789224625) (lf 188423) (lf 188423)) (node (lf 810742502000967812) (lf 10200743953) (lf 810742502000967812) (lf 810742502000967812)) (lf 1432179320012783646) (lf 68725718556749)) (node (node (lf 5570207763) (lf 17249050873) (lf 5570207763) (lf 5570207763)) (node (lf 1053944579064422562) (lf 128654940913716) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 46734412161093) (lf 53332622835744)) (node (node (lf 252215324504653832) (lf 3178801) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 3959840787) (lf 139653681234026) (lf 3959840787) (lf 3959840787)) (lf 7315497029) (lf 1044962122311188646)) (node (node (lf 6375596059) (lf 10200743941) (lf 6375596059) (lf 6375596059)) (lf 12416524441) (lf 50583239802948) (lf 69826572574827))) (node (node (node (lf 630801) (lf 141303956054201) (lf 630801) (lf 630801)) (node (lf 15503515811) (lf 15033171985) (lf 15503515811) (lf 15503515811)) (lf 17114325167) (lf 123709890928845)) (node (node (lf 46731190509587) (lf 3285391) (lf 46731190509587) (lf 46731190509587)) (node (lf 12685025453) (lf 14227767368) (lf 12685025453) (lf 12685025453)) (lf 56630151012419) (lf 141302345441441)) (node (node (lf 7969822190145161576596) (lf 3350935) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 33538930286629) (lf 5436465223) (lf 495455339819909162)) (node (node (lf 53328528793625) (lf 15033171973) (lf 53328528793625) (lf 53328528793625)) (lf 34638576115755) (lf 47834326425623) (lf 110621361578709332567638062))) (node (node (node (lf 918828892453732484) (lf 140754468831452) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104447402149) (lf 102264782405656) (lf 128104447402149) (lf 128104447402149)) (lf 17248526497) (lf 69825498701855)) (node (node (lf 117108525703317) (lf 3244303) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702695) (lf 136353669906516) (lf 11879702695) (lf 11879702695)) (lf 44535120453641) (lf 15772475619)) (node (node (lf 981871590655615122) (lf 3342673) (lf 981871590655615122) (lf 981871590655615122)) (lf 846777897163571364) (lf 16040714439) (lf 1941613)) (node (node (lf 2885984291) (lf 1105937) (lf 2885984291) (lf 2885984291)) (lf 846779546229620890) (lf 123709622509781) (lf 140203773452495)))) (node (node (node (node (lf 873787397950718084) (lf 132507192107185) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3557072931) (lf 15435874311) (lf 3557072931) (lf 3557072931)) (lf 139100906021021) (lf 122060556427466)) (node (node (lf 139273) (lf 141304359002361) (lf 139273) (lf 139273)) (node (lf 102816082665643) (lf 128654135607336) (lf 102816082665643) (lf 102816082665643)) (lf 13624713411) (lf 9371954918371161194702)) (node (node (lf 14429708439) (lf 3195173) (lf 14429708439) (lf 14429708439)) (node (lf 132503030849705) (lf 131956428636256) (lf 132503030849705) (lf 132503030849705)) (lf 129207314800843) (lf 60480052314150)) (node (node (lf 14832378013) (lf 3342703) (lf 14832378013) (lf 14832378013)) (lf 66524279119913) (lf 1080987069898653840) (lf 132507057873069))) (node (node (node (lf 1237127) (lf 9445818464107209818288) (lf 1237127) (lf 1237127)) (node (lf 56628003282983) (lf 12080021521) (lf 56628003282983) (lf 56628003282983)) (lf 12819325087) (lf 12839492374438441811996)) (node (node (lf 3025491222364862709779) (lf 141303956250849) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 7315234859) (lf 139650057355316) (lf 7315234859) (lf 7315234859)) (lf 97926090784102505085681668) (lf 141302345490653)) (node (node (lf 84122774184073) (lf 3326257) (lf 84122774184073) (lf 84122774184073)) (node (lf 12148170915) (lf 138555109113976) (lf 12148170915) (lf 12148170915)) (lf 13758980293) (lf 132506789404841)) (node (node (lf 10805829787) (lf 12080021509) (lf 10805829787) (lf 10805829787)) (lf 12416622745) (lf 121510599237829) (lf 62129856897103))) (node (node (node (lf 630813) (lf 140754200232120) (lf 630813) (lf 630813)) (node (lf 26940786663461) (lf 15704342545) (lf 26940786663461) (lf 26940786663461)) (lf 12819341473) (lf 139103322218653)) (node (node (lf 46732801155093) (lf 3178761) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906349229) (lf 15435874376) (lf 15906349229) (lf 15906349229)) (lf 98531217785703672605851654) (lf 9445746397716005126304)) (node (node (lf 1269787) (lf 3342661) (lf 1269787) (lf 1269787)) (lf 270246767524986916) (lf 7449731147) (lf 131407546245323)) (node (node (lf 10625756950164884619280) (lf 15704342533) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 279256166205571098) (lf 47834259308566) (lf 132507192090831))) (node (node (node (lf 253959) (lf 139104060407996) (lf 253959) (lf 253959)) (node (lf 128105521160357) (lf 14630977560) (lf 128105521160357) (lf 128105521160357)) (lf 855787295642878112) (lf 123710025195735)) (node (node (lf 7822122132367603810436) (lf 3195157) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819226795) (lf 123159664394326) (lf 12819226795) (lf 12819226795)) (lf 360328107062231048) (lf 15772442787)) (node (node (lf 1946378261) (lf 3178845) (lf 1946378261) (lf 1946378261)) (lf 846777897163456660) (lf 53331750412361) (lf 62129722712109)) (node (node (lf 6644097059) (lf 11274616839) (lf 6644097059) (lf 6644097059)) (lf 33539064504349) (lf 123709622509721) (lf 8855513644349823500462))))))
set_option maxRecDepth 524288 in
private def p2471483 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x608284fd13ce00041d183a1137626fc47e8c0692a7021c21b88f91336254a606c23b0e3d01662be86de80030004084810500b227bc2238c19137e009c012802306c60cb41c98399076208ec61a4059804e0094011813b00b230544df405980b226bc0138023134e0cec60c83a908620e54445888918a608ec33c81dd122a232c4798c0d010e276c1748251188932f63778cbb89aa1c62635c64f10fd000608284fd13ce00041d08027004a30565f6836313860cb4621843b07620e644dd823b1829000627e89e7020a26fc19d83a9072a00041d189bb11fb09446554001820a26fc4e78c19088e27bc2188059135e00940118001134e222c09d81bb11fa04340ee89051346245260bc55918d5303619d8c0d08620e641c9823b182d32e61de8c4898230ef46084c8d863a11fa63bc029004a30ba62dc33d081e0dda62cc3bd065211fa47ec029004619b435885f5099631da46ec08711ba23f25eec8f911ae262433e44fd89fa04146468c5918b626fc1ce8bdd1375316e08284fd191a0e6c62c885f18b6275c3018c8098b7316c61e4c8f88020f7262cc39b004e009462c89bf116e310c4f589c3065e323a65bc5890d6d316661e8431118622ac62c89d6991b041464689bf076a310c658cbed1385323627e810519620ed4011802718322f54223823b13de323461a4cb19962230c4eb4cb58862314a658c8b711560ed44f589ef188619c44e18cb5196226fa65ac027179d32ce426876e996322ac4f78caf983232a6218888a994b05cc31444fd939e041427e8ca5195226fc1ce89bb186632aa654cca90bf2272c2fe89d7005200942de862b0c5e32644f54cab992a276a654c39b10bd329665485fd0bf2275c4e58029004a3292654c029004617c42658501138d13f64e784fd195632a2656c8490b7532ae2fe89d70bf2272c01480250b7a009c012862b0c5e27ac43d83fb084a0d9c4df4ca989fa2fa2653c49d09d913f64e78029004a13f42fe85f913ae272c652c8b7185e27aa27ec9cf020a23044f188c309fa275a397c72f109d13f64e385890052008c2f884cb09f9328e3c5886899430ed44304c9f8b12141264ec3af10c1326e20d887e9933109443d4c978fa2221a64ac029004e2fea649c7a518c532462238c18991f10041b24c8d90ba30cc3a189db138e278c645c4d519131ef4643c6e70e31321626a8c838dce1c725eec029004630cc5ee89da990331044e54c7f8dce1ef438d4c438876310a63ec2510e692e661a18b9898f715dc4204c798fee225263bc4fd138d31d61288c0698e70094011813a98e30c0c04d4c6f8e7a216a636c6750d6e31ae2ad888698d30f0442f4c678cfe17ba632c3c11841318e3d3807698c31a2444c490d9346243262fc88b0aca222262ec33d07e5243e4d2890e98b710c42238c5998a627ba62bc78b17953156197836298a719c44454c518a1e12a2627c5db0ac6221a626c7c3110d312e21283a9090531261948486988f1a0428f8624988b09a44dd4c4386860e4a620c029004a30fe2d085ba987b0cec1d78392982f0eac60b4c3b8d22147c3144c39882a2e5a61bc4c10b8d30d613789ba98671d04618c3cb10b930be31785bc985b19b44434c2b8fc6225a614c66110ed309e2fe8c259186216a611c5f910c130862fc885e983f19b44454c1d8782217260dc44116b5306619d83a90725305e4dd8c15804e008c1374c138d2a17d2606c9af134e222c4448565181930461948488981f19143114c0d8fa6021a605c3cb06520a32604c42700ed301e19d83ab0729301645b885e98070f144304c018f7a22225ffc6930be92ff6269871897f71b9c3874bf9935200845fbc347068a007a5fac9a112512fce45b8bf1876a21725f7c8a510ed2fb61978beb804e00941b14be9876a217a5f2c08717ca23d25f3c4db0bb6159438c4be5919e243c0b04be387822f86460885c97bf23dc4b2c9a112c92f764e38bdb89aa14025ecc3a917af10942444bd586760ebc1ca4bd38e7a22fc42d4bd1884a21e25e7c32f08020d7a5e6c4bb0e1d2f2e373870c979322a4304885e978f03cc2e54bc5884201da5d4c54117512f0e2fc85ee976f15dc5db4bc18ff215dc04d4bbf855e1dd25dec6e90ef21d525ddc7db0ee92ee637487810ea52ede183809a976b229c44a4bb38df6007a5d8c6e90eb52ebe2a182d300ed2eb6228889c97571ed458d4ba98a8621da5d3c8a511312e9614f83f4974716dc2658ba1895612a25cfc6fb109d2e763f488a111292e6e54080df15652d565aa800a973311441f94b9786860fca5cac4550d3a22725c9c3f303a2188a5c8c1730c452e3e21f83f2971b132c2bd4b8b8dee213a5c4c8cd00152db6005822716d92e1e3298076970b0d241a5801e97071dbc3ba82df0a8601da5c0c7f50fe6026a5bfc8f516fb018c5bdc8cf11d12de63da871a96ef232c06c88c99192002a5bac6fd0a421dca5b9c6fd0dfe007a5b8c0e116df002c5b6c0631192268c4734b6b86860fc25b4c89f112d2d9e4b489a312e52d9638e8b1a96c711441f84b618f461e8403b4b5f8a3e2d7634b861e96b70cf420783f296b312ec56e4b578a3612a25aac087119a269447a4b5391ea021a5a8c4a1093e1db25a7c1170be12d361288736969708b41bd4b4981f217325a3c175001a01da5a2c02d018606540ba808900ed) (ReplayFast.packedGroup 6 0x5226f4c22506bd379e25d87129bc3045c1d9815a97b31bdc3b64ba3822e056a35dc0ab01522f62334c14900d20194335867f0cd10526046808902921aec353414980d201940a4866b0d0619a20a4c089011a1aec3508617149a29440a48345109a19b431589f9136a0d1c00f85a11746176a0a4c089011a1aec35086191bce05246f04d41914a35026f0ca5d149a29443368ddf9baa2922307c01900361c020a4c84f17162ecc6a280cd114a29446d9860f029235026eac5a11a392ece4fc89b50df22eca35dc6bb1bc229345288dd50c56377c51c80ab0152367406f8a41075212241fd842510da29b26f3ca4d14a23754315808d01121a9c6ef8a391bcb367406f8c911481378e05580a90736345a6efc0a9014e377a6f0c08d011201a403286bf0d4e22943354ddf82aa37760678d9c9bb70fec4364dd9844a0d9a6ebc22517f53756526866d020a29446e9c5a10bb9374605680ab0fba1e6c41f4dcf89aa292268cc7791a3229926e6cdb714ca34643864dcb94922f345264dc98c5621da6e3c6830dbd37162d085b69b87082c4274dc18f661c626dfc0ab014e0ee46814dbd8f6e221a6ddc7b3110d36ce53088d30dd236ec6db8a651b661c326ddca4914aa29844698dab149a36ec6dc8a649b7729246a28a61011201a40338065136a229c6dd87af0c9e173c43d84c3093e128400d8627109e0fa40ba4dbb8dd202b40558843107e1cf43d98cbb14b936e653088d31b6f1ba46dac7790e1936ce53080ad0156023404587771a32214c39e8805107d36c633687b3112936be1dc83949a331e0468c88b314d936ae3748bcc9a8b29844698d45147236ac52686e91b5b2f345244dab9b4a29b437480ad015617ec30285c114a2296438687770ef229946bc8a710ce236a644387b31b4f22ec41f4da58dd2368e3c0870c9b4334445244d9f878a21726cec5a10b71366e4558a709b33075c35b4d9780c614244b488e69b2b02ac053839b1a05364e2d0884a9b23095c39d4d8f84ae1cda6c2c64910f535166c28a610f021de45368a65117635126c6c5250c5135166a2877714c21e0443c8a6c9b17228443c4d4594c236143c08a6d084a35126bcc8a110ed35166a28a6907f6033c4698a4107420d9a6a2c3fb0246298405680ab00ca26d46bc8d850eee1de453288b31086351439e85c1020603fc1b58d898032006c6c3c701109d36164698a611b071ba43864d818f8e1c626bfc8b3113e35f65328a711af71edc6bb4d7994c2352c5364d778ce2221a6bac3af1481327e25d8c9e9aa70ebc6a94d738b1220626b8c4d50e3935be05580a704a20a126b6c415148935ae3e3871a9ad30ea42444d6789721c2a6b2c5a71191235e298806311da235c4c286429abf10945204d578c5e21a2469c8d3147a08946af8d569ac70cec1be4d618eee21fa6afc3a91481355e4698a3d044a290410c8a611aae29b43c0886b07f6354a6aeca491ab734445264d598b4616945b74d5791a628f41128a41043210946a94d55819e334a6a9c33b06ed354619f8341003d353e3748783097a1c2a6a6c0cf06f5346605680ab0eee1de468c4d4b8f0221aa6a4c9f51362027406980dd16dd351e29284a7109d35164598876971317e452484bb14992dfe37487790e15234e4698a5d043202ac053825107620a12466c9a51199233e46784b5171124a65bf808691a7298437488d314ca1de43da82190156029c385871b102208ec0fa82c1050a24a41d58a409a771624407492984ba27d44d880ab014e027438d8719101e204411d848d0a5e13cc142839b1252233c46688e912b2002c03184bf0666035c2d28361031e16e2494c2e513ea249c12148d3843229843748d3b1a8a290410f88af14e21f1c12e89f5013a1c6c38c8a4909a6221c44482ef037a021c47b88d31252090a296c75b0eaa14b42844d4594c20eac37480ab014e0a1411d871b0f8e350e4578a709a8302ac0548d169a7f036c1b04d3d81be30fa69dca610dd2086405580a707620a1411d871b0f661f1c5388d39888e225a69bc64914a934d63498a549a6719b43114d3191ce018a693c66d1a4d34be21d847e9a5b11042424d2b8b42346a694c3a31479349e30f8a549a4b29c43418a549193232c4644d23886234861fd84849a3f19fc52a4d1d89aa176a68dc0df0b7134664218a649a2f111c2434d1581be0d82689c77b10d1344625d870a9a1f021c3ea88fb131626724b4c9a312d1343624f853f098d342e102838706f530a645d8d0918121e946144d0990f621e43318c929a0f0fec2444d058762340e128828c981310a46044d018fce095439a4cff87620e4267ec1ed0cbe1b7267dc54f00ee197c3d74cf98a96131a67bc0a9015a294452c85fd0dc133d667887a70f4a2e1c03b8cf3885221ea678c87710f2109c5c34cef873a33b6023813a99d718a430f85f5018e19540ba4b878caa2e1a674c4471131339e1e481ef02b53396212837899c717ec2f84ce18d0e1b6266fc6570b8d318e0cf854f18c53376194848099b709241ca4cd989ca1cec66bc7b3111133561188cd386760dea668c49d0b8d333e19e8b8a999b08ec39d4ccb8f02277a5edc02900462f6a664c72f0be9331e1dd885e998b0f1c42f4cc3878e2172660c6f70e6532fe38e8c4584760e5261ac9cb182b31044e748fd888e0e4a27ec7dd1769)) (q (ReplayFast.packedGroup 6 0x33de4608c6899d71d6c534814919d61aac4618cf699d729b4528875b14d20194034862b0cd617e41da885f1182328c532475b94a2351c6dc839b19d629c4536875b14ca295405580a900ca01a4315886d07f634a43358e7b091134a643683fb10d21ddc1cd80ad015602a423f84310876222452287b31c1a20f4520833b1d0a0de452e80f90e7e34a451c4db994da18ac6758a7110da0fec43487771cea295403280691cf619ac7418a5d1d0a29047068a45068610ec1f983f102e6213c0458067136a27e46dc4e85815602a40458067136a27e419d83a908fe0de421880f311121ecc3e38a6116e62e12741c62b19d629c443683fb10d21ddc3ad8a65029202b405580a91d0629147068a4106760ea423f83790862033c2e080f9111217bc51c87b3020a292409b883d008e1cfc51e4e838eee29541a1843b07e6186c0b987811c822ecc53088210ed939ee3ad88c514c939d66758a7114da1d6c53280ad015602a43158e7390d221b43bb83fb107e1ecc44484310909392605680ab0eee20fc3ed878114c1385e0c386b49bf703cc1bc4b85909e1db43b7852104262e126a3ca510eb629940a48d470bea385c396c4e717ee213c391872d1bf5385e52a814913f2023427684a51ce9374645d8a649a8f2944675875b14ca04746a384cb1ba222ec52e8a711c8e321a6e8cbb309ce39ca6a3ca51022e2954327864910a2052430a85ec99d71d6c5328a550292022404680691cf622846e88e491132225452e87b31c2e1c6426585f508a20e2c6a38cea9cf729b43ad8a650c5639ec3ee8a611d031e044344e7b82921d6c5328e25915e22523adca550c561d6c3278a6d1c4a29543ad86450c9e29b44038851015602a43158e7b14ba1bdc4278e81118e21b41fd848507021222740ce7b14ba05243f68e7f888e227273dca550eb6191452c8a490b12193c536862b1cf6111c0a4889d0f6639f63c5880e9cf729b44038851015602a453888c70f7a21b469188889cf31dac1fc4e678f7a1edc52e86f714c136e610a8b730565332604480651cdd1d6e52a8e67029233246dc875b1cef39cc73ac4a30c5239b6738884e8eb7052452a8a4d1cce332452e8db9100e022c044808d0bea045c51c8e6d14c21ffc37787b5109e0cb41a1838b06762914675889d1482141c53883a101be1d6c60083d306c139b604489b513f239b2739cbf7109d394e1d884889b7326d44fc8e530bea04745b98db89ca71b9452e84cb0e321ef47188a70999329540a4808d00d2394c08b85f509ce2fdc664884f0c521bdc2924bf7936a27e45fb4cc9822e39c466483b3072939c60448065068639be1a381749ca7295473386491ca6214430a4e6d909e39ae2fa811d06860d146758521003d39a6045808d109e0e341c5873b11322002733c62b194629b2732c7ed1129398e19d884e9cc31b9c72fc78b1a21394e0a489b513f218ac7298a6d0bde047472f8a410676344c7268a609cbf17bc08e8a6d136a27e46898e0d14c229145b98e2c9cbb08ec67f4e5b8f661dba72cc7b3101d395e25d85bc9cab0f2423f4e53829229543248a590c9e29342f684cb149239462c48e4f897613ea726cb73109d392e11283629c9322843f188949c8f02b405587b30f8e20fc3cd8a609c8b02ac05484310d5137e605680ab0f6620fc6fc879b14ba1f1c5304e4382aa28e2720c0ad01561ddc3c0883d0fb6298271fc24b0e6938f623083769c7713542c484fa970b2e141584e398682213a71bc4d5190d2f5e05580a907822f5a47bc8f7010d38d626a85de8d770e8435d8a409c6704140a94d958746365451e4e31914a33a2717c01b02e63632716c343109d38ae3ee889c9c53084c4274e278a422dd41f786289c4b344c5304e238f161c2a710c0a9014e0f1c3038e029c3f132c70ec1050bc11afe45580ab0152111c354c3b5090d05260a48a6d0d5218ac35f80ab0152111c1d48e1c9c2b02ac054847f1122122235fce150d5218ac0a486bf011a0224350861914da29047068a451bb62e6270ecddb08fd386e22888969c3329843ee883e9c2f1f8c3ee8a5d0dde29820a4c6bf02920234044864f0cb21a8270ac1491c27191452a46a98d7e052404680890d4e19143544e118eee20fa707c8030ed9381e1fd847e9c0703e40ae4b978eee21a235fce0714ca34d47018a6d14e219b431580ad015602a40468089110e222c43688690f6610c41fd8777107e1afc352847f0c320ea45208401172d381e69a8e0314da29c4336862b1c0e0cec1a18a41148a3836200886c9c0f381c4434d07815602a4683886c9c171ef44434e0988762912703cdbd0f7a29845c58a5c9c0b02a405381170776056a701c149011a022432786590d4938061a2884e9bff132c6e048cb819e232a6f9c7b3112d36a6079837c9a3f045c67148cb89561732334c225179505260348065029219a434486930cc919a63348a4d0cda29c468f8a591be62994465879b015a02ac6d44dfd8c0233125cbcb971489232e5308a710c5627d44d8809d110e222c17987cd0d6a06bc04388f31196239c52486e91a9e12ec5e68d110b7a0b240c280629bf702b4055884110e220f26fcc0ad015622cc39e88409bef12ec6facdef107d37ce68f8a590c5619b46f58a489be30d0c1584def8eee1c2a5efcbdf010d37b606f83629bd716243594d1f9a3e) (ReplayFast.packedGroup 6 0xc4605183108453009c114410d806e0432085c0370215090e01c8242848b00e412244dd80761372270c03b09c1137e01d84de897f00a425f458b814a162a025c0230095012601180488b1f02942c7458d814a1632026c0230099038e01280e29def0b3c77b4f4d916e3bfa7a5c3c118b52f5e45b8bd69d5f02b47574e058c023812653c043194d36fe3a08dbe99f300c467c44eb808613aa277c04309dd13c602184f089db010c27644c580621312028c03d00a1167e056859e8b3302b42cc459d815a16722cdc0ad0b3503f601680fc81ff00b407f4101805a0402195c0ab0655013e01e804e83e302a40f84bb780862eda090c03f0241040e0168102847300bc11c425b8082096a263c031098d130e01884c2899300c42644237805e08da119c02f046508d601782349dc702a47714ef9805a3be2746c53f1d1934360188d0c9e930d0c7674f478a3e187a7a2c4151b093d0e274873a9e831b7c36c81ef0c213cfe0f684889e7b1e6c43c4f3b8af215ac4204f39907615b44214f378a62203a79ac51f0dee1fbc3b64b8188762e02799c51f0af53cc611d84cb0e6d3c6e3b2862691eb064c24148e99e3a1f3404388f5134a23a478d87890f0e018a797c1cb07e53cb62cb86de9e57034409a4c6390f2318c43d4f298f3a1e7c03b4f278eee2042792cb6110f13c8e15383f09e43063443648f391e6021a78fc7b30cda226a78ec635081221b278dc86b10d21024203863300c53c6633b888a9e2f036c20483609e2b06341b04bdd97ba021a477c063131623ba789c8450e153c463bd886a9e1f1b544214f0d895613ea785c1c5090d3c2626585ec9e0f07b424248cd919a002a4aec98b12b92dee188806316f624e2659ccb307e13c1603184bf11d6256e4d0895a9e070fec780c0cf06c125664d289589dff105443c4efd8ef22bca77dc4cb0bc13be6061819502013bde10382369deb083c10683f09de7132c3994ef1859e0fc2777c7ed11393bb63e388869dd70abc1f84ee9867a0fc2773c66d0bd93b96349889c9dc706fc0c981f09daf3b5c38c4ee18e86217276fc3fb10d53b663c5886a9c9b138c2f64b819db22bac1d88343072208ec1288af11886047c5088a4d049a026c5c08afb1c9a3b76373871a9db714742544e4d94220ec41a18391188604744e6825115e21f1c7264b819422293434d889d0f662e0438d86ef15e53b661d8834307220944578823b1886041456b84d50e3a3b5e42285de9dab08ec082839697070fe41f8819717051eae207847e8f531ea403a87aa9da70c4404388f3126d25864d189609da31c3438986eb097d3b3e12883909c9b39345794ecd84ae0e62765c07300e21eb2764c64f10f63b1e311861f05be065c5d480769d8b13542f04e178c6a385c4364ec38cf6222a6c7c6fb1b1d3b0627585690aee20f275fc6630cc201da75ec65d0cbe01da75dc5570bb53ae6238846107213ade2c487b51d6b1dec4074eb386f60ddc0d080fe9d63111408983929d5f15242cc4ead8dce3442755c7431b3d3aa627986b298e301046384ea78fd63a9622988969d4712ec56d4ea1805a00c42e64e9f9432026a74ec5f90b953a6e516809a9d3307342fa4e978d3a3a5622c88989d271b9c3748b269d23065c3134e8f865e212a479c9a311e53a3624f85249d1700b40d08c929d0f00b401885ce91cf39a4536862b11ce29943c58e869d131fb45d64e8790d229b2473ca5d11ce29c40a48e718fc63892473c72d14aa18ac4738a590c8a39c2473ce6914da1cb404e89b10c5619c443688690d661ad46bb8c53030e0b2c3c587810f2a305c17980630faa239c4cbc9a3132d3a16043810b11f2266c4854e7b865e0d7a683c45107310fbe35f83ee970b1e3c38643ef94aa2e143278a4d0e5a192452c83ef14ba29c43388dde970b2e14532862b1a0d366e46088429a0f29b446083b51a0d2e161f78a5d029239ec3de8d9b17093a0e11d871c9cf71cb41f78a5d1b9e0fbc6438a5c9cef1b9c7114e758c5639c65268e6b8b4233ac5244bf78d7e29c25c2c7b30f7a2254538475b86860e621f7ca5507de2e143ad86f70292213c5fb85210c523324713887117e135464da89f91aa10fbe3ad86f714aa05244278bf70dee019c03485210c5233241f78e2717761ec26bfc3ef109d2e1652a872d0c5629245c28a590c8a35fa5c2c73d14ca39a4536878b00ce01a43d88a490eb61bdc52a808b136a27e42c48e59170939a6524872d14aa18ac3278d7f949a356e2d08ceb897616da3adca5514c21d6c39e8a6514921ba43bc8ceb0c9e356a6bec62b10d117662ec85028eb71d6c42d88c114c21cb452a8d7f149a19144558d7d14b135fe530875b1afe01a403285ad118619aa6bfc72d14aa192452c8d7f10b533ae536862b1a251d6e6d9872d94aa052404489b513f229443ad8a6919d639c439685f51cee213c1c68e6b1cea297439b88530e7a39a273aca5519d629443ad8a691ce239dc42789f902921cb404489b51cd629843778e749cef29443ad8a691ce239dc0a48a510e5a17d45b9c9b513f204745b94e778dca39d65c488d30e1d1cb6528875b14d239c45248a5519d6192452c89f9011a132c73a84a509da1cb45328589171213ea73aca55029239da738c75b14d22fa43ad8a69116e33aa6dcce7117ee128c3144d479156217a694c8c118dd))) (q (q (ReplayFast.packedGroup 6 0x1804663502181be29ca80bc73d17e1232e55888cb202d407e11286e70cd2325c80ec70f16a614dc5be501b844a1b9c33487bd0e1e14dc7e890198f32018c4ca501793aa29547f18b16a02b123427048cb953237244658b16a02717e45f44fed844a1ba41cf870d1fda39ea808c5890f6e203a807c5f910b5403652d8a1f1251232e80682251b6e1ba4197884b0e1e12448078363016e232a807c39b184227a45348c291671232e11286e90e1e00a438687850f061ddc3a6832f07a2232c73d85f90bf60fec1ff89e914d228ac5338b39110223ac3318ebf11a20c9c0f9823505c20adc04a844303e21212806c32f0b5a174c1cf89d314a61ba4112884b0e1a1c3c1af8363016e1e0c3c2849107fe23c469848cb8e1e232c1b1500b8bf6402608b85eea00f076c35c5005847e08f45aa50038b061aca800c1d309093ffe3db8b129ffb0ecc7fdc11707253fe61fe822106bd3fde139827103ea09127facb310b122b827f9caf31b7a2bd27f8c3cd10c53f962bb84ea9fbb0c3440b4dc99b923f747f28b169fdf1c345a9878316f93f965588fb1065e3f9458c89d3142e294c4ea8a9914aa2c54112839f1f9e2c44386835f1fdb222c44387cd0f061e147f5c3ff1fd310d421989289fcf21341c94fe58dd2275452a8fe39f9e2c427f0c9e914d23f3c5994fdd9f622c644ea8a55162e3f3c7ee8b109fbf039446a89029fbb221c6de87c716260ed45878fdb8e7a21727ecc10507253f5e3038cc69fab24044754fd38b12140a5efc03b0866221c2b18bdf09bd3f4605280a10d6d3f3e7e386630cc23f365b08c0910f13a7e52a8e9e9f97274c50b8a5315322c54112839f1f793f264458b189b932ac46e48aec9f8f21dc43d842916c13f162198e849f870d1412d4fc18eee21da7dfc1db11b624626e4ca99162e2bf411285a115b612ec38985b70eee37227dec32f10960d8c73d86eb0dda038406c83fd119234c47ddc62d1f7312f42db4fb781be392a7dac91503b53ece35a8c6d0c5a24a27d8cb19161a3ebe3388afc9f5b0a843b84fab8b9a12742f84fa98d361a7400b4b83855e2e0a7d3c9e7164228ac5338b3915121ad435981d903ae3e962c3858112513e8e07d842306f13e861d1804704e53e7e0e281f09f3b095439d4f9b855e3ca43b74f999e521db27cbc6130b953e5604c85711f271dd450882b09f2315d42b884a89f1f01bc03586671d0d3e36021803f0be135ae3778d6a9f0b3e147c5c781166d3e263da87529f0f072c0ba4f859efe2cda7c1ce930f021c2a7c0c9a51eff1ba43854f7d8f161e045984f7b812a1a927bcc589008e140a7bbc69f0af21a9404a81cf10061c9c2f84f758af2200c7b9c0950d4d3dc6017802d06f51a8e37f833f109d1a7e35180970d3d3dbe049808f0d4d3db641088290ed93dae37e884e9ed3073c0904f678df21cca5d5cbab16393d961bc837f067e08ca028c0a700a13d8e028815c9eb31e2c7ac4f618dfa1bfc00f4f5f9eb22b1a7aec5cd0346171a514c1490c9a28a27adc11d07253d66435840115613d5e24f84c11871289600c834114493d563a587349ea700fc02083969ea3189c61c807302e93bde02180410e7530e63b68a110f6128d61068390946308945e74a2d8b9a172c2a58a298c2e19445088076944b03cc510c37b06f20b6c1194a1d8a42146430b8a198986171a50ac521095128463b682d30ee928361118bca803f279400f4a0593a22812500c9cd140127f64f689fc93f327644fc49f793d227da4d4c9f1135126964f089a4934727244d149a1938226824cdc9b91335263e4ee898e931726f44c54981938a26024bec9d512f9282621d8c38813726d404d497b936a25ea4bcc9b312f100f6015803c806726ac01949578042255a4d6c02f1ded01460158050809f00ac027404b813e012a024c09f0091013604f804c809700d40254049806a0122026c0350099026e4d6809a802f005c04d4015802a026a009c0130135007e514801e940b285400f4a019422007a4feca31003d27e650e801e93ef28b400f49a9946a007a4d2ca25003d268e506801e9343281400f499b93fa007a4c7ca21003d262e500801e9303282400f497d9432007a4bdc9f9003d25e64fb801e8123024400f408f811e007a021c043003d0106020801e807b00f400f40338066007a4abc9a9003d024e049801e807f00fc00f406392ae018a005c957001524fe4ab893e925b255c49640879316021a46cc98b11b125be4c5896e9237262c48d48e593162392476c99b11d9236e4cd88da91ab266c46a48d193422342490c9a1124124264d089089203268448048e39342238a47cc9a511f125ae4d2898e929f26944c04941934a25aa498c9a51261247e4d2891e91ff269447f48f1934623c2497c9a3129d24964d1892e920b268c49248fb934624122d5c97d0b5523e64bd85aa91e325e42d5433992820ce2043c8fb010d23b647c808680c723c403148eb91d6018a46dc8ed00c5002e46d800a91b3236400548d591aa002a468c8d100152efe37f8bbe98c702a46314ec180863b026c4c0cb1b1133d645d8cf49a170d146854f4f8f6a32f2766c3451d993ac61d98eb09a031bec6804cfd917a33f25e0c04317810c4e051831297771bdc5dd431581460c520efc0a103bd076e05081da83bb02840ee40e5804a0392073c02501cd) (ReplayFast.packedGroup 6 0x28bc0918225211e10cc21a8fed1f6619d45a9903711e634c446f9077076610c419783fb1f7a212c24081ff061609a42db84b700953ef62d08b09108a3fe47f6812313d629ac517832f211e10c421a843307a63ecc33a83b3022e41dc1cb823b04050f6676488cb065e0f645538fbd168240e41ce8a8d2046424484bc5a1161540e65538fbd168240e458585a1065e424653889f120ca33c45b08b37207f1ba44255039865e408c7db8a8c9f7b29bc51989ef073e41d26fcc345068e26a21eccdf91f7a40fc55183d911160e84539866d0ce22a5c08b85f509962a4c25d84fb0d5a16dc2de884506b62f321ecc433086a28f44de89ff137628ec1979065207233d46788aa10eee2d8454f86e910962dfc3868bbd101e221c2d785b306ae089c1ec86b103223e9281fcfbd073637e41cf903f2121425684982570bea1a4482b5091a1222222849c25709d2415a81fc431207e221c848ca6913d2419467a8cf116722d843db8b32a117237447b89671212042c06c84df20e312ec2dd503f94d227a43368ec720e233c27decfbd044a422a7d9d03f03b63eca847c32f06c6037c06c8ff91fda2fac444888b0cee19d4840907711e62d4c46f8915126e34c4487903703b6058435c83e30b06161c0fd804b062609a2846c8e30095422e1978beb210e41d4844c035007209ba843c09f014609ca842c6e91665420e25d85b7108a2f32840c2e905e209aa83fc2ed1251124e249884aa0f32354468891311ee058483f4fbd865e28ec51e89bb137a27fc83c83631f7a21142d987110eee33c283cc9ff137628ec113821f207241e283fc2ed07c5411610f8fed065e417483e835d208941f62dc85bd204e12f4698506fa0de21f283dc8f316a634c481b84bd0b7941e67f68887111219dc33a843320ef23cc47b8b531a6240dc258905d11a141d6197822520663ef282ec5a501b216e2258c5a3096216da822c3dd17ca0f6a81fc915122e23cc81b8e05982e1aca6fcc3d1207e37e41ce9065208a41d433686711c0a418467a8cf120ba3b1a83ad075207e0e74112906710f221dc213862b170e27246ad9060a08b0e7482288870ce238141129066a0e321d45c382d90901381651c8e0514a141a627986b6a0cf1ddc83287130e1a12ec37489c916c22b82822c87910ee109c1f78b87001a003c00889b9204635dc5024df9a07e0f44833822520e219b43389077208a0fbc6fc8a651cce188c664884ea08b0cbc1e8904520d227448118ded137141a68328cf51bda41765b08b870ca61ecc83487b71606194c5c38b6120ba2a1283bc32f20c541d6722888aa0e341c4822d04510f541c6838888b086218ac43a83b5090641ce0e986b4a0e3411443c506f87f60f740af8622a0db1bdc3b7506980da2a1c82e8b04a0cf221c3389067111210c4722832f20d2418a835c6e9160541a61978e7b06c60fec06f887b076a120416c9061170d419e112903ea0cb1954679506390f221dc1fd842707de0d845c380df20c3274481189b8861b2044407830d1f49417e06f8e56a07f40e481f505d8c0217bc2f68115022205d4314856f094614947c68b6120b71bfc152876ea07f28f44de905b0cda3b1c5c38653181221e416c903ea0b7221c81cc9bd147a33d455087b71f9a2a7a7f6c32f07fe03841b04ec991963b2481c8fed168541660e28484a0af005c00980409fdb3fb4666cccd15f123e647c884aa0ab011c1384ccd8ce22c2433a86770cda2a9459f839f206a27ac5358a2f044a411c1ff90550f663fbc80e8b35165a1bdc4278ae720160d141a38a8b13fa011c2738ccd04dd415658489eb14d628bc444843316a623cc5be8937201641441898a8b1f422b9a7f6caf91fda2a92821c23b04d5406e02385049fdb2cfc1cf88870f66222c218903513d629ac517832f07a2089482383631fda0fec1ff80cf166a406c59686f7109e0d141a389fd0a421db450887750eee0ac438982f504b212ac240873b0b9a0ecc2738612a073410c81c50518f1a161c407501d844a1b9c33487d320393fbe37487cf1fdd410e3278e87208641441cf8a691fc233d459c9053844a36da828d0430c9e413e43d904d87f6411a825c77709561c4a824c2250e25411e1128e7aa087193c43d88771d0e0f4451e903b9d8e10a46048ba90a9a189c81d85ce9d93232c7648b4315f22a94821839d1fae2a2a821caa515f2404c5848fd715160ed4573804718a610c41129043208b0fec73d504389020c2c1395041876a120a46bc9eb14d61ad446b86b69d930f447648a711d222bea764cec9207340e454a4be585da2f9281fc88908620ed42404ec790f63b1c43b5039939a29341128cf515ea36dc5798fcd9f8e194c32a8fcc9d930cbc1e8864f10f63a4481c8ec8a07b15c47464ec994a239146294e918c9e21ec43b82df1d0e3b2474881a100ee2ea4313903b81863e1a748c2df0c9e3a1c2e7854d098601dc24f8e90a0730fec2fc8e9d10be033c1cd836091972ac44658b0ca05b1ecc6164fcb8fb61cca6e4cb1b0f7a2c7a465c8cb1b922a647e5902ca06f18c43168b7ca06b0e7c7fcc32f1ff13f2e54c8aed073e214419782251f9640ce1b19031908a16cc387502f873a37b2816c32f15da2c541da885f0c0229fc815c39d1f6d40a62f885ef09ce138c352809504b5409e2d185a5119140963169002a047)) (q (ReplayFast.packedGroup 6 0x447633a8677147e280c4df911ca24f29d488f8aad147e280c4df8ab3224e18cc31a9125111610d421990d1225b2df4895c40322531e5c4355127a23e2ab451f8a03137e2acc436886908061014893888b086a10cc890512794ea4496336867120162aba891ca410026005c00a89a0a23f2a3c559862f10da21a42018405147e280c4df911f1555448646588f3207224542999006a23f420c25d8795043a35642db511d8866446e5a9879516f940a608b839707260d141a390291ea542e63178aec9f6b3f4446586b511e606147da498795e21ef457a41b3a172261c5538afb22360e7c1ce911d168102e60d980b902c144767eb8a8ca237261c1348a31154d44662bf84d10a05436e0dc81af0271261e85c826921b6261c54d51179c1a21ac29c8ff921e2060c1ee498795de261c1cf839d164244467eb8a80930f2bbc52b89d7130e2c847eb8a81065e1004706886b0a723fe487acf1721e318f446d8984930f100452b89d7065e38344358f150a7218f44c3903500c5436e85c826921e2436c54a90f52222222a88ac60710bd444e00a898aa2230e6c3388a97221e3084551510f8742443687d8a72a1eb222c33a86771e3a27fc4dd8a3b20ff1004706886b0c660cbc73d83db11120b2483f50dba1b628c41cf839d21ea222a87cc01513ed43d633890f521ef43dc54450ef820a04e286dd0db21f20e7487750f9941e292c4e58f1d1116433e33a86771c1a18cc7fc8b7d219e2d4a877cc5321dd3f567ea80e4a1df43bc53d50db9496272c57b839f065e10047068f1d07ba222c319867721b543c685c8269086a10cc8788a95221a2a8c1da8bf110be17e454b8f1d13fe28ec88790f916a5400e3199002a1f326ec51d840121f1443e33888870f861f44550873d1539443663983a1086610d454a90d788023834435863321ad43fe2fd90fea1af3c7453990fb13fe26ec51d90d6a213158c881c5e10bb602ec08550fb8cda19c48058a9698e727fc4dd8a3b086610d4197840121f6383478e886b1cf60d8431982c901a231cc46d8d31110e244c49288e902c20f8410f829aa1f727fc4dd8a3b0802383478e886b1cf618cc1649038a1e342e41348a31220644241ce90f117d2181c8798671136e28dc87d510994620e7453d902322122baa885c0b10b52177281ccb7d20722d4a884c6711496272c87890faa20f1f1c595510590761cd43b782f7064e095c158510384d242e4518839f15ee0e7487e5101922e2d4c0ed857f0d6d43fe08b839319c60e5c1a283470b8e127402050fd951243dc5338a2b13ce43ee21984350802385c86890f99c1a21ac31990d4a1ef19b4338900b160d43d65f490f38bf2181c53e50398cea232c60b86331f7e1ada3a8c7510535008e0128023000204da795c53d0b3131ce2198435065e19d433886af11da2d4c639891312162df415f83e102c240e479550f1941e3f5c4fd50efa0462baa876ca7b1f7a2baa875c11702b143a62828a46a1bb10cc21a90dca1cf00ec872c0370bc1438e73d8ff904362dba870cff916f9437e2d480b90bb943767fc8b7d16a619d486850db865e3fe41b088db016643664898160a1af434486ac79716f9434e00280090b55434648b8b53182e076c35b50b984d242e48518b24a19b06bc35a50b984d242e485190cd11160cbc20081b707b9433686690cf91120cbc20082ed07b5433650d89d714ae100462f88f31c1a21ac31b863921971e5c69850c99536100459090c7873e411a862c0e106c9430e1978fed06c203640b050b984d210d421990b921462a6c861839d1502408c2008e0d0c6e18e457f8a5713ae286c43587970f1634c458f88f317e21cf485f8b1aa18728c454d4c4f8cf2313a860c5630bb542fe33c8c96a17b087c84850bb8f2a2dba85cd0b921462a6a85cc433086a428c50d89d714ae2c841cf832f0802383443590351cf63fb41b08539043603642d88d3111d62344425890d124a1bd40b0829b07c1428e3178e0c9c0b12c4465c6751c0912c647984b116a509a61e888cb04d22afc4e08a41157a428c556903b8c9e21dc81d887aa16f3e9435950b58dee1cea859c6e9156d42c655c87bd156942be55b87b7157142b63db8888a147428c55950a78976132c27d40d791e62d4c81b90910b7216dc25e84b51a62035c46650a3a14e428c55e50ab89761402851c8891482270485187cf1f9a2ada851c88b0cee428a854c6e71799429e55e84350866428a852c8f316a640dc85290910b71429606e80d3096334c425888cca14729044e08a3f140633c467a8fcd0eee2ae455b86e90f6e2dfc6a787531b7a12d42ae850912822d4a467d0a110961c3c19a88cea1431bb437588cca13f169408650798ce2374a134c8cb04d22c8c83c8a9aa13b1f1c58e509b9b3a14d42dd507994b227641128cf11f9a1ddc6c18b1c9d9315942d0867b10961bb4375907887b32c7c3db8b1c84d33b241ec8aa5168609a462a8a8aa13340dc68d90918b46169446650398172043262ac225073a037c62a4359841a0ac2134caa504d20e7c59f8359065e408c5f88b090b422b9c112836501c2036481c4fc5886a3f1281cc4bb13d629ac517884b21061c4c37686e70dd618b459688d10e7a23ac3c78b3a86b32a94134839f167e0d648118b090b4241c45734fbd8c024022134caa5044a39ec4f58a6b1ff2) (q (ReplayFast.packedGroup 6 0x10c4443839f206a2fb47e88fb3135627d451790e713f6284c45d83b3144e44d43de8a1e9f4f18ac197866d0cee19d47d38a3b137627fc5518a950c3e188c0af8ef9228629cc1d080df06c20ff481b8269228222228a1c671152e26f451e866d216d45061f183dd057a0bb481b8b529f4f1ab433a86770cda18ac1978fa7073a315457c89cb1496283c57b90350c46057c69f88bb15ea44f444483e30f6e1f145a9893116fa0a6c29a821b04021c3a89ec88504d2203c29c8b7ca24f3fe481b4fa78ce219b43158fa7149a273453d912715d542de08b90b70be93e9e35686710cda18ac89e8fa7013e28dc52781170bea44fe2658503148d44f64f48a6915122c1c893c1170c3e188c2fa8ef9216f128c2b7805109da045c1d9815308d644d2822ca6913d210c41d991349f4f19c433a866d0c560e7c81a8bed206e3e9c847803b224d3e9e2188269135627ec50983b3022e187c1c985f5068a0d1c25180429b730a6c1f1417d865e03c40be9045111610d42198db9154a28ec4dd89ff15462a541d080df11762a847f683610d660ff47d24db9911610cc21a839d1b722be44e58a4b141e2bdc81a88bb15ea34fc85b4db9873a222c21984351b722cfc45d8ff902463e9a89bc21b06c536e688e88cb1b71411619786770cea44dc5528a3b137627fc5518a950742037c2de8fed06c20d8c1fe88bb154244ec8228888a27719d433b8433110a09a44798fa516fa24dc29b8311102944de33a8677065e0e7462a8af91396292c5078af7206a22ec57a8d3f226e22243db87c516a63e9448789310d72392c1ce832f01a204b40b083dd07c60d7414d81fb04dd44de5078a4b0cea19dc219888511e644da69fc32f07fe34fa89bca4b139641446984e05865e41747fc8363043638126dcc0df073a0cbc81a8bed06c6086c8528037006a04da0bec0f11b722a9451d8a3d137a27fc89b888b110e10d421987b311762a846de87c30f7a2a7c479817d153944de53989ff147619b433b86750ce22a5c08b85f509962a4c89b8889227222ec55051398b121f1447988df0092140a89bc671152e19b408b85f5099626f451e8431110a0ecc89a8397181a2a726dcc0f11b72222c443843508661ecc89b8af9149a27345258a0f11762bd47f987c30f7a23cc0be8af0a26f3f4444387b3111610cc21a906d167e27a45348a2b11762ce46de87c30f7a2ccc4798b2b02fb245437b817ca26b045c1c983971d9a0d1c12c8f53212a139c609417d865e1ad40ed817b07fe05f45b083e105221dba836c88b086610d41cf903522662fb47d986b50d6628bc0ed88bb122e289c2c38b7c9b730cbc07886711b722be457b8a7b15d60e7c08b805115ae0ecc45d8af50b121ae40e98153019e392a6dcc0f11b72222488e906c9b7336e488ec0a501421ae2836c7b30ce219b4197911d07fe44cc1ed83dd167e2a24583829102be045c31186290bea21c432984a30ade13b48368524a23b447454489fb211d4476338911d160e284c847511d8cea19dc33681170bea132c8938b3f14562b9445d8b390f8a1624479911ca24f423c01a8a2f141622ec7e98a26a11f0e7c112908e9b7336e433891331512449c5835133873e3fb2893c0e107fe10c433680510766045c2fa817b07260d141a3810102a6074c35c819102be18a425189a31ea627f42c4911f917627926dccdb9206a28ac21986750cee23cc48a81db0d723fe41cf8b3f15ca162445d8b389b7310cc33886750cee36e458489cf142622ec479911f1609401e7d290069b7336e401480250b7936e621986750cee36e41d989fb202623cc88fcfa5223b24548034db9910a10c43368db9007626ac01c89fb022e0e4c2fa8345068e3d4c273871f143d36e621984310cea19dc336826911e62df448a81db0d723e942c18db920272a2c45d8a869b73045c1c985f51b722b9c4e48cf515c503c60d980f115613f76201886b057e0f6a5ddc7c51fb909a621a843316a503c60d98269157e447c55680f1147e280c4df8ab3177618ac3198635223a222c5f88431086a10cc7eb83b510be17e4893901310d544c660b85630a05404e51f8a03137e1e5c3c59012a24f0fec201848316fa3b8c5a986230aa60714353511d8c5619b433886af155e17e45e18e9d10be0414067839b028204d453a511b8f2e28325ddd11f155a28fc50189bf10da21a420184051776222c5f8843508661e54651901396fa2ae45a9873d192e2ad25ddcab30ce2404c5574a2d8886448a078c1b3157609a41e88abf223e2ab451f8a03137e2acc893911b1116385c21a8433225e18ac319911d157e221c3d9888b08622acc432855318da325c2b187cd0f86074c55a8ab715721bdc07883fb10d61ddc3b782d1085e06840cb8623145a1a9c04a81cf1d9a0ac2516c6f71482270434a912304b21cec2f28a2c81e31bdc52089c1090a0c84193912322622abc2f081051d9a0ac43b78bbb1e5214840b2808f01e2069a898c695023e187c3118ecd0a4205bc047512f911610cc21a886d10d21acc46584030a6624a288dca8f147e280c4df86770cea446c3198635225a22248978b53121e2df4201886b057e0f6c1ef833702c144be1d1912ea25b28fc50189bf086644768968b52a23719d433b8a8f074628fc50189bf10da21a42018405223a222488d912f85d20bc413880471555) (ReplayFast.packedGroup 6 0x10cc21a8fa504d21acc5be90d18a7241227d9d14711163f441cf8d3f17da40d42198435110e0cbc7d990131fde42de2b18c6d0bc204947254fef810e2674112901d1fde1f52836c195018603f2809c8bb16093ece85b8047202644c47f44ccd9fa20e7c6668fc51f662fb481a82ec9f8b439c50942ed910e1f0c4458433086a0bb27d9c39f111610cc21a88871f8a439c81a8bed216e3ed486e90d11f66160c48a86b311e614d42b184fa9f6b222c2198435065e0ffc8228fb506c13ece5be81db0b061ada666c39f111610cc21a8887065e0f442e98fc50f862fb481a8ef90bf63f444fd82eda0da23b482289191f650af60be80f10cda0af45518b3f162a27a4534864f0c3e188c176888911762ce43db8b330a321484604887f18ab2d8426181950b9d0bb658a8a67145619d433b888504d243dc1ce88bb16723fe417648f9981221fa176c39d0c9e299c5158a6913d2279c69f8b7d0a4e302443f877706190af60be85ad199a31541d08d3f17da19d433b866d02fa0cbc07888f9147627fc54c864f0c46057c549910d11120f8c1ee82bd05da0fec5a9808710fe2df449e87771176160c1888819154144364ff8a3b0cea19dc2198885010e24f445d8aa1218716244078817058a0c4247ccc55074234fc5f686710cea19dc0be80f1206a430c44488f9142e294c45d8b130f7a1f147d288f712ca2b6c80ac0470a06405428248f9874234fc5f6866d065e193c311815f07c60f741fd887f11f2028404f813b06ba421a47cc2ed0cda193c30f86231d0e19c433a867711f2284c5288b53117624c458287b716060a6c2908b6103e605a450248f985da19c433a86770b5a44343db914116a624c414d80050012080447c510da16e44348a3c8bb144d443633a86770cda2d4c8098b7ca18740d41d08d3f17da19c433a86770b5a03c4442910d2186285c13488bb16fa414458950c3874234fc5f690c2a21b0e840508057013e447409d81390c8603444bf88fb0219430e3278e87110a19c433a90c31426294413488bb16fa2c1429385871812358440750c3a18644348a0c03b006a44f67e98a0aa21b19b432786231d0e221433a867704d20c345be87770a4e404c43f8a491811430e336864f0c4610cc33a90b7008e404c5be893904d20c4c01c8270a16f22ec57150138246011c2c185030a0a132c25585f50b9e04740ca80fc9df3193c74385c70b96188c30f80cf032a030c0ba849f0a7e0d8404b808907f614945b0887e98ab19c4336817d20263be433680f1216e19c4336910d18aa28dc803d00b149d3156338866d200e0e7c8228bed206a19b4315862302be1ab433886750cee16b419790c311120f8c1768b5311fe24c445d8c550f6e0a6c002821b226703941b150c38cda44f47e25045865e411277cc66d01e23be485bcfb1211f402c53f4ef98ce219b477c90139516402c5844ef9a23a19b432786230c3e057c338866d1df22a5c8058a729df319c43368ef9200f27ec8058a129df30e7c5f690350ce219d433b866d065e3be444483dd07c60ffc17688ed1232401c7e2c8bb18a93e9e1128fee9df319c433a86770cda10cc442826911da246449885071d0e0cbc45d8c55200e0ffc73d836107c2086c06780d50536173c466874d0a7e3a3437a808d0ea630246b04c55a02612c68058b0482fb0cbc078817d16462a6c5908aef073e12c44458887086210d421988bb163e1f0c3de8fb7163629644ec832f15020ecc62a91351619315652b8a1b15fe16842ed85dd1096126484544b195360e7c577832f1f6e03c45868a9b073e2bbc52b89d714360cbc8999035096208941b180d90b6216d4425871317cb1bb4375853916dd2626197836107ba0f6c06c81b717c919f6134913d0a622df2258ca810cda2a6c5778a5913b2295c4eb8a1b065e44cc81a905d11762c7c62a888918be30043d987b70f8a2c6c58e86f7096206dc33d83e315fe0a443ba876f216e21c477c8622896312c45a988ed121e26240b0867d07c61684100884a98ab2a0452c89d914ae275c50d8431110a0ecc11086790ac22bfc08b9135072e303458d4221886610d41348fc5096223dc4768b7d001225944c4867d0b42177c42585b70de612dc26f417d81e205f41108a991f4e31545764fa79f4e2bb2836c88b086610d444387c311da24641978fb31f6a0ffc1b04fa791163e9c318862d13a6285c5298b15073e43727d3cb151fa241b2110c6770cea274c50b8a5315322c5c5768b1518aa40d4899908f086609a44769037123222ec0ed8b131f4a1ae20bec32f01e205f47d3888b110e10d42198221154a28ec4dd89ff15462a5431888bb15421f0c5a9890f206e45041d090c2a283221c3de8a9d1476222c219843513fe1f0c4768919137a28f42188a7303b60ecc89a8a970b42221c3de888b086a450442550c387fa0cbc73d90c305760f82110c88b086610d44438221073a315457c89cb1496283c57b903511762bd43e18d3f16a645165be8539228714d48244221911610cc21a8887065e088457c89cb1496283c57b839f11762bd43e188ed123240d47d9904587fe3c527d9c1db1f4a1ada110c887111610cc21a832f0c623ecc59f89e71456299c54488bb16721f0c3de8b53165640dc82283fd04422c1c2d0836501b23f142ee51418bb61adc24c858917bd3ece4458433086a))))) (q (q (q (ReplayFast.packedGroup 6 0x438486a4fa5814a3e9286ac8c121aa442601d8035227a289a87ec4011db1435646090fd21a944062659102a1fb221c3e1888b086610d42008f1d10d6202487bcfd1228e1ada86ac88b086610d45718a6313c6100470b91012006435443550cb8802383478e886b0c66432a870c4ad13db0e7451844ad81aa03c425688b7154912b606a80f113da22dc2568af8a053132c77cc5a10bb538162c487bd101d12b681484ad1df22a2a256c6710cea19dc4608b3b14d628bc70288890f8a1ef446e896715ce162402384ac9c0b19d433b88c1167627ac5358a2f086622141348e0515cd40a64608b3b13d629ac517888b110e10d421987c311da2464573902921c1439e1dd8860a1c3162435b819103b543767de8b04a1af162440b44ada036140c25684e09c0b162406f839d102e0c3c81b86b903b23812814c39d110e1f0c13491271bd527b64f69029162d43261ce8d3f21c141fe0eb8928a053035445b80f09fdf35844084f519f0e189a4f6c0d513da03c277cc66d0ce23d424f6c3d11df227b43368671116e2a2c7a8cfbd16113be61e889ed0cda19c409188b7161217e45e185ed023a3b54326865101fa173476bc49d09853b5674e8ccda0da188a4f6c8870f66333432683ef0ca2193c4f6807711822cec6de87bd166a2cb437b884f14220d1c1a2852113f9333644387b3118222dc59d8dbd0f7a2cd459686f7109e0d1c1a289fd18e714847a8863b9fde187a06ac0d50c7631cc57b90a3164131ce31d80d5154631cc1ce8b2121ee43f44454c7394622a8a47cc8cd04d118ee06a90c901aa18ec1cf88f917db428c54a48f98c7603541cf910f0742222c219843521ad18ee06a863b13fe26ec51d8c731116317c33b8f1d20fd18ee51880d485db1b9c42542bd8c6203846ce41df868e213a0c8c5891bd6062435b417d8c9e17ec2e580ed01ee171c743900b0d22045c2f8849d21ba010a06ac0f102fa0af45918a9b16420bb43368ccd150203548058fb081ab2a043368a9b073e2c8c19783d101aa17ec77c40d595362bfc5408b2315ba035458d84d50322300445d8b1e832310c44428ed70e3e0ecc76a40d58cda2c8c4ec903515ba035444487b317da2c7445d87b7163d035633c867b0cda2c8c327862302be187c283839f14b2276452b89d7143616b41978433110a09a4476894f123222ec0ef8b1f11f22c747da863b16fa0ffc0c8835f019e035410d85cf119a12ac2d386f5099a126a7dac5850efa203a47cc64f0c3e2fb428c875f11f133363368ccd16193ece1a28fa78dfe213a7cbc04719de04e4068810c999b048c590864f0c4641b446bc5cf09560e7c823904907f63582176c0f1110e1ecc45d8b1f1b7a1ef458e8b1b13b20f4446b8bed16190af60be82bd05da2cfc1e8888701e222ec59c87bd165636f459989e90f66235c58a8bed8dee193c427861f068e0d142908ef691af1bdc45d88d70d3e213c1a383451f663bda46bc6f7109e0d1c1a28bed1ded0bb615e817d0b5a03c41768aa5118e333454583b31f2e402c46b8b089f2f2a2c55289ed111610c48148a8b14da27b444387b3111610c42d688d71612045c87f91350726194430b8b2d109a3e643e38b3491af0e7c5358a2f111610cc21a8887206a3ed446b81db122a23ec88488f2999b0bb407888c7057a05f46668b17154a0e7c69f903513d629ac517888b086610d44438fa7073e34fc53689eb13da29ac51787b3086a3e5c37b884f068e0d1477b85210c3e19447cc4ccd85da333458b501f808e1402666c2ed154a0e7c69f9035057a03c446389eb14d628bc443888b086610d46668fa713d627b45358a2f0f663e5c37b884f068e0d1477b852109ce3db47b34ccd85da2a941cf8d3f206a048c15e89eb14d628bc4458433086a221c0be8ccd1f4f407c5964ccd93d629ac51787b3199a3e5e59a87cd1f4d33364f686f71452213c1a3834513fa14847cb906d0c4d0bb615e817d05da3332814d0290d3d3fbe0e58626999b03c445d8aa11b7a2a7c44387bd153a1bdc3d983d1199a2a64327861f0c46213c29080cb1f8b0d144c54ccd8dee22ec666869f109e0d1c1a2898b1f67139c7aac74b0e65333637b884f068e0d144c58bed8a421dd450882b104b23d52176c17d057a222c21880f1073e33347d98fef17da40d47e2869f05da26ac4fd83b3205317ec8144fc5873e40d45f6888b0862193c74382ed13f63f141d990fe9fdf03c415e8ccd1f663fbc873514783b623b448c50dd9f0e0d14313884f0dfe3a327f7c88b228e0e7c219843517da3ed47e890dd1fde23b448c81db20271adc29886b49fdf221c2a9856318da076c48a88fb2206404c34a914c9f673ecc8a38fef21cd42de02391309fdf222c7e8839f1a7e2fb481a8433086a221c85b86950d223fbc8a6c7b3192e1f3445d8a6516622ca437b884f068e0d1400f84e7002e452e12c873aa16f0e7c4458887065e404c85b8fd1073e34fc5f69035086610d47f75149806a00e4112826ea28b041c46685a7109612642ed4ccd857a05f40788ccd228a439c1cf914917da40d4176cfd105d945264fd900b1f8945160788fb321cd44361298390a1cf22ec5894fb3873e34fc5f69035110e222c3e191411fa210cc21a8fa504d245143594ccd873e221c445864f0c463334091903517da34fc83685cf1f661f0c8a084ab1fa2) (ReplayFast.packedGroup 6 0xe7c81a832f17d6088485686790cf60e7c81a832f17d6088444487c5121d45ae2978fe8a2d309cc862c26f05ca0c4a7fcc32f07fe43125bbc32f1ff23fb41b18b771a612f7e25e878d209124b64458433086a168442585db0932137c5ef8967013e028c4968ff6a1ef0e7469f832f17d63fe4112908706c6037c50790f6a09f196482750d193ca29942d08af520762c4a46bc8d701e143262ff900892171bdc7aa48d780a222f459f8b3b0cfb2b9c48588d7151607bc33e8b09211b17fc6f0467d951607bc336839f1ff22cec57389eb14d628bc33d8679162e19f444487b70f8a2cd45a9908d15f216847f68b7d096e43442db508d8c0a191430f86db0a3e14642cd467d962e2a2c0f7866d13d629ac517832f0d5610c4442822115f20ecc302864502ba1b6c067857d0cfa0d8246bc39f1ff227ac5358a2f0d56011c69f909b1612432484688890f8a235c57c80df19de06c447691459232077246bc0470cda17dc2f685ef0996041428181390b0a06c446b50c9982e1584281509b9a7e011c7fc867b0cf2423444487c511da2d4c48c90c903ba16142ecc5d9027142364428fe90b0a203c5d1c5372035242e5738b3b167e27ac5358a2f00a21aac44588871b7a10d421987b30f7a1f0c4768b53121624640ff8a8b03de0ecc8468b090bfe2e8a846cb2d14d610cc517843511da242c59a86f7220636e62658f5483ff0e7c19780471a7e43240ee858502723e5c28191450bae086c42581ff04dd243e47b908d16a624c44879035073e0cbc2d08fed1312212c5be909b065e0d7406c826f02c207fc6dc467d902e0fec185847e844319e41978fed0cfa417411050f784d23fa4112878d06c61c3406890a081e303c438b88c121ed459e26a91658e3221142ed51618e7a218287bc17d18e62afc51f8a03137e2acc55c90f70cee19d48b0915f22c71f1444451618cea19dc51f8a03137e10cc8afc8f322af303489a8d3122ab18cc3c88868a26b18d4890c40510d944361a2910ca1ef31cc55f90f7111541fe2c48deb20061adc31a907ea1ef31cc55f90f7110d43ee4ad88eaa1ef31cc55f8ab302fa2ae45018a3f0f8626fc6068ca30c6618d47f44f099c2e400c6984c0d880628b63c9886a8e2f05f44328c73157e2acc54780f11576231c4038c0d1e122aac4448671155e2ac433a86770cda28fc50189bf145a1f4c479893721ee1c5c53a900b155a18bc43688690806101489047178746011c7d082710e2e140428186ad0e1221a2516ca3f14062ad487d8a2d14e943ee1d1804721f644b617482f104e143ee47988f7126e2fd487b8ff69e13222c606c807157628fc50189bf15662a3c21a84331e1219b433a8671110a2ac447988f7155e24dc5fa8c0d14ea0e8c555804721ee3fdc13886e7008e1c6426584cf0bea40140828337026e02dc42550f786260b14201886a9e1310cc21a8a3f140626fc5598a8f1556385c8018f091c2e400c4438435216e44b2784d12b207105f663980f1157a22dc6398abd157e03c40be915715762acc5568a8f147e280c4df88bb157243dc336867115622abc7848a75181a22243de8ab5145b045c51684e90be928b652089c1076644d42228a2c981b19b452089c1086222141d98117226a17d41cb8ab509963032784cab30b12048c02386151e12140a87bc589204a37ac44588870c6243dc3e18fe9061e3e84164881899831bcc11e871a82fb31cc5478ab322ae2afc07883d111762ae43a58589198229d487d817c99832acc2c48abf0246011c80d85030956132c660866d22a933064438dbd0f661ef455b8cc1156945762e3915b893e456629f84c2a2af31cc555495992b22df41118ed0a1f731cc53a8a0315662afc87d90f682fb37ac3388ab102fa2aba8aacab10c9e449e3119125a0da173a87dcc731566449455f50f79116221c35b843508661f0c0c490f698e703c406a8aa718e610048678b4111823b6459e50ed95f612ec57450cf873e28c2639c0d501e22d0c45b8c72a0eb3ef45854c7381aa2a9c5378a3313de2c945a0839f18e641d457d4fdf8d6606c435c4fc5899a435276ad10b1fbd31ce06a8aa716820e7c5a1832f044a0d8c067875116312fb606785ce91af43245a947518c9e235a256c64f0b95035607880d5118212b2100c2010ea112c60ba8622895b035407880c9116e2c7c87e8b22819312b42588bed096203540788c730192230455040c99116314c444866d152e1edc3de85f90bda2f0c54f8a9d09ce1bdc42780c91f8931ce06a84b1095a03c41da88c11daa29cc87d8c729dab12c406a80f1118212b409190cf0cda19c454c8ed5152d433e1da8c739c1a10c443283d10c562a6455089bd110e36f43d987bd153e2a7437b884f068e0d146398f52896312b406a80f10962449c85190cf111619c433690eca19f1004197888b22a20e748aa8f1d1396283c8675151873a3452893c8c122a219b4338912722ae383286ed0dd150d455e31790eca24f455489390a3141d455652591538c5e4472893ce0d0cea18cc31789cb224d454678e84011c1a21ac319862f1396292c5078af50f2631347f450d58b4e176a258c0d5095a03c486a88c113da43f4338866d0961453e1878793102145363c8880e896312c4543513d8146205a893d0c904d13b5676a910f8c563832870c8c11625435606a80f1095a)) (q (ReplayFast.packedGroup 6 0x23e28b5d035073e18145458d3f22d543a6826917493ab192452a89d49fe7029404f90e8919f10cc21888071fe62cfc87b839f206a34fc8b588cf15f145ae4f58a6b145e10cc21a85f715ce2c24023916b09aa134447b808717ea24f41898ff6a2d7140c2808c1722d53fce2188ff30d9e192452a88b9090a0c9c4eac9d51d7944063678485064e3af2833c64120ce440459f917594d227a467a8b149ec707bc1d9848705ae10bc0d08f62a09b0e7c82651738b2e1b8a89ec1ef07660572880c39f208e10cc40383fd119d426e7f482690a6a42442dd48cf873e0cbc1128beb06c6452406c9031119e212c49389390dda1b9c84d50678c82419c4f48a69167e30a457b509f818203f2833c64101e2419c880839f07f6089484f832f227a0d8a880d101073e0cbc1b0913d819e3d5458b5101917245dc0a48c28a1ef2a2c4629170a1a30c9c41f509f917245ba84dc245062609aa837c907122e04340ee8134a0cf2be4827ca4d139a33d45764ff3917221ea320c641125a3fca81dc1f705760a6a817c78b15413fce87e8aa0925b1904078892d21fa3fca29dc5850a753fe64618fd69fe710041978cfd0c12180c543915115e924b632090fd12591d3e1ed874f111124b620090c71671190607881ff0c822a9449686090c0617f45398a95152e2ddc5494feb83de1b727f1c8b50cb2174437186dd0ad615142cd492d916a2fa246bc5a1152919060ff80f111ae190459d892d19f93d5632285ca925b29ac51786ab0c12180c2fe8a8b15f22c24573867b0cf21d44476891901be0e747f681dd19dd19063208cfd0c061824461866d125a3d541ce89b914f629fc112906719e13d568298f549fc3037c8384f55a09a3d546c28b109eab19f443d8dab8c922752320c8c30c8130fe251856f09d5235e0ff80f111ae30fc67e86090c0617f45458af916122ddc5734c3f987e230c6de8ae117d2182430185fd150a3fcc5bb8b0299fb230c5f44c3f9186222c722867d13922fa430486030bfa26e44e689d116ef037c25d8c3e922b221c6de87bd164d235e4618b3b0c83190458285fd17d1190646189e514ca19f4598832f07a2434481f41ff83fe2a844de8a3d154a03c435588bd1526235c3368641152e33f454a84bb16fe2a7c7f08a9892170ff41b048d795462a845498051117a27fc4de8a3d14761aac46b8a97211a29cc1d08d3f1116221c6de8751086a1f0c54f88f311ee3f3c48a8909152a077425d80df026a427c2dd48d7954222f44de8a3d110e36f43d987bd153e2a747e7890b20522a52320c9ff137a26ec51e8a3b154a0cbc1e8867b0cf22a6481d8a950b42212c3a88b53129e428406c905d0b7612f43838ff90c8119f67e3865f22e90886345868720ad07fe02888d701e23d540ff867d167d07fe07883d103fe19b41108ae516ee2c1c67e8af7044a3f8c6d58b329fc729a44f48b151fc319247e34cfd8cb217dc67e86dd0db23e5c2e381ef01fa151400d84c296ef29a44f4866d0ba62c54324903b1e8215f47e38b330f6e21f63bc880e84430144110839f229245e43a88fe116ee3f8c444843510fa1aac5ee8c170ac2393a43ec39f11123f848808aed208e305c32483fb10fa203a7f1c8851fc219b41978fe3139a275425d864920de1ddc8244fe39fc20e7c336902f121e45cc5764b77865e2fac5058ad7044a2f7c1b1903116ee212a7f0c39f209d3ed6052913c921f02a4056872d0dbd1d46219916284430e7c81a832f17d619b435583d10cf224b48bc8221121e3f843db88891f6a1d4481d90f71d9312ec5bf4751873e285c7f5904684430e7c8bc9035065e2fac01689ab1392275411290470ea2426c1b183ff139a088406c8ec911113f861cf866d125a1aac1e8890f1fc23f8c5888af3208e12ec32483fb10fa41228bcc225210d3f8e336892d1fc543de1cf88890862411c87b83fb14f645c60f783b309053f8e1cf8fe3205f089482384bb21060fec824862b10fb1ddc43e4fe39f9a2bb27f0d03b1fc5243e1cf832f07a2282c5238adb2076089456b836301be243a496c0a9015a295432486de83ff08946db80f103fe24b458382251fc22bdc028832f01e242348178a88925b08946db80f103fe3f845998af70b42221c3d987bd1656242c26585da83ff014444588870f661ef43e1892d03fe45e48b880a9015a1cb45288a5d0dbe17944855171a2f201448b885f713a23f3a8bcc051029245c42d691771f9d45c681a839f065e2fac8808fed044a43dc5ef90871fd227ec8468a12a2032bac87b908d14f507fe1cf88870f86222c21984351b7a0cbc5f586ab15c22c0c5118a5f211a2d4c47988f7150a245448481fe925b0e7c827839f110e1f0c3de888b086610d419791010b4224b46e985db006e133411290f7210e422a880c8870f861ef43d9888b086610d45258a0f1fe62bc447b890b21ee24248804149829245c28bbc02d0062273432c85d0829302a405681490dc53d5659d8f550cda2794532917316252dde37586ed16ed3e5e32c85ca9eab2ce41cf8ae314c6289c028832f0d56222c443843508663d54582908d150e34fc85b88f311ee245448481dd1f2d42360f7908c9eab221c3d98ae307a243442ed884b099613543728f55165145d67e38f25084e3af28b9c6491d8d45c605480ad0dc145be32c887aa2db00ec01b85de921f) (ReplayFast.packedGroup 6 0x4461389fd179246b44e685d30976418406f91ef073a26f43a0898f0dce16f43158def10ed47ce2d285a316d947c63368e3113e147be4e48bc9235a27342e9906101be12ec006800f0022309c4fe832d00d601bc1b18225137a1d041e5898f10be1b9c2fe870b0eee21dc8318664a3cf0044007800d0e7a1d0c4c78dd71315479630091bf879e217a613c011001e00344d18bc9235a2734008800f001a309c46189d90c5e2304651801e984f2f248d689cd097647942e98011001e003442f8c2720c20f2c06f898b1cae08944338712984f2f248d689cd0976479c613832d0022003c00691bf003e1e2c8f787412092262a8f7cc2723d30ee43a351e5979246b44e68011001e00348f251e7a3ce47a44e451e78736309c5e4885f23ce26e48f6c02d005643aa8f3c011001e00341ce89bd115623043a089f123ce007a8f4cc27179246b44e68011001e0034300899b073a26f43a18741003e39844c751e58c0217f44e4899b13b230be25d80df185d309e61389c8a38321142dd51b18dd61bb45b74c27979246b44e68c2701be26e430090e6984f2f248d689cd0976309c61789d89793003c0068011067626848d891ed139a2f244cd80df23ca0cb41b0800d0022003c8e089fd0676268420091ca97930eec8d88609001e0034008833b134247044fe885f1792218445f89f1003e0d0c4e291e90c8147b63018ea0a3cb477c1cd91b1005a00ac8f289b923d718248bb51e98e82479e8c0898ea3cb00340078011238227f48d8839d137a230c8208bf118661d0c4e6898f1392398400f51c1a3622744008800f001a22d48e08e87139a0ed442f86091336272419d8b771341470e373870aa38336ac8d8c9d1236218ac8e091c2a3c722dc42e51c3a38627328f0c79b0ed9477e19d89c0a38346c4006800f002247048eec9fd23b7193c4be51d98e520e5a8ebc69912f9475626a89a2a3a711048e3c8ab113147064e889d9236218ac035806f10ca199c3358ea10022003400786071336471c8e051cb868626028e3c9c90022003c006885323961cf400f8deb002201bc336867113e2225444c87ed0fee1fe48e351cb93920044007800d131e472c3a1801f0f1616248c089f11bd619b472c8894a3970044006800f131e27243a391cb13e219c44d989ab0042325c70b86b5200621a4443888b03ae1e5c1798928a3a31c740849004a397472c34b86990136473e3f591cd88ae225a8e5c01100de2ed427e88990fd61fa48e3c5250136072431451b193b22744008800f001a3a1c4e691b1238e27f28e4c4470cda22628e3c62f238716848e151c58f16007a8e1cceb139147061da8343138a003c006801106762684015802f10ba22ac46089f1003e19048c0906713b946fe008800f001a1d0c6f4898aa37b12f48dbc4b516dd46c674388b717d218341da91b10686003c0068011136a01b4035806f23662d1c8db91bb8c4625f28dcc7ef1ec546de34f86a7236b15c431351b3805a00ac0f1811302a546c6743889f1c620ed42238be9112e15e430691af0226051404d82fb090d46be016802b072e054c18281e3013546b62fc8ea0a3570044007800d0d2625f28d4c2271b05469e1e391a581f20de28d1c07300e21eba8d0c4d909b62d528cfc42b085a01da8cece910c9e21ec43b841d083e153403b519b82d6189a8ccc0df0b75465e2ae850aa32b0fcc16883f8a3271b948c8d1010e1525662c5895912e9463e29890f0a31b1c347f1c84706bd28767aa864520da188c50e862688df196443b887b05be3f8c03b854908de1b8a7f1c19d03423f8a8c5ca59002a004c4fc4b6d843e2db27e5c6f71f9544a62039128a3131bb4198884aa3031b9c3de91810e3146161d78390a30700ec8c251818f7a221c2b09183007622248c081bd0dce1e2c7da880f11e623744b989670e161584246852f09ba19c42c551878bf217b28c2cb7d22f9460e3de86e70f16203c279870aa3030bbc63f4c61916231828bfc6f90df626928bec56122eb06f45a950f78b4e13342ef506784a20ee41454f9381a20ccc1b04bc59f462f125bcc6ef16f13d8e4268f92919f233c20088650862190419780f107a2419c4628f63219e27b48ba85ff0c0a07bc1d98051090e0b5c21781a50342054c08290f6a2f7005400b803ea1ef2bdc58385a115ca231442585dd0bbe1b9433684cb09aa3d045958837104e1cca47cc4cd09a223e24a7c18903ba245c4a7863c9ec7190407883d1119e219483388c50292100421890f71ec645d28bbc1ef02b945d68638a88a2d71f6c39a50678c8203c446288cf080210c487b9067208d43de4f688cea0cf0e6c1cf848303de2a22827c02d00621742670c59519c139162f88575194d233e320832f01e2233c45f8e4520822be482783fb20ce18248a88a8aa09f391445f904115f20ed421890f70906074c06f8cef15cd41063018be89c8b0cbc820904f20ce18241fd88bf1c8a45ac8a889b8a2d710a421388bf1d7a324c43b51018956171a820d04f20ce17f430488bf0862391482089b913a243a65bb89c8a08322fc82091011101410645f8c9303da4102833c8bf17d1413e67e8603209d233e3208807065e03c483388cf07f643a45178a6b13d62cfc1cf835f06c2086c067916b15f2345406c8a8b0bfe07bc1d9805115ce2c240a985a1020a374c2ef8679099a))) (q (q (ReplayFast.packedGroup 6 0xd0c4da806d00d600b4015806f076607bc8d9908d02ba054c5a389d10c0a4822905c00d0022003c90589b500d601b4037834307362f244fb833b13420e844dc91b3168e00b4015921113b217fc0f7860513a2054c904c9cd020a41749048dd29a6734cc4be5211936a01ac036806f001a0044007834307362f244fb833b13420e844dc91b3168e0e7c4de802d005600bc9088153020a045c1c6838b13a20a142d485dd063a19b4338809b12fa27c4314857311394846905839b001e00440068bc913ee0cec4d083a1137246cc1cf89bd06d2007c018802d03a60514907809b242228042e7862b1392162435c5211936a01ac036806f001a0044007834307362f244fb833b13420e844dc91b3168e4174315897d236b46d4311520f849a110c1cb520b936a01ac036806f001a0044007834307362f244fb833b13420e844dc91b3168e0cb4018802d005617340ac91ed139a04144e885a501b202fc6ce90df241325f43158d32a3fb319c4be50bb8022003c0068031005a42ec2e751df96fa06ec5a951d78022003c00691c506d30034007801123ae27f445d8368a3af0da48eb88c513b1475e2d9886d0686271483ec40123bd3e3e4658887111626cc4d58021110a0bcc70b92090d692e7628f809a8e070ab43b745b38022003c006862b0c5e3a1c500438198be2f721b4cb9d0022003c006836913e20e043f587e90136112c8eb889887030e0444b4369973a0e6c008800f001a0cb44d989ab00420da474389cd1f1e27f42d989bd077a0f244d0899b2252037c78b8363241e087c31b907c8b670e6c19685b3109647e490586390c6e1bb4375839b065a26cc4d5802110ce1e5c38287031a620d7c2dd88c91382034c1df89b8a3f347e443445b3865a484c434886d0f2e1e5490887090b6647f2908c845136626ac01085bd0e1e062c9085213908a26cc4d580210c6e18e42d7870b0e1e1e5c908c21d1ab1483e1cd89b3135600440078021001a0ef41e489a1133644a406f8d3106c6087c813884b241b1c1c2dd520b865a477c824822523ff16d41b14f8f86d20044007800d173a326443b89a10eee1e6c4f083b1240e262a1b4c62b0022003c0068b9d065a26cc4d580211f1e27341b489fd10d221b4165879523f247fc38485bd03160d7469889c1204e0ef410e898aa3ff2e741cd832d206247f61b191dea3f3212c38185b686d30044007800d173a0e6c7c789cd065a47e443c83fb06d226841d991fca3f318ac008800f001a1ddc3cd897d0c922764008800f001a232c19689e10dd2212c2d185a51a22201c7c0870d1a9e16cc8fc83b1137947e64d989ab0022003c010800d2406087411189c120fa23341df8975133616348eec1d90d713e3e008800f001a47743158011001e0034432886910da1ddc16587810f2a26948fc91ff110e42ec3368ea10022003c0068b9d073626cc01089d91f1e19c43ed87df140a263c2fd86e70e3613b44cd871905de17d48c18105030e062c09a51ff8c5626cc4d58021110a0bcc8ff89d90d6a232c70b9209835e24a28ffc011001e003485d51f98022003c006888b11121ecc7c790bb8c8a25f27c7c84d0ede1db47508b9d0022003c0068bc913ee01b403789d91f1e19c428f8a050bf627242cc899b107e20e418582830642262c1588fa1067a08944d04b9d8022003c0068031005a0cec4d08b9d1402173c31590bb13fa38348e550bb801e00440068b9d1e1728046f8c031005a47e25cecdf113e22e74223889711321fac3f4881f1e16026a5cecdf113e216b485d806b00de21dc5ce84471c62225c8ff87eb0cca1a6404d50bba41237c44f8800f001a004419d89a1179227dc036806b13fa42ec1cf89bd06520d0c223842f090142ee008800f001a0cb44d989ab00560084017835f06c2089410f822701b203844de8329240a1cfc14289c9131e08ec25d86e70e3a1c2c26790baa41337c44f8800f001a004419d89a107f621e44fe84011302110475388971132120c3f481c50135481e1128d829f6f07bc2434df18022003c0068bc913ee0cec4d0884d00da00ac0178fb7073e26f41948df124093ede007800d00222134036802b005e481c7db83291be31cfc14289c9131e08ec25d86e71ad61c6c38589a50f661ddc3b782fd1be13ede007800d00220cec4d0832d13163edc1fd8de89f6f003c0068011067626844c5832d24123edc4cd5209801e0034008833b1342481c4c5920b0912220c904520b8022003c006832d136626ac010830b105a08941af836304e60fec06f80d901c240c443c89fd2252212c8c486eb214223244708d31009618dc8415207801e0034008833b13420cb4016802b240a262c112835f06c60fec06f89b9240e07bc241838b02a5481e008800f001a220c90389a0a41307bc903c1b323954816015802f23ed480e112870ca40307440e583f4973b01ac0378b9d24021a5c33252018d1a2e728ffc89711321fac3f4868f013547f668a899a9313222c62f8988a3f700c40168011001e00348fcd1db0b9d47de194828ea3eb374c4e84bc99792477a8f7c5fd2363230c6345061a04e24741144bdf844a26cc4d5802117be46c45e64c278dd61bb44644bc9801a003c0088c2713fa22dc5e4906110b60044006800f0c02266c42e91ad139a0e6c06f91ef077226f28f7c32d1c9541864e4800d001e) (ReplayFast.packedGroup 6 0x26c44487b30f6e269437b927f071e09444c5839f074627044dc909b06e949fe0be83950e76041426584e913a249f62d085dea4f70dec4e0527990a216b41cd817d005a0044007800d005e38cc4cd83a124ef27045e4837513fa0fec76c4e338056423471990cca4eb187c939c5790ed949c63f98697113949be0d781b1111549b644e8821113149ae1d99269822e310a933c1170bfe319a932c39907660482931c30304b549860a281210bfa07c292fc6e50e354976182825aa4b70ecc0f7847ea4b308ec1cc5257915e34e292ac3fb082a39ec4e2490b82fa0e6c1cf890a9c6727344e4802d00562744308860b0b4213540f78e330bbd494e22389f0a4a307f40fa835ea49f14e4359524d8aae163a925c6b90ab216328e0c4bb23823442924c41b06f937c66f889fca48f17ec2e65245855a0fe2921c5610e3148563fb9214a4831c8c427523f85fa1dba91ec2ad08a60fe291dc8ad112948e633c84d10bb548de37588d097cb26cc4d580211b8a1c4c5f2870ea46b1d0443043818702222a89dc609227548ce3a19204a4631edc5de522f8022003c00689e10f023e02916c7cd11e548ae2b7873aa4531e5482492278a6a21a2516c4071459489625c853109f548861e490cc8b6716cc4ec51fb86ba40c2018c031005a47d632785cea397037c4d980211a3616ec0c785352377103446d894ca35f22ec66e517790f618ac6ad513b879a4332874c011001e00342fe860913a243a44cd51398c6e21a2866c02d005645da22dc37b08b60df22afc55f091f123c28450bb9bb60fca84dc02d0056117c22d8152a0fb19cc866504da13627627e9c62b1d0d3c2e46d894d081536ae34c861e9a6710541f84bc982fa00b40178b47884a0df2485cf7113810da620783f083ff0044007800d0c56187c4be417d83fe18ac6d589d90022003c0068bc913ee0cec4d08343138a41f41b4806d02fa2294718844723ea19b435a81d31216262c4da904d090926d617d832a921736ac4ec81ff0c560034008800f20fa05f4718866d0d6a074c8e58447114a242c1a18369003e213403683b10906121c43a830b063a204415887790ee626920bec00d0022003c83e890b03fe18ac6d589d9179227dc19d89a1068627144328369003e0cb44d989ab004227c40be888904ba221c4be866d23f619c44e68a05136a266c1d080df1a7e34542de83fd227526d61d88343136a01b4035806f2366045c5a3920f0bea18a42b7809a921736ac4ec800d0022003c1a189c5067626841b4801f179227dc42689b313561ecc48583a1073e26f48fa89f10ea23c643de87c311e6277446f825100921cec2658fd292171ecc008800f001a41f48fa89f112163c2a0ffd0bb1b5627640068011001e0d0c4e2833b13420da400f8bc913ee21344d989ab03fe0e7c4de91af23ea27c478c8d330f7a1f0c4ee82510e76132c89c89c89a6707fc8d791f513e230b469951afa17626e40ff839b001a004400791b3067626845e489f7073e26f474389cd1a6619b42bc91d7241e026a699c9b500d601b4037800d0022003c1a190bb13720e6c8d98b47237507fe85d89b91d0e273483e81ff13e234cc8eb91f5076638c42238579235d47d683e88a51a71475e082811723e934ce0ff89f120fa19b471841ffa17626e474389cd0022003c0068bc9067626841a189c520fa21941b489b500da01ac037888303fe0edc8d98b47121634cc443490b801a00440078343138a36ac4ec8f1906d2007c3a8833b1216268285dce87139a36ac4ec8011001e00345e489f7067626841a189c520fa0cb41d080df1a7e0d8c1b083fb058e21fc43d88a513e242ec78cc4351e3142ee0068011001e0d0c4e28369003e36ac4ec87510eee0cec4d089ab00423e94407890b8f86242a6d5c011001e00345e489f70676268483e832d217627346d5922110f60fec8eb899b24470e8468a51d7801a0044007907d1b56488443b8777217627341b4801f005a00ac1d9908d03de27440a981050716374c243866d23ad488645e907c9b5736ac83e4fd39fa6272290fc8bd1b09487629785311b8942f60c7818b1b39242e4d989ab16a623cc008800f001a242c1b4801f065a26cc4d58021217a42843c7878d109634c484880e1043e0d8a90dc7c30cea221a85ec90b065a26ac01090a1109642f4386521987923e7a90bc3e70561472e008806f0ae2185c291507d8022003c00689fd20fa472a905c6791899482618e8308a3af1b7c185857d103146ae3418898a0fb475c83e886a92170044007800d06760d0c4d089c52412276448589fd213716cc706490b9216229471884470cda46ac44b89d10af216a42ee8105020e26e41d991ae92170034008800f241227649058369003e0cec4d08343138a001419689b3135600844f880c9242e263c60087bd110e19d48fd89cd01b241747f6890b2135485e0068011001e0ec490489d906d2007c1a1884d00da00ac0178251050a0c2c18e89c90562162440c88170eee1de43d9876f134946ae0068011001e48244ec8369003e0cec4d08343138a213433691ab13e20324443888b07621ecc3de843113ba094439d85eb072d48563fc809aa41342ec4e68011001a003c904899b06762684068920b06862714196905d06c218ac1fd840113fa484e45e887aa423100443552098022003c006833b1342)) (q (ReplayFast.packedGroup 6 0x16b44ec800f001a00447b889a100d601bc93b9233131e007c373925d0b12398438589fd0eee3d344e2832f10ee199483184d51c9d16ce008800d001e3dc44d088c320822734874885e89eb08947258847179906ce0d989e917c20034007801123c627f47b889a113c2262c064801f14622604621843b00da13d44ee817d072209641959205118616cc65152538f1634ea902c06b001a218c24381c124c12786008800f001a49dc919898f003e13d692e885c836727240be802b0022003c006802f036626f4145824d04a2481411d898f003e31fc64186e724a627c426a871b072628143d9811f01361a6c44e41b382fa00b4017927b13924a1c0648011001e0034112928d251e12ec25c8a0103662f2c38689dd0dd24a4c4d29129252a1e6c4fe41b3844a0d3412e89c902fa0044007800d0eee4a5c4f0878113fa22ec27a89dd03660e4c1c8823b04b209ac1858f39090e070404d41b3869a10ec2218445088e271404d87e5250a06ca27ac17d09ea08ec1c88431088e27c494cc7c711114a5e0068011001e272425d8a0104ba05f494a898f252e0e4411d84f5990613d4137529790a210ec2218445088e271404d87170fbe23149425295939200443ed86f71f961cd411d826b04de0c2c0238ec1252226e2949c9b3135600440078021001a211442386ed0dce1ba41af836313ba26940c58fcb1a62132c46480d1016226e42ef8a05252317ec8f6528f844a0044007800d20921c3c5fd87770dca1ba44ee89a50fb63f2c39a84cb047613ec13592898afa0c2c41e52878022003c006801f250e2804944878b1be14a3625786eb0e1d4a2e4d5802106660cc446452898022003c006801f01924a1c5008f711342089412e871317961c3425784b913ba211c376835f06c637c40c583fb001e00340088f711342007c0be89b3135601b401084012252328c4c08d310c5610ec62188c9209e0e44068825913720cac0a2847ea50f05f40168011001e003401784bb250e41244e08bc906ea3b7c4fe528789760044007800d0f161e3c4fe8bc9134208945e688450b7603640708bde988b041462252858b2a20e2941cc170b1d48862678500a3ab180c454885e88fb1e5487840c98022003c00680c914024a0c4fb839b1ee226841d089b9073e26f4015802f2442263c373928708fa0a1411d871d23aa17ec4e484d513a14756008800f001a0324500928313ee48844c7839b1ee226841cf89bd0dce00ac01783a113724a1c23e828504761c748f691d513a111f6016802b065211f4942815ca4430e6c008800f001a0324500928313ee3dc44d0839f137a0e844dc922102fa44ec76752878022003c00680c914024a0c4fb839b1ee226841d089b9073e26f4015802f0dce4a1c2fd92851392274419484d51d060a12943c00d0022003c0648a01250627dc1cd8f7113420e7c4de83a1137248844ec802d005605748f6904f03a6274431586b50cda19c467489f0a50b1b9c38a802b005e17ec4e4874513a21354741828aa4431814910528387360044007800d1ee2268490a899b073a26f493b9233131e007c92e904124ff4974007800d002227246f889d9230216cc4f891c91bd54976008800f001a22dc45589fd230227c290ac6071d4144ee223890b887627144ec800f001a00444d0928318e50326007800d00220e6c48589e91ee226840be80c913e2111c4558393242a266c1ce89bd2276073c44c5215873605f42238391115646cc89d889722ef003c90a925ca2770e6c0be8447072222ac1268899112e15e404d4c478c5e3712064c0c9001e0034008839b121627a47b889a100d610ec2218445138a05d404d913b13fa10047068d4b0c5618bc4d289d9188e25f289dc883001e0034008839b1ee2268445b885d24fe262c1ce89b9227631ca064c883001e0034008839b121627a47b889a102fa0e4c942898b073a08944dc913b022e27644e880c913024a1c4fe88b7082a45dc4e45287a2762764317908313914a1648589e9073605f4008800f001a3b3c93f898f250a007c8c091e313f94a161cd9204a50322ac42e4f7182fa3dc2929c02b005e0a2c11d8011001e003400f8c7f24a549fe008800d001e49dc4c786e7073605f44d989ab00421d0c00f89c91cc212ec5e689fd0e160b243bb878d1ee2268410f835b0b7a16ec315902710ee34c445a863113b149de015802f20cf1d04833490b9216276493f89b924ee0e6c007800d002200bc0be802d06ea26841cf89bd136626ac01092831d9e4a044c7884710920ccc198834f06a22f2c38785b90a7212d4317863111a227f447591af0f1e007a941d1b302fa01ac008800f001a10c4223843b088627c40ba809b18a62224502897d022e30ec1ca89e104a21f1c4c75277a4fe26e41cd8011001e003493b89a1073e26f493c89fd082a2714197909ba50200ac017845d21360e3c142528182fa0044007800d1d9e0e4c4c781170dce364c4e8527787f60044007800d179249dc4fe527f873605f40168011001e003401783a113822f241ba89fd24f30fec93bc62f10d9242e42885ad073605f40168011001e0034017927713ca242c4c78e3313360e8493d490b8736242c4de873f240949de1cd817d005a0044007800d005e49e44ee927f1d9e262c1cf9276a4ff0e6c0be802d0022003c006802f0862111c221844513e2) (q (ReplayFast.packedGroup 6 0x262c112802d13ba26cc4d580211462260421d89d10e1a1bb4375922916dd27460068011001e28c44c083fb02fa1ddc3c5878113ca26941f983f10fb61bdc156876d12fa05c45ce41b381920044007800d00560ec44c5822513660084423870d0e1e14dc0d98409139b34c4945928d134506ce0078011001a06cc4be49c980560324008800f001a037c1d8898b044a0d8c1b3884710920cbc38685b90596219c8e549c58eee1c324dec6950bdd16ce27685f488fb13540ffc4bb203d026e0239220805b0044007800d12fa0044007800d00560ea44d083b313360ec44c582250dce0324901802d013606ce008800f001a27f401889cd01be0d8c1b38849065e472a04dc00d0022003c064802b075226841d8898b0dce480c0d989f10eee1c548c0878113ca26940ff85b3001a0044007802b075226841d8898b019228c44c0843b08fa281438a817d04b6026c405c11f073116ce1d883b50fc20c8413cc7491075026e0068011001e00ac1d489a10762262c1da80c91462260421d86e7240606cc4f883b313361c540be825b01360e642a9810504f249bc09c8047134507fe0068011001e00ac1d489a10762262c1da80c91462260421d86e724061e044d2847d140a06cc4f8918113ca0ecc4cd8225005a2fec29b817d118a11c44ec83f107e60ab40b8809b0aa61a4428f827903fe19dc7c741b3888e0044007800d036627f43c5878113ca269445787dd112d06ce45281b288fb0044007800d00561b9c1d489a101920ec44c59203044a0ecc2e9847d13e225f42238011001e00342d986991c6222644fe88af238916ce2238011001e00344c586e702fa04841cc823b22ee1c6c1358897101622bc4f2447d8022003c006897d0022003c006802b076a0ea44d083b313360ec44c582250dce032490190bf08fa2fec29b89b3004209e4016810924de3b142f08dd3026a136425f80db21f511f6008800f001a00ac1da83a901920ec41d9899b0cf219ec4be82798022003c00686e71342262c9018225136626ac13c802d08fa1c6c444823f12a511f63de847c805b0044007800d059644a41b389fd01be00b223ec9b313561f4c5a9896b0f8e08945fd8537004240743cc83758812036c1b3427991060044007800d13ee262c4d089b3135600844678d3f206a407444441b3844a19a43bb925510f10566182889680df460400f406d97be096a017c2f7090d00b60188a00805700b40158011001e00344e4806f08fa273425d827913a2371401789d90c160dd431789b913fa056408291d720f247c2017c47d139a0044007800d00de03240d9827913a200bc71989dd1ee2268403689fd12fa487c1fd8415138a0cbc823909b137901b6007800d002227240648f711342168403685b3138a0cbc5e7921112171c1442545b388763d248b888c50e9501b643284bb0b4216ec007800d0022268406c8dc5031a01b403583fb085e21ac21d8f490f2e262c1128be4805f11f44e689c909760044007800d04f227442d085bb02fa00b4017899b01be49ea13cc9c908fa27340d98011001e00340be802d005e16cc8f6899b04f227c41ba927b13b2174c008800f001a242c08291fc86eb12ec4d989ab0022003c010800d06ea27f45e489a101be47042de85bb0a7218c442291f3179909e6008800d001e266c0be806b088e0e4c1c8811f18c227640f8837513fa229444b848704f245da1bac17d005a0044007800d005e18bc93c8e5706ea037c4d04c61888e31822d9c9c908fa2734008800f001a01bc0be85b30726041408b899b0c2a1aac7438c6113e13a1e2e9817d005a00bc485927a97bf0c1491f490b897603244d9802101be47042de85bb026a14e442285a524de06245e6906f044e2df22d9c9c9139a12ec008800f001a01ac218843b088611142238175013627c4445866d0b6627f45e4897d0c46192448586148b670044007800d245e30ec4be447d83660044007800d00de3dc44d0847d1d4217dc2d9843b138a25f4018904d13f916ce75085f700220034007929102fa01ac1c9811f0bce07c42d98df110ca27841fd8fd310d92786241847f106a231a2d9c17d13c20e4223ecf7102fa11f474385b3020a44ec1c945b388fa46cc008800f001a01bc4e88f71134206cc4e4817d0b6627c4223839117be25f2743c60521992f7e22389c913c219b434b8ec5013609644ee45b3a1ee048c2d680c9136626ac008800f004200344be803113fa44a42d9904f0c0a27643388f1d0bba3c2480188db109216a44648903043e44ca2d9c00d001e004401889fd0c56191443489d90f2a19c47c7447d8022003c00689d102fa266c5ef847d02420e3c0e385b3141227f4743862b2175278644c889d115e1ca43a245b3801e00340088f7113422714008800f001a25f40188e87221e27f223ec011001e00347b889a10b5a03240be89b30042310c1c989c50862111c69f89f112fa314c01889fd22521004436847d242101be0d989c9019205f4008800f001a3dc44d085b300de28048d692151d42214c4f08bdf20c6310c1c989c5088e31ca831c06d001e0034090838f012a070412d84870e7a0caa5efc17d001a0e441ca89e9888a04824f0c011001e003493b9233131e49fc00f406f801e00340088f71134201bc4c584bb0022003c00691e709ea412400f80e101b21e3c5ef406f8976) (ReplayFast.packedGroup 6 0x4a9452c8a6d14ca19c444387b310d24abe3bb883ca2034a7c5a28a5d1b9e17742f088450b52132c44392af04a2440451e52af8f661ce2952c62b14aa191452c86711bd54a7e5a28a5d00d2239c6e788870f6617842ee8dd3108a16a45269101147a1cfc53287b714c2171c25584c31bde2d42880cb4511ce373c44591010b8d392e1cf8e4aa20329244fa809d136201a425584c30e1e1284112821d148223e45228ddf867a213a6e7c0ad015219b433886db14b136561cd815b1b2a28e25a2cb45253e18ac7348a59254e29b25a2d29f14b219c494f8b451472377c37391010e1e4a9452c86e7043e373c4fa809d1362176c2f0871d22ca16a42d382f10fa2314c46892ad837223da94fd29f02912d1644185d30112023452c86a71bbe172c88081230dce27d404e808b011226c4046870b0e1e1ddc1648e9f168a29b46bb91811c2e1e5485f8c530fa6018c5be897716a606e49378ec52557163435b4b4580ce01a443f8623168a106c8364ddf9bbe2932954c61f1d3d4a9e33889f5013a26c470b88691aee42fc62987970f2a1f4c83e8928a54b2904951c0f90b954a86387884706c54a7e45e88c5253b29b48c08a64a537373c64147ab815602a43d5529788764a540ca8b5aa52b0ea41bc5293865220ea948c42916c14a3e3a18c309dd3106c774528b8ef21d4a8accb5122b14a1e1ca9263072549fe00d80fea4f70abc3b9525d86f60ddc0d0925ca4ef0cf41bb9261882e106403b525d85be01da92ac2f30ce241e42d081b90bb6158c687523f8ce2221c2ed856309bd48ce15683f1060e1dba8b1c2e722c548be3a08c02a44321a44368791080a34c28e8d1650bb617843e888450b4e16a48e8490b86aa242a90bc69502de188a90ac5f90b8d4816313861f018617942e451fd8a9e069403b51f38fca1a1c2bd51f1a3da197c75e8c93083a21e28f6c87b10ee107c64951e796c210b443d51db849e1cd26b3c7951acd078646091d70906078403b51d79182472e1938480a367100420391ad886e24bc698457fa0061acc35a857f030e24a28cfc8a5233b1fe48e6517b915630ca8bbc8bb0652210a8bac029004e1c4a8b8c7051fc544ee51c8015002e004c4cd51338b0e18b45e4511f834203f2887caab1a3a2aba87fc76121f7189c74f50f78156029c14488590509371e4518dc6a1ab123486a400d801a46725e2c00d178943a6006919e8443003411050bb801a45ea792c00d1e493f3e0068fce88df00342374ec7801a3b1a84ac00d21fd3f360068fcc99e300346785093801a424a82bc00d20ad418e00690949f8f00347e34f9b801a3e6a5c1c00d1705024600680909edf00347b74f99801a3e62514c00d1451023e006808e807f003401f4f53801a3d4a049c00d0125010600680409f1b00347c64043801a010a77bc00d1ded318e0068c629d7f003475f4ebd801a3af2794c00d1e513ace0068eb29a1300346844cfb801a33ea649c00d192530a60068c28981300346044cf5801a33d25c3c00d170d2ebe0068bae80ef003403b4b61801a2d826e3c0ad0152371a820c1a503320fd2782c5cf1fae03f262ac84b10d23c7424886330c5e3c121b5c00d23b60dac43d9041219a173c0208043109a418c39b898f0eee00f45e5821918aa03ec4d0866913160a2423c828a98ab00340208043109a418c39b898f21d2476c1b5887b134641043bb897b19262d8400f89a518aa1ed436190bb101d0dae00691db208243342e789a30082010c42690630e6e263c01f897b221e06841b5801f16c203f44d28ce31e9e2812831d0e923b6410487b860710a64334831887aa1ef476c87d887b21d241043bb897b221e43dc4fc8605219a418e2e781a120c5443e3d28e8b213543de00689a3109a010402190f7003d43ee00690e920821ddc4268041008620a400f8c550d8627e44d190f78e8a162472c873aa1d3476c82085c7219b153426150bb8b1227e262ac00d23b64104049897b12fa188c30f854318aa149284dc4c30b9d41be2a18524a0c70dac07e504d801a4132820d1db2081413e1689216a08321dc820887ea09b17e47c65041801a11842388f529fa7065c0ba4f8f8f661cea7b8c2cf056137c60068df09e0710940cf887a9d43066c2424e87833e07c2719c55922e937c63d987bd1dee263a5f2c37906fa0f141194bdf801a010401f833b07520e5233ec00d0cf92f2633886b296db12f425a8b6c973b193c4f8c87f1e06173a4f2cbe713bb13644ecc50b0935274611f90810e35273608485dd036204d233ec8bd0cf92726111821d16dd27061d8843b1e9126e60068041007e0cb41978d07130126ce10f833106c505f622380c987620e5a035c0df09e900c63a188628057230c820400d805600341d989b880431bdc3f88702801b00ac00683a9138100463f68896801f011c80d924d0a010036008800f001a27245008021044e00ac0648011001e00341da83b113ee262c81a8981006244a44fe4031887605f4035800d006210545048177038e06fc1cc823b04d60c2c187911f090926ae0e381208367207436f402d8e7e31f2010c00d0022003c01580c9136600841d8898b044a00b41b3835f01b6211c386870f0a6e2732016c0c90022003c006802b0762262c11289c9140206cc1b180db01a200b40068011001e37c2016c0c90022003c006802b0762)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36b608885b29a6b1e54434490ba25234d407085a113ea02744d8890b16da368a485c6e50e16242c3874d358b4227d404e89b1136636742dd86390c6e46da3aec08d0116022444986ff0eba1bf44bd87631a69175e44986fd0dfe25ec2eb8d750ec6213405680ab01160224033808d077a08cc1be83fb1d3e187c3b0876708e221ac41f878b14c9368e3728dac9aeb1bf437f897b109a1b946ba85d706f6086438784ab0b9e372a2ebc7630116022404680c30bad35d635f8a690dee297437e86ff12f602bc3a68763109a1b94045808900ce023489182371aea1e543cb8da3147a096c1cf8a31044a1c3c4e884ab1b9a370425a8a4d0b9e03041ca4dc19362027447589f51b8208f44684dcd88123c841b34dc193ea02744d888eb1a6223444928331053a080a6d1ca5d12f61b9405580a7011a0a1411d8a4909da1c7426a8a511b4304742fa4d758dee297437e86ff12f602bc3b186e513ea02ac053809d011602244d8808d10d21c343858669044e087c2558535147a0a1411d871d091a23246988639149a34d674f8d218b9e030c31148938dca224a3b1c6e50ec61bdc449ca6111a6368a3b1c6bf112629c4690866d015a02ac044808d14ba460453288871116325c3d987c7086229843b1883f107a1b0c35385e70e92349e42683b107251d8e218884d0dca27d404e89b10eee1d8c434886b0e161c341fd818f058e14d41f88fe91489348652486bf14d2224c538812714a21b94046875d0b8e2934688878114c21bdc91c48d58cfe3a7a449ca490116022404688d50d7e224c3bb88650dca019c03487af2202344437f86fd149a25ec69a8cbf8b8e2ece2e78b8981da184a449c75d171229945d988af015a02ac054883f112634844364bb394921d740458089011a34d442b8a4d0b8e173c46a86bf14a221343728613029e03b40a18bb314ba135465f4d1992ea16325c4cb890b8e2934651885781160224046862f10ad2e260458089011a34d446a86bf1492296430586130b9e03b45d98a5d1d6e2e24530485791aa29623aec4a100d2130a35fc6bf07de2134372806910ae29946d08a5d0eba17e46ba8a511492351426a86ff0dfa25ec0608d271a3221643a192869a4f023404580890eba01a41f786bf1aea351437f86fd12f6030c87f4d19815a02ac6e0883c8ebb293452486e50eba234c5e6475d90ae29943ae86bf10a612ec37280ad015637d442b8a6507de1ecc3ee876714e2349c4434cd18eee3ab23aec85714ca1b9405680ab1a321d746684d9b8eee34423aec85714ca02b4055875d1b3534663728a611a3234426d0c85714ca1b9437b873d14c2234c6e64b898dfe1bf44bd48579712215c5368a5d23022fda42bc85717ae29025c4cb8914a21afc37b8db297131afc52485f9149a215c52086e51a221e2c5eb8a6c90af1afc1f786e50156029c033834d1b9e1bdc37f8da114ba08dc2fc8b8914922934385870f1cc21ddc1128a6d147a21dc42b8853051d373e53088d31b6936865288a5d069a1afc372806700d21bfc11b8a49220213546d08dcf14da1e2c3348a3d1d0643da6e7c3ef116e21da6d0c34d0d7e0fbc372808b011202343bb87610e1612ec52686070b9e41b487d4d75a202173a35fc3ef00d21afc52691010b8d1afe35f83ef0dca02346ba8a651166229c45f8a6d14e22964524862f1b9e368452e8dd51a2229443c08a6124731bfc37e897b09da48e26d0ca6d0dee1cf45308d1910d135d63728d751b414a963178d129ccf399c4434dcf8116022404680690cda373c52885ed0bde349c2528e9f0a4a188c37f80c712f535d635f878b1ae948e608e85f0a26f05cc3134d75916e29b235fcd7514ca0fbc91c8a6d10ee1ddc35f8a711cce052489b8a58a4731afc5388d7514ca399c0a48a590f1644de69d8a489aeb216c42f83ef0dca01a43a18a3d149244042e38a4d09761c3c1128d749c3302b405587770f023862880c4a1098534b605580a91a59390e3ae8d389b8f12848664b459b8e3a7a487ca510d12243a47cc487088210ba46ac6831d3d175e3118e9e86730cc489b4127a2020ce42eb85a70b5221244228b4514ba049c4738dcf14922354526888b110e0bcc0dc808b0112023447c91231c86156c3e184fb14ca12ac39f85c9147a033c7254e4393ea02744d88b5311ee2334484821f22061c3c1d084ab1366365606785c886732d1452e88e71b9e0ce452491011116221c17987b3037227d404e808b011226c404692390bb623dc26584cd11f21cec8918251231228f4468839f044a02c4199836291f32d144738dcf2202222c21881051831235608284bb1c8632bc5204339a20204145248b4514ba27d404e89b100d21b9437c8bb311ce130c0578dcf0b8e29342d084bb0bb6212c721870f111613340fc88f911aa0ce2093ca49168a297405680ab00d2049c37286f70df2298447384c31b9e171c4438dbd149a1ecc5328cd1a55e3442093ca49168a297488081051b2a174c04688e71b9e049c52688870f661ccc66884ea824f04144fa80a9014e02744d885a10976176c2db85bb09961334067818d2216055451c81270a0a14c439b823b04a228f44e4826e9c8702a405385a10b76033c06f8e42a53f08ec39b4d958152029c6ca5101a20229345a285a10bba239c6e75101a53e292405680ab220218ac52a86450c9e) (ReplayFast.packedGroup 6 0xfec6d6c21906ed352610282329a831e3c6984d2387de175c032801b0a42187c3ba86271afe3e1a654c28f051a081411b497b811201944bd8019055e05d24bdc08b00ce25ec0b982b096e7128c27649838f3621da4b6c7c5102d1eae062884e8e5b181470141498292230c53488b114e21eac3968a4d01160224046896d14a217dc4c1496d8112022c0468149116229c474f88c314d2049c361896c939b27d404e895292db1eac2eb8e6d0c4523ee401876e90af00640ba450d8bae213a0a4c7ab0a1a29b405680ab01521b7c3368dad0d0629c40a48a65110e222c3d98431107e12143bb8ede8293143453680ad01521eac36f8dad0d0629c43968a4d029219b43028a39111610c452486ab015602744d88d23090e12141cd83fb10d61e443c990f1031a062409d8047076228f23d5c72d1c262932396c7ab12da02b4054808b011202342d0872c8f57273442b8a7112da32a43048a690bfe29442868a6d1492313c5b985ad13ea02740458089136202346a0862b0c72352453283b31b9e34c447d8de5148a10ec3d5912311e61f148b18889102e0bbc70485df09aa13dc52e8f49147a0e7c1384e09824602a40538065020a042c0a980af020127364b68ca90c1229a442b8a710bfe29444e68df5911606e42ee4de5936202745be89f51fd21d44445867b16a5373e5168c0d148229143d5c43b0f5535262868a6d12da32a43048a4910ae29c42ff8a510b5a02b405580a9118a3d04336888b1a3a10c452e84851c923b7a6a0c85714e225b465485ff14a214345368d410cf219ec6a48a65118a02b405580a91ce536fe3d98d5f886222226a4c85714e225b42ff8a5116e6143453689f5015602744d8886910da0b2c1fd90bd1a6223cc3a88a450876496a6a0c50d14da25b465485ff14a2215c5388b7313ea02744d88d4114ca482c434886d110e222c2ee82cb217a1f140dc89289a83215c538850d14da2314691c0ab015221b4691888a9953215c538808b011202340a488c3195229a25b9c50d14da18dc6a088688e5b294439685ff16e535062868a6d0c6e25b43c8853714ca23140a485ff1b8a2942692c63910d912de31b84b70b6d32a6093872d1305273642b8a7112da022c044808d0cf629443968e9f0bfe350242bc8b110ad243e1c98fc3072d215e42b8e6b121d215e2868a6d015a02a431588570dbd25b64e68ca914e247246548a71139a25b42d08a39015a02a42ee81051a4a1b7c3158de49a4b3494654c9cd029225b42e985ad015a02ac0548ca914ca352436f866d110e1ecc420861112da28e43a1873d149228f423e8a5c9a9316b44e6814912da174c1f78610995325b465485ad139a05242e986109953201c4e680ad015602a41f786df0cda382c52e8d37078232a42434d37811a022c0449123110602ac0548dbf076a19047048486999308341fc49cd939a21444b685d30b5a22c45388611024d31361d88ece968b159486049cd918629a24b6ca39139a25b453849cd9162243a4b6c72d0a1a29b405680ab015229244b687770f16299446286df205a20fa4c1cd411d3d25b625d8d11238221ac43487130dd61bb431b82c71a911afe2eb8623109e0cf466446bb867a0df231fc5590aca203a286c8bd0a1914ee290861e8a1b34dc05680a902921b7c3368dcf1bea29a4286839b0d7628e42ff860514a2292452687770152029c6e9810502a6033c8e0450d815a02a469b86df0116022404686bf1a6e21ec6af80ad015234dc36f8b4510f60fec5388dcf0eee19b40a486ab1cea29343028a39149246347c98fc50eee21944fa809d1362234c10f82270e9a1e6c46688d114ca25b4626850d0a760d844248887139a1f145a9453b9306293404e89b1019e036c2e788eb0c7e12ac29d4e75968a29c405680a91a6e1b7c3368dcf0eee292425d8d110e261264469879b14c90136026813a893316842ed85dd13ea02744d886e70932221c44587c50f8606e45a990a1020e422a733c5d71cc5366e6cd8a489c87111c0084df58292180c52685fd14a2182451c8a490976022c044808d17ae34f48914b459a6e022c044808d1689373e69b88769b5b022c044808d1d3d350605680a91a821b6a6d1c5d71c59350633f812714a12dce46a86da8d7f235452845d78bae297437b88d30d7e368c52645d78bae29b47348b7314e21d745e588d316e629c42eb8a6d1cd22294721887696e72dcc2eb8a6d1cd2399c53288bb1a8134561bd80c11d6532b61d08d1501be32b26a2c1d70d692dce3368d450e2a1afc52686e5011a29245e68b731aeb12942764b738bea2dcc4694d458d7e293437289f5013a26c452885a117ce29245e68d110976135468e82c91b8a16ec38c871d0bbe48940c682f123bd350643b87770f36234c5e54b9d9176326252acd4114e1242e43b846110fd224e1d582848d7f01a488086be8ebb1ddc5f746bf8112022c0468e9f0bae29b473485cf0b8e351437f86fd12f603b451c86bf14d20234045808901e6448c1d080c30c4e1d845ce887f065e35b22ebc5d70e5a224c3ae8e7491271c54473475d8bae29543228a5914ba175c396862b254e29c43ae88688ec705cc1fb475d8f1629944578e188baf1d8c0458089011a224c37b86ff0dfa25ec0578d750736175c891875d149a242c5288dad1472037c74f8b91148a372e197840106c1)) (q (ReplayFast.packedGroup 6 0x52452c89f5013a26c424c8a6d1e3a44a4914918911d6294419988d1251a2922528c9b1013a0fbc534808d0116022473391230292296405f8a390742126453691291e3a049c51e922911d6462411289f506c6212c06892368933126447383ef14d2023404580891cce448c0a48883024e31cc5228a3d044a02fc51c83a1082a29441b18ded019e293443f904b0b9d2946046808b0112399c89181491106049c6398a45082a28f4423862124051266046808b0112399c89181491106049c6398a45147a19a43bb849914da39a44e6c41510fd126624c808d011602247339123024e28f4334822517f614dc37380bf1472052452c89f5013a26c478e9129230246244258d3100c60ccc4648977091a4a3438c87d1203a16340eb86770d6d1266046808b0112399c8918127147a19a411283ef14d22fec29b80bf14720e8437389d10292220c639884909220d7c1b183fb0596036c0688dc10c421e045364127811a022c0448e672246052452c89f5013a26c409383d11e3212644e68a5114da432c5eb88f294a30ec438a80ab01522944445888708621ef46e8848694a339a40a48a5901160224032808d0cda19c45288e9f0c46187c0ba811d16e617d24e6ca5d029229641f78a69024e126478c808d011602247339123065e02fc51c83a113ea02ac053809d00ce26c41d88d051ade1cfc10c8237149229941b1928d03e61d440688b548933052452c80ab014e19d464b888714ba1f0c682873f14c9049e046808b0112399c891814914b202744d88a45093229b478e9129024e020c0428c5f119618cc8d6471792aa10da093c3ef14d2023404580891cce448c0a48a59017e28e41d0849914da44a478e825d13ea02744d889cd0e2e1e5403188ef16fa25dc49583b108760d0c0938ecf07f629748b88bd716a6075c33b86b711161634691d0db09f213dc387871d043e090a5ebc7d311120bbc76e49cd94da1e2c38bc86b07f6049a24cc415024f02ac05483b11a5d02fe05f812714a2293473383ef0292296444180ab0152029c03380650766045c0a98c43019e04045248a450032031425d8717046e0e4c2de8d6f051e10c43178a5d0e8a222453688bb1c8d049e526808d0116022473391230292296433885a11ba6314c4438c4f024e06e4179832f1399049e2d0814914b219c4046808b0112399c89189f5013a314c443884b0dce1ba424c9254817f023404580891cce448c1f78a690292296405580a700ce049c2fd8a51149219c47e28d2317ae0e6c1cf8a3d017e34dc0f986ed046e35bc1428a5d047635c205fc0670b52442c86f8d1d017e297408282511ade0e546a8c209046d34de1f78a69011a022c0448e6722462f5c1cf839b0292296409385fb14a219c45248fc5024627d44d888c9119a237c02491191a6e29b462989f5015602a404e843104d235b423f4d37811a022c0448e672246052452c809d136244a47844bd782922964046808b0112399c89181270bf629443388a491f8a348c2d6812307662f5a691c14914b219c44fa809d13622124199833118a6221c62785dd11a20bcc9564bd782922964338808d011602247339123110602ac0548d2317ae28f46398225148a0d7c21d8e069a4702340458089224627d403389b1043208dc1af836303e6062c76a4bd78156029c6b7828514ba08ec94d412787de29a405480a7024e37845284b9d84321c3250cc3bf06764692286c425143239a40338069173a1eb45eb8d510a1925764ae893c97af0cec7b54a199cd221fa310ce691ac10fbe5eb8a4d07de019403486211a4628642e58e831a6e03f4046808b0112448c4418149079a21843a08c731b46291269bca49118229940a48a590b12188403483ef17ae29346918a19078238844308a390e8228f469b8a51242a12ac80d4d378782052452c80ab015202242e981211a6e32d423f4d3788c230f2691cbd7149a17e45288d370782348c0a48a59015602a47904d2397ae29342fc8a511b6618840a48a59011602240468d9b09d635dc3d98d231d3d366e5eb8a4d0bf229440a48a590bae214c39987b31aed34de5eb8a4d0bf229440a48a590c42175c0458089011a34dc4298d771b661ecc74f87331a4613aa69bcbd7149a17e452886211b6634dc05680ab0e7a1f6c420462197ae29341f785d700d229746cd8f130c42006c26187ab0b9d188673a8a510c42052452c80ab01520f04790ccb5090d18863038e75011204840a48883011a1a9c1f7808b00ca01a407e85cf0986127c1da8c4302ea188474f4f1397ae29346cd8e750292220c04680890d4e0fbc045806500d2286478984c3093e4aa2789c5d11d073f5c63480fc9433006c50c4e7587de01940348e9d0bf248548118c690986382600d80fc9b3722dc460929c97af052452c8d9b14ba2f5c5368e091aad39ce78985b697af366c52e88b7202e366c52e88b718660234045808917ae448c44180ab01520ed424484150c8229126cdce7514ca052452c8e7314da22dc6cd83ef14923f0469d4e75811a022c0448e7314da2f5c89188b70dce4a3c51e8a49044a2f32739cd9b2302299446083b5015602a46af84869b371b9c05680ab0f661ef453288c11b3620fa736c60722c139ae3388ef89c9314e429986b89c830eb41bb4e1386764612704c78b14ca1cf47204de58f021ba46a58dcf8e1a) (ReplayFast.packedGroup 6 0x458231ec6e91a961e0474087cf0e1a359c0c782c711b62df44c28b530cee18f28bfc16b07ed45f63e38ab6a2c30724311514783de1b8287fc7e9112943ee1938488a1ef074436f4ebd809a20ec41c83270b2e3af460488808237046c04750df839a0332795c5671e55432e0788aa8a18b460455c50c183a20e4a85cc04d0d8e07b4794883ea14b093467f509984960a2a845c11b02de033282bc5fd0bd9413e2838bb8847308149048238a09734c449282988bc719ec44581b90bc5407626a8d42a02f0964806c3b50721401629084ea9f8715042924fc18c5e328a7cec22515213e5e314861f033205d27cac0710cd53e0e3c58ace9ee3031c0ba4f5b8f162c4a7abce5115bd3c86026801321753c4e85c8b0c96e3168c10f8b708b3b1674314861f0332151c335459d8ace14f42ce4ed59a1a18a430f81990a9619aa741c24d072139d61fc820d04b5399e22b8e669cd31a6c3f988949ccf1fd444b4e47860e1ffa721c04d002a005c00989fc9c671ddc3b68f7c9c4307345db4e198432315a70ac30514b9381e08f85ee94bb013452e4de3809a1a747d4801500263786020803f0731233e1a688ce925b097449646419106190206ac34d01a937463a68f829b831e148d44db3868e3d6a3fec04d032a01da3fdc7fb01321ff24acc0a512b1368e20491b2919f0974467492d910624b24e4c02713912db60138b6c9b3700ec8d04641869a190206ac88301a9360601c90049adf02848a34d6d89423d5a6b0c9db20193576374928a9aa315e47ca4d438dde360269bc0a51c6534be01d917c9a5b1bec7ce4c738dfe49ea638c7ed21692fde1d8920e96c717dc7cb42bf86862d8a100c2bf04010d6617e835896e715bc5b94bed8426413a103c2071ee129c637b917e94db013400a8013002e263a4d5c0c7135529a60268013002e005477b4a6581da0332530c04d18e1297600a905694b32be45a19079161129565f6836294a3105443d4a4d86760ea422383909493033c1bc4a458692213a520c86d0d6a0b2c937857e947b03441b1496da2c625b251cc3c710c127d61b6884e93630d0c228839092f70cec08b83ad072923e600c80fc91cf1ed440748d386763acc68a8019250d1eae00d81748d7f19d464b40bf81f20f0c1bd40ab877a0dda054c607011b0f3c430408b8696213a044c8c11fe101a64558fd680cf128c7b14065840e08ca026c0bf14e201a4452804d14720ecc3d58a6d0f1602fc53880ab015201942208edf08fd019604480bf14e202ac054806700ca10bc223847e81131eac536878b009a28e405f8a710116022404683bf194621ac31583fb1d3e385435f47ab80d202fc53888af14c91d7625d82190a1b16f4093c0cf06fd0276157876e80d3013451c80ab0152049c5368069013a0efc0a4cedf0911027605f8a71011a022c04491231bc629b40268a3902920f2404e8a3c829302ac054806700ca23e4244409d80d202fc5388a31013a21aa093c08d011602242869123029228f4734887710f61ddc1fd81268293013451c83b70291175e1248390829302fc52a4127817e29c46f18225231901a605f8a710f163864532404d8bae29b40268a65017e29c40458089011a22bc70c812700d2448a093c5d714da02fc538804d14ca22bc70c80ab015221ac1fd8d6880d348444358a4507f622bc696404d80d2297437385d714da1e2c38584ab0292296405f8a7101160224046812714d20134651862b0c5e293474f85cf01e61d7434986be8ebb048c0448121192101360a48a59011a022c04491230bae29b40348a5d1e3a1e2c33491290dce1c2c3ae804d0a6a328a04eca4507f634b2026c14914b2175c536806914ba0e8478e91290dce1e2c385809d1362018c4af804d11a61c6424684be809b175c536878b00d22974334814914b20e8478e89b1013a44a4031895f1a62241462b821f0dce1c2c3e087bf009a12fc24682430e391d763c5814914b21b9c04e89b11ace16246b98b7d101e24e43e08310815b006405645d7817e29c473485d70c43229464c45d7817e29c4734875d0c4201a452e86e70e1612ac73481230bae01942e787ab01f9234e0348a5d0292296476e86e71a22203c408858105ca0132310c0bf14e239a43ae806914ba1b9c6ae404d80d229740a48a5901be26cc4fa809d136219a45e582272132429447081d7009901a60348a48815b081475940a786762e2a034c069024e29a2034c14914b202b45328589017e29c403488a5014e203c3d98d38814f02fc53888a50ef225ea034c851015a01a43a580bf14e202ac053806704a2111c1d88c4d050a0cec6a84069815a2994536878b00ce01a43d8814914b2162438a88e7017e29c42eb808d101e20643d982e90e66132c28184fb008e12e4469862114c1234e0a48a59013a26c46db8e81058218d45bd40ad815a02fc6a140ad815602b405f8a710fc6210439f8a3d107e1ddc528870d044a290419d88d294a302fc53886e912f7390c53048d39716234a310c76d0ede128c27585230d2625ec31144998dda07d438643ef888e33fa093cbf7017f023404580891cce448c1f78a69013a26c405f8a390742049c51e82250932211442492030e1e0d7c1b18ded059614dc24883fb01b6018c477862112be24f453684bf0f16011c8628fa08933023404580891cce448c0938a3d044a))) (q (q (ReplayFast.packedGroup 6 0x35ac59853a99652135457153a796162c946238afaa74b2c1c3388b20a7472cc4550920715714e861248216a73f36dc59a539d86ee0df41e180fea7371ba43874a458df629129cccb3b16fe2cd29cbd05315294e565828b7f160537c620f807694e337c43de87b714e2263a9c9c39b07294e4619e906ca71f01dc28c8f98a2ff49848bf538d8ca23a729c5c4d509f5451e4629146a7130ef41bf5387847e1f2c38d533d802a4cf28b9c8c522e54e163c5870ca7070c749c0c443090d4176194873f05192dc65e6905d0b7a2dc42db537f970e109c32a8649141210ec0b8937d890212141d981f0885710ac3d38878a4930cf4924537ba36a3a343134f019e02173a9bcd1b50c4e3a342e753778fbe1f8479053759b8a2bf2979c07725da4bca84cc22d21314dce19b884aa6e317ec951536f84620dfa9b6c8e100914dae0c28d6ea64f03e49235307868e0d141b553059e3a28b418650bb83960d0c1fc8f2f05a20aca7d4ca8b16763de4591488f911e202e34e869b1f522244446880b1bc62134534480b8d3a1a6c85d8259101621341a293550e75202e12c8399101617ac69650bb868e004c12c91b69f53223c34d869d1f5204741a3801308ae4af27d4cd39111e1a4c34e87f91f524c9c4be488fa176223c67450bb8032368485d845708b24ca285dcda1068e227439891b6911f223c44e93071d9a4d542fa488f88ae11644479327265242ec04986f9260a0e3c39d50bba1764c8a9b4c345011d4d9e08b83b3072d4d960278284a6c709341cc536188ae116400b535f8b9a3d7407e535d849a0e5a9adc5cf0286171a982c01709c64c129acc113072d4d5e290876ca6ab139c0215307823e4c1a405c80b073246dc9839353a62e4d3401f480b88b2202a9a8c11f088a0e6299cc4e9088a110c99c534fa62e213a9a6c4e70e754d2e1d892f0a69310ec1f9534784a20ec439f9342a68b047498b53439c4231329a0c2f9107d4cfe0cd81f0a67b004c00b89a8a6771114530833b0752110c7908394a673005499453378fe21fbc79053358fca1f9c7905333924223aa998c7310be94cbe3f188af11354cb6290929aa6570cec1d58ecea653139c274801300854c9e12b86fb002a1fdc7a15325802e004c00a8a04a6474b1c53487230be94c8612c90930be94c7e287857b0a8a12a298ec42303e14936280924d0a094c6e3f9889ca6330cec1d58e82a62f1bec37c803e9d673acc98ac0ff00e208ca989c3a3008e04da988c3a3008e09ba987c2d506554c362b484eaa617181495485caa613096422b8390a60f1fdc3fc8f20a60b3ea42fa530395862bc44e08a94841f083c1048288a6030d0419f89a8a5ff0bdc19552fd8a9e22dc97e84850902067c1e6807705a60fd41f88ee3037e0d2c3248176a5fb153c16c8077033241041f982f506920cac3cd82b2a5f70f2c24084830646067c03b52f98ee21db410a82b0a45b1f3c91652f78766310a8bbc73f22ed4bd675388970fd23c82979c0f506f14bc61288394a5df20d441482e0a5db108c2108076a5d73a7490a81a10a9a01da974c6230c3e05ac973c51900ed330e3a38cc2a5cb107479152e387722182970c3ab067649725b7c45723510f7e1f183df066a0cdc202840316dd4b7e45b8fcea5bb08b41bb52db90f621dc3d290e89fcb1cd47f2873685570aac00a52d98ff2225a96bc8330db94b561fb81c902ed4b4e209841100ed4b4620f92cf883a01da8f6c8a123d947c645c91f09a1f222462f8d0ea59b0a8c1f852918fbe1f84009404d809a4a420f0c04d03c147f602691fca4bb013492e5277809a49da8f3c04d23cd47c602691f0a3db01348f6467d809a19f2006c04d00192f160268bc4a1d301348744221809a088285dc04d21753c960268f249f9f01347e7446f809a11ba763c04d1d8d3f360268fcc99e301346785093809a424a831c04d20c53a460268e909f8f01347e34f9b809a3e6a5c1c04d17053e660268f98802b013400a4013809a004a00bc04d002d3ea60268fa89d7f013475f4f29809a3ca2745c04d1d1534260268d0899f7013467d4c93809a324a614c04d185130260268c0899eb013467a4b87809a2e1a5e0c04d17812ebe0268bae809f01340274bb7809a2eda03bc04d00ed2d860268b60a5970b2c78552c9844e2f2c165835ea58f013452e8013002e00540218738a58b0134328864d00ed4b0e07c819f0b954b0616d8236a57f0edc7fd50f9809a005c87c4e9b809a1a5c34c8e9aa57b225c70a8398a57715342a785cea4c3013493052b985be0b741bf4f6581ea0efc7b252b78ce216843178d771e3a1ad468d88cb111649bc1798d6ea56b18bc74052b38df21bec4c552b1809a2d843b7481b8a2a187a0d9c81b0365444e02680172225388602683950e6e388439a52af8ae618a45ff861f255b06647b84f2f83a23cba954c04d0cae196c03b52a7868e00645ea83af0182288294ec64d0c4d4a6e3b9876d06020ac2945c04d002a004c00b8980a4f71db493d877091ff23fc483527b8dfe495617f82b0a4730134329865521d23c9291bc04d23ce21da912c1a306f1483e02688b71f9900c61e588c1006148262b784a30a4547ce00e851d0565477e0b28622a3931d0439a51b7823a0e628d9c095013213ac8d6c01b024146a63fc889c9ee3071c7b851a189d216548f9516183a2) (ReplayFast.packedGroup 6 0xddaa73c67f0bd953969088ab2a9c70de413f837ca9c30cfc5cf54dfa82e4deca5f85caa9bb15cc74654d99ee25362a6dd41726f6172c34c9400a9b339bca2f40cba8de032aa6bc0fb01e64bb403b93ff011d5346078943717f62b2a065c0cb12165344261807300ea14fca5986271f0e031c00c8d272535535620083e0a9a70e6c1cb54d1a98e032aa67c6ff05561dbaa66c3410199532e37f82a50ee553160b2816f298a01daa64c61f297e189aa63d15b0e921f6c5ec54c5a0b6023aa61c7dd24ad53061c98391007e094c79040cb99ea032a256d37b095a52fe0e59400a973517c3a483ab28e209dc1cb545f909e1c941cc40cba966032ca2f890b098601cca5c54bd8fce0c849f454b98d023a3434294b90e92189c7b894bb97ee52a2a5cc6271ee239bca548dab84b20e62065d4b31b56242c065536387525072065c66d0956456c26184c5277e01cc293929d1f0e3dc40e580cb29721cfca5b869126c652a2a5cc74907321c9471c941ca96f3a4c7f9888b110e1c3c38580270592506c6e88a23159a2c0c5938b1d217e385c7f454b58bee319aa59d15b0986152c30f54b1844a2af2a57c64f19f152b6190883ea9571a5c34c9464a953004c0ba545f8c8a33e26d5c90b2952456c26184c500e6152c94e8dab28bd52a63f1915b0986131444b889d00e601d494e88350d321a5c0ba8e6f0032004c15a8309294f1c9442754a5844a4e6aa51d4a30f7a1edc59354a396521f1c59854a187820de2a4fc6810af5524e8c394930be108d619e8234a93b114c34b8016a9372b8480d8a84a9330a9c3b95497894238b2a4acb030ce22c72a49c6911e415246427834b06923e32485c43b121508d61a48234a91f0054a17548d8d2e1fcc799548b8d2617b28acc33d22b152261f68628a90f00749ec8d5103a2005aa42c6170eda15e440154838b7e33e2a40c0f1251551fe5688e0d157551f642786a30682023a9ecc01b0a424f62a3dc64b00ed51e657c85a1161151d6579947515f551de7068ab91a262adaa3ad29915e151ce0d181a506f951c61d58cd2a8d7344c56653cb86764f2aa27cac315f61904556543b875a334a485c90b287651ac0e88617289e51c45a88579002d51c6485946f8a96130aa16c33b2859516e9768378a87751ac33684471216516c327943aa8db3b5c2f8933522021cea9a0c307268151ae48594558a96456ca2a84c2a8d3094439d546791824342a32ce4328c7005c00a8013134a1e047bf54618dca1cec749545f9b1205d2a2ec60f27b1516e48594598a961322a2bc8b72045369e1938da6a8ab006c9ecd3d90c51513657c8dc516114f660cc81c902e94566930837c9217515c8ac941728b2242c9ec91610862456ca2a8579002e5132a2cc44d22b1515e2289158a8ab1dc41f68626a89b004ca264f479e8e004a8acc44312164584a0b94550036004c2bc9158a8ab4f64485916122b6189c0ba807300e2440494d5451a1a201da8acd15928a2130aa29c32f06c14fbe5a08b3f27de2caaa28c07524f5513e1838fad24f5513660f89a8a897004c2b89136a7eb2e449fa861e9b534bb41a08da8978b0cec1d48bc506ed1d3e94c8acb065e10043a79210a89321b43178af31e222bd275bcb3716862ba459e8b2f1d6e2c92a23c80114d15106a208ad2a15f42bc55f54278bde509c2f6544595a22d043208abaa8872b4c5a194418c822af2a1fcac50c822aba011c023136d50f60788ad4a87319b4a1c490b92164f649bd817327ea187c1f2887f08a250f29face8d093e024a485c90b27e950f6336943b886250e6255942aa86f3e7455454358bee50a28bed17d156950ce71b8b2ea85b0ea451053f5a7ea10c4255942d282d50c64608be8a85f1a4400b80131f1950b6336942b91164efaa14c5ef0bda3c84a13c11d09c6010aa12c5f928470ee442f5421893a13aaa0fc0c7024150760788acd15a62a4455492078f02481aa0dcb350f8e2cb29fad37b0392505c34b8457002e004c9fa54198a8a1662a0bd15b0c3d505611a82e0a827189c0b994119f1a3dbaa07c7011c5950364d28b7f003d502e19d8ce4a8132bec59b8ae916862cf43748e5ea80f3f4c43f5405966e2dfc59e540384320a12a00c0c327bd4fde7be886aa7df460459c53d9a7ee4f648b093eea7ff08bc17053fd907e151426153f7a7b245849fb8014a7f7179427553f98c061a9a9f8cf7d27e14fde9fb86ff27d54fde04a801d00324dec9fac17500e6130a9f9c45308aa00529f8cb350ef22cea9f7c44d00294fb64458889275e1ef49d853eb860e0bfc3b753e9918a20fa9f3c45908ae00529f2d3db01e22b5456593e3a3022b3a9f0c345279603ec1178076a7bf06540ba53d5a7aa2ae29eec573107d4f6e0788ad2a7b3025c21d801d0032130c039817523694f5e5858b2f1ae22ba2647c32f191d4f5655a8aaf156e3d3c55553d38dde1c6a9e8caf50b422c129e7c5a116054f36604887ea7974bb49e4c3a906ed4f1e56285a115854f165a18b351ad62cb29e1ce930e1e374455b8225153d4f061df91a4a77f3e145a15107a20e2cca9dec37706fa0eb407f53ad95ce4eb459d53bba76e24547c253b9878a0dda9dbcb3d16522cc458293a91a854ed65a18b090ce22c8a9d9d18127632c6c3388b00a75f2cf45828671163d4eb65848b351e9e2cb29d5cb3d1652)) (q (ReplayFast.packedGroup 6 0x213430e8e78ab0350ac29f942b0c3a0d0c1fc82a7082601daa06d4b30cda35e4065890b1dd6130c03980750a7e44dc31d8041007e0244049940d289721341cc540dab024e3c6dd933c9dd70d2477548fba856187477892750cda0f9c1fc82a7055a01dc0d088fb281a512a47dc98f003e382c4d443e786960f9c04888faab3718745cc542b8c4e0fac3b94ef186923bc2a06c1cf01994eee34c834b02e648f4a254d799af227340654d7981964eec81e863b0cda5294acf8d79069207cc48584ab281a0fc415480150d221a049df942b2b22569c83ece931fe6221c385870f1ba20bcc3cb8867004e288c5818ae120fa2c72a06d40d2b36130c2a2959f01964eec81e86270c7619b4a528d7903e6242c25583fb07d60ca4ad195a50d2200541238dbb06115696ad195a52b22569e4358ff30f021e5c5118b2713be2c0c5708b1d1d8a3f1468e8f0901762322ad2cdbb27d1568e59b8dd116854eee0658d790692242c9dd959c842f09241c8827f042d5686a518886a9ef0924a7b559f9af2032c485952102e25034acd915b16ba00543f582a9048e0c7c184559ba94a1d22a56c7eb115e52b2a06d4a50e8935e6a5280cb27ea19b481e9137131e2694acd80cb27ea40f489b940d012212ac6bc94aaa81b4fd481e91372819567630f86230a7e05ac03b559b9dda26a2a69c03f0082534aaccc17107f1531e39f94c6a9db3cd448594ed0fda3b9427554a5a94a032cacbc6f71c595296065959722b6326c39f9137148a12aca52559781964dec0b98a45281956562ba85790e755036255940cab27107443f54a59342262ca5289a4a96352c455254478122024c0479446ab1f2cec3db8b42ab1323147a05585aad22bd2a9cd58f003d517e03b93bb88224b32778c2af07f1326e065890b067a131464d854b0b8a4b149308ef122b1326e26280cb067a242c64d945f2776170c2fc885310b2456c26194b306f6213c89b863b00ea082c11989a30122024c5028f6f0e8229b444b94b989aa1ecc64353bb898a172c07980cb19360cf4485915b29664eec3489538a777326c26292a31216172c8ad80f32775517e2628c9b2363180c8d853bba77630f264dc0cb098a0cf448584ab1936170c8ad913728be562401f94b8a8c70cf420793c0a8bf1d24a2f8e9328c6536610c870ea8c751c43a4545f867a31cc4c786e70e1e0864a6c4c9b8196326c26284ab0b9603cca2f915b0c76561439f94c71c5a1bec0489462ab0b242ca2f932b0e95518e4fe809328c5517e06584c50956242c64d92a30b9603ec079945f2b0a14fc94e8ee30e921d142078c58ab0b0cf4930807707e20a8c1539584a8bf13142e580f32546032c19e890b2b26456caa493bb28bd564e2e580f325461d148ad8749009e52cc31d86812b2602441d59550ab270cf411680150552091c18f83f106de0a12ac8cb43165a2c2459a901d15cd563e7a789a4ab1b18bc579558b84321c4aac4c33d173d561e0488093011e53eaac2c9a51ba227f2ac1cbd7125154e661e83af2a725302ac0c7dd271d55fe3b68d0d1005032e06584c522b6130c2a5957b10b2456c039854b2ace242c1c98f7125394eeea9c81209ee702647b953b3a77e4eb49db93b3277555f61588770aaf753242e555798122024c047806eaaef09641c85575a9924dec7469573812e5002707cd0d24ea383aab8c609236155be19d83af19a6213c1058a20aadb0d141a3801eaad7541c5785513aa262c22ab4cb3b0c5e2c7aa83d5071659559e313863b1cdd46ae45491aaa0fb41f42bf556587621202ab1cb2d161255865738cbd1669557e1d98f9f19d155765968b0916762c8c71d8ae6aab7044c7905307a60e213aaaccd810e3905061c881410731555e3e38cbaaaab18149515553966a2c0c58e8c4715e5554652e8f21072d553e2ba84ecaa9b2b2caa5d2111569552633f861eaa8f1dec4085545a5da02aaaa1cacf0c822ae2aa0cacd0c822adaa9fc0c7007d54f65698ac90c5e2b0aa9cc1cf2a714e969d28b40aa77071c2fa5539838e189284bd09715f554de3428623298a06fc41088230dbd54d60c98e6eaa6727841418484aa6303dc2e552758a3e49d2a97c2a106320b82939c51f24e554b65648671158954ae19d80aaaa530b5c2175527832e39baa7ac09729ea1a5431155258a3e1a0430f55239c2a0e5aa90c6230c4e1a5c746551f836a0582a8ec817058a203aa8dc3e107ba0bac14d4beb97d626fa7a9c3b11ea523d60cb88f4aa3322342425517963a2de458d4ea183423a82a8acfd114ad544e57f862f15d55446240848507923b8a999d3330451543e2dd818d0b6d54365348d2d1ded542e28c93ccaa13030401f55078c5e2c6aa6cc3bd06f534363b683010ee5032ea6c80cb1a1a1d12037c0131c8629b400a806f267954163b8950381320ac2a80c7f51f5953fe1268308a9f7004ca7d54fda99e0242a7dce4314da005473b801ea9f31ef46bb54f78456085aa7ac09510065312a79c095100553c65678e0d157153be0b7808ea6d30d1c9b44d0d9e6a1bdc686915b098652cc3b6929d00e61fc40e594a8a9db3bbc37b8f3500221a644468c710ede0bf45344d0d8dee3cd467c84c71a1a01d43b9863b05564a6aa0fc24d07220e641db941ea9d71fe4127873aa9b3032c485946f282e4dec0e584c30e8a01cca6c54e98462) (q (ReplayFast.packedGroup 6 0x3dbe9df866d2b412e9610a854b09922e9434b94210d3208542a58f6f098644049fa80169edf0e0c5d282150b7e09ec3a383b91a8d2e9613d8ba51ac722dc6784ba5842a152c2648d63042a0e0c13d85c5258a2e947b7874120b2525cab7943ea0b3358c10a92c5174a09ec250890b16ea49cc16882cd0d4e07147d5c48510aa11fa7b7cd63042a4b141c1862b1eea3dbc74993ad1d02262a5d2c2150c32242c5d24f6f842a185c5a88771054e032a6b1c2150a9619142644ba5819633e48ca834b1edd0e0e13d82150a96242c2619101099216fc2e28d63174a3eac42783831182217a6b1c8a7281d2e9610a827b0a961324322864f0b8a1d0c880873d09562e94716956f01e2501c9ed4ba5842a152c2648645258a4404261861712162d445ba92731eda209416890590d4d131e24292190901107620e8ba4871b06bc2bf427b842a152c26484c7042a18ac255864f295e520c10a8645258a19442df827b094212742a5890b1ac6522c34a95870636398c25585f1022e213c1c1838d009e3e7ca3694d1050a0b6ca064d63898e085432794830c8a19442a5890b0956358c34b94ab283252b26b1cd630e7e507497689e114323e7aa57d3f110d24e62a41c90b042a504630c92c50686465283ed3bf2b2241f443644c7842a152c264827b042a185c2508d0d24e6005c34c81c529fe2dd448592c50c9e0b4416684c711f7231c24244c784f6085430b84a11a1a49cc00b8b75258a0b3416881c512163db4242427b842a242c065827b295e152c263861929064b143228cf9232a0d2c25588fa99f30d2415183f891f70244a55941084f7085448580cb068618641fc82a7258a33e210ac2150036127c25088fb04f6187a9fecc3d287d405e30192d691f721fc313863b109e0fa47e9427b842a127c250841f04f6006c48588fb202e54847c380730d261a6434b84c929b6181c4298859277b3da4a918896a02f23ec9fe8215093e128420f827b12164ef4a8c84c900e6559ca7d90170e8d53b69f894ed16754ef633694ff2a32561c9de87412b4250229dec01d003612ac9cc93f1099250fc0398075067608cc76f93bcab0f1a4434a8016aa33127c00d9518aa8b08c4aa2543fa87a03c4a1f95412a8635ec56455818d2a524e2fc9492aa6715e440055198c4e537c7c3885310b223d2a7fc6810d0a005aa7dc3b91d0553b659a8ae720222c8aa5bd58d1639529619e840f078250aaa1cd4391efe2adaa1ccf7f20922a7aa15c3f105ea1202a09c32109094ff610a849f11f609ec00d890b27f9503e34b8699112e1fac00b53fd91824ff42648f5180e63d42a03cdd115994ff6abd88590c4e23d47c3427b842a127c13d861ea5af4b5c36d427b842a127c00d88fb04f6189c31d9406a7f32bdc2d08b069ac712ac9df866d287252dcac8907d10da14e4435427b91f60854250849f1216107c6b193f9093e18ec34b8017003a006c3138f8700e20ad40c98fd30e9609ec18e9518a7f3358c34186972832085424f863b295a005a9b1c31f29fd358e10a849f0c4e23ec250841f299218ec485936300363e1c0c980711fa619b400e84ab27fa08cca028d6327f14ff69fe88c72a654ff63408017063a4ff29b1c90b042a23ec24f863b0942107c313801b1fa63e1c0c9941313c32784a07873f26c5504e4628681090a0c8400b540f8e92503619493fd876211fa9fcd5431b7a550213dc31d08fe09ec18453f58ff2452a9ddcaad044a2a52967c87f09824b3a968cbf50485375e6eb8ae0a59b53ac3a54f8184b20c226f0c7d5132e3c226ebcaf3164e37545814c9b90ce16f247dd497042913162b58579107d107e31d92751a1a005a10ad4b3042a107c47d80cb121640f489b862707d2131443b889f10a6215445a884f1bae50424c5cb27166e2b8458194a3197513160658215083e40f431383e90c7623ec4c58b9f19361a5c00a884f041608446bc84c50e8e01a418e83cb26c935e64538ea69937032c47d8215083e40f431383e913162e7c33684ab19365684ad14c9b883e242c0658c9b11f608544c5903d0c4e0fa40b5863b226e13144608d790af24ff42368e2d1baf08441c84d7991823f5c07e85cb1d3a4fe24c5c98b1bad085620f88fb0196242c43f821527ea56741a492cc842b35e410a8dd7a07a44dc25589a513fa007c3bd8f809af3262c10ac34907e20854716498b8e7a503a20fd4171af223ec065890b2b02262c20f841d10ee01dc44f8853116a14fca09498b9216032cac0898b1af212ac6eb94ed2b0d375e48580cb2b02456c89b942b0dee55e26bcc0cb121621fc6bc92e91aff0a9c5b54d799216032c7758d792776010401f959b0c4e512c6bf4d799af2242c0658eeb22b644dc31395790dee35fe6bf87729af3242c0658eeb131723ec065915b226e1d0c4c5873d131e12ac64d8dd7134123ee6bc94a50196242c25594b32b023784a0688fb1cf244dc313863b0122024c1f587711006223443b94fa91f712aca15853f25a2560447d9587a776561aa06d4a51bc2242c0658d7929665604255940d1cf221fc89b9586a81b52946f0890b019635e4a599581095649d4a0691372afe1db444688812b0d50366bc94a51bc2242c06594b32b0212ac30e887f07e60d2cac34de1a81a242c0658d7929663784ac0cc730c3a3bc26f0d581109a39e489b8de09cf3) (ReplayFast.packedGroup 6 0x1242998504ac57376caf5c2e10ec608641158bcd13450a0e0658283180f165caf54283980e09f41419276ac53105c1929628980f0cf4930962900ee51b40b5853b17220fdc157803f0082301ab14c2a704620b8278dc33d24c23c6aa44cb87064e4dfa9abc3432912588c9ab87df0fc243e4b13c171232a56029abcb8313ee1bf49ab5489889e113487c851f0fbe52243b8562582e60d2ca418c3b07f21a54156801297071bfc1a48b82ac470d2ca414d9980c62df44bb8d98ac431f4426d87189b332d4c2c68d98ac3f31cc0b989f6ac3b57dc6af8a671456279c3d987d316a62df40bd80770cd6416c5c889f6ac374b149745619a5a610ecb075617a95e01dab0ad26b1551584e78e8928ac2318ac962886d054e0fec659560f868657b29efc6230a7656e42e794c527bd58360099112ac17155c38c56098d6a1acc93788f312e6163425e85330e1537c6af692e51be1581e874887eac0b325c7f4888aac0744d47f4560192e61632affcac9080a3fa2afec0c306f957ee56495f99fd2448631c9120a8a33ca4a2855f7a4c20cf4af6c3f307e205acaf65081a102222417382ef04d557d63ce80cb2bd5285637e8a14abe708fc3e98edcabe314e438555efa5da0cec21d929707e257b61538076abd71e7428c95e98c8e1542913c795244e470aaf3c03b00721c72af2c6e72bae2f5c64a8885037a3b7438c80390ac257745ee55e38a321542af0c53710d134962048d249a6b18cc69a55df80c62df44bb8b530b1a49bc35b4def895637bc1c14065859e0192a0ccd570c5e385c8979418abbb19ec5a98b7d2bb718e4aecd0bd10d9575e25e87950e15575646d894d110e222c3e68fe90815574e2ae848eaba336946e88e811a96350c5eb9299058e14d40c79182ab9f15842ea849709b9573619d83a91bc9572e6a185611ad637046a79299037a0bbc8c180871fda1c5aae4c95f097d4aae4bb92aaa9173a04a458bb8ab8f17dc2e355c5a4224f52ae1c8c50752165c41b859525da4cec24055c1a6760e4aadfc3a3150956f62cb8076ab772b2c3e38accab7303cc2e755b796622c747fa880eab6b18e431b8d30ab67043c01f55b18de21c6272dc40124221ddc72d5125ab024b1489255af808e2a32ad6c08f01220ea4aa854af81f652baad3c1690c45569646e89772b49396e1ed88890522396a0ddc1bb2b4d56ae200832f07b556a61cf83a314e9569e0d88138ab4b1404281852f0b1d568e32295549e373c6c1fb559f8752316aaced4a31111566e20882d307e15636969934986864d22ac0d2c50c45548e573951995ae18bc56e4f959f2a2d72a7fc69721fd53ee57384d51611536e2c9883ea92b222c9d8929929291d8e1a58762a9a30d0c1fb54c78a4212a43b685772afd52be96285cea92f188c30f816b0a2a01daa45c62b0a0e187aa41c173172246541f98629258a51b40d285410cd52dae21d8b6aa5e70efc97950f9802643e271ac5a11c6951eea3692e88e071f84381546d8c8e51eaa33c5ff228d51965b985f48b67005c79085b2a87f147c3ef876c871b18ac962886d0d6a0ae41c65413887a504aa0ec6450b8d5066965886c9483222c44382f32a2a288c4ef8b3515c22bcc58e862f1482355a9fec5c70b9e03e430952738fa623ca8ecd19525893eae47989370625080e10d8331047a080a7cac51b0125278628d8016921701d47ca449f98ba0fdc17f82b285a317fc13dc1ef25ad08566278d60819708542a58383019609ec264865122b6242c31492731ee20b4444c889d10aa4762168c383019608542a584c90ca2456c13d862924e63dc4261801b02ea06fc76b91870c8a4b14485849f16ea0b441668faa893f1cf43a093fc819708542a580cb0c9e1322065c90b070609ec24f8eef113a537439487f724da46a44f080cb002e18a40e3817d0e952786255862902e2519247dc01702e218a224fc215093e193ca2c449f870609ec10a854b121649cc065801b093e18a40cc817500ee06fc4f08b75298e0b4416684c90c8a23ea4f0c54b093e18a40cc801b02ea06fc31584ab09921914a57873f283a4bb44f05273842a152c939540fa7e221a21f3caf11b8a2c021c1c3e70705501e577858915ad4fd64588ce8a38f471c58153b38da212128e3cdc515e533e62ca949e87cf09ec4858cf9238e0f9a939d1011c590f9e67c827b042a152c76b918724e6193c32884ab07ce032c00d849f094218a40ba80972afe3a4c9d68e23276d0f9e67c827b042a152c76b91870c8a49cc327890b09564ecc96283e7054e2dd2939ccf904f608542a584c3003644048ad8645258a194431492731c5a05d404b809528322014a33527399f2456c13d8629042a152c88084c3258a242c5a88b751a1a1f7c41282d1002e06fc7d54cf999f21d1290cd2d307e133e64858cf904f649b27b7c6ef0e3933e67b7874487cf193c96283e7109a1bfc8ca81732af10f9ea4c82a70c36147c67c919507ce0fd27b7c2150b7e09ec2a58f6f1dae17b283ec67116053dbe10a864f0c8a4b1413d862b121612ac7b7849f094218a43a49219277e56444348781163a2c0c338907d18a548661938b751eda0b44a884f6fa8de08525d2c32725a60b8213dc27b0707516410a427b842a193c13d8ba50d260e0c30b854b09563b5c88095811a1a3dbc33693bf1b76452a82cd2d307e9))))) (q (q (q (ReplayFast.packedGroup 6 0x560430f85190ffa173a13fc0d7042e4cb4336874904ba09fc4cd92050c5654f4a7190df0dfe447c0d489230cea44d4317863315e2283c52589cb155a2f5c4798e5ba25234c2491cb1b15de295c491832f2252579472d520590da21a4165963693374cb4065866d180e51b403b95a702f61aac336920523be19b450089a113464a4425d840105a232b44cd520595862aa44e18a0714862b2c4c09129244e2f5c88f8d312bca06a462f88f284ff085c06b866d0e92481413f94d729c7188c30f816925cd535e1a69473265a19b412e89230cea19dca6b90df223e188c30f81c9037e14649768c58a9af0974996834d124644d4436886907f60b2c3ca95372bba477e8ef911f8dfe50fc4fcd11f0029248e58d8add13ae2bbc52b8a1b13f21b9c91384bb03e634445e687970452418449194c5aa1e23baa39cac1158654f45658ead298a21b213fc74901ae085c996866d0c56535c436834107f6538c28c8077034609fca3954e3868218a406194e284ff09fc1bc41278432049a996c01d0dfa4cb2a6bc0d70c5621b43a4834d042e481443494c5080a1e5416583fb29ae19d433b9537045a0cfca3995dd867e08b49ce5537931e00cc4bc89572b05535e56e89d715de295c50d89f9097634c40f990270b6d53163ca8ac11586270c5219369897616f4974c18b2595481633680cb180e481403b52919402263c01989a312f2255c50284bb0dce489c5eb86790e1e470c16495dca40b51b431181970326394a88fc7e1299d394e4628c1090430c94038823125d218ac6ed83bd118a3044b17837f252203fa10bc0710196035c33687491ca652ec4108b2d276a2b4c3738dff223e2af4197821713fa04741a385ef0bea2dcc27687df240a17040668ad302be186c7b887711f320a441f184311a4d085e37f82a520b650fc3d987e11112390c2189369042d447e11886a313fa03cca384dff8dfa14842548dff1f31208633680d71ca6032c3a495370c46535c25880c30b9d12c6311853b064a01c403a80cb02ea12c4a6281c9037e58c441084870792447c2e754d78c3e147c311853b064a01c403a93df0fc21da42e794d7295154de33680d71ca652ec15c87490c5654dcb1bc86d10d21e54b1a86750cee32947068405156a28fc4df8a032b0532964e18ca4ac6b2b247068ab2994b2aa45038a43194a2b2aa9bc2310c56376ca9554bb80ea1914607853b2a6e500484d4e5381ae19b472994baac67188c30f94f79ee25192a5dc749121614ec03894bb0962188c7b8816f17ee3d1aa5dc6ff054a416ca1f87e1002a4da4a7b4e539ca6035c3a480710cda58cc31195251ee205bca5d56338cda14ec03888c509621bfc82d943f10461f8436f81e7002912c604784b0ac6308ac15282e0a5d308c4192807100ea0ef446292ed2bfa58bca97837f1e8e03fa729c2b901ae1d343a4825d100e18ac9748e532c5b27ac5178b2d15ce2be455e86e709762f342db821f0b4a168c46890271ce6264446f85bd0f32037cb16562b80921412729c62b064a19b443688c507f6394c37e852127b250fc686848503ce005a729c62b064a394c0f386d125224fa4b1587df0fc20052729c3250c56231443683fb1ca54a460f386d125224fa2b17c3c903de1222b15c9811c1a2682af5c6fd0a422842974c74904ba035c15c86ab069a06dc11883251bb64ba417086fd054250fcafe8016836f27ac5178a6b165a2b9c57c8ad30dce12ec5e68dc50b6e212483081f503ee3b7444285650fa60f8c0db8bdca5d308c4192866d1bb60b8415282a125d257ac314851f002657f646281e7182157ae1a095fca5d300f4020889281af19b406b87770f3e586ca41877710d218ac9745483965a2b9c7568af8a3f7067436f46bb8a3231ca06bc66d0e061d2406b86bb2c360a9c8fd8b2d290618ac5c886230c3e263c0b8851f2c5d520e03a886d07f62e943b1822b131d47ee336961b054e58c4336961b2c520a9c15c870323f610443b151fb93f22684019895712f227f433a8677244e329678e95828d7719b43818645181e2e44974816b0c8a58a419282a70196301c4628411174a09fc24481ef01fa426a06bd62b01ae2b7c5788b2d2a0e12ec43685b70b7a0fec067903104320d7435d8ab481af1d24336962b23f6329406b92e8a1bf280431789f881af1b9caf38c950cda1c0caf582af055a437c33585190c5205cc4d08a0113f2268c4bc89fd0cea19dc5e68bd72252087c06b50df834605ac314851f16e6437c4d08a0113f227f4047803f256e17d499250df8696520c86f8012abd71b9caf3866d0e0657ac335851918e61dc43ef87e10c5205cc0b889a1140227e44fe85b3256e4c92af5c16b034a5342652c7490cda58ac8fd8703194a4ba2381c6fd0a4250fc38188fa994b1d2419486e70e9219b4b1591fb077a2e0420795eb055e58cc28c8ca5134600f40209403a8062f32b19c40f067a489403b55eb867a45fc1f885190862335c3b8517f867a45fc03b51fb92160c94b14853b2bd62b7c5788b2d2a0e2ad425d85b710da47ec2de55eb854e01d437395eaac5719b43a4963328f62bc456f8b2d09760a9c1928b752c562e44b18898eac570a9c5ba862b0b6e2114b155633819619b43a4947b0dce301c153832516ea57aab18c6ff04564e861a493a0ac5f1bfc3818014abd74b4caf58b80ac5b) (ReplayFast.packedGroup 6 0x44a4568840109761b9c43686370e1e299c4f3874d14560602123c0d701fa2b4457b8b3f15ca2cac5338a2b13ce19b44108b2104fe035c4f38a2b14ce2cac5728b3f15ee03f45688821164219b4141932d048d208637395d71d5a1e5c3d74247819651b4123428381ae03f459f866d00e20a0c9d2890b2c650a0e3a4866d104103f606b8af7167e2b945958a671456279c33680fd15762dc4590828304ff20a4415879f04fe3ca2141c28328f52dc637395d70c5e1b9c894892189762dc2141c7030e920c942088282912716f42db80e11ab103f606b8af715ca2cac668874901ae2b9457b8b3f16561b9caeb8ead0f2e03f240dc79f2c511ebe33a8677226a580c698927311110a0e15387632c6227da123cc0700ee477cad389f6830312ec3738d25043e34c4813896910960ccc46484cf232e126a07ec66d0e060a0c59086750cee587428c961f0c51035e06b8e930e92097407e8a2f14d62cb459a8ae7283635ac6a1929905de158469784cf037a23dc4a08bf50a5a07ec12140fd8302035c3a48e930cda37bc123877710d218ac07e87af0e9f150c30f40fd8eee21ac38682190e9e18f407e8ab708022b323a7c07525c1091e6f782470e9e206c44987812a9a1e048ba8d4b0f8e574494c875507a6290a449cacd22560ca463b481ba58a52bc03b863d159a44ac19495b90cda224c116881b13491d3e6f7824705720c944908c770f0236946a5821907f60b84148875522fa22143a74c7794be288c4ef8b2715c22b3455b922717ae31dc706862b065e100491389df14be16b4355925121e220cc822818307360e841ee8a8508623eda490c2b9046218f4449ca5f1446277c5938acd244e2f5c44989210cea19dc89a892891272b8459395a30c8a013c2e385f716061354641823b1125091e336863d14be288c4ef8b2715c2489c5eb8c9b258a56045c8861f292e05ac0b889a500ee14f42888015063e091c9028ab7225231dc928c66d118a4fa436c87b30bee32ec5815205845a173c07c804f1125326e31e899b01f918f62d6866d0f02522c8ba87c70f9a296c50f863d15bd03f615c8a5f1446277c5938ae1156e489c5eb80fd18ef248433a86772c2503f655b89df1446297c1928071057219b412e864517221044462962f01fa2a142e483a10bee2c0c33c867b09aa23dc4798c8317ea34c420492510485266e20b850d846254aa0c0c0d71d261d24286818118ee27ac5178a6b165a2cd45738af915a6520c6b58d4325322f3425d8d4f0f0a266a63bce9304ba201caf28c9b1d265794aeb834d240a51cc49086750cee44d495a8d5718ee297c5118b270f2e560a902c34d2bca3a4c12e86ab240a36946a58e81058e4e72902c6ab2bca3a4c5708bcd1a22086416496388303035c749874904ba201c0c089eb145e29ac5968b3515ce2be4a418d6b1a864a645e684bb1a9e1e14b1b4181abca060464dd291240a18bc5708ab71a2244a4a714181abca575c1e8834d0302248495a862f1aae31dc52f8ae110da12ec9748c9a92432c6c58e89d714ae57420c0c34d07a2060431c8921240b1e048ba8d11148e574456f4921abae19b4a368b9114be277c5708bcd1a220b244758921045207cca4b89a48a1b3a4c40382b9240a14344f58a2f14d62cb459a8ae715f22b4c5e684bb1a9e35ac6a1929913370bbc0fa856123065774134450d85723a4ca6b850d2a6e2c6c58e8aef14ae4da2286c2b9069a08c4a3996390a1a44d4317899aa9af0ae4749825d100e1aacb1d94d72522538c3869175242221ac1ab8acd1586281c52195cb159558ee35582b9046258e61a68e9304ba14349ce95e595e22bcc52589cb2ba14e769ce91751a22291c56f95d115c14e7631c95d70f02219c52f89df164e2b845668d3111d657945eb8bcd124a248481d8229066a0f6a286ce811bb62b8457983bd09761432902c2b91d2619b490286ab12164e74a9b89eb145e29ac5968b3515ce2be46b58d432532353c5e684bb2c6f0bbc0fa91831a5e5776848950eaa6f4a4431786351337272c4cd539d972201c419e841704624e72902d205145e29ac5968b352b22174c6b58d4325320bbc2b081bd17b9481615c8e9304ba481494894d729c621ac38691750e16063c1a98535109616bc52590f0a9c71e043ca886714be277c5708af3097618e46568b7d11c225d4024924ca9af2ad455b8aad147e4da6af29298a5233a044368ae115e62adc5e684bb06ba16f2902c3d100e219b419e8417046206043158b912739085e049852483030d34740886910da297c4ef8ae115e61e549b440d7842e1e74794879f105620a43bb80d70cda1d2412e8181258a560430f90d9832a41868ad85ce830305ec33684c904fe0604a418869242254f20c0d175030251cc43588690806548c4cd8b1b1d5a2bba4cdc6750cee18bc3198af1141e292cac1427fa8da1b7c0c98622842f085c06580d70e9a19b43a4825d100e248c13f89eb145e2cb45738af915a61b9c5e69483059206041a681b7865e087cb16884b204e14e44c6879883032be45738b2d0dce2f34a4182c909762b4c5358a2f13d61d3440381b7164619d433b81811f76543c80c41819092169483081f503ee3b7444287d307c60f6c476818121b106de57c8ae7165a1b9c5e682c914d627ac3a688070d56301c0db80770a7205ec80c4923a58a)) (q (ReplayFast.packedGroup 6 0xe3474988871116325c3d987c70fa610c452f8a2313be2b8458e85831e1223cc0d4926f0d6e0d0c1d88db30afa33fc097823b049a01046418a5d13c2561c5c645838f2e1c3424dc2c710d50e0e1c68e930706126c56f8b2715e2156e3c08d1089373a4c443888b192e1ecc3e3843114be288c4ef8ae115e603f45208d11156e55243bb83290f5e14f49f443838c560e341c18e81164d0e36a0d8886870718ac749888711161f1c21892911482091ca3641b78dce325c09640ab81560e0c56881b701ae2cfc5908ae516561b9c64b8a671456279c096c12d111504be1a285d6825b359c5b840ab8706126c055874d01ae1d24443888b05e606dc0969515071a04bc50f89db165a2b2c5808b1b1e3244d489590031ac240e42b1911918da04a42f0412faa2a222c21886e71bde4ff40978c970dce579c64a888b244e301c5b88aa9158a44a476281b919490e36a8a888711160bcc1c6888711160bcc21886e7192a579c64b8821025f2c2426a8ec51906041411d80c8825b06dc1c180d7110e222c17984310f66126c05587492a2a0ca44198583143e276c5968acb16363c6489a912b0762400c6b090390ab6158c636913109f6074c097812d095611fc4c983fb28a62ad22c1d515111610c444387b30e9a1b9c64a95e7192e37bc4c98c77157a2b4c591832f0762425454583a11a7e4b247f484b90b06493c3854c77992e1b9caf38c952a2a221c44582f3086209749138c0716e22aa48948f09194a241493786b70762425453b83a11a45301e5648c9b1565264e9b885cf01f65324794851927be4bb47cf8c5890675454443888b05e64b143cf80cb10660e3650f89db165a0e3458d4833a58a1e7c44387b320b6194444582f308621b9c64a95e7192e37fc41089fd076236ca410d2c5057218aca8a9227071a57fc43641b781ae222c44387b30e9210c40db450b8c8a55248ad88208707142c05580d70e920e0c59686e71bde0f9c443888b0f6610c45c189fd02e60d2cb129195258a20ca1f3c5211bfe05ac32886268707142c05580d70e92221c44587b30862264c1c183e690670ca441985c70c260f24969847f029a173a1f3c88b0862221c3d9899306520f9c419c79d0a324a742a8877107d620cca884993a58a1e7cb08450b8156035c285874890431914ae3450b8c8a0e0c31e888711161ecc218850b0b8d206e052809f149e135428143838706456c8cd8f288937035c3a48ae70936206c5558ac115be291c50589c70e9a325c64d481b95822b7c5238a0b138e44ac64b888b0862208456e91352c0618cc897449b8e922b9c56f80ab01ae201c24d8aab10362b7491391291e3a271c5238add1416325c44387d32bbd206e31e96188dab4b4caf6450b8652231496984850daa07b4a28449b867a206c962849b0f3a146463991371ed6268a24dd2c52bee45fc03b83ed295e3c6c1c141b787620ca431e88c5090e12040f681e703de01dca28804f05b61654142824d14b903f625d86e7179a575c8948d25043e34c44758969204e142c425833311a2133c24d40ab8e9a035c3a4825d100e02ac4c980fd0e9a264c3738c0713d628bc5738af929062b4c55e8bcd059206da603c74d18ee325c6038a0f1496272c5618aad19370cbc20092271c1a44ac44582691fd224c40c6818306ca087ca8d4c078dce325c25d8bcd004e489c6888ff32bce222c3cb8c072bf22aa263bc9c71416291c5608ad71556489c8958d252c09264e52d89db15be2bc45968ab522523494443888b05e625ac69889970faa26362b1855b1c9d25ae6b38845096d03f63a6825d100e1b9c07e89eb145e29ac5738af929062af425d8bcd044e087cb1685390f3226344c99027298903f6373880712d632545eb95e7192e545407e8b81244e1b9c25d8bcd1a220b246039419156503f607e8ad692d718f44b5888a980f349410f8d31204e212c4fbc3550b7525ae21883e7a5a6583a055c74d01ae1d2440380ab07ce28bc5358b2d15ce2be4a418ad30dce325c5e682c9111610c4134882112d62c8c812879887cf02ac06b874907ce296c50f89db15be2bc4565912b110e222c21882f3086a2084a838b1b0afe21b2410c63d0f5d0f9e055834d01ae1b9c1f38c971042489c64a95e7111654544fb8aef15862dc6895960293ef222c91386e71a221e5ca0c95fa9043035c4108748848f0c9412343e78dce0d3406b874907ce208631e888b08621ebe19483bd118a4bb4240463d8b2e57d21f3cad7148e282c4e38add2bae5062123c3bd0842231424040ab8e92206c06b80ab15be2bc425d888711161ecc2188b832bee01cc3ce938f01961bf4603898f2a0e58941f340ab8e92091c5c086e7067a2f3410c840f0155091e06b8ad7148e282c37388071bde2f5c64b888b086257dc60380fdaa46582456e40d781ae2b9459f80fd048e2bdc31e8b32850719b4a45427f86760e42123cb33167e060625d8dd081fb035c59f866d01fa060455d824715a209fc96295810a76187c28c807702ca05a44fb911f0eee484213fcb2b0cda0ae43cf94bb16422b445338a2b13ce51fc31987ae848f19b4b0d879f26ad060607e866d03024b1429d861f29661464b0b418181ae1d2433680fd03022b4459f8b2b05721e7ca5d8b211a6a299c51589e70f5d060640d961a81fb035c59f8b2b15ca2bdc07e82471576) (q (ReplayFast.packedGroup 6 0x481291bc519299148165e58b6d0e1547ee2d08e8ea3bf41b49bd519795520e8453b4763854e1d8a8c5cb8710e20c8c240517f8862567282dc1730125412e42485b885b70b6c16b82849f6f2d8443f48038ae6200a6c2c6531b0a2e1a7d6d239246d3c6e508961a9bff1bfc15793a098ab21ac1a98c549a434ae49624ca59c162cb2491d2c50b8d1ff68c08b1e8ebb36cc0979578815702ac3a244b18886507a1f3c63310d10d760cd819d06f109ee57a918115f108ae5829181161102ae67a822b0cda02ac59786e7168228cc4f78a6f16861d2457484b1164a37bc1ae8afb07ce2b5470b827b157e10041978e0d2252352c425862b1e122434492875d16164f5c7628fc50b5202e446481fb29a91d7655f86910d2a4cf4171874f07360e84221909515191d3e1978401179e0d8410f903b016e546ca8f95aa84f70ca437383bd0eba4ff499385cf0d221a5402780fb1f3e09ec7c5870d10d608641fd828514c2316213dc5cf01f63ca413d43e7965e1b9c5a18ae9164a0d7457d866d0e9e2afc1f38b0b27ae3b1411d8105076210ec1cb43e787a22ba45a186e7164a359c33689ef14de1a4434a933d05c610f41f38f8b166e4efc894870d095e3c2410f892512d23eb21f3c3e70fc258945c189a88e9f1b9c1de875d067a316c6f295b91f4608b43a78b3686bb18bc25d8bcd10da16f410c83fb019e0d749c48abe8ed302dc072427ba7fa173cadc869501f609ea3a7cdff135112c6055874904561a04342933d15d22cbc33f8b0b09aa19b42f082d1820a2fda13dcdff223e26a2115ccf501562cbc3738b4304562b5416887491bde09ec55f92111c1a1ddc7c5862b12463484258427b81562cbc373827b0e9237bc168822b16860ef43ae85cf27fa03ec3b48de5166e1d3c21089228ed3559ca7b86228ebb0ef4373862b0ca24b14740842129d22cdc6ff93008e9f3ca43b4427b85a202ac1158ad516862d04322874915d21d3c55f875d04f62a323aec32f0802191459786e7146627bc53783a1109637bc6b392c91f2634fc5e783611a62087c06788c90b92169c2fb8b0a8e9f2314322875d25da108c2cb86df03ce1d3c00d94b32b711d7646283bd06521914afe8e53090207b419d844329d20de499e807728021444312474f82ea303a168c0ab04562b545a18b2f0dce2bec1688b250c5e3834436875d157d0b463fe80ab15f608ac5a18b2f16822ba425d874f1e360b445858ca52b113c6e56a8abf065e100457d922315191d3e3fe8749118a1d3c97685970dbe079c22f833b0c3e33fc98c851114b91d3e1de8329118a02acafe8e53090207b4221933d2a4a1d3c745c0771b0b08c49e54ba58e0634c24f2c6e710960cd419b95d70c7234c44b48d85119237444f247fd815608ac56a8b430c561ff45cece0d157d1ff631580ab15f62d0c59786e710da1d761fd8749077a1d72381d02726e6232211ac4cb190508ae0558b43165e1b9c5ce8abf04561c0c7c58b37046a187c28387fd15d22d0c59b8dc11f160f4437389ef14de2c949df84b90e1a087ca458f1d0eb21f2c82547fd95d2370459786e713de29bc355886b0812359c8788e808e072e4478d853b25a626a43ce86ba846b2d0c7c58fb6845702ac5a1862b20b62bec962864d1d1610443cf82a70e061d8c5d287fd135208ac11a83f6a0b718ac0558b9d16862cbc37395d7157e28cc4f78a6f225224845744b9d81562d0c19e840f20b645fc78d8f8b165e1b9c3a483bd173a0dda8bfcb2f0dce18ac32892c51bde3a0459b83e71e520a9c3fe83f6a0b7103c1a683d101562d0c59786e713de29bc57d905b1e363e2c59b95d70e1a3a046a582c70c723c2a82dc0ab168618ac740905b166d1d76574875d1799416e207843b2bde4d24775854f02e61c0c4d44d85896a16bc4258337066a232245cc8b91b0940ce151822f25dd409611d8edc8ffb186c0b994cb13511da630f85190c4614ec06593df104a1da42e795b90ffa4ffc4d44fb79a222ba27d6c2990eaa1d643e485089e372e4429d89a9055e0d2477583f7039205ac794911e9d173e2c4344e1186920fda415c82b23f6324a6acc2ff07e5348e19087e1217134261d4833b00ea187c2b993e905ba49724c1c64f1a12260c43b8c931d16065c9bc427b8c0a09ea668c7a7084e22023a7c329077a12043a78597019615449f493410a222012652c57d2715326e00b918a992b3ca43f08fac98ef4b4c21e8484980f40cc4254b8d803203fa520c3bd04620a12045c60f0115264e25d8ff290672384b1540ab99ea02aa410c3b10baf04bc6d98f52871b2b141978aae87072b241978ab281af2b643388adc8157035c055838d0e92035c05585d707063a4c4108a5b143e276c56f8b2715961e046b385831a96484420295d490431d2406b80ab0bae0e0c7498c97244e32542c195e7110e222c19487b30f8e56ec52f8c9b16e23fa455b8b1d080a231443595c31c21175eac88e930bae296c50f89db15be2c9c58087810e1a359c2c18e811a963f140c795d51a62087c1a988c90f5f16a442545d78a16175c26a8ec5020a320c445823b086203222ebceed1605142e7768ae0870702ac06b87490706142c1c683d11d26175c52d8a1f13b62b7c5938b1b0f021c3470b8d671ba2160c6a588872baa12bc78487cf0f9a087c4928969053214243ac45d78a16) (ReplayFast.packedGroup 6 0x4f0e95a8b2c8303156c9b495d51d261d0c0c08ad315f22b9c9e193b52ac3375458453c395ce558457c4181a6d2156c9e1818115c24ad456e4181abaa1d0c9b4855b26e64f0c7498181159a55860788c690782180446993e784322f329e1caf328a2522a9b9cd09209e2b84a8c8e80a09f12ec9d3904f16062c748ebc6711ba9413e3c087c71c6e544c4344d0995de2bac57d94511aed156e9b495d50e86319c2ad90171a123a4c82795fea02f19146078603202e4dcc2e5504fabfa0ed4749904f15ae2b042d0884b065a0cbc1c98391155655c468a8d490842475a827ce9319761354a2885a10976177c0828c3d2785156eaea8c67209e156c684cad916122c0c0c08aea8ab7413c74995ff209e156c68487b327ce5584aea87432bf62a4c57087811b4a19a410c93cb1555319e2fe8c672c0b17b4b01cb732559156e7498443088a390c00a8013002e28044d1855b1349413e3228d719ae240ca684d3692baa1654684960516122c045819603190e132c827857aac0b17f463385ed0ade4ab2b01cb0b0f8e2c0a684d5d500563a4c68495ff964e2bc456f855b165934269b48d092bfb2d0c59a8ae7283632f2684d3e708623424afd888915d157ee7498cba9a13575401585950e8651442d095f7097633ac31586df03da119c03b8d09278557e68be8abeabef2b843e38ae8a8a32bcc3e38afaa7cf191c288861ea6d3575445388950fd61ecca7f9369113211649f3936114da4c940099450abeb193c76355e5912a579444c55f18b2e4bb2af7d4e326ad57969578e46a55b187c9568628a9df53bc3114b6d81c22db29efc44927bd577e2b98524abbb193c9c755d582961d12ae8cb010f6a2c12ae5cecb10fd571e22b889cab77025c00d851b02ea18a2ad3c19700ed564608f8f20aaa722947e6554d8a6a57c2a9bc6e7156953de2bb85730952024aa71c097012a1ffaa6bcacb159e2b045628f4f1599532e4588e94a55f15dc9574f898dde3e22a35d47728d653c2a62c51f142152ee28f8c38a49f493c18851c5802600548e254af877a08b41bf5483858e3c2aa2dc3bd28b5514e594956b19455136191847e9da73b4c40c539fa73e2ceaa1fc54f0c3d22864508982a82f1fac224889aa7bf116487c53d79eba173c07b8612a7131154b11808e8327188c36f81bf032652a29b9c1bf280149b62a08628a38f448c200928aa067188c2e781c928013c7e1a591d89e37147c78d4dd7882e40ca0a5c14b0156375c93684c71d35375e22380aa9ae35154a0b49079e5250fa3a7c7eb112d052e05588af271233d4055874f0882052c457936926e63a4c6eb890713ca19b434b86992a2a35c42638e429ae3157c6d28dd11d020cb419e93bb174b16bc42549e5915e33a2483d1c7088222bc5c0944d2a0e548c6ea8f1f19791d3e67a814b015622bc9b493731d261d3c8e3890715a62be42d0884b065e2af46748c9124ae53fc34c87eb1e41241e8e387811b4a3a046a591752a7a0fec163840113ca2ab43a488af06520ef422384808e9f297c51189df15e62c0c59a8b1d28e6554c56695d70b4221a425a913523f21e5c19a8ba4898f1fac92b42d18f66495a0a5c74f015622bc9b4814b0d061914607861f22b60b44220817111361fa4a2942d1815622bc4c1936929062cb45738b09120e32f20a5c7490e9e02ac457898326d24dcc74983291bde052c1688441098e2cb45738b091be632f2263ce811a9618ac1fd84810b8e0f24309414ba7fa052c315823b1d022cb45738d7116110b4605588af13064da43a784c7165a2b9c5848cbd0f664d5c674866d0d2e3b141688e42898f02ac457898326e63a4c9b48def06521d3c3c08e811a9618ac1fd94830d2e1a649eb945308924f7c26354839d0218aca4589078f664d5c9c7474f815622bc9b49373164e2c0c3a786830c8a187c570915b1c6e1ecc9ab889b08824e3a3a7c749015622bc4c193731d264da45818b1d1bde2cd4593880715c2135471b8d670e3a1ecc11d935702962adc70d8b3513be297c5668f1d0e9d052e19483bd27fa4b142108231148230441bf814b009d1d3e17884d511060cbc7069129109618ac5be88db11de4e3c4838999122624d433687d70e9e020c1d091029037296c40d8a46a38f2bac57f92b51611375e5938b1d15e62b845818dd709aa12ec72786ad238d157e7408dd11a961e046d280290a6a0fec0c782c707e234c414889690eaa157c3ac51d98c324762a3dc5cf14420dec11792c4a8e752dc59a544d9d022be457384bb2899519656b8ad923f62aaaa29c7b30fd629b400a8013002e4c94a28ce371345507e5788aeb1c6e2b5a6c6d4a9002e36329b4c69326d253fc93687eb0b66506634981cd0392519431453ff83da1b7a9ebd3d71c854f7e05593691d42172c309874903d20f2424353d7a516484489153a188a62e0c048539da82e4e3a889c0132516448c8679112a71f188ca0085cea717114471553898d0633a220fc6fd0a42107a9bcc071295d4dcea6180aaa6d31a4c44a535788961a6444d49e58b4245b4a83862f2a7a295c4f25341822200fa980c7c11dba0b9440852ef8f1a34c44d98363204e1c242dd4fdf8f8220247ef8b52a5d30a9c3b18b7513512db606c8b6ca5c31e34449529194a23a42939d4c90b9d49461fe82c11cf5493e4b7893ca473192476352058dce)))) (q (q (ReplayFast.packedGroup 6 0x330c16e92b9018a0dda253caf3160641e458e442b86760ebc6b188b71932153c92e82dd170d0606459842b170e4b6a077c4b101fa06045968b2915961e2caa58181165a03f459780ef2c22129ca8240ef896203ba062c0c501fd03be0c080ef156a06045968acb01fa43f459440ef830203f45978b2d01de541659394a32915514e2c48ade81df03f40c080ef1e0b514c596438989061224221832a836f3f642ef4181abaa0e24aff84b101fa322caea838901fa06049f1802b1e0a18ac6518b3d13c6289c5318ae3275e06dc58f4f058c464e7431d816502de456c2e388531e090e261c484b1a5ae57521c4d5052baa03f41c484b1276f17f467e44b1a76e322a1c4d5052c2212c4b0f84c90711541607e96111d6e3b541c484b0a30b1b9c8c08afb1cbe2ba2799d58529e112c629d95d501fa3ccc9b091851186587c31195250b36064c04a84b0a6c314ec30f884f16e61bfc2fa8da1007d46168c293612a4656144f68e6115f51b2eaa18b3c87131b2ca8280fd2baa1d1c1dc864b0c8e51b446183230c7a2fa402786cf2706122424382db088a0e241248d8d109e56ec380550581fa3ade9f88eb72c5a53b2a79cb3b0f7a2d0aa2ec09729e5405e37f92ad0bea35d42bb950499172cec5738b4319162c22799c345068e55e2365d5d52c220ee407e945d28da319c32588c30646217c31e86cb0d9e013c9c184870912405c22282db09de01bc11d83891e66213c3d9925ea8bb57541dc862b01fa242c8c29419265a1d7422284430b66147c956927b0aee17d2a0cc54f0f6146168c29361ac1e2be28c2c9ed15f62ba46ad8b0a894f57541e280fd094e456ca5980cb0c3e13043d885c52571129eaea95ff078a03f49bc901719aa129a80bca152b7613c25e2c3c11a8d183ea5187b5166d129e351957883030cecaea83af202e03f40c09419109e2f143d4860f01964de425387010422082c5ea918519a6116407c8120894f0cec42795bb094e4d849568c3c978b0cec3518f6b29662f1442985cd01e654240208bd4978b58ac44c4181a8ba1ea4065874703022f149d655e58c8a180c2e3418183022f1690a898b8c9a4b141188bc483033a4c4c58181167a2ba458587b51975517619d83af0d46142c7b594b32af23356adc80f319aa4b1280bc0fd2baa405ca0c95e516862cec3de961128ba321c265905729d9579680b94192c515176a2e9419abaa03f4afe88531132579444a94191cd20c1c2d95633aa122882b14d01701fa5754b1493f123de58b675b918104f63ab45715629ac22405ca2ed5d50d4603f419d884f0dfa55e46d0811d16e613b45ea8629012e09dca009470a02f575480b945d161258b445488950f6658a2b16c0fd16762d0c3de96299c6e2b9aa2ed01701fa58a4b1695d5235622a444a8e470ae60cec427945d0c3d58b6b1480fd276f58b48c093b6ac5b2bec57484bb277d03be0779610ac53405caea9629235622a4b15c8950fea1fcc22c8e151e422f52b14c0fd2c22405c077c33b0d46213c37e95792c3e4f2ca2d823101de01dab0fc5190c8e187ab08c0fd0e8d4f8e9f18ad4a02f03f4aea901725ae5822b07cae709765572b04cb3b16864ed4705501781fa575480b907525af22ac6745075967a2bec7e08b249aab08646aa501781fa27b6441822b04f6460457193af1ba906068c09609166103f6aea8743030213f407e8acb2c2203f4aea818109fa2b2c3a1960f13da319c07849ed95962ad4aea8adf15e212ec3a18b0101e234f496b8a8281fb0604aea84fd0e8603f44f690170a1650f24f6d5d5030213f407e86e715aa1d0c4f68c67212e142c7478abe93db57540c084fd01fa2ba457d84bb16862b543a18aa7164a18bcb078abf065e40ac6e29075151903f60c095d509fa1d0c07e8ad313da584680b961293db03f457c95d50dce2b4c0c0874313da319c58485a10a1651967478abc93db03f4aea8ad3030213f43a1961081fb57540c080fd2bfe405c27e874313da584c56049edabaa230407e90170e8627b44e18a43158a2a445038ac926d23f5c53b53698ce213548e849edabaa060407e901709fa1d0cb0940fd830203f49b4463d8c12331a07ec6e72baa319c31e874d13da270c5218ac515864f1c5038ac1217e519407e8aa8a8cb0f04976961693db1b9caea8c670e86142ca32874325ae587c54b8a7d13da2abab12c39d1bd1587e37387432c3a12ec2d0961f08fa34f4547561f9d1e29d2b0eca95155a4eec53d8401073a39ea96bc3b50e8601440f7860902b6057496b810f0c960402b0bd3e7065a212a9f3d3e706ed584e28580f0ac2303c4b07d5d52c1e06028ebcac515862b048eb8ac891af235c54b560f8e86142ab02c33b26765302afed6050bdd4da6aea818109fa1d0c28580f11386290c5488ac3140e54f45548ac10ab7446c37395d71241142e1e086a3067655bc42792870dfa54220c0d5d511824da4aea87430ab606045658b27165a583c07841818302156c9b495d51d261d0c2858ad316862b9ca0d95fd19762c22afec5f92bf9142e2ad93692baa1d0c2858b37287a583e1e0960386763792affcbc32c06461a285d5d50e864da42ad81812bfe142cb048acd13be288c52f8b03163a19c40db450b81ae142ab04c7c7291557fe2fc91870996350c56695fd98d203c20c0c55b030257ee58d8b2715e2) (ReplayFast.packedGroup 6 0x2f8653688c306420ed42218e931a46121a0dbc1b71f3d09ee3a1906e836f55d40a886810d0a09ec561928b278e2b1456084d51b260cb41da8443036d09eeaba81510d060cbc13d920f19ea2f846c98ad9160a3b245814be195d651445798cbd15ad09ee197957502a21a0c3408685069a09ec5f08d9316112f8634286810d062f841978f0f10952f861a6827b17c204064618f3303de0f34304874300a205740ad810f1e42040419084431d412f86200832f2a0e1d0c8fd8be114f9541e200832f069a47ec53e804f12422f8213dd61115f22bec13d83211186541c0f783cd2701541e027961d0e8624861e58921006105460a891d70dce2bc456595071c1a2cb2b1ec3cd10b958de5a18e0b167558b613d8afaa3af483c7494eaf90823abc41d415182a23e7e5808af10b423a3c5654151aaea19b4b1681511f3e2c2c7058b049f3f05447cf91d6a83f4f8c5694f9fa3f60544b16866d15ea382c57d41518d321a5c336941f02a22b146ea8ac082a358b434b8699283e22ac1a68f9f079a47ec9928449112e385417d8487090207a4b1b8d6323c630242138d4723fa150c0a895670e8e0a146e18236ac733754b124f9f91561a6434b9639241e41947cf963d0ffe34e2b1ecd63241e22ac224889705f6121460491fd0a8658ee3138d891fa558e68fd96379612544c706541f9156584422488970f66507ab16d62d23ae1a5c34c962b251558b61a6962d2ba72304ae9562d8d2e1a64b1583b5088e5542b15c4492c51584600980172c2158a6453874ea3af475c56a56258026005c00a89a2ac2300545005605914e4a3aaf1c2d7107d574e94780f0ab5b39fc3fa90f8aaeb167459586e70b3a2bdcaa58ad0aabf038431885b8aa9747ec58354df8f1e089c5e54c55804e3152474c7cf11d148866069220a7db220c9f6482b8c9220aa9c9cf21272508e611c823688df22d423748b9803222e2256c64f095950be34a942ea5d71aac06a50b983a242e243ac8751e993d962118f648c1f201c3075297a3fa4baa8dbc347236d106620c9296a25f3f4489752ef8f1e4bba6cccfd11b3115fe7e8857e92b345d44ac430d9f6a0c32a15d4df0b8d248646289209da345d4768482b916e20aa9c9ca5d272508e64d68238919f220c467446f8c0611ba45cc34711714c8e1d496049f57028c7d552fd887a50aa24fc33d093d12b6256952688f711ecaaf406f802e01ba85dcf21264542e604a90ba90eb21d497e46c98d9242e26f1c69b1bc53d960388f64925b0d3449647c18de61f028e2c0172389348e3648d22a94b10f4a525535812656b2a43c6fd290d4e1e37793869d7b231475e506384b2418a64ac07119294e863fa93a0a9971a3ca654a4186462902307c7150c1d080e37982029b4f1e9c6d354d5865e5352a73c5f729cd4f669ec853aa93b0744a4e52eb85be4baa6c8c6fb1b214e0e1d8938286730e7c19c529786764a5a781c46b1e05424e12c90929f371bfc7cd4cd191763342a0bc8af282d549e32785c6aa4714a4ae9540b8752502a9fdc57527f547ce04c91f2891f14a424743e987d2549aa82c1bf2a6947f616f91fca9eb2df46988b5311921f063e082410e354f563388eeca5b702cca8d459d8b3a22dc96d536196362ca4593925d15bd1eb62a187aca5b703bc5f8525d8ef234ea91cc8431e721662912c4bb1581462e4618c1c9acb16a46b25185917e307286ec60920df0f3c431501784320dfa7f8cd0d040e1dca2cec59d01de3f364618bf09e67230c3048ff09e1f4f448c0909680d70e740354be1ac4a2a5a490c329051a0a3c10292c1046e122416e8f0e8b3b4b5c5f0892117c216743fecb2316361ff4592492187820f2c9f2459d8b3a2f84782475d9cbe2114675459d97c23f349f28f3329e62af43738af917c22b4c80b8b3b168629ac51789eb29da2b9c69d8ed50b3a1ddc3c7878d124214ec30f95e30eba147ca7a84431c8524863158920a02f47ec5844f339f9a2f848c28f329f9b2f8480b8fcd2c11405e5f08eb7202e0cec9b050178d462f844859419265a55e41a0884f202e150433592ed24493f365f0907504563f34338833b27da5684218853b0d460e4c31180c72af13f3619d8be11216506483a822b0ce24fb4ad084310a161a8c99683932a124ab42a0945a97c30ed40778be08303030c0ca80fe811b180404640efabaa03bc0c08e910c9e214c2e586230b8e06540658b612ae912c626a8e50830312c40c04ec78ef22ada661c653170e43a416e887891730474943442b9ac622dc7e6906e8303575407781812baa22e4077842b1f7a57f44298ec710572e1c32a86530772358c60483232316122422281f088575754415842b01de330c5978b1b15be201c6b188b71f9a1ddca518d3a9987575407788071ac622dc7e6877727aa183ca0f86e7198634ec6c2ce3715fd330e56091fb15b122e641588070e8d20ae21595d510561d0c57a8ab916521b9c567832f15c6575407788b90ba657f486e885301be3b1c633c62b1cad22e66c98b04905703bc4158cf5165120ae41595d51f7a10ac077874718ce22cc763862b01e2432c5618a91158229dc25d902b109216da415c0ef2baa1d1c4598cc3117219244158876998710aca1e80f123ad10aeaea842b01dd326645b8d851931060645a9238818b06046b188b7078241942128c99170e)) (q (ReplayFast.packedGroup 6 0xbc0628151117e040419e840f07820de421d840f16b6120c0f78180820310ec0a880c523e239d404c809502020ed43b18c432c46048273ac151018a22fc4908343076a18f46218391135639d2490c8bf0e86248486e804ea83f26ac1fc535d95f22b9c55e8aa500d62a2a86fd13b2c1a5894b08806b224527b645f928e88570b7411b4151818a2144215802f82a216743408685005e27b2645d41f159510ae062842b0d021a143b1c8c319fa10ec1da86c5090e475c17b955088570314215876327e2322c6be80c51186437c3a38bf0a1bf031486f83cb188626ac31150df91863ccc30491bf0e8d3ade027828e8ec70314215935d0c8e51b496987632a9610fc21e806f1d6e1bfc86f4eb7886252ec3d988891d6d552ea3687631dd6437a9aec0c50856230c5c8853b26ba55e2a54c22b160152965419181150d4d7621d83b517e204bc3a350dfaaf21bf4290853b0c8e132461c8a1529ee13c275bcb2f161638dc5744c8b99162cb2661cbf902e2588c778808e97f3025404b8d22885722d47a240c5818a10ac34991d30b3922e622888988ab7328ca784547844a301a215c42b19ea0314460902310ea151c2ce86950d220ed45f488b914b2179c52e95872c4a005472196112c1a29b49b0839517f225e44d0803321be156a215ccc3018a151c2ce842b1d6d20ae43d84270f5a58ea215c8b72046419434a869117d22fc42f3874717ee20acac394a90856189a862cab5157e431455e4cc3a41e03142a3859d0d2a1a441da8cc3118221d4811850b14b24a2c891832f20552966190844314b140aeb08960d227640ac8914cc380de110c6d9910d2af23dac37e852126ba330cab38ee180e601c43d8492993be288c52f89289b5f010c01f85f490eb0f2c4608ee08a8f10ec2a387fb06860ed40628ffb23ae36cc7168211209e096c7b582f705fa0fe4771848711823ada3fdc8b710ea29422a3c0c5076a310c08f843b1b66475c1a18ffb1b5e3a0c0978a5d1ea6146c27186290c3e05ac415866b0a8e152c2a7857b142a1fec46083290e86210a837c117077641bc7fd431f863e093414650a9a1522cb26accd5907ed523e3c08ab6a90b21b4435878128e53e9e1a48fa69b5f0ee474193df07723a0c6d75315963e2b747648b1c84170cec1d788d3109e22e4ab7820b26294d865ea8a6118793f0e3148fc30c453adea048eb729464d82a28d0ef0be936be34886950bce29746d753df8d221a54a474e838686113474153c39d8e2ae266dc11719b54dfe2a684c8a0df29841ca504f807e01041ca40c590a2056406288ab08822264837945094b3121c24083ed833a07c2062c0c514b233d45848b0115d60fb458187811d5a2b621f6c3ed14b303145858b0110a205649bf822a818b0314460885102b24f7c0628cf514b2413cafd53a196364f0c5934fd988763f62827ca5910a2056421d83b523ae08ec8278af31ad62bea827c0c514b233d49d08b23209e2b729d0c85102b20d0c21d83b50726041452c85a10bbe135457093d515d129661f680c48d77267c3ea43ed90a205641a1843b0daa1e7435d83b50726475c460928f17d23dac12d8091021e1832062c85102b20fb47a5840f07820314455844125025294240827d261d03161f683c110a2056419e840f06f2033c06293a114b23ada9d0d3732ad6367252cc3c1067a103c1bc843b187a3dac775950887db21440ac83ed290a296297dd2fb10e929661f693a127e21ff49b98d5714b14e86428815926ff22dc695cd6314a22e1c16c937e87db21440ac920f1a5622ac1f68b5d274134ae907937314b221440ac920f0ffa18bc1a183b518863dac0829079157e2cbc59e878b1a5619a45534d2b988610ec0978f53021e34ac5464a598ffa21440ac83b51886041452c55078ce256829efd62b27bd531e42d83cd0c19521645584412bde2264a28c8970d2e38541da89b0a7bf53fc9d0d06f1a0d4e26228812ea6e758b4578535d8a42383ca638d0d290a3b5291ec2fd050d26a689b89a89a0f297479083431a0d47ee8ca82b2a3af0d0c1c8510f89b256c27bcc4d51ef141d62558500a0df1a647cfc455113136be1a18dae9e1f11547874b5d96ba0d2c0b9923c9e1f05c477880950d324e24691c52111f52d763fa82ad27421bf4290877487db1a5c938851f0fe62d74314890b28320fb43b84d098dce32ec38c905109b212fa661c90b28313266445888708621ecc5c1402f8782230c67e833b26760e44362802f2aa127b62ce866d155a2abc55a8dd5155505660ac89ed16822b449d28af71656326459f8cf51c162ce264ccb070b4242fc5908a2b14ce279c4458fbb16e127b60ac8d2315762bdc19d83a90e9e32644528621084a330c1bb474f915e27b4a7f8e9b27be1d3a64ccb3f16423f0459c49ed915e2264a7f93de82b3348c0ac8ab5018a3c140628b2d15e223049478adf097637442858b2682b33c3c0628159193216743369637018a27b483a4c9991820564062859d0cda3264947850b26e655845734c9991820564947850b1a1105662ce86970d320562062cc990189056645583c1088e384c0ac95509e1f16745578aad0b4219b48874ea1868e0482691c15115ee2cac56886e72a952f866ae8d4f0a1106de1db935c82a355d40a881b717c21b9c5654be18d021a148eb86e7165a10045f08ed91651) (q (ReplayFast.packedGroup 6 0x13acb3942b5895a228434b86991a5a0ad431588352d2e3e5241ac8af23390ad6256873f11421a5c34c86830282380415a8e9b0026390c41a93fd22250ad615a8891219a032a448c6970d3234b415a80911c021a0c0a08bb3285520d6065937b234605d215ac4ad0d2e1a646968141233a1be43f18699106a22448a5801b09461cac313830902ea01c415a44ad8d0619b44dc84ad0d2e1a646968f1f0df213ac8e986830d321a5c64d9625258e004c00f89a50b12348a8e9c7f92ce53c7e25686990d2e0504b3f95fb2c9a12749394ef7a9ca2b22256c6830cda12b44dcc62b0c9e26869f8886916762c8c6f58ae6895b380434186970d3234b40a084ad25165a5c64d96250026007c4d285891a46223442693bd27fa173c4d080cf299226e49c98f011b9614941fd89fd0a8621fa691c7b310f912b634b86991a5a1a0c0a08e01095a1be49de942b17660242256c141095a380434b874b0f5253ac06584eb094649ca256c7f9028212b48a58b57a7f6127425194c923e905066918140911b1a5c34c8a688283050472a431b8df22d5c00b41418282223434b86991a5a3bdc31592c50c9e185c18d8f1f1f2b004c7218e8113493c7e2298f1f01210c6e3f186f9293a5a5c615829f063620a418480cb0e5612a277bc6990d2e34b43418141111a1cfc3f18e0123da46ac2758ef700262974534960d1c862694a3093bd0f02480c9fe89a09def22bc753488d911a39521fac9e10a0e0fd4696824b0fee48aa1facf95134a3bdc3d983f486d70d241b5431988220c6423f4b89881243c2446c697028238043a5888d2842032c9de90cd29d65a5a446c6990d2e341c70086990d2e34b43418453111a46ac048817323a62e242e351ab8df238b2446d2c50c9a186414f9058828305048ad91ab0d2e1a644468d0128421f8cafd92c71ece44040488173253946ae8d494b322b63a9447d488d828212ac34b8699207a5664a1095fb0df2371cb51913701224b1c4468877295505060a08e549d4b1be4b3b4e55a3522eb422883430fee589c68343f59772390a1f4c1e31ca9050670086970d321a0c1f487e31d4a4b1c44883f50b9e171c309834304b2050272ccb330f022cfa1fad2c50c9a186414f831b0b3259d41fa43e9a3560fa44528a5087d346ac22086970d3256649f88e010d061a6434b85cf0b8e184c0a7814d01da0fa4b4b9625258e326c00f85891cb10fa604886f92c9a213cb31862707d211fa8d5c4410d2e1a64acc92c50c9a18648ec9059109a0d2c14f969723555aa658e8deb15c15a9e3fb8bacad4b4ab42928fc300e63dc2691cb8b0fda1bdc7d38b5d0696416c77b96971a4559fe34b86992cfd5a8e326864f22021ea406595fa9d4b3a949635159867a456420b82cf07ed5a8644e81c91f8618a4b4fc4a31ecd5a763f18bb49b57115c6d54b9f868a2e7aa0ac2b72829085e10b8f96ad371c941ca421793c2592410b569993560e622dfd4b30b7e14eab4bc6970d32005ab4ac49d2965464e8c996938c563a0282dc6970fe6147c78d86290dfa416ab48c5c72d1f456cabd431785420c5c184568d81da1732690c607254603e41e38d210c0e0f1c5a480cb10c15a268ad877122b6371c3ba55218c0e46fa9decdc7019500360069526a3a754842e7500d8d2e31e2700c8ab1c021a5c6744e01a3a6380442696831156004c22488971c2a40328e9d68311564ef434b91d3112a15cc7cb4e019c02077cb44568b8f52032ab44d683277a1a5c049851b23a63e5a9dec0692d0622ac96b8447076a1a4c9de5687888e0ed4487568591562fc2b41c8ab0d323a528edc7f123b552ee3f794baacff13acafd534384a20ee49a1564dabee128cafd51c98e8209441dc91c92c9a1cdc5db84a3072e59fc9565681a6fe032a759ceb3144159fe42e86c310c159f63f887748083010c02080912c9a1ce437b8800ab7718a430f81992b7559ee12c86f90e6934b600e801509d61fe469655998df60d2400a93f30ff25662b3cc45325b146a622991a8acef1fdc2728732ab6331e4ad85675a3fa20f2b39c2590e7159c62ce8e2d0dee1bec37c884d08760ed4b37d577209e05cc8fd566d812a023c1a591fa9a03340400a566b859a0aca3fdc43b0ff559a62ba85790e65599e58293d10bb5599635393552bf547ee8fd83f8acc70bec17b8734ac5b58b457a56618976597e1128a92acbb05c47e1565b854e1e7c3b756419b4a5902b2ccae30f6e2b82b2bcef70a4230e2717c1731c5e2e42b2ac4bb1efd49b627284a89c5f49b47175653abf629845db8734aca31cf4b27c8c117e1593602080430e6d2d5e2728b568ff71fec45b8c32ac972b6456e8ae31af62b82b24c5730ade3642b23c8b714a1591600b80151b5d590e37c86fb1b5d59066f38ae0ac7f026404b89e10c3d58ee57d8ae9157e2a9c0358a8c9c47211471156378e6e1ccc1828800ac5b1edc57943d987b22c92accc73504aa0834acc92c6ac3b0ee47a455fb8e6e385439955f78ae615bc39955ef8e6a15dc39b51ab89d6010439b459d818a5584341859d08a246aaad8c45508a6341aabcd2d3090555d6afb8adea1bb22fc3a190dcaad70ee47415561818a4edc0175377a6ee3ca43b85551965e2ba47308b3caa9706041fb51f185ea0fc273ad4a515151d8e5948b3102a31bbc3aa410186920242017c0c510a2) (ReplayFast.packedGroup 6 0x19b434986831c02031c2e4808b0942206c08082e30c3a22343fa869709e21a6450a8891155e0c9490848918116031c349869709e2285433686831c021724250881b02020b8c30e888d0fea1a645ed84d51a3a211438e8263064b1ddca67832484c73bdc908886b200644d455c84030b1235cc281826316f5223656489c3140e2b145678aa92006135476291651a3a3f140c888298b121efc42285a90d6e28b40d694f48c3b28bc5918ae716122cec8b384d51d8a06442c487bf0a061adc0d681291add172670086930d06031c34c86970cda022c3a6888313b6296c56f8b0116362ca45368deb0b120b8c5ae862b02022b2c5968e170c6630348ab86b7132e17249fe84ab09f613446b087d9035e06b40d5880f0bba219c42483dc8b932cb487e8ab48633456c26187710a8a0c62250c6990d2e0dae5ae8d06864b32fc048431985ea20f20a0c3ad0725022e04593f502810b463028fea829b18142e441418116031c0a0862b0c9e053416893f110d22cb45918ae7166a2cec2c488e685c3132c27b945085a3505c457889929fe112c2d9414d85c20504326864f029a031c04580ef258a18ac16888af064e48e43bb82dd1b520c643d988692ac50c6645788411d5e4d5c2b38f9685c3022c4f281410c9e031c0a6862b29ae51dc9d6414d818e022c0a0814d0c9e18ac168d40f2759053622088af113105060a0808b13c905060a680c70116187c5b98623028217d40e38f210ae639fa0a0c08b0c3e0b44063808b0c3e188c0a68141271e538c691414188822e440b5817113c205041a480150a22517a168d4dd1cfd0536045861f013202547468449029a3b9444c8e1506024e3c14fc3431d720afa0a6c08b0c3e02647468095271e022ca0b861f01323a3470093fd018e22449d686231c5e112404a85cf0b8e41b40a7814d0632525c0a0829f07f64fda15bc0f906fd022e04580c71c02052c34986830d321a5c33682b714da4c94b1284d505a2459215bc7eb115e0c8475742a9864a0a3c16e883c853f0d2400a82a927e60fc210bc4832a52121a0a0c9a5003e28144d18f4f131d022e341866d1372022c34c80c7042e12ac9bd829f1d26050214fcd891fa6572c7c342178116380406386930d064ff410b93f129ae57149d64217811604064528e9081171a0c33689b9018e040434986830116213410b829f0956128438082a907e20fec15b93f72ab90ade045829f1b8e2fba14fc0c70116213470081010d061a4c2e785c70c264d6c0a78392842f1a6434b9697002a1c02045c0c70116040634c86970d26527422993f314da4c9400995392c49022e0638e93011612ac0808141a7e21c2a080c08b26f605ac81e91370956031c427836b259e1ddc749870a8117031c34986990d2e19b4045969714da4c940099625002a13544d2801f0f6a4592045ce010d061a4c063869709e20504427808b02010506254861d0a2a416414f93d700ed031e06381410d263bbc41487ed0dee1a4c8d48f1b172a42ea063c141018e1f8c772845902821a4c44680c70fc63b9415b864d042e115c85d42178d2602642748da1042d0ade063888d02821f8c77286931ae10ad655e92031549031e15b864f0282031c9f882b50c56228215bc2b5111a0504349861f0c46456c9c79217038e590c60985ef09ce010c2fd95df00ea213c19f9124856b22340a080c7056a1a4c77282e113423a94a5990332bba18ac15b92c493431a4c1708b6f217522360a086931ca9031e34994b5181e539c06381c709d2139c5e080432d4a4fcc77242b5856a18ac32793f1114205041fac6931cfd0ad60a086930c3e188c8ad82b507ea1c9ca9d939c87eb1a4c69142b58d26188c30f91a9172205c44f08daf2d4e00520a0c2b502820fd47778829a7b252cc77790330fda3bbc37b92c5298a2dbc2bdc44b14d10fd615a87ed0dee1a5c34c888d07ea15ecb3d967e8af71fb437b857b0a4213ac6388a6105fa0044414876e8af71bdcb3e8f6d05fe00421fac6970d3234b415a86f70fda28a444681411c0215ec27583f5003614847a896568af74b34afd43f589d612745ab9526856b0ad40a083f50c8a187c8ad9033116222621fac3f5056a05044d0862b0c9e28948ad9695296651549568f670f661f8c60c857a944b2684327862b144a1ecc3f187208af74fc4a35857a8e434fc43904a259342193c962862b07ea0ad40a08895115e0ada170c0972d410ade44e88950f522dbc225846108ca11a418d92c7056e0b847cb80930df657da170c019144a505215bc7a905c257dc42686fb29d20ada170c7a91f2e006466a82b7856e0b8410c946b273d268615a81410c3e141c8ad8891206622743d987e3176512b637c86fb011d0fd615a8e7107ea18ac327864527e212b4450c7b30e4321a42bdcb3b164634ec57344ad9c020ad41fa864f0c8a2dbc0a0862b134219342cf92c5057219443a5825d113a112c6c68553095a141c9f8872110d229ac5178b3b16462c245738b350ce616243dd8ed2895b19343288d8d0c5215ec737924087eb380415a81410c3e188c4508e9b095a22c41fa4e9b914657d2450c2b50c3e456c283814111422ecc3d98d23a06622725d9d3f10e4356dc374875287eb1d2c806889511321c840e4801307e9228615a8891914a57d2256c09527390ad625686990d2e1f8c15a92c72cf6))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x107643586b707f640020c9c74f01161124171866d12ba10740c98a27163e2cc4ac28b3b16521bbc2d08e171b3a2f9c6e989b90d69064e0c98a23163a2c9ca398d9d1ba63be435a812509b606b49b541939ba611ec0c986ef16364a945964193820a16846488193254a268a23dc1050b42228495288911659107633682e30e9e25746e98105083a229422486990d2e473470a82fb072e33c4832847b105647f4242441d914a112420a841d10f525760458aef15e62bd457887b50ef236dc5bf881116f23424160825f12ba0c423a7c08b0d2620d48cf874f0f732c0c4c78b048e9f1d3c8cf89c7011620d422482e30cda2bcc57a8ac315f21dec5778a0f1496272c56b9407181a3c449088d73101e1adc1fd8aad06161ee40e9847f20fe0efc53d49c7938e1d3e045919f106a1a4c336874f166251ccb54474f8c3a27943178c471a261d3a4f2cb3b13c33b2457349c787a2022c8cf88350cda272c5258aef15e62bd45c08af9152a385c6898f110c6636dc8299482937306b40928d6e93472acc7478ac893431ba46c9498faa26344c584492f867636aa448c89116f122860828b1b2a2e1bbc425823b065a0e62448c23b0eb520a62d08b7f096a353c58d8bab17ce2f8443e8b670b151d9e3748e8e8e9f2b8c75496668c333444571441d970e186420e461da62a2bba278c3271075115e278862884a7115c12983450731172651f9179147516fe8178aa48b67321c5964101990e04021f7c24d07dd166e039807118721ec429094fc89e315bc2518fc289df538c2e4417580e614540478174887318ac651441796762ae42008ace86d7075c7d241ab8a6a14bc3594193a8ca2b4a0b7c6e91669040620b8b2c818f1be437d809081173804080874f0356031c045861d2c3e19145af859b02de0254458819282df031c04581ab0c8a2d7c70081012b59031e700810115ca2ce459085890356031c3278b3f0f1613c440740c7818e38040808b2b02de025c57281ab011616fc58394b903561724311416f8202380459c861d15a2022c0b7809916be13bc32785b3167e43f455d416f9c0204040d595ad011504060d5808b020205bc3ee923a82df022c0808645035614ec607836b02de023c35184388b332b9c6428b08887306ac080808b0c8a2d7c30f85190b36303c1b581bf0db6181429d94b3224d105e5948ab521fa2b2a1b5c1ab020219141b5876701150dae080808b0c8a2d7c1b54101811604043ee81ab113a116408084390202105c0638e010296022c0d587dd0ece19443268f290b3222bc41c47678a7652cc9c745c98392227221cc8af29fd105e04581ab271504062e48101082e10e43b385b3811606ac06395fd0b6639a45af8c3b24e219442e08e6f08c211941bc4439820206ac20b80c70b9213bc21c88290ecf06ac0458e7f06763ecc7b5947d011e1d9c0b7862890534c94b128013002a326c536801709aa007c2c484fb09564e3c31591c510d110e6700808b035604040638439165a239c278c7b31cfd10e6327853b29664ff220bc1010b92022c0d5961b082e01d419e95ed08aa341c3f9851f177e416a080c5c90356022c063861d020210e4afe85fb10521ecc3f985b3112213c445045bf8a76188c27681c717fd13c604580c7035657f42fd85bf09e2449a450c1a9157a27ac5358a2f16462b9c59d8ad315160e8469f888d8b12547486b86e71dba414438c82e51a62134c47944398c3a040406381ab0b92220c27788290f6622340d488a11036239c4c789c715c62b745558ac122ae3834497862b0c46057c64794d505d610e24c7c7b31b0a494c71b8b0491cf2b9c71b8b089143031c30e810110521ecc448cadf16362ca49298b2c911b1eccb128013002a326c00b8e43003e16248e2880e8b3f359442544ef8356022c0638b5f0a3e56ec32684ef0b3e5232414c1ab1cfd18762e481ab0116586c30e84410822330c775905b1a0d187632787a32b2517260d5808b09431fd473f41ab8116530c0d54263914a3f3a0d5c6990d2e098c0d58f21192106ae3498683018e172440d82630cda022c1718b5d020218740d589c715c62b745609157094218ac962861710d21ddca8044a18d262b6450589c701162d7408087f51c021a0c34c86970cda4ff42558d6d0942136486694cf134602bc1a080f31192172c3798613077e53641bd44a195b220a42f041ab8cda1a4c3418e010b920b8c0458b5d020218743fa8263018e12840d593fd0c564b1430b886905421ddc3b841ab8c3a206c3a684ab1ada22344e78a1315fe2c1480191350b1230348ab86b709f614145be892503a6133c269804516a641fc0d781ab14fa0f7c07c83bf0536054c0f995b2911b3b14414c105192112865648ac5159e13542c48deb09f618ac25593fc84c71a4c34185c90d321a5c336808b09420404131969719364a2c0099625002a4c948918e43200644d44bc89570066007c7628d1d1f8a20a48b3426381160b8c34986830b921284080866d0c3a098c5718aab21fa2b02192d51f07c1098e33686930d06172404584a102020b8c30e80c708921fd4131832509e318ac2ad42639036187444684ab1ada098c4e78a1315fe2c145579003226a162460686b709f62df42698b53035e06ac6474263903622345ed84d51d8a459468e84fb020a211438e823b04c60e64404956c864b) (ReplayFast.packedGroup 6 0x1674563483581162b1a415c5f92d1e4852414cad11b962aea3a7c64f158d1a0e04586910bca58da2bdc8bd0c924a4226cc48f05321d62176c2ed15ed0fd616c82df0909064e49a82988117022c34193f48203005c0098015134902e63c891388117040405c808b0b3a0fd4b4e84d903261bdc2bd851f1e6a50fca5d44578e82367a22ac2571b1e21541c843f582025a0c1fa8101011659c42ce8193017231e400b801502e90fd6455810082eb004c7e18f97002605d4292410188ae02e422a8101255e0fd2337caf919462bd222bc08b0202115405c8bad0aee2ffc2f681170c29040622a81930172131c22b874f1e1e19bc08f8c91023e2ffc26584591dca1f743d981008f73242ca0c932c8e9f554c22b46999eae2ca2337c0b9032615ec22b429f853e2b3a22bc4550172064c263845711323b9433788af0ffd19be44784548b372b3c569953d1945115e0e681c908ae2ffa263c0132c89115622a84c7088e49c22aacc0d2b6a4882263c4d90aaa11540458193017215ec2238e2b113a1ecc2638f050d3216048878c410b361d3c337960f0c5e311c89a911d10da21a420191c50a6e2df469881a916a61b9c76e82410e051d3e2d08c4114ae2c8c64d8b1f0dce06a46068ca32bae212c5f38639066e53d22cdc59b15911a664e58a4b141e2bbc57c8ac32c222bd489a81a91dba4144606878b18ae1264908830d2665166e5698fc1159d15ee77787ed0dee15ea2aac455032602e42aa845124e2330c683455588aa064c05c8451068649c49728df11a0e2e1c28c81710c49115604584d9032602e422a844719d2227445787b30ffe15cc3dc85550d3216842cd472187520cec524459b9d26166c11d884b065a4ab41cc469988aa02e467488af088e2274a7184d92c461a6411d87b3011615542cdce930e36166a34cc343088e49944d8445589b202e473886990e9e11544148b1e88ab136405c8e7f0fee1d3c34c84550c5e39c473f87b30e4111560c980b919d211542238aff163a326c2d0882b1832071c21c862290570e0c81f445588aa341a414d3f11aad1d3e05c8e7109b22c8c59a8b3b1cfe1ecc92e8ae688ab111c1a1817108aa47ec12b8eb88d3302e404584d915f22bcc73f87b329151a5e37d8a2088ab05c422a83f28aab2bbc2aa8af88cdf136c33741418676044c0a046938efe0c3c408466f8cde3be22c0c03b006e49f4509447ba64a004c00b80152516448c2d0876713490f5637d824b2bdd0bb625d8ae484bf2d6457741938172128405c94170172026412f808b03261364176809516de571c3d98e471c2a46dc7cb850717650bb6a0b87b8853f2b0c5648e511581097e05c941708f6114c5ae8193012a026405c808b0f723b9444c8e1506020a7a0c9c0b9282e16040c980b905da022c26c84a11e0a168474993f11096097c9fb88692ad251cca9e87b507aa2ef212fc2e3166a097c59145818172505c045819309b22be457780b909421552176c2ed0172505a176c4d903262d7417685808b372c6c5948b2d254a2c9a176c2e327420bb412f8b351f822cc212fc25f256a2cea12fcc410f6a097c5bc42ed85da2c7a2c0c4d901722d740c9808b15de2be4a0b855595e62bc452589cb15ea1dec3da8d1328923e24408880f221e18cc31a82c30aaa365a26cc0b91c6111ee05c8453174d097e7da8db70ef2353c0fa881104be0b041888b7b12720af420ec91f04510bb67498b1d1d9220a20c9c0b916dd05662518f96817302e434b869902b229b4349932501165844336963882b302e4b4b86990d2e004c00a8a5d008631c44d28693264a022cb088d0725164c8c891832f134102e60c980b9011616740ac8011113e58a437b87f516ba1a6434b869304b2452c39a885509d6077c98485212bd6166c68694192acd094e01b8e8484371bdc3a091da82b3022c2ce86f70fea1a5c349830305fe31c480287748173064c3fa86930116554c92b84c7032602e45ae86930116086c0ac82e30cda094c0a5866d0326554c10d8b5d017216845968ad31ba604146488abd065e0bb2129c7f524ae554c5ae8b1b13ae286c52b8b2315922c7c77c8dd309961364082825319222fdc23d8ef72c6a2acc54d879110ce18e41cf90e2829718bc2d08e171b3a3be46e9916d0d661ad42ab89b88173064c5ae86930116086caa9844905c619b44e58a4b141e2bbc5758af115f22b0c0a58af51c2e455c486841d09b623cc05c85dd108a35942c08aad26322a5410e93848b03022c57a8b5d158643f457c40b9820a02e40dc8c91191e2ab220eca0f1396176c2f088451aca041438e8bf7047a2a520a5c08b0326554c57c821b15de11243fa866d115e0c840a5841c843720d404581932aa61a4c10d84c7960a544c6518b088437086c0c986f70fea19b4814914a8437064c37b88350116554c22486930fea2d7433689cb1496283c5778aeb15ea2be4561915704b2452c26585db0bc23594082892f17ee0e5c5568a950736086c5e7447b8b4202bc88580910b7612ac50a41938116064c2ce88ab2339064e3a78693089219b40c98aff08f633d43f588af0642052c584841d907621043bb857d083911ee045869303262bac5818aff0e9e2c041718b052ba22de49ca87791b6e21f425a881102a2097c15d8581249e2f820c9c4c703250676240848725a64bb416f819d085d)) (q (ReplayFast.packedGroup 6 0x40ae3db8b38a0532c446db8b1286e71cfc19482868123024419d83bd205203e41b9804f20561cfc8fb502b97161ea26d4d33b2655024619d83bd06f20ddc079822d1b52023e047809081270ef47d192ed197d02460498091006540a61de837928b647f4806c54d0b9d401687693a6a00314f43b64ff182ca189a7eac79d0b2e20e27e1d2d3087e12127cac18f25dd3e36128873f1e893e2e1e6860110c53e1e39e963c9eab1f9c3f280328c23184436e4f53844217d278fcf1f168530ee45e8c090905241e61d851f0d22187c0cc87ef0dee3cd4508890716c250627a2c6f722d53c860458afc9e1329f454b8ad900d62baa734c08b1625390e0458b149b5f22c48ce4cfd859a0caa671d15b0c3e18ec35092750a9a52ea64dd4c92722189a624c3ad1ff52f7e10f800513660d7c0c58fd494e32334848848d0b7529b61ac877494bb4b149394a01910e0bcc44549fd8e7a1d043204989879231224c0c459006525f643d865f1e4925e61e08c0492af15342e3478786f20194aa54547867a106c96a8ee888f722ac0bace671cd23a5c7c540438ef22b82019c0131f85005e31b80158f0e21a2009c47b008200f4b068017002a004c4c080330862233ca9a91228067005c0098015006629b4021888911161ecc336897d2a1a00cc5368017002a1bdc0ba410186c60d7c0c582cb237502ae02395a48067005c0098015006611ec4c04033808243e401e960d0026005c00a803313fa2f7c891839f1f164cf4975832f193602ac08088cf1f164a6499e40ab917a3f3c50086e70a8d00ce7c5933d002e005400980ab140211ec991803288f73c8452e847a8067010487c91231a4a00f4b06839f002e00540098979006626048e388cf1312222246ac431183d1d6e4238331066623446c088f70fa61c6a055c0170026005405585ad008243e401e960d1f164cf44bc89571e4229749919123073e3fc4423847b1302471c97588cf222d11ee21d875a8157211401e960d1f164cf400b8015002625e44ab80ab264a42fc2d485a708f619ec2ea955888f73e2c0098015002e02ac99285a70b524cf401e960d217e21144bc8957111611ecb1244c7983203c223dc4d51d8a1c740dc8d808157010487c8f8b267a00f4b068015002e004c021897912ae00cc7908f8d19c636bc2fb9625227619b464d80470746221c44587d321b6446c784403d807a326c7c5933d002e00540098f5308623d52037c8cb1ade1ad201ec03d264a2354263403d9f86174c00a8017002601bc4be80ab1c8611ec39f8329007911ee79091c510d631d44e091c68157005c00a801317be22f433e857b1e8a11ec500406f9d3e220c02080ab2c4a29b426a8d43020219f401e832900dd00f600b8015002600f452e828d87620a32020c04114e233f464d404194e2326c79086030c1201047c3874126c2437a020cf8b1f2a005c00a801300823e1e5388c9b0c063e1a7f8ce8f10962604196843b073129c600a8013002e3e5400f8fcb264a25f4045933d0ce229c44434feb876a3f4e22383969f973c8452e8bd51f9617f43008015002e004c8268f95076a413c1cb832d098e111c352859d00821d048154fcb802e004c00a8f8c9f873e2c99e4c0b8e86302a7cbc73d1f953e567908a5d11820ed41cb844717e221d439e8f952ac23a7a7cacf2114ba0ed41cb844718862f5401594809f17022c74f4f878b3a3a7a0aac0f703d6055279ec8bb1e793d5e2d386f510953d5600b80150026222c629866d1b5e4c92784d0031c2e3c2481c90b711e5185e2e3861709513d462e6854b1d393c7e0458b16978f073c5e381209e372bec3178b429e1f04540888d01007d3b962f581cf2bf53b4e0458ada9d53188448f8ecb14d1037606e85b89d370cec1e08e131832095c6cb4667916e199a738c741067631d49a293429c472bb425d8b171452388c6754e55819e03e42dc8afa8ad715acb1f49a9883e26a2723c08b1626530c588492f94a6022c53746678c0e24bc69093272546152c3334e458986152c2e54e2f8c063d52715cd231c03022c6844df18e7a2f8a6d5c2051b2d36a637c8e62895b1bec25680c701264b1a6cbca2101823aca6c9d2f10c46189c2f3857109bd36360458b0c9b1325dc9264d7195fe16845774d558e7a46126a0d09701162922696c77710d5348e7c58b429a132c5c683c781162133c625d8ae699ab2bb4588965515b529265248aec98071d0c6014cc3916e509265fd4e900ed31062fc8e451785303e04b81cf194e461a5ffc5cd26be030400d8bc32a9e17c25f7c6072d192f863c68d4097b71ddc8e14bc191422c625d9c59d16312eae24684dc974f1d0442e4b958dee1d049a14b899aaa16ea5b7d5f70a49137e0e786a0800f23744b385a11ba6176c742800709bd2d9e146828b064608da075c0eb17bd2d7e621817896bb117c60c4b59888a0fa25abcb17161e460458946a18d42022c3534a698a9e1992524c5a115f928f6127831d051928a67898b16944b4bb49b78076940b52a458549e5845a092414549c781161a8444d49b987420ccc51e49a59b821ba47408d4b2a9a2e224d1c2191fe21b94387498f8ada15e4370495d87823e8a497c0fb078e181c961815c923f109445b8878921b04449a948a1877248d42ce489d867a0de493b80fb05ba01da448d6711631223e426946890ab) (ReplayFast.packedGroup 6 0xfe08c803ea0c70c1417b883a883722ac70d4195867a106c92483f7018606542a34e1595563b24556496f853224d44b795229303260444c4bc783de23142444a59867625ec08b8eb120c5209e04a8a588d830cec1c98c4b03820d722b5c33b088e0e442b584eb11364cbc3f48e1504b6079c10284872796234c41386570dbd15ae2238c910676505c90b910d0d121b1c36286c1295a2f1c7a38d148abf473c8fb442f85b227521f5c08b15310a8e54c842f151e0e84539839b011603c4548834308760a8c0878392854710bc54d808b154e2a3c0788a9108760e6c1d08a7306863fec54b8671243e41cc1f5934907e205ac0b8855f24762a7c922957724820c9c15180331eaa534c18d80cb0ad620f2922c08b154e3bb454e455f88760d0c51d8c932b363ca45528a9f0dd2157c920d5770722095c15943eba0e610bc0458a8f01e22a4421d839b074229cc1a18ffb07f64b4c20a8aa507d621aa353c83d08ea20e21f5c3eb0a3248aa1f5c7770116187c313863b0d4e15e41f5877124571e0454f5073885e022c0788a91243e18ac9158aa51bb610bc547808b01e22a441a1843b243e48ac552839b074229cc7fd8a97154e2a6c4ff90730c9a4adc54a5073885e2a3c04580f1152210ec1a1934902d6487c3158a9b154e0e6c1d08a731ff62a5c3388077064e41cc23f522b9176522290fc42f15362a3c1d08a730736487c54c808b01e22a441a18ffb152e48ac5528415141205ac0b9924525ca2e1c920524581162a9c5508d7b153d49065b0923b9dd6107ca69522b885e2a6c1cd8a8f074229cc54c808b154e487c0788a9106863fec54b8671154221447058a9d2aee3ac497b83910066043c12b92b329a6328c315963f0e9659a285dcc7b112d10be547839b074210bc45e8aa5118a2a844588aa70c822a4490f8a73068607bc8f883fb08224b4c2098eb125ee0e4408790bb02ee48ac7888a9ea45751b4a9283431ed6530285dc3f9041a0bf412d91fb0dee34b485d51f1868611fc8f882cd07e147c61a191f1065510be53981ef151e10bc90f84870906487c16b89b525fe48ac44b8aa6a457487c32091d71521487e223843b154e190454850fba1f62752217ca7303de10bc9158489064e487a915ca7303de485c91d80330b2a10bc8fe922b0862111c22e8aa719ae4fa2915ca7303de48aa91dca73085e07bc22284832457121c16b921fa8da2a62217c1ef242e487c9158033088a044c241848705ae01440a981a125ee10ba915c1ef2455487e0f79217243e00cc915c59524561b7a87dc42721f548ae3408a98a443220422e84c4a43f07bc2228c3b0cba1e9443b521786424e021adc35b0b7547de2758ce8a3db111c71894cb112e1a3417d803286d71ad41b586b2a3a710948e3c8bd110129a643d8a6910f147165578ab10ce2022c55f433f867e0d0404751bb81ea0eb41bc44eb8d1a13aa347c68f15f543e60c083789bf3226444b94e318f715e4350468f81162bb2046c741011913ae347803286970d2c04743e989d64c3463d42a987d237e487c83b10517094439f8ecf25e207347109335262e1bec39c811d021e4c3402782a9046e0a2a87cc3e91bf2094439f83ab18ea4cac7109317021e013c82e43e984a21cfc37c90f90e7e094437c87351eaa00741f451b9876e4d621f4c2510e7e0ca41d88b67088a0dcc02792c107d146de00e86fb1fc9039e09c813b0162039a8d1c7df0fc200ca7cac0df07421e3c8d185bb195a21247ca51a381be0e844d9870913720d9c0c791bca33b1efcb05880e896723342598b7ca30b1114019516d8ede15cc3b94f438fde3d0a8b5c3b11885459e2269244a1cf181c87349e98c12214c2e9833b078a1094a05837704fa09dc24089e917a9457e5718ae723022b7a89dce2316251a7634e8032a2734b4c45b92faa26f19442ce5123a5a60fca88bc67722bd2e4629d8b91011d0d761ae81f09c230abc70851138fa610cc4444309918a4ffa12ac03304aa0aac3f883089dcb1be427385ed0d0e17c477285eca1bf03ec32d85caa1af2a343db8a84a1774cdc3b680210a2600ca7a3c2dd046531c6b3495fa94db1bdc3f68a6d18e127d64348b42921b1184995417982f254ac37b89f482f31bdc1de837f2176078c0bc90f70a871fbc3f8803282f342ec0f181ef077a416c7708a250a860dfc10c92b9283252bc048877702f202642728575011e3d1c514886921ad05e6a5783bd0dee00cc86f87f1063a093c10d967d055a1204463808b1dde05e43509355121a533285dc3bd20b63b84512854306fe4ae4a0c86f7217609f413a90f9abde36a287bc73304ee1cea86fc6f721be59f401950bb877a11fca5790bb06f1437e92a82ff087e00ca86bcae71bce2be285dc4310dee0cf4ab392550eea1ecc3f688891631419607a940aa0b70ef482d90651cc53a669aa873329ee58da530d3550e763a64530509780ee1994191962ea0cb213437c86fb01d6339282dd05b067631d408e934ea0b731d4995940b13d303044f44e9983a23a62827c6f7006659348dc5033909a0cfc1a09446a05f1d048264091877a0cec049854d0a8615242a795b901221e943d0842506ee4694116808f0df212a42e3804f09ca4d548178a3d006640cc9fe904d916e3072819c8bd03ce43dc241502f877a10941bb8219234a1d04309921f2051))) (q (q (ReplayFast.packedGroup 6 0x74c7718ffb275e1ad25c3cb8716251d8e196832f159e39a44528b3d087634cc20a887f0ec61e84b0c8b128ec70b4c3bb8291065a4904a5187629cd310ec20a8a511b7221e22d7c84510d216bc3854db98a9e120c240819f05b201da6c9c6ab195f39a49d74a6d8dee28445364bef909a0e54108928696970be4987414b9402052a087cae30d56174c0918a63144e043c59493a917dd043e7228671076600346578105021e221c2f08b4b0f6636e2657cc43195e550a6bec113021e4ada695c105110e1ecc77d888e9a3b2b8c9d48b290d56174c0918a63144e2fbe589808b167a4ebc35585d31a3a17842d48c9727da28040dc8e84801b34ac0068d9296bf01448f54a6581ee19442e546d38da637f200fc0f928750036303800d21ce007c07b85cb0ca22c4a491d15b1245003630388b70019248e6b690cd0ed9007e59d8d2b00d22ca43738ae30c0e00ac58f8a65068a0d1c00f8b5f160a2d9c65d87b3162635b4af5892296bf0d14426802b0e8e01a4303811720122d3c6208bf7285e3ddc25192151c6635f2532c84f1676181c5328f6116624fc48c94a659d620f345f7810f14ca4ef45af4e459cd22cf2695ce45157234ac6908b129c8b34ac3038e910df22d2c5f780ed1c893a460ac8e69167a0d3471695429d0f020404187d49a5734ac45b8b3b14c2230c58f8b0515ea311c25d8ae29a5729845828fd715ea2b8c25d8d2b1676311c31e8b1e9a5734ac5898fad028934ae9398e691a5500360068b129b671104241411182224c5a369c3c70c024a8c33386d31c0534ae59e95431a562c4a530c3bb0c0240245a784e91b420744530884d20dd36866d98da094c318045a784e9201207448378bb7068a0d1c5304dfba672111439b8c71071e4c826d0d3550bd63b32483c1d12ca502362ce808d07aa241c10d80329b2716745894d6387aa1d1a5f2cbe51635083e1ea874300e2180c45f886300e20f3c1e2820e97cb42745924a3d90ea0f5248ac5f918050f561ea8071028a1ea451e80cb01160514af287fd27e224545b38a051afa485251ec3b9028a01c41ea808b147a1ff44de8a0516cf541c5a6cb3724ea2cf251ec0710c0621824dec5f925c524560a2808b168624544de93b4922b245459d49bd828a2cec596808b168619b48c384cb19110f56038874102b2013c1ea8d9f078a1a0a486c84d1bf62d2a341cd0308d24caa256d1b716cd0f56038834182b2031e957804f0bf21d040634237885608dc03a923881831d041dc80c0841f38bcaf2864523bd056630383cf246902363008115137901c6038859d011a01c443a859d0e823ccc0ac884d1696043c9a541598b3a1d04045967104a246dc1ea83412bde59943a0825106821cdc0ac8fe480e321d403841038e820ee45cf804f0183419c0608d02818f0ee412890671a0646dc060c2d5046d01c6063859d0e820f2c10788010d0612b475b83cb00360064060859d0e8259c40a2823700ea01c448585250206559c0278a3d211600ca400c8c318651a0e10783cb018e0064060859d0e820514128834726960a1c91a89ab046e242c6c944ad818e167434884e91b41083e1e5859d041e11a4256884d1d9d12b6063859d06831d041a39342841f30cc2ce40c78b3a031c1a0801d041e16745a58741011659c48e483d598fa025c04a8800868300745a5874126aa2d32107c59d01ff183495740c78b3a2d2c047808b0b3a1d041ea824b0e6a200417d804f041e4d0a060c59d0e8237c491780c11696243406386830c19031e06080c717ca18a2063c59d1be21d0404580c7068201cc07f84ac97cb022c2ce80c1030212b400e890d169648bc6f88741028a3b5474c860c895b37c481984ad011d24361e2859d245e1d046cf8df10d861b340279099011e187c1a0c08b0a2a031a060c3410032358c2ce890d17ca030463a490d8b3a1d044868d9e9ac70f1403a82311ac60d0497693b89ac701c403a80ff14491c961d7833b173e3acc4278725254d05160a2928b0ca619245c38d63116e302416c83b5180b122424081c31d0d05169458653170e3a442ce83bb1ac622dc6028c0928b20b642448481028a078c959884f0886077c1a292b78636023a959c84d16dd4abe1dc9234a523094439c528b84163a442ce96711ac622dc765887b18122ea431395671ee2213c5b7c3b52d362fc25a5c6f90df6023a256c3c51695031e063969f095a2dba93bc4e71ecd031e2b988012bbe0254063964ca4eb2ba47a78b2e9d2349d445b8e90a4eb193cb235273879e2e9a938d5b1113149962fe8afca4a733ac57452458f8a547287fc06b153543ee561907394ee2b040358a909ceb39d45464fe18d3643fa7b4c7f30fea00ca70acb1d0ef22c7a4c1ce15157111be105860308de217a105c20b248922ce7f08a72905b0e4c1c88f690032096a367c6cf21f5082e839820b11660ed44c1882d10ee18ac75185b6905b1e944168c0918c61222927c03302261114487420ba0e61cf44c18c290e8629244599023249e082c558524f930641cc56d8743153221141128bcd248b260c668cc2915d9199603a80710cca3342632cafd18ca2ac291dc4bb15bd260e839873d1166260c2ce4f099e122aba90fc6f92c990336066808e976b00cc35087eb1769410622584848427066482083f304260aca839c8b317e1046656a832f157d) (ReplayFast.packedGroup 6 0x3f41cd93f11be250c49af81432add4d7e19d8bef109d4456130922b07364fc4a47839f1cb223047ed826101fa4fc4915948f073e3964460839b222a07829acc78115e546163c08ae084c303f41cd93f102de2a941308abd29620e7c72c88c115ce44545e68af89a93110c8c24d158676570267cd33b17b12fc6aea8d0884c309847008b4284c303f49f8839b04c22964584833b1d623d540b7877717e255dc60c83910066041412b95b309ca33e457c80f9144133e667c9079164533e61cd93f126ae143c67c8d0897e32b9c584833b1d623d541cd843126762fc42ca93e908ba46949f38af897e3314c5914a5994b23422130c0fd166a2cb41308bd90862111c94c8d2284c32cb41cd80fd06762a941308af9003e03e410c8bfb095651ec6844261965a2b9c2cc8261215107862ce8d0881fb34549b0922b073a523c1d18e5907364fc43bb936b01fa01d421081e1239503f668a922b26c20e8c72c93f1073a23045f8839b1fb6523c3bb936b1c2650c419d935f26b23524413840f01fa234a9b5c443088a00cc4608fdb28620cec9b54d1587364fc43bb8aa515160e741d18abd1cb20cec6f888c118d2345499d844526d7472c6e18d5308b64f2c469845d0b2617042e193dd0aa1370e19d8dc30465472e4608df1067601d42108327279635a4117835d250e00ac6cb4d1595162a949f883a31cb223041ce8abd0736345421091ca9a2b2a9454583a31cb20e7455e8c3d1c264fc44608c1d18d20e6c6f8833b26be4d646a48827081e345407ec5f9105a03f4684535f8056384c6a488d2a6b34d7c915935926c31e04542535f954a2a2c9acc3a31cb2384c6a48d52a6af23149768483090207b41938076a6ab13ac44d4e1b915e1f8c70d5353a6a6071c00c5353aa7e071c00d4d179162345a9a7c5f709d217b2820c1e72081490e6988be1044e1c4a64bcc970fa2490a419ce21072112ce03085390a6212cc8248832a68b12ec422870f1a220894113821f204e237c69885390a6616f428280df00914d0e93781dca67b17fc5a753358fa22ff2996c73f06524a4c41e88c51e554bee0f788c5131147fe38391fea34f1d049a18f33068a0cec02780c097a7180c5e941df8dee077a415d2fb105521563018c24905721544159651159d20ae569882b194511de1d7833b02b2181c7eb91a700a211dc7015325875e0cec1c88bd5039a46b298cc3af0676095c98c532386764c765cf884f0df2023a98cc39117aa43ee0e6812088df22d4237482ba1f62b0c015882aa62f1a8c047482b90562b3c41ad65110a920ae41a8ad521f62b0c563862b10562b24563862b10aa2b146bd8acd0dee077c7d9853b0a42354431d86a0a1f716b487d86ab25f654f287dcac91186215487d84572ae216b4986c72518394c2629d833f109d44de06985ba998b182466250fb959216b442a8aa9226e1d0487d92ff8c12230c66351379f9a2b2264ac11d18810226303808890ab20d464a8ac525fe2b2c56a88551386290c503802b118221d47eb8ac9152229dc9b48ac0992b32545634d4d8432353264ac8550bf24bfc018885525fe082c5698acb0dce325456687812d264854255870a992b21542fc92ff26121bf4290957b226e4b147cc8c9523464f7c08f8bc2a6133ecc079811d076a4a1a97fcacb27c62b4c97dc177158d4bbe10f8c0723114bae0f783b3090d4ba6aa68fb8a5c703cc42752d58c9e4f32966cb612a154b1e2b282e911e508864bd90c9049a0882961c329115e111c64892b91972070498e52b9888e559295bc63901b94ace31b95e11b893e3e91395828bd719b42f58f8f110d4a9e33b926f0d69351633b8d4486730e7c19c836306ce46f442382cb24054a2e1cf90490e1e4e6c80c82cb22e149d619980d906c5301e4228849180d4906275889889674284386870b043e12ca91cc6f90df65422907c1cf266d47568ea85f90d41467659185891675413e373919c9353007482747e1811626a218cc7e1063147ae04592e89c1f022c70751df84161d1a8e4c851119d13be0e584ee88ab0d1422a51bb867e58ca536c7ed14d9358e6b195d499b70d1466d519382da59b28b3c33b237544e689c9646805f022c0174e279c4e0d2a624c34322cd2f6619d8c48868f1fb45ec4177a41e0512079c34502ed023e079808e82cf059c047416d82da023a08ec11d011d03a6074808e81db03b4047417382e6023a061c0c3011d05de1a3808e815f02bc047401b803605da00cc01902ed048600c8120a19b2984081ce7102054276552931115cd42665458aa526262b9a250c099012a1a84250508b9162399c8fb4fad9f5a2c62833cb1316322c3ca7c8afca0672ac43208ac69fcb00345434fad96262c3c5868e0515b53dde4558e67112a22643f9844b00813d864548899112e1fd42754e399c723dac0474ed58f7a2c3a5a5c4891696120a767cf1b16493b365a194f31111077e0ef8fb3011d3ace56a8afb151a2a9c55f839d01be372a74cce0b0cea1d4488b4e91901e1d444438d3711113a1676188f282d305a40474b878b42313a1a5c34906951d8e3b18ab9170e0cb421283770432211c4e2887e970f2e1c3278b12970f2bd419687631572339431580cf2095151e0d18ebf0c9e03cc16785468ec70cb41978acf082a10ec5048d331cd222f44528b1f0ec618ac5c382cd08fe)) (q (ReplayFast.packedGroup 6 0x348c26888870f66055437190d12551055630288c50b2e16543a4805110760c9c19080770066073c0aa44d18eee3df446281ef065226242628d48895b12b44328d090cda3df4462885102161ddc432808b2baa1a143408d2300660c846dd883a895b07bc7be88c510a2042c3bb8d07011657542568327100a20ec18392ea895b341c04588651a46042c6658f7d28da1b7c36e85970bfe01dc9af858102f616845c38df5270111ae95482d084f31fac13c4261ac563f8474b8fca83bb05cc06641d789d622520a0c7811599042e7be877710ca46140a081d726be38f46918a591cb2042c0ee81a90cf631c44458df5086206e42d085e126b23424265864501960984019914b095a48e42e741dd83ba21943bb8f7d230a05040eb802d028648ac9af8e3d1a461e54085846b291e17248a48a4509a235f42048c1310da19b482289531115134642884d10cf2317c88188cf086e24244a84a458f2a011c2b78d7d09a2305c281456f8812036c436818919dd11ae3bb8f7d230a05040eb802d2456219471e8d2302864d7c08581dd0f2a201c1d48a451afa01742359361008e38ac10c8fa104de00e47d5446b87520cec3bb8f7d230a075c4328e3d1a464d7c08588c51d6207bc63892172b8600cc23586811a1111ae0f78f7d118a451c36f86050c5657649ac41dd90ca1ddc7be91850282075c016814324564d7c71e8d2305c607740858a01210219b410c8d091826523c19d83a91c564d84758803318e209842ca856f019611aa715c04706760ddc66983fb019e21b46afc1890275304e7be88c50812349443693590c5606240c682d119de4d8252cd6511ef907760ee948f0bb30894840402d8e7e00b419483870df23b020eed35f0f0221945008d0902161aac171807b0f2a3df440389df0f2e2df448b897503ba4a0c52c9361008e176252cc33b1efa1ddc75895a300664d648538260948b219468484d1170e305c2819359008e568c9b0472f8aea15bc30f41d790ca38ac0eb84e701e62914397811f07320944915872b099605048c280f3023e0e6411d839307363df43bb8a591d624d8252cc04704e24a24281472f8e5e29140eb84e701e613a426591851efa2194849803307320e44171810514b2045c1cd873d0e7e4d8472c922b008e4c4c281813921b614cc60b8c128e5f29140eb84e701e613a426591851efa2194397909300660e641c882e3020a296408b839b0e7a1cfc9b08e592456011c989850318be222c09c85330376304e0c28d7c8e5f075c08f872e948b4ce40eb47e79b2204741c786f90e751cc6343868b00650e1e39f929083af05046c891851efa21943988105023e045c08e93610df200b439d914b2456050c11d8387071e00cc023855304e204dc09c830b03a60614243847f118a22bc1fd93911a4621b40eb85390d5e28046be473190ca17d43988d490d223422398c1410bea219425690bd1a1112b612c944b22950506256814126be139c0798730895b3df47aa814126be219408f84ac8e6321947be87e31a463d540a0935f023e1ecc3988d5f073112b66098d08828312b47be81411be2523c43287e71eaa4e44787882b0686113c6848171148a47ea256cf7d028237c4a478f55230a22fc5e98c3300a24e740898609077607940ad414190ca3df43f18d230ba63d540d487b3230a1c543c087971446297c6bb8889110e4e442188d090cda19e49428acd086623dc5fa81410e7e09448dc932b0762013c2564141886610c443281a91efa201c9158143119e523c7d5814126c2011c7fb539da6b248ac0359360a67711148dc5285868605c48ca946d0c4544663c087951446297c4ef8b7115994456049945b034619aa85ec6950d2200ca402c83b1e722012787c8651a123c3c1a686ab011603c2801c781164d3c3e43a8f7c9c7b21947004de1811616746f8967100e23406078882a98e323147aa928518e11cbe273933901e61cbc1cc4c719eaa00cc190883a94b3139c274811f1a020472088c5f10bda04540888c708253139c2748f0e821729649c895151c2e400c08588cb1bc1042e52c85392a2a221c31a8de101061f346278c6d09a2277c2d485e10f2e23ac88c89090252042a6f0c8871402222c7be88071afa06e476287810f2e277c6f04d7d8f021e5c4944261918a1654a4f868121a214441304a598ce24e42235c8c52bd24344130c07728da0c220a1d3f10eee0e6c07e9115067638f47588f5502863064abb83910066095cad984e51ece34240658d7c828738f407e911514b21ddc9f891151c7a03f4130814306763ac47aa933b08d64e4c2238d2308620e6c9af888b18a6342433690bd03de4e429c9d2ed08ba536a85ec33b234a35a49c983270b2a51b47a0446b84c2050c2238d23222a10c49f880fd06760e6c462846108d6469485e9393a6b24d7c2d080510c1605740678c5304be16ea85ec0fd222a296471ed11502860cec07e839b27e21ddc85e8bd912f6498c1028e3d12f62f64931820519f20cec9c9845d06ed4e4e3a48f38a17b380485e53918f022c7285ec26126be348c9c89359190216042d08b871bea4e4c85e9380a7274d642c0935f190221b431c9380a72309841cd80fd222a0cec00f91a504320fec07c8e9310da18ac9c7c5cf271712ac38753818f021e5c52f8f8f164d37d633d8df4a6bf1e045814143a22a) (q (ReplayFast.packedGroup 6 0x2e7c5d380c18d060302673c4b50e1d030e061862297272e4c6ac86230c4e15c40194b9382e22e4a20bc7b71ab9043e1d9810f160a347c80584cb0aea35249b38da10476320c594410f87662c4c0458b3d021e105c58f8d1d04a232d41cb8d2b19fd105e0878b1301162cf45718a63144e0ecc35586050af6568c20b810519ce01144438a01111644c421881b9072e569412893a8882f2cec5718ec51652270420b8efb04a2221c3d990b527ed043e589808b001a2ce41d98aa100a2043c58f81ef0c0a568c0ad815d0d962ae408280cf087647c41cf85dd07f621241b04cef8c0a2c14676c1170ade402c5fb868700650b5e22383b303de4bac24182d7065626d48e64b4b884a2d2c1bb4c85901e206416082e916f53116072800525b5304e19d94a097e34c4c6229310969303c4b38882a94b32cec9188b3491534604587489999b608822a2c07725521b642a285c69013006c1a5430191520c045f44453912e225422984ea8603111c180468d8976135471b84fb10121c2a180c5fd0c1222a47b08b4914b2225c609889929c613ac34683010686507c95e4b4996923d840458c8517e22b6c5878f4f16212fc64548bf0990b022c5898f6101162c44676808b190a2c3a676c8a9185532161da8c84999729fc06f8aec990b1c542fe86030c12321412e882b110635040458ccb1562384c19d8c3d1b56234a665c6ef1d1d321604596051531304e4548d7924812fc696c9240969317f47904a59915249c4b3c84ea92a32ae44a8878b10d61014651912b110603c452c8a8f155616b4355878b147e26fc55890f129ce14d42c284cb0e26206413384fe94b32ae43c5886b080a328c8958883218a28fc50189bf155a18dc5be8ab10cfe17b42738e9103be42ba4a8c78b147e280c4df888301e217dc2ff8aad155629d4688855512a24702522c051211928d644180f09313550c415888328861e2c32089bf140628fc55780f1225621ac651802b080a2ab431b855524163fa43a88e8492a3034c61347c788f200acb27943110ea1cf42fc8e93105a1f1c54e8a9f15262a5caab8aa68f8f11e4015964f10ea50c42fc882d0e7a1f1c5118a5f13be2c9c5708b37163a2a149b48b02905b1cf446083b5104e5a1c96b92570af2137a3e3d64f0e7a50c42fc802b0f8e20b49038abe921f10ec8eb482dac9e1cf423c802b10ea23041da8827286217e43e38b2f15d22c2c40284452396370c6698c8504762f549928121011d201619d83b51c2620b412d82051e9603bc58c47c7876a1f1cb01920715691f1e1da87c7203a580c9038aae8f8f1f1c56e8d7715b11a9e175896e8d3b41b42e645818c6a21b22b7c68b1c0d0bc638e82f10e3115962fc8861193a0eec5ff41e181965792044c58102163df443281411cb2230414681e10112523c8c285650bf2180c303935f27221354787882b076a4a3c21d88271c3a243a2b2c86502823964a188f7c811302248c2447991823f5a044cf7d10ca050472c81e10eee11e49b08d090112181c0658b4888f3048c23c44d18bf233da23cc865028239641e081e1051a3df446085810eee4a3c634936b06760e4c2fc81051d8a4d7a0f0c8650282396408581e0851b21940a08e590216078443281411cb20a340159390851b21940a08e591c7a348c7be88c102161ddc3388d0926be408c80785f90196055667b8bfe8283219470084d1051a159423c93610b0221940aa9391230a1e546918bd70cee35f431a8f1d226a21b4a4781410316518c72b9358851b13440858e930b0221940aa9391230a579c3ca871909a638f46918bd70cee22243c08d7d14be0a32268ce3d0b0221948c2810b1d26348c99a858110ca05549c88e171a46042c74995e719964e0423c93610b0205549c89185111610c488c81b906863b141d98ffb26bd11e60858e930b0221940aa9391230a579c4288ccb1efa1ddc3c084d11c7a348c2b788871c2e222c3d993810862446493783430d6e2c442be95d50d4e20e441e83f1064e0c8423c8a35056515be2c0886502aa4e448c28e3d1a462f5c3c084d114be042c74995e710a2332c7be87770cee34249c095d50c6a076489a886d0d72062c2be856f0f6620f4194922b028633b22b7d5e712a62222268c58102163a4c43293351a46022c588428da26a254a13cc69b0d3905564328e0104f24614085886502863a4c6918581192e579c915815526c23df446286ab10a21e543bb80470e920a341858fa104e208fc26888390f66221c4448cbb037a35f40298bdc89a315f4384901a851b05549b0810b1d2621946918581192e3df446287950eee210c41d88050b2e1ecc1718307110e22240de8d7d0ade523c1d4935684f309e40f38f7d02aa23142688595009e00cc085886510a23df45f883290eee418c14645818216400a268cf7d06522194462885102161ddc5f8884284f33df419488c504f212b61d8848684f310c47be88651a462314428810b0eee22243d98bf1252505567be88c503de12b49ac860502aa11ac1689147064e18ac2ca827909a235244c444d1821621447be87770e9221b441d880507f60c1c2424279895a4d647be88c502aa0b4430291470b2a18ac2358327282e00cc6ed904082ab07bc7be88c510a2042c3bb815509d60c84224898904f105563bb8f7d021623140f7866d095a4d64302885110ca) (ReplayFast.packedGroup 6 0x2cf445f8c2518de2eca612cbb30c12224459e8df12c7530766bc886c9123201c0f088910cfa2d0a448c80703c222440158b190b3a1bdc97f8e631d65224644888070c0630743a38c24983b565c0f0485b83ce3f0a3f8cae9055a5a243d987f128651ea646180f08a471dbc3b985730a45183e1f8846f889e11340194389967a34ec59241e188de1ea43078afb0712180c461885b03c22c62237c60f15f611bc1c4cb37167a0e245a18b2507d62ba45f9c77b1a752d56084810716a92d2e45b83c1084a1ce6240848903863c0c0f8460f8b5a39e21f5c3eb025a3f321f5c739025a2d2c1f5860f07125022307c8ab298e4a021f5c60f07d645ec39c83d516310fae09690e707d528e6047837887d71ce409683eb2d0a2a321f5cbf30e7228e41f58aa697e71ce47698ae89473183c51c8739025a1ecc0238bf3183a0f6455f8589078230f439984cb0a0530f642686fb0df2023c34b4c1d811623a45584bf3825a2fcc51c87391e3e0e743d98a311056106c8298b3696970ed40968c2323c61ce49409408947b0d2c427460f94721ce4307808b161e28e439c860f01163a4251cc7391c8923a61e092808e7328e42f28b4b1675179651c85e50e72550c51e8b128e7323a46e545e5910604b464e85e511d204b460e83af067628e400694a30f662c1498c8d8f0e7209446cb8c3d0862314c64d4d8f947223a4582812d183a58b42658e6b1937230c58f48e99472003447494a3025a0f040278c1d0d0636b2632c08f144123a651c8883025a21541ec8b3114c6278c51390af11d23c645678c9b16252e261da8c22947304b45c48a3921ce58b251cc7b70b5a31945c48d8f14720d346e595409473220c0968a39215d31963db8c649b1f16b45c487b716962cd4304965928e61d725c4c12d0f6e2e2458e918b1b1d372eb38889a9b1f363cb1687b71106435c5a58b35215e037c588967110560f546e5839d153d363e3db812d1712215458e4d078df21bec0474b8991062e2485790d70f6e2d2c59a8d07153e4fc44358409080e2b843db8a5f13be288c3e187c520fe19dc91489289a0f528c096804f1a0d2e263db8b89153e31961ea8b109713097444190d72cb2011c5c44c05861e1e4c6b94b898f6e3fd4b2c812d29460f043d98d8f0a06132c3998f67109a1bec34b808f097658b25a5c1451137226c589485997121c3a096c12d028a2c4442c812d028a3ffa44dc7b716210b6644f8301028a477c1e28ea90c42247ca908ebf23fa0b64602485990b204b43d9844716d11b0619d86c1169611141ae4859825a0e260a28b18825b226c0458e2b1d0a226c04583892b1e4fc43a087b715c62a840968b05240e3dfc55c84bb15ea17e4703412d87121edc44d812d159e326cb38412d87121edc57185d31136022c53189e3144e1f34ac786e927e21ea442c81e107b24ebc09648598dd23444b1643899d0a226c04587a90e822cc459a8b370f8a1f0c1c48b1d03c258b442c92ff15092166b38882b15c212ec0458b37153e297c4ef8a23008e214c581867f20ae132c28048539ab618dc31c8555181a23cc7f48ec287132cc444d808b166e1f0c3e28e85166a1d045708a5f13be288c3d480cb27e21aac7fa88690c5652dc90a8b030b8e19c442c88530c0e435c43583fb0d6e41fc0e982b90711226e5888b171d0a1d0454c86e915b63a5c742889b1fca29fc72f806915d9226e3d988ab06021d040918b1320a6388c5588c650ba60f04455844719224c6444d81cf235a46ea74bcfff16313a16a518e850c1e022c74b460f8c1e2cba74bcb0f1d231ed45884e85a9463912715d4091c562c6273ccb3715d22cf47648afa9c57022c59e860f165e2cdc1ea8aa7028a2d0c9038dad215d38766518b429c0f022c0a283af0f520f5443080cb0b8e19349e582191c0e183c6d694a3165d381e5988da51675380630181e110c136b6991956e99371d84716834301162cf421d83b523ae084464d86f92cdd326e11d8b292946497a3b0c76117872e4432696188ec31d8431586450c9e4b143268bc303be03cc64d95450a15326ea788b3a9787022c59e85212bd61ecc443866d275e4ab45e147619f6600343b08f6b0dfa14ec29095671aa218ec64d938d1c5e1a823b0c0f3109e36b43b094c91bf7173c95d84c29b5b36b46e180f31f66022c59e800d242a173ca64808f2a12147caa191270d420ee48604dc383be3ecc045915b098652cc64a80751eea3dccabe4b9186863dac5c84dadabca180cb474daba7c2023a6d0c08b1afa322c6518c0d0f1618ac8ba886b24220fec20290c50676368459787c30ea2528c1d48dab0a6a36b43894dab8752022c5978a1f14b635847f481a91e32222c58d866d0a7654943118d491a2a00cc886953e9b430cec62b8219279135f6a798b2c972338b47d98b9102e6312431391b50066458473c45e5818617946be4d8f953e3fd4a4d45e590ca21a49f885f92ce217926bec5fd10ca17e4695d13b15b517962fe85f9018a17943dc81de8e6b3524abb80328e4b029c07845e58bf217f406287250bca1fc485e853b03bd1c962fc85fd018a5a040ef84e71429179637b873524ee1ccc12b85e529de424a061c5fd0bf23c4c062862b0c02040c6958725075e031419d81031d364ce46fd8d491b1e1be434b8691018535e61fd8c129a572d247894d078772))))) (q (q (q (ReplayFast.packedGroup 6 0x34a463b859d0802219467186f7290934a643295851c19338e197840118ee167469490fd19c62484200886507a24844a4287770fb64412694c92118ee1674200886507a248443bb90fd290a2bd437b87db11821cf488249219a5231dc2ce834d21fa2bd439e8f33124229ec6c7839d152934a663b859d21fa0ed4461832f08022174671c73d0e823f948a88aa098ef338c6948c769b1f10041978361179e0d345189021277534a64618d291e661cf46bcd0fd162534a65768401065e29fc665915106c22a641cd8ba699c72194642ca291c1931de587888308020cbc8c086e7109629245768b1318ee2a6401880c31c1931de112903106c926be04081608b3f1c143c58a270b3e2c12488c911149626bc5338c8518ee2f3c10c8c9d044a28ea64ec0310e860f2c19486071d6d321687e8a6298ef230463b8a6f00564a3c06a4c7780d221d451b839d147526be200832f135e033c1b083a1146e0d9410c839b219e28ec428891114964844436877701121e2c3158a630652294c20f81b101da09241434c258362294a4f9c78b103126be4888a4b080221b431585cf09563fca488ce0d0b5a18bc52b8a531222299c2ce89af019e037c51b89f3147628c41cd8b5e93e71d0479949af8b5a1674200832f06ca089451d820f12671bdc8d3491194a618bc52b8401065e488c51b89110b42499c5274911865e1004908884b12220364382836492230cbc425921100f601e402989af122224cc0b0820129a926be197884b13e626bc375918911a122860458a16892712442494737917a3f3a366c33b12f6498c7fd431b8116077443a808b03ba0ee41ea831b0e8216749628fb30d9a2afc3278b430c9a18acb0c8e0d15a91b36118833b06f618367b5808e8637022c0ee83d5184a022c0ee83b90b3a59c445086f723b609445d386cd25c61cdca2c84e70636521c8dc860c984b022c59e862b0c9e38725c7c17307ed27d663b80328ce721d40ee41d9804200ca0eac171171d06c639f95d480bb2cf41c48b250362309402e8b3d0e1612ac386821914de28cc40c880f05d2075431581890c621adc58c8afb0cda549c48c8abf224e08942fd8311161624dc33992c683ab203c40c82e900ba1c3410c8a6f13de28cc35c86b303b2075431f8a8d010e2d4c49e83112406087455f8425077e0dfc07c8e5521222bea0d8cb3d0e1a08643858b2514de28cc4fa80610a4e14d4297905103561ae440c863f03620ba4043893d0622480c9e58abe93eb2cf43868b2514de27bc4fa8225190a30962c48ae893eb1c3410c8389157e2466212886f86764f223ecc52129910e2659e8b430f160e2476789f487132cf45a1878b16822c9453789ef14662ba42c48389184a2afc43787d9270a480c6b38c848fb31e2c6b982e90dce1ba46518a2d0c6634c446d8b7b132e309c48c82250fb226e4041863f03b632da612cb43167a1e2c5748389164a35cc6128c9d0dca1ba459b86a3067638e264ec5d305d22cf42c48b430f162c6453789ef270a1c2c6b382c1095e327456a913522ae2dec4b082671b42140c38a856309c1327610c959e984b2d0c59e878b184a1c2c255843927f930965a18b3d16321b9437386e919462cbc59b862b19c64ff2437c4090c6a21ba36ac43d1a1a146436a4c138c761a8430f4b9d8dda2dd619a884a942b094414341a5a5c239ca0d0c1a503423fc429080cc92bb55dcaad8392912317fc2b74835830e062c09d480581da1732397c01d0dfe148a358c3b117ee0e4c85e8d490e5e17d22e0d181162d15962188e9a83bb077455f8aa715d222442b28b9d151a1ac4597833b164a0f045d9895d161613540238f790a06140459e857d0956082c46094312c9e2d0c41388050f8e35242228f290fbe4e4c8e58c1300ee170428985508d6331bc6f881e10dee2c945748b3d0b124b7c5a1878b1632213c6ef833f0a421ac467193792acd1ac6326880f0f6630e20eecb9d069a58ec0ee81e104161f1c5a141dd95d215945858aa711222e74546822525be28546948b43193a0e741a68047164a140c28084ab184a1ddc6bc866d1f621ac45e7813b0272449441a80cf020a0a9c7138b751f6607726bccae90aca2c2c69488910aca2c2ca1e85e116323e9c71683431722041437e85c103b930965538c250cd22cba612c34d184934a626584d51f2e2cba50acb43073a011c5928b3d0b1228c458c882b1ef214142818b2f0956132c37b8a15147932765538891164a2ba42b28b9d151a0e74a188b3d0b121e2c5188b1910563274650c7471941327643286f7193a213c962834b101e1eccaf54d0196c24b3a64ec6f719c6171a64dc7e129324b125cec56511222e74637cd4115f630747679252984b1bdc4488e2d1a012e767eb8891118207845ce86f716323484716943c973b30947eb45658aca2e7457d8fd714c2309687388c10e8d2e762d68bb30b5a22446128ecf21da4efc5a18b192ce2029c5ce882a984b16b4448820b03c22c64b38859d014e50f22b2c565183b05dc58c45658aca43b42b288911d9e2d0c57d8a8d0b7a033c06f8c1d157d15962b291870bf217c408f83b52862308c0f08747266e1bdc6c8914b023a561c58c45658bf215941da94310e8e308a2b2c565093a17e46948c248acb15942738155184b077c0f045658aca1d1c0aac5f91a520552448c02b1122) (ReplayFast.packedGroup 6 0x77411b8abf0676024c03a8b1906362e447b585190d46023c52e92bb1b8508de10b81e125be2d0c58c831b17220c6456a4217842e18046374217983a013c57d8ecf16862ba40ee815f0eba2cf20afc3cb11820ca43a18c0b1d560a3c102823681032e4c290834a80271124009808106322d048678aa681030a1c0af802712221004197921110da0b2429c88db0e0a244c4258217010200140fb8324850f112487e8013167a0c645a08401065e21b489a8183208a2c941ee83a108624bec546421782be56ac0fb8080836b191416841b18c0a17fc9fc41618b2a451a009c03d0026057c200886d02c206c4ad581f72422057c19787050102212a0d8c15f004e4844200886d0a720b244888013007a058446d894712060c64091832f119e1c141d38361109616c43b44161863243f459c840110ca0cbc1a683d102f618d40c1904516420f741cd88c503de10c410b403d8026057c200832f069a4844436862b007a058431a8d250306411486783dd29aa0e6c151843103ee0ca427e8a1b15de42540d88afe82c34844200886d0a72057c164802712220cbc46d89130e0a212c040800503ee0f841ed408182be4844164840110da14e4488802711de24d446d8913065e352ca8d80bd02c202040da89c6807b4844009815f21fa0cbc589803d163e0a1c2d687051096499c9e84287a1fa2c7c51383d108920d343659211080221b429c815f0592009c488832f15ea43c40c194d519de07dc0d8c2c9004e352c382951b109624d42d485a711b100f687e8b1307a211241a686cb2422100443685390c56057c16487770026009c488832f1e3a34c410f93f70b3e107c07981170d61004e87e831908020cbc0098b39150e0e8491182868027004c01e81b1080221944368a290b5a29fc1d082879f26352c49041b1807a1004009886d2422057c044874d03621c24143862f195a2a02143c40114f60e847c98920836316b418c801324221ddc200886d0c56022420f874d007a03540d883290a72057c16480270432244419783b101e60a1c12480af124227ec5408f1d043e1c1447588d11096169c53e811d0d612486908840110da14e40af82c9004e244419783a11e2e236c47790f1122624d410f951b1e32058201ec31910ca004c908840110da14e4315815f05921ddc0138219089224441978b15164226bc8518f1d11de24d44908aa306520ec414382491cb2087c6a5841f2a3602bc01e4a1587622852490c34d04ba03c2009c15f044a0c644908a73176a2a8c46283b1002524865398bb5080221b48678c45208a2482622c8c5069a0e6c00982a292430cbc488815f004e100443692110a721c1442582c90d5624841b04a738d563114867831918ee29cc0d88a7e98ef10041979223190931160af831918ed2ed6355815f063231145da8c77962a26be0d889ae976b0c649088c77176932160af9211059210044368539004e244419783a121e931de3bb95d51e6a0222622c595118a48443bb88390fbe02225dac15f24220b24200886d0a72009c488832f14fe0e8491190f4935f0894551431f80a2054a0d9c1ef03662f1a009c3291a92121c0f38013009e0c7a0d9c5951e72210479d91fd036513f646292ea840300fc019415f865e10041b2886d031a484429c877709fa009473d84490632244404482010b6202dc4d780e507420e745158b41154644a47c68b2b007a0f747f486bf21e100f646d89130c56057c8788161162a1aac0d4841f0c4646d488f86a1007a04745fb49af880221b490885391222240c89488da87c30f8421a816084030cbc200836510da06349088539004a39ec18c8911109608041d080d11456309c72d4201865e4844044874d08020d94200886d031a484429c802512220cbc894918911b623bc4898903126a3114100951a89fb0cbc2008365004a39ec87e831912222ce4513921110da0e8429c818d011244a43a688db11de34c44818935188a16c406c84fc84033494200886d24220cbc2d880d9109605840da95ab191e26bc10049c7a07656aa224c895116247dc224808b162222544588e668893022c22484011e222c4a224d21108921d3404449218b6243c2224c08b1622225445687dd03af225c22481d6912b022c6bc88af011635e490880890fba1ddc0ba889489fb309c42543199242484404489b506321ddc200886d0c5613f47ad4895938e225227ec301114e13f43ee889708620744ad582910ee25a242b8921517690c664da8319163226d443283011909271e44b843103a256ac35082910ae21dc24dac08b12430c6433990fd1679241eb3489068fe7225cb4387f309bd0cae242832b136a026404a89c686330c640158920863324842008c770632230464e8e7b19c64a3c54d4ce3873a444264ec219044a327454d4319a42202243a6840110da14e478e8c7712422444894831913a623bc46d88c1126a240c6718219044a327454c4ce38b5a10041978e7b06ca31141ce928f15310c669088089080221b4315877718ee248419783d1083e338c1b280cf0b9e3a7406584c322b60c64a59807300ea304c94e863b0af2215c158968899c748443bb840110da18ac20f91290e9a14e478e8911065e009c10f88ef11b624d4489951b1f6602bc0b08081086a0a6cad54c779242100487e93f70ec22c4a490c92121fa34a4460892121fa)) (q (ReplayFast.packedGroup 6 0x19c40d98a4f149649a43178e0d1485116e0519514836719b4338900682631c9c0968a3b0736028c09881b314d60cec52b80a1014a116c315862f14a6292c6f28a5f0d6e19b411b445b8146447452b41b38652502c21288bb235e1224222933e826329bc0518a57025a28ec194839b067606cc5358919084a419445d91af0462324c6a492f30b2604c20d9c12d147606cc2188bd92656206a0d9c0a1014a3fcc62986b90956293c3179327149504c6428812d1476309442140a38736028c0528131146e0e8451f81b308b6205c531445b836604b451d88c50abe116c5378a6b051a15aa2e4c7e51b510a3646283291112221c2188cb90902079c1fd91a3051a21aa2b5c8c5025a28ec2af8a6f08b629ac19481b3111210c49ab84810b2e0fec696883e836704b451d81b314c61ecc523833b013e02947f985030956132c1c3881b0976292c2fb8cdf0125116e4628329123210941188d6913aa07b464991d2836704b451d833b0f6606cc0b08a6e836722c422383ef26a904c60968a3b03de04c45318fb50f66058453788b1088e4e0c9aa41618f6604b451d809f014a1edc3de8a5f14b6094437b88d882ab1bdc128873b13823134097806780ce03ca098c39b10a204b451d8329118a4bec6a48c25036502fe07c80bf04624c2a096c12d103605545338131074628dc1cf8a3f073624bc03c807b00aa01f40298057025a358412e897b022e2f6467c823b17de10c46b5888b1112297c33687bd0e52298c2ff81608263097409883a90b9104c640a8a370146027c0aa8a670ad629ac138823b210e0864050890f1486433c51f833b07220e540828131019e116a40ac0a3013e0554533856b14d609c411d83b3102a293c4bd9269147e433c5214815825a174c40d456ba2f228fc212809f0676421c10c80a106ee0df41d680cf168d0bf61d4856b19d213ac0f7921682ab05544d78a6a82ab0554531807900f6015403e805300ae04b46b08727230229ba0aac8c1025a3fcc40d84ab204605542ce8a5284db0cf46a98e13040a096c04c82fd0c1d04b61368a3f025a45e23f0c8c11fb509b619d87e0825b1f844e387e113e6299c13688b7025a29aa136c7e113e6299c1cd805500fa015c03d805300f209b44948fdb14c60fac3bc881493e70e7c4e3c33b147d1f8602a807d00ae01ec029807904da24a43f082190dd2271c6da8a62938f271c5358cf514a5271e02a805700f201ec03e80530fc208641368da512511f863f08a3f138e299c1cf9178938f271c535826d028a294a40ac0a3014a20524e3c7e104da28fc02a807d00ae01ec029807912521e044e38a5722a6292c05180a50f8e27ca4e3c05500fa015c03d805300f209b44948781025a028c05289c713e7298c1f58814825b09b41cd839d146e2984527812d25fe295a096d1531496439c0348e6d025a35dc53749c78e7a027c0508f3317a628dc52580df02751f8602a805700f201ec03e805304da27cc53589c71252352c1fd8377019e027c050839b0fc12d1e09d8a3693e727cc4e380cf013e028409d8a37084a39024f9c39b084a0dda4e3c9c7168e29aa4e3c26d06fa0fec044886a84db029c1364921877e07bc7014913814602944f9472994ae545488e866d0c564c2452940c394ae29bca8a911d0ce2030c5274727910624ba136c72914d6028c0528913147e1c9c7a2823b04d91fc647a935284db0894051809f04d91ca6394875d935e299a394c72914c6097405180a50eba1fc440c85c90eee2f423f8c3a3073e28dc51f9065084a3c923aec6f70fe20e7c3ae47f1917a295c3948a6304ba028c05288190b921ddc212887f0c564472394c72711761bdc3ed879b0eda20e429e8c091e791c9e39389c714cd1c9e49087f107361bdc12e83a3073e28dc51f842528163d9419d837716c23ac403287290ed61c9c9584a73884a4b7c48f88b7281629a40d191e6938f24844d7c17714a5248653587f11242299c1cf80a7147d248605180a50e7a244e4f98a62919f22d44be47f184ba028c04f85c904e2421c11d82190676244c53188cf06fa1fc41bb49138dee027c05287db11b344fc39d48cf8146029421289f314d5217637b84e70e7617b490785f08fe3033c04f80a10fc304ec1df8a368ed71bdc39d933707291ca637b872904ae096407580330a3a1db23aece63147d1b5604f80a50a051b468b183108d632d0ca0d85b28ce7173c25589a28b3f21ac5e585af080a100c5ce933289fb0cec94a441f867e024a1f0ccc1047a320c2b184dc87bb492c35a43db83ce1b441a4d1a327d10c961df8bc686330ef462d41d583aa1bf437f8173064a0c6494e92c525a647aa192c6fd0dfe05cc426876b0a324b4c1fb41d5864a1b541a485190a3e4b4c0ea8032869331cc64d432586960d242908c9a83c30c8c03b41dd83ba0c940f082a91679085e45a885c83c3085c0ee8325100e24cc0f0432597662c6418dc2172bca191430181dd041e456ca92957b0c76552402087f116150c6663987e0842f077410b92af064a0c6433981e1042e0f6c58c831b2a4e456c30f86272af63dd40b58bbf1a0205ca1edcb190ce62cf45a1878b165e1b9c18c821706364642192cb2f0632085c0ee89bd0dce2c6418d8def0b8d0c6610b8bc103b90a1e0278d02842f077443a8216846f14ec30f833f0a32024a10bc21703c2) (q (ReplayFast.packedGroup 6 0x7c0d98cd280ff00ec513807f13fe0ca40968a1f0e7e0d3408d8a1501420824215407f82ce28ac1cf91488077282c03f8a03026627fc01d813113f504ce2bd8a2f025a287c4e090fd140d04c60b38a2b0af628bc8678a070db64bda03fca0b2282286c08d86d5025a287c04889ff00a200ec4fd8605124100ee01881671456450401c803500fe00dc4d3803b07464c4c98882710a0604e41608585030a15b208dca0b02ce28ac2bd8a2f0daa00d401b803b0236450450d81311426140428185df0bc212ac2c288490cda285c32281330c0a27ec0da8a030b9e033c989813713fe0e6c11b9603144506d6018857b145e059c515803500fe00dc4d38a2d07423c5c2b681388267450450d941d0da904c6505811b2282286c36a85f70262046c2bd8439145d04c636a8035007641d42e3411b944e282c0988a1b118a1b5401a80370076046c50985030a0217842be84ab0cda285c32285cf036a1b7c06789fb03a604ca08dca0b0262286c46286d5025a287c2fb82fd03ce1a2c36e80a30bde17b4954865b022a07342738327090a130c08d92ed11f2173217eca0b0262286c2b582fd006515ae36a812d143e0d26343934e85fb04b450f8a0b0262286c638873f13fe3d5436a85f7297a15f42cb82fd0d7a171c8808ed722950bf636a85f702ce28ac2bd8a2f007200d401d85ed06923b5c2e3862b10d209bc38484fe82c3505c019413182c2059c51586d50af628bc2b58a13006a00ec281857d0a0212ac01c872902620bf44ff875d0c5621a438493110e4e27ec9938a028ebb1b540b38a2b006e171c2e785fb019e4c4c4fd47298af628bc0968a1f0f661f6c4438a230d5a3a02098c167145600e401a8839107a0c2c234832913fe09c41cf813114051c9e0b38a2b073e42222bdc6d50e4e286c2bd8a168e4f1b5461491088db71b5401a80370076045c50985010a0615ac2f084ab0afa286c3368a170c0a191436d813d0ba11b565078a0b006a00ec855456d91b6451217ec12d143e1cfc88442d791620bf416b416782ce282a2b5c03700761784338816082cf059c50988a1146600dc01d856b0ada286a2b5c6d513f63fe42b546d5914228cc2b581671426048c36a866d0ce2285c50d86451c5e33348d8856a8dab00ec0b390e5142515b633885e08ad700d401d856c82cf04b450f81671866282c01a803b13fe15ac2fc856da156283a2b5c1670ad627ec6348a03073a45222b5c12d14c2287a0b3c1671186450450d4569881e0cf445c92fd04f1116e1db8cda82630e8c0984349874643244fd41b3819e04dc4fd41679182289a0b0c8a1146504c65ec89fa825b00e401d8c8281870cec128932b075631d4710923906f101f68e28ab280f70abc153816d02c6145c03b40799626082c58a40579d5e15a44204055935a10ac3b740539bd62b6a01ec6371f7100c602a805300ae01e403d807d018635840988a6b125e00c401e8166806300c45278a5708b6545201ec03d14ce04b44f68a3a806324bc01e8a6700f201ec02a807d00a6015c0618d61025a28ec0988a6b02c217f40188167a302298a0b0c13114d604b451d803d14ce0584531874311823e2c027815e82c301e403d805500fa014c02b80c323023582098c03d0eb90436218932a818704b451d803d14ce0ee45d388c3007a299c0968a3b255e24bc0868a6b1106030a086c12d147600f4533874123c604b451d803d0772299a052c5950065028e32b9172813f059c03b403d821a28fc03e807b00f2015c0298055013e0d0c521801314d6029452b867d12521ba47478131149e31840518a6f007a0e2c6a486870be904c62d08a530af6292a052c09f0686290c0868a3f002629ac0d9892e8147132c36a8a4681430ec414586f9268d027e0b08a6f014a295c0868a3f014604b451d809f014200f421d8d491486004c53588bd0262296c9a58105027228dc0f78a530c921a04b1f86df2b6615b42b48d908263043451f843b1486004c53588bd086204b451d83b10e2a3004531832902621e946498c091e7d04c66a48595025a28ec194844527d21314523881b176e264c2f685f7149500f60968a3b0762043451f813114d6244c01e88c514c504c60868a3f01460d240988a62869304b451d809f01424bec51b813b01be30a4525403d825a28ec489803d14c6290c1948481090e0fec96981e710d6165c3bb8349011105860528a57025a28ec0868a3f11620fbc27588b91c62290c0098a6a814b028c04f80a1014a05840828139146e045c527892f0ce21ada0b0c16114d604b451d83b1036623f453741b38262298c05080a5117606cc51b856b0d6d06ce0868a3f0146027c05080a502761adc06f866d149657d45294161825a28ec1d8810d147e028c04f80a102c228dc4888a431fb204e20b0c0a1014a1c9c53786b7223a06cc3178a4a821b04b451d809f014a0eac19d810d148e141425589931496469407c85cf07f61094315886d14d5043651b834d0146027c03c80a100a6291c0b089930ba604ec09c80e7016223fc08646b98486320a22dc671125d058651b80a3025a28ec04f80a1103643bc63a40a38146298c497813182c23ed2051c0a314ae04c451f83a1146e116c5358fd10ad702943368e3114de19c40d98a4f1496045c2fa84cb1c9e291a22dc131147e0e8451b80a314ae0e6c3938a6f08b6) (ReplayFast.packedGroup 6 0x30845898afd096207742238df31a761ddc3c58877162d031e03f812308ae031a03fc12304f62ac41e2804f00fe1d04341407f84f62ac4029862b161e1b9c03f947104324e3a03fc8c1161e085c13d8ab102462b6c16c8afd0dce0cec8338cbb07d63dac047824900fd0b6658780530c56330c48a9215162e2c4c2558e7684f7048c1a6827b018e2c3a13dc27b15fa230458982d9096353e410b427b998617e458b92af161e12c48704217961a0c0430181dd0bce22fc45a8b13162e46049578b0e80a7014c576827b042e2c342f3c6032845085e3048741161e014c576827b15b617f458986ab0796308457e94f9042e077458b8fcf0bcd182613d8c308bfb4a3c13dc8c1172209ea258d18105b322ac0ee427b916e2c5a10bcb0d162653e40ee878b1bd636c469d405380a629fc2588adb0976085c58682d9162e16b489d827b0c022df2258d0e115b6085c16c85ad1c450b6645b805314fe2b6c4288079042e2c3493991e5161e12c457e421780a629fc3048217116a46fa10bc05314fe4374589830103ba18241e78b17230248d4587405397262ac41e285fd162e014c58688b5042e217c4f4926480a72e4c55885fd162e40bc5c98ab10bfa2c5c4288079161e2b6c02981dd0f7a34ec3bb891e80a72e4c55880530cda17f458b820b113e367c7bb82d880a717f458b885100a601e22fecadb0bfa21d458945fd976621942d68e230bfa356c57e4bb397262ac4601922f162639845874b9381be395c56d4b9199462c4a5becc4715f91fce23d8e670602111c3f94b6996222c3458983eb17e5179e180820b088e38c45f48b691bf209e42f383051fd52dee58a8f4d2c8e153c21d913886d30cf41b4409581320254350432b888e36e41d8832a89df022c82c83f109de2022536c5710aea29b2216c1a3085a0de25b8d2d104e12db60c68d5e969730248e346c18cda18947d8427d84160ebc48c88b7169609f43604b55840a04521a2c06312bd04561a2811496a703cc08e9286968f303c6204a7192d20582537d2010d4929ae172892894cf440433085ca87870f0c9b74a6388a25a645cc4a5f811e172a52dc6f714af1fbc3ba4a5390e254c45b04a4f884a484a525c9410581291e12591b6941724040c24295852a0a5c5054a438dfe1dca51fcb090bee2c8a51dd163102128ce1f58a32946f02641d88d49191918ee11683188a4b0b1c0a7c18f0ad9007600e814f17f2148437e863b258a0a9ca4c82df240100760a7801d02e202541a1844f23f50dbe0448868829f05c40a795810696113c8ca41a19dba2cba0a7c14f069607440e791d9034218ea0a7c34b012e59740e891d90c761494039817107f2464c1068f2f02e24dec2e781cf03a2053c1b78396829f05c49bd85c70b9e073c0e888f9029e0e5a519d02b166506860b883f3232a146477881a100ed28be72193a494574d042f74a2780ca1dba511c2fd04e1287e3738af094371b9c5804a1785ea058250ac23702c1167e9698480806300c42cf41a580623efa01ac031006a0692509c03500624d12259c035006212ca507c031231d282e01a803116a9281e0189242870300d4018838090a700c401a8852940700d40188e9893ff00c49454339806200d419c4953806a00c44a949fb806200d47c749f3806a29c24e4c03500623e524e3c03117c126be0188bde86d700d41b549ad806a00c488b475b806200d43ad4007806a00c400349a7806a00c48de49a580622692080c031020102ae01a80310155223601880351119264e01893328aab00c42aa42538062094a497c0351ac924a60188b7a924300c480c4703806a1c0a489c031006a2dc2488c031006a2db247fc03500623f7a47ec031006a481247bc0311e1523d60188c5491e700d47d548ef806a3662476c031006a2f72475c031006a5692449c031006a224a46ec031006a343a1efc031006a0f7a46dc035184d236601a80312609234601a80312459233601892ca919300c46d148a1806200d48e8457f806a15fa431c03500622722421c0351a6d208e0188d2e903700c46cd48158062460a3aec035006241fa394c03521211c9e01a90268db700c481b46d5806a428235ec031006a438a186c03506191a2e01a803120ed196e018803520f509a601a803104d115ee01880351fd115b601890f08ad700d401890388a0700d46b74459806a3e9221cc035225d002e01a800a885700d446642fd806a234217ac03511910b0601a803116a509c601a803111ed08de018803511e5082601a803111b9078e01a803111d9021e01a8031010d06d601888da836700c447740638062018a0c2c03111d5059e0188b7c82c300c4698415780623602099ca9d23022a82017c645005d04c60f288bf0c12056c4318823039e1b8208dcda5023504b608d810b821621a208dcaf902de33c43874115872a43ec1c840a1839631ea03fcbd51c261164090405d965e1b9c02e403b83c604540ab401b915e3f840b04019915e022c1df840f067a306c220803b11ea078c00d801901d60de2037c2f519f900ee2078db2807300d45008e1700dd00de10c886e806b059c515812d143e046c36a807f140602444ff803b144e15ec517803507360e8c4fd833b003e3e8c10c8f291b4a288a01ac12d143e046c36a807f140602444ff8039006a09bc10c86d500fe280c01a80370752)))) (q (q (ReplayFast.packedGroup 6 0x2a0a219c751125a45d42198dc915ba2c6c407881129be161449444338ea23c6490d8237126e106c40888190f7a514a20dd2510da1104e5868adb161e2ac456385890f7a24b44438c010cee19d421982372a3a205c49b86d0809b3f3c439804d181211c421492df1852575428c929d068e383c7b88bee880329fc56383a11a7d0d9620a89cd18d618ac5868adb14fe16248ee4347884e11d42388ca886572acc55590b11a750756076804f04c62c6496f82631f9e1cdc61495d500ba1ddc63581d5084e11d42388ca9287903b61318737185200ec19580ed164a2ba45978b0b1c7612ac58c91f50c9e03dc5b081d5246e4b52195cb051a3a2c7a076c03b02461cdc0768b1b15be4ec45808deb196e062490588870f8a49bc28140ed8e6e03b406b8e0a827b06e44a940ed8f7a1cdc6c287bd1f9e30a4a7c8afd0c9e34ec3bb887f25aa2734214846108e2146494e8e0f1ee23f9a01dcfcf04c61cdc2fd8a53068e03b475f86610c9e21cc09e803b01e21d3a09ec2a72932148c904851d14de17b2076cfcf14a621fc2308471212900ee1a3803b10fe171c2e58c09098214fc0768e290ee500ee1e483470656098c39b8fcf1d7e19841528873064600ec2e280ed05422d6401986a527d63434a269209027a17ca150c4e31db500ee1e4924700760a8424e8b4e85434d0429182a1006635442f743478dfa1bfc0768a6710090cae3278a65259a55ea005c84706620ccc387800b2b910a963308ebf0c9e0a94397431f96fe2c7a130c6fd1f21085e18981b31279067e7908a048263242413840c78cda3ebc8478aec81430efc02981ef15da485c56d8051097642349ba8afd149218ac2dd80cf063e041408985dd006619b42ca8f4080a701e40508b17113e014c0988fc71eee031c8fe8c0917520d1c3f940c780f204c423d80a1162e227c7e38263018e0c0443c8a690f46067c19540a180f20c0443280a114522bb4098847b15fa356c56d40a1826201e47bb88ab018e014c54c8fd714fe0284558839d146220ac20d87ed0fe502867bb88ab11d20f045e280a10e8e00442258a6d23a904c606383eb16222c4c03c8301161a497456d40a1878222ac1808c1b117215a4050841a818f01e44038e47018e2ac40298a990416481c58b40c784162c5c03c88a71be22c3c56d80c714fe01a46fe8aed15fa3ab46ea8e3d0cda3dda063c07911d20c040298123105a01e4453826080f30d945898131042e2c342098aed00f22ac48f783c11aaa29245878adb0dce585a03cc0c7105621441b28079162e100419780531532085c5868de9073a4bfc53f4365900e085c586845708da46c41b2446d8262085c586878b0ef22c5c4678b1088af031c0ee805320650d9606381dd10561d441b280c700a607744039033042e47bc586436595fa2bb456d8131018e20ac10b8b0d03ba274c9058853162e233c66a4131818e20ac10b8b0d03ba274c0988b1706ca46c48f78aed15fa2b6c22b8b1324161d444294457842e2c341b291b115da2b6c8f78afd1186331453f80531532355423e8b0e86cb0d945584413842e00ac586436582622c5c063882b065e014c54c822507f6085c5868bcf06ca0e6c1ce80cf16be29fa098c217161a014c54c885100f2109433e8ab120a62c42063c5c107f6031c58b81311db22c4a098c5c108264b4c10b8b0d118612c4558845700a617f4304846d02623f547cd873d0642096c487413180a6014456d8a9923462094098885514fe01ac57646098f3a165c46193e92346079c35445fda5a61e7421f843d08ba468c2f3d3e90b2a165c42d80328b83085c58688c3076a310c21d87f1269112c60298217161a0cf41e0840f1e9655c48d8878688af031c10b8b0d1a12115c55891b119a9115e58880c7162e014c1e2d207153109b68298a98842f1aac029826d105603c410b8b1300fe2bb41e28a7f0c0e33da1e2c1dd042e2c4c6f88b0f00a62a6403f8aed0d56274c2688adb15fa3ec426a88a084db085c5898053078a2ac46f8840f087609b21e2c07f15da085c58988c11fae29fc0298a99073a089456d804710a201e458b89d322523c7469a827b82ce24e48b4421783ba014c40383c52066077410b8b1723022c3c56d959704f50f1656d858900a601440ee8217162e4604587807f15da1aac54c89d3078a2bf47d88d7717761f0c60284770eba29fa1e2c5890f16014c54c85f90da629fc02388690c56171c255850485b31f0c160427b900e1aac5b4421780fe2bb40ee88b725be031c588882b042e31a42fc8d7b15f9085e355805301e1031e4288b7a80ff1aac2d6807f018e2c5c10b8a7f00a62a641da8d2b0fc22b6c58784bb00d62ac4469821917f5085e0ee860114c2331c587918121c1031e03f80c728ae0ebc355827d23c5031e03f8ab115b6014c54c806b28ae29fa03fc1dd00a6214457e8adb097601fc03c820b29f22dfc5878b11018e1fec81940c78d5629ca03fc4bb188e2c5a029c0c710a201e403f8aed00a618ac45b8fc716223b2456d40c780fe014c51480c710022c3a063c07f00a628a418081dd162e46044f68b1280ff01fc53f952102b202a458787431626031c5868301116a17040ee40c780fe29fc05487431626056458780c703ba53e48c08afd19862c5a063c07f14fe22aca90407f818e2c3c03f8adb042e014c31583b9251e) (ReplayFast.packedGroup 6 0x27fc2da8338896309145fa818488fb021c49e44338752165c2ca8d4926ad0fae6d389d4879b0ca4b1743c788fe20bc24142a588f21672107ca9d1dda2a7a089d12902c1040e946875a80ff2adc06f8a84801b16b4081800d0dee0caa006c00d00fe044c1e38103109a16b4029859d041e079637d86f901d61a5a089c103109a01fc00685ad08fa1bdc37d8053041e0f044618d9716dd040e731807e81ff0794089815a811b00cc2ca868728cd01fe029807f001a16b42ce873d1f9901fe006830103ba16b4432807f00a659c49db898880ff003418085ad10ca10ca006c2a5001901c63f385f4801b003407f85ad10ca01fc2ce96711be220ac03880f0801b16b419585ad01fe18bc0ee800d011a040c43284551311040e4e0855a811b003423e833b018a07744438b8b0bc900362d6832b14c2003473880a707d607742d68565111100362d683cd0b5a040c2d681dd14c2003404688a88207040c19543cd81e2115441540ff8b5a03fc1e684b100a61f842ce44b180a62c7c25880ff0b5a15a42a38afe8ad359c4415808b0b3a023439245478b5a59c4415808b03ba1e2c56e825f13ae21942e98d5b018a482c31c8637111615ec0388a9b04461c4a258c5470b5a2b7425885690c3912c62588b1a8ad323047c380fe8a8f03fc2a388c12045151e07f8601079a151c6a38b248a8f03fc432888314c21ff229dc0a70b3903fe2d680530b3a03fc55980a7262a03fc55985ad02bf37c419540ff82be36342d681dd08fa014cb38882b0c82433407f415f809e2a0456e815f21fd148e0318d8889632bfc0628dd488fb16b4195447b880a15ea23bc8b3152501e6017830102ee01e222ad67100a510ce038807882db05b41f9402f854a00bc03c43cfa216236a1d7ca010581086e93f8d86805f086c461802f00e20ebc31e935c843700bc1528071075e2d22038d6710b3a01c40ef82510e823e345ca86f71266086c21989a9039e241c06443af805e16741e783af126601c21d7c3cf23de00bc2ce83af06762be4678947908aa4c6451080cf0b751156ab883cf867600bc2ce8df1054a2d0c5c594ec83e31b54160402f805e00ac591402f83e200bc58485f9286100be1e78b2d054a07c40178a8b168627ac2e9867129f621d44508aa4879f59440f84283982e08dcb0041f183e20f3c2fc92af079e07c41da8c230506139c99c872b01e60e42141c2a5005e07c41e78dad076a308c2fc8be915162b9c9db85ed0be2073c23b8455023a1be414180330d4a096430b885d2d150a0e37c8aa5008e565411d828288ef110c3f38d490fde54ca1e7c02b079d11d6a70808e879f07c401783cf154a1d0461980c1809e291c1e5874101810f3e12e82a5276a07c45a18851079e28cc37b8e2d1b5a115a236c4bf0e1d0f3e1528887168507c615281f100f10eee2c5806312ed07c659682a51afa07c43fe93b711cd07c6596802f054a1aacb0485f91942032e1ea89bd1f660eec64a80cb168e130476b92971dc207c451b9492877717e490a898b17fd02a619d8092805f0eec0ac82a501521d0c6be8b2d0c0e2d0c1e7834301e6118458b960907aa00bc3ec8e2e88c330b480443cf8776056459680a90e86181c15283cf2c123ac48048b4f0aea41ba1e7c3bb079e2c5c70095e51b8e213a1ddc3bb21ce181c1528b4328621184530847713120d0ca53890e88c300ac3039431054a11849f28d21162d11861dd82a5121e08ec9e28bc3162d0cae152859d00f10bee102825a856f30848f4900e85072a9455e94b1073a09ba062c283056e031417d88831bc23ec215bc0c50f8e0a0e15281dd050603163368f7703ba0adc3368f771f620314b38882b065637c4ae9432b8cda3ddc7d89671018a219421981de856f0adc19586f7109e0cec15b832b0682115e51a882a865720ac4418fb10cda4ec40779181275e2f8cae942b791063ec433696712c360a9c19593b123024ebc46082b686571bdc51e852114ae59f447d428391063ec419583eb050510ce3dc853a882724c41604197832e4d4a1b8c0d901c2285a1b2d1ad2a110cae58e8b030ce20bee15281dc856f0074b0d8fa723461e7c15395eb1c4e1dc45c78f2b2bc50a96045805280af0ca439f80570e6503b602680ed16c203eca0540ed809a109443f8ebf01da0b3c48c4195877e0ada076c04d06760134212887f1d7e198c13182a50e6e30a49e080ed032a502a0eaced51625065604786fd0ede1dcca2e857303e200cca9782fb06e211fa076c42510fe0a941318fcf18521194672808f0dfa1dbc3b993eb100502062128fcf067a020407689cd1d7e0a9c972819508ca151c67240ed867a3f3c5b087a11f4603ec049846524920194774404d809a105404081d51f9e098c39b8c290656198c75f866110e20a9c0768dc9111210c465992e520b2517440440ed98521cdc7e780ed03aa013420a8081065618ac589887115b62c3c53f89d306ca1ef46a2888c865730a439b804d082a020413189cd0eee3eb2040c64f1f6e05ac040919a809b30a40268b1318521cdc0ea8413009b0754076804f25be1cdc614864f009a3edc43f817b0eee0cac5908b3915ca3814595432b88ae10cc1958ab888af2b045678ac91c0a2b2a219d175065e10cc5718b1f150e2ca478c86bf0742444c8e192c9046e12e40b0443388660e845408a791c0a)) (q (ReplayFast.packedGroup 6 0x1ba46d28e81031e0b1caa6856d02c2182447b84b5066a1c0a130cb1712322c5c45e867d17a2293c16e8cfa842f21944e98b0d145210e20e0cc1908324d4c5ad413b80a62c540e0813b088e2c6209dc431008e00c409d81bb111507061d4833b0722306411d810526224c4c10c80cf0b62376c1bf413b808e014c58a85a50b46212401889d3086210ec62f8889158e02848968fdd04e223cc17e8fa103ea156a05ac137067602d44228a4912f6045c5ec823b1d6232442188b19111619b42fa932109961c7458740b5826e2bb405a813b016a0144029813715da0ea443289d30c5628a40f782d70a8e423458c8ac715fa2e1c6fa80a116262314219958911aa120a05ac053006204dc5768adb096e2a64028834d13a60fec207927910d62b1c4368b0d0c5618e416b908d16322bf45c38df501422c4c05a84332b12420433685f30412221c6ea87890d7504ee39085b8826f04241748109161a0ea419d8fa315322b6c09d821903824bb403b84fd00ca0b7411780cf026e023a0e0c053162a00c40848b0d15322b6c023813b043209bc0e08fa10a4e01d4172821913a608cc0f9821710d62f2c16184b0842f0b143c58216838320d42c0413b808e014c58a803107520cec4e9837718b6334c9e583fb158e033c293886d262604ec08286af19222c644458887216e244a0dfc3a90676352423f835d03823452084c3a906762a6408491a509fa0ddc06781be826f014c58a83a90062011c9888da504762c4437e8137020a0e5c6a4851d0ee506fe10c8a7f07520cec0298b1517e22b6a084c3a915320fec976840f158e159453f81bf019e2b6c29381090d5616b401889d3008e04ec0e980a31626303443681890ad9042635585ad006217dc57e8adb008e04ec09b8109129e21b20dfca7f0a4e1aac2d683a90062014c58a89d319a6086456d80471f4221ac43682c516da15b209eccd316aa15a2018c053162a0e6c09e81bf00622bb41308a99074629fc2b2c1ef0c0a0144701442181f24c2c21083c284c304f40df803115da1aac4e9833b0126149c130886910d6053c1638403158e2f2c2b242619eb604f40df803115da0e6c0298b15118a098458c855514fe0e8c54c833b08660ca4049828d1bca20fc3ce8b10898b0cec0498657086623148b986d9098a117c0978569986e297a262c33b01260ca42408d4912ae13122aac1ef0c0a028c70192ed1ca60142130c8ad0abd02863a882370aa900c61308ac7037e04f40298b1501420e8c2b48b13118a10cc2af8b1915320ca40df88c504c22b1c09e834d0736274c1468841107e2b6c39f877712d600c4587428d8f660a322b4c34d13a61e2c65186370c7230342d78b9d13261c22050c5ad037e04f453f856901422c4c3c5886b0c0e1c266f38ada81432314050456994fe098456385ad037e04f41a6839b04ba22641d28afd14922b6c4a284bb1b8a543c895856884c304f40df826107a20d341cd89d3081e10ec4e08b0f0e122c4c4628cdc8e131b9caeb878b1946315c4358639058e23da130c053162a2a641d1854714fd06fe09e81bf00a62c5454c83a305d22bb41cd886514522c3493c826085d30cec53f8b0d13a6518c07c93c1003e50b456392ed040a149c526897b16323ec470b912b1e3228042b541bf837e2bb44328a29027a0e6c43683fb04c33a8c2db85bd019e405c81841bf95b604f412e8b0d13a60cec0df8b1304c22b1c0499135181a149c0d9893d0b121e2c73e8d7305d20c420dfc1bf027a2b6c586839b067637945888f8d161e1b9c6b3825d069a274c0919463234a0e9456383fb128e44d44358797036906fe1cd813d06764b0c58c8709158e103c21d940d16b606fc1ae472b87e61c96771940c8e1304f419d8b0d0736274c6f2913522562c4478c8f8d161e1a0e3738c9713f5098609e839b18b610ec7a4821918ae2c3a09ec39b00a62c54558839f07422a6453f870915621a0c5868adb00262b1c9348afd04c22c4c3928b191f62314c35f8ec5140204f2392c343087622bc6218eb125e909869348afd068610ec56d8715100e38ec7a7906709562c441f7938918863ac401995b304c24c6a384c053162a0e6c1cf8a99074229fc0098ac708763d2458792fb16261c16373878b0da71c3435cc35710d5055633684eb1632221c44587b308624bec589889b0f7a055458746a98c0a33b2341cb0f1382187231ec2ef0e3d18760098ac68c2f0ca45e34573963222b42b946098f16274c68986e92a9a212c2d7814e8bfb55340a740378dce0fec2fe8ab1006e4e122fec6e70e1a1b9c5868fc12406101c20489d3043e4c042fe88191ae614bc0b08185120a256c25f848d0d7117f690189291ace23d22e0c1f516e107e622883430fd231ec26f81cb0b8102d643582c913a606d4481816712ea1aac2d086090e0a16ec42581f9016a264c2fe800f15b51826384886a8c0f0fec10c833b1c8118065a2863f1d76203a2fec5bb2a1e038a2f9cc4f256628522f8c38f1c41179695388cb12a500e6953803883870ca42408c112526070c7aa412b825623aa2eec6e719060bc45b844399c2e1acc434886d087214cc46645c5a17633a22e0d0b919920e622b9cfe11d4e00cc13c8f9e8ad3274c576863702cd016602c880e8acb2704587455b874641522a3c1ef075a103c21d8483118a47c219cc2250c62) (q (ReplayFast.packedGroup 6 0x45dc8238a9884c3274c315865913aa2bb415c84bb25de353c44941e1918a3cb45a5413b813e1ecc35581e11632221c1308b0f0fb604ea130c889037a1b9c71b8bd7192e23b20f0c09f0fc61f745878b110dde027c3d9810915621aac0098ac7197a4f4c38c8afd09a615cc4438889037a0bbc47641d7a70e1bbc64b92991dda05560de8952813f055458b86ab15b6027c09dc2611621027e0848ab102aa2c5c09d809f1626004c56381d7006223140f08cb304720ab415385950b2e0ba211cccb31dd6014c41c883f06160ca454c8749044a09ac37b823b0eda01ec1f9834b09461cea0f0c109156204ec04f8b1302aa2c5c56d81d72252231435589d30eee3ca4435886903da12141948a99044a48a46f3814e83af055458b809f1626042455881d70b2e4b4c30e41d787f6075c3bb815510d62c5a0ebc3fb013e2c4c0aa8b17006223140298b1502122ac435589d3107e0ca454c886d219e2b1c969886b0a4e0894894917106ce373438785b50ad9055609d809f1626055446281e10472075c3638831090908e60f0809f1626231409d810915620fac44087770f36324c58881ed0dd2121419492031531078604f8b13118a014c58a810915620fec20a8c09158e165c3d2883f0652431c54c4155918a0554604865d0b2e1e9436f8473107d0556462815503ae324c4188f0683af165c4628ebd169620dc9d94155918a0fac44083091925027e0848ab1100e027c58b88bd050a2c440aa83d1082a075c58c86e90ef2226c3868b7f110e087c113826f1aba1a9c5de415583c2027c58b88bd047204245588053162a0e6c1cf83a1153229fc0f7828d270605520f0c28516220424558826d076204245588ac7065e0a14588809f162e22f4403813b13a60784293865d0832226c225887d110e0fec1fe83ff0ab215ec217444b96221ba43bc8b7f06c21c3425589111e022bb220cc09f162e04ec45e889716310a1604f867d162d027e0848ab1050a2c6420c8a2d013d10662048ed8850b422c142409f850a04247ac8ac70f16106203dc2ad054e01ec019851323e6027a224c2ad054e06a4019851323e6027cac6441990d20b343de82f9ab2e2c3a166c9d3110e222479b8a3b05990a1640381091562274c588877b050a226c5168f111a2642b46de840905920bac79b82cd82ce210c40742c98eaa1d5c37a852b0aba29c4284428582762c6445888968473201c2be8239162e0a1458c82c9021208e458b82851eb22b1c17c813b0f1621ac1fd82cd0dee10646bf80768833152480042cd8afa042411c8b17050a04ec7ac8ac705f21e2c40c830b10d60fec37b880700e60b342b38c38859b0b3401982ad1f010be64548b1885d301dc01982cd82c64d22164cb1111363ad2142c239162e042455888b10892114c5634239917a15f4403813b02122ac411c8a991a722c64819841506860be41669053090a2c440f692e500ed08e616488bd027604241d881e1009e08e49aa82e9163108e61d881e100ea0c7412682390509078645e8c09187612040f681e085d322f42be8807027601d42c885490a7a0be4019841503ce4be4243889b0616205a164c8bd100e04ec0848ab1076607bc9758483187647b420a84270b22152429e8b19158e2b6c320831d00664be48dc8b1104a22c3c4488f4f15f90a3645e86590cbe275432e8427212d05560f781550dbd04ee0848ab1051a2c5c09d82c916261654237861c85930a34164413b851a04ec58982c9962e0424174413b851a2c5c09d810927d21ddc164428d888e2c6409d8431051a106458993e907d6324c60f830888330a342238b1908621064137c8bd04dd10be039865d11022d848568b10883322f42188c0908be197460f86de851b111c58c8431051a352217cc65d0a922202146c8bd0b2a16445898c0904dd04ee0848ab108d20be422e813b083211042258ac700661654589828d21fa2c5a20ccb19027615f422e82f908d2014c58a810915620b341948595106e20c454c80331d7a10fc58b90cf158d0b361858b131032205c3bb878b0f7a226c58b8b0f11021bdc3b782cd13a904ee22e8469021204ec589828d162e0ba63c582c988763d7a146c87b085e21e2137d0ad12fa2c4209dc2f9086204ec33684eb1f9104ee233846308d2042455886e10dbe1b3c58b801308762b1a084c1091626231409d855f163109863748d6713a62c44044836f1a9609bc6d2413b82122c4c4628261086604ec194828d27d22104174873f0702394c587843103da4a647948b108277098408486ab15b604dc57680b514fe2a644e984bb027625ac2dd950f001e034c4b9897511b6059c68882c90e1d0e0619483bd09010a361de828c85d30fec976886b0b2e1ddc9f442dd8f2a059a137cd110a4904260848ac708760702084c26104de2c6401882dd161e201c174888911161ecc44d81090cf62bf456d838126562f6454c8a7f008e06ea1c0c6f70886352499c8f431b221f9c7a94109900e09bc58c826105ba2c3c174888911361ecc3a88c5f07a20cec35589d301420e0457685d302124cac6d4809118ea024c05f84450a26048403a92550ee10ba61d4833b13a610c421a932b2aee306409b8aed0142154c9058033023e2bf216ec26104de460458c42d79162075c6d794cb0fee00ca137c261069a1aac137908b162109be4e98f1116fe) (ReplayFast.packedGroup 6 0x2c444e98aed14524a9c0508ccf158d02d60e080111632068c58b814116220d3402c80531f1a04dc05a82170cda3ec41fa861504b217b20e0c33b0752068c58b834d00b22c344e98b0f03822bf41468b191f620b3485f82171c1610e45008431026e2c4c3198913158e254c207842703520d7462c428d83462c5c587833b02822c44723828d1f6604dc7b5808f1c3251c2146cb1700b228a465141c183462c5c0a08b1100b22c344e983f5051a2c64723844719222f640e0811f14fe2b1c7b49135181a39fc336827905c609341b5813714510a3658781a3162e0fe4218843b051a2b1a1fcc1a3162e2c3c02c8b0d0d7e274c0e08ac7226a3c640be41a382822c441fc8b1303462c6422581d50476029c63f8b0e8897068c58c814116220fe458980591f62382c0538b0e885f02c421541a380b210940a08b1104c618844528a690346502a0a0c1412b9a2c5a0a0c05902821ba457e874d161a109448c821920521c3445d87771b16220458c8fb10c56314c35a843103a6312a213c40f067a219402c83bf28c60de45768a291bb910663c4849a802b18cc00a401b915e006c8e78278803722bc74a801a880312ec576414187ea08ec0a084cb04b23dbc5874259875213a4273825704b24ca401f8d1482830fd43a680590802004412882591632050448c842508324c3c589826f08370cec1d48bd9183211fc08f835c8283014c58a8059162e04dc789814110d1106602c83f504a22a6412b823b1176246420c8a7f1a3e199411944199232086421283a900b2014c58a8123074609ac185873888032c3c1fa823b16f22c4c1d48059080235ac9e98b190f6622bc712882704f1100608b8bd9192210c494c8b1887eb0ea45268b1904fe3524218833b072a22243d983f516224a6458784e90fcd0fd65268b1904fe10c41d4890f158e07545898d4906764d441fa8b0f07f20a3458b43f9884a3cf20eac3a9149a2c6413f8d4908620cec9a88807215a222458881d507eb13a43b5426da15a10c413f8ab104da014c58a8a7f00b22c34856843104fe2ac41d08dbd0cee486c4e9825d0762243c56384010ea208dc49b841b1022205c3bf845884ff0ea413f43eb8862014c58a8399019230641a18a991562472456342bf857e2eb41568278861b004458742cd80b22c346298afc851b016458689d3111619dc33a913502fb44ac4fd401180a60a34563834308a2313470d801114fe0ecc97b82851362095cad9874b1d49004602c8b0d00222c5c16686330c6a0a345638e1b162605f4558834308a2313454c8053162a274c174d129044a05844dc88db27090b361468ac71c362c4c0088ca3162d0a3602c8011162e2254558817d8676004458b828d10162bf433684471832313408281371ba62bb2008c059051a202c1668447114a17140088c2b038a2c445898c4b156205f4128826c82fb014c58a8059161a229422385c5038a312c5588afd03962824563832f1eae225c3d981cf0352274c174817d07662a6453f8401206a0c343bb877d10f20fec7c986bc859b0a34405805907360b3454c830984a20ba622388a51fa60b9e0e785c4859b01640298b15073e0e8c5588a7f088e22942e2833b1d610a367188059162e0b34128828d158e2c3444a8ab1088e04dc777932f15da2c449528b12859b0a345638e31149a2c5c0098ab0851b46a41a1845111722eb43fb8033051a26c41cc81c708e22e62146c343175a46a43fb803308a23bbc12b91fb038e0a3460c8ab0851b2eb43f18b1304a22a6402c91a90fee00cc2288eef03522c443d98b0d13a638c458b877b11b1078619b82fc832f06e40de8dd282771ef490584d519761c7c3798b70821314cc5d1409f8686183c0cb83f880b3042458c809f205a0162084c0590cda04ec589809f0f66042455886ab0d1213ac57e82e30ff21fd45878b1122ca136c829877929be2dfc7c4848f0a5225c44b4893f12e60c4440984f30b15016602c93f51631016609d8059162e2c4c3c581e0850b0ecc1a1895c80b3016445e8877117a01644ea842710f101663bb81e1162e04ec589809f0f660424558805903da2d8458890531b7a42b46e088110c7e06f4173847d0da101663bb81e1162e22f409d8b13013e1ecc02c88bd02762c4c32f89d516c20fd4588826f886242b20f0c13b1626027c3d98109156221a4516886b08120b3209dc09f02122ac435589d3118a04ec3bb881d04de2c5c0f0862b050a1b7c18481e71e523d545888e9310d61c3458792271b82470c0a7835317490a1604f866d050a2c643f584ea850b36ec04f426f903a207c46287a51926302432f81ed090a1b7c130c30703a215e401941e1972e04ee56d8109156204ec58b826f161e1b9c0f08a99044a098432c8bcd15d909860848ab103c22a64112813b162e0a14462888107f6105473d8ac683c304ec58b828504de2c3c37388c5013e1ecc0848ab104c222041fd8415158e078419792fb06c232ec0678ccb16c62bf2130c109156218ac32c828d15da417c53f41e182762c5c14288c5013e04245588d490fbe15e458882611102117c0f04285918a04245588053162a0e7c1d08a9914fe4bec0f7828d1a9248840f0426f813e04245588053162a3d54137839f07422a6453f844525f509be04f87db162204ec58b88c502122ac4130888116960fec20a8597158e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13458b80b51562014c58a8f1d00262b1c4e989c124d62a641748a7e8097013458b80b51562014c02c8b15006200545878a2d161a3c7458c8013158e274c4438a0100ae49bc80986b7196e27040c2880d1532238c5fa8ff705d2012a02bc059009a2c5c58c8a01016a2ac45168b0d1e3a274c02b845902ce18cc359405780b22c3458c921b075d004600881a90cda01640268b17006202d45588b0d13a6004c0a3822500ae2c6469a888b210244a478e81b30e2d051e05a8ab1009a2c5c0098ac7002a2c3c4e08a98802319b402c801100ae2c643528553002a2c3c0298059009a2c5c58a80b515622c344e9888b110e0bcc00991291a6a3c7456381b3133a27049358a9914fe481c17487d48023016400a8011161d015e00a830c809b00545878059028e058c57e81f9009a02647bd404d802a2c3c0a3816315fa07e405a8ab100b2013458988bb00ae2c4437481870d4a074454c822518521c3c2008ada83a30ca439f8f3a830f22ec0a381d1038a061c19484ac830f0054587814702c62bf40fc80b51562016454c80f124062b1c3bb8efe80af013458988bb002a2c3c0a3816315fa07e40298b15016a2ac402c86f70fb61e6c8f080571e5615c454c80f11d3e0e7c563843f082a08e2026c015161e051c0b18afd03f22c6405a8ab1100e013454c903320a6061a026c015161e051c0b18afd03f22c640268dbd02722c420fcd19f04f1058e0a38015161e01642e9801180221a7a0a3c14715fa005458781931632013405a8ab100b22c340b18849065e314c0eaca011bea313c4a94163802a2c3c0a38afd03262c6402681d5162636f458886f703f2105421d834314120fc4775807b02c636ec3b6416380a62c540ea8b13002a2c3c02681931632051c57e80b5156207e44e08a991b7a2c4421d8343082a0fc41568a0913a61ddc5b081631c96480c019910b108a154c36a8a011bea0b020fccb131b7a2c4400a8b0f016a01645869033110e314c12887b3086242d470f80c883ab33440a38afd009a3be426581d513422c420eac015161e064c05a80590dee3e343ed879b23c203c46c8876f158e01ec50441c180c2089c32183630e1a0f3c4bf41a388b2069435b414780a62c5405a8ab1002a2c3c0c98b19009a219402c8b0d13a6051c54c80f1158e49ac0d1880718522bb46658e4b10920ccc8258fbb0671068e02c8015161e02d40c9804d1632051c0788ac7162636f40c3d5971621051e00a8b0f04a22b6c44581a307d6013c0a39008809b005458780590cda064c7d8804d002a2c3c05a8ab100a62c541cf83a1153229fc128811726ce4ce42fa404d80b20054587866d03263ec458c80b51562061c56d900b009e068c54c80f1044a2b1c0268c292051068e00a8b0f00b22c3409c83b104a22c4482e8b13113649720c3c18716222bb405a8ab1002a2c3c02c8b0d13a61ba40d18a9913822b1c56d8fed14263a3a0d1c6e9044a301c387927525de3704aaf89a6832722948cf8c791301061e3368015161e01640c981871f61064e3368015161e02d45588059030e2c640268ac7027203520c3c8a51cc904e637b82511e86352462680c901e6047c99b934c809b0be400ac04d0876005200dc677006d005600d8015016a2ac45898aed00b22c340298b1513a600d456d4015802a2c5c00d804d00b2199445d841514d2294479e8c632826084a00dc015162e1c540768015162e01346148b130e2a04e458c87bd1622006c9358b79047609b209ccc29082a098c452844114a221e475f86610cc60b4c277404d802a2c5c38a80b500b22c3456d813915da01345888c29162616243da887c82732b6c25d8059161a014c58a86e7158e02d455889d3179a089c10f809f11be238439386db0b6d027e3738bcd044a12ec04f80490742466469f8a12813f1b9c5e6821f044e344425d85050a0214cc267889306e218c450985ba806b12ec3738589179a470c1128227043e00d428289c90db64db200dcb1900b23ec47054015816a2ac430e8059006202d45588b0d13a6005400d8b191e3a1afc69a912913f6059c33b926f12ea222c21881b906861adc2c68ec515fa49ac53f813909ee011c6418e5d153100de177895280370054589801b115e0164723925711721d340fc4015802a3b6405a8ab100b228b404f87bf161a274c01b879110ce061a01bc059006d061e0b388fe813f016478e8b0c802b027c12e8015016a2ac402c8b0d030e068c5168f1d0325068e2c3914c83273ecc4e9818512520b943e0871b0de20bf405783431ed5061e3c58810802b02d45588059161a274c5888b790f6a0054aa38a2d1e3a29aa04fc0b5156201641e88b0d13a62a640c3823d047e027c58887b5002a1dec34981511e3a06cc0c9409f830e08ec1a1843b0e2a3ecc04f81a307323dac08e41a3868610ec02c8b0d15fa35dc58c81a307320b9c674418796f22c447d98edd013f0d0c21d871500b21ecc3de8b19175a225c0c381a31bc61a6c156809e83470d0c250825b13623ae41d98a62830f10ec44b8bad0686310c1cc847104b60afc04a41378596252c4b9840b00be062c0c38136806f00dc8e14141881e0cf41be8379077a08ca09bc5bd09760f7205ac1a3162e07040088b19016a2c4c0a0813704a24cac0ea8431059905060d181c100222c6405a8b1300b22c3458b921b0282) (ReplayFast.packedGroup 6 0x349fe43b9801a56221dac00d27dd0ebe006947e86db0034a22435d801a182a1a0c00d15450ce60068b20865700344f3431b801a2cca186c00d16710c0600688c6859b003459f42b7801a2b92144c00d0c250a060068b0684fb003430a420b801a2bda0fcc00d157507760068a8882ef0034595416d801a1d120afc00d0e950516006874881df0a241e4804e81972fdc22184c6818b023c52f946f0b99030627593f481172cd459d89e115f101e67498755153e480c55b4069869605b2017c209133d00ae58493b50bb50076156844d26c50036008802b067600bc427801d00d2003401583c107aa30f2017c02b014e0076008802f00d2022c006831b00f22c0401591b1163600745b38d770f661a8c06292c50182456cb44950318250316006802b078201d4af5841f067e3192060c00d00564de400e92e714b901e6034802b001a46c41e085f9184625e403c80111a42032c3a3407980560ce4006402f80d21c5403c825d0e8e00ac00691b1209a00bc1e08c23018a23a438a81dd00f20974034850b2b4101e638a802b001a46c41e08079054a03048798c6912f22184077815f01f2199c0a2805105024bb40ca415f80d239d2060c079054a07740348fe5005600348d880111a4253e45404079854a01e40348aa10e2a07740608e0a80f3048c38a82a502ee01e40af80110056003403491b10e2a032a0bbc7150056003415281dd00d246c4008817707aa1ff4a7c876082bf01a403c8a0481df01a450240c1805600348d883c1018205dc45b8c211f61030633681dd00d200ac00691b10782007401780c5184603bc5ab4079805600348d8827d209901a6105802f005637c44608eab001a142c3e3400d86ba00ac0af8851059a0034017817715d90036008800d00d22bd4577802b0a762bcc3bd9010801b0034015957111864c34195400d80f20034432802b23160c043a0887526e500ae186802b003a20ac017800d00262ab2015c0c106820074428802b08ae0b320c9c1f903250306008808b0182167443a801d10560db415b864501e10db6008859d018221d4045801d1056180c07842b78022167400e969081830db41dc83b500220074045859d075e03bc85e8177056e0304065811717ed0ee6008859d1ff2180c50e43b58022022c0bb802f03ba03141da83b9155e2ad4a7c8ab8877305dc017801d136a20aa1dac011011607746e4888686db00441b6859d1ac621521b6c01106da05dc017801d105626d4559436d8022022c0ee836d2b410ebe0088b890b390db60088177005e1aac2ce801d0cda57fc062436ba31a37047c98d3f043e285a034c06915ae0d76006830d005d030600e87a9105501a6152806915b217e40ee80c109a225e48af806915b2077406083398782308c3a08dac82b319d44d640c180d22b6455580c1116e23041da8c23003a20ac4fe915e818300744158aab005601a456c8c2107960352034c06900562b72034c30d00d20a940ee8339076a174c0ac874101822e9a19cc069076a1f8400e882b0c8236b45554069867201a47eb81dd1182457a19cc35d0ba600bc355801d10560ce4b27882d2c261f1a1aec875067321448af82cc861b05dc008404380862b8a17cc64f00210b9e1b6860c83cb21340f242e58dfa4a6a169c41305310b3615281aa857f194400842a58116004213cd19b002109b62a7895684c7153c2a0877082e705cc00841458bf23d42020c53f0b9d007622a801117860ed413183430022115442780410bf2308c61093bd242a17347ae92c5003a12943918d750aea2d4c6b18fbd1bae23e200ec45500220074a499187089a5042020c45500220d0c42780410c0657949de8860808300440a2802f06861154427801d04da1bec37c817304f2113402091b5051b18ac1b74279868655dc8fd426d84c600441a18455109e00745f7826d0862475c1088701235a439c23c8d6284db0044045949503b9098e21d956b077200441a18455109e0074b0e812f072647ec0b984a507aa524c15289aa84b33264ad0423986863dac7d3811c842f498444e421387ca03320e8c82b15a106ae0ee8b40815b0cec1ca80ad250d061e0b38d18813b1bfc04e416390360ccc3d740c79ad602d612181fb001214b2042c3431c5a2e2c37d86f923260474990839880b339241f34057867643a48b38cbe80a72114906404d90b2012e5ce84b50e0500c60d584be802b0ccc17e4011809a2c5c00a8b0f016a2ac40088b1100262b1c4e083c4802302d4558804d162e016400a8b0f0022004c5638b0d13a61d347448b191e3a012c029803110d6101c0d9899d028e015c46488dc80af00545878011016a2ac40268b1700b2004c5638e8913a6014c5868f1d163200c44358407030a259402b862f010a280433886ad15b6031c4e090151531051e33b8e87110d00c602680b515622c5c89480b51562013458b8059002a2c3c0088013158e3a2458c86f700962c4c3ed87770eda3ecc3b78449161a014c78e874d13a606cc4aa8031086e2372018c0b51562013458b8031002a2c3c0088013158e1bdc744804b16261f6c3b68b19265a176454c4057802a2c3c00880b51562013458b8013158e3a240258b130fb61bdc434886d0eee0fec3b6876f055e01ec9a44053809a2c5c02c8d351619012e0268b1700b22c348aa8015161e01640258fb1161a)) (q (ReplayFast.packedGroup 6 0x4481e852a8b0f162c2c385c68d03146c311464da3862c6a2f4d15b0b15170e2b4807686fb3dac98b837c8a7f131400844758ad2023c2e185e918a10456124811488cb003471b8176814707bc30280a28853095c08a417f8eee193461482f9163a2cc40e4878d0f1e277c3bb887f139a0fec5668e7b24360cbc1b08269043e15ec498817f2a350d86197836107fe271c78c8751243608da18fc31f16390aae03a80731f6e2d8437b84150555072617c81c918121054214888b1112314c33684010a5614fc2628f710b8e173ca5184750ae1072644582f910fe19b433884010a5611942b882f90a561004765915b175e171c2e785fb039241b47748f7108ea56722b8ccaf215a2c0a232c2f921b23eda10bc87710f60b7c200852b1752569a0e4c2f90862085c445866d080214ac0e4940120c1085e17c89cd08de10f452884650d020a242e5826d042e41b4295857100211a0617c8307080214ac268851b02d6085c30688f91bf519fe26d840089130f1418d82b72caa082a1edc4f30c064bb4193879f07b61222333c7590eaa1f342844665867e4b740474663909a1bfc37e8a388397004420081cb1cdd198693681728cbf103c30d802108de00cc0b88c5c8cbb05ac32a8f9b02e5195626386fd0ed9194e37d8e3e8a3f1314abf43f787ee45b428f43f7909a1bf40b983f68557186c262929b002210040e582aa8a3f0a9ca4c846f0a3e4162328c1cb02ca0724200944d0ca118b626d846e881b18c4316840d036a2532310c5ff0e621884515406980421bdc04e876d09b6131c262846f00664b4c03442d98f8a0b6230dc6f70fde186a328c4c500ed193e4df8abd0f161912326c8bd0cb221da325c70b0e261bb4163845e8c931ae438942ab80660aac1db435b86b6379a074c16b1c22069c0748647898e004220ec2c312520c546b384b912721bb420e87128c8b162469d88190f8a328c31a863312520b0c43541498b121aac55e830110320c2c0a4462980ee05ac29546278c06189626d86238a161002310c5ff1dc9068e218858908fa37ac65b81d3031206bc23f830b1032205c3c7878d0f8a068a23ec6770cea221440b951d22c611f418a461f898a100230ed21b1e321d4428145738f7a1c644258e0b0b4616842d285610cee15ca30dc4db0ed906b689986710b12064465b8c812416374c0d681a5248a140a30ac34d073e0a8a309c56510d22af2308c46f07e5183eabb9591072518360b9852a8c1714441ea460980663d548a5460796ea1c0a301c4f30a0201da2fcd4010a5517c6288850b0065176e12880c88bb31344200427b86ea09ea182c321060a20fa2e6c0330b8b165428586de8b6b05c4288852a86e7148403b40ef865203bc1b942418dde35acb10824101690b4e17582d28a5b148429645b18a0e10022c0c43b07e2243c97e84811dea59aa296c51d00ed015e28e8056892b0b044a086e9176214b424a8d42878b0f142c087771176167643c88770a3a30222c8c39d03b9037631880dc8b1b35249be44758bf617d483684e708e9162e20094bf0021161e81e8e8d2ae614aa216c6fb2921034e069846284370eac19d887f2a560de4216822d04623afc10d458186361de4186457d9dfa2bd21d6c6fb0df20cec1d695b325e20792250c4a1151515ce26e896312ce10ac3e082088acf1bbc3e48bfc8acb0d341d0841f00262a2a2afcd9d0c56581a2acc5a10ce236746278df514021b6c16045558df6095c419430392f60c0c5ec454f8a0a43222a4c731219114f627785c6896713bc2004453855a114a02dc05b09650c56368831482371d3408d40038662000a0e1c73f0385052e338814a8963211c8ff438b887612c21c2c385071514ee42686968023189c008452b8c4600420b4c1690021146e28d80108a53193400845218caa004228fc61b002105960b2801082d705ac008417182e2004228ac5150021147632980108a331a5400845118d0a0042285c6810021141633f80108a03192c00844f78c920042279c647002113be322801089b7147c00844d38d220042268c5110021131e2908010898b146400844b38a6a12ca1f0c00907c1000e00189ae896f2194a0741c3877a070a258c3b323e112b64329484894b34d4489447b880611ea14ac3bd0989000600082948947169489b44a1a13a0b3223cc3b3249d11c684c82cc87170e2c2f84371804a0dc2234c3ad0d99118e01489a688bf009c4c9445d80ea456222cc7312869115e22190a480af0eb402b42859a920a1222ac3bf0aa90a8637e82a088a70d0c307445187523452225c3ab13c911268fe8db88443116c1104437914647b2213c3bd1449104e37b91da876f1bdcb3e42af876e104a03dc2af00f5107e8cb81d085470a8c1a0428b9eaa0a2a209c11704c1102e6f58cb70c6a18cc5168a0124de15aa200c61f00210fe63128010860f42f4008426184a24bc41cb884d01e6139c9a682610be90bfe3148010826313548b291030fa21f4c09841b7822e432499e8731049a06dc1fc82ff060e213407984a30ee90a2e39f838718fa1294426828a87f3045c1db839487eb045c0db43eb994a2cea1c8c39107520ec4078400d801a441a1f3c00d145d0f960068e42871300341c441b1801a06c202ec00d00b90f76006908487ab003430843cb801a20a2176c00d05d90f160068e588783) (ReplayFast.packedGroup 6 0x1a54443888b1c1642c44c3801b15062b7c06f836123811a5609c89c10bd619c48e2952d01ae2bac53e80df2382273c1d083608bd704e41d881150dee2704128888711161ecc218873b189a176c61f91b31ec5161e4eb873915dd0dae4e0873682ff0aec0bf86cf06d655040788493a86e36da130c25107620aec13081c908623134426849286d7097415d817f0d9e0dac0e485872b4211f417c85b11fe9161e15d817f0d9e0dac0e4843104a231342ed884d092614be14482f90b0d124e2f5869486d7275c58e8a8107b238545648ab30eba0e0c1d0831f10fa124c297836b0ec30f4c856473785761cda367c76102fe0aec0e4921b0ed603c4a1b8a9114ee1dec36795f30ece382a3bdd21b057607243bd952d1402254c9378cb715811dee37b930709ce2a44560815f253e4c423b5c2bb02fe1d9639b80ec80cf1bdc033401ba4361d945658c7f0036382a3b3c67712a51d962188139189a176ca9680f3235a28040d489528ec305fc15d89d715022b2455980f1074224b469f87610e6e2c6a3b0c75129be1b9c6008c7f192e15ec21a8b710f1a126239bc1390df70a2439b417f85762824771875b02fe1d84397417f857628243ad8ee30ec210ec1a18d3305221beca518079177a05fc76346fb941238b437d86f902e51d8621d841507622704a26847f29463afc1858f2713991d7658e83d917791d6eacb80ec8eb3033c21347579fda0d523aac9e315c60d549778dc11a9e12ec31888928e9f162423e404395c2010c42290708c7f123c55b41f7963a0f6470a8ab31b822ef46c181f70c7d1d2e18387408e93412c42389c924051d1e315852a8e8b0cf45ad92e50302050235cc7791b821ae2377cacf15522b2c3de86ee8e87131c17f47418cfe14ac0b880328c9b2b8403f91c087ef097c32643479f8e0d1c43f427987ee09e239ecb7308010fde20a85210a3a2d8403b82a7064658c41fb4279882a21fc7db8279098e136c3b2834b08de34ca39ccb1f15022b7412f8ab3173616f44e491c08e6f0be42e385e90b951a5617c86948e5f56a4151457d8afa16ea391c457154107fe53a8a8f03fe2aaa38fc4bb20e215f650380d911b50aee15d8217917a085a27bcaf3155a2e049cb42bb8cfa0aea169cb8115290aee16982bb169a2c2a15dc2d305be528c388857d09ee2adc9e18ab5155e1c846db903f215a2ef482782ba89ef3a4c45e871f0e462c0c27b85b08e4713dc2d085b115e51c7e7478619164e2b3463f843b14120d0c734823b07665a622bed3d10af90b4e16f871105a6350433e8b3d157e2cdc38bc6e91d1e414c56a86b593822a9a300c8db02c115f657a8ab916621c7c315903f0ec60ecc68d8a8685a719f445e82d3073639a427b871105be1c5c39787230afa1ad44258c150c0241aa397cab7215e1c84554903f215a0f5c5de4717917a0e6c73486c285a719f416f87110e2e13dc16987238b624f3c57945b19b7a105c33685b08e432ab42d08aae85a71c4416f8025117a15f416986b5207e180458146b5908e0cbc30c8acd082a27044408a9f0eee480a30cc7790d691806300903f10962b8425d8ceb20e234f402dd50f01b2236c02d4601908e0cbc30c42d3956e42bc9e18aaf1b6e40fc8568bbd0c020aee6fa81f707ae0aec169457d95e615f455686e91d1e1ad238bc4f727a22ae438b871f917a1ba481f8763065e0ec45678aa1082a08944e288808e2f19f4598471189ee293a384d09f1c1203cc9a546599efe2cc216fc8bd0cb2294439b859d22de0b7c3d68c090b164032380c0dd01a51a2e3738c9725de1bd4138868b002a089c67343738de20dcc29546f58dce1afc977884b0e520b021f0c3e1043a2f3236dc52d10fd0d5636d8dc10dd24bbc1aa46f3846a0c0c18343558e4e212c19984630b760d549cd43358b4a168c0b0886312c21c9c5e683e085071ba43c286f2824b28042d08df520f23be44258fbb0582254c19b8335085e094c4f98283024a1ada379c2230e1908d64bd8117047608d42fa46db9a9e1b6a378c51d0c3d1bbe01a8c7f0dce00a633b8675111215cc177832f12a5009e1568306804b00a40128027254226fa0efc65503bd123e5bf848f082d1b8642589f70e211b6e6e081608dab2abc55a95f919762aaa1f4c6f907d1085e27b8505042d1b463748af28d9f2b2c3208ab4877748741dd4037837a00da366c5050bd912f6160823702ce271c25e91c28d8f14dc29c8dc483fb07f4121444d8baa1132361cb3127a22ae43b38ace8d7b12d451146bb8dd60dc235cd2ef0c7d1ad68c48dc10c7d1ace42589f71799191e32380f280b7016c50345858b0a14e440c468d8dce1a32217c5a11f8a374c8388b9d085d1abe11290428d231444019402f805e1f52021c70d179a010a30cc6191096010c5e6835520e118663868227043e186431f8ae11a222bca31fcdbd215a1edc31f81bd0d21186630c8af4802b0cc400a406780ce223a227c21f0e1d11368c4816280cf3ecc033884e810b38b437d8084885b17b42f784e7085a4d02042ce2d010a1be4226844f023a4ca42fa46958d2e14ac20085fb0d291ab637e85170ed91a9e26280110cbb19740b891a28d4b0c3418d83e71b791a7e2e7915b00211a6e2c584010d86172a34bd15d08011a5683690608d271a142e7469185a62ef22c3c5870b951a26b248a5a8d0b))) (q (q (ReplayFast.packedGroup 6 0x7ee59894a316524eacace95a10d7e0bbc0de849503f62dc203fc01b00b62cc45438ab907420aec58f875504c22bd202dc01b1572016c582807f040b2ca4373820501da4f42102ce8f0cb62b3a03fc01b150e0dac5718b7715e9016e15d801b163e2a1c55c83a113c604e4594804315ea09e45678d3f22263c643454043827203b200dc01b084a01fc50c805b12320864a0580cf1b6e010c57941c985ee4c3a03fc05b0036246410c82bb055601fc6db8b1d164e53e4581407f8576006c48c821900b6086c19d806500fe0aac8bf8291039208141c841c984360aac00d83a91232109415d823316a60b540df84e303910aae15d801b1232086402d833b0436502c06783a9055636dc5428a9f17e2592a155c01b0676086c1d482ab02be1552155c21b0036246421282bb04660b540df84e903930aec00d84251232086c11982d5083610c402d833b04320ea46db888b163a19b42fa81c91b2d086e02d801b28162464116825f12323a4c2128219138a086a148cdb71599097e9958c751b520944218923919b2542202dc01b00b6015e48c940b067610948b38b611f6e015c03281f7045e290c2a092f283ef019407586fd098e1dca0d6c30305f625ea040c081032f35244ae4057884a459c02b8fb680b7006c48c84250576016c0a883a9067603b4056c0ad0d46365a0a8c3a9067602046a481bf2aee4c3a040c6f700ca45b43448f4680b7016c00d940b019e2464212850d045a00a404080b519561d4478c921b04e20b044b280ed03020dcc3368e0b16022bc42d0842f1df216ec246923e816b502c48c822d084a143419d845705ce060418383728103502c48c822d00521094286821905762c6c5e58e0b0eee19b443f837305f2060202dc01b12320864a0580cf07520cec212805b00ca01fc0408acb17961ddc43f82f90a4214745618b8d24fe157c5a98ac48103029c00d407f887634ca02dc9190432502c212850d045a00a402d8acb17961ddc36d405b887602043a24029a65631d409c844506c9006e02d802900360aec03f80f104ba0544a518e9302fe1d4478c921b2b4209c4104867127622fd44b88b03016a31fa0bfc11717ee0c1c805829e82a3048c15781511116314c2b8415184ba592c2c4847d02fd01fe02d8029003601fc0d6843b068649ac0cb8d33294605420d6c4932a81065e1d992f7121e095c8d595b280ff016c014801b057601fca518197159a1de469d8ac0832f00a4a51805b003610ec1a1926b1a6605461488bbd20fa221a03fc9c1055e2b34a968dbc80b700a400d82bb163a0f6470a8ab30dd2480c54d805b15920e0c03f82af08c217ec1fb407f93ae2bfc6db903f043e169c2d4842b241609a4444405b88760d0c4e08d3316360a440a8402980360aec02d865b00fe00a4078819704ba048c65587511e32486c12f81f7035a19c49d88a1b238a0cbc01a8572835b382c58081ad000d07de0fb8aac84bf0a7c336825e853f045c2fa84cb06c1097e08b8bf708b60ecc445888708621ecc95f85d7098e3d8a0fbd21b0ea23c641388965046e24dc4c38af1143e221c64490c32b9e3a3a0cbc25d02460abc37b87511e32486c11b88df0092065c0fb8c9f01ad07de128888b110e10c43d985db0e7604142658dd31ca22b620cbcaeb15ae19c40bfccb703221872014c07f0576006c02d865b13862aa4561802902fe2b2c3778e0a82ff2b0c90d81230e2a05fca968ac5111628040d68197000d05fe37b811702fe1fbc2a18d490a324cc49b3417f82be3bcc14f40299586270c0bf8acb006a1b9c63f87bd0052221a0bfcac302460abc56281ad158101fe15d801b00b6196c0e4843100fe03c407680f3989a09442ed80f323724cdc033888f062e127475f935a80ff0aec02d801b0076072432d921b076621944e18aa92a5a2b147058a011596254c03f926f1bea1854a1b9013108a2124080870c80b7006c15d8ab30cb62b24078817f00b62c6c6e486e718fe2224747823b08624d9c6b8405b95de275c09182af1ae22b7412f8e8f20e2016c675417f85762acc32d8ac901e20ecc01d8aff00fe2c6c3738c891c161754747407f8dee0be4155930717163ecc60484c70c8e1004a8286511aa21a8200dc2bb02fe006c0fb838d0e5e03c4012858708760d0c27b8d33052201fc8578bbd156d01fe397802510ca1ae403f8a9f1c963764112884720962e14206438d857605fc00d81f70d2a528c34c921b2b3a0e3420f82691282123c31f43fd87422a121c6c2bb02fe006c0fb869529461a64ad0959d243632ac1c6826907fa250431f46998762105421d8a091dc605ac23f944d00ee0c2c28e8fee8d2b097438a89c124361a543a88f190582250431f83fd091f0e842478a8487fb3c6490d87510582250401286991fda0ff41aa8a848d33123c5794695883e2b3498186b9155107de4eb8b1d15022acc57781f707421d5a00dc2bb02fe006c39780f1004a161c32dc415087628241a18eeb25ca34cc156807b02e205ac0b9803316c201dc37e876d0af21bc22c3c72f286e513c5488a77155237b406f874880370aec0bf827900350ff61978fed01be488c1fe865a871b1bbc561401b8b0e1a546558361099609f434a801b0ce219dc773952d238a4ec45758a7d071a1d441d086f480371a544438e0b003642c41d08a8286c3322434c8af08037) (ReplayFast.packedGroup 6 0x6c4f585ff0eae2b4c282842c810b021402180fb03270224b2096612871021600d804302de51e404240b581f61852042c01b19e21acc5734043816a2aaa011c2a50046077410581f9008602141ce80fb068102160fc80df00360b3404283ca8233006c57c80890da2480c54a921117022b0a011c01b00861aac08c802313962be44d2801315e6012eacb8ac28047005c7c695970046004c839402380362a2c573806b1549005e0c98089002e2a14b2a8a78802f02241d0886b080e1024326801706de008c02581608327006c4f58b3515160e843ab8ad3010b141404241198036010c2e987150d56201c55e8aad14ea2aac25d896b016a3e3437b87db151e07fc80d800f0996155c4b990b5229636444b08f5309c2122c08e40b580362af404490b31a21012e06f89b30e4e16ec258804a8087010c0fc80b501f7231419483b1037e0a2a05ac20b03ba037c1a0839d09ea0ada021c01b100e010c7c687db0e5e4d74b1d802301f602d454a8a7b27762b5c8949229008e09ea05ac01b26ba34943978023016a11dc894803d1e1208940b08df5189e420411b40fb80364d745568a75155e2aac54781ff12d6576c25d84cb099a128c85a886304764c42021c01b009e027c9ae804301f62a549038af281f702248ba872f10d610241aa864c813f0ca439f8d0480ff006c5a18aa7240e2cda025c84b256e0cc419984628087006c55e90b3156e2ab455787210112006c55e8a75137e4adc959886b1b4a10640b088f700963dfa00dc07f0e22006c33e807e8037064c00d81f900360c34021809f068103b611286e905061c3c73d836309720ffc50587688183557c1aa40b591ae089460340ad8cea1f34443407f83260a9400d804306720c340d5807f084a24640568a33063635ec44482810862106c0e4827e815b006c0d5807f0676010c48c83a9084a0c3407d81770f7a02d414080ed035a02b205acd77067101fe00d81f900860d04186807f013f414c18d407f80360464021c1930085019e04f872911c1010e00d804300ce06ac452807f088e10dc05a80c080cf006c0218281061a019c0bb87bd1c6e0ada079c3e71ba9019e00d804303ee01fc0d586a503ee270407980670086270437d40f383ee010c00d89c103a20ce4140832b061a082c17685a10b76033ca0581f9065e03ca0fbc01b0cfa0f141ee82df05da1c2a0e2c3fd156d06fe0f38445090d010e0218193917616743d38c930a5a33ca0bac3b1055e0a1a021c01b00860f940d58a33078a05d419c830d1a760ada021c01b008605d419c8139003605dc186842507ca06ac3de82b71a761ddc43f850d0a5905d63888043842e0a94021415182d64162021c01b061a06ac0218a3306360ce492e82b68087010c00d81198cb60db2021c01b03560ce402181390cb607441868119022e032c183829e8233006c021820b03f2077406f8339035604e40bb830d0f7a0adc0b6804f1a761ddc633834681e7212c7dd955f0af9006e152801a816b532c1f78bf725d63a8203fce31114a111c44b857900fe02d4a7187ff18f60fd418e938307da4ae205ac8a50762111c71888970af205d47338f691f8e137c0e284490726349c2418bed0ee61504604407f876238c40c9830880bb0efc0f480f502b9006e03f84250576006c59e940b12320ea4067821901e62bec6db8b37016a03ec02e877710fe18ac29685211b3a08bc58581f724fe2d4a07dc3a9067602040a840b5884a143429680b481e7246410c83a92816109450c80fb1b6e2cdc3318b611f6e3afc16780dd85aa45b40df40b5a0b621fc3bb805c80ff006c03f8e7900360aec05a865b287902d600d8b3d05762c9403f8afb157e196c08c8ae913de00d405a8b2f057a04e4585407f80fe006c59e8abf05762c944f780dd166e1ba43bc9203154e2ba42c48d3b1b6e017440c87bb043e089c157871706222c2c497893681bb01fc00d82bb0cb650f4076806781e62e2c22284430a86019a03fc01b01ba39e400d8abf151a03741d0865b15aa34fc03f40dd8576006c55f8a8d07422cf406e8b37280a1de482984ab00ba2a9c38b884905f227c42e78ecb0e11037600d82bb0eb61d94a1e40b59426212c7dd871e80ff2bec4f790ed15d2284c8cc4057995e043a01dd0d316e100a66a4860e8037006c014803b084a246402b8a1904322cc457a86e9179a2b8a01dc01b00520ecc3b182bb163e278c4328ab900762a84aa180f10c2a089420a926b0716364c58281d31402222c8098c6d12a604046fa88450e1900ee00d802905762c7c12e803b00fe07ec58f8d931382043c361407f84ba2c7c15781fa8077006c55c802905762c7c01d8d93160a08144f189c1159e2b8c0878af51116016e5c3842f04d100ee12e8ab9007604e4935811715ea2ca45678bf70dce0c1c2fa84cb1e321afc57185dd043e2f32014c01b00522a84543805b07520cec48c82192816033c5f88ae28053016c48c940b0576006c58f825d045a00a412f81fa8053016c48c822d084a143400d83a90ec60864a05802916521b9c5e5884b0eee02d443f8ebf27a1016e15d801b150e2c7c4f1886515720e8402d8aa12a8603c41128a0920da196c59893a327361e0c2558101109201fc57a82f90b9d01fe1d080dd06a9016e15d801b163e09741d8876300b62cc4374884b03f6270403f852f27a1)) (q (ReplayFast.packedGroup 6 0x537c5eb81bd0ac212f47f68952802f012c002806b0c2a27040588139055e005a058c08b00263e0c91286488117006c5738cf1167651e41ad90710d6646243c6878f0d7501ae025806b0086006c00292ef01162b9c678813901c101ae00d8005004a010c5738cf116762d0c0949479161204942dd86b3170e37d43a880d903e1012e00d8005157a26fc55f8ab90f162aac25d8ca30c6e18e44c18d112382379c43586ed0dd60b1c325816702c223dc12e8863124a1d444a880b301620a6c5578dd324fa208c1ef4005854a006c02582cd0416001419c862f03f206ac0358177056e03540c981dd24d60eba0c9c01b185e0b3206ac01b059a0ce41f382810b4242fc851888b1402037a035c0050096082c176801b06720adc16681f9188e0a0403580538762014a035c1ab0682035403581d124d6077208cc7252691019e716843b0dfa175a025c01b00962ab457c8013158607fc0258aad000a2bbc56b880702321d341528afb00362be455691291e3a272c69a8167133224e40c2801315862e0454a93bb22d2420494680470ad600540a392a706be219c334404b800a012c1cd81930c2a019c02981118742044c6928013195606c4317811123f2284c560926b14f106c6540926b1591014e04f8053009d019e00d804b000a064c1d0861507362a2c029801b165a1b9c57383a115162c8c4f58113215249ac10f834f15a6019c425405384a24cec145404b854a006c00281930096014c25d802500862d0c5968b230dce2f5c359884914261bd431892a6809700140c98043000a064c094801b06521cfc0ba8f8d138251e4025419380360a9455e89bf15662afc555862f1aae12ec67592a701121e5c3ca886d108a16942d18bcd0b7a232c0c589fb10c62ad47c68a8e822318bc1a8904a81bf37d44a940c190da0dbc0f5886880a7201c15280c1008744a40218beb00a6064a021c8471092010a060c01b13d62d0c5968b230dce4bbc5eb80c10dea212c964867724de4a9c39390130c620582060c01b16862c8c35f8849065e030406f8ad30e9a174c93581111515014e42286ed00a5069e3ed806880a71bac01e837100a60d8a092c01b13822b4a060c01b1092211c01280431646030459a40df80363054424884700862d0c9da8b231612222c5c38124804723140f792170a9100160028023041607e415b82ed003605dc37382cd0656069c2d285a301be2f3410f82fd0362089c10b8637030906c631c85bc81bf069c2d082810a0a037c0ee81b12011085e2d284630b7907ee6a18d6b25320bbc40d4043a5de212c8948d25008500160118005143e07ec3474205822e2fdc2a441ff970218520fdc01b100e1aac4e58aad15f22bc456b815715d6004c56189a515e62f5c64b9129244e07fc0d98935053a38b47d386fd015e07ec10182d283ff05ec2048f290a0a21b432e874683f7018c0b0897705ea163c25784cf09f5055e5eb8c972252135404285a70b52320c42481f713f608dc47581570392237c1d0804883ef19ec44581b91d8907ae3bb83fb0cba4d220dbc5a70b5206da0e4c4091e2a21b20dbc06302c2257c17a84bf089d02165eb8c972252212c8c48df50666206c4fd85df0bba094c112839f06e90016152800480bf05ac007cf290cb9001640386ab0046003c0e4805f0dce044c65580851a4a0014977918911fa18541d08a13011206dc53c405f93b62b7c25d805f108a1bb4375907112d644a41b841c980361aac40389eb15ce33c459686e700bf2f34112821f044e1acc4248a130e4e017c46f8973112649340c792230091044e0e481130dce34946558085231216845098ad882272c044ed8adf0b4212ec6928ceb20e218dc06c86b311b6044a0e4c01b28f22b9c6788b2d034f1b9c3594193a5de0212088c01b07424bbc37380df13d6212c97485bb066612d400a842b1322249c4b18bab19060bc40fe92031bb20b2c3cc4085a2523494aeb81610e4e212c021c33308c627dc387400f80462afc55a80430a9e2ad45559537266a2f340428aab0976470c3bb8219001e0294397400f80362af45558bd70976470c3ca87770432201c00780a5918a0ca41d881bf26ca468c12680a527d1003e53a8aab09761aac54781ff2036003c4b98505046e49bc170408580362ad455e8bd7244e54dc4df808922fa0dbc5e5886b1112221c38c8639058e2052021c01b157a26fc5578721217e576c6fa89fb0f2e126c5e540238046153c021820b03f2021415b87db1f1a0d041128de70eee077a042c04307ba0f1410582810b4207e417686e080870a94021404b803605bc7478ad28087006c0218af9155a0464009804a8087008c042804302222912094c01b15ce33c497780e082231f6c39f84130ca61882070c01b154a52c427a9049179a420c9468fe30a720b2c1b840b59bea17ca042c085016a010c00980231f1a1f6c0ef87771e5221ac0f5850107f603a456094371bcd02d600d8085016a010c584801b13d61d344038f8d154a52c457384f5179a379c07091710d8e0b2c49040858086008c2a787211f1a2a3c00d8abd157e2abc6fa95db00362abc55e89bf0fb62aac25d907119d6033c31581df0eee3ca4435871303d60fec11181a70be6059417188c50b99010e0118043016a021409485ff0222064a094c01b03922cd2088c73f022204a428285ee8393) (q (ReplayFast.packedGroup 6 0x190a017c021000a00bc070801b09de1aac5848a3f0a0a1a5a070c5d309de034412880d901c219b4200875f187e42d2070c01b0dee201c44385eb0f66181449185c681b3186c6a48c4d0bb6191c0ef81c70a85034600d8807166a4e6452c84171b7a42b4175855d2a4606f4525406b80362b9a017c01b000a13bc3558021100e27ac00785ad154a52c4a2090530b6a2cd406c8777056a41248c6802f108a211c51f86051c96313c5458ae70316034425c806b0c0100be00d8aa5000a0ad4824884709563654725402593822b32010c01b001e00140128b43167a00845928ae900263c7456a82a900362d0c89489ef167a2a9c03f8225245206cc49e916900d256ba010c01b004a27bc59e8b43001e00142d686ab09de004c4d2912915aa2cdc0108f8d0eee2a9c435802f10d1036630d81d8808714142fb84ef0d2d00be914814e80431f6c30d865500420274348860c804b0094007802f00a6010a017c01b005e0092034c1a70f3a3ca496982bf03d203a2021c01313822b3a017c0531675009600d800f0e2a00142d680d9004a2cec4f186cb15422c7c11292072252044478e9081166205840d98185132e24f44ad814722d208dc33a88870f6601a43bb81131da1009606c80f1001e00bc0708005008621a4315886b0812101c2d68025022206cc0c280630ada24d44ad8971024a04a4389870d0956211c52a4129844a087c7ce8129034e1d2c3ce8f29087a0ab40a84129a8722a7c38384af015a199c28482990f9e2ee2092d65f1da1038600d80f1000a003c55294b115a6038415a9049108e05bc2558e4b034e033c79482bf0b9d038600d8ad313d61ddc0d38b350f060404573928d0063006c4f58015127649ac54580471f420b148b4402f81b203c40078715000a16b4017912901c221a4435818f00620094088814f02c206cc0848997127a2a5c112920722d242040a38113808e15aa088cd3524522a6a084c86b10d2063c894814f02c206143388fc5002a042438683cf06c504266bb8c5305e6087c4978df5119103b61a9892f109500c64358869031e44a40128031152e089491483451da100c64358869225200c4824870b1536211469a8c531aee37d417988c88063063c29a814f030a19c44ad90d5006103868948715000a16b43bb80890f2a1f6c0348ac92a5a2a446588e1701bf06cc0c2892b127a256c001402f80360364078800f0e2a52c458493b5110e280444580df056a21143748df5189e00ba06fc01b0f662b4c4f5877700d22cd43c187cd0202212406f40d9801e036407040e78bda17bc36c82d10dba139c2cb81ed0986427c2e840e18036001427786ab001e16b459d89e30d962a8411289a5225248a459880db0eee21a4030c0610ad9036e03480210a8614443a040d9800a16b406c804310d244a400980250d56036c43580b107f6053c3728527097248a4a1c8a910fb6596c03b816b2691036e8948013134a2a4c5708ac1044a48a43ed8dcd00d215b45cb40d9803600940288aa529622b9c94680db01c22a2c2508fa11372036424c9049231a0bf425c82c30309038627780d481b33e84162810901b1036e00d84ef01aa036c5458dd9008e20d2004ca8d019e0532001c22521020c4c13582450012000c3768fa108d9036e00d80cf01b62a2c302913c81b3006c2d6892103660614374893d22d22b9c9468047002a0404076884a80c306340c78366802f011c00b400f80362afc55e80050b5a003c651806100f7006c55e878b10d626fc4e08aa90ea201ec0ac921b094a222a03dc01b13822aa43a88abd080609740c7878b137e283c40c841d1555018600d8abd137e2afc0078ca30f1621ac0c783fb0c56201c030830101e22acc8658633068610ec9a483f111ee16c40b8816b00de0ae455b854300ee163437b80691dd601ec2a6866080c3006c00285ad157a26fc5478ca30f1621ac0c788070d5602c43728aab02be0364030914f0f8601aa06ccca3031e1e2c0a78a0f0a6a161473e871304ce1ecc77984fe80d70b1c1878713103209cc27c8958801f2ae4029801b157226fc55e8a8f00d603c455990cb1a6a0d0c21d80d910d221ac31a83fb11ee0fcc141816b001e2ada06cc01b157a02ce3bb81a7011101ae00d8a8f157226fc55e80050b5a1aac035886910d618ac0c78aab00a202c406a8a7501661c4c7d084b9058615b206ac8c5076607bc30292170b8a03fc01940b3831e0b1c3838a0f203502c60c7870d2a9a0b1c2b6408b864200ca035c01b15722af4021c77701121f6c0ef401782ce061448b89012686039a002c01b000a005c02182a50769010e00b800500860c32025c2c105b2305c73e404383f200d600d82cd21fa074400d82cd1382565c1a092070635005e00d800500d6012c002806b002e02c401a8111008500d600d8005002e02c403589eb16462cec596803515cd01ae00d806b15f22ab40028af5002e004c2cd959709ed01ae00d8005002e02c4045806b0c2a2704009859a8087010c058408b8036001400b80b100d618541d08a8b055e022a035c2a500d502c600d8abd15663f0455c404b854a4dca00bc017000a2bd400d8af9155a1e2c4e586ab1946004c894886b158610245c08a95245215b200bc2a50036005c0258005022602c430a83a1040a39d2058c043003632ac6be8b3b16862cb444485b3110e) (ReplayFast.packedGroup 6 0x2d4200bc01b16862f5c591880716124f546298b35002e169c2d4802115a600c602f802b8bca18ac29f958c8043006c5eb86e7192e27ac78c82690856087c5e5870f0a6e008200bc6e71096462419980168017006c5a18009165a003c5eb86e7157a27ac40380050b5a2a94a5882b501e24f6c5fd87770a6e040442483310666005c005805f2b1a14a4353401780362d0c4f58b09005637d440d400f854a006c3558009000a16b4007801700624314655804301aa022c59e40d58dce44a4055c78b194617f4435408b8036010c2d686ab195626940098c8b23022cc4277808b0a0a1d2c20082ad087a131c262809d86964862045c01b0d5632ac3738a05008b01140e48849010901168c092272252022a021c01b0b5a1aac65589a50026322c894825d16522cbc593878b194621ac0c7856d0162283c29386e51cfa20643d98315187224dc26384db11b611bc5c180ae8063005c0078009000a2314194809d01b600c455f84ef15d2010c585801315aa38dc2da805f0f6602aa018c0db013a003c19488c5100e005c3558009000a32ac2778043008a004c06a86e700622b12022c6e70b06325c5eb8329118a201c3558aab155e135471b8c8303ee1ecc11d868311d605ec0228f2927d2165c2ca80770762352416d848081c34fa42f38597055a4b4c65940db813a003c19488c5002e00240028ab500262b2c27780d58b6a017c8d180ab8a560044364850b098a27d204ec0170112002474986ab000a16b404e886919562f2caa6852510d5027600b8009000a16b44ed8ab500c32c9c35589a4808713bc282873d005f17dc36640178036002455e800f000a010c00b4021803627ac1048271132a0054010401780361aac12e8b2d0dce2d0c5eb801713d62c240178b3b1afa32246008887037a1132017c01b16121d3459686e7192e2f5c12e88070b322b9c0fb820904e226545fa8b7103fa087c24c870f0a6e00869648798802f006c5968b43192e27aca0d8b350d62221c44481bd104625044768c9704e22fd41208162801f005c010800f001200140178b2f154e089462b8b3d0cd21ddc0098ad509de16d40a28078805f006c00285ad00121aac0078021002e32ac017806123022a841128bfb0956027450285f70a7902761129227230244a465586ab0b5a37340454061a2522ca454e8ca3044a48a4030402f801200bc002408b8dce055c0db808480f323148d1883910761654045402f8086201c65586ab005e1b9c03c8a9702ae2a4a03cccab005e231400986690eee01e4562814509de027203cc6690eee23144038cab00261aac277814500f202762da865d234614ac41d850b011501e6373803182ae2b02017c8072252004c2d68a9d15962c041129229210213bc2da91a315be4a346e6810902ce06143bb89391202005404e86550626392c0578fa101c9005e00d800f157e002455a8a8f2236489c8628021005e00142fb856f23462a3c4df86ab001216b4462814500a22aac7ea908d14ea005c0bd8f2909e201da017c01b00122ad455f9537218a00145578a8f192e2f5c40386ab00a22aac26a81f709de02ac06a8a74804b212419b8df510360824160897113b210aa010c00f00121aac00285ad0042022474992031376269454f40218112002455f8ab5156e2a3c8be8edd110e01e411f823d238628344358bb911120f4c4b7400b80362cd459686690f062fec4f586b1091a00c4005400f8036002459686e716862a9455e86ab000a0ad45eb8c970042003c59d892d1afa30040aa8886801f006c55e8aa5165a52c45fd85370e9a201c0078ad309561ddc4f58101004a17dc935856f2346027422c869d1891009600d8849165a1b9c64b8aa513d62c24a7d8ae70bc6040a007c01b13d6003c81a89208043006c59686e71686325c5eb89eb28361ac44438889198206f40b188ec80130a94004400f87fe431a004c01b000a003c010802516861e2c009886b15aa102400492290d69002600d8b4300262b5451689ef100e0e24651862b0f16058435a89ef044a412490184ab108e236c72589b9001100960078021005e036c012825d0f16004c8ba80e10c8a270456040e18f16270477b40258036009437b86ab01b609740178021100e003c00285ad0f16328c8ba8a2d10d602c4204814f141e149c73e88190f661f143e1830b062a30e449b84c709b608dc46d81a9015e00cc2218254804b1aac06d802f0042003c00285ad0036201c9f8801322ea269401240db81b6003c010802f145a00142d6878b194604448ba886b029e10240c2816712b604943228d3b05d20b6433b840a81b7006c01780050042201c00785ad0d5613bc07086f701b6131c3408401002214442a180330eda1dd477082ad0f55036e00d86f70d5628b440386410f16328c8ba886b029e149c2989229101e2a443d980db069630e43d884db08de566a070c01b145a201c00285ad27e24fdc1b79175029e14d4a1c402f803600140108807001e16b4068802f1646038412e8ae7233a03a409c8b0881d3006c90d89eb0ce206445e48cb714023f149378087046e09c449e89c7002a20640e0831481c3006c010802f1646034437b8807000a003c2d68aa529625104573815f233a2eec0708b0924d6006c5738aa509423cc47d440e18036486c4f5867103222f2465b926f03c608dc4c289c72286))))) (q (q (q (ReplayFast.packedGroup 6 0x5822107c01b1dc1080e00d8a3e83ff006ca7d41fd80360e2208dc01b023504b600d812c83e3006c88a41eb803629620a1c01b028503f600d80fc83d3006c6be41e380363b3a0efc01b1ce9076600d84708393006c76641c7803646720e0c01b22bd06e600d8cf0836f006ca3c41b380363c6a0d8c01b140906a600d8d2282df006c0b741a7803619ba0d0c01b0b65067e00d859a833b006c2df419380364e7a0c5c01b2151061e00d90c4830b006c9b9416b80361ff20b1c01b28e5056600d8f0482af006c11541558036242a0a8c01b2769053600d9584828f006ca0d412980360ed2092c01b2731044e00d95128223006ca9e410980364fc2081c01b2885040600d8d6c81db006c4f540e980362cd2070c01b0601030600d82cc816f006c55e40af80362a2a04ec01b15f1022e00d8b3a810b006c596408380362c8a03fc01b1685018e00d8b0880ab006c335404580362a92021c01b15a5003600d81ab059a1c5402183c5063600343738e810c563bb433684010a0e1d4a021c03b0013002402f846f09a602da01dc01b03f20b34018c01303a1009e3cb82dc804313bc2598741098e1314156809c802b2314070400f80be00243168010801713bc46285f7005e141436e86d905a207b42ca8ca709da38242e8400981ca017c969905907e60a9c1a58077098e0afc0084003854a006c0078009000a16b400183890ffa4314655800b165a2ca469a801322523c743c58ca3191621ac31583fb0b622c9c00a874b2762067c5008109002e21140db40158132114a005c01b001e000c1c4800917ae1b9c64b90c50ffa00142d6800b29e6221c4448677002a0f444a940158036003c004800307121b9c64b8bd70ffa00142d690c5001653cc443867703c619c49da871b27b6097401d808a8017006c1c48bd70dce325c65587fd244e004c8948f1d2302322c341800b033e02140fb81b6801719dcad08343111632ac93594a51a8a23bc86d862b008e1c8c3a540038036003c00480050016000c3738cab0b0602bc0098021164a2b5478e8d3502c20054585801d1a461c34435821f01d9007602f80e52b19005669a8f1d00262b543738583195600540138031154e10ec1a1801d19fe2cdc11d87cb1db900c6373822513a1009e00d86e71096160c78e8d3500c625c40d98935030a256c0b080130b5a009c6918b371f0a1c3424884bf043e159c26c40278dce212c4808ad50b5a1d3414e8055154e007621d916b023e468c00e401588760cb465586e7030a06cc0b38015133a122c4108aa700fe08944e8848b004e0b0426b8c83190e08ec3d9839917060472013c74d100e06a404191a30fae2e0c0d0811d24b1008600986e70b060024655800f000a16b49138c9717ae008478e8683030a06cc0da81610cee49bc4808bf512ca24d4443888b1dda0a743d98431037200c42e9804300aa011486980270486022464191c3092e41a426e40278ba6222c21885ad21a6017c072824325a6320c1f98497109a009c4784045959a011454840559092392c0608768808b0ec42eb812f00361bf41948655098e3dac02a879d033a1dd47b18f6d2479010e002800f001232ac37385830026489c64b8bd700423c74341867724de222c0dc8031030a2fd4403884b002a010c12e81fd1906133c0c386b680870cb4002888b086232ac4038043008a017c89180e58a521e7435340458112480c1074043830a00541968f9d1ffa4a344778a7680633bb444588070d6e061c7628b0300622b12010cbd7244e004c37385830b5a26945648b1d008a010c0e4884b0d0606cc0b081a9126a468c14e81b10876030454d801d876200742eb802100650306112820317f626e424882f48087004c56486e70b06030420480428183004c564843b065a2f5c91388070d0606140d981a9002a24f48d1848b06262e0c08e916b07321abc54d40458dce011457f40af8016000c00780091956201c55f8ab301aa02bc89a863501822aa206fc05f2691036e33682fe81ab1b9c64b92271566160c03e8aaf1c2e1a0c05ec06324de07dc95540bb80be0fcc6ac846f060e02de26d82fe815f2acc55f86e70b061a0c33b8f19110e2aa4afc922711ee010e436862b0e96017c62440038016002459780af000a16b4004800f100e2ad40218b1b13b634d48948f1d030a256c0b38939124e06d40098acb0ba6201c0018a9d076210ec93585d7150645ac24581050b5602dc7c9813507f6074ca0640af800a16b4004800f100e2ad40218b1b13b6201c0098d351e3a44a45658161030a02ec54e80bd10961b9474988db00be009c33682ff098a5632013c88719321ecc05784c70eea009c17f40bd93b6005424583b10876175a05dcd3522523c7406f404393b62c6c9d88b011c2e34d48948a01002e212470b91291a6a0584497821f06be21140d9899d140206dc0848da5028e219c2bf40179bea0852005c01b001e00240028abd165a2d0c00580170176006c0218b2c8177006c569801b165a1b9c64b8bd716463c64043893503c6022c42492c90ba609742d680c70e9a434c2ee829b0996125c68f85ab151602dc05e80bb1f2604d41f183fb03a610c4a0640c780362cb464b827117ea08244b88b352836031a045c01b165a1b9c7478ad300870ec421d85d71d06243c621823b023e3b7401987b32836008615084ab17b6) (ReplayFast.packedGroup 6 0x314c65b81af0a05007600482af24d6040a00dc2a5001207f4001801d15662ae4029801500362aaa029c053003a01f40048ab9156626fc001839b03fa048c5558deb196e222c319863503a606bc0d2879302910076001800f0c2a270410f801d00262b2200ec00f000618544e083a10012014c0fe801d0026270c030401d8246002402b801c80c354b42058ac080a7014c07880030c2a58543974053801207f4007800313820abc09c841f038a0424009822322ea4fdc77b8ab90c66486c23d90ac8043486c160915502cd003e01080b70072008405b8069004200240458005001e02dc00180ef00c6014c15281e900fe02cc1e482a500fe0f4430c80d501d1014e01080430042018403183c9001e07bc00280d71162345c9c1832300a5035e04286e7016e0cbc00481e900fe212c059c1a10baa221a030c205001d0086010800f00062ad430a839b000a035c27780b30b5a276c03040d780422ad40098aca804300841528009030d008600187050041035627780b39d06028e2da80798c4a00ca034c615000500860048ab900060e8454389e31652003c35580050b5a26940098b312116008459e405389d611aa010cacf24d610ec0878b050cda19e401b8021166100ae33d84351115003e01580b7001e00e605783a1000500ae1528009030e00240fe800f00060e84a52400f854a003c00480f103fa000c30a8ab515722aa49358052803b00240a68caf0071003e152800903fa003c00e8ab3156a2ae4015805380fa382a015c009157226fc9358a031551007600481fd024600140b5800f0026085c93581b127da19c46bb95a104b2280401c87b3005618ac0b881730dfa131c08084a9080215d4350400f801207f40b5808b043605fc0a8400ba7da221c9d881bd195e035c3a78aff0276135431e40098016002400680fb0546003c00ad5a90b2207e2007c00d0012002c07d88c5073607bc00292170c0a028c028815d01fe03dc7aa803300ee165419390d10dc647f45e3400b854a002c006800900a60a8c0fc80c1000a089411381d1048208cc6d2831a80170a94006800900a6185405b872f073603c45548285121e4bdc12b95b30df2139400280690a3602cc5d0943880130a9400e800b03f2003400781dd073a0d04004828103560adc232800d0736231419481bf03f203048d1801303a210ec11f879d0029003e00e88c5001607e40608005041e00c2005c00d0736007400588c50e5e0ca40df800901aa2abc53a8abf016e2ad44df80052a6e160c5eb9621025619ec27789fb02f61b54794862500f2029413b800e82571aac0068807155613540fb812b1d89002e00e88c5000a002c33684ef05a1002e06a8ab502462afc0048aaf00162aaa06ac01d001a0e8430a80d502622a0a11fc43b0b3d04c6006861501aa00142d686e7074226dc057839b118a185419481bf0d56087c4d286d308762a143bb91a300290356462832925f60f340f78d490b2a0014302898f0dc647f49f4401d801203540d58339050207e40bb80050182004c0e8801d047d00d601a894481ab00244038131157e2ad405b89bf01a906a60098ad4826300340048005026201fc59786e700261b4c56a801d035104c61d082550262022474986d284ab05440318085001601aa098c013026200745654131803a2b14a968ac1001707dc098400980160022077c6a90c290026004800504aa07e400681dd073a0d04060801303a210ec07781191042134c28d92d30a52100212ad00b060e045c93580cb03a100260028255137e2afc05b953715662ad42c186bf04be2aa401b8009156d097e89a8f190d0509560028255001a0e840578a830dce1b4c10f8009011109560068117201649ac1838bf7019618545544253992e00da127c5050c4a10045b984c70bea047c4fc811c849b02140358063028e32f4074424b918a17146a48486849319b41244119887649ac08c424980be0bfc26384db06961842121cac30086052c562423d810a054477680e884570afc2948076806f4a6477680371ad50036152800c841f10ec0f780a3076655e2073c3430b6a0934124803323f61a040b9400b80160012007c329076235249759365072e12040df812125810036001800d0d5607e4060832b000a16b400789a50635003e001800d000a003c09480e70dee13bc2da8625047a00ca073c003001e04a4006800506da036627786251a9203641078c4d0bb63dc4323400f8006030400681f9000a13bc00780308017002c46280050bee13bc28280e6801b0a940064035a25234d478e8166801b000c0fc800d025200d4186400d8006003414081ab06720014115822703a203040fc8005048208cc18d8053240e0d02120c0b3018108ae0608177007608ac119823fa7aa0c6a119c8690c56003a115c01d0789003600180c1001a0c343c580e103f208ac0e8823310d60fec21d834324d64d241f88ee300de121211ec2ad076e131c51e4233825208ac4e081d08457004c06040ef868645ac22b9590801b000c002800d02ee08ac1e2831b0466000c0fc80c11d0218ac6d28219044a0d0439f80ef049e092c183852b080218340b8921e8467000c0fc80c124220742115c0050012000c002800d02ee0744113c05301e1006e00d864e8293006c0a442238036184a10fc01b0ac9086e00d83ea842f006c64542158036)) (q (ReplayFast.packedGroup 6 0x24c403b886d098a060c2a892f909561ecc66080252a3500e657f8aef1ae200e2025c0031956489c373858304be035c0448777192e2f5c1d4833b00f213bcaaa862500ae026c0d881df005627ec202886d031a062409a8105020e0e5c7f3804b2afe1314049409b800602242778625075203649ab8321098a00cc28884b280f3000c3738c9717ae489c8c08aff005627ec104840512ee21b42c7862b15ba0f0426a8f0c80af10c46a4888b0cda19fa025c23b00da320c0f9881a806f000c1d4833b003a085c56589c3158a2b5440386e7244e37942c18acd17ae588401b8047278e00e45614047800610cc1d4833b1f463ca427786251a924d5c26285510b1612ac4d1837a806f2b144e18ac92a5a314c70b80bd12a5009e00183a900f1007600e8057013a010c0138003010a01fc01b81e91dba222411d843104fd00de00183a9004602bc40380850dce325c07686ab00d606e40c58d1104321ddc01b80452036026c10e853301c6163a01bc0030752021419480a526ca051c812401d80ae009c01b8acb165e2bc44ed912b01de2a740788b2919461d4405c86390a9e059c5418adf0096011c0dd801c81e3000c4ed83a90d56201c0118a8301aa2b7c4348047097625ac31c852281df03bc3c58b2906520362077c00504ba21a443586370c7248ec3254037804e1aac02b8cab006e2bec56a80ef0f16035459e40d9800610cc46283a9037e0362077c6e72bae035a06cc7770112468c41f403799561b9c01386ab00ae4604913803701b2153c06b80d5033a06140ef81c1008e12ec5e6924d01360874071c70312e5036600186e70752085c561802311a608645e68ac0806f000c9138cab0dce0ea401386ab0676015c11084570e6200dc02780d7011203540c2816d03822f3410c828f0646180c30f93ca81af1b9c2c1886910d6470c202814f096a05842d7860681ab000c46283a90eee022403cc3db049d00de00186e7192e0ea410b8ac3006e23142198329159a06fc8d18df71581009e02b80270086021403f8083013a444c35f8f1904e2259416086e701da174c03c87b3028e07a403e8045016e0f843bb8f290e5228340bd8fbb02cd01f60018085013a0cec22b80d504ba021437384cb0e3a177403581f50315009e00280271956015c2e9807d165e2bec5928ad5154e078c88d86e72bae44d40da833512062e7442585b90b6e0cdc38080e280fb009c655805700fa44ac06b8b1b15e2355c3179135119634d43bb80890af6335c05b40d7a256489c373807904be1ecc5f28dc915de02dc3bb8f29238616bc0bd84b50c0e058205bc00307520cec32a8b530dfe1db43b784db041a35241c8402780060cec22b8057195602dc5978afb03fa2c9456a81e3100e44d495a8869004e266406b80d580061bcc18380d481af1b9c265871905e22ba44c687d6816f32ac02b807d016e05ac0c281591aae44d478c86bf2226009c16040b78006015c03e8cab0676115c1d5912b016e2c6c5788d570c5e34d489a87770112232c2bd830711121ecc32a85d71a9219fc26d815524f502de001912b06520cec22b825f0de60c1c57780b701ab09f42f640b780061b9c1d584cb0e3a013c56e823b280501f6002821715962b0c5648111100e2f5c6ab86bf10da04dc953823680f7231400185f721be15bc03d8d4908861a1c67094290a8a195c11793ca80f7000c21983a90bee437c13f935700ea09b42a283050e610186045806101a101a60018231045a4aa42e1405780ae17dc27785cb0a0a15bc2fc405780ae0214021807f01061b9c5eb806900fe021403c8031028d01e6001833b1dba222411d8431072101a603f80431e32097406380030676024c22b80618a520c1c30f4057802a00d600780348077000c0d6801e801f000c655833b0752003c018c003067600c201ac00306762b2c56a8a9103ae2b34018cfb31ed6023ca164015801a004e0018cab07560cec04984570a520c1c30f800f9d26000c6f28b27166e2c742c1825e801b000c1d5833b0126115c6f28529060e187c5664009a256097a002c34d0007003c00982d70006004c0068005002a0d044e0803a800b0014004800d0026003c1cd800303de00c41b6838b050a243c62192d304ae56cc260850f0df249b2018c0030182004c01881f8801f0a9400180c1001a004c0fc800f002a0d04018c9c10061003e001800f050206ac004800d00260ce41cd81f902461a946bb86f70f6600d40af836d0e6610ec621828517061394ad940358656030412e8035074d003e00181ab01820024186878b00260ce400682b70b12003c00a8341027228cc407400f8026002400182af001d004e152801280a71044791401b8a0a180c30f86288027000c0048128801f49ac1b64003854a006c0078009002602dc045807f000618544e0800501b20342009c00f0006004c55f8615138206a2009c0030026014c002801b0e5e18142d68009157207bc4df800f07361aac3c5805102be03fc89e815b24720e14651862b10d60fec058925b2166598c03c4053800a16b40078009157201ec65140138006002400d800f0c2a2704002805301b2002400993f7159a0d5c6db405380262b3a01cd5db01690076500888711161f0c86d80a112a5006e00d80b700720a9400d80830012022c03581c70246003c0fe921b12da007403181510322) (q (ReplayFast.packedGroup 6 0xe6044913506de21ac0d9862f296e18cc2018f19139600da006cad500060cec000839b021e213c35186fd16a604742eb8457001a114402b87df09b605540f8879d25f100061528000803b000c19d83a901e21ddc6f38d4d2381005e04580e902de07ac85683d71095000601c8001002e022c03f80a701a1000601c8043002e000404e81b9003a000c46283a900e20f6c31584f3025a16f49768126803b027403581b9003a016e041807f01da018c0a8805b18a5007600183a900d6032c0828117023e02bc027827d013e01140ec901f019e132c29d860909a617b2000c003007201fc021801700d6025c445888918be19b406e80ef0d561154277801d015e013c074816f1efe1f3c25584b9095e171c2e78203019e00ac1048971013e199c00081d881df000c002807f18be222444588070e2a020c0a88f19014e03a40b78f7f11a21f3c38684ab097212bc48e808704124c9c4958971015e199c149829711e608a4122855a812f000c218833b189a0ea413f8c1904ae041404b8a21019e076206ec0030eee005c1d4802d015900de0b0857b006d032e0658307020d00b639f832902ea00b206bc003075202b661e80208153063c06e4071815a04ea01cc2a5007203bc0548e79017a4fdc0878403011221a4315818f07f6005c03880ff02be035c001833b07521554086800307520cec27e83771b2e033c10c8c1904de0442086c00307520cec0f281972bee188a07fc00304ba03fc086888881ff0014044962d2cb225ac07f4071800639e400b850506760ea42a780710263057c2aa810b9b2e041e00183a906760e5460c85f5088a424a038c003265610c466b8070815316b401c80ef27ee043c201808922ea0fec43481070d56053c29381310152000a083c003020e00e4077808910d218ac9fb83fb002e07f41e084ab272a0c7c629843106763134098410781de00e49fb83fb026200e4077808910d218ac9fb83fb002e000c1de890d06764d2c6d4886f09fa024c11684748073041c09b80ef021e005c085862b027600e20a3c003118a0efc19281ef06420c9c2e28483006607342888153077203d4ade413b80060cec1d48433077214442858734826f005c0778107021e042c31580ad007104d68768f84815b000c28288c506760ea421986df03ce3d54038860f26ae13448d04071a67201c201cc08910d6100c202917503c654640b186e91a2202c4aa680ad1e3200e40b04107820e03bc044886b07f604c60018a190255041e00183bd026203bc044801706de21ac31583fb020e243407c8455278206542e7833f22b61a1424e81cb080243dc0b28c7a805b000c2e4802c8263000c077808906de21ac31583fb26e2041c095c003075221bc27e8219019e3694088c00306762b845428bf1153d043e044917506de21ac0c78acd0dd255340394107809e027c00b409b8006024419d8da908ae024c3f780750a261dc410382b1003e026a081c00307520cec7d187db118a11542198429297a4344a1682b100ee023c28b877082033e0c002886910d6063c5678ac1158602e407fc4bb0c9503ee0c0842681ef000c3ce92ed1e521ddc152833b0752013480288690c560de402b819b078d03c600183a9067600fc30d819681df005c053c0a70005038e00183a9067602041bb40dd8f6e36f485683d30591035e57a93d11662196481f80c3973a0cdc23140bd86de4fdc0cf814d296e1d84918403f80060ea419d861b1a92114413f95770c1e26ac12b8033007e073c3a140b5918a079c30540b39b2e1142055c0c3000502965408d5714f5005e15280168137000c1d58114812f000c07c8d0b285901e60018de5159901ce002858311ed01b604b850b10ae0fe2026c003118a0ea403981ed0a024d5c2e28d48807311ec01bc8d1111100867318002803b000c2778020802f005c04286e7003a018c03f804301da00dc04e81b7004b212c5ce86e72c420cdc6fa92e9222607ec35e8024806f007400b808500fe1b9c64b80370086444c031802b04e203b401c81e9221e02cc4258b9d03c100e6023824c806f000c03f833b07523e8c0a8823d0436221c79487b300060ea419d804b25da024c9e58663144d008625984c7098a36ac84d401780060ea400e80370072276c5978b01002e2bc4959814b0b422c6c627912b224200ac2bd80b50142222c44487cf165219b459388c508660f6c1dc4017800616b44ed83a9067637948958b27002e1aac0238b2919461e2c43583fb029e21bc29a958a802f000c19d83a91bca2c9c580802b22563e8c4ed8b1b276235dc89a8d3518a628040b08d610862008400b8563165224bc2f08f2903e6041402583971fce024c0364039806e00743738cab0b0600e4585804d1a822bec5ce884b2bae448419b816108c62f9c4b486071ba22772026c03919561b9c02680030d560cec1d48de5166e16b42c1804701562cf2026c00306760ea46f28b371f4607f4794804b25da024c9e580771432198c03280dc8097000c29484c50b1619cc1bd40398dce160c6558037003a46045eb804b007206140d893d1224202d201cc0030dce160c5eb825f0072489c06b808907520364462843306520c8419383db00f24484341802b152e000c37392270b06058419a804c80f3489c373858304be035c3c08777192e2f5c5758a95005627ec160817b080a) (ReplayFast.packedGroup 6 0x27c183801304fa509a009c0030676115c0fe809300260182022c1c9010900e601c8009024607f40b5805904a900e6001833b001207f4000839b1ff610c406e888903d2033410b40158fca164c41e400980720024000839b002a008c03e8045007601c402e828c808b00041cd80c3002900e6001800900020e6c00a802300fa0cec22a8fa300723ca408140398076050c76f812a8047000c19d802300f6011c01487e509d21a1c6c8810a802b0024000804500fa005403f8075200a000c19d839b032e1f9404c83ad1432007c1fd92ed040e21ac2688775028500560368045002a010c04e805b00d500560368009008a01f4000839b002a10a4083824300aa317c01c805d81ee03c202ac003067610c46cb8c18802b01b4004804500020e6c61a80971116000c336807d00a20d7402e833b032e1f9475883ad00aa592442b86c1002a0a3202ac00300ba0cec7588197075a50b4001866d01d65004272851b263e0154360409780060cec000839b032e0eb4218827f1832095cad9800309ca154c19d80010736146c254937f099203c4293807908f612b203ec00306761cfc1289347065217241c380ab1d720fa2036c009008a00040368151012e222a036c011005a000c008833b07363e8c0cb8eb101f2286400f942d07f6019412b9649072a4ddc0a1886a808b00240008047008a2b5403a8117019500a6001833b005101160048001008a0e6c036827d00fa10c499c8ee7111501f6001833b0c1e09fc60c80b704ae0472036c00306763fec758897b022e10c4445866d2641011e39f832902e90116001839b002202b201dc045074602ba016c00306760e6c6f280312b7e2a7a008c003012200b2004c0010736002403f803b015e0e8c02280470022000c19488c5037e10cc026824d0097468c794883e802301ac020801101390106001833b0126195c14a807b065223140df824b0d8a01045fb85d90065010609089ab235a542402083f8808f00240358085000200ec05783a3008a01fc02180830d7e3c64023809d00fa016a023c0030012000401d80af0746011404280830dce01fc5eb80431e32031c19d839b01261e74025403b80020e6c061800900060214091807f0de60952006c00308aa0c8419385f10c06051caf883b8801301b4006800900020e6c0618075008e01dc0018433118a051406c803a808f000465585ad0736030c355804701fa3a4c1b780b110d501de00180c3009a0cec4628321064e17c4301807707aa02d4239803309a243e41fc40c3800610cc46281ef242e17c436f84f30c064bb4193832480db002400680030652036421988c500da21a4435862b07f60ee40618380807721ac1fd803a8187142c6a4406d80060ca406c833b0d5616b40498527195621a4435814f08060b1c5e58aca801b003400480010a9e01b403acaa707462a32036c00301aa0514282804d08662314000839b10d221ac31583fb0dbe00ec190832708ce027c03b827f09a201b412d403b908236fc240402f918a17dc277802f19c2329c2e3400d8652002403d80d9001a2cbc87691c28023000c19d8457013e1cc42a7807b009a004431584f30eb2395a008c003009a0ca4125801109a20fe40c08f7116ba13f2008ce8b0005003600480030676115c04f807b06520364462886910d618ac1fd862507023a4c218888928ea3444aba4009801a00440048b2515aa2cbc5539135006a1b9c88d8d4115f64e9c061884a801300440068001195601d408380d3048600ec1d180091539034e008803480eb00440068cab006a01d46b88aef16362b2457f8df522420256895868280eb00440068035195600041cd8243021e025426280030f3a01d419d8eb123461ab497c809901a5025604a84c709b6034e0018d4908f2114488695b2812b000c97680db0b16015c200837f04fe025417d4011801a00041cd801116362c9456489d715fe44ac015868322422bbc077810c80230034000839b00222cbc56a8b0b0dce44d42c18111021a2a346a081e315f64e9c5ce80d31b39044600289ef04ba048c1d28ae9128a359c0b34011801a00041cd8059021a090c087801100ea1e7426280030676115c08f87df25f1004600884c709b6044208fc11505ca0446001833b08ae04541008450821f022401c8d570d7e2bc2008cc350022036e002862b00aa066406d84388023000c02b801113563062086c0030676024c2948289078217a409e4059800a09740008123074a25144a4891b195603bc1218f19226a076c02c912b02cd03be001833b1432007c04983fb045a14a443583c10112130402b95b3183100ee78c9135150626dc35f817c802b0bfc20081991f31003e04c84d309b60bfc33f815503323ca497c400d802a0034000839b0076003c08340b789a63932007c0030676003c077855309a600e43ef84db016e19fc17f81991e51041e54d83a3150103be2288d49013e44346cb403b80060054006803b060625ec08b8cf908d20c1c11d8211041a154c2fa84cb16e615dc3ba80ee81bb000c2fd80932546152c993401580060004006833b08ae027c194839b060e0054066827d0bda17bc27185d7023a0e3c1169364819b000c19d8457060e027c2a9897b022e116c11d85f50996138c2bb80eb019a05a4213807506b20374077ce9300722d9206ec2630c3d027e001959108a1)))) (q (q (ReplayFast.packedGroup 6 0xa021c3a9000500f62118002807703d4001403796b6000a01ac33b000500b61bf800280570de40014029867a000a012c40f000500661d58002802745d436880b0801b000c1168dfe8017000c000800d0a8e0004005800d054a038400183bf081e10ec240806f16d5003615280030002518c5c080130372002c092802500fe01ac006816d010a07a400c8e3702ad0096001807f000201ac04580ed04ba0efc20781230106068c006804480270a94001800500160004a318b8107a2004c044836f27ee45d431c863711ee006e16396408027000c005800128c6004c5c0825d001a05b402380190362576c02b8e35020a45aa00cc003077e103c2ff8505003608c419183c3051e04fc2f740138006002c000946307a2005c00680030002518c005926b00710036001840f02f2197a005c0030002518c1e880130032002c03f926b0a8e06dc031815103aa222a005c0030002004c00c83bf28c6103c028800d0015004e001800128c60efc20786171702004c01280ed00fe06e4041801d01d23dfc08d878504320dfc067855924d6018a012c0030002103ca3183bf0c2e004c005401d8006000420780de801b07bc46283252826120c21f808d0019002e00083d10016005e002808906de12b48ba9519031e52dc37485831ace23da009c0030652103c60d8441115e5442005c0030002103c02f800916b64014218824911150026001840f067a02ea000c2a50001001e0018dcf10d50006001801300160024000839b000e005c03a803b006a0cec00e8429186a012489580250f16328c435862b015202cc61a8553007a028401586251605009654383a31541007600180290d0e0cec0984017800600041cd800b004a079400380130676065c00b807f005a04d200bc003004a00041cd833b032e001c2a7800b03ca0024009801d008606dc00b802d805a189a00ec0030026001c2a78009001630d4012800107360cec0cb8553007a00dc05c804922423034050857b005642b456c801d16050126001833b00020e6c0538078806f004c0048c35159e2b8c9e88b05224225ac8958df5006e0074598403d95ea069c01e862b0c4900f654a878b15e658b4aa382651b0500b63f784db1421009600386ab0026002c0048001042e00942a781b0804b061464085a1004a01fc5978aa7167a44843468c570dce446c3c5826517ce0eec40c40258b4200b40128084805b448402c40078012002c009800103fa001c01d8107006a02f40788777014a355c1d18a94800f000c0098009033e07f4000839b024600b419d80390e2a065c2a9803d01060274045815100b6018c78c8751000d00f60018001005a004c004800b06760e6c01c819703ca07f405e84db0fde38cc43583fb01c500e60fe816b03620614338814b043500b600180090026002c0af81fd00020e6c19d8ffb0862222c444866d0f6600b40f293390e6500b60018009046a0562009c00b0002004c016803a806b00eca5283a30265004e005800107360144009800303de1cb2009c0030012002c000839b02be03e40098035042a00e404240358006002400580010736057c07c80350073000c19d8555285900d600580348027000c00580010736014407c85fb21d5002e0098009007a002c04e81b900d60074092400b800600f4009804904a2013c5208da9265600041cd8039022a4954005813509b6296a005c0030092004c004803d00164cac2188da911162224336805506de4fdcb16863901fd00e6001932b08620cec9a581390072335c09a40498006001401e80131b52154c995843104a2002c12e80090002048c2a783ad074a250c4a2894911ca0124030804300ba01fa030c009186a040402e8b0b15f62ba459e95db12d630340b3405d91121ecc39d84cb00ba1d4411b802b15b242ac575405d95c642ac57a403d8006004c99584451b520cec9a5800b001200041cd8349007a026c08a91ad021254241bc947107f60864435819280af001459480b909761e2c325886a808f0704574403d8842000a009c00b04ba002400082170026011c0c28cab00ae06c42d0803d010a01fc012c6e7004900f600285a12bb601645978b3d18ae1b9c01e8583173a117a02cccab170e00ac05080951651015e00181850676097422b8731013e154c02b808500fe01ac0f4821b031607248898edd037a170202bc1852aa2154c6558055096e56749fb863708f50156001862509b6140427980fb05fd011e00180010012002c10b80130676024c32b816d009e112c2b485f700aa000c004833b0126002c32b800102da085c009804f089615a465585ad0d56011c7498109096e02c49fb404780060cec0498657098a12cc34d85f10d8a4e0a009c003000a0cec12e81230a9e02fc1d281b1030a252464080470026015604281e903fe0682023cb2f15d21a3459e4013970e00ac04380a122262ca2005c003001600240fe800107360cec995934b086211140828013111622243d9803908520a248d68151195e03148568ca3094e18ac02b4039a6721f9a009c003000a002400581fd1b52154c995843104ba000409182af074a252444581512a5a32bc3a88ca301de021c01581128017001400180390012013c19d81fd04ba085c0b5816d089632ac00981b100160a2433881e90872052c31581850ad2024a009c003009e05b4225833b08ae) (ReplayFast.packedGroup 5 0x115c04f800d8fbe003a005c00102ee002c0008003008600d401880570635002e021803500c614a4005810d08ae0c1c2ec809e801700d437380dd003e013c10c938a800f00041954003818200061528003000e000401289c10041001e00380850016007407480070dce01fc00083d104a5002e00380850dce01fc00083d1043607a40e48719037a15845eb89528007001c001800b054a01fc000808b00522e2c068400b800202140058039004a13bc02285b5011a01f40b982190d02064c030803280170a940008025001603840e48431010600dc77184850906006403740038006000401c8001004a00540148019011a00ac03880490019001e00b801b00264fdc1fd8007004101160148d590be214aa010c00b00024d245b58043030201940164007800e27040004017808a001c00d80010032005c716806d0a524b4a001c0030001006e0538006802f00845cf80870df205cc3494015800202ac0284013802a0074044886b06de063c8ba800107a2005c35580130c6e006c02c4017802a007400083d1002d005600380150089000e0148e2d00062e7c37c817300b500560008025001600a439f8063065201ac00a809508de231439540518052039402f92d329a201940524007800e01160008039804a2dac032807a800f0a940038001170200e4749808900020f444358cab06de18e431b807280730004030800b000e0114014801d0072028c2f8860300aa11bc02940458002011400c80250052014421d84b70b02024c31580e701c101460008019004a10ec5b581191d0604bc02882b2808b01140004061887a0ab404140458032019a003c007001b00040148019008a01f4012800b08764d244d580c904ea120423f8ee30dae01a2003c097001a3a4c00c80010052001a024c00100c200a4031808d004a002c01785290a2a01247718401281a134c237400d801a000204bc2a5012d00360148019001a38b411c86fd01420e4c04c8212812f02243bb8001015600a40128019011a018c0308097014214a404e851f24661d042608f908157000401480e500c5016e02d822b0d3d000e98e800281530f6c00140a586fa000a050c66300050276332800281370eb40014099a62e000a04bc141000502560e18002812709fc0014005800a10e2048c4330005023e22a8002811b18ec00140879a0e000a041c369000501f618c800280f721bc001407999f2000a03ac451000501c60478002803f007c001406d921a000a035c0910005018e049800280c3266c001405d9b2e000a02dc45d0005016600288f680af37940014051848e000a027c3c10005012624f8002808f518c00140459f46)) (q (ReplayFast.packedGroup 3 0xfc3bb8d568013000c00080070672010c01a820b000a026c9a392b5063603c47948081007600f40164007800e035c0024007802200161528001000e001424480430186024402688c501523ca401380b500ee012a003c001000a06ac000802f05020adc2328043011e010401840058002000c0d58339000a001c105862f0002002c02f8009006e32d4140400b86de000a003c005008e009421d93490e4a00e2002c003000e000419c81ab0016082c317800d07ce0012006c0010006003c19c800b041618bc1b78043006a003403c809f1a9201d4886805c801f0004005820b02ee0adc75683c5001e03cc140400f806a) (q (ReplayFast.packedGroup 1 0x418d4005814e0a940028001025100160008007000a010c00488c5009a008c0488077037e012c24440098002000c003820b000a0ce400492b50636) (ReplayFast.packedGroup 0 0x18001006a010c02b4001800a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471483 : (runProg 6 (evenMask 217) (s2471483,get4 s2471483 0) p2471483).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z764 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h32 h44 h45 h50 h52 h58 h59 h61 h64 h91 h96 h100 h105 h114 h122 h123 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2471483 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2856,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z811 1),Z3946,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1488,Z2259⟩,⟨⟨(R u7 Z295 7),(R Z3210 u122 122),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z993,Z4024,Z993,Z993⟩,(R u96 Z1635 96),Z2410⟩,⟨⟨Z472,Z3415,Z472,Z472⟩,⟨(R u71 Z1152 71),Z4126,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R (R (R Z1823 u44 44) u52 52) u164 164),(R Z2537 u114 114)⟩,⟨⟨(R u6 Z641 6),Z3743,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u91 Z1349 91),Z2019,(R u50 Z2758 50)⟩⟩,⟨⟨⟨Z35,Z2890,Z35,Z35⟩,⟨Z856,Z3968,Z856,Z856⟩,(R u96 Z1518 96),(R Z2324 u105 105)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3292,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1034,Z4044,Z1034,Z1034⟩,(R u65 Z1676 65),Z2430⟩,⟨⟨Z522,Z3491,Z522,Z522⟩,⟨(R u96 Z1198 96),Z4144,(R u96 Z1198 96),(R u96 Z1198 96)⟩,Z1895,Z2621⟩,⟨⟨(R u70 Z676 70),Z3854,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1391,(R u57 Z2067 57),Z2787⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2910,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z911,Z3984,Z911,Z911⟩,(R u96 Z1564 96),(R Z2353 u45 45)⟩,⟨⟨(R u65 Z396 65),(R u96 Z3308 96),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1069 6),(R Z4078 u100 100),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1724,Z2465⟩,⟨⟨Z556,Z3559,Z556,Z556⟩,⟨(R u121 Z1252 121),Z4166,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1940 70),Z2682⟩,⟨⟨(R u71 Z717 71),Z3908,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u96 Z1414 96),Z2156,Z2813⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z3102 u122 122) u123 123),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z953,Z4006,Z953,Z953⟩,(R u96 Z1617 96),Z2372⟩,⟨⟨Z440,Z3352,Z440,Z440⟩,⟨Z1105,(R Z4108 u100 100),Z1105,Z1105⟩,Z1772,Z2486⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3642,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R (R Z1292 u58 58) u154 154),(R u7 Z1976 7),Z2732⟩,⟨⟨(R u96 Z768 96),Z3930,(R u96 Z768 96),(R u96 Z768 96)⟩,(R (R Z1453 u61 61) u157 157),(R (R (R Z2195 u44 44) u59 59) u171 171),Z2836⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2862,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z826 65),Z3952,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1500,Z2268⟩,⟨⟨(R u71 Z301 71),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1000,Z4029,Z1000,Z1000⟩,(R u96 Z1639 96),Z2414⟩,⟨⟨Z481,Z3425,Z481,Z481⟩,⟨Z1158,Z4130,Z1158,Z1158⟩,(R (R Z1874 u5 5) u45 45),(R u50 Z2560 50)⟩,⟨⟨(R u6 Z648 6),Z3754,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u91 Z1359 91),Z2028,Z2762⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2896,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z866,Z3972,Z866,Z866⟩,(R u96 Z1523 96),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3296,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1041,Z4049,Z1041,Z1041⟩,(R Z1687 u105 105),Z2434⟩,⟨⟨Z532,Z3501,Z532,Z532⟩,⟨(R u96 Z1207 96),Z4154,(R u96 Z1207 96),(R u96 Z1207 96)⟩,(R u6 Z1912 6),Z2627⟩,⟨⟨Z686,Z3896,Z686,Z686⟩,(R u96 (R u91 Z1402 91) 96),(R u57 Z2080 57),(R Z2800 u114 114)⟩⟩,⟨⟨⟨Z162,(R u57 Z2928 57),Z162,Z162⟩,⟨(R u91 Z926 91),(R Z3992 u100 100),(R u91 Z926 91),(R u91 Z926 91)⟩,(R u96 Z1569 96),Z2358⟩,⟨⟨(R u65 Z408 65),Z3317,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1076 6),Z4082,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R (R Z1745 u100 100) u114 114),Z2471⟩,⟨⟨Z563,Z3586,Z563,Z563⟩,(R u121 Z1260 121),(R u70 Z1947 70),(R (R Z2697 u100 100) u114 114)⟩,⟨⟨(R u71 Z726 71),(R Z3916 u100 100),(R u71 Z726 71),(R u71 Z726 71)⟩,(R u96 Z1418 96),(R Z2165 u105 105),Z2818⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z972 u148 148),Z4010,(R Z972 u148 148),(R Z972 u148 148)⟩,(R u96 Z1622 96),Z2380⟩,⟨⟨Z448,Z3373,Z448,Z448⟩,⟨(R u7 Z1120 7),(R Z4112 u100 100),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1789,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨Z613,Z3661,Z613,Z613⟩,Z1296,(R u71 Z1991 71),Z2742⟩,⟨⟨(R u96 Z777 96),Z3934,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1460,Z2205,Z2840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z834 65),Z3958,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u96 Z1509 96),(R Z2273 u100 100)⟩,⟨⟨(R u71 Z309 71),Z3247,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1004,Z4034,Z1004,Z1004⟩,(R u1 Z1649 1),Z2419⟩,⟨⟨Z504,Z3445,Z504,Z504⟩,⟨(R Z1184 u32 32),(R Z4135 u45 45),(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1880,(R (R (R u50 Z2566 50) u58 58) u178 178)⟩,⟨⟨(R Z656 u142 142),Z3813,(R Z656 u142 142),(R Z656 u142 142)⟩,(R (R u91 Z1370 91) u123 123),Z2039,Z2767⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2901,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z882,Z3976,Z882,Z882⟩,Z1534,Z2342⟩,⟨⟨(R u1 Z370 1),(R u96 Z3300 96),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1051 u69 69),(R Z4054 u45 45),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1698,Z2444⟩,⟨⟨(R Z548 u140 140),Z3519,(R Z548 u140 140),(R Z548 u140 140)⟩,⟨(R u57 Z1225 57),Z4158,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1920 6),Z2639⟩,⟨⟨(R u7 Z695 7),Z3900,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u96 (R u91 Z1406 91) 96),Z2124,(R Z2805 u114 114)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3052,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u91 Z933 91),Z3996,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u91 Z1573 91),Z2362⟩,⟨⟨Z424,Z3321,Z424,Z424⟩,⟨(R u70 Z1091 70),Z4087,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1751,Z2476⟩,⟨⟨Z571,Z3609,Z571,Z571⟩,Z1272,Z1952,Z2707⟩,⟨⟨(R u71 Z732 71),Z3920,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1428,(R Z2169 u122 122),Z2823⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3198,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R (R Z976 u52 52) u148 148),Z4014,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,(R u96 Z1626 96),Z2388⟩,⟨⟨Z454,Z3380,Z454,Z454⟩,⟨(R u7 Z1129 7),Z4117,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1797 u100 100),(R u57 Z2502 57)⟩,⟨⟨Z622,Z3670,Z622,Z622⟩,Z1309,(R u71 Z1999 71),(R Z2750 u125 125)⟩,⟨⟨Z787,Z3938,Z787,Z787⟩,(R Z1476 u125 125),(R (R Z2220 u105 105) u123 123),Z2845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z845,(R Z3962 u45 45),Z845,Z845⟩,Z1513,Z2306⟩,⟨⟨(R u71 Z313 71),(R (R Z3260 u123 123) u125 125),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1025 u5 5),(R Z4039 u45 45),(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1656 1),Z2424⟩,⟨⟨(R u91 Z512 91),Z3472,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u96 Z1191 96),(R Z4139 u45 45),(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1886,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R u70 Z668 70),Z3820,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R u91 Z1374 91) u123 123),(R Z2059 u100 100),Z2777⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2906,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z897 u114 114),Z3980,(R Z897 u114 114),(R Z897 u114 114)⟩,(R (R Z1559 u27 27) u32 32),Z2348⟩,⟨⟨(R u1 Z379 1),Z3304,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1057,Z4059,Z1057,Z1057⟩,(R u50 Z1705 50),(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3546,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,⟨(R Z1237 u27 27),Z4162,(R Z1237 u27 27),(R Z1237 u27 27)⟩,(R u6 Z1925 6),(R Z2645 u123 123)⟩,⟨⟨(R u7 Z703 7),Z3904,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u91 Z1410 91),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2809⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3098,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u91 Z942 91),Z4000,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u91 Z1579 91),Z2367⟩,⟨⟨Z431,Z3325,Z431,Z431⟩,⟨(R u70 Z1099 70),(R Z4103 u100 100),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1760,Z2482⟩,⟨⟨Z577,Z3633,Z577,Z577⟩,Z1281,(R u7 Z1967 7),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z752,Z3924,Z752,Z752⟩,Z1442,Z2188,Z2832⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z3206 u122 122) u125 125),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z984,(R Z4020 u100 100),Z984,Z984⟩,(R u96 Z1631 96),Z2399⟩,⟨⟨Z463,Z3386,Z463,Z463⟩,⟨(R u71 Z1144 71),Z4121,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1812,(R u121 Z2528 121)⟩,⟨⟨(R Z630 u69 69),Z3697,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1318 u122 122),(R u71 Z2004 71),(R u50 Z2754 50)⟩,⟨⟨(R u1 Z800 1),Z3942,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1480 u125 125),Z2252,Z2850⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2857,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z814 u145 145),Z3947,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1490,Z2261⟩,⟨⟨(R u7 Z296 7),Z3211,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z995,Z4026,Z995,Z995⟩,(R u96 Z1636 96),Z2411⟩,⟨⟨Z473,Z3417,Z473,Z473⟩,⟨(R u71 Z1153 71),Z4127,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R (R (R Z1824 u44 44) u52 52) u164 164),(R u50 Z2547 50)⟩,⟨⟨(R u6 Z642 6),Z3745,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u91 Z1351 91),Z2022,(R u50 Z2759 50)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2891,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u50 Z858 50),Z3969,(R u50 Z858 50),(R u50 Z858 50)⟩,(R u96 Z1519 96),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3293,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1035,Z4045,Z1035,Z1035⟩,(R u65 Z1679 65),Z2431⟩,⟨⟨Z527,Z3495,Z527,Z527⟩,⟨(R u96 Z1200 96),Z4145,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R Z1900 u69 69),Z2623⟩,⟨⟨(R u70 Z677 70),Z3866,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1395,(R u57 Z2072 57),Z2788⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2911,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z919 u27 27),Z3987,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u96 (R u91 Z1565 91) 96),(R Z2354 u45 45)⟩,⟨⟨(R u65 Z399 65),(R u96 Z3309 96),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1071 6),Z4079,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R (R Z1742 u100 100) u114 114),Z2467⟩,⟨⟨Z557,Z3581,Z557,Z557⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4167,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R u70 Z1941 70),Z2691⟩,⟨⟨(R u71 Z720 71),Z3911,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1415,Z2158,Z2814⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3104 u122 122),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z957,Z4007,Z957,Z957⟩,(R u96 Z1618 96),Z2374⟩,⟨⟨Z442,Z3353,Z442,Z442⟩,⟨Z1110,(R Z4109 u100 100),Z1110,Z1110⟩,Z1783,Z2487⟩,⟨⟨Z609,Z3644,Z609,Z609⟩,(R (R Z1293 u58 58) u154 154),(R u7 Z1977 7),Z2733⟩,⟨⟨(R u96 Z771 96),Z3931,(R u96 Z771 96),(R u96 Z771 96)⟩,(R (R Z1454 u61 61) u157 157),(R (R Z2196 u59 59) u171 171),Z2837⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2863,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z828 65),(R Z3955 u100 100),(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1502 u32 32),(R Z2270 u100 100)⟩,⟨⟨(R u71 Z302 71),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1001,Z4030,Z1001,Z1001⟩,Z1640,Z2415⟩,⟨⟨(R Z495 u27 27),Z3427,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨Z1163,Z4131,Z1163,Z1163⟩,(R (R Z1876 u5 5) u45 45),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R u6 Z650 6),Z3756,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u91 Z1360 91),Z2033,(R u50 Z2764 50)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2897,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z872,Z3973,Z872,Z872⟩,Z1525,Z2329⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u96 Z3297 96),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1043,(R Z4051 u100 100),Z1043,Z1043⟩,Z1693,Z2435⟩,⟨⟨Z535,Z3505,Z535,Z535⟩,⟨Z1212,Z4155,Z1212,Z1212⟩,(R u6 Z1914 6),Z2630⟩,⟨⟨(R u7 Z688 7),Z3897,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u91 Z1403 91),(R Z2086 u45 45),(R Z2801 u114 114)⟩⟩,⟨⟨⟨Z163,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z163,Z163⟩,⟨Z928,Z3993,Z928,Z928⟩,(R u96 Z1570 96),Z2359⟩,⟨⟨(R u65 Z411 65),Z3318,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1077 6),Z4084,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1746,Z2472⟩,⟨⟨Z564,Z3598,Z564,Z564⟩,(R u121 Z1261 121),(R u70 Z1949 70),(R (R Z2699 u100 100) u114 114)⟩,⟨⟨(R u71 Z727 71),Z3917,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u96 Z1419 96),(R (R Z2166 u105 105) u122 122),Z2819⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R (R Z973 u52 52) u148 148),Z4011,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,(R u96 Z1623 96),Z2381⟩,⟨⟨Z450,Z3375,Z450,Z450⟩,⟨(R u7 Z1124 7),Z4113,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1794 u100 100),(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨Z616,Z3663,Z616,Z616⟩,Z1301,(R u71 Z1993 71),Z2745⟩,⟨⟨Z778,Z3935,Z778,Z778⟩,Z1462,Z2214,Z2841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z2882 u52 52) u184 184),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z835 65),Z3959,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 Z1510 96),(R Z2274 u100 100)⟩,⟨⟨(R u71 Z310 71),Z3257,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1013,(R Z4036 u100 100),Z1013,Z1013⟩,(R u1 Z1650 1),Z2420⟩,⟨⟨(R u91 Z506 91),Z3446,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R Z1187 u32 32),(R Z4136 u45 45),(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1881,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R u70 Z661 70),Z3816,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R u91 Z1371 91) u123 123),Z2040,Z2768⟩⟩,⟨⟨⟨Z88,Z2902,Z88,Z88⟩,⟨(R Z894 u114 114),Z3977,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1549,Z2343⟩,⟨⟨(R u1 Z373 1),Z3301,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1053 u69 69),Z4055,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u50 Z1699 50),(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R (R Z549 u44 44) u140 140),Z3521,(R (R Z549 u44 44) u140 140),(R (R Z549 u44 44) u140 140)⟩,⟨(R u57 Z1226 57),Z4159,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1921 6),(R Z2641 u123 123)⟩,⟨⟨(R u7 Z697 7),Z3901,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u96 (R u91 Z1407 91) 96),Z2126,Z2806⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3095,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u91 Z935 91),(R Z3997 u45 45),(R u91 Z935 91),(R u91 Z935 91)⟩,Z1575,Z2363⟩,⟨⟨Z425,Z3322,Z425,Z425⟩,⟨(R u70 Z1093 70),Z4088,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1752,Z2477⟩,⟨⟨Z574,Z3610,Z574,Z574⟩,Z1274,Z1958,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z739,(R Z3921 u45 45),Z739,Z739⟩,Z1430,Z2170,Z2824⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3200,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R (R Z977 u52 52) u148 148),Z4015,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,(R u96 Z1627 96),Z2389⟩,⟨⟨Z457,Z3382,Z457,Z457⟩,⟨(R u7 Z1130 7),Z4118,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1800,(R u57 Z2503 57)⟩,⟨⟨Z625,Z3689,Z625,Z625⟩,Z1312,(R u71 Z2000 71),(R Z2751 u125 125)⟩,⟨⟨Z792,Z3939,Z792,Z792⟩,(R Z1477 u125 125),(R Z2221 u123 123),Z2846⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2887,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z847,Z3963,Z847,Z847⟩,Z1514,Z2311⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3261 u125 125),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1027 u5 5),Z4040,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1661 u161 161),Z2425⟩,⟨⟨Z513,Z3473,Z513,Z513⟩,⟨Z1193,Z4141,Z1193,Z1193⟩,Z1889,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R u70 Z670 70),Z3823,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1375,(R Z2060 u100 100),Z2781⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2907,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z898,Z3981,Z898,Z898⟩,(R u96 (R u91 Z1561 91) 96),(R Z2350 u45 45)⟩,⟨⟨(R u1 Z383 1),(R u96 Z3305 96),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1063 6),Z4060,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u50 Z1707 50),Z2462⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3547,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4163,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,(R Z1926 u166 166),(R Z2646 u123 123)⟩,⟨⟨(R u7 Z704 7),Z3905,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u91 Z1411 91),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2810⟩⟩,⟨⟨⟨(R u6 Z260 6),(R (R Z3099 u122 122) u123 123),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z947,Z4003,Z947,Z947⟩,(R u96 Z1614 96),Z2368⟩,⟨⟨Z433,Z3327,Z433,Z433⟩,⟨(R u70 Z1100 70),(R (R Z4104 u45 45) u100 100),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1763,Z2483⟩,⟨⟨Z578,Z3635,Z578,Z578⟩,Z1283,(R u7 Z1968 7),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R Z760 u32 32),Z3927,(R Z760 u32 32),(R Z760 u32 32)⟩,(R (R Z1450 u61 61) u157 157),(R (R (R Z2191 u44 44) u59 59) u171 171),Z2833⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z3207 u122 122) u125 125),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z986,Z4021,Z986,Z986⟩,(R u96 Z1632 96),Z2401⟩,⟨⟨Z466,Z3388,Z466,Z466⟩,⟨(R u71 Z1146 71),Z4122,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R (R (R Z1820 u44 44) u52 52) u164 164),(R u121 Z2529 121)⟩,⟨⟨Z633,Z3699,Z633,Z633⟩,(R Z1319 u122 122),Z2005,Z2755⟩,⟨⟨(R u1 Z804 1),Z3943,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1481,Z2253,Z2853⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2858,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z821 65),Z3948,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1491,Z2262⟩,⟨⟨(R u7 Z297 7),Z3231,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z998,Z4027,Z998,Z998⟩,(R u96 Z1637 96),Z2412⟩,⟨⟨Z474,Z3422,Z474,Z474⟩,⟨(R u71 Z1155 71),Z4128,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R (R (R Z1825 u44 44) u52 52) u164 164),(R u50 Z2548 50)⟩,⟨⟨(R u6 Z644 6),Z3746,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u91 Z1354 91),Z2023,(R u50 Z2760 50)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2892,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u50 Z860 50),Z3970,(R u50 Z860 50),(R u50 Z860 50)⟩,(R u96 Z1520 96),(R Z2326 u125 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u96 Z3294 96),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1037,Z4046,Z1037,Z1037⟩,(R u65 Z1682 65),Z2432⟩,⟨⟨Z528,Z3498,Z528,Z528⟩,⟨Z1202,Z4146,Z1202,Z1202⟩,(R Z1901 u69 69),Z2624⟩,⟨⟨(R u70 Z679 70),Z3868,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1396 u27 27) u32 32),(R u57 Z2074 57),Z2793⟩⟩,⟨⟨⟨Z141,(R u57 Z2926 57),Z141,Z141⟩,⟨(R Z924 u27 27),Z3988,(R Z924 u27 27),(R Z924 u27 27)⟩,(R u96 (R u91 Z1566 91) 96),Z2356⟩,⟨⟨(R u65 Z402 65),(R u96 Z3310 96),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1073 6),Z4080,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R (R Z1743 u100 100) u114 114),Z2468⟩,⟨⟨Z560,Z3582,Z560,Z560⟩,(R u121 (R u91 Z1257 91) 121),(R u70 Z1944 70),(R (R Z2694 u100 100) u114 114)⟩,⟨⟨(R u71 Z721 71),Z3912,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1416,Z2161,Z2815⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3158,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z962,Z4008,Z962,Z962⟩,(R u96 Z1620 96),Z2377⟩,⟨⟨Z443,Z3357,Z443,Z443⟩,⟨(R u7 Z1116 7),(R Z4110 u100 100),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1784,Z2488⟩,⟨⟨Z610,Z3645,Z610,Z610⟩,(R (R Z1294 u58 58) u154 154),(R u7 Z1978 7),Z2736⟩,⟨⟨Z772,Z3932,Z772,Z772⟩,Z1457,Z2201,Z2838⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2869,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z830 65),(R Z3956 u100 100),(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1505 u32 32),(R Z2271 u100 100)⟩,⟨⟨(R u71 Z303 71),Z3245,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1002,Z4031,Z1002,Z1002⟩,(R u1 Z1644 1),Z2416⟩,⟨⟨(R Z500 u27 27),Z3441,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨Z1170,(R Z4132 u45 45),Z1170,Z1170⟩,(R (R Z1878 u5 5) u45 45),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R u6 Z651 6),Z3810,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u91 Z1362 91),Z2034,(R u50 Z2765 50)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2898,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z873,Z3974,Z873,Z873⟩,Z1526,Z2340⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3298,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1045,Z4052,Z1045,Z1045⟩,Z1695,Z2437⟩,⟨⟨Z538,Z3506,Z538,Z538⟩,⟨Z1216,Z4156,Z1216,Z1216⟩,(R u6 Z1915 6),Z2632⟩,⟨⟨(R u7 Z691 7),Z3898,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u91 Z1404 91),Z2117,(R Z2802 u114 114)⟩⟩,⟨⟨⟨Z164,(R u121 Z2943 121),Z164,Z164⟩,⟨(R u91 Z929 91),Z3994,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u91 Z1571 91),Z2360⟩,⟨⟨(R Z417 u105 105),Z3319,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u70 Z1086 70),Z4085,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1748,Z2473⟩,⟨⟨Z566,Z3602,Z566,Z566⟩,Z1269,(R u70 Z1950 70),Z2700⟩,⟨⟨(R u71 Z729 71),Z3918,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u96 Z1420 96),(R (R Z2167 u105 105) u122 122),Z2820⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R (R Z974 u52 52) u148 148),Z4012,(R (R Z974 u52 52) u148 148),(R (R Z974 u52 52) u148 148)⟩,(R u96 Z1624 96),Z2382⟩,⟨⟨Z451,Z3376,Z451,Z451⟩,⟨(R u7 Z1126 7),(R Z4114 u45 45),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1795 u100 100),(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨Z618,Z3665,Z618,Z618⟩,Z1303,(R u71 Z1994 71),(R Z2747 u125 125)⟩,⟨⟨(R u96 Z781 96),Z3936,(R u96 Z781 96),(R u96 Z781 96)⟩,Z1468,(R (R Z2217 u105 105) u123 123),Z2843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z2883 u64 64) u184 184),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z837 65),Z3960,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u96 Z1511 96),(R Z2275 u100 100)⟩,⟨⟨(R u71 Z311 71),(R (R Z3258 u123 123) u125 125),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1019,Z4037,Z1019,Z1019⟩,(R u1 Z1653 1),Z2421⟩,⟨⟨Z507,Z3469,Z507,Z507⟩,⟨(R Z1189 u32 32),(R Z4137 u45 45),(R Z1189 u32 32),(R Z1189 u32 32)⟩,Z1883,Z2594⟩,⟨⟨(R u70 Z664 70),Z3817,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R u91 Z1372 91) u123 123),Z2045,(R u50 Z2770 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2903,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z895 u114 114),Z3978,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1550,Z2345⟩,⟨⟨(R u1 Z376 1),Z3302,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1055 u69 69),Z4057,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u50 Z1701 50),(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3524,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,⟨(R u57 Z1234 57),Z4160,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1923 6),(R Z2642 u123 123)⟩,⟨⟨(R u7 Z700 7),Z3902,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u96 (R u91 Z1408 91) 96),Z2135,Z2807⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3096,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z937,(R Z3998 u45 45),Z937,Z937⟩,Z1576,Z2365⟩,⟨⟨Z427,Z3323,Z427,Z427⟩,⟨(R u70 Z1095 70),Z4089,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1754,Z2479⟩,⟨⟨Z575,Z3611,Z575,Z575⟩,Z1277,(R u7 Z1962 7),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z743,(R Z3922 u45 45),Z743,Z743⟩,Z1433,Z2181,Z2829⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3204,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z978,Z4016,Z978,Z978⟩,(R u96 Z1628 96),Z2390⟩,⟨⟨Z459,Z3384,Z459,Z459⟩,⟨(R u71 Z1139 71),Z4119,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1803,(R u57 Z2505 57)⟩,⟨⟨(R Z627 u69 69),Z3690,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1316,(R u71 Z2002 71),(R Z2752 u125 125)⟩,⟨⟨(R u1 Z795 1),Z3940,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1478 u125 125),(R (R Z2222 u105 105) u123 123),Z2847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2888,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u50 Z849 50),Z3964,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1516,Z2317⟩,⟨⟨Z315,(R (R Z3263 u123 123) u125 125),Z315,Z315⟩,⟨(R Z1028 u5 5),Z4042,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u65 Z1670 65),Z2427⟩,⟨⟨(R u91 Z516 91),Z3488,(R u91 Z516 91),(R u91 Z516 91)⟩,⟨(R u96 Z1194 96),Z4142,(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1890,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R u70 Z673 70),Z3824,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1389,Z2061,Z2782⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2908,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z902,Z3982,Z902,Z902⟩,(R u96 Z1562 96),(R Z2351 u45 45)⟩,⟨⟨(R u1 Z386 1),(R u96 Z3306 96),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1065 6),Z4061,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u50 Z1710 50),Z2463⟩,⟨⟨Z554,Z3550,Z554,Z554⟩,⟨(R u121 Z1249 121),Z4164,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1935 70),Z2678⟩,⟨⟨(R u7 Z706 7),Z3906,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 Z1412 96),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2811⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3100 u122 122) u123 123),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z951,Z4004,Z951,Z951⟩,(R u96 Z1615 96),Z2369⟩,⟨⟨Z434,Z3328,Z434,Z434⟩,⟨(R u70 Z1102 70),(R Z4105 u100 100),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1768,Z2484⟩,⟨⟨Z579,Z3639,Z579,Z579⟩,Z1286,(R u7 Z1973 7),Z2727⟩,⟨⟨(R Z763 u32 32),Z3928,(R Z763 u32 32),(R Z763 u32 32)⟩,(R (R Z1451 u61 61) u157 157),(R (R (R Z2193 u44 44) u59 59) u171 171),Z2834⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3208 u125 125),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z990,Z4022,Z990,Z990⟩,(R u96 Z1633 96),(R Z2404 u45 45)⟩,⟨⟨Z468,Z3390,Z468,Z468⟩,⟨(R u71 Z1148 71),(R Z4123 u45 45),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R (R Z1821 u44 44) u164 164),(R u121 Z2531 121)⟩,⟨⟨(R u6 Z635 6),Z3703,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1320 u122 122),Z2011,Z2756⟩,⟨⟨(R u1 Z806 1),Z3944,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1486,Z2255,Z2854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2859,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z824 65),Z3951,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1499,Z2265⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z999,Z4028,Z999,Z999⟩,(R u96 Z1638 96),Z2413⟩,⟨⟨Z478,Z3424,Z478,Z478⟩,⟨(R u71 Z1156 71),Z4129,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1852,(R u50 Z2551 50)⟩,⟨⟨(R u6 Z647 6),Z3749,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u91 Z1356 91),Z2025,Z2761⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2895,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u50 Z863 50),Z3971,(R u50 Z863 50),(R u50 Z863 50)⟩,(R u96 Z1522 96),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3295,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1039,Z4047,Z1039,Z1039⟩,(R u65 Z1685 65),Z2433⟩,⟨⟨Z529,Z3500,Z529,Z529⟩,⟨(R u96 Z1204 96),Z4153,(R u96 Z1204 96),(R u96 Z1204 96)⟩,Z1905,Z2626⟩,⟨⟨Z682,Z3895,Z682,Z682⟩,(R (R Z1400 u27 27) u32 32),(R u57 Z2078 57),Z2794⟩⟩,⟨⟨⟨Z161,(R u57 Z2927 57),Z161,Z161⟩,⟨Z925,(R Z3991 u100 100),Z925,Z925⟩,(R u96 (R u91 Z1567 91) 96),Z2357⟩,⟨⟨(R u65 Z405 65),Z3311,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1074 6),(R Z4081 u45 45),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1744 u114 114),Z2470⟩,⟨⟨Z562,Z3585,Z562,Z562⟩,(R u121 (R u91 Z1258 91) 121),(R u70 Z1946 70),(R (R Z2696 u100 100) u114 114)⟩,⟨⟨(R u71 Z723 71),(R Z3915 u100 100),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1417,(R (R Z2164 u105 105) u122 122),Z2817⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3178,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z963,Z4009,Z963,Z963⟩,(R u96 Z1621 96),Z2379⟩,⟨⟨Z446,Z3372,Z446,Z446⟩,⟨(R u7 Z1118 7),(R Z4111 u100 100),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1786,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨Z612,Z3651,Z612,Z612⟩,(R (R Z1295 u58 58) u154 154),(R u71 Z1988 71),Z2738⟩,⟨⟨(R u96 Z775 96),Z3933,(R u96 Z775 96),(R u96 Z775 96)⟩,Z1459,Z2203,Z2839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z832 65),Z3957,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u96 Z1508 96),Z2272⟩,⟨⟨(R u71 Z308 71),Z3246,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1003,Z4032,Z1003,Z1003⟩,(R u1 Z1647 1),Z2418⟩,⟨⟨(R u91 Z503 91),Z3443,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨Z1176,(R Z4134 u45 45),Z1176,Z1176⟩,Z1879,(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R u6 Z653 6),Z3811,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u91 Z1365 91),Z2035,(R u50 Z2766 50)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2900,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z876,Z3975,Z876,Z876⟩,Z1532,Z2341⟩,⟨⟨Z368,(R u96 Z3299 96),Z368,Z368⟩,⟨Z1048,Z4053,Z1048,Z1048⟩,(R u50 Z1696 50),Z2439⟩,⟨⟨Z544,Z3517,Z544,Z544⟩,⟨(R u57 Z1223 57),Z4157,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1918 6),Z2636⟩,⟨⟨(R u7 Z694 7),Z3899,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u91 Z1405 91),Z2122,(R Z2804 u114 114)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z931,Z3995,Z931,Z931⟩,(R u91 Z1572 91),Z2361⟩,⟨⟨Z421,Z3320,Z421,Z421⟩,⟨(R u70 Z1089 70),Z4086,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1749,Z2474⟩,⟨⟨Z569,Z3606,Z569,Z569⟩,Z1271,(R u70 Z1951 70),Z2704⟩,⟨⟨(R u71 Z730 71),Z3919,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1421,(R (R Z2168 u105 105) u122 122),Z2821⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R (R Z975 u52 52) u148 148),Z4013,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,(R u96 Z1625 96),Z2387⟩,⟨⟨Z453,Z3378,Z453,Z453⟩,⟨(R u7 Z1127 7),Z4115,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1796 u100 100),(R u57 Z2499 57)⟩,⟨⟨Z619,Z3668,Z619,Z619⟩,Z1307,(R u71 Z1997 71),(R Z2748 u125 125)⟩,⟨⟨(R u96 Z784 96),Z3937,(R u96 Z784 96),(R u96 Z784 96)⟩,Z1471,(R (R Z2219 u105 105) u123 123),Z2844⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z840,(R Z3961 u45 45),Z840,Z840⟩,Z1512,Z2304⟩,⟨⟨(R u71 Z312 71),(R (R Z3259 u123 123) u125 125),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1022,Z4038,Z1022,Z1022⟩,(R u1 Z1655 1),Z2422⟩,⟨⟨(R u91 Z510 91),Z3470,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨Z1190,(R Z4138 u45 45),Z1190,Z1190⟩,Z1884,Z2613⟩,⟨⟨(R u70 Z667 70),Z3818,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R u91 Z1373 91) u123 123),Z2051,(R u50 Z2771 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2904,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z896 u114 114),Z3979,(R Z896 u114 114),(R Z896 u114 114)⟩,(R (R Z1555 u27 27) u32 32),Z2346⟩,⟨⟨(R u1 Z377 1),(R u96 Z3303 96),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1056 u69 69),Z4058,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1704,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3545,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,⟨(R u57 Z1235 57),Z4161,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1924 6),(R Z2644 u123 123)⟩,⟨⟨(R u7 Z701 7),Z3903,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u91 Z1409 91),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2808⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3097,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u91 Z939 91),Z3999,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u91 Z1578 91),Z2366⟩,⟨⟨Z428,Z3324,Z428,Z428⟩,⟨(R u70 Z1097 70),(R Z4102 u100 100),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1758,Z2480⟩,⟨⟨Z576,Z3613,Z576,Z576⟩,Z1280,(R u7 Z1965 7),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z746,Z3923,Z746,Z746⟩,Z1439,Z2185,Z2830⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3205 u122 122) u125 125),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z981,Z4018,Z981,Z981⟩,(R u96 Z1629 96),Z2392⟩,⟨⟨Z460,Z3385,Z460,Z460⟩,⟨(R u71 Z1142 71),Z4120,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1806,(R u121 Z2525 121)⟩,⟨⟨(R Z628 u69 69),Z3696,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1317 u122 122),(R u71 Z2003 71),Z2753⟩,⟨⟨(R u1 Z798 1),Z3941,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1479 u125 125),Z2250,Z2849⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2889,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u50 Z854 50),Z3967,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1517,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3291,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1032,Z4043,Z1032,Z1032⟩,(R u65 Z1673 65),Z2429⟩,⟨⟨(R u91 Z519 91),Z3489,(R u91 Z519 91),(R u91 Z519 91)⟩,⟨Z1196,Z4143,Z1196,Z1196⟩,Z1892,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u70 Z674 70),Z3825,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1390,(R Z2063 u100 100),Z2783⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2909,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z905,Z3983,Z905,Z905⟩,(R u96 Z1563 96),(R Z2352 u45 45)⟩,⟨⟨(R Z391 u137 137),Z3307,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u6 Z1067 6),Z4062,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1715,Z2464⟩,⟨⟨Z555,Z3551,Z555,Z555⟩,⟨(R u121 Z1251 121),Z4165,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u70 Z1938 70),Z2680⟩,⟨⟨(R u71 Z714 71),Z3907,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u96 Z1413 96),Z2154,Z2812⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3101 u122 122) u123 123),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z952,Z4005,Z952,Z952⟩,(R u96 Z1616 96),Z2371⟩,⟨⟨Z437,Z3351,Z437,Z437⟩,⟨(R u70 Z1103 70),(R Z4107 u100 100),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1769,Z2485⟩,⟨⟨Z580,Z3641,Z580,Z580⟩,(R (R Z1291 u58 58) u154 154),(R u7 Z1974 7),Z2729⟩,⟨⟨(R Z764 u32 32),Z3929,(R Z764 u32 32),(R Z764 u32 32)⟩,(R (R Z1452 u61 61) u157 157),(R (R (R Z2194 u44 44) u59 59) u171 171),Z2835⟩⟩,⟨⟨⟨(R u7 Z292 7),(R (R Z3209 u122 122) u125 125),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z992,(R Z4023 u45 45),Z992,Z992⟩,(R u96 Z1634 96),Z2409⟩,⟨⟨Z469,Z3413,Z469,Z469⟩,⟨(R u71 Z1150 71),Z4124,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R (R Z1822 u52 52) u164 164),(R u121 Z2532 121)⟩,⟨⟨(R u6 Z638 6),Z3742,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1321 u122 122),Z2016,Z2757⟩,⟨⟨(R u1 Z808 1),Z3945,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1487,Z2256,Z2855⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471483 ok2471483)
