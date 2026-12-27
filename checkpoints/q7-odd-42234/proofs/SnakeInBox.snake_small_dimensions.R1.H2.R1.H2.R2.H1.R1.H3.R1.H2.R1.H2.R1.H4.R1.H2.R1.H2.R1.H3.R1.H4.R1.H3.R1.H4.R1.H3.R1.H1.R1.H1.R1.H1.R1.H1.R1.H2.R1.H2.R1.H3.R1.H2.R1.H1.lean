import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s2306288 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3424613) (lf 548883) (lf 548883)) (lf 8707709976289488486564) (lf 14966972615) (lf 59930565189709)) (node (node (lf 14429642899) (lf 131952670539816) (lf 14429642899) (lf 14429642899)) (lf 66524279021593) (lf 9076798002144061472918) (lf 62129856946225)) (node (node (lf 4228128799) (lf 138555109113976) (lf 4228128799) (lf 4228128799)) (lf 97322144410151951708749891) (lf 14832804045) (lf 140754468700348)) (node (lf 95668787273890) (lf 119311039013061) (lf 15369789603) (lf 3195163))) (node (node (node (lf 630829) (lf 3375473) (lf 630829) (lf 630829)) (lf 12819226795) (lf 1728595) (lf 132507057873069)) (node (node (lf 101715094462601) (lf 116560715481146) (lf 101715094462601) (lf 101715094462601)) (lf 105015911276715) (lf 136903762026649) (lf 9445818464107210014896)) (node (lf 14966841503) (lf 55531042054213) (lf 12913148743045081579550) (lf 140203773386943)) (node (lf 128105521160357) (lf 113813212455107) (lf 1062977070778040516) (lf 3211569))) (node (node (node (lf 3422740499) (lf 3506553) (lf 3422740499) (lf 3422740499)) (lf 132503030833321) (lf 14430134419) (lf 9298240007368015970476)) (node (node (lf 10404224882845128286226) (lf 139651399532616) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 139100906021037) (lf 121510733439179) (lf 17114800375)) (node (lf 6644097059) (lf 1026932878649893058) (lf 140202699579599) (lf 3162371)) (node (lf 102815948431523) (lf 6241787981) (lf 136905372803273) (lf 3375433))) (node (node (node (lf 1243008891927830546) (lf 3539327) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 12819308695) (lf 990910679573217428) (lf 69826438324271)) (node (node (lf 6241394717) (lf 128657491050586) (lf 6241394717) (lf 6241394717)) (lf 17114325179) (lf 51133398294557) (lf 136904835801273)) (node (lf 95119098552483) (lf 118211393151171) (lf 17248755873) (lf 3244301)) (node (lf 3288703013) (lf 5436465227) (lf 131407546245291) (lf 3359063)))) (node (node (node (node (lf 1597587) (lf 3408231) (lf 1597587) (lf 1597587)) (lf 7449485359) (lf 1712209) (lf 68727060930661)) (node (node (lf 18143619768329) (lf 1523770) (lf 18143619768329) (lf 18143619768329)) (lf 136901614182553) (lf 136903762043093) (lf 1657386792527724592)) (node (lf 4228112407) (lf 13624729795) (lf 16980353181) (lf 69826438225983)) (node (lf 22542605918217) (lf 128107668971721) (lf 1876069) (lf 3162407))) (node (node (node (lf 1679533) (lf 3482023) (lf 1679533) (lf 1679533)) (lf 16040583343) (lf 5704933395) (lf 139104127639757)) (node (node (lf 101715631349909) (lf 131953878499386) (lf 101715631349909) (lf 101715631349909)) (lf 855787295844221082) (lf 136903761928345) (lf 9445818463007429755056)) (node (lf 2214830105) (lf 11953940565911115702338) (lf 17114587355) (lf 1153061708313116862)) (node (lf 8560081976655523119240) (lf 129206375243971) (lf 1062977070777794724) (lf 3350935))) (node (node (node (lf 12013707411) (lf 3375485) (lf 12013707411) (lf 12013707411)) (lf 131953275011240) (lf 1744981) (lf 7584211051)) (node (node (lf 120407060603027) (lf 128657088397396) (lf 120407060603027) (lf 120407060603027)) (lf 138551150198940) (lf 122610245066907) (lf 2089207)) (node (lf 12013838499) (lf 1630279) (lf 14967087313) (lf 3227907)) (node (lf 129204361715875) (lf 7315628109) (lf 1117024664621449416) (lf 3162443))) (node (node (node (lf 85772108734610) (lf 117657945423896) (lf 85772108734610) (lf 85772108734610)) (lf 16577454247) (lf 1761367) (lf 132507192090831)) (node (node (lf 10805813403) (lf 128658162139236) (lf 10805813403) (lf 10805813403)) (lf 17114325151) (lf 68725718556701) (lf 1121531562716496056)) (node (lf 94569275629730) (lf 117661570228418) (lf 1153043565163184288) (lf 3162383)) (node (lf 7315234853) (lf 5302214727) (lf 129207851638955) (lf 3490135)))) (node (node (node (node (lf 40134926082057) (lf 3539303) (lf 40134926082057) (lf 40134926082057)) (lf 7449468967) (lf 114912858317001) (lf 68727060930605)) (node (node (lf 10330428900450345598984) (lf 1785946) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 11584834534455804051498) (lf 14564384921) (lf 132507192074417)) (node (lf 10805829783) (lf 15235375299) (lf 1826911) (lf 1720444884026638398)) (node (lf 10920724719606218145800) (lf 8560262142083443769480) (lf 1603336999258325028) (lf 3326247))) (node (node (node (lf 1433759) (lf 3473779) (lf 1433759) (lf 1433759)) (lf 7583703087) (lf 6107586627) (lf 132507057823917)) (node (node (lf 7969714099905612644488) (lf 116561655005256) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1548349) (lf 51133398278171) (lf 203416228479026)) (node (lf 10805813401) (lf 117111747289283) (lf 14967038111) (lf 141304358969585)) (node (lf 1400875) (lf 129207314768067) (lf 196819963920422) (lf 3522881))) (node (node (node (lf 14161207443) (lf 3473789) (lf 14161207443) (lf 14161207443)) (lf 1378133375235407890) (lf 1531270608053633044) (lf 7584211023)) (node (node (lf 120409073901723) (lf 139652204838996) (lf 120409073901723) (lf 120409073901723)) (lf 4228341791) (lf 8191345281055680184474) (lf 25233924152)) (node (lf 15235080355) (lf 5302198343) (lf 14967054497) (lf 3449251)) (node (lf 1053937981860438178) (lf 14027432133) (lf 1117024664621220008) (lf 3178833))) (node (node (node (lf 1237015) (lf 138548666662936) (lf 1237015) (lf 1237015)) (lf 1107989974287270038) (lf 1540282755446259734) (lf 140203773485263)) (node (node (lf 10805813397) (lf 139653278580836) (lf 10805813397) (lf 10805813397)) (lf 4094042145) (lf 14832853197) (lf 208915598770268)) (node (lf 1368103) (lf 1477220814650114056) (lf 827491) (lf 3293455)) (node (lf 12684992683) (lf 7449862223) (lf 1062978719843958954) (lf 3342685)))) (node (node (node (node (lf 13423018121) (lf 3457387) (lf 13423018121) (lf 13423018121)) (lf 11879702695) (lf 14027432137) (lf 110016824881924623630434348)) (node (node (lf 101715094462613) (lf 2031736) (lf 101715094462613) (lf 101715094462613)) (lf 11584834533905444192282) (lf 16711885013) (lf 141303419314385)) (node (lf 12819095707) (lf 55530236715075) (lf 69825364451407) (lf 141304358953183)) (node (lf 128105521160359) (lf 58829979639883) (lf 130307766132933) (lf 3162411))) (node (node (node (lf 1204243) (lf 3408249) (lf 1204243) (lf 1204243)) (lf 11216124826914795126824) (lf 14295916739) (lf 139104127590573)) (node (node (lf 1269787) (lf 128656283091016) (lf 1269787) (lf 1269787)) (lf 68723570860077) (lf 12765570287405265141786) (lf 1859795)) (node (lf 2885984291) (lf 125907840344261) (lf 140202699612375) (lf 17249050873)) (node (lf 10994520702001000833058) (lf 5167996997) (lf 132506789388457) (lf 3342661))) (node (node (node (lf 1220629) (lf 3408255) (lf 1220629) (lf 1220629)) (lf 12550824099) (lf 121510599237829) (lf 8523735147)) (node (node (lf 981886983818403986) (lf 131955757547606) (lf 981886983818403986) (lf 981886983818403986)) (lf 69823216705583) (lf 999919527894007962) (lf 136905775456473)) (node (lf 1351717) (lf 5839118407) (lf 14832836817) (lf 3383707)) (node (lf 1417261) (lf 15906480325) (lf 13355938164705535475786) (lf 3391829))) (node (node (node (lf 10671562903) (lf 116559507521576) (lf 10671562903) (lf 10671562903)) (lf 1515577) (lf 9076798002144061571270) (lf 1080995317913600174)) (node (node (lf 14832345237) (lf 139653681234026) (lf 14832345237) (lf 14832345237)) (lf 1441184869865881632) (lf 139103053766869) (lf 141304224653533)) (node (lf 96218610196643) (lf 128106595147973) (lf 811075) (lf 3408153)) (node (lf 15906250925) (lf 16040730831) (lf 68727060930667) (lf 3342687))))) (node (node (node (node (node (lf 548899) (lf 3457381) (lf 548899) (lf 548899)) (lf 1433647) (lf 16040714439) (lf 59930565189677)) (node (node (lf 14429708439) (lf 136350717116456) (lf 14429708439) (lf 14429708439)) (lf 12416524441) (lf 9076798001593970114710) (lf 1657386792662171728)) (node (node (lf 6375612447) (lf 139654620758136) (lf 6375612447) (lf 6375612447)) (lf 13356277955) (lf 16980353237) (lf 139104060407996)) (node (lf 1384489) (lf 128107132035269) (lf 15772442819) (lf 3211553))) (node (node (node (lf 147339658756124) (lf 3408241) (lf 147339658756124) (lf 147339658756124)) (lf 16040452267) (lf 5839167571) (lf 139104127639781)) (node (node (lf 119307280507017) (lf 117660227125306) (lf 119307280507017) (lf 119307280507017)) (lf 105015911276699) (lf 16711885001) (lf 8892402629997261095088)) (node (lf 8191210140627843104918) (lf 55531042086981) (lf 12913288357382577569822) (lf 1153061708850118878)) (node (lf 101716705222793) (lf 120410416455883) (lf 1062977070778040484) (lf 3309873))) (node (node (node (lf 5570224147) (lf 3539321) (lf 5570224147) (lf 5570224147)) (lf 97318457409704) (lf 14698569923) (lf 9298226494919463764140)) (node (node (lf 10404368998033204142098) (lf 117661971955796) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 139100906021021) (lf 121510733439131) (lf 16712130775)) (node (lf 3422904355) (lf 1026937276696404162) (lf 140202699579551) (lf 3187075)) (node (lf 129204227498147) (lf 7315529805) (lf 136905372803241) (lf 3408201))) (node (node (node (lf 117108257235091) (lf 92369177608216) (lf 117108257235091) (lf 117108257235091)) (lf 16577405095) (lf 972894631594852500) (lf 8523735119)) (node (node (lf 4093878293) (lf 131956025983066) (lf 4093878293) (lf 4093878293)) (lf 140200551866543) (lf 68725718605901) (lf 1153058410315186392)) (node (lf 125905424130211) (lf 113263121064130) (lf 1153043565163249872) (lf 3260685)) (node (lf 4094042157) (lf 5436465223) (lf 130307900137643) (lf 3408215)))) (node (node (node (node (lf 1597603) (lf 3424615) (lf 1597603) (lf 1597603)) (lf 3154468903) (lf 62127843418185) (lf 62129722662989)) (node (node (lf 31337759301641) (lf 1638472) (lf 31337759301641) (lf 31337759301641)) (lf 136351858360472) (lf 119311441764505) (lf 132507192107241)) (node (lf 6375596055) (lf 14161600707) (lf 139103053717709) (lf 210015244632158)) (node (lf 31339370061863) (lf 8560262142083443769540) (lf 59930162520133) (lf 3211559))) (node (node (node (lf 13691617436) (lf 3359091) (lf 13691617436) (lf 13691617436)) (lf 8781505959783715651750) (lf 6107619411) (lf 139104127639725)) (node (node (lf 101715094446217) (lf 136351925076026) (lf 101715094446217) (lf 101715094446217)) (lf 855787295844155546) (lf 9150562459341049888920) (lf 811091)) (node (lf 1297054836638056472) (lf 112713432342723) (lf 14967070879) (lf 1148553160883421374)) (node (lf 8560118005452542083208) (lf 129207314784459) (lf 196819964149830) (lf 3375425))) (node (node (node (lf 14161191059) (lf 3391869) (lf 14161191059) (lf 14161191059)) (lf 1466419) (lf 51132995625029) (lf 69826572574827)) (node (node (lf 120409073885339) (lf 131955623329876) (lf 120409073885339) (lf 120409073885339)) (lf 138551150084252) (lf 122610245001371) (lf 2023639)) (node (lf 15235063971) (lf 47833655337027) (lf 17248805085) (lf 3252619)) (node (lf 129205167055019) (lf 13758980293) (lf 1117024664621449384) (lf 3195211))) (node (node (node (lf 116558434312338) (lf 128653061865496) (lf 116558434312338) (lf 116558434312338)) (lf 16577257623) (lf 1540282755446358086) (lf 132507192090799)) (node (node (lf 10537361557) (lf 131956697071716) (lf 10537361557) (lf 10537361557)) (lf 1144019321196232862) (lf 12839352759550854397980) (lf 1153058409375531192)) (node (lf 125355601207458) (lf 1646665) (lf 1153043564894748832) (lf 3211535)) (node (lf 7315365933) (lf 6375989323) (lf 1071986469458690250) (lf 3359067)))) (node (node (node (node (lf 145138219417609) (lf 3359083) (lf 145138219417609) (lf 145138219417609)) (lf 7449600047) (lf 14027448525) (lf 68726792429645)) (node (node (lf 10330428900450345582600) (lf 1867876) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 11584834534455804051482) (lf 136903762043081) (lf 141303419347177)) (node (lf 12819112095) (lf 8338874188302428700867) (lf 52232909938767) (lf 1720444884026638398)) (node (lf 101716168335525) (lf 8560262142083443753096) (lf 130307766132963) (lf 3408169))) (node (node (node (lf 1695903) (lf 3506547) (lf 1695903) (lf 1695903)) (lf 62125695672361) (lf 6107586579) (lf 139104396091597)) (node (node (lf 7969822186296669536392) (lf 117661166649416) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4094124077) (lf 12765570287955625001034) (lf 2023651)) (node (lf 88521290514584) (lf 125907840311491) (lf 17114587343) (lf 17249067257)) (node (lf 58827831877675) (lf 981897982156300482) (lf 1612349146315407398) (lf 3424579))) (node (node (node (lf 12013756563) (lf 3539325) (lf 12013756563) (lf 12013756563)) (lf 1532083) (lf 12544200348022960848916) (lf 7584210991)) (node (node (lf 120409073868947) (lf 119861129461846) (lf 120409073868947) (lf 120409073868947)) (lf 8523341883) (lf 999920078253867162) (lf 25233924152)) (node (lf 12013887651) (lf 5839069255) (lf 17248805073) (lf 3482023)) (node (lf 1053944579064430763) (lf 14832771277) (lf 1925227) (lf 3211601))) (node (node (node (lf 47830836387863) (lf 139648178307096) (lf 47830836387863) (lf 47830836387863)) (lf 1107986675349635222) (lf 119311441748119) (lf 140203773485231)) (node (node (lf 12684894365) (lf 131957099724906) (lf 12684894365) (lf 12684894365)) (lf 1441185969646010416) (lf 16980353243) (lf 208915598770236)) (node (lf 2751782947) (lf 1477224663142154248) (lf 7181475939) (lf 3326223)) (node (lf 15906218155) (lf 14027448523) (lf 1071985919098699946) (lf 3162463)))) (node (node (node (node (lf 13423149193) (lf 3195245) (lf 13423149193) (lf 13423149193)) (lf 12819243183) (lf 16174948557) (lf 132507057873125)) (node (node (lf 88520954929289) (lf 2064508) (lf 88520954929289) (lf 88520954929289)) (lf 105016045559963) (lf 14564368537) (lf 141303419314353)) (node (lf 14966579355) (lf 55531042021443) (lf 69825364451359) (lf 141304358887615)) (node (lf 101716705222821) (lf 58829979607107) (lf 130307766132901) (lf 3195179))) (node (node (node (lf 1812111379) (lf 3424633) (lf 1812111379) (lf 1812111379)) (lf 97318524526761) (lf 14295916691) (lf 9298240007368016167116)) (node (node (lf 50031738724379) (lf 131954818023496) (lf 50031738724379) (lf 50031738724379)) (lf 68723570860061) (lf 122610379350227) (lf 1859763)) (node (lf 3422855203) (lf 125908377215173) (lf 122610245099679) (lf 17249050865)) (node (lf 10994736874783114616866) (lf 6241755211) (lf 136904835899593) (lf 3162439))) (node (node (node (lf 46730922074131) (lf 3441023) (lf 46730922074131) (lf 46730922074131)) (lf 12550824083) (lf 119311307415701) (lf 7449960527)) (node (node (lf 1286173) (lf 136353804124246) (lf 1286173) (lf 1286173)) (lf 69823216705567) (lf 1810525) (lf 141303956185305)) (node (lf 55528088969251) (lf 12027664488512367419458) (lf 17248788697) (lf 3178761)) (node (lf 3288703019) (lf 15906611405) (lf 13355938164705535475754) (lf 3424597))) (node (node (node (lf 118208171548823) (lf 117659019165736) (lf 118208171548823) (lf 118208171548823)) (lf 3825541145) (lf 8191327264458147414166) (lf 1144046262788145326)) (node (node (lf 14832607389) (lf 136355548954736) (lf 14832607389) (lf 14832607389)) (lf 1597507) (lf 121510733455517) (lf 141304224653501)) (node (lf 11342766243) (lf 110514274869385) (lf 811043) (lf 3424537)) (node (lf 12684992677) (lf 13893198023) (lf 62129722712141) (lf 3514795))))) (node (node (node (node (node (lf 141841429446674) (lf 3506533) (lf 141841429446674) (lf 141841429446674)) (lf 3288719399) (lf 16040845519) (lf 68726792478797)) (node (node (lf 963857191877664914) (lf 138549740404776) (lf 963857191877664914) (lf 963857191877664914)) (lf 16711622825) (lf 14564384981) (lf 1657386792662171696)) (node (node (lf 2080595991) (lf 139654889193596) (lf 2080595991) (lf 2080595991)) (lf 13624713411) (lf 14832803997) (lf 1153060608667254972)) (node (lf 26940786663461) (lf 128107668906181) (lf 15772442787) (lf 3178789))) (node (node (node (lf 1417373) (lf 3441009) (lf 1417373) (lf 1417373)) (lf 12819226791) (lf 6107603027) (lf 130307900350669)) (node (node (lf 119309428007063) (lf 125356808634426) (lf 119309428007063) (lf 119309428007063)) (lf 105015911211163) (lf 14564270233) (lf 9445818464107209818288)) (node (lf 1318945) (lf 11953868503918762827842) (lf 14967070935) (lf 1153061708850118846)) (node (lf 6789194545579406164104) (lf 129206509478091) (lf 1044961022799544484) (lf 3195187))) (node (node (node (lf 10134659219) (lf 3187075) (lf 10134659219) (lf 10134659219)) (lf 131953275027628) (lf 14698569875) (lf 9298240007367613317292)) (node (node (lf 102815008792731) (lf 119860995244116) (lf 102815008792731) (lf 102815008792731)) (lf 103916332482716) (lf 121510733373595) (lf 2040055)) (node (lf 11208532131) (lf 1026937276964839618) (lf 9371950412022486253726) (lf 3195139)) (node (lf 129205167038635) (lf 6241755205) (lf 132506789159081) (lf 3457353))) (node (node (node (lf 117108525670547) (lf 1245208) (lf 117108525670547) (lf 117108525670547)) (lf 12819259543) (lf 990909030104334484) (lf 8523735087)) (node (node (lf 6241361941) (lf 136354072559706) (lf 6241361941) (lf 6241361941)) (lf 140200551866527) (lf 68725718605853) (lf 1153058410315186360)) (node (lf 125905692565667) (lf 117661167575234) (lf 999920078052524192) (lf 3293453)) (node (lf 7315267629) (lf 6376005711) (lf 131407411962059) (lf 3424599)))) (node (node (node (node (lf 13020446866) (lf 3457383) (lf 13020446866) (lf 13020446866)) (lf 4228243499) (lf 1513254010252525640) (lf 62129722662957)) (node (node (lf 10330428900450345598996) (lf 1736788) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1531963) (lf 14564384969) (lf 141303419363561)) (node (lf 6375858207) (lf 15235342531) (lf 139103053717661) (lf 210015244632126)) (node (lf 26940786663433) (lf 7969930299079227113608) (lf 1603340847750594628) (lf 3227943))) (node (node (node (lf 385055) (lf 3391859) (lf 385055) (lf 385055)) (lf 1450033) (lf 5839151171) (lf 139104396091621)) (node (node (lf 119309428007061) (lf 138550948364346) (lf 119309428007061) (lf 119309428007061)) (lf 846779546229620890) (lf 1794139) (lf 811059)) (node (lf 10805829789) (lf 117111478853827) (lf 14967038159) (lf 141304359002353)) (node (lf 8560118009301034123400) (lf 120410416439491) (lf 196819964149798) (lf 3408193))) (node (node (node (lf 10403111059) (lf 3416479) (lf 10403111059) (lf 10403111059)) (lf 3959840803) (lf 1531274456545771588) (lf 62129856929839)) (node (node (lf 102815008776339) (lf 136353669906516) (lf 102815008776339) (lf 102815008776339)) (lf 1564735) (lf 120410684874907) (lf 3080313)) (node (lf 11476983971) (lf 4899528771) (lf 14967054545) (lf 3350935)) (node (lf 129205167022243) (lf 14832738507) (lf 1080992018976014504) (lf 3293515))) (node (node (node (lf 116558702747794) (lf 131951596797976) (lf 116558702747794) (lf 116558702747794)) (lf 855785096216887446) (lf 1540282755446358038) (lf 140203907735759)) (node (node (lf 12684861595) (lf 136354743648356) (lf 12684861595) (lf 12684861595)) (lf 4228358193) (lf 12839492372788972978204) (lf 2072701)) (node (lf 125355869642914) (lf 44535120453701) (lf 1153042465383121056) (lf 3244303)) (node (lf 11879686315) (lf 6375989319) (lf 1071986469458690218) (lf 3391835)))) (node (node (node (node (lf 110512261243017) (lf 3391851) (lf 110512261243017) (lf 110512261243017)) (lf 91277957943850287122169894) (lf 14027448521) (lf 68726792429613)) (node (node (lf 88520954929301) (lf 1917034) (lf 88520954929301) (lf 88520954929301)) (lf 11584834534455803985946) (lf 136903762043033) (lf 132507057856721)) (node (lf 14966595743) (lf 1613893) (lf 69825364451415) (lf 1720444884026638398)) (node (lf 92919941079177) (lf 1663051) (lf 128108474425541) (lf 3424553))) (node (node (node (lf 1695919) (lf 3252619) (lf 1695919) (lf 1695919)) (lf 7583703085) (lf 14430150867) (lf 139104396091565)) (node (node (lf 7969822190145161576584) (lf 119860189937736) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4094124061) (lf 12765570287955625000986) (lf 2023635)) (node (lf 1335331) (lf 125908377182403) (lf 17114587295) (lf 17249067249)) (node (lf 58827831894059) (lf 1053955576194228418) (lf 136905372803301) (lf 3195205))) (node (node (node (lf 14161240211) (lf 3359103) (lf 14161240211) (lf 14161240211)) (lf 1466531) (lf 119311307530437) (lf 69826572574799)) (node (node (lf 837756402579759250) (lf 125358687682646) (lf 837756402579759250) (lf 837756402579759250)) (lf 8523341871) (lf 999920078253801626) (lf 25233924152)) (node (lf 15235113123) (lf 5302181955) (lf 14966988961) (lf 3514795)) (node (lf 1053944578930204834) (lf 15906513101) (lf 59930565173323) (lf 3342673))) (node (node (node (lf 1252017190694215698) (lf 1376296) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 1107989974287171734) (lf 122609976631495) (lf 1144046262788374734)) (node (node (lf 14832378013) (lf 136355146301546) (lf 14832378013) (lf 14832378013)) (lf 1441185969646010400) (lf 14832853149) (lf 208915598639164)) (node (lf 3154452519) (lf 1477224663142137864) (lf 6778806307) (lf 3277077)) (node (lf 11879686309) (lf 14027448519) (lf 1941613) (lf 3277151)))) (node (node (node (node (lf 368669) (lf 3342701) (lf 368669) (lf 368669)) (lf 16040468655) (lf 16174948553) (lf 139104396091627)) (node (node (lf 101715631349911) (lf 2080894) (lf 101715631349911) (lf 101715631349911)) (lf 103916399648923) (lf 136903762026697) (lf 132506789224625)) (node (lf 12819095703) (lf 46734412161093) (lf 69825364418639) (lf 141304358756543)) (node (lf 97318121808009) (lf 12175256455500821782594) (lf 128108474179749) (lf 3309867))) (node (node (node (lf 3422724115) (lf 3449251) (lf 3422724115) (lf 3422724115)) (lf 132503030849709) (lf 14698602707) (lf 9298240007368016167084)) (node (node (lf 32437673615379) (lf 136352864600136) (lf 32437673615379) (lf 32437673615379)) (lf 8389107757) (lf 122610379350219) (lf 1728691)) (node (lf 2886000675) (lf 125908377247941) (lf 140202699612367) (lf 17249018097)) (node (lf 102816082665643) (lf 7315497035) (lf 136904835899561) (lf 3227975))) (node (node (node (lf 46731190509587) (lf 3473791) (lf 46731190509587) (lf 46731190509587)) (lf 12416606359) (lf 990910679573217476) (lf 7449960495)) (node (node (lf 6241361947) (lf 138552827412566) (lf 6241361947) (lf 6241361947)) (lf 12819325103) (lf 51133398294605) (lf 141303956185273)) (node (lf 55528357437477) (lf 118210990497987) (lf 17248788689) (lf 3178765)) (node (lf 4094009387) (lf 8707854109071898132676) (lf 13355938164155175485482) (lf 3473749))) (node (node (node (lf 14429659287) (lf 125355600674856) (lf 14429659287) (lf 14429659287)) (lf 8120639529) (lf 9076798002144061571222) (lf 1144045712696787118)) (node (node (lf 8117414157133615939732) (lf 138554572243056) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4765294659) (lf 139103053766861) (lf 140754468831452)) (node (lf 11745435815) (lf 128107132035271) (lf 15772459235) (lf 3490073)) (node (lf 15906218149) (lf 14966972619) (lf 62129722712109) (lf 3375461))))) (node (node (node (node (node (lf 1335443) (lf 3359079) (lf 1335443) (lf 1335443)) (lf 4228259887) (lf 8781650092566125297862) (lf 68726792478765)) (node (node (lf 1253401) (lf 139649252048936) (lf 1253401) (lf 1253401)) (lf 16711622809) (lf 119311441764553) (lf 1657386792661942320)) (node (lf 6375596059) (lf 15235326147) (lf 16980353229) (lf 2089087)) (node (lf 31338833174565) (lf 128106595131529) (lf 1053967672365564066) (lf 3309861))) (node (node (node (lf 1679517) (lf 3457393) (lf 1679517) (lf 1679517)) (lf 16040452263) (lf 5704933443) (lf 130307900350637)) (node (node (lf 88520954912905) (lf 128655343566906) (lf 88520954912905) (lf 88520954912905)) (lf 855787295844221098) (lf 16711884953) (lf 9445818464106941382832)) (node (lf 2214846489) (lf 11953940561512800755778) (lf 14967070927) (lf 1153061708849987774)) (node (lf 8560118009301034123428) (lf 120410282221763) (lf 1062975421309026468) (lf 3391803))) (node (node (node (lf 10403094675) (lf 3219847) (lf 10403094675) (lf 10403094675)) (lf 131953275027624) (lf 8043744303020015894674) (lf 1957999)) (node (node (lf 120407194837147) (lf 125358553464916) (lf 120407194837147) (lf 120407194837147)) (lf 138551150198956) (lf 122610245066955) (lf 17114783959)) (node (lf 11476967587) (lf 1026937276964864197) (lf 14967087321) (lf 3219847)) (node (lf 102816082649251) (lf 7315497029) (lf 136904835670185) (lf 3490121))) (node (node (node (lf 117108525703317) (lf 102264782405656) (lf 117108525703317) (lf 117108525703317)) (lf 12819161239) (lf 990910679573102740) (lf 140203907735787)) (node (node (lf 6241624093) (lf 138553095848026) (lf 6241624093) (lf 6241624093)) (lf 17114325167) (lf 68725718556749) (lf 1153058410315055288)) (node (lf 125905692598437) (lf 117661570236615) (lf 1153043565163249824) (lf 3326221)) (node (lf 4094009381) (lf 7449747535) (lf 131407411765419) (lf 3473751)))) (node (node (node (node (lf 1122313) (lf 3506535) (lf 1122313) (lf 1122313)) (lf 4228243495) (lf 1513271052884099148) (lf 68727060930637)) (node (node (lf 10330428896601853558792) (lf 1753174) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 34638710399019) (lf 16711885015) (lf 132507192074449)) (node (lf 10805829787) (lf 14161633475) (lf 9298154428528259072156) (lf 210015244501054)) (node (lf 10920724715757726105608) (lf 8560262138234951729288) (lf 1603340847750594596) (lf 3309863))) (node (node (node (lf 148439304618014) (lf 3424627) (lf 148439304618014) (lf 148439304618014)) (lf 3288719401) (lf 5839151123) (lf 132507057823949)) (node (node (lf 6789122479188201341064) (lf 139650460008506) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 855786745484361882) (lf 52233044189211) (lf 679987)) (node (lf 10805829785) (lf 125907571876035) (lf 17114587351) (lf 17249067261)) (node (lf 8560118009301034107016) (lf 129207314800843) (lf 196819158614054) (lf 3440961))) (node (node (node (lf 12013723795) (lf 3441021) (lf 12013723795) (lf 12013723795)) (lf 3959840787) (lf 1531274456545771540) (lf 8523751535)) (node (node (lf 120407194820755) (lf 138552693194836) (lf 120407194820755) (lf 120407194820755)) (lf 4228341807) (lf 999920078253867210) (lf 25233924152)) (node (lf 12013854883) (lf 47834058006599) (lf 17248805081) (lf 3416479)) (node (lf 837765199746654370) (lf 15906480331) (lf 1117020815994978472) (lf 3342667))) (node (node (node (lf 116558702772373) (lf 136349643374616) (lf 116558702772373) (lf 116558702772373)) (lf 1107989974287270054) (lf 1540278906820018198) (lf 140203907735727)) (node (node (lf 14832345243) (lf 138553766936676) (lf 14832345243) (lf 14832345243)) (lf 4228325425) (lf 14832853205) (lf 68726792364093)) (node (lf 125355869667493) (lf 44535120453641) (lf 1859683) (lf 3260687)) (node (lf 11611234469) (lf 7449731143) (lf 1071986469458493610) (lf 3277149)))) (node (node (node (node (lf 11275534473) (lf 3441003) (lf 11275534473) (lf 11275534473)) (lf 11879702699) (lf 16174948559) (lf 110016382146554406048989228)) (node (node (lf 84122774184073) (lf 1966192) (lf 84122774184073) (lf 84122774184073)) (lf 11584825526706189451290) (lf 14564368585) (lf 132507057660081)) (node (lf 10671579287) (lf 46734143692867) (lf 52232909938719) (lf 141304358953199)) (node (lf 128104447402149) (lf 58829979623499) (lf 130307497681093) (lf 3522857))) (node (node (node (lf 13825851550) (lf 3375481) (lf 13825851550) (lf 13825851550)) (lf 7583703081) (lf 14698586323) (lf 139104127590605)) (node (node (lf 7969822190145161560200) (lf 125357748158536) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 8389107771) (lf 12765561280206010400794) (lf 2023603)) (node (lf 2617548835) (lf 117111747322053) (lf 122610245099727) (lf 141304224751857)) (node (lf 58827831861283) (lf 1679437) (lf 132506789388489) (lf 3227973))) (node (node (node (lf 7748434236364146507923) (lf 3383707) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1466515) (lf 121510330785989) (lf 69826572574767)) (node (node (lf 981871590655615122) (lf 128657222615126) (lf 981871590655615122) (lf 981871590655615122)) (lf 8523341855) (lf 990912328639266970) (lf 141303956300009)) (node (lf 8338730055520019054755) (lf 5839052867) (lf 17248805025) (lf 3547567)) (node (lf 1053944579064422562) (lf 14832738501) (lf 59930565173291) (lf 3375445))) (node (node (node (lf 10268893331) (lf 102265856147496) (lf 10268893331) (lf 10268893331)) (lf 1107989973884518550) (lf 122609976631447) (lf 1144046262788374702)) (node (node (lf 12684861589) (lf 138554169589866) (lf 12684861589) (lf 12684861589)) (lf 1441185969377509408) (lf 121510733455565) (lf 1711436585126035516)) (node (lf 1324083581899038754) (lf 114912455614661) (lf 876643) (lf 3227927)) (node (lf 12685025453) (lf 14966989007) (lf 62129722712165) (lf 3318163)))) (node (node (node (node (lf 630813) (lf 3285391) (lf 630813) (lf 630813)) (lf 11745452199) (lf 1080978823360118984) (lf 132507057873101)) (node (node (lf 119307817394327) (lf 109963645616186) (lf 119307817394327) (lf 119307817394327)) (lf 103916399583387) (lf 119311307448473) (lf 9445818464107210014928)) (node (lf 14966579351) (lf 55530505183301) (lf 69825364418591) (lf 140204310388927)) (node (lf 128104984289445) (lf 12175328513094859710530) (lf 130307497435301) (lf 3440943))) (node (node (node (lf 1812127763) (lf 3473785) (lf 1812127763) (lf 1812127763)) (lf 132503030849705) (lf 14430134467) (lf 8855504637150434525356)) (node (node (lf 50031738707987) (lf 138551887888456) (lf 50031738707987) (lf 50031738707987)) (lf 8389107741) (lf 122610379350171) (lf 135255098540210)) (node (lf 3422871587) (lf 954875284611965122) (lf 140202699612319) (lf 1157564759124410608)) (node (lf 129204361732267) (lf 5436448837) (lf 128108474212521) (lf 3342663))) (node (node (node (lf 46731190542357) (lf 3506559) (lf 46731190542357) (lf 46731190542357)) (lf 12819308711) (lf 8117540287063797563540) (lf 69826438324303)) (node (node (lf 4093911069) (lf 139652339056726) (lf 4093911069) (lf 4093911069)) (lf 12819325087) (lf 68725718605909) (lf 141303956054201)) (node (lf 1315075283132653602) (lf 118211393167559) (lf 17248755921) (lf 3195149)) (node (lf 7315234859) (lf 1695823) (lf 131407546245323) (lf 3490133))) (node (node (node (lf 10671546515) (lf 128654135607336) (lf 10671546515) (lf 10671546515)) (lf 8120639513) (lf 9076770979996205891734) (lf 1974385)) (node (node (lf 1302559) (lf 139654083887216) (lf 1302559) (lf 1302559)) (lf 5033730115) (lf 139103053766813) (lf 140754468831420)) (node (lf 11745419427) (lf 128107668906183) (lf 15369789635) (lf 3162395)) (node (lf 15906349229) (lf 16040714443) (lf 68726792478821) (lf 3391845))))))
set_option maxRecDepth 524288 in
private def p2306288 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b3e169870c8ed71b1c391475f805e1dac42382350ebe008a497c515125d2b363238acb86a627ca564c64f06a62b1e509870a888f001c00584468edb1db40174ac58d921c8a4c5c98b0d991f9641e87e514952b0e1a98ac188d61f9c406c829101a16aa55fc65915392af62fc86f095771b2435f494f929e176a55cc32d0b912ade304858c956b1b1c23e4ab38bea2aa24d7c6c3135d20ee367860910752ac64b2884890ab2154557c85710412ab650a86f4955728543854aa990761b3a553c64f15391ffe3ff8960954b19242bb85aa92ab16144aa4aa384a60a9a550ca970d7d2a7e18a838c953b27a4385475190161d4442d870a953717d42c649ab935620b254cc85b148f20f4405482b948e1b4a3acc75910561ac254bc0070012161a497c42306a60c84235892f08992a5615886f4941f283c5434191846e0642140c2810da52a4e50688368eab1d543f44a91846e1a12547c42308992a36325870a95170a141394a89945e258a543c423089d2a16517858e95071b5449d858e950313cc3804a7f8cb21c2a53ec3b509b12616363898494f71cec3524a798e5a1bf253bc27f0da51ec62c386be8eaf1d5c3d84a7586a629ce32c85aa94e3243452e4a6f830a1a12486c90d100129b61a985ae94d719642d64a69863e1632533c511099d29962fa8a638e761bf2382c73b0e0929862b986010646163252fc35308dd29762ff86f294b71b0435f4a598ae6295e2fb858c8e8b211c3a24925924a00ba3c6c02f0eda1d2e3a5878d02ed29562ee85db077a0e72529c1710b5a246e48d880694a31b2c2414a4f82b229362fa89608ebb1d7401149b385621d3c37a490f93661b4241dc90f10751d0e190858c8e831d0c3a047e18d9a20dc3ac87e114970d4c2354a498bfe1bc2523c8410fbe113a522c58d121e20023a7c74f1095290e190858d100611324dcc43d137129060d981b7096a12cc05d80bf07360e5c48f471185a61c423e4c8450f910b2618283cb06890b1e1648025058d28fe21b84d2947b1c0437f850d0c6528ee1ea83d10b4128e621e84350a1d28de4a183b2946b0f6c01585090c8528ce1eb833e94630f5c1a2492d89fe24b24d6c48b135928be49d86cc945b1aa410e869e945705ec1394a298d7a09c23ecc4510fb21d3e3a78a2790721b32512c9d50d991f1641487c4944720fc36645578aae02d2510c503143f0cec2334a1d933220e250dc1fb005525de4bb85aa94331ff4327875910aa1c5250bc7590fc211aa50ac98d1091252e333894a942725bc2354a11907a1f92507c92f08d5283642b87e0941725943fe4a098aee281e1a985aa940b15f435f4a038afa186c2d143e787ca0f9a3f9c8450fe51dce3fc874d805e1d343b94a0193f61c2a4ffc80710ae1f024f1c43d13c527f618183628c5f18bc01547978eae1e5a3cac83d0f2927ee4c687fc93f3198c38549df86761682319c63313bd25de4bb880e93ef24343ed49f58c9e27ce2b885aa93e315c42d749ef8ae2193c2d649ed84a60b84154479393c21e4a4f5c70d13d3246c42a49e7844a00da3aac75510821b421f3c3e70e1527964cd870a93c7149423e49e1909a1ffa4efc63500551df63fd877c93bb1b0c4ae49db92da1c324ecc5c10dc516ce32c85b293af0cdc22e49d58ea220ea3bfc8450efd274e41d883d0f5d2746327870c939f1d4441d86ce8f03211c3c049cd8c1225824e5c75910aa2726327870a938f1b444c7870e938b11ac1f7870a9387195438549c18eb2215438749bf907e24e42d649bd867a00aa4ddc2b70de926e629b83af09b126de31c802a93531b1c4d449b58da61bd44d9c8391363213442549af89121b9a4d6c43508fd26ae3a78808935310d424289a78a5e11f24d2c53b0905268621b89a093470ec426c49a189de134a4cfc7d90e9e267641c86d09337263c36847df8eaa1f7a401c80310521f724ccc84d0fb1265e331870c932b193c4c9c6d513231c344c7c837131b215c42a498b8b5626264b28836930f20ec41e8824930b14e4241498386a216aa4c0c5710b2125fe3e28829107d25f624c86e292f720d43c649798eb220dc369497786e21f1e3aa87c692eb188c37f4973893a1b8a4b8c35908d60fc42d5496f8fca25b641e885a8f7b20d43de496b8aee1ac2289c42b0a260d642354969869216aa4b3c73d0dc5259642b880692c70c842c849618ae2163a4afc4250d61250e1e6894292bb10d4244847c92b716942d183d90c6200aa4acc5a50b460f6419f4957880625324aac1cd0be5254e2b985f70bb525462b985ff0bb1253e424881390ae204a4a6c229006d252e36087310e4525261e781f30055251e0b88156928b071c1574943879e1bf24a0c6bd053a134a49fc5810d7d24f6336872d0e4524ee3ff884d107124e6414880c926f034c26949358692101a499c58d0ea71d4c401492f925e1f82498c74f0fb2113a497c7590fad24b627e802a92570b0c48b49298bda17cc0ff8927879e00aa492c76b0e8f008c3a3875e924719242d647418e820012490c583076217c248fc00500461d04422875c923300bc20689190ed124763f0891b8eb220dc3664919908a1f4248bc62b0c5200aa48ac3af0a7a133a489c005005e1d14423876a92231dac017490f8de224363a8884e92171ac4367882b10ae20da484c307060a17aa483c07d08fd) (ReplayFast.packedGroup 6 0x1b2c03e8271135a095412b845d060600325fec33b0b512f0e3658bc297f70cec22e4bf9885e00fc2364bf7866a11724e2c51d13892fd61f7846a9427147450989f897e7225432588968127017c0494bf18c9e225a5cdc7010dfe18e449644298d8a2e6a213c42708521d125f7c57d0b452fb60a681ce978310f4361849517812fae21188de97d3095412b800c97cf27a43874be58d962f023f2c4230fc92f8e475864b11d12f860b88a6a97bf16140e185ec97bb108c2364bdb8076030a5ecc79b12212f5e2be86270b4d2f56008837497a72e444e74b19979e23f24aec7010dfa2574269479389f21c0437e81ff086e2c643c986230c6e00ac07680f709ae11945e8c3fd15ed1e4e27c87010dfa07fc21b8b190f2603dc015894309ae011c5b9479383fe10dc27c846108ca12741ec834100560c143c94b9f8d862e7a5e7c64f159d2f360a385a69797109c2148740973f12545cf4bc98cb21c32219c43300092f1e30c80231039241e3658906978b19245484bc3886a122c5e0c07d08f92efe0ba817312252ef611b82f2977701f41384a378c4628dc5dccb150df928de31c857d0dfe07ec0f885a70bda17c419a83ff146d2ede3e4875c942f285c41b4bb58eae21825d9c57715852ec636286e292db15dc32c896c975f196446b4bad93d22dea5d5c7a7144d2ea62bb88e8974f19644744ba585b60b644924ba38d8a2e7a5d0c6c509422e7a05fc0bf123d2e7e14386e6973b1b043934a418ee2204c52085da97370a1c3724b9984aa06025cbc7a710b12e565c886ce972710ac2364b9184fa21d25c7c98d16f52e360df85ee971715042a1803697130fdc2008390970f073431e4b858c5e00ac19e85a69707088c1138156970307345a885ec96ff2d442f54b7d806a0ff42f987ed039d29ae2bb8a6a96f70b4c3874b7196e22de647c85ff11e12dde47c88ff16eb19242ec4b73823603525b8c8f916da23c25b7c5710bfe16325b6c5730b19211e42388f30bfe23aa5b5c0310cf52d9634686930bd52c2e21c85830d7d215e08f8084909b0cdc1c648478bf21824474484588c603e422e483d810209c241ac6f10c12224a419c02701a919162f587ed0c8920be2f6881f8b4e1fae0a387ea90370ec418947fb893a1fde2dd86e88fdb17ac0f985f28fd707bc0b447e982ba25823d4c21716c9008e3d480228f231ea43c8402f8fee00ba3e6c7f70f991d8e40f87628e93207c3a44005906a00123bbc8350eed094642382508f97211c40d47b3908e1f2a3cdc8470f351e6642287988f1321143c44767907a1d9a180c83d06011e9e4268b0a8f4b21343f6479f909a1e9a3b8c8570fd51dbe3fd87e88d6320cc3584767905e1ac2180c7b3060109463d28250842b1e7c10a402f8ee200ba3b1c76f005d008e3b380228ec31d8401147498ec6008a002c749000920c62b98830941715c45054aa180a62a8253ec44514f92c3e2b88b0e96d3192450445b38aee16ca59cc1ef167109d6361827495ef0f2c57b4b678b7a1ba25b2c1ed04892d8e01482ca96c30ebc2674b5f859a27aa4b5c8550e1920b6426882d12d52d761d785ea96b70db43414829802a0e4240cc8291031212e42586d096b3123423c4b57802a02da40ac84d10292d5636087249097212c41c4b538856230a5a8c61f0c4200aa5a7c9170dfd2d360e282a68ed31da40174b4b83e607425a4c6c70a5e1c9a194c37306ea0bf4194476580461fdc3b24b478a2a10ac2354b4581f215925a1c6bd05512d062fc86f2967f2a3459eca1515791d163a2800496770d24385851109051ede41a87b68f6b211c3da4b39828e05b20a7c14f029a0a9a59bca150de52cd6158884b909a212c3794b33839a0a9a598c511153911ee35a847a965f1b0c3744b2d865e1682595c5f911912b8e12d8ae296530c541a4840907192c9e2de86e4955f18245914807955e201a592c5c70dd1231621588c496471a143798b219362208a58fc3390b4118f615782a701da24a2317c6310c5d18ee31d80290c792a8602a8aa08f7721143dd4b1d956216b258dc027004a18fa58cc43709f21c0451f895d899e07fc0768943005509d608e812112b909b613a86b704d92a4e1a986cd152611c258bc51f0e1d276e356880d0e19202e4ed880a962b1434285802a9627141c284802a9623009c01482c4961f1b3c4c485ae961b0adc4534a438ae2290a585c82d0d612c260b185a292ef00444bb4b078cde0b8c3924b058b862c0e14286e4960308fc33786a695ff0b9c39249d98d86124c4ec4afd8b6a16a257dc48f0dc5257e21e84d290630c84418895e95f30b8439249ab85d21c9a187c4d309aa0c3c1da479381da135a0c7c793031d24ce1a986b1135616aa3b4c8450ed120c6499883095ef0c141da4a0b8b56282c2c64af581ee18ca3ffc84d0ffd2bce14185ca90071134401859095e317d43784aef846e1a224fbc6f113ee11323edc83d0fb5200641e880084c30984373477b907a1dea406c80d10b929f6004804d14f92bb62f482ae95d7095c06a4ae98ae218243a14ae784a61afa572c2cd0e192b8e02682a895c324e43f3497992f2201a56fc98f0e1525b6358870b12da20ba56ec75113e92b6e48789ba95b308dc34348279052209a56bc7390ad528763668a1d08992b56363847895a70ecc2f849df8b6e277a568c43508f1)) (q (ReplayFast.packedGroup 6 0x22526b3c3851465359607d80ef0555358e48d8b689ac311946afc0f700d135761ec83409ab703c42b24d598c922eca6abc5150e1535562b98baa9aa720e44f08d069aa303b406a4d4f8a06298a6a6c1ef039d2b7e28a8ade99130f946444d4b8e5e1c026a4c51f05ae1c4a6a3c72f0df9351623783ed08d9350e0ae815b123d350628a89c89a6b170469a4d119a2209c269fc2850b861baa69ec72d0e4934ee0088bd51a0a0dc269cc117010934de28a8a8c9a6b128c3714d3380e6145c5ee4d3186a634be1908c1699f30044697475b8302089c67c40138eb6004a697c34d06e134b6252838c9a5715c42d64d2985ae2492693c5150e1d349639687269a471b1439e86e49a431ce437e4d1f899e347620285ea9a3719c429e872a9a330404081870e9a2f086c1224d158e561a343934d1380fa12444f14d11844a0602687c7390dc52cd62b785ad054e2cd44044d0d85e61bcc4d887ac9a1728944124d09841e08141794d078ae21632682c3e3081d340e18b891e9a03137c37a444f884a137c2274cff83c20bca67ec1cb055d33ee1f685aa99f3087c2f64cf783960b8c1574cf58cca1c52679c1d10559274e36889d305e90d3e28e834f08d533c618d80048cbf197c3b44cef878a1bc2676c03b018133ae10f81d099d310dc2324ce789ce1bc2105c20b0ed133962ff884a85ff0bfc1ce4ce38d6a1c8a670c53f099d337e29a8726937f26fc36740df85ee037c1794cdd8e5e1c8a66dc3bf07822a3a543c0e701c62a1a669c6b70d7a334a563c51d158d3366294872699af0adc3794cd58e9e1bca669c49108f933460e585ec999f10ac4854ccd93621bc44cc87a70b161132665c12102360aaa664c5331279331e5e5878502bd331614386e899870a243734cc1850a173265fc64f164532f62b486db0ac932ee2d78073177d32e6191831b123d32de3ac8848996b15dc5604cb387fa135a62ec48518b932c63138625005532be01380250c852b8657085ae93ff0d4c00885af13fe0dca656c5c107250c2e18583f506d132ae1ab83591225286e37f86fd0b4603ec50d4ca985820b0c58a802b07b21bf2653c79309f21c0437e82c105860f640154c9f855e0a9c0fd8c9e994b032c26b4ca386060da2650c41d0ad9327e07682ca993b07cc1564c9b8d6e0aa415781f10595326615481f1055d261e34189870d9d325e0878564992b082c09e81b8992715cc325858d152232364f0882298eb1bcc37882bf057a0f0462b47878a061bf438081ff0f0e00ac1ea81158ac615b408a81328f0f03cc07b8c74863f0b8415342ed8c1215c432787870e1a0c7c2d58809148e26c441286f305da1a1218fc64f0f0e1c34646870b0ae2182418f8825104620044d889610b1a1bc43798b5b878a039c537c1e719210c7e32787870e160fb418f870d191a04342b886090d061da43e88a6f0b1a1d4c42886f107821032537c3ed077e10323c3c64f0ae2182442d885910ba200452389b1104e25842c689ef14de1bc437981e7026e0f14073840b8eca1e1c0af431f8c9e15c4304831f0e16216c42e8801104e2d6c2c6431f8816193c2b88609104a208c4108801136226344b0858d0de21bcc38681e7063e039c6468c918e8e322a647c48508b9102e32785710c121a0c342840b06da16343fe8753131a214438686f10de6323464580e703c61d1a646c64f0c12083c10389ef100f201c3424c8b87da32260868910937b118423180fb1379248e2bb89228b37166c2ce83dc990f14644fc4c838856320a04bc33b17f6119c35a86bd0156025c1384c8588fe27f620089fc990714545254c81862a117263fc5190e1531f63168a62933b20b44ce4c7b808a01a263cc73b0e012f4e5e9884e958f19541a78ac698cf319c42849d190b2274263bc4e909ce2e9250bc6cf0846285a63ac7390a06119c230856d0ace1ad41fb83d10dc60e0c20f4c7387e6107a638c0f318df07fc1624c6d86f20c0c1a04c6b886e13bc23047738ee61482634ca5913f62a32633c8270d05319616c8c638cae1c324dbc637136d31861908a5898bf140c62ec43508c1316e281870098b3192c3864c57881a008c3ea4c558ec624443fa8521084a1d1c18e8c5389ba1132628c6cf106e26345e74a21892e2882627c49709de10dc5fd4c4d8b561aac2354c4b85761bd2609c2551825312615c86110de529be4f7860914de2582623c57b02e616b24e5c9cb106d311622e8c43860a31061e58340987f134c61ecc1108c930ee0dd8290985f108c525434b869630ba61cc33b186f10d4243845c986b10dc27c8460895312a43fb4c338b46169c2dd833e901b198c1a8880d13f130c619d8462985f10b42354233846618443424c2d86a62372615cb7309ad30a61fd83b4982b30542674c278c361682612c1f10bd9308e2d38c218fd617c260fc44504ae1afa2fdc40b0bf61a0a60ec2551837161435f493f84aa24fa60cc65911ed305e0088370982b046c26b4c1382fe09ba608c0eb008e01a2514c6cb00fa28a45f24c0f8c461c0a606c30907f60d8a605c1b10bd9302603280fc81870a4414a824f0185301e0ae861512c1301641c89b113752e3e5c78848980728543874105820a00fc06149ad8d8a1afa3f7c10902020242275c4eb0e921fba03ac48b1359010e238846b008601d2600c57d0b4d2ffe32c88f4935b) (ReplayFast.packedGroup 6 0x350e02d8d429d8f1a9c34f81f90485360e1d88e5c90a7360c4294ec5856e17e4761c23716453416079813286eb0dc468283749d8300ac19e845c9d7f009c078841f0ac93af624d8e5f08c13aee5c5843f09053ae61af847a815f006c0598561015d3ade170872a9caf14ac72b4bb38cd608fc351465f8cc2197a240c659176511ee23d84809d6b137c25b4eb3806a00cc01580d7075e3ac4123863b04013ac634d869304013ab675684d29d5f10dc51f8ead899e032c1d5802a9d570a1c14280169d531b0c2448ad0969b0b045a64d4b8a06352a185c30b02f60032753c1f103a53a9609782e900f2048a751c1630b493a8632c875114d51a061798231046e1a040bb81bb0b5a1ab41484e9f85d200da0e4c1c9006d3a762818d469d3705ec2e84e998d32159a74bc2dd006d3a5633c872a88af1ae42d3833d08ae3a4e3818e9185863a3e160802a9d1b140c38086fd058626da5b5c03316d51cb63968d789af71cec6bd4e8b8ae629742ff894e9d1310d444741e583d6079267fc1e719fd3a1e12a86be9d0b07041534e83931e2b3a740c6691cff19ac01b4e7d8b0a00326fac669006d13ee0318df489ef13ec27b802a9b4315cc6d04e7b83f605b2731c43504a61b1c4d4852f090a0204041872b08f2100c01b8e6304460abc07680d697770a0c5dd4e798afe16040064e778a7a39d629f80369ce71c9470482769ce31acc35a8e589cdf159c2b583d3083d276639e89d89cdb266c6934e6b922e17b2734c3ff1ccf10f426c8985099e39960778e209cc70b8c15382230e55063e0c78980934f123c4d34e6188c2119424b83409cbf1404282802a9cbb17c42f58223039d396e2f585ef0b0a08840e74e5986762fec2d085a5108a0f6c0fe802a9caf0eac01584f5018e134a72ac25b1ca709640064e21822e3882728c1590401393e07881329c9b17e444a478982421e22725c35f08f11e2608c84d28f0b0adc680415f82be05dc3c487849c930ba4723c2e7006d33b625b84b3020e33b2722c66d0e45390e2968531006d390642787db151d328e08e80568347328c0d180169c7f107c2b14e3d86922b0271dcacf142a335a71cc48f08f138de1908a0a95572aac5244e3583f60a9a0a1c143037538ce717889c9c630d4c32c8a0a9c5f196444a4e2d971e335a715c9b119ad38a61908e2786a6282a712c3cd0769388e65b86f09c43013406a4e0b8e4e382c3914e1f912e223470ecae9111535a66b488969c3705f41374e1981ee0b2a70bc285055e05340c04e1185ce384270ac5411c2719c43914e118ce61c92707c68105e5383611486789c1704744ab4e09844e00da6c3c08308f9324e2fb8c928743160c1d0483d84ae20f233bc0eb005519d633a80350ced0e861d08d86812f127c04b4d858ae6361203ac43500e92df62028b7c94e715dc539483d8d9620f26c0c5851b01344e3658d1298bf121462f431f84a60c7a5f6c21f17d935762cb8d5c9a9b051c6a64e07871e0fd41c94d39809a34e2702c1690b4d12a636282870951380e2bc891e8f971f2c4884e0184b21afa6ffc6c7086a1afa685cd0b0d0537f6364825305c209ba6fdc00700d137e63a38c889bef05ec0d24a438846290a4b4c969071937d624f84609be707342f64cd5856233524c2c43d130937c60bd826e840f0bd417c8207047137be15e86f28aeb15d409b858e9bdb15cc2fb8a849aa71994386820f1a551ffe36687ff107132b66a986cc955b2ab43864ca3995a328c1c84deb83c608e26f4c2d70e1d379e14380849bcb10f46ec4de38c1a1d726f0c80b0b59377e42e870c92d7192c4b58a909bbb187437e4ddb81c20bd26ecc6cb15cd375e387810908d9375615f84e90de9374e3ab82f89ba3139c18e844c8ebf08c43af4dcf8c2208d43424b9984e22e641364dcd884628726e5c4b30de20e542fa85ea9b9309f43694ccd999a0c9a6e3c4430d7d37163a687f90a45370e039851f08d92fd61f88bf4938b28344c689c4926f111449b4dc185aa199438649cb8d9a14544e54dbf8e9e34026cccd9910710f961f283f10d0536f63258ace9b770ec42674db98ae21d0a6dbc23705f136d600480689b670a9c0d88db18aee176a6d7c64f13d536b618683629b570c341b441e583ca0bca0ccc277033209c26d4c6cd127616426d3c61d14c5369609382f4980b30143664da381a60ab26d0c5ff0b1d367e056806e9b3b153c3524d9b88561f82522c609148927de2fc89f69b3326c46cbc4df0de136562118ac29b270c1c1a24d9181a6135a6c7c307068136364f087e29abb0c1c6ae4d8b931a270a6c4c39119460e4a6c3c625066617ac2018312960b1b145824d858bee1762620c9091881360e3ab82f29a2334441394d81839a17c2631c20718c50aee37886f50c1e0aec3ae4cbb8d6e0aa415780fb03e200aa216c965141a313423584710cc61aac216842f197531364b28a0d189935f621a8d7c9aff16042d34d7d89121172219c3db01f600aa218c431086535ee6bc8509162618cc16086fe9af31c0437e82c30c6535de20e84970ac535d62428ad094d3184c5344d7389de3172104c70d132e346410489109ae3008c40e86169adf1b3c49d8a58996710dc6598a3e9adb014442b430b8d7a1ad41378273023a0212035c39306160e3a025c04b00d535ae4458897111e0d4c5608d698c92))) (q (q (ReplayFast.packedGroup 6 0x3d0e0188c2b086e002c0038eeb01aa16440138f3b9e6e0d02615c14b001630ac79d85810b3a3d0c7a8803701a2048426a8af70756073419f85ed0b6e19ea7a8c259044a3d3e0e381569e870b8c17280369e7730ac0a582c91e76048474b4f3f91ee17dc47e4ef78d721c0c14d84d69277241449d8ef69e7713540688e969def37244434c2b8016001c77b86b90b2a0d1416480271856133a77bc14b1e7e0e0c1c28f430b3a3cec57b8f4b1dee00da7a5c229044217b279dcf3b1e96048401b89e704423d3612a81569e971354063803713ce08840ab86bd099d3d0e0a58f3f00160c541a282c91e7a009c79d8029006e08a42f58e491e86171c0b74f49910e241447888af11f223fc11b8649056e2aba7a1cf431e8f2c443814f4382b20b345d489fb1b523d0a4fdc9fb12053d162fc8e2c9e872ffc4784f418ffa1d4c4c6883f0e1e1b3c4814f3f80160d0c19f85810b3a009c1e58f3b9e763cf6090811909a93cee003803713ce035411084d70d7a055a79cc8af114a0bb4454459181d603520a5c033029600d42c882ea9e6726345e44a6d91be29b446045918b2210dc0a58033000e14f42678cb3074603540758f331e6f0e142304f3591de23f452c88f69e6710dc00583411e63160412a8aba94eb223c44a8b69111516460a580350066002c2c885810b3a29d41d183af07e60ff4619833f070a16fc2db8f3105d53c4621e8f109e630b342b28d471e570494795889b1e6222ac15b8f2e9e632e4444482b713a53cae45488fd056e3caa797c88311ea2404796c2370c9217e45914f2b91f6220413e89d29e5302cc05a80f100d93c9e2bb85ac9e4b10f456a4a75829600d40198a7505d53c8e451842311413c5e12a800b067e3a6c78b44d18016001c21e86cb09a20354013833f1e430e141bc84789e2f055c01481d294eb052c019800b000e14f423889c981aa009c074833f070a0e0c2b24591829600d4019800b000e0d14164802701aa0bac238c53d09a909a62888f20829709644e48cb3086e0a940a585810b3a09a20a5c9c90296002c18a85910b820d0401483cb07a23bec21b84cf0a6e10142888d8119660a6c38182591e2e1acc0a88ba90b86170401a82cd04861a9436e827300e211c4387885b1002291c6c68eff117e237453a88f69b1b23a446a88b706a629ca238c8c1120a237c1a98b711b1a11c22c8c9c919660a6c38182cd062a0b842c8851107fa3604790cefd17ce27ea759c8f511da2dbc480459182962724659829b0e060b8406582a5086e002c00382cd062a133c1d183af07e60d041c285c50ac63acc0ac889d13f62e445d485909e3f27ec5ca8f0d907220dc4f0898d1e1a2f2447b4f0d8e1a2e9c77fcb6f112927ee47a88ed12022f244fd8b6e9dfb240c48286cd127724ec5b845918d9e20e441b89e1131a16446f0cba70e192ffe5d48f21174e36a45ff4ddf8e6a158a4e4c14b001627242e085b506852726293814b1392378400585b7067e0f2c6c0859d0b0209641668f0d09aa3bfc152864702ae05c444e8ddf12723c7a6f0c5b70a7a19b47868efe9393149c005814b05923bec18a8f0b0d7236045d482cd09aa3bf415286471bc205644e48f218e1a216c40089d50b223c4e36688ec9bc32ea412c82cd02ae05c46f0889c9df714f43368efc9393240c6d488f0829709644e48efb086e052c2c089ac8297149c12c89c91df610dc659829b01960a9400584cf07460d0401585c7029600d412382009df7272477d85bb0a4e3c4a78fca6b1e3b16c445c835311ad32d647f88f31e32196465a4f1b91fe3a844794f1986a622ea78bc25913593bee170800b068a0b241a183d106f2149c78a4ba98ae22ea20a5c14b135909a60ab82690d7d272612c89c90b02167477d8cb306760a9474d81569df7149c4e482e11e260e141bc83831df63c566c08675080d3c4e78682e100160cfc77f83cb1b0219d2786c5811bc92726170800b1e1a32cc4e483a309960fcc1a083851df73bec2b14f118d9611e24e4cf0d19660a6c381843705c20c546c084cf0a223c241668511108e3c4444c86cd107220dc4f0898d13922dc2788c8ff11e623ac2b9870f13f61632786c5271e193c3e0bd81569e1b0b84164800b1b0219d477e4f0b8a4e133a784c8fd120a23dc63488ee9e0f231c46888c918d2232a782c8d511b2296446b4f0389aa0a6c3814f01911e226444b88951ac6222a77fc00b067e0f2c1e88365080d3bf62678437068a0d0c1e88379080d3bee1d182590016001c77c84d3054a0a6c06587030e7e1b5c2dd85c70d7e052c7594ef9886e0d142dd8e930e7d3bde29581130ac90e061c083d1067d3bd608e8117055d25e64bc8d2a9de7096c1574dbb888636ea778c81510113bbe0ba8eed8cba16b2775c43719662bdc26b4ee989f210dc5cd86fd0c4626dc07680f71966135c57b84649dcf00c401986789dcb093c0024ee3849e1d6205fc0bb017d3b8603b828a9dbf0ba429a872a9dbb09540064edb80fa124423d8b490ed60ba44ab4d3d8cde34f2725c4871c953b660be82769daf118c42280689dab05f41364ed38a9e152c22e4ed18a66337275fce5f08c23afc0344ec99d92150c7684ebb806e0d8475d407f85d201fc13b4ed19d92150401b4ecf8ada14b420f4ecd84361a92765c40502422532049c12901253b2604084410905) (ReplayFast.packedGroup 6 0x3ebe4dd88a4830f052c27781869d9b08a47664fad88f6388426c4fab860a08927d3cba9148a289c52bcf3f14ad089611284d89f4300cc08c8af709b129164768901148a23ea0c3c14b09e6061a7a8c03505d53d264638c039b9a23b250cc8050ea61f7c41f86cd119a2a3c46d418782960f5c1a38a311eaa0b2418a8f511f4e04847ba851109b60b340c385c10b8e3d245d48fa111fa28647b041878a220b3460188ef11ee24144808f090ae617144428ea11d66061c6d44c03843608a428884db059a152c3528f3f0de2300c7b54fa782963e8e1648a310012089422184d89f433cfc1668de1975237827cdc8cf11ba37344804de18de2213c4248801131a3d642c68de09ea30024112844309b22d8629e8e4894af27844d886f11ec10896077811901a9052e0a58a57044a2d842ca8f4b1f460cd47a88f9b1f413e8e52b8b610b2a3d2c112814b1f5604847cc8fa3065e00327d1cfab0242089452b8b610b2a3d2c7a28fa696c32d847a882251f563eb47cc8a5702963e8c196800c9f47310c7658fa29f5b0b741124fab844a295c0a58fa99b763e8649b800c8e3f1c7c35f4b61844a295c0a582c91e7a36445b08fa11f4f3e8c7d2c405006d3e8e2f585ef0d720a9426b4fa1845224240064b61899e135435c82a50be1089652b82250b2a3d2c0a58b611f272df479bc121006d2d8652b82250b2a3d2c0a58dbb1cb600342228b61006d396e08c8c41801a111426949c79e8a3e8419f4225844a052c52b8e5b1ea20bac0a58a571cb63d4429484fb886e133c2698c430b223cda112c14b14ae396c7a884370452088410d8f4b171a242462086b30d760eac0068385070613ec230859100ca28fc28882e7044a171c0b581150e723e4a112c43708c2011411282cd04e609e444c89c711393d6e47689031eb6240272dc2c91e7a2e3401b8f65099e2df42028d930052396a7d0c0291cb92e361148b8d1cb53e7e069800c9ee72a645e44807846e19242fc880694af052c7b98a569f3b1b3479988369f1324dc7be84ce9ee73dcc7c48f809f3700347ccc03707fa36427cbc00d1b2311146c84f73926e3df47b94c1791f2230447f8d6311bd25de47a88bd1106236c43785770cb20d4c4bb486b917221fc46b8c1710d5120621184809e9b2fcc44e4f4587960c1419f4f3b88fa3d347884cb58c9e22a2579c837131a1c3444e4a579f12295c2ca814b059a3cec17580351eca2bdc5798511196a1bf438184d701da164406a800904ae3db42a78c351622227419f870f0b7e216c4ea8b95113132d67c48f3b05d600d457b814b1eca086c1108a570b3a32d419a833d001a135c0648f449f2701947a2c2c7040200aa65acaf30a223cec52b82cd1f2616d42dd852511363d147ca870f111e216c2118cb5148e29d27a2c8c9114223447a288ca9f2b23e446088ff11be0d4c21185770c922b027c9caf30a223cec7c8c2cd113a2f9c44c4c1786a6305a579cf891e760bac01a8af702962bca7c7c90311ea22f446d8bc906a63e3654c8a729f1723e42fc88fe9e7714a479d4f8980662bdc79e4f87913a22643678f85906e26347c1ce2f0e192e5e2bb8b9717913cee52b859502961b247b286bf09a6133c0298f7c94af295c21b8f3b02963bac0698f7d099e3d447c0c2dd1ee93df6182800c9e77295c7a884371e763bac37e8591186a0e14621854f099d3de62428f789c6323b447a8901117a236c2ff8e3096f323c448288df11822de47134f798d9611f456880371e9b02041b0800c9e773cec52b8f51059a0bac7bc85111efa0c547848ba91e993dfe7bd84609efb295c7a88f3b05d608a410d8f791b3a3bac2c88c6a9b3b15346ce4f7b8b223baa7bcca57086e00d47bbcaf7099d3dbe1c285c89ed301340424f3b94ae3bac08c8f3b0a7a391a79dca571dd604642c88437099e0f2c1828f3a9e070b1c1004a5794ae0b247b48f6f1e063cf47bac527006d3da652b814b1eea094c3628f7708863da27bbc5871ec62b9e3628ae69eeb0b84166831504d20b2449b8f73899e3dc6221800c9edf0b7452b4f4191f223fc7ac88df11821ff44b28b689d673d047ac870f10b627543678eb29edb1b5c35f4a578296295c1648f3d05d60b2401b8f0d8a7a2bce7b284ce94af0b240a58f6509ae2bcc0188a570d8a2a8453dcd510e05295e164814b1eca2bcc2678f0d0a22086c1148f55059a0c5453d8ba91ed61c3c42d880113aa1b3447688f514ae23ea7b5c903145f28bc47888f914b223fa786c71d0df92bce164814b1eca135c2678f0d15e51646023859095e70b247b284d7099e0b9c01888330a220b3418a8af30b8e2ea47a4870f10b620047a68f6095e70b2426b8833070e0e147aa873f0ada03a409980d51c42011c57980b29ed30c1c35f4f6790a2335a786c0311066086c1148f55062a1a942e285c1059a1c747864f6588863d8e222800c9ec323bc47b8a5711f9211e42386f29ebf24145bc8f591ebb243466b4f5b85da23ea7accb7112093c364fd8b91113a3c343674f579dfe226a419c343068e00244194f5587060f441a34f4387a21a92615c37906060d0a0a5cf43029630ac7a88e969e9b211c44e870f10b620042c688929e87052c6158f51006e08844f38f430b0216747a64f53917e23dc46e8d6311f93d460908119147d3cfe4238f3f11dd3d0e7a185851e95)) (q (ReplayFast.packedGroup 6 0x216c40089d50b1a3c4a7f6c2ed1195089618a82251f4f136c7d342259fda3dbc1124fed94620b2429484ce99e733cc7758b7908c13fae1ff8af69fd3073c2e5422599e63bac230853f0b21073e11281cf1ca2369a0e7c225039e1ae421b8a31068a0d0c16480290bd617c45b28e5d0cd23f9c0e44fdd808a003249dc585039217b20e7c9d1044a24ec7e585c5004e00a41e583431e92135c7ef8c1516e6001c74085ef039e118411f8d9c9fa3031c0678fd100553b8608b80cf04ee05340064bed84ee09bc770800c927708942e7838502962fb419b846112763f743468fe78a563f227f2cb9113c93f762958fdc927708942e7838517d2052c5f684611fbe0ebc19b83831cfe3f9416386b30b0a17a449d816b00563ac4100856d022a08f404a80a917313f962f681c91fc606fc01b4fe380563f86032800c9fbf133c5bc84d697db0d1416480270052133c26b811b16e62bac71080071d0239742f786b317da09da7eec4d30cee011c7e8cbdf001924ee013834508c2019c032828b1f8108960a58315044a24ec35a86bd086e1114518834506863d54164838514c6009c75985111dfa14ac2938fd11f8309bc006817f006d3ace26a8c9701a924ee49d8e5114c530d67758c3516f3046c2c84a018a223f5249dc2251f822de42e283151276144475988ed11ea24045b7865914013ace18a893b0a222e4475949cf8e1609bc42d8279139d24ee49d890296f308947e089d102960d0401380290a4a149c57b852b0a220c542e784d716e600dc003823f02fa0754115864716f21c2c4f489fa9fa33f444fd483d8a6e14ec365883d1fb700dc609800c9fa309e4759ceb30d9e20dc4c68fd09fb31b2c23f4fd793f63f563668837131a3f4e3878fd18e163f3632c8ecc9eb323c447c89051eb224345244fc9870a0e0c2b14fc193a23e962678cf305913e8616988a49f0324e45354f4998860d041eb84ce9e0b0b4c4564be197c209ba4fdc8ab05a627ea766c2d3114d08960a582250d6a14a468a4e5189f228c2679c4cf09f600cc57b422582961b2468a853f0a7a3e442c38155006e054433787250d3608aa0c3cfaf0dea2924586414b830e052c18382251573110c5734a458a4e101a0a5c14b07ae08940c38a450b2a1674619843715cd29160a589d187ae13bc1a242698b6a17041a04225844a09a40c389d1148a2ae25ffc8cd11ea23ec46d8fc112012ae6183832f1bca3c02522c2690b3a061c112844313a23e84181830502960f5c27a802b1f92110c26c82a50536080434e8ecc94330b741298cf284d3061c11289d117fe2ae413449d1860e0c1422185f11e96242415284d902423e92134c14b09e609a2151ca190546231c4658a5911910a8e50c8f051e92373447a8a5911f509a60c3822508863e840a58f5517fe0c1c181830509b60b3418a8f3f04d20a8c5d48de114ae23f44e889048e3f23b447a857314890a8e22184d905460b8c01b871f080d300e79f8df5118e300c46a4df58b1a1d4c4f0885110461a1447e8a4911e509a613482e30a7a00da5ffc225060e0c140c3814b1bea13dc7c9814b1bea13dc112832d0b9e090418a8187060a13e42218fa105c20b347c08efd09b22ffc152829b1ca13e4e0e285f09beb37d4279814a9beb052c1eb8347030e089418283031eaa3f342e283070886136c18a8df509b20a944908f929d9b3ac41008ecd0d223f3e20380369f270b344fd8de51f2537d60c38225060a0c0c7aa8fcd060e0c5409082691e9637d44844269859a09a27e6c2e305ca00dc29e866d080d08960a584ef04492ade47888ff156e24127e5c5b90b8a0d027d0c1211f413ef635d85851f613c9629c8f24844b052c0c383d7062a28c451985950b7e16dc11284f500563ef47e3cf4b038a3f0e2f685f1075e19ea7dec4db059a379444c8f9397221b3c41b898d1f7a3efa5b0c9b11f75116649682c117350896170818782960f5c0c385950b3a2d847a5822508b230cc6b3c4370e431b145be422580163e4c1124459829613bc0a584590e422d840c385951e96136c18a8a3306f216dc6b38f11111a22647decdcd111d359e25e85eb080a19ea22cc4591acd1c865b081870b2a052c7de84bd0e4217aa7decb61030e16540a583d7044a13d40158f91088a13042f881c30019089622182249f231b245be422580120ec41124b8d9466359c1bc8f2496c3061c0a584db062a2e347c8833516c216d429284f31f852d865b081871f220cd41978b8d02960c547e384f309b60b347de81211f93149c2a585491d9a00da7e3c52517193f1627a802a96c32d845c64f91829613bc5c6814b030e16742ca83d7186614a42888f909f571b3444c4b8d82962e3400484431f553f0e44d888d111e2a3c3ed884f1f753f0621189f69f7f23245e488d09f7b3e3c3a78fb91f77225c55e88949f73233c6e688dc971b052c2778b8c9f6f29d444b4f2b91ee22fc46e8b6911f92e360c3859d0b2a052c1eb8a331ace30cc1bc83830b7e16dc5c684f31e553ed64508f2314393e8e0ab800c9e570f5c27a802b0e7e15ac08982eb0442086c7814b8d89e62e324cfc99f151d2e361eb8c330d922df426082cd1c92101c38d8f2b0ad52df65f486be830f061c0a58fa3097a2e3409084ef07ae28c46c9800b16fa00da7d1c14b09de3e8a7d9c8ed0ae229127d8c0570019) (ReplayFast.packedGroup 6 0x3d1474a8b910d9e20dc4c689c90a2227947e6870e939313544e48f0b888a133a743c40106c5374e4bf8bd49ae73dec6b949c7887a1494267483d8bf21a123ecc05901ba073c2ca814b0fb220f42e886cb087a271c0408e870019271e5f48198907b1b2c21e85bf1e4220f413c89c698e72fcc4f249c78a22271c5f989e51ba623ea3ecc0dd134a01640e7814b1e163cbc7c3833d182e2fcc74a84370d9a20dc4c6870b0a221f6463984ce9f0f3d1419f83d1004e305c5f983650cea3a5454e851109aa101c7108f69099e144401b89e502fa09e41364f69888a1eb2797cf0b0ba13c5e026800c9c9b393444b4f0b81ba01640e78385070616fc39f85630a22271c5f9870b10b627547d54dd39e5e22ac15b8900938f22bc4818905110e3e2c15b827d1095269602c80dd039e16742ca803315ee271c2db85b91ba6269274ac8ab05a63e3a73fc83f0f8a24e4535886a94db240c47c86cd0aee20fc49c8a6c934b00cc57b8beb06c63a544d2833f07a239fa4d2c43d13493a5635a8c149cff2fa4018802903a6009c5f5852b1a3e1354067810f001a15940ab806d113a12ac0b880af04f23e1c7668a6b127220fc3668e0385a622aa4e3c05900662bdc06e81cf138e374e21b8c1497d7047c5f54c17982e240a5f5c11709a92e165f588d0938f00cc57b80310b3a16544e385bf1e2e00342228c14938f174439f8fe680b3073c2ca89c700b216746e9843719c239fc21b8ce1127617b401b800d2006085c0df84611b3a2e140648a3e9ba7073c4e3833d00b214ac51f8fd1021e1a343478568938f073c02c85b70b2a3d1419f89c70bd617c45b283d10cd2072468fc52b09aa043c2b44d1d80ce11823ecc73f0fb2126c2b14ce1875e347a64bc1c910dd02561d78d1c80b3037439f8059058e073c2ce8595029617442f48437067a2df45ed841f012a116c24d87d90aa200dc80084cb01fa00ac0df823b04011f6639f8a3f0ad203a47f7409588c215b472780a900c602541368e9b0019016606e81cf0b2a0c541c28383067616fc39f85630a561494293888d17d2223c44c8b91084614443668837141a2f743ec807100b2227428889e50c8e17ac49d84c709963ec22f4cf45067e271c2f585f12002009c00385e9006619ea61ac0ed15d52f6e5be852b1fd2134a5bec3af1e1521be2f68e091f451ebe26984d70a7a2bda3d6c0371dc20032275c72b1fd6135206ecd47039e16742ca814b062a12b464b803101fe14fc6708e950ba62df421086b50d7a10dc21e84450e5600343238135186a0e141c185bf067215941238f69024a04b4088812f02ae00ac0b881d9040209c4158827901ba240447e88850d9a08dc6e9884281bb037444188cd11f621bc11b8b2305f2183c3d787ad0fb6291c4d884510b5a375402d8e0281bb1b3442187571ff6037443b8db711510376366883f127220e43cf89b110961bd41e480dd0b5a16c43568359052e0a4c0dd820d17b106ee14b8293041a06ea06ec0dd09d61d743ec877f17b53fee43d8db711b130d60e7859502963d1461a85f09ed3179c0e184d5018e00aa5bec6c9039e16545be4e958a7e00c40198af7099e1ad474a4ce18a7e00cc0a58d150d6a338426983cb15ee199c7e84c978296325c21b85291ed21b247fd4ffd806e03247b3802a9ff710dc48a872b1f4b19cc01b4f698a5239427a3c9391f6d39463648f6e992f073c2ce8595029614a464b86b5088a1cac72889c909aa0ffc01b4c978a52073c2ca84cf09a63d141c283830aca03a464b4ee18d7a1ad40bf82769ca31af45c18f64992f2bac55d4c359dc21352112c7d901ca28720e7c225039e10dc7288c34839f089472881cf182a310c1c283830a56325c26941cf844a39440e7814b1e8e3ff47b487030dfa13ec2a785110a4e31ac7ef80f70756310c015838703ee07ec0f885cb1f4a24ec7358fdd1ff53e963238e09034a09e444c89e511393da67a382251ca2073c0a583450592009c01484cf09ae172c57580d50a4e14940038e5d0d663e9a7a3c2251ca23e942f28c359e8e0d122f2cc350a9e1bf2112c2250bca1ae421b844514620d141a18f550592009c01483850bd617c472e85e9156f14ac75945e981aa072420284d48bcb27442f2852b1e92134c1c28383192d17960e782251ffa27440a58fff0a22149c29285c90b9600dc1c2838707062adc35986bb0b0a00347b4833708c23f7c03285e50bd200ac11d8ff69ed30b247b484d6a00b231c7f6cfed119d2ade01b89d1062a4004164803720020eac7ad84612006191c113821d156e1b3c13c81a5200a00ac0b0800d008a09b2802c0f10e7e15b2801d001075624ec2f681bf1fc540062f582230be13ffe4e884cf09f60b227fec9d10a523d2426784d3070a0e0c1648565021e13ea7fdc6b30d76066255bc839106e27844c6870b11e215c455b4ff982f2055a7fbc17d04553fd649d800c9fe705840ab4fe9806219ec7e84f678ce606fc2f64f1392723d9a112c1cf062a3cfc1128437088a28c41a283431eaa0b24013838517523acc28885291e253e9e01b8f6982fa09bc13b82831ed13dbe3958feb099d08960e7814b062a3fa47d382251ede33ca7f8c52515a13fbe39f8569021e04ca112c225068a0d0c7aa82c9004e0e1426784d7182a3884293803702fa1cfc08a828304d93c4e7b58bf30e16)))) (q (q (q (ReplayFast.packedGroup 6 0xac47978bf31fca226273fc5d10e7e3f226dbc039013e16546158abb84b22aea615c09f00723e24575cbd11f2d253e12d800c89d700ac1608702824b07040ab409f813e348421b809f09d604941a280290686171c0b785c1004e30ac1648f55088a1af401c814b001a0b2c15480d1129d13ae575809e824b10dc04f8445007216ec7a28ab7013e348435c809f086e167461983d10052009c21e85bb06ca3d142da803902963d8c092867509d5253e35e86b90552053c2648f151c8113ae35e86b91ece291472082cb029d04962da859d0d7a1ad435c81250dba0b2c0a78dfc833f17e44a78b40824b1c9c5aa853d170619e204fc039024a35ec01c8437013e0b242228ab7013e172c01c843718560b247aa84450296003427586751ece29146db80371672067c73ac197045513ae35a86bd088a027c01c8125001a172c381843705921ae40a58e7509d6055c0d08dfc89d705ec2e54125829600e404f8125086e0d1401483430b8a05bc1c2802718560b247aa8fdb1ec5049621b809f06860e1c1c28c2b05923d5422280390296172c092800d156e19d47b38a45006e36dc0e38179048b067c1154125886e0b242228ab70d6a10dc1a28029004e13ac7b181251b6e00d429e856502660b2c122814f07030a0c0d241258d7a2ce416582a6813f111400680390b3a04941c2843707023d1421e8e7f06ca3d9c19f8029004e1af435c814b1f9a3dfc21e84371ece12ac35e86b50d720b2c0a78e41148a1a342b4809f04ed39fe21e83651ece11146bd8d471cfd04962ce8445024a3be40068039086e3d1419f83d10052009c21e836502963f347edc2cb1ece1af435c82a9029e132472085630d1a29127e6c4371e8a00e46c0843d1e013e5640a85da9df310dc092833f07a210f41b28f450b3a111401c8d7b1a8e3d9c73fc5d1156e19d4522800d1b6f1af435c8f94928b39fc5ca4125888a00342db83390b7e0e0c35e859d0b2a00e40a581251b6e149c29584c9128a00da6dbc38300723be42b141258d7a1ad429485650e5604943238fcd1b021354065802b03820a9c0ab82b102e222645c886cf107e210c49c87571e4e23cc6db887e9f9b1af47f584cd1f47073415747639202241446e88f7117e1b342bb87629eff149c2a78f7e9f2b00dc0bc8e4089d7034429f84ea9f0f09240bf822a94e329c45b74d679202221432c8d669f0323b443e8ba71acd3dfe01b8e411706086435247198e321afa7bdcd5312493d9e068852b09a939d614f81c709d611c473a4f4f948e29aa558cab116813cbe48288ff110e23e47c58eb38c923b0a720cf4f006d377e01b81c702fe055a6b9cf81107d359e13e89e499b314a46ef4ab79b020032519c5eb200219ea518cbeb01091b5e21b8fdf08c100e601c8a31093231ac2f489d1086e1b5c2e087208daf00e4518849918d617a44e884370dae1c866218fde8daf00e41c18a31093231ac2f489d102961c8403280f10ada159436b86dd0a4e14ac7ed47218bd200e4518849918d627445198cd90bd200e42e38a31066e0e0c24c8c6b13a210dc0a58bdb16fa00dc24c86c5156e1c8460986bb1fba3442518c0390bd20d0c1c28345004e0b247aa8a3102961b1455b81cf04e22fac71084d509ae149c2228fc09a3f3e544684a33886e3f7c7758af7135b00cc2c845e9807216546b380390b7616d42ce859519b2052c6198a330bd226b255bc6dd050e04524d6c3d10b763d145198595004e073c4d681cf0b6a19d42dd86b5087a11141b28a451a3e3acc55b8d729a3f1b6c3708d1f1f8135ce35a8fc10f5a0a1c6b64cd980722bae0a580dc839f1af426b8c1515d50376360873319b100e601c84f30072073c06e85b709de28ca5c7ca6b11e92c665c789ba81bb037401c8b19120623ec32789011156136c50a4c35915628564dd8a15159d2c6606e803909b61b3441c8837136226345e988ad16322412602cc051f692f4e37a8bb5856e22225c6cfbb1e55037601c81cf0b3a16540a5831509de14a45198b8d0b7e16dc06e84ef119a236c48088ab09b6272672089ba81bb0f5c27a802b062a0b1c26d84ef1f7203744c4cbd31f7517963a78fba81bb3d9c123820103861d6c3648be917d901665da8ace8073226406e89c9039e016437e8703131216742ca84ad0e7635cc21b8eeb0bca133c1ca8af7006630d444e8bf30d9a20e441f8837102a24e44c6870d0e1600e47664d7396220cfa4e4c1cf01ba01644c48595139216e42f4833d1132227444484370e062f6c21b86cd19c220dc4c68b7b0a22134c0768037005606fc7358647159d272637e89890e7617424d2cbbf0b5d26262df85b711321f6644e88970c9e14865c886cf106e2634268cacf111101660e787d90b7216dc4d28059029614846b98525067e009c7a286cb087a134426a8e2115d6120c13b8363006a0602290c0dd039e1f644d280590a422722435ce95120514862db889d1d2a22742dc85b7062a12b4290843709363dfa3fac26f013209da3b1c6591312281a290c6cd107e20dc3e28939131a21ac5398a6b0cb22f241078f2106a21c2c086876306a61fd42904f2185a6227a01cc3df14e629ac32c8577179205c42ee810d041e06c409e876302ae1fd40068521007232aa785c4d51e160352240c8f5117a233424088da9393073c3ec85b701ba16e44d28059113a) (ReplayFast.packedGroup 6 0x23346ca88da80db01a4182844309ae032c03680af02d60cac11d85c884c71c0c1988e8e847735ec036416b80d20c1422184d7019613ac03640af866613aa036c52900d9028e10c820080db01b40348305060e027c288831501463d6c512885b0e323daa051c069060a0c1c04f806d0cea110c26b80cb182a052c19783330ba2149c0158037047606f47fb406d80d20c14183809f0886305426b80a30196052c0b5829d053e01b418a82b10d361a340a58a711df214446ef85271fee00da036c69b0d1a110c0048315065e0cd42dc89c10a4e00dc036822b0a4a05c4131826b015e0d0c44e416b8aaa1a6c346814b062a05ac2e28527006e09a401583311dfa14442928e31123b2afc36c47af974e2a7236cc8b9123a232461788d684d306f473a820082d7155400585cf02d60cac13445558b3a0ccc134c527005600dc0de8eb0814701a4182844309ae3054183809f04d2032c288800b062a149c292803701460cac2e2802b02d622740de823d15760802051c069060a0c1c04f844309ae032c005800902960c542e7823f04a6155415382b11cf63be4538823f02fa08ac323868f13ca09e413681a51462026c051856c8aab06f41118f43005509a6065844302960c542ce832f0b720ccc0158527006e06f411e8201053a2704292889d0036144413486470d4a08ac6ce855502e2098c13580b5068725144bb42699fca1c2c47a88bd048b236c42d8577148e281a04fc443182a3384800803680d301a404f803902961ebc1348937099e3e244a083431e920b241c2846115ce357c359824484d301a469080390f5e027c36c8bd109ae0a740658d9100d2052c57582690d82270452d815116662d8c1a24b338d822ccc1c284610fea357a599cb63068127062ca86be8f971b043988b0684d300e404f80690f5e1b641588511062a09a41a18ba914e22fcc385885b10b220044d888471ec109a636c8039013e01a43d78bd109ae032c5b182688f5f1b64034809f0072052c3d78f891e2a096474247af95d60964153815515cd1b6604f80390f961b6449b84cf09a63ab44a080d103f60ebc0068585192d1b660348d210f96052c01c8c2b1f2e1b640a580391856027c2658aed0592310c1c28461129e03dc64d86be8db3052c01c8c2b00d2027c2ca85bb0f5e3d144a784cb055e28140e286d9193603dc4de47cb813e00e40a587cb1d5a071455147cb829600e453c87cb1f2d0d0e2ca8ae680d301a404f803902960d0c6158d73166627026b9c14b007201a41a18c2b1f2e01a40a5803906861f2c615cd8109961862599cf9715db1aec2658aec94f3096459949c18f5e0f2c1bcc7af099618644a782af038a072c01580f7001a0de47cc486f94661f2e265894f05511ebe26b829f0be1186612c8fa286f3047c02b434380d2027c01c814b126e133c2698ead075e07141a18e53054d0d0e0e280d1126e25040fd8e7d10dd01a6034867f06f230ac09a8d73013e00e40a583150f5e14445e884d7182a29e43768efb030617147e58343076e1c0c654829f0d1a1a6c784803707be14dc44e861911ea3e3c16a82d70f1a3a8230ccba90d9a20e441f883713c224e44c689c11b1a36a42c681e90e16084c32c861905ae1f2a784c17904553bee3d783790a22227444c8e779c5e3f9253cc09f00721ebc5e88c15185609640a58a7900d239dc7e580290072027c3d78bd11cfe135a538c8f111f229c44824e7786f235cc01c809f0f5e2f4460a8c2b04b2052c73b82a7029e1fac0aa8f7e9cef2274288831515770ac47c08ddf11ea29c448047af80d20de401c8c2b04b235cc04f814b062a3d2426784d31e2a0e141c185c50592034406581c1054e0b040fd889d0aca04cc44c8b951bbe2aec0b881250d661eba6efcb95107227847ab8f80957720fc49c8ba9113a3c7c38485ac8f5f1afc230824582a21fd2034cd7306f200e4615809f029601a45e88c150f5e1c0c0a580391ae630ac1bc809f00d22f4460a84d70cea172c12c829f15761acc293803702f209146ef4abb8072027c0a58d73185601a45e884d7182a172c12c8aba9ca305ec13781a102ad2aee29385251f4d1ebe2888259062a3c243d78847056229e615381c71ee91ebe4278849100226345b8871997e61c2a034c5cb04b2133c2698f150592032c0e080690d6605ec7f940698b920e1400386bf08c205443fa806886f330ac6b9809f0072052c3d780d106f21c642e28c431df600dc33781c702f208fc115471986f200e404f8c2b1ae6052c2e78383157629e43d780cb04b239dc33781c7054e0b2c11e822b0d4a054438c4abb813e052c7b786b315750de601c809f0f5e034461582591ae6052c2e585c9070a0de47928e510a7a3f363648fa69df323d44808a7111d936de12c8dde9ae716542ce8c2b1b6e16e455d85b70072027c12c8d7317a230542938dde9cff032c1654d7384b204d414684cf1e2a0e5457b81d9024a0f7c0b88de51ae623d44818f8f0aee0b5c16a8a6b0cb200bc404879d102a06e42ee4d7394da22545c88d730d9d2aee01c809f157536de01c809f0b2a30ac12c859d029636dc73f870305823c54293852b1bbd39fe2ca82590b3a39fc2df8ef91e2a2f4460a8e9b1eff149c7204f15899e134c1e580cb00553be612c8e9b024939fe12c85d1067239fc2888bd109ae032c01581c1054e)) (q (ReplayFast.packedGroup 6 0x16dc2dc809f119e23dc4428901120a22fc2bb86591ace09f43678839107e20dc3b18999127226342348a731dde311c5e4834d06a2322c16b8745084e315402e882a813f00e42dc85b709e213d4015814b0546027c1b2825308860c3435f409f8296136c44782c9109e216c37a88950562094c0eb871f19320a9c26281ef013e15fc18942c993aa0b245ca83531179027e15381c1013e2fb2151c0390b7216dc27884f50056052c26d82a306923034164885b112a0d140ebc2cd03ad0d1617783490592213c34d86f485df10f426c80d3038206f4006836100d10b2652389d5172a035448142a3887a120c04082479cf237920a5c6b30d6e169c3f581fb054e0b340a5822d9f1e2e5444a8837131a075e5e4889c82971acc6f240d594e623d2034c443006e034426c403980d213cc0a5824701ba08b425d806907ae075c1a382470b8e0d14221800b00120e147aa82c90072052c26c84f51c420354018810f030215ac36e826c845b12ec03483d703ae091c134834508863d546c982c918da00e426d814b062a136427a80d100563e4c33a8407006e06f433a8f3f17523d6452b8bf31012208c2d68171045608b46fa868511d5091e25d81d700d20f5c1a2844300120d1c1c28f55059231b401c84db02960c5426c84f5048e1a7415180d5021e15ac39a8f9b180a3eca151c14b00d20f5c25d81d7068a110c01c8c6d048e1a7427a802b059213646c984db062a03447c982a312821cd401b866f0e51091e03483d70976075c1a28443007213d416484d900120d1c1c28f551b2631b426d8315048e03547d68033021e15ac1778b6514650bbe7ac898913f5091e03483d70976075c27a802b0592364c26d83151f262ea412385e91eb63cfc52b8fb91eb2378441c8bf30d9e0bbc60145e9897601a41eb81d7068e17141238d93059213d40158f9309b60c54199cf9b11322e5441c89e11dfe224a123c06907ae12ec0eb8d931bc9075e03484f310d6052c06e81d6813f027c0c041d780d20f5c01c84bb0b3a0ccc2f48443060a21ac13485bd001600242ca84d901de03540158033006228cc0eb82471e0521ae03484f3066617a41818305097600e403484db10d6399c18a8f9b180a233445589c911b526266028f9a90d70ccc2f48305088600e426c806909760cbc18184db062a21ac484864713123e6c6028c35120521ae26c84db062a26247cd8c0510d526260778e2114a11c7e35e84c319311a765a4855b1e490cce2ce8595097601a41eb8333157230ca34cc6c31c710cce03484f3007201a41eb814b066600ac06580fb05521af412c825b1efa1362199c14b00d21654199869d065e15542df84bb09b60c5434c8f9b1312226234ec4bb066616547a28f931e021a662ca8de4866700e40a585b50e3e167425d803900d20f5c2db8f45067e110c18184d901de0344015869d05822e6c34c868d06663ac234ec5951bca12ec2ca85b71e8a01a41eb8039067e110c26c80ef00563e4c2dc859d09b60c547cd869d0c8e223c4e088091272266441f8b95151e23324e0c9c1141222f46e688b0938323d46e688c892ef3c9c2d8835311711a7603483d70072110c26c80ef0056034418184db02961a744a28037037a08ac100817105621bd44278a4713aa2e545c78902928b105c522469d8d3a08f47e749418cda1ca434c84068e3f1b2468a45559f261314036894f19310cce0de8fce84d316d42e08346814707c42f840398a4a00e40a580dd00d213cc13480a300d212f428884db062a274418386d720023d645d4871914ae2162134c0390b7616540518069097a144426d84ef0a4e28cc68f871910b6216452389b11719028e01c806907ae16d42e084ef068d027e10f80a2807301a427984bb013e144403484db062a14a4292826900723c1c38f8f591b9a235c46c8c6911a900e618a806909b6149429484bb04d23e6c01c809f0a220cbc5ff83331f6a2c6468f426980d20f5c27a802b0a92152c36b84bb013e136c18a823d0d4a191c13483330a5214942888f9b1eb21c2c42c89b1030d09a601c86d700d2152c2a483d709ea00ac11e86a50446027c29485250976144426d83150b3a0cbc10083331f3609a44248a94866701a41eb84f5005612fc0a58332897713bc034433384a6326204fc039060e01a425e90010dad00e6034814b00720f5c25f8cbb097613bc1a28e55138101b612c81c1055d01a6034800908860c14183806d0666027c2674343893209aa199c7030dfa135c60a8f6d053a354204fc06d0296037404f41d59522221204fc333068601a41828307013e01b40a5831503aa144411d85550e3107564a086d7060a110c0058009065e16f429285111a3e144438c885b148e19d426b8b73004a0754124822b02e229d478d4941866a110c24c8cf2906714dc29d80368daf149c29580368d370ac455145559e7e216c400889309d72db444a434380d201b41998305088614ac2e085b5068620cc26b434389321b5a199c06900da110c1838ae680db01a4182844300da133a0f1cc6303c637e2195cfa116de3c12135ce990ac905ae7668a6b127220fc5ca8e0280db01a41828443001201b40b584d7182a29ea134c98d141a3f4c46088df170a292a0b5c52900d201b41828307013e05ac28883151fae08ee7af88ae82d70cbc18289c70a2222747ea8e94815f) (ReplayFast.packedGroup 6 0x1cfc446889b112e3eac4478839106e21bc21189b105b20b6c4e28c490ed231dc15d475b8eb620bc0bf8fc2931f120c1bf847c923b1b3411683bf0faa174448e82d310dd24760c1857d0f1222b444f86cd1152193c41c883f106e26c449c898d0e1a1c2c0868511123a228c1a98a070a3a16c42bd820f0f19247621e86cb0d7e095412b800d1b7627ec26d8af090df20dc4c68bf10e191f5611683bf11121b345f982d315e51cfe21e848d0d96149478886bf06ba2fa21dfc3bf113916e606484d2877f0efc44c43738e9a1f541b943bf845a1cfc30d85b90f120efa081c10b02050efe44486cd0afa0efa417c14d0eb50efe41b898d159e191c4174103820602421b9c37106e60efc207486b825224923c4c59900711cfe116889d11321c4e4448e2f0d1b3a0c366422d80ba08b4658862704a61b6444c889b019617d466a82ad0bc6364426b86bd08860ab42cdc1cd0019120675684d50d7a178c15643458d9e263c152cbf30e190a8e5238b68845b08b402e8593054616fc6f28c170902190401383cf07b60f541658345054a14442aac7190997216c263ca471f6d0a96129867509aa133c06886b508860a941b28a451f4d12060f981ff068b094c6f282a7182e0b345f989eb1f1d0a8e2e8889d17e60a8c3208027079e0f6c1ea88991722279428884d50e7e158c2528fee8547227443581f303fe2a8a116c05d0b32164c30d85b90b6e18c4317822d0a22032c1298de5068a0a8c1544345886603dc6748481113908b61a282cd1bca08b222cc4f7147d0d1606586950d26094c1548433062703cc2b4424986260032122c3451e1905a629e8e44815f30b445f405d80720174057857d0b4e05a41228095049224b460782c300560eac6c88ab6849315f40fd8fc70aaa303a122c57d0b721a343f585ec82d3116437e40af80ba00e443780af02d21ae42bf8581001a09142df84f30dfa24dc28885251da6347a122c1690b0215fc00680d30d761acc02e84f30e0624dc16085270a563a5c2634169815e21bc0b485bf1bca305a057c86f00ba2fcc05786b30d7615fc2c0824911f623d473c84cb0b7e22f427989370a2214941228a8c899723d427989370a22149c2958ea1006e05c416e8bec8493092405786b910de0174279870305860b0401584cb1dee1e241d18e968997160435d86b317e639e40698937055e14440e8817d139d0926057886f00ba00e42e885810afe1aec3598bf309e61c0c16182c1172a00ac41b8419131a0f74124851109961c4c16684c6849324dc73c40af90de2fcc02e80390b4e247447a857702d216fc0b18167117a24b437e8703058600ac2cd800d088a24dc76985110a4a02ba0b4c05d0072169c43786750ba21fac279870305860b04124802b02d210640a283dd074608ac4a7c2df1d2d247602e80390b4e21bc5f9891d02c6059c49686fd0e060b0c015859b001a2cc449b459b888627441d385530b35247602e80390b4e21bc5f986750ba21fac48e8165028a24b438182c31722092401586cf083220dc1ee898d07462b94115491d8b4e05a40fd84f30e0521be6bd805c898f0abc6758bec84570964157822b097b034401b437984b6368a04ac44313f501764a7857d00ba247404a83791e963cda1bcc09514660ec426584c7097a0eac30c837910dd24764a7857d00ba24742218445156e0ebc2668f65039a18642f68f4b0cf5247601c805d129e30042be89fb123a2adc52883ab075e07340b285ed1d5a00ac33d8f4b1ac9247612d80d3134a24dc26c8fc71e960eac1d7802b123a00da528c039001a27ee1d883130bd6100c519494f929e22724e4c35d0625253e02e894f0b7e27244fd86bb17e6294447d890111ea39e44d28937059a136c59e870c94a31aec5f98e7916be26924e4c94f0b7e01744e489fb8a221c6442d8a4713aa1b3445e88fb11ea2da429288da9393253c01c89c90b4e058c36c8937001a110c4e8c4d3099e032c1d3802a9393253c01c81670b4d270626d8395099d253e02e8bf310d6253c2b786b30d76160473c80d3134a0abc64c82a90a2206c40e882b1043e273c47d8901033e23d24d2c0d3126e326436c49898afe00324a7c94f10d721ac44c494f929e26240b482590fd6327a4c8c6d9071126263f581fb113221ac551494f8072169a1c4c5690712159a435c2cd0295017602e85b9007221aa48ec11d123921ae2be842f10d600dc2d380d10fd624844a7816905be18624a7c1fb02ca253c15649418db23ab248ec0f900ad21fe1668647132121ae3358cd08db313c47e246ab9c6a05a22f4cc0d090510be1d786690bd5017644e85e900ba14442db85b9085e22f447a88db0cb21d44504442f8a2210ba34dc4ef08b910be366883f106e24e44c68a0d0e161c3c4fc86591172235c43f834b06a62a4c2178a4a8903247424045e98a4a0172217c1090d5610bc4d244bb993213da02ec05d086e00e427789a108ba0e16232849b18210d161d6800c85930eb401b414b9f0a2e5202ec05d0b6e16e401c814b059208b41668253068a0e1444c434594da05c41a24385972a20dc4c6883f12723e0c1a2817114d6235c36c870912ed0d1613782770516029404e826a85931acc35a86b70b4e134c06587eb013e0a9c151c2cd0459075e73c86be8297017449b8246813f07ec165405d89e213d401581d909b6))) (q (q (ReplayFast.packedGroup 6 0x341c0f48a4882c319ac49d405387e221fc0508241004a14440b0844509a62df471080cf00a600dc74081bf0bda1acc1638201032e068413941618a2236ec12082c7001a05840e1820087e321fc44d874f09b62f4a14cc58307621fb209cc8bf119e22b42b8832115121b346e68a1d107220fc357879f1272331c09b81391a561c241f886650532041c3b9487f8a22017405085c510fe17d43108b510b9e032c366883913c226c42408aab11dd12062fa86f10de6136c1588480955722fc6dc88ce9533032c36c8313090126ce07c802a934b096c4d28ca3006d21fe01c89b90a2202844d986d9005636ec49b8ead01961ae4366800d039a186443f85ec936714440e28241124226cc49b800d0b0a058412c8f0e9367071449084db1366226a260c6b909823e4a4d9c9b304020de40b0800c9373106c55540d591ea19641e2870b1532035229dc0d304b626944dc82af0a76072c01b4af18b0a09645c340a181422262575c25b1349294616a8a509573198c1ac85aa921b301c4868ae4939327843cf8c070eca1d1c3ce8911020e0a540a182928b9f13dc757418d8b060ec44e440a180ba173c050818d15721884349869516a213dc24b856d01e231aa55cc18d0072017434d85ce90c7093c655418d814229ec0c6433387c616aa0c6c05d11260634199888510f22bac13f88631a261b3443d8839107e20dc21189c5136224e44c68ae51aa62ae2575c6cf13ca20e441b86630cca26c44c68ae51573265c3874a9b974a13a4625433384fa017405085cf031a0cca543c2a9054e032c55c43338d9e20dc4c68b7b107e24e455f883913c210741998a87119e22845118c0713ca27e43878647059a0b5c48882530e8e036c5a8802b17be32640e280d312420032543c6cf107227845438c0711352a1e367883f12722afc41c8837131a27e4387889b132f26c45118a50831b028453d818c811b010404643338c3e00e4555418d950e017405085cf031a221443c86cd106e263441f89391aa620e451189b1133214442568ae515360ccc4cb8a4910f52b9630a8dee8667107424686cb13c6020c7408ae50c421a4c199481b8b06206a572c43d0d963c4423e835f06ba02047fa418d8d9a01742e7818d150d2afe0ba86651a552aee46783231f360f242c64ab9838a00aa555c61f075613c41ee4a9590861d5c41c89b1057e376c37a4a23936227843098cef1a0d063644d888d106e2634256883913c2301c54d89970ae2288c41f89391aa626c44cc8511152a292468c810b111e2e4441f893910861d5c420877d0ae212340c685af06923c420c6c2f7031a344c0488864953715c441c89e1144620dc4c6883f1272354c4d889990e1204342d583ed152b29243b94a8780ba224a53dc4f31b4d29c616a870c94db0eac1ee4a5b878e1bc234dc437092e1a6a52bc315153600e2528cdd51a51292628f89110e8e28ce2748a870de9288e19186130b1927ee1f582fe878b1c2c42c88151362216c4008aab1b422dbc52e8951078a079c07383e9176e0bfa4e0c839107e20dc4f089b1127226346d08b6f149229745398d5316b62f22050c0a111290e76087825181d204ca050c659014201742e78fe50a22094421b84f912ba134c349803908ba33a424f8c1084a32e5441f893914d620dc4c68bc9041e19647f28a7307da20e440a89e1175212b44498875111a322c62382d314c21e6c3d984270f4e0944000839d0bb217743018c94889713bc6bb43338db2158a0a5c3ed021a1dca050c89b112a028402e8b95107e24e42e7865914e63f941a4851102950cae40a89b1149227044a8414b886e268420e849709de35dc1358693021e03a401c8133071a029c22f40a1972a20dc4c688950cb22b3c02e8b95107222540a580a1136227841258253105a061c195844b1141028602e8b95112a20fc49c814b059a173c20e89fb14460ccc5358a7302e20d241378277051602846964a23887a12342928d130d7e278c23c828b152e0c34041835f1f8127ee35a8b95107220544d886591fca14444fd84db099e0e544a8889293f72924449433380ba173c18a8039066639dc34984db0a223f224e8c0710121273e040835d0019148653588f2845b09f413f886282d71964453409593d20a9202ec89d11321e24116816b0c4615f42d389cf012a0174290816302ce397449683ab181e00ac07689e917e21c2c2888c408a431e24116816b0c4615f42d3805d0c4615f43f585ed0c8e14820b5c16b1131264e56788a082d7289442d816b00ba273c1528ecd0aee16fc7908fd317e612b4511810d1272281c2d585ad06a2164e107877282d7273c02e85d106d62fcc44a8b95112e3f9441f8837104e24e44c682a5159e04340b5820f10ee15dc2d5823715b20fb434283c3123113fe019852b061d0176116805d136e0b0c27f80cb139e188c2c989930b7e094c6f282a9059a3e3c4f482a513a21c624c9c22d00ba26dc16180cb139e188c5f985f5132623d42bb8253055a0aa40d882cd0bb62f2440c885c93272fcc12982a917220b344c949d18a220b345a184d2939f08b431684f314c508b6116889c923b289440b486f89d2139c3ae422d845a2262417c5f90c9e1f5615b8ec28e7f01dc00643bf91fa193c782870c85b715e42d542d987ca0fb44128a4714e508b611683bf0faa15f448e8889189e) (ReplayFast.packedGroup 6 0x17a60b48e491a2914e629c811d02321364363898f0bd10b8e1718af100191ebe3648e108f5320e44d8874399ae222227dc4fb0d2710dc269859108c90e1e2798ddc86fb17b435d82ae841f1cd4029418d8886206a05bc939104e194c69582050d09014e029889c80bb3f7c674405380ba224c44c80530e8613cc05b8bf30ae2083a05bc05300ba17243a180b7031a17d448b80db112e2fc4432836b06fa223424b869b070e25a453b437d8ae21b345428839107e278441389391a0e1a1434189f5064607841f18c56831b0174029818d175220cc5f9820f912e22542fb8a850d9a056441c883f0d26205449c86b90d7a110c222895313de00340d88946831b017402985c90b96060c3a18039106606343d785710d361b3441c883f106e24e44c687031d22225c32789ef159e228c7918d491572083a0c6c05d00a6172441980b7007210f40c687af0a4a12345ed84d304a20df42b244fd89fa3a4437f4693907220dc40a898d1b0a2a341ca8a66816f014c4cb88fb016e23d42fb8bf300ba17242e580150e8613cc252895f159e29fc5e488ab0a220b34689828304a61ea41538e9108321a4c37d803907ba1fc41c647a983621ea459c8953034a205c0b88f4e932f014c05b8897132e27062fb8894816f02dc44c49b989fa1bf24afc85b10ba2004523882712bd0e060fd81f7034902de50089b900ba014c2e484a51402270441985cb002a1d0c01c87af1d220e04162813101ee0a0c05b43818d9a07dc0fd883f127227bc0b883809403014c44b49c190661d0c02988970e0626e62fa899780ba014c2e484a50b96005436689698c9e20e441f89e1104e24e44afc683081215c43278a5712d121fe48b8702906713cc3a147f187460e9c1b447af883229b23a1c74311391d8e2b283830d3513b601187f109d90c2e22184450615083e38687a7041e04fc3c647518b0a055a3a1c05d1126014c3a1437d86fa3c423a1c89b05da225a349c4f10832158a2dcc8d905da23720e7caf50df9022e35b81cf09a63034045453b8eba12ae5e58ee30e81120639d8a80824b096409243c585be0aba029c05311390c4e12c82ac82971a5418986328273088415440a189f228f46ee86fd0c662bd40768eeb19d1022e710848281132a5c12d86be80a722640458053011235ec50040898116014c05085c500ba13cc044813911d21b3441b898d1f422f2209cc28d0d9a23a445b8ba7175212b441c883f106e205449c898d14d629cc6c68a7f1792083c1f6834d191610f43cd87b3099e29541ca8c9503be1762044c08b00ba02845d481830272022425686cd0cb220dc4c6814b14fd022609c808b00ba014c27983c5086e02221e2cba911921b3441c89e114ca1d0a09cc0a10b8a022c45c81391e423e7209cc05309e61cec6bc40d583e21c0a045ca7b00a5022639d895c80a7017425680530112022c47680d51201022e256805d01421714029808901161d8c09c8ba70ea2363209cc3c502720d4c36688371c5e3132070c0e1040d04e609c88d6878b22e409cc6590e160f147c6408b8112014c05085c500ba04e402e808a885f079c37941398f5e04e460c8a9c827327a45d4870b0e1e27e432c866511722324366883913c204e2213c2551be1022644c805d112627a4044805304272dec444408b89de271c621808a811310bc213805300ba02844f480891135022e2778437191d02262e2843709de12040b0848509361b3441c883f10861f143ab89b10e161c3c10981bf0cfe27e41668183111e21941a98a93021200bc1b982530f46022c0448a8715ca0ac410344818072310c6528b50885f02842e2888a884f2264029805d0142171421388931136222c4468571101a1b3441c883713c226c4511898d0e861c3c30a8a9b1111109e2e28427116e23bc46386cd107220dc4d8898d141a1c2c3878647059a2bc461788d50a7600342c183b10fda2dfc2f585f30196072c4198480884f226c2e286cd107220fc41b8939131a354c4fc870f111622344f0857115121d0c0f48996827304e43a141bf8c3e00e44dc41398c2a265a029c89900ba02842e28183095a014c5d48139174e22dc0df88e88273014c02e8ba9014217140c184ad027223dc45f8c19037f1b340a5c839107e20dc40a8939131a29ac5398bc9041e0fb4645834d021a1db43d9897b14aa04f40bb41398272014c0a586cc82c310dc22e414b9072225421b85110cb20caa09cc05300ba02842e284ad02962e9c45b88e90d9a20fc41b8939131a29ac5398a090271052e029805d175202842e286cd107220fc41b816113c224e44c688f7117e233c5558a6b14e62f24544832114c2180c0a54161938222520a5c20f026e32446458427044904e65e4820f0295014e0298b510c421a54349851100ba02842e28139086e13dc22c84cf01d6310c67441398a221b642b18569026203a44af84aa80a701744498053007221fc28880a10b8a060c0df81610d9a20e44f08aab119e22fc2b88a8903d2174c33f84ad137204e401583c901b62f1a0dfc437032f13dc22c84cf075619dc67441618d9a21fc02980a10b8a0fc401c851113721b6401581bf106e263441f8939107214440068161018e134c21e89b113322784445888d032e223a0b0c585085e058401b43f18016160c6c141bf888a16e20cbc3210ae2288c6a9851d1b52)) (q (ReplayFast.packedGroup 6 0x95e0fd82c483bf1cbc279808b1dce095c35a844515021c9c6a881df1c19095e279872f12b9077e1ff84d483a71b24173872a825b09fc43240df8096083c02980df0b96188c2798d4681bf012c06f87890c4615f43e785a7125a0fc40b18c0f058a03b462040df8096083c02985c90e5e13cc1c4808b0ce219cc52484d50bbe351a045c4f30e5e338c4ae407f8ae2224a025c20f009601fc2e8836b011623f4456888511ee19242bb827d046e1b3c41f8843104e24e43ab8ad90d0a2a9477783c30bfa0f8c20687d10fa61da43a382d101bd022e025820f00fe222415b8b95107226c444a8b41112d01fe02986c900a601fc3c4820f009604b477389470c8e16fc04588fd115a22fc47b88cf1ac615dc36688dd107220fc41b843d0ff2205441389391c1a17ec5528349069a120c733869d072a134c29185dd1c4217f40db80db0a75022e107804b00fe16fc3c4808b087a065c21e84430d72131c7b1408b8116083c025807f0b7e3c02045c20f009604b477381d30d7e092c03f8789128e16fc12b8edd0d9a0bec41c883713621e7c40a8fbb09b6133c269808b072a02e406d8265056e335c14b83c903be22545a085d7036e14ec46542659152229c2fc852283a7014c03f820f009616fc0968e791e021fe43f68dad090504b644d80530d9201fc2df804b0f12083c02987230e5604b40e9826505fe110c21e8445032e0034263c1630b4e17d4263884f19ad0bfe029807f0b7e012c10785391e010996029812d1c8d074e03f804b0d7215fc2c081d30232396c26c84f10769074e7238052825b014c03f87890b7e012c1078035025a099435e8f6502c605ec2d3815703e6074a132c033006a1afc5f482651d763c02096c05300fe16fc025820f0d72160473c812d1e01065e454889f1146358c453412d806a3b2479d8c0d0ab6133a07ec4ef132d012e02986c900a61d0c339807f0afa083c2f085d105fe065c3c480370ec6012c65885df09ea299a025c443088a003435e86730afa169c6a68165028a17c436c83ab099a00ac09689910e360b1c07e87f500951d8e2be86bf138e189c5eb81ef12422fa23a1c05300fe15f410785e10ba20bfc364876286ff1ea45ca42ff8ce20ebc17f86d906fd1c5e3388b5c8bc301fc2df857d0f12014c3e786d91b761c5c1b1895f0e8622fc46e86cd06a620fc49c86c90ec6191c33985b1006e05c44e386bd088a00340b181570bc2169a4e3c6d91cae133a3a1c05300fe15f43c487cf0db236ec38b89c7088a1d0c3398037001a058c2d38cb10bbe299e06384d48e87271c35a805300fe1e243a14a57826215924e3c05300fe1e243e786d90e2e133c72b86c91f4a1d0e39586cd107226c44b485f50e85257e36c8dbb087a1b1c24186bf12af013c76e47178f1200d433887170bea226c49ac7a90d99065e3c48c4f032e17423fcc4031cd11fb60268a7d079b13641e684d2832f10dc0cb87cf82ce2f5a38bc57d12bd164649d8ffd0019148e2bb8b7485ff0ebc3f6407f841e014c2e585c9030601fc2c8871711de15c456285230d9a20e441f89e1102a2aec17f471780a6083c2e4807f0e2e179c019867107fe3cfc366883913621bc426d838908e21e460748f0a8e2f014c03f8ac48b2313bc4d08fc90712043c2c842ff85fe179a291c6c70a461c9a17fc8ef0ae224e43238d2b11fa12b41ef86711e7e23dc79a80b70aea17640bb879105fd179e364872704523a7a291c229087a14e44ab8e69006d01fe03f889a830f3b7c723407f80a6061c10785cb00fe3cfc3668ba9107226c45368fbb072a136c4e384cf09aa1ad435e87631c1a19e40188fcc87b71d3c66b407f80a60f6c0c3820f0b92172c3e7871b0e2e1b343398707095a20e441f883713c226c449c8a0d126a01fc47588a511aa231c7d78c490846375427384db004636ec3fc803701fe2fa40cc807117ba06866a2852280ff19cc32385711a56295c2d581710692063401b8be904de066403f81a1001a16140ab85e703861b645f54935887a263c41ac083006d1f3e02986c900a6061c3b1ce490e55101e3048cd687b7083c2e484ef1342125c1ed810f0ec50f6e27784fa830f083c2e581830b92014c25683df07b62ea479f883514ce101c32386cd107220fc4f088151272061c47e88ef11ee3cd44918953016e2aec6c282ff027a05dc3c8c7910f9d061e10785cb07b6014c20383ff0e2e1c6c01a8033030e2a147868f0b0d721af401281d31ca1101e029820f0b9210541ed8f3f175224d40c38a7b06ff1054019840708e23c2c1bf80e90ac924d647e88ef11ee1b343248839107e205449c8d85154a0e5449a4a859e7e2ea40c384cf14f70e54366883914db26c440a86f3161a17643248cd71151061e26d818694cf10f4363835f16b120d610783db0c7600e42e480330b2119163638e4a8b2310dc27789a1092e164422f43db80a60ebc338820f0066299c1ed88350c890f6e01383db1e15299e10783af00a619c42f588358d72245426d86cd107226c444d8835112d2996575800c9493043c01b4a3f821e1642500ca091129265e51f8ce9023216424b4c57d1e96257e2f68d4d0b4d251e277869290671b2417482e702d200da40bc817116d12ee25f84ba90371b2475b4817918e30bc46a47f191862b2c458420f841e014c29485e98d9217a20c3c74f030d) (ReplayFast.packedGroup 6 0x75e0b58737070e05ac39b84f315021bf4588863301e603b42b48417061d05ae0b586c30416001424786e9087a11f412e808103ad05ae0b5889a84a317a4394416b91120944002820b0dd6223c362816b09f615f460f8897111a2274432864f08462b3c71d8a1510b617d4307861109b613a43ed85a10b461d746dd8315001a114409a814700b61d042f883570af20e5418046eb8d8a129c66244fb912e22746b488950bf238ea128c733000a1b04372816b050a03743918251085319c472442518c8e13ec44b41a38ad2094426a416b8416001433f873d0ff2068c2148b050e52223c3758f23115e227c453886710ee05ac1a980110aee284c5398ac11266203c28f89db0f8e0b541b946eb8dd62232394c57d0c3616842d18f4518411bae211888b113a2254719835305a615dc4ed893283471cf4251841d0dc61bac2b585630d66068c09886d912b618bc0fa86a88d3b0c5c5df45e98afa186c2d085a31e8a059c0b18e5c89033d1411dd0011a9a17c2105c89b047617a410586c3091e1202105c69d04761ca4399820a8e5308ec10586c5095a1ca4391469d894608ec3a185e98e662212240c0050dc510b636087330dc508ee39e800504761b0c57d423b9112224c362873d000a1b8c447869d050a128c15b8287111a12b421187f904762194445889d10ea174c1a982d3142634c42f484810f861f0455f84e909ce272421647f98e7a20cc06e41a38e7a10742b5856301ea1b6409980330062068c3c4c6a90d4e188433e4743800a2ec234ec0051a45120621185711376285458c884f0cc6199428f87db0ece1db4226824d049e33c21c4c88d1126223c521888a852f2704449404b9542012a0a5ca9110e9012e0048445052e1362002c04b000a052c39c84f3150213b437e8623136e0c2e07680f3061e13541f985688297012c002830b029619fc02580050b9a1ce42798a81071231c437e414b809600140a5830b8b8e0a1439c84f30e860c2a0a5c04b0296170444b414b800a012c2e68737090213cc0a586fc8617180c185895c870717dc4b543438bee2a446468960807f2ac45b440058686012c1c180050b7a226c36087330e46191c44b803f09f5179e595869c89f7222443a8ec5112900fe399803e87e31c8c33885e6807f1b045ce87231c220ba42eb4005800a012c1c185bb0e85001602583830f1214ec44d834300960e0c2dd85bd111a225c4478423111222745f8887511160adc5e782d31c7628541a9885b10b2276c308860f09d2284452387670f3e1d842378c470af20a4c01f80048707012c1f887f909de1a6c1c18cbd1342043c27d47f987e2012c21b84ef0a7613ec6218c1487e322b402586c1068612b41f887330e461ca42e3889b0c8e1ea6449889711120adc304857119ae2c8c4278801148e27342d6818510e91ca632387f91126191c39488970c12251c3d447298e52232a1f8c04b0d8210f41f8898f092602040418ad506be0d747058037001a1b741738c1287e310f402586c107e1251e3048cd7109e200470e492d925a0bb43ea88d11c6e2302496c8ff119622ec5f98e368c0316e41768fed11763c6471b420b9e72225c30088c7116e23c446a8423041522b61a18885912e226c442889c85230a4447840e591fa23bc45f88dd10f20392442c2ed112521e647e864f1209218e475864f11e11fe647e88ef119e22fc07288dc8fdb200470f88928fab2fcc32488f88f9f18ec36dc0390a7710dc277849908b914e63278e3a87e30fc436d8b9d0a761dac29c8e151299039621183211596389c404860d0c160392148c8d111820c847a0420b86a62b24563851f0c9e22947d082b71c762b3c50a89db0c22183c42d885909d2291c3cf875d0b62082c14847a9914638a444f47298c12228478987f08c03182417688d10c022302384cc670de11a763ea88788c033d7457445d78ce200da1a1c04b0bae252c44e889b00960d0c02585b51126012c2e085d70e8622242e0888b111a223c39e85d30b860d4c2118a130c06219430088748c07129c5d1460188460c842b88d310f861f044f0899912ca2834534858d151e2b2c55f8a4b09d21bbc38489c88bd30d4c50982d3056e15c4404880f13c226c43d3876f14d237544ed8a4b0cca27222ebc5d70e7a012a2ebc04b0bae10dc27784990ac6117434a80388baf012c2da85d70b8212b43a1823b97521ea411d88dd120a23dc45f88ef08460d4c60c8321141616ac3008603101203964cc80e5151d08ee11d88b91182227c3e788b684771ea45d4823b11e223542f48d8d1f42108c1a9880913b61e9a11dc7a9047623e446b8ecd1c661a7211dc5ff0476237c45187291c7508ee1908b6f0ffa25941a98a7304751ea646788a11192231c46885e10f511f3e32c87a98bfe38ea3b1c3211dfd0d0e21b84ef134212641a18a3f08c1039607284508e871b0c24783f1887a278c23c8c0d07e11ca65d788de8d3b2ea450388091272278442e870d1f7e0c845b846599172196446045e9974e23c22f0c8c90cb223422ebc04b0e6217a22e4c43709f2257229dc6c70a7513b631b89b881fb03f439440e581ca13b229dc72316921fe470644c789de133a1f8c4cf1cca1362107c24d10c5012e025889881bf08c43298aae8097083c029804b01be077a17fc63902ca169a14bc3ff076909964db87030b4e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x149c2958547006e0b742768989097e2b8c02b44ed88ee252a25fc2530d8a2b9c4c4857f01a613b46c8433f81ca1cf43628a990c0616d46bd859b097e00d420b8ec707fe068c27884f50db218bc35481f515fa256c183833e897f03946bd859b0e7a180c74b84138d8a2bac4c480851295039610780e50a4e104c25f86d904a6253c64c49278afa071465885f08c03129c66185cd0dc5104e0728511082618023f6cea11129104e12986c501ca149c3b3894f08262bb42c28f968c03155468f44ed876a326455d44cd8e7213b4380441381ca149c1298ae7183e1d9c2648ac0861f2b1c49385a085233bc42ec40e58d8a12b427e830f0e22039457287ed0cea3cfc1488601088611140068937088a211c26684c30825211e12982af038e05343fb8de71381104e2218365088a1ae45f9825309aa032c5818a450812104c01581c1054e0ac40fd8847024a213c4288171148e209c34185208c031fb427e830f0522180449bc2cd126d180657387ed061e022427e829104a612b438880e50c0200340aa8151055e09dc57489c08c032fcc79f8311099e136c378884f148e18046c647ed84a612b427e830f0e2203943b38a650d72111400681cd161a0b344a783af156e17cc2fa86470fda237c4608e2911e11fb638687ed10b52c36222800d0c3229e406584cd146e2ada532c2530ece2aac00680d315d61364260c3af129d0c3e18786d909e2094c26086b9088611142618f710382059415684331865130653282cd09fa13045588ae70ade15fc00680d309b20e5426582a511be230447f88f9120a3e2c5bb8ef116d1299618786d915d61c7c4c4430f89820c3c166889d126f2fcc265870c861f2994260867515ca110c1b286bd126e0c3c06584cd1ee22c0c522841300560cfc0e08165054e07fc6bf4b038d7a3f043d68ae9850e34e2187c6bd126e13541578f65038e051c0a680370fee0c3c4e083f3010a027465e4a65926e2626558898915cd13062be8ae909ea1b6465884c11f263f1c55883b114c92ba649b8dbb15d22c0c06584cd19622ada581cdbb126e13541d78ac095e7346417a4ac1929e2b02574cdbb126e2ac40064ae589fa166a563c5a503fa1682562c06901a22bac560c619001901a6018803300d128c61448b668b370344018825305be1fdc1578c9915d60aa403c86d91462166c27f8abb804e0b2a27ec73909e62a0427e82c31d220f544a185690ac63d9c253813294273cfc50988ea95730b84393405784b6034c01b8057027203dc6cf423f847e05f40d64ab18b02380209cc13905590876354869f043a090a557c5ff11292aae12c8c1a95430d245424a9d8b9a1ba254dc28516492a661428b26952f136471284d293a3274424149f3948e27ca543c25305ba386a542cf7314e529f638183dd1d210a5e14b889694f70b7c01b4a69839a1d6c6c085ed13820ebc114867a94cf07f40b74a3f887a11e460684ce946f07fc1654a2b80fa28aa516c9e704e514de24a86c3087a2f0403e8de50a6e36b423f4a1390fa23bc75988e891fb2c8454841d583aa23f2507c3530846283a320c027004a19024edc5a70072168a4e7cc9903a127361428b6693831b14129826e85b70d5c16d48d585ca1c9a276c4ed1d21234654b8c1e89fb13f437e42e385c6096c0698cf680d30ec403442e38ce6072c1718583076217ca3fbc6c504a609c470b82768fcb1c3c38582cd0c8e2bc23b3c5831b8d166e1d8859a8b7316e446a4711a00a2342107c20f1111094625187f6841f05ac29485270a5614444468037113a080c169820f0d5a15c42bb857b00fe22544ed82511136225c5f882b7163238b4388861109ce13a442c875d0f3e1e6461d420f82d614a444e852b0a4e00dc101888f0a221d9c44684230426216c5088c2f111612a410788648ecf05ac294889d05a622342958527006e144444987e5113613cc39c86fd150217d458881ff005603cc3b387151c5221744458827139e225c4e0814a8ecf22747198ddd17e1083e508876708d6370c10747e59c5a0bb42fa88970426273442d87e51115282e2be8c2693f70a0c76a49db89e61ce431186fc84a3276c4fd8a130b6a094476688d7141622e2509cfa111aa22dc505c70f12de30ba4fdc8f111f216d412849db8c3627324e7c4a31941273639e85c1083a28b24e0c6c51381272632488c89383171c58147318e622c12414c4a5083a20a2419c6c910661c9a15dcc4905751e1e39c8786929b160c4a649b9884a3ad23eac67f0fa9269e7748a368d03079434049a58d762cd24cbc0d31349061e36481869323009454c498f8d9239ca4b5c51d1b151e1e24c878686b30d64509495f886a3de24acc1211cb5253635c8fbc9297110c7b4494784b23902456c5771ddd229e1708e6285c719cc1714877890a3fc2433c6c91dbd1fe629a8ea48f8310d472547438a5e3b6a2f4c6cb177513ee36189a6892716145c042ff8b020bfa045c5290115058627c816087730ee44fd447788ee35b2219c1ff086512063118bee87e3194c68485ac86031b241f841d785aa33d20b5c00502d6075c180873909e62a0437e895d1622245c35a80ed01e61b8c26a856909460ebc20f43878afa188c2d084810b450c060b5873906010c3e35c844312b10c2e362849308fa273c23c430182d6082e2798a810dfa07fc588830b0589) (ReplayFast.packedGroup 6 0x126c22f430b86920dbc4e841658b0205942d14241936e00ac38181fb0b4506be12081af03fa1a8a177cb1b18dd0b26654870084d31cbc2e4425f8bee342a06ec73301b909462be8e5881bb094406e86c10f5e0ba429485d70e450946128853d0d8210dc39183ff098d096e6ae803884a310dc277853b0a523dda0b0cca702c1092621b84f90e02329c6b042478b7625ca105c739041508f64a18d90845700c4006825b0433273c15740898112232a10bc1c50c4217b2107cbe311e108061bb856482d7009c5b1415183820ab209cc139132d039601a803308860b2426740898c96232202bc3391d21012e025852902d60b8406e404b809614940b580570a4a10f434c89d9181a136439e848f1bca14dc6d6839d082e15aa03bcb510bdd015e025852502d613f4361843d091e11f434c805700ee0d7c1ae80e50cea022400682590d7e05540a88ef5006e0b7412c822b054e0abc0fb8e7e81cb10f45324077809614940b584fd00ae1c4421e86990692123c3618a3f09b6080479f820f059a039403b8216841f012c292816b09fa10f434c834900ae1b0c2478a3f0402094c79f8c0d09b2034c36c82ef041e0a9c1588a13125a226a10bc92d11e103964828c1901c9083e3618de5050a109c186800c8403012c292816b087a1b0c53240e5917e38dc4774057887a14943618ab1061610f42928699181a136406982468097083c02584a300ae1cf42e08bb08137044c2b54077854a2d8442c405780ae0b3402584a305be0b740d180e50402085c01b852700ee0b7c16e803704a61b14166876714ca0ebc04d86b9088a3d9412f8ab7039a299c0ab42178096039410084a30346005c02b82dd05be1b1416685bb04a2097c10b8219113a005c15288591362393437884db006e149c20a83910aca0fec1ce84d48433241447b8037082a2a841c8421784a615f45028767183e01ac2be8037001a0ebc0e681570b3e3602072c04b0946068c02b82dd05be0b342548603050e1ce401b8527013601de44e8f3f17e601da04dc6c514ca0ebc35c8f6512aa29a432385f5113a01de386885d104e052c44b405780ae012c25186c50346026c01880770402085c44e8bf301ca234404240e5842e3cfc018803504a61b144a5827715ce05c410f80e4842f00c401a82530d8a072c3b382af01a62c0c555800c8403128c39c84f30e020b0c7488419022901de12986c50c060a1c39c826f04e2304c0b8821f00ee00347b282a70ece2b9c1588f3f1e5e2fcc072c9a51135026e25181a304a61b1404d80e5042e00dc293841515d602143fb827701960e740c0814f059615940a8871f15cd039636b84fc8137128c0d182530d8a180c37582870e7209bc1388217030200dc0a78077108e0544293841505622b9c06584c3146e15943ad803901363cfc5098f2f071a2fcc1a4889b0de627cc42740578096128c2dd80e50402005c5d88057006a00c46c485530825015e072804b00ae085c10c8f7515d5086602b82170d8a128c4c480850fee252c1ce84c3099210542b242178a56166a100c04b0946068e3628a9a81cb12a4025405789e61332025c20f0096039439e8057044608a4113832a80af012c16e8056831b2cdc38740578402012c01a836701ca015c39e81a3081215345d8818d00ae2ea4288804b006200d42a380e50e7a1b14129860309da022442b827702e21fb446f88c1110e27fc43941bf8d6e1acc0e5863c83470804025803506ce03946bd80570e7a085c0c68031006a35ec39e86c504a6180c276808910ae09dc10f8219054e0abc0d186a4831b072c0df833f04d20df4069818c842f1a9c34f8217047a0cfc6578643146e0f3c1ec82a706f21aec35e825904910cfe30f8b51068e032c779818c86571b14129860304ee090e69c82ae8403012c16e8201009600d41b380e500ae2bac1218f55031a03946bd805715d6012c01880350e7a1b141298603113602144a5827715ce05c410f817f0b0e0c4415384cf0562136c44e832b0dea213c523833f1b1a17843f8433f9002291c3b18d8c865722cc32c88b9116e25dc1958808848700c439e833f0db206f411e86a508662a8a100c04b040203920c6caf1031a0032100c0311af61cf436282530c060b74575808504ee087c10c82a7055e1a840d1c0cb146d012e0728d7b00ae151c36b85ff04861a2c348868f0c8e19f4166873d0d8a094c301859b113600dc1ff86690346136c27884f50db2012c09980850ad61b841398d11028a053410082b1155a2272121c0e500ae151c36b85ff1af61cf412986030b3600dc20b87290d4a090c0fb802503da0d92394c4171af6166c39e860304a624dc6578949146e0d9609982ad197a1314261894515ce0c341b2467d81ca151c36b85ff0e7a2bac394868f0cfa0cfc36c871f0d8a094c3018ae7010a09dc0a881808e5303942a386d70e510cfe19f84a70ac525265a58949001600dc1b28944926f26445a847299af62bac39e86c504a6180c2cd8729006e021420b8277067e1a940c08433029d17fe0728d7b00ae151c49b889b0e7a166c01b84171d8e19a41ff81a309b6224c44a85ff071124de072873d0c051ca612181ed03ee0a9a33ec033158a19f22a3c0e50e7a2c1225fc6b51976134a19fc569073a04cc26980f31685015e07285b51af61cf4362860315321b8c3728729067e)) (q (ReplayFast.packedGroup 6 0x223a037c0371c862b5c097839d022201bc4a6859115a5173e39c868f0ab21b8a188c5ef12521a9418884170765172639c8ddd1626187437f81f109e6199c3608cc91a8e17b42f785070b060eca2cfc9c91195166e1ec845c8b231b0c21f847c8ab7117423083d90ced153627c804a8a8f00441b9453f93f2198c1f685b08a7b188c2be8c228a6f1d5452f437d86fa0b42294c41d0b8a0e421bec92b06f913fe2818ddc89fb05a43fd44fb9a96140c0ff8d4689db140c23044cd892e140c5fd44c9804a071473544c78d92061e39187250a66061a182c6c9153507ae24d8bf681c7005c1c940a38ac615ac030c0f5026500f6744846080771b144e64023886603ec2c185a707ae0c14051802a800326c44cc84251a021bc422681eb01c60f1c3a480230eea1ee440e803b00c2000401e8ccc80772664212844d078e1e94190861700c200f401d87a70baa26e2261c3eb073d12fe28a842b15910ad624c8c6a85670ad41594299970a00e413ac2750532230a200c8bf064223ba13ac2991189041639e8afa80eb1b0c1438bc300ea01f40828255080209d4516448b9932386415444718a060b2222fc8a913ea22920a8c25902a1104e24484350d8632144ee4045886a1b0c2318ed7008a00244ee8e8708fd0fc63058de2879b1ce4301437d8e0218ac58942fd80fa3ca2172c34d06a2244a0f0c2fd06b506164b086850aea07840c2840a85c714b475c42d18dfe1bf41608b12845f0bcc17a822f10d50aee01589b7163d014e01c80528533109421188d283a71bf41ea856c83430fe4202856a82d316ec24e8e70820b122c48340e58892012a045c4fb1c161a6201cc0390096022a05ec4131195022e44c808b017a14a418040bd811602f426480e50d9a20e44d88cd7137617d426d87170d722452072c08b017a22241d786710a5225547b2894109b20a647cf40bd8e6a225c04580bd0a520d9c41a80e4817b14a40458367020a1b2444484c902d202f412586ad0d5e09340d08279006e219c174864714a609ba0d0c2b70ba61b3c41c883f106e210c4d8879f127228343ab8cd7189204646ea888f07e225c43b087650eba25ec3ce876905a21a0205ec1690ba61c1c256888f056e1b3441c8837136228346ea89b11892108c05e82ba82d300e444641058a520b8c1be40e58d8e14a44f18985091a156c6dd8362817b1fcc3cc877f0f3e1e9c2bc857b0e8206ec0828bf9017a0682045c89905ca14a407281d301161b243918169079a136c2f243cd87f20ffc019852908e21e442b441d381ca074c22f803685cb03942948244853718143038760848b1b2455c40e5912a1cd444b808b0986039444a41198c1e339a072c735112e022c08c80e504f20b846fe874f0a522bac55e8b4109b60ac40a7824481cb022c2fc81190a521b444258839056226c440a8abd09b6039472a829b0c8e1c6c6d9429b8a52206a0efcc7515dd046639a81d30a5219e401b82e501a20464395408b8992022c44d4119897e1ad41e6408b8232131c0e985290116077c6648036811713cc045829b0e5a19e214dc529098e1c9c279808b07fe11c414d8a80823314a4263872709e6046479e894309fd1326397889a83a714a40e986c905ce1c9a263c6b50a5213cc4ae41d38e5e1cd40e988991136225c44a84c38bf224d20e9c52903a6089c111872f0e6a0c7c6fe82b104f2226436888391362033a25eccb719ad117e364853f1355112e33783648827179c467438581a22a5a15dcc4910de0aea1bec6c905c2346c562803683df07bc0e84379846a17f434243778d0a1a0c66d875e86df256c0b3802a86cf19cc0e942b385661d1a1b2c6c915fd0bbe38082ef0df9026646188cb16d222c201cc099007214a439a844a868f0324604433f82f609da195c1d1063d0a4636482e702fe095413b423f8506005411f40398a5202644d084970072011c6354039807214a42778dbb001a10dc1488038861b00546c442918d923072134c5bf1d4505961738ed88073026421b84ef0a52125c4d08c4f04d2133c31d816515ee00e4019841507f615941c880e90266029c63541658d360262087c41507f61594053838c81fb3b9c08c872a81bb23dc2b988ee819f225444b8b41113502662948099086e13bc4d089151b76133c1d580cf0cce1cd419587230d660374186861b0b21037610b85ce819f037404c852909de36ec4d0843701fa001408789c7019e189c0b2800c821f026421b84ef122a3e9421b852909de133c4d080dd013224541d58dbb0afa164465880c91e62003207ec529013213bc21b891513420b8c25e40dd8a5210dc04c84ef122a133c1d5841f134203740878565093636ec7a480fc81bb14a421b84ef01ba0a4404c40dd813213bc21b891501b90cae6dd84cf09a60eac0638b511fa10c3621b82919b763d2434940fd886e30fa06ec2e3006d0266294843709de133c60680990d8e21da04cc4370a5213bc267839504d2037404c88bd11ea240446d80fd11f61cd441940fd8aee19242fc829116d1026604c84370a5213bc26789a106561cd4186841715ee03f43378a49070a159a195c52904d2026421b84ef099e0e5444a8f530aee1b3441c8e4d14d90c3639a89a109de33642b4849b0739026621b80dd0a5213bc4d084cf01a21b24129881b05c20ffc7f58e0904de3f3413b828b0132) (ReplayFast.packedGroup 6 0x14c42968179020a16441354179826614b4298803708ee1a2c35e86c303ee05e454541f7826614b429884770a220d2c21a843d088210fc0fb806f113a1eb44a7888d113622242258b1883ef04cc2968531091e17340fb834b08ee10d421e8441087e09ae135894f0f5904d644a88970706224a030c1a107f20182089c409022639ba099c48f069604cc39e8739026a00ec442413590ca0d2c09a889a8127024c27089310ef104d621e868b026a10d444b8891111a222c44e887517e2137c11b834f0c3e1f5c3ed898d109e321c1e7c70d023229421a7c611057a32fa135c89b111a112c5e98849131a2274444826197e22b3a0b7c86504f621d2099c48f087e1b0c3738285079e098423d808307a61024037834b086a123c36186e7050a1b8c21f83cf08f6020c13083d3081216d444e8037087a1a2c35e86b9026600940b78b831b6e0d3c44688891136112c7178a14826704cc135856b0836143a204ce6f0e0a04ca1e9c48f069610d421e86bd0d720f4c2b185670812105c1f983f9073a341438082a91136104c228c88d0897137c44843d3891e1b0c371834b086a10f435e86b9089604cc2b5841707a617340fb850e8897136c28480f501de03ec2b581a10552102420b83f30827226c5e98851104e104c2f585f5112e1c24577864f110d104e44d88970faa393438443cf86c60fd401980a286970d2c399848f0a5e1dac724840304c31b0c130847a869f1a2c0e483ce8697110421f82e50a86150423b87ac85cb1ccc5ce425d8ce23e9210ec8970e22224a0fbc1f70c6e18e44db806f0e722c4c38080f31d9e159a0fbc6b9086a10fc39c8d210dfe141c58981fb1865066e0c7819b0e7214f20cdc6c3091210d45028045066a255c209418f8d8616f42c8415d9b622322050c78700df35ec39b80a1173e1b1403781f70b82066c4468489086a1b9c12e8044814301bc44680a111221cdc362820b033608740ae888f0e6e227428a85031bba2ea47198ac283130d4c5708a4a80df01bc36081f70e6e112c0c48d15127a3a7a0c4c06f0e6e112c350415d83ee1704445406f83ee1704445819b1126028444881f70b8621d439b8189173e227436288650e6e087413d818f02ba056c2b884691af6123c44486e705a601bc1a7889506962984228880f10be1ac455f85ab0e2a093c28d82e488a309ec00883210fbe1df43e38451012633e46a1434b84f600443fe8805131a25943ef877d0e2a2afc04985190a3631520c7c0110ae20c8433f8981031e200c3fe880502e6136c26e87c71af20dd467c888909561f420c4c0a1112222740fb821d0b86066c44785151126292c3f389390f8a1f8c4f08353064215c44f8837112c6062443a421d8142087436286770912108439b819b03ee17045d0804506961b9c12ec41304ba28f435f8b111b1d19de05085c9911e10ac448434f80de38ba050c7370142012a0e7ca3d0a06073c276434b8e6e19dc51e421d9122109444641f78e6e1b1469a86c503ee1cdc44e820b999217242258e9e83ef1cdc36286e3091e1cdc36286e5050e1c6c39b821d03ee18740cd86a91af217d444a87171126222c13a820b112220c4446420b8ae6223c446888910ca082c190824d049e16343fe898d141a1c546e1834f0696198633089128e371cdc10e8d7905a6222238bc04b0d531cdc362897c8b9334f43508d248ab31c940908722873303bc6b282a902a6074210ec1f70c3a066c31a8a3483ef1b1439b86fd0dfe03ec3718507005607dc2ac86a883371cdc2da862d0732172435986e50dfa1bfc07d81f700560f5c1e98afd033608722e4c62d0b6a1cdc2e443998c5a16d439b86a9073218b42da87370d521acc37185590df90e6651d8a1a868717dc548882513aa372444c834311221c6c18a8c9286871c5c16a82d70bee2a44411881512a636141cc89110f360d0c0ae815b03711c6e29d804a8e2f17dc5488f3310411c464458c6111190ee61f581b90f3a1f34017851b07711c16737802701ea38fa370c57b0f4e04fc2d746d7917622e47908c588c53140c382420b8a22145410588908a7b14f431446af891e2cba353cb131a8d1a9637f87010c722c4a350c5330d4118a62be862312ea1bf407d802b03f6008c619453d8c521bf44a183d70a791a8629a80368d3f126439e8bb084a31274128469b9cae3052199c65106661a0a349c6b90d2317b41ff85f0879f1ae421f843d0bda17cc1e783b28d17110421f800c8d030b7467e467d80ce03ec23046779d221cdc2858d788cd700cc7a846698e7218362518bb0830b18340c24659917622fc17688b68c872864154463b97e2355a315c6c51531188624c85ff08c22fdc7f0461f884a113c2268dd100be016c68146178886268a189c1cd0625065e0cb88aa8c1f10ec21c800d0d72182e19d82688bff397c76045fd89be234a063c0c709ad17be46684df11c9179e24284788bcb244451187468bc3125c5fd45d7894a0054294406180c2158a2eac49b09d9017627b805c8b9f00dc2998e1285a30b444db850905861c022e4c6fd0b420f5c50d4591891e343a188c7010a122d3a037c7391bba18742838509162613cc37f81f703e20c4403786c50b9d01be2e4889d0e72377427988910a06223430e85070a121bfc58981f703e20c44334866b09b61e2437085b50b82224c445806f125e))) (q (q (ReplayFast.packedGroup 6 0x1ccc0f18681091e126425184a70d82026472288890e0e0a6401c80bd1136037c4d882b70daa042c471886d057223ca085c7851682238206fc6a911c621b445d88f30a0e220204cc3df11121c1c14c80390c562ea43988f3f02161f8c40480df1e56205c04c8a4b1175026604c8cd7109e2124400858d064222d445c84df0c922902085cf3f175222244f08e2b119e10047b040df9e7e1f8c4048f2b056e2ea438382990072042c45d88b1116a22dc45c80df0a2e137c55286491d16388c3b68357036e3b92085c29917520d4c237810b0d362b2c2cf82110d62371234dc8e916d223aa340c2e10191026604c88c88193123c25387330d82032434d87250d022e7477382438d4214cc11182428dab22e45a088ba8487094c121898e8d53224444a8a75111a219444582b91011187e26f861e8d371a6c064848f0932128c3998b9d0a2219fc3838299112a15dc6b5469b8d36225a15cc4df133226c4416824d0c3e0ae430386f68d37032444a806f11121a6c383848f09320a6425184a700721aa4448889b111a219444584df176a141c4cc89b1105a1bdc12686070c3d1ac62e784df14851aa639888748d031ccc3e586808d37123c44746818d422e7233cca9110aa355a283c0111012141a039c42b0a2e01cc23646778a5a1f0232bc6cb0a62361a108c5af042216aa322c2d715e518e65f289fd120d106e013841b07ae0452244c489050e0112310c0630165185e39a8b070d421c8a308cadf0da9000626f80008bc7147c6eb45cf955e224a2a8c551022e001a2a8cf17022e035a2a6c9f90cc633ea27fc73b09fd124624889068a87198c4c1453d8a3637a229cc60f1cb1144e08e80848a1b14744e1450b8e7a1b1469a4507915a141a0f1c6c503c5091e2da896682d305a4123450786a610ac3e187e308de144c039837289bb1b04399860089832fa450244ab8b8a2c02105c72f04150c16251830483931b240e444a982ce2c4a105c6c90415017e274805f1055128636888391362139c52d899e892b288c7bd444f85ae2c5a225c65714e1110e336803680032664000844e83931cbc0e487af0d421c9a21dc4871cb1107e20f83f50a5a2b421f9c49117c90f6e1b6844c845f09ec117418580420612026c0390099024e02f8092866715c419940fd823603f21dfc255145508ae006822a868f10d4322431d8072229a12bc2530d01036621c8bf6819b10e406c400d819a0032040c0810019018e031800c80930124006405580aa0032027c04f0019036621d800c808f011c006405180a20032004c00901b1035e00480d6800f001c06b4085800e021205ec8a10b3e02f2128c72f00c233720eac42509ba0c7450e41398c1e1782078c6231135034e0338505143d031672a8a0480eb126401d40659962110c282806518720942032c61b0c461894658834708860f6c02e85f50afa03140328879077e21540ea40658afa186c3128cb100ba0d1c22180c507b6189c2fa8075086a034c12b806480eb223c09c85151121019600384990a0a1b1421a8c5d089601d47548ebf01e20fd403242578afa186c3128cb100ba0d1c22180c507b617d42888139976a2cdc07cc70b16f632d2062c4990a0a1b141298ae7161610d421d800d092a03142b2841f07e60fe44aa40c5839a094c07c80ed018a0a9c2a28ecb04ad03e630c80f90271125607980e90625112e21a8489108a166437444438c46226c1ed805d0c3617d444b889117e221d444688fd1b2d0f6e1a3889c8783031430c4251895216ec24e833b002e01ac12843478d821ccc0f1c0c903931ebc17485ce81a7141431040c98e661b045ce87250ce61a82032c5650dbe15a202ec6270db2078c3118cb101a601740e4800d019201944d08c6b0aa20b1c1a341c984aa32c431386d903c610dc5be81c9078200dc2be844508950f0636c869a8393178c06381c883c7186c44b84430072188c06985f5092a188c30d80d3196217d40f18039115e0f6c48241e38e9e078c3668837131a0efa0f1c64f01b617d437983c111421b3408c883f106e2a9c413898d0d061a140f1870c878317d4378864f189212841e08d0a8943193c06d85f50e8e1b3441f8837104e26343418c650e16322438644959202240c29c88aa8897110c31180d30bea226c1bf8898888b058c7fc405d886e0ec419a805c8887189c36c8443000e111424a44438c4e1b64225800d08861256310804a8897112c21b804a88971b1449f40d381a632c406586270db214ac293803708960ec472a8680889704e47b284d68743136c55441398c323b2c4aa40f987fa253a069ccb10196034c30c831301f6130426a40d39962032c30b8e550c4e3ea4069800d086603e4222813881a73ea47b283af09b203bc069802b07420032220c42313890b8e24682e2887f144438c44138c6e0cf428583dc87a7159c2b68533083d0e0e6fe82e10e662e745aa85350a6638221a5ca4f02ad0bf614482c112562ee2144c7010a1a2d3a12bc3fd12a9092653f8a730a220d2475441618096058439c8792847b03dc12b41618e72153402581610e021284748823d0491013612982e1048a1c942028ee70cf2263c111831f055e0b0c02680d684d71ce416841f782f209ac00d81f684d71a2c35e86c3051228aa0fbc495086a110414382fc82f30d2c21a843d088210fc361813308ee) (ReplayFast.packedGroup 6 0xb9413d889485cb128c3628d0f0b8e1ce43738061113a04cc172427b8d8a128c68785bb00c2227403781358c96174c09a889305a60d0a0ebc53d03ae24420c8c17b0cd104865f289070a220d2456e40918242279a047c27b0ef61e5404780910322016c0938bbe885305140c0419f920223d447d85770c92067a208c0ed0aa10fd612b803686971af435c8acb06a6191c4f885ed02e20d2a1bec33b06fa277a1f4c6b908c10eee272874683eb1d943d141ad8eee1db20d5c01505060eec0158e07065a06ac0bd873f0c4106ae0d581f503590eee19b841107250ed66ea8494871f182411b8d0c870b0afc3a343478e7a074c2dd849d067601ac1c9855d1af90b9e3f586aa80cb15f403282e6858f3c9c78e4189977e0622124c8251042291c4c6824884cf10a41a3425584aa144a035c33b071e0e4c1fa8dab00d63962088c679111d01b608882c701e60b2c003812504ce01b21a3cb6b05d50b662df8c390ab226dc2cf426d8a820d1a115c05d0859084e37c8d1d122d08162338463162a0bfc06640ab8156005a0ffc57d0476169a0eec5b717f9062e109889c81cf16142f840ad815a15dc32782d90e16216c42c8a47102a16ac1f48522815b27a4546891d015a36bc086876d12f6244432785231b62039c4278851148e27544138a6b0d9e1a1409e818b02ed039e37986f101ce07741dd8746815b15dc32780ad10ba3164631820d0cce20f2056c64f104e24e4342820514d501a611580ad086e01a41d88583182a13dc0e28f9303fe332a115c0ad0016034408fc03104a60b7c10c40c78b9e1bc2056c0d1015a116472a82df193102b60568e55086e048408f84bb018e3052056c4371caa00cc1c28121097630541da802701a20abc115814d086e0344775845d08ca047c0908dfb015a09b2337c90114ba23b2063c0d1055232641d58619018e00aa062cab1018a08aa334c1cd0ea1181630386050eb9199e7ca88228cbf223c4488c831115166e35a8e5f0b3600aa289c2730a2609ba326c64d08b9195672f8c5c8c9b106c1a046379c9209ba306c55108fd180647184df1195170e24d872f09f6140c6a5845d0cfa32a4162452d8a5a0fca1dfc6cb05060efa2cfcbfd02ce2c521bec6b90b0215fc1be455b8066078a2acc4870676183c42240998e6a185c583866d0131155e3078bfa8a9316fc738423184de08c413b453583e6156a089cbe9065a044a283c32d08b913760f88b1287df311c0b989f107de0d6a262c02b1cbe275a253c73d1a7d11be24c86c5048d114e6e98280885b15f44ed440991c6340446544018e6a0e2633384c68707170c34f432789ca26d2167cced08a508c61418d38842b094c27a86d9124e071426283af064e0aba0dac8430eae27541188d09059e19340da8214818f3d9407d80f7018e0ec47d8437d80c6118a182cabf0cca0b5440541d3860a074c025889b10ea225c44688911c9a22546cb8b2117890dc647084df11910cbe20c833907250c162be85bb00ca012c2d185a10fd60ce4197830486cb1a2c35f432784ae29ea131c43908c21174033891704c50b9e3628ae704a62c2c06681cd060a1a4c17343058bda17c41ff83b285cf05ac0f142e58a1618342dd8889112e09e432782e505a62b3c43088750eae2ef2172c2b106220b4c09a887485732e0c33d425185da21f20f1c94f054d074e2dd8668836f1ed419341a1889e25bc6e140bd89321ce4373850308e2316c05e80a0830f1b141298767086e1b145738c1d1f523e7c12b84d7196600dc4ac8aec82671ce41be41138d7a1172085c53d0ed2197c63f40c9856a304424540a38caa14644f2409b805218dc70240998d42235401b401b8d86006c04c87390c01026600d808b80c2221200dc6eb0d86123c518801b03ee180c36e807d0aae11f2030c7330c061ccc0f1808b0a5e018404c842d0b761ccc36082470266195c34c840907ea028a045c061013210b42de8875111e018404c842d0b76222c44a806101321b04123808b036e026c399809900c21b04123889b1ab2037c28881d31739026e04c86c100c2091c44b408b912e201c5b44061830e0264399842d01922e7411480610cda1a3c04d803680c31ccc04c808b030e1374089803300c1032604581870d4219bc39986c101321b9c660842c8117022c0c386471126026439986c10072068428886a10ce619bc5d486e7060a03244448891112a0a5c447810b08560bbc26d854914821ff42c683151d5638f41c642458a060bba121c0550f6106860c382e50e661b0469a81a103c6074e04c87330d823834773860304a1068617282e10e661b041828d3503c6042a045c18701321ccc360852f0dce022c0e98033082a0b8c0d0809d0145074e29787331c922e72045c7330d8214bc0fb808a836f00e413a80a111ba10ac473410b8216226a0c3c7330d82061a085cd690f51037e768855906ca00da064c7330d820b841c182450e4a2d241438535048502f674884670152074a04cc48f111e1a04247849909461ccc0f1809900de02f431582ef09b60a5c1c440bd81920b9c35087330d820264391864700de0ba401b83df03c61a044448707091e126414c84a3094e00e4446888b017a15dc44a40bd82de0d4c5038933101e204412788750f8e1dbc3cb8865112e224400883711a661a740c8409981920b9c17480370d42)) (q (ReplayFast.packedGroup 6 0x1cc0d9403b825a1b4200dc03911210016037804b111a1264362801b0e7a1b9c13c8d350dc601bc1c18061113a00ec4448bb505a6016466b8e3b031a213c7178511142202f4002865e80b300ec4448061113a01bc00d82d30d8a1cf469a888b08de0e0c24c86e704f21b8c2fa85cf0db602f4448888f06a6030200dc08b00ea12640378061113a00ec44486c500b2006c44b8875105e22542be80bf086e31ac277822b01b21afc0a48048817f018444e84690076222403788910b9214545f880bf1429006e44b887501ca223c00d816f00c22274037803b111220bc05e889480b3225c082803b111201bc03080591139041607286c5093209e454e4059856e0b4c128838f046e0bcc431805881cb0394045c08b00dd02f605e803b1112018444e806f176a21d444b823705a60bcc3d5898d04c102f601d888900de018444e848f0d8a04144ec846f0e7a0e0c4d780bd09122e7c448841b18da219403f8893176a21d44458ad1121a0b4c288870f1632203443084e30eae369411741ef828e07ba0c3cbd90371058620283f90ac903260e282a705561aec72a8f9312420c2430640698bd624241d48845005500ee1cb803b00d213bc0c34069807605841298397048e0a1c064824700760a1c1cb806905ba00dc1248c11056909262778cb2848f00ec0b083970d8a091c27e849d0dd217043e74247872e00ec12986c5086e1afc36284990a76096c37441a1804a03b419540fb81f60b2a01dc061007504460a682f9029d00ee01d806e80cb1f9438c4045886a094c5858aab010100ee1cb84990dda227444886c5008a00ec1238bf1112e21d403282371c9a225434282490221011644986ed008a0bb41cf889d0b12224444288750b92223c03f873d0a160c1428a86031116219432f8353101a1f9c0d087c50a8d0e7e2c483970932129c44242ed85da2272022c589072e1bb421a8ae7110a126439e850b0c06011420d8d8e872f0e5c44d804b111903060608d26872f1bb40374205962a08121a3c34700790bc62f885ed07fe078a104c5851be5076e0c1828b17c1030e169820905e21e043a381db01850e162438c30836f06dc488437d8b5a16c42bc835a86eb1a2c0e6869286e703b400343518646341a1a7c837131a20fc49c834e82d305a41f9434f8c9e14341a98a070b6215ec3c640138ed2004c1b94341804e126c033846704c60d02102c0cd0a0e0812099c5bf02650d360e5857d0c790d1e1318062862f094c0f182f988220aba13ac4210b8609d206fc6c901bd039e28080290d6a166c22e83cb01cd0b962b8854d0929062624f85c503110a162df857d0a710a0620882a6809b1cbc36481c9009909ee3688837138a1284492426b8be217b45b583ff1c1108ce2c0860a840b033422e8461066e3f8a0d9ca0d17ea25941a985af0eb204fc3c6828112fe151a0a9c7a7049e06ca027cdff0d8e1cac2f682a1086a17b42f5896902a6303419a804f090507de06c846108ba018c033833d0b0209020ebc9b10f4a372a0e9c49f06f90406179810105f1068e2fe88c2817f13942718d410c9e216c42c885d148e26c43cf87a5104e0b6c6238c490eba02fc3cc87c90e8212e4127896d03760e7c37783e10d05059e2db833b092e1074071839302ce005a0cdc5f50336304455486cf09b620e42f089b1019a1bcc6fd82b1062619020cdc49706760e84233418f936e019c10240e38b6e0cec24b841d1cbe155c0714189835608fc01b41799d22303c254848082d30efc345413583ca33fc3ff413382ce2ff2072c49900761b143fd81691d560d1a060c96f168d02f6277853b056a10dc0c38720816b14f46438768814308d41a7408f825e01e405a404b81ca224426f8425017a1cf4582867f0096023c05088931116219443a8321002211343ee87db0f8a213c5ea8d971a020f0c30a8375070a1f4a05ec08f0115012e04780a10dda1124030889d0c061cf444b801b0096224432c84bf0b71024e10e8894811f039444880a100c2227404985b5011e222c44784bf112d023e05080930b6a006c0fb85bd01ca224426f8061113a222c43a8865112e2fc411b808f017a2b3c2be8ae71111024e072889109be0284030889d0d8a024c24781f7020a1abc01d827910ea225c11b80bd0afa2b9c4448bd3176a0b4c42940bd912e018444e8bf3112a3eec590883c81271bac0728891012618ac39e88970142018444e826b1115024e072889109be10940508061113a05bc4458875111e219400885150342024c58c80bd00b603043eb8849151e1bc418a83170bea16842b783590311030628a898d0ee227140eb84b50f02030205ec515141d028625180a10d8a091c22481a303a5028603086ed0a162212045c6ed0115023e42d885d0fb6291c4138c470466187a037c89b04f60f3405e81350142222c030889d011e01bc099888e80df1ce4362848f0dce0a14362859100de1732047c3cd10ca2234030889d11120b4c362816111220b940cd848f02f2063c44a887500222f24542885b06920d341a8847f00e2023a172c89d04d712fc4474135913601bc44b413382c212fc44840bd80c2226c39c86c5017a09ac099827b113a01bc44b8895043a04d43fe887512ca0a14373848f1f6d06ce40987590bb2176c126839b072e06cc48f427b91361b142518d0f0b8e21d444d806f112e) (ReplayFast.packedGroup 6 0x222437a8785080e136c44685571125017600489e900b9002601f889b04fe219413c80390d92224412e82e900f21fe413886bd04a62fa44448009004a03ac75e86cd111a20e44d8878480bb191c5c8827f10ca00fc029888f113a1c343858acf1aae0b34288888911222b1401b8e81075e221402e82151b023ea202cc5c50b7e2212029c07d077e1a2c1f984911c8605f44fd8105044208a435d8be9061217ca01fc89b04fe21945c88279112a014c44880590d9601f41df868b07e614442978e43113a38cc0be89fb150e1c2c08282cd11122ed442c824b142a1e7c01f8b9680b3014c2e4888f112222542bb827f10ca2e440c180cf1c6635a432e865b007a222402c888b0d9a0d4c5d5883f106e093449c8a0d0b5e292c28b878c80a7225444d803900a603a444e40cf911e226c13f8865172222442e48111113a00f45da891b04fe2194088889d112a282444580cf00b3171411f873500b1033e3a780ce822322542bb8d570a2a216c5618a47111600542528a73069214a4074c8971c9a02b2029c895113609fc4328b9104f200e444e8e330222223c029888b12362822029c053002a20a420e84a51b120e4c29383fb08060c540d786d909aa1594074802b0672173c656889282231b2c03e83bf0d161b3441f88371272263459d8a72820b1b2c03e828304e503f62bf85810101001600281da81df00140cb4053800a014a072c005182d03760028e9a8183001444140bf800a23d205ec00511f502960028900813b001445e4085800a236a038c0050ba101be00288ec80db00142e540558b8a0c32025c5c5002a12946c4403f89620a4a01ec03305c2094c3648039007a00c401f82770522087c15382af048603b406b403f800a2264364803d006600e401a82e1062e026479f821f1bfa09e40d88d6900c100f60028899000a094c01c82e1007e01540888dfd00de0aa413c86c9017a055435f804b084206c40a381c100e2122c07d828b00f201f40528947088e00f4367806d106e206c506851108d901be129803905c200fc02a81111bfa09e436480bd02aa1afc0d8814700e2224408b894700da206c2888b8b088e03d43678e89106e28345c9406d800a00cc323866d1e7e2264030cba90d9e20e440a85db1129012e01c804b13da01bc2a8404b85c21b24213828308ee206c323827904a600e408880bd02aa06c40a381c100660ac403680fb00c2020c04e80bf00963cfc04240bf8b9e212a04ec005120223d474588ec810b1b3c425883911ee03747ca4061928e0184042406f85c21b24213828308ee206c1298039022202f40aa8147022e08c41ce80ef128e0186239816080ab08640728280807f00cc17082530d9200e413b803f02f6086404e80fd0486068406b403f800a1b2412982e104e209e413b8171006600e40c08ba9029a053c05f82af0562046c40d8647007e23d458e866e807f2ea44df403385c2094c364806104ee00cc0a7831f043e0604002806104a60b8436482770066053c18f821f16960744014802503da00fc0f781b113da09c413c889b033203f42d485a300de226401b86b90c8e1014201848301820cec36880479e8e20fa01fc25305c21b2413b818103320dbc35c857f018a00dc336881b07ee1a8a019c25305c21b2403082770066053410f829f043100ce12982e1055e03b451b800500c2027412982e10d9200cc0cc82af01da0ac4138827904ee226c01c80fd0ba202fc06b818100aa00d4113898f1036152c2f081048067027412982e1055e03b415886c900c209c413c827702e2226c01c803302ca05ec0c980fd059601bc2d480d7006e191c2028403062a01542418047026600140a488f511b623ec01f88bc82931b4441f8939058d011e01c87070532011c368883913621bd42048b4106e1011e00288f511f617bc4fb88cc8067001404e825305c20abc07682b10d920184138827904ee226c01c803301fa02fc06b8e09131e0b9c023881b0a96153c2d183e9029223d447d8f2d110504160a480f480670b841298039006600d405f8180813b1b2404c406185c2094c01c806105f20a9a030c09d05c2094c364803901ca088c30b800504a600e4170809d01ca088c030821f020a0aa41588dfd04f2206c28881bd036201c444d87070a96153c297815d0506122c0cf8477137a0a643688839106e26c450686f508da068a0aec00504f200e4045873f01b2067c0a4c6cf107226c422886f4820b027401c855101de3c5c05c825305c2039410f8dfd04f2088c030881b0a22226c44887070a9e14bc06c829901ea1b3c41c87a508a212d207ac0051131039610c81d1004a154204ec2e104a600e405e81c7013902f677a80be813b1a8440d81c104a600e417081111bfa039403c809d014a02f401b40e58d9206c404c86a11036094c01c82e1022237f413c889b1dce039418e808481cb0014323889901831b4441c8895102a26c401c88911f76137c30085f902b902fe1538373055d02f60b080fb0732001c4f640af80fa022e002828a80eb094c170834d00df1a8439540618d922be2025c00500722244480867f10e209fc39a838911ee012c20e8061098e12ac22140618e6a0ba43648cde80b300542e282830072107425286a1011e15ac2b1839301ea0f5c0c4850e809723742158577117e02bc369883f106e24e45068a090422)))) (q (q (q (ReplayFast.packedGroup 6 0x1fc44b8d69052e1b3c4bc8a83107220fc09b89e1104e02dc00e8a9102bd005e008888b112a03d4004889300fe00fc5c8827f002e1cbc1058865112e35a414b84a50e86005401c8245111a054c4c582251652097a008c895001203d41b58011101224e44f0883f049200fc13f820b10ca225c10e85c31ac63a22008c0f5005a20fc008803f0d9d0046016883f06d603d4367801101e900b61b58009112603d43a9803d001a004400488930ea600f4006820b005900f60048017005a35ec01e402d912a03d444988971ad20a5c4c38aa506da296200bc0f5009a00fa008c27f0e5e082c43287431f6d003644a80f5113600fc5da8ce4801303d400d8589001219fc2008895001a222439a820b113600fc5da8017111a00cc44586cf136a20e441f88371086138c27289b10f8a24e4506875719ae181c14d87470f6e1e843e9802d10ca013c207832900ea0044039892480eb15dc6848eec809f15dc32d8982805b1e843c18087009e081c095802d00e708e4080404f8aee006c4568743111e10ac1a98a070cb611ac28b8910806700cc069862f03a500ce0b380e30c62077200bc89b01ea222400d84df15b5003600484011af600ca004c0f1002e2224019857d002e2224078889b009e03d444b801b0d920b8412980750ce2097400486cf107220fc4d887a5104e373c006888d161603140668a79078205ac1658cb104563e4a006c2e10ba6006c21284df1a02375408c82b10eba27b453c87c90172003425a84b705f6130a00bc0f1113603d400d82b7002e36fc4464017912e03c444d82b7020e225400b836700e6223c744848513523cc4123407381e2226c00d80f5112e0adc0838895002e066c56d84e509c61b3c41c89b118921d943ce8cd70bea20fc49c879f09b60d9c146804f08d210ac039888b1b360d4c50384af0dc21ab40dd40738afa006c24b833b050a1784089807301b2169c23381ff08521a4c1b4822b02ca1064055884c802f225c078889b056e041c44a80f50272006c288852f0a66153c2a5871d0aa6223c06c8d9b06d2222c19d8285071a025c00b413986021ebc3504107913603d42e98b41007e243a078c04f112e006c39782d10d4a22240e4889501e217d44db843301b603dc0a98c5f111e10ac2bb80f51ac6041c44581391729054e2bb801b111203d444684250d9a041e41c8153106d03c60e4889500361cbc16888890d4a0ac407a8e9d0d4e351c44681fb09b603c45c8827f10ca1d0c4478dcd1ac60c5444585bf0b5103c621286cf036a267441c883f1086093412789990f4a209c49c875712462a9407881770f161d141cd8355096612dc083878c81e308dc56c824302020f8c1ed8918809f191c6b4857d009e1cbc31186a7184a25d2027c04f0a2235a407a819b0d9e20e44d880f0833703d41b3805c81e3226c0278511112e194c3288647003603c444785171222066c40d88888337335c62489bb07920eea078c8430eae226c02785111ad2225c32380f50d8e1cac166807506ce22245da805d1c1e335a027cd690afa191c00d804f01e2223c363852f0e56337444d81d71072066c446826d1c91075e07a8a77172a05a4432419b89be10940eb40f1809e35a432380f5003603c424b86cd111a20e44d886c9039201d444d8bb51a0103c60278d690c8e03d400d82590bea188c0788cb104b6223414280d31722066c1bf42598afa03d42f68073111a1b3441c89990036094418a8a8f09b6137c6a3889a84a316842d385bf0fd501ce2be833b050a207a027cd690c8e03d400d888b00e6094412c857d0bd630342f6852f009e2b547a28bcd0d150946039888b1ad203d400d85f501e2189c65886251b36223c363852f04a2223412dcd990d99094672f8655083e356a039c8970ca635a4328864701ea006c12885f501e232c436680db107220dc4d88a0d0de21bcc26f84e3057a22343a3848509362444447807310c9094644580f50036094412ccd9b111d09462be85ed0bd61b1c29784850e563d144b482a104120d92124c6d101e9091e5c5808301022b541b0803684871a141e186868313126c0cc8188830b390c0b4401d803a0612034c58300d1043e1fe810e815b17e4056423f804a249a118c4ad0a8908be256850e800f12b400340d7895a035a115c4ad076508a626b8890844f134c44842239f3e224210fc3ad1121032e065889081a30344448421589f22242108c3a7112107be295889083db149c44841eb8a4a22420f1c4f51121076e2798890839f13c444841bd89de22420d9c3af112106b61d1889083570ec444841a3875622420d0cf651121067e21e8890833310dc4484069887201a20cbc00307dd064e3258342821f12940874191893e06aa0c6c22904cd062639d81ce8303125c2624039807209d20b2c6c90c6d0586721895e82bb09640c8404d9af601320a7c4350875053612981e281a7127c06941498b0211120a3c43903d5046e2e2823e822f16041344111886a0e1206fc72f01bd04161df868b092102462f48091020903a62678890819f136444840438d9a0d4c41b8a0d189a010c33186650359017602e8b9104fe219401f8053111e226c01c86c911221004350881b0b92225c3958bb5059a03a425280ce81d32ed4444889711161b343f0883913621e7c37a840719ae12bc44985f5052a15f460540cf8e9e) (ReplayFast.packedGroup 6 0xb60168035824600ea016c03b106e263444e8029006a15f4281802d134e04a40d9814f181e188c00c80f90a22089c0768241005601c40f8818304d617b41c086470cf609e438682030da23c8408680c5959e06ec1a788a2806b00b407284cb01de0a92016c0290a0600b424d8204805b00a4281802d006a188c60782c11d220b0c19e85ff023e119201ac4cb006900b67468503039e303c38181d3019626da014c029005a066474486cd107220fc41b89e1127226340998e89019a066435c8503018a0734093834101ce24a44608acd11e100b6014849b0a06175422e8067062a310c09c802d029a245c43f8b11058a07c410d414d944a216c0b38a2e8273140c014849b08ba310c2ea8471027205341098263040d05364f480348273140c014849b08ba11c4621820d045214440f680a51d221bec19881390aaa0392052c7030a6a0532014c6cd106e2634052802903323a24099c89d01d7145407c4029913a0294447802901d61b3441b8a0d131a349c5a383531e4103ae28180eb02662c44162891703e21bf410d84651da6071a099c0f701da1194621822881d7140c1448129188603ac0ee4129805a03a42a78460824f073453c82cd1a4e23041a588f0814b00a405286cd024720dc4c680d6823f0bf428185610abe153c38182c31d22304422d8c7b04ae29f41d2803705be048a06bc89d0c76223a052c2fd0a06073c052887e80531b3441b898d005200d40d240298052047c0cc80d6823f1b3441b898d02ce227206bc50305de153c09981d280531b344218757106e263428180c500521c0c0e78035806a223a062c1991d1200d60c3889c80532c6c129850300520ac40e786fb1d220b241db83d508ca30446fd811f1c9e15a4118803507be0864166812904fe06c409381288053094c062802907b211946088dfb0c850316129802b03e60ab40a6855b1822398406b80c482cb10d436384850a5e059200dc2fd0036084c749421b9886363c2f8421583d608360cc8c4501d1039e24d85030682098c17e887f122e3a4409c80e70a2a1f9406680630ba9039e281887f1d22126c7448347039a039c5554139834604e4103cd8100c5081622e81f7067a16647494115883a04542b680f318f107fe7488e55026e327438141df9822077c07b82c11bf608120efc87f0626009410241a58a06066422e84ed18220692099c0e9182204ca052c199014a032c62181dd9da6089a0e9c199044e069476941cf8332140c748814f128632a461e8228838f304411340398072254a0e0c13b081506ee47f82d3115103be07282d301dd06d629088fe824f0bcc09382f4825321a46938872824f049c09441b191fe349c46c401d8332007423041a584522f441134151838205442ad8006803b0664016801d08b9066e1e8841e832b266c0b3418797e6355a0b3c16711ae23646de88a282cf14546938b7b1d9a34dc45440c5843e03120b2cab51c162b520afc17b04a904760bd842704e6069408e821b05d5054e2b88651130504a6094875e829f066409c8c110452089c1e58ed28273066423084650a9e0f2c07441378c7e00ac58a846101ee1c0a075c215033221fc60780eb0267310c232412b8196045c2498222822f06ac2c185ea80d70a140354111a002360401b81a103de03a2078c1b3047e360407841078bd6085c0d1802a820300542df8415094a2d5c5c48b4481e301440d080e3836603160f680e8814b032c114406b8c1e133430785e10b7e183c24b8e59018a0024052806b112e038c48281bd018a002405280e313962372071c0c50012029426d8e5f156604ca052c4db017e02f4052889d010a2cfc28a81bc80d709e4119857f0c1e125c6188fdd0d761acc06285bf00d6136c139819517fa17d451389b10de2226a062c60f090e152411981110b7e053c2bf8fdd08fa144416c833b186e136c0628bf30e1621644d88fbb1135031611981110b7e053c2bf8fdd1352227205cc33908320f741ca8211016e06c412885dd0d72160440c809710ba10fa05bc253055e03441118037022e3e1a055cad902ed00f624686cb0b7e00f4345847f01fa2cb4040409987e61b2c019848518ba195c06c84791c9e0d8c20b8564812f088c113407598be03dc2428fd9092231ea02ec6bd0d6a1a2c0e38ee1182601f402e407380520094117405d8292022a02dc5010a0a140c3658a390bcd01460e781e30055013e15486bd044d01061848c28807b16045844039841a061a006c14502c6022c006402d81d22de4114401d97a22bdc4d682268037127c4eb401780b632e2008cea702ad003612a805104e5002600481c90019002607a800d0802225c004807f1126006c44d8609002209e45c8819b0d9204e402e852f0e3a2a1c0be888f04de2224215824b097900460048893001a100444b889b0c1203d403f801b0d9e20ec5418839107e137c27184e513c226c44138939111a16343798333176a0af43ae876100220c6400b84310e82242c0208537063a223a00bc00901ea224c0068401112e226c304807f1506006c41d84df0d9e20e44f0888d0aea04ec5878ccf0692223c363852f1ae900463b087b703be0c94001840a801b03d4004889300362254008888b002e0074016889b001a173c3678aa91072136c26f89e1111a02645b784970d6a3202016c009002e082c00ec0f51126)) (q (ReplayFast.packedGroup 6 0x52a033c00b052e0a3407a801b913a223c44b88931e9a223421186cd107220fc41b8815104e26343428235112a37b46aa813b0035018e3e88062803b03d444e8897003a1b3402ec837131a193c26840298d96067c01481ab09810076038801d00da15f43118067059a0172038c01d00da019c16a82d305ae225c00586cd106e26340428387113e193c062818300e10216026864f1aae223a036c067112e2fc416b82d500da01e444586cd106e263441f8939104e20e44cc846911260c84042870b0ee615c42a1407980162232036c2d505ae1b3441f89390c9e01b444588371072266441f88271272224c4c68321010a1c2c03c81530ee501e6190842300f1021621280650e16089428c87690ebe0fc4342407992d608943b4807587e20dda036c00b1162231c56588c280cf2fc44f5406387e2018a032c4250646314a031c40d0ebe1a2202ecdd906ea1a2c02e867b041101362be862301e2076c020811103463a4201dc1eb03b6067c01482270346032c748887e803b007401d80bf11f23b3404a403b80762272020c1db0e0500ee026801d007603d402089e90dad0106005864b009e1b3441b898d0e16112c3668837131a3164086883f127211a42bb854300821dca027c9e91325013600e803b009a0274042864b11122b3c151885a809b007401d86cd106e26340778c58807706ec47f80950179007600e80f4805307ac0ed819f01d1007644a889d112e0074014800b111a00ec4454047881a2b6201dc00b0d9a20dc4c68a8d18b21444166803b00831b3441c8999106e26345468519084a3164086864b107e209c2fd893906f2112c085875d1e4e2a9441684e1027e1e341ed8ad880770b440ed819f004a1c0c07482271d220b0c14e829f1e8a03440d68211006e00642c0814900e20c3a00ec00b003900e636782370146279441f88370a36209c4c6824315b2112c48c4035815e09ba014c0f5008e1b32012c9b70df6032c027401d8d9a20e44f0809280372a3462c864b07ca043401c40198342025a008c1a30452003609580d11d01002e28180190416352c02684fb1a8e037c39781c902ca2c44015863f01ee03cc00d8a21019a002c35e86b916221b241e9849b08aa00342d28b8301ba004200dc465066a165c7c840198a06006c00e802518fa0062012cc5f0a0600a453180670c65006600e8025003203d2012c485086a140c31c845c8033140c00e8485086a117418a801b0cae317c6bd873b09fe1934727801900160c0c6da856d0ace058403a80250a2218a40b685f50d2a1a5c01a8b95107220dc4f0898d09d63f4c478403582fa06a200ec0f5113a006c00e81891af6223c44485151759007600d8029003a18b46a740298e76140c24b8114803b03d400e8199025a00d200ec0f5003604b400e8c43005200d644e86d1106e263400d8d7b005b223c28a818a805335ec281822918f2353c07686350589007600d850308ca140c63c8af51a9d006e00e86cb003601f42818485086a1174483830317d2195c296803718be018c0bf827304f21fd416e80f50052227200dc01d18be140c242843508ba195c3658e4f0036133406c819b17d21594502851101ea22740968c728037007462f8485086a195c727850308ba1b2c00d8035005a080423c4029886a11f42888028806b007462f8485086a195c727801b0a061174365819b0aca00b628880f5113a04b4014c6cf106e263407c401b98be30442818485086a1174365801b1bb2066c1838d8f0aca009c7218dfb04ae161a00ec5030052125c089801d0d721ad4066802d0676119c17f803501a6063c132802b08ae10640a284130fea043c4a740358052125c281802d0676119c035801d019a05bc6fd80f7181e03d40cc8e89113a1454639402d81ea007406681990d6a00a42818e89006a00b444e84970226145401d80f910b620044ea86cf172a09e400a811d084e023c0ac866b031a24ec52688928077044c0b3885b100227545ca8015050604740ac8893052e2582016c035003a3a2406681990d6a00b43678837131a04ca01ac01d005200d444e8e89019a066435a84970a2a00ec3f281cd10b620044ea8b9502ba00541418159011e2a1c01b8893149a1a4a01dc515092e1c645f98ba910b627944008a4704f22e4421380150b56253c01d8349082a2a7a01ac01d1d1203340cc889d0d6a00b43678837131a14543f286b518e600b613c815f1721007607a80290036140c24b845d065a13b4089889d005a019c0318181003a21fc48b8585038608f41358156803b00a4281849708ba133400d8315113a00740b3885b100200ea016c035111e1454016403b9126225414b8b6c806b13b46088503044e1444016c9e901f1006e281849708ba0cb419b84ed099a044c7488703005a006c033806303fe04dc052815103fa07e420a81ed01d2159402080a9014e0e446fb806c805b1174196833703be30440ff402981ea00a401686b90d6a1af40cc80cd1d1200d401d889d01d6216c4ea8b95050605ec0b1827304de055c03c866b044200da01dc035093600b4744802900ca2e5441b898d00762272032c0cd0d7a1ad435c828302f6058c1378457024a345c0c78599034d00ee0cc851500ca033201ac02d006a0662016c0290a0600b424d81470baa07dc22e8be900c6019c2cc859d0b2a03742ff80d502ad) (ReplayFast.packedGroup 6 0x12543d08d1900c5003e00188651136222c36688410efa20dc4c6883f0f8a20e44cc832110ea008c0ad84531a76187c3e881eb033e1da468c830a800f224c44e80270006123403f889d1126226c365800700fa0094007805309be1b3c5548839107e20dc30a89b1127226342a6853d0769003e001889b09be173c01f8aa8800f1b2c246889d002e001c210842500ce00941ae8020800f000c44e8865091a107403f88931136001c0c18059025a2eac366883f127220dc4c6854d1aa621043be88391446278402f8029062a0e4c1c5800f069227c4370878d02061fbc5f340299b52341c0f481c0802f000c449889b0d9a20dc4c6883f1272354c41c8a23136201fc2e78e2f018e1ffc379870d0e16262c2748a6e800f000c432807f11362eac366883f127220dc4c6854d10821df4449883914462784246836b08d208b443a805f180e1d7424a87bb01fe346400380291d0200b400b808d197100b6366883913c21b2c6838a1d0bea137c08b819f00420092014c00300fe226c366883f127220dc4c6854d1072278444985cf1c5e16340f0898a804f000c44d888f003a1b341ac8839107e20dc4cc89b1127226345068a330bc6125430a842f0ffd00960f5819f08f9008e43288751a5e222a00ec88d0846223a00dc42516a5000e0048002800f065c0ad8a88800703d444e8003000e35ec03c801d0ba61b3441c8837108626643cf898d0eae006c29e8dc1190e02d4488888905a600b4029879b084a224c03f8065026a2eac15981430eba02ec14a401d8c3a1cec00e4007913a001c389401f8236061200ec6fd03b6187439d8d7b0afa25d437e801f16220074589401f8e76377426e8310803b07ec34885f1004608aa00dc73b03b63772005c0d103de089a003cd7b000703d400387d9000e002c00d801d0b7e000c311857d0052120401e802504760d741af8b110455000e44e801f06d6000a00fc48d04f204b403e83bf002a04140b480b305c60d7402480908007225c5f98469132a1b3c4f28ecd021a20fc41b85110aee24e44c681690b5a15340018592800f002c00d801d006a188c2be801f16d6001c7a58dd906ea19ea003c027009a188c2468007181e29e458985090d162d3435b80c8800f15f474882c30672026c0038618806b01045c880410036002c00e848d0072227412986cb08d20dac5f9803b0d9e265441f89e501460b340868939008e05c401a8276808f0df43df82d50e9900ee5f982530d9623cc44086cf107e20dc49c898d036a1c340b882cd00760012020c01b00160074246803906d60104001c12d113a060c2348bf3112e1b3c4ca883f01460b5c16a89390e9a1efc1be878d000605041ad85aa8083094c2f482dd030900e6365819f03d6376407e847c804b1c0c25485a2801703d4005889d17e227a4268400b8016006c00e8025004e2e4407a402581ea006c00e8675112e223c3668837131a227455385150049002e07a800b1139009e2be86230b7e2c7c0bc400b8016225c02e86ce8017006c005857d003a0dac129804d003e191c02086cf106e26346ab870d059a00e45a685bf0576009c0bc40418c222362005c041032a0104027800b18a2228a005c0410016011c02784230da220e441f8837102a209c49c898d0882113c22589110f361ecc5f982a5159e3b342bb899d05b616b41bc8a55027e06e2027c1bb0689011e4658c511141010600e836b00f2011c02089cb11ae192c01c899b0306192c212853d08961c2c28c876d12f61b3c41c883f0aee20b449c804f0b5900e601c887a8083007400d86750d9e20dc4c6802583b60b4438c82a50a220b34012804105823a4420c833907ba08440d68019016e0554128404791b21b4441b898d030e23cc00d82d1003a076c33a8bf30e320a942bb8511059a009402082c11d22106419c80b9035a0f7200fc57d0c4613242f68b1304a2015c607401b81ea007c023801b00a704b40298b9080cf067c0f58478803f007c44e4021983a020200fc01f003a011c44b80211f422652010c6cb00161b3c41b898d089620fc49c882710722784246846906d6193c567870b13261c3428882d708be0d241f684790ee61db401084210f7a13840f08a1c803f007c44e403b84a61b2c03e82e3129e09da00fc01b008e00ec00e800b112e224c367883913c220dc4c6844b014614f43b487d10eda25ec41f8939104e0dac327888d0ae227bc2128021003e1e9a031c2f71bd60bd2010c76900da0084031404780ce227200fc04f003e011a033c06701e901b648887690e8e0fc41a84067912601e45f888970d9a20e441f8837104e24e4447801d06d626346a4842313321104225802f0ed21e3c3e88075003e0894206868315b2162c3d389ef009f04fc0bb401b803a002c033801b01ea2274449804f112a225c5f9848d06d617dc268885b13aa01bc5ca404f8112013a00dc0670016227407a801b041e1a34452401b912a225c2fb801b111a223c16984230ae61b345f38bab107220dc28f851d049a093c4f0898d0b1a2b3c18d866080cf227414b800b003a019c246828d06d6225c07a806d111a2254449806f97e601bc42d89d50d9e04b40eb810508ea0482037cbf30e1a1c6422582cd05ae14440378279145204b2037c9871ade0f9c191891880db225c03680bf00de064c060406d972a20fc41388950c96))) (q (q (ReplayFast.packedGroup 5 0xd62db8a02801f1d546414007800a00342c4867f113a005c44482d30d9e2b6c41c883710862a5427189b1131a1d5c01c8cd6800b03d444e803d000e223400b8005111e00743688839106e210c4cc89b1131a28343ab8a330bc6370413d81d9057a0144425860703ca2254166800f008a00d2002c007111a00f4006803f1c5e22543678577033e07ac2348017107220fc41b89b1102a24e44c68dd51b821c3438582cd05ae094c36583f30ee600141f583ed0bb217742d9829b027a1d2a022c6190341010620e804a807f186c007857d03d6067c11380cf03c601440d58107038a39541e28e80807b227407a8007001a162433f8017176a223444482d30da22a5456d88371086212c273898d0eae00e60f28bc91ae1001e07a889d001a00cc01e80070d9e20fc49c8039111e222c7178a00807b00f43678839106e210c4d8879f131a1d5c00b8889111e2ed45e986f3089e0b4c4e983c9152a030c179403d837a00340cc81eb0131003600680f4807710742e2801500aa06445c48a56807306640de80358016003c07183f4800f1b2c2428435037a07ac03383f301d2001c6064003800601ca017c003007d00b600180fa8053000c04f400d801a224a008c199037a03a2006c0090006221400b800d113a19fc0c186cf106e263441f89391aa620e4511857113c226c400888430eae00a468c82d7152a07d403140298ae215346a982e5005e0afc3d180e11369004630a86f303ce163a006c0030052005c0008885113a01fc43a86cf107220fc41b89e1144624e44c68c071aa600b4444800d111e3a242428011004a06f410a40258d9e20dc4c680b50eba0afc19340118006121412986cb0cae19dc740803704ae0b740e582a7008a2c2c0b580ed004a08ac03b400d91122274367883f127220dc4c6854d10ea20e44f08c07089e125406d82bf152a2d444da82cd09b613941298199001a004464c802a805b005c44e807f0d9e20fc49c8837131a15346a988751072278460388430eae0a345da82d30c8a2a542f24029802e173c44e889510ea38bc367897913ca018441c883702ea05cc4f089b1102a263468387e90de62544386828f0771009e52887470a9a0f9c29f878b0af602aa000c0010012008e0018884800303d4000888c8043147c5f38109152500060048000802f000c44d400f81962d440064007833e07ac246841d0aca0e741134001800619fc44d8893113a009c00386cd1072003c043800103d6067c1f9400f911601fc366883f1272150c4498a89025a000c365889b11161b3441b898d107e24e46a988430eae20e44d88321195a184c0f4867f001e060c5288dd50e8e) (ReplayFast.packedGroup 4 0xea007c0210085003607a8003000b014c0174003801203d40028003001a2274445800f111d00360018005001a16241b580330036227400b888d111e137c28a84a11cda267c50b82d505ae00e2003c5b7083a129402085d7002a0a0c201832f035e00ac0988100800722740028003000e005c445888d09be1b440ea89b5106e0af44c6803e800f00f400f4003801a007c0188007000a00b4001808b004900b62468034804b1b2c04182df1731000e24680330b6e10742988031025e01ec669856508f6000c01680250ab60dec3f58a0b0b4a16040e8403584a61b2c32b808305be0cfc3454025865e26cc058401f913a001c002801f002e222c3678839106e26c44c68dc1006a223468081d5057a009201ac6cf107e24e40068435006a38cc44a89e514e614441a4805b013100d624284350c363a0401a82090caa17fc0348fe0807f370401240358afa3a0410b401f800e0a34002800d0066005c44684df084a007c43a8dc9136a2aa441c8837057a0afc4cc87a5131a3704643853d004a24441e383bd0f020b3a00fc005001a00cc4468425002e00d444a801f10ca017c53b8839106e26c44c68d971b8202d43024035891a16dc20e857d0c3600d47408bb30bd61a8c01b83fb033a0e4201ec435090a195a003c00701e900e61ac8357036d)) (q (ReplayFast.packedGroup 3 0x37540134003802e00040118897000e001413e8b91111e000c366800d1115001e0008023112e02b444a857d17e21b3c4ca89e5106e0b341698511131a2224129800b01ae06640de801101c6001c5028227035606fc0e580cb0032177c15c802905e1003641b898d0042112c1a7400b8d96094c21a8a04800f002c07180368007125c0354001801203d4001812d113a003444780030cfe021c5c8827d0002001c44583530d9a0084007883f106e14743e2898d1b82004a000c00304fa2e44043889d001a223c33f80011126005444586cd06a60084007883f106e14743e28939131a354c0094015893601042e281910a0a) (q (ReplayFast.packedGroup 1 0x14447889717e2007444686cd01420d6441c8837136226341e740078006000444b8bf1111a1b3c050899505aa20e441f88371362209c49c898d0232) (ReplayFast.packedGroup 0 0x480f5113a005c0018001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2306288 : (runProg 6 (evenMask 217) (s2306288,get4 s2306288 0) p2306288).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h26 h32 h44 h48 h51 h52 h58 h59 h61 h64 h90 h91 h112 h115 h122 h125
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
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
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3907 u26 26) u90 90)
  have u66 := (R (R Z3908 u26 26) u90 90)
  have u3 := (R (R Z3947 u26 26) u90 90)
  have u67 := (R (R Z3948 u26 26) u90 90)
  have u8 := (R (R Z3983 u26 26) u90 90)
  have u72 := (R (R Z3984 u26 26) u90 90)
  have good : Claims4 f s2306288 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3778,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1105,(R u71 Z2002 71),Z2759⟩,⟨⟨(R u91 Z516 91),Z4044,(R u91 Z516 91),(R u91 Z516 91)⟩,Z1395,Z2221,Z2863⟩,⟨⟨(R u7 Z694 7),Z4165,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1661,(R u112 Z2366 112),(R (R Z3207 u122 122) u125 125)⟩,⟨(R (R Z947 u67 67) u115 115),Z1836,(R u121 Z2523 121),Z3443⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3826,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1150 71),Z2064,Z2783⟩,⟨⟨Z561,Z4079,Z561,Z561⟩,Z1465,Z2265,Z2907⟩,⟨(R u71 Z732 71),Z1707,(R Z2404 u48 48),Z3257⟩,⟨Z992,Z1879,(R Z2588 u122 122),Z3546⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3863,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1202,(R u121 Z2106 121),Z2803⟩,⟨⟨(R Z601 u5 5),Z4112,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1516,Z2307,(R u121 Z3026 121)⟩,⟨(R u1 Z808 1),(R Z1742 u66 66),Z2425,Z3317⟩,⟨Z1035,(R u6 Z1920 6),Z2690,Z3652⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u26 26),Z3886,(R (R Z442 u2 2) u26 26),(R (R Z442 u2 2) u26 26)⟩,(R u91 Z1354 91),(R Z2166 u122 122),Z2821⟩,⟨⟨(R u6 Z648 6),Z4135,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u91 Z1573 91),Z2336,Z3098⟩,⟨Z872,Z1783,(R u112 Z2480 112),Z3375⟩,⟨(R u6 Z1069 6),(R u7 Z1962 7),Z2730,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3786,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1120 7),Z2011,Z2764⟩,⟨⟨Z532,(R (R Z4049 u26 26) u90 90),Z532,Z532⟩,Z1421,Z2252,(R (R Z2885 u52 52) u64 64)⟩,⟨(R u7 Z703 7),(R u65 Z1679 65),(R u112 Z2371 112),Z3231⟩,⟨Z954,Z1842,Z2541,Z3498⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3830,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1156 71),(R u57 Z2074 57),Z2787⟩,⟨⟨Z565,Z4086,Z565,Z565⟩,(R Z1477 u125 125),Z2269,Z2911⟩,⟨(R u32 Z751 32),(R Z1718 u2 2),(R u112 Z2411 112),(R Z3261 u125 125)⟩,⟨Z1000,Z1884,(R Z2593 u122 122),Z3613⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3873,(R u65 Z402 65),(R u65 Z402 65)⟩,(R (R Z1215 u72 72) u96 96),Z2117,(R u51 Z2807 51)⟩,⟨⟨Z613,Z4118,Z613,Z613⟩,(R (R Z1530 u90 90) u96 96),Z2315,(R u121 (R u91 Z3038 91) 121)⟩,⟨(R u65 Z826 65),Z1746,(R u112 Z2463 112),Z3321⟩,⟨Z1043,(R u6 Z1925 6),(R Z2694 u115 115),Z3661⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u90 90),Z4022,(R (R Z468 u66 66) u90 90),(R (R Z468 u66 66) u90 90)⟩,(R u91 Z1366 91),Z2170,Z2835⟩,⟨⟨(R u70 Z661 70),Z4148,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u91 Z1579 91),Z2348,(R Z3102 u122 122)⟩,⟨(R (R Z892 u66 66) u90 90),(R (R Z1798 u67 67) u115 115),(R u112 Z2485 112),Z3382⟩,⟨(R u6 Z1076 6),(R u7 Z1971 7),Z2745,Z3722⟩⟩⟩,⟨⟨⟨⟨Z161,Z3792,Z161,Z161⟩,(R u7 Z1129 7),Z2038,Z2768⟩,⟨⟨(R Z552 u44 44),(R (R Z4054 u26 26) u90 90),(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1450 u61 61),(R u112 Z2256 112),Z2892⟩,⟨(R u71 Z717 71),(R u65 Z1685 65),Z2382,(R (R Z3235 u61 61) u64 64)⟩,⟨(R Z976 u52 52),Z1850,(R (R Z2565 u52 52) u58 58),Z3506⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3839,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u32 Z1172 32),(R u57 Z2081 57),Z2792⟩,⟨⟨Z575,Z4102,Z575,Z575⟩,Z1481,Z2283,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨(R u112 Z778 112),Z1724,(R u112 Z2415 112),Z3295⟩,⟨Z1004,Z1895,(R (R (R u51 Z2619 51) u52 52) u59 59),Z3619⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3877,(R u65 Z409 65),(R u65 Z409 65)⟩,(R (R Z1237 u26 26) u27 27),(R (R Z2141 u44 44) u58 58),(R u51 Z2812 51)⟩,⟨⟨Z622,Z4122,Z622,Z622⟩,(R u32 Z1537 32),Z2324,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨(R u65 Z834 65),(R u51 Z1752 51),(R u112 Z2468 112),Z3333⟩,⟨(R Z1053 u69 69),(R u70 Z1944 70),(R Z2698 u115 115),Z3689⟩⟩,⟨⟨⟨Z474,Z4030,Z474,Z474⟩,(R u91 Z1371 91),(R (R Z2195 u44 44) u59 59),Z2846⟩,⟨⟨(R u70 Z670 70),Z4152,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1601 32),(R u112 Z2357 112),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨Z898,(R (R Z1823 u44 44) u52 52),(R u57 (R u51 Z2490 51) 57),Z3388⟩,⟨(R u70 Z1091 70),(R u7 Z1978 7),(R Z2751 u125 125),Z3749⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3806,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u71 Z1142 71),(R u112 Z2048 112),Z2777⟩,⟨⟨Z556,(R (R Z4060 u26 26) u90 90),Z556,Z556⟩,(R Z1454 u61 61),(R u112 Z2261 112),Z2902⟩,⟨(R u71 Z726 71),Z1696,Z2396,Z3243⟩,⟨Z986,Z1866,Z2579,Z3517⟩⟩,⟨⟨⟨Z368,Z3859,Z368,Z368⟩,(R Z1186 u8 8),(R u121 Z2098 121),Z2797⟩,⟨⟨Z580,Z4108,Z580,Z580⟩,Z1490,(R Z2302 u61 61),(R u121 Z2942 121)⟩,⟨(R u1 Z798 1),Z1731,Z2420,(R u112 Z3302 112)⟩,⟨(R Z1025 u5 5),(R u6 Z1912 6),Z2686,Z3641⟩⟩,⟨⟨⟨Z421,Z3882,Z421,Z421⟩,(R u121 Z1260 121),Z2154,(R u51 Z2817 51)⟩,⟨⟨(R Z631 u69 69),Z4128,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1549,(R Z2328 u125 125),Z3086⟩,⟨Z845,(R u51 Z1763 51),(R u112 Z2472 112),Z3341⟩,⟨Z1057,(R u70 Z1950 70),(R Z2721 u61 61),Z3708⟩⟩,⟨⟨⟨(R u91 Z506 91),Z4037,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1375,Z2217,(R Z2855 u115 115)⟩,⟨⟨(R u70 Z677 70),Z4161,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R u32 Z1613 32) u64 64),Z2361,Z3198⟩,⟨Z925,Z1828,(R u57 (R u51 Z2502 51) 57),Z3433⟩,⟨(R u70 Z1099 70),(R u71 Z1994 71),Z2755,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3780,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1110,(R u71 Z2003 71),Z2760⟩,⟨⟨(R u91 Z519 91),Z4045,(R u91 Z519 91),(R u91 Z519 91)⟩,(R u91 Z1409 91),Z2222,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u7 Z695 7),Z4166,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u65 Z1670 65),(R u112 Z2367 112),(R (R Z3209 u122 122) u125 125)⟩,⟨Z951,Z1837,(R u121 Z2531 121),Z3470⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3827,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1152 71),(R u57 Z2067 57),Z2784⟩,⟨⟨Z562,Z4080,Z562,Z562⟩,Z1466,(R u112 Z2266 112),Z2908⟩,⟨Z735,Z1710,(R Z2406 u48 48),(R Z3258 u125 125)⟩,⟨Z994,Z1880,(R Z2589 u122 122),Z3550⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3864,(R u1 Z383 1),(R u1 Z383 1)⟩,(R (R Z1210 u72 72) u96 96),(R u121 Z2107 121),Z2804⟩,⟨⟨(R Z602 u5 5),Z4113,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1517,Z2309,(R u121 Z3028 121)⟩,⟨(R u1 Z809 1),(R Z1743 u66 66),Z2427,Z3318⟩,⟨Z1037,(R u6 Z1921 6),Z2691,Z3653⟩⟩,⟨⟨⟨Z451,Z4015,Z451,Z451⟩,(R u91 Z1357 91),(R Z2167 u122 122),(R u51 Z2823 51)⟩,⟨⟨(R u6 Z650 6),Z4136,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1575,Z2337,(R Z3099 u122 122)⟩,⟨Z875,(R (R Z1795 u67 67) u115 115),(R u112 Z2482 112),Z3376⟩,⟨(R u6 Z1071 6),(R u7 Z1965 7),Z2736,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3787,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1122 7),Z2023,Z2765⟩,⟨⟨Z535,(R (R Z4051 u26 26) u90 90),Z535,Z535⟩,(R (R Z1427 u90 90) u96 96),Z2253,Z2886⟩,⟨(R u7 Z704 7),(R u65 Z1681 65),Z2372,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z956,Z1846,Z2547,Z3500⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3833,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1158,(R u57 Z2076 57),Z2788⟩,⟨⟨Z567,Z4087,Z567,Z567⟩,(R Z1478 u125 125),Z2273,(R u57 Z2926 57)⟩,⟨(R (R Z761 u8 8) u48 48),Z1720,(R u112 Z2412 112),(R Z3263 u125 125)⟩,⟨Z1001,Z1886,(R (R (R u51 Z2615 51) u52 52) u59 59),Z3614⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3874,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1216,Z2122,Z2808⟩,⟨⟨Z616,Z4119,Z616,Z616⟩,(R (R Z1533 u90 90) u96 96),Z2317,(R u121 (R u91 Z3041 91) 121)⟩,⟨(R u65 Z828 65),Z1748,(R u112 Z2464 112),Z3322⟩,⟨Z1045,(R u70 Z1938 70),(R Z2695 u115 115),Z3663⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u90 90),Z4027,(R (R Z471 u66 66) u90 90),(R (R Z471 u66 66) u90 90)⟩,(R u91 Z1368 91),(R (R Z2191 u44 44) u59 59),Z2836⟩,⟨⟨(R u70 Z664 70),Z4149,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1584 u96 96),(R Z2351 u48 48),(R Z3104 u122 122)⟩,⟨(R (R Z895 u66 66) u90 90),Z1799,(R u112 Z2486 112),Z3384⟩,⟨(R u6 Z1077 6),(R u7 Z1973 7),(R Z2747 u125 125),Z3733⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3801,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u7 Z1130 7),(R u112 Z2039 112),Z2770⟩,⟨⟨(R Z553 u44 44),(R (R Z4056 u26 26) u90 90),(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1451 u61 61),Z2257,Z2896⟩,⟨(R u71 Z720 71),Z1687,Z2393,(R (R Z3236 u59 59) u64 64)⟩,⟨Z979,Z1851,Z2568,Z3509⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3840,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1176,(R u57 Z2083 57),Z2793⟩,⟨⟨Z577,Z4103,Z577,Z577⟩,(R u32 Z1483 32),(R Z2297 u61 61),(R u121 Z2936 121)⟩,⟨(R (R Z786 u72 72) u96 96),Z1725,(R u112 Z2416 112),(R u112 Z3296 112)⟩,⟨Z1013,(R Z1900 u69 69),(R (R u51 Z2620 51) u59 59),Z3625⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3879,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 (R u91 Z1255 91) 121),(R Z2142 u58 58),(R u51 Z2813 51)⟩,⟨⟨Z625,Z4123,Z625,Z625⟩,(R u32 Z1538 32),(R Z2325 u125 125),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨(R u65 Z835 65),(R u51 Z1754 51),(R u112 Z2469 112),Z3335⟩,⟨(R Z1054 u69 69),(R u70 Z1946 70),Z2700,Z3690⟩⟩,⟨⟨⟨Z481,Z4031,Z481,Z481⟩,(R u91 Z1372 91),Z2200,Z2847⟩,⟨⟨(R u70 Z673 70),Z4158,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R u32 Z1609 32) u64 64),(R u112 Z2358 112),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R u51 Z902 51),(R (R Z1824 u44 44) u52 52),(R u57 Z2493 57),Z3390⟩,⟨(R u70 Z1093 70),(R u71 Z1988 71),(R Z2752 u125 125),Z3750⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3811,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u71 Z1144 71),(R u112 Z2051 112),Z2780⟩,⟨⟨Z558,(R (R Z4061 u26 26) u90 90),Z558,Z558⟩,Z1457,(R u112 Z2262 112),Z2903⟩,⟨(R u71 Z727 71),Z1701,Z2398,Z3246⟩,⟨Z988,Z1869,Z2580,Z3519⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3860,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1190,(R u121 Z2100 121),Z2800⟩,⟨⟨Z590,Z4109,Z590,Z590⟩,Z1491,Z2303,(R u121 Z2943 121)⟩,⟨(R u1 Z800 1),Z1733,Z2421,(R u112 Z3304 112)⟩,⟨(R Z1027 u5 5),(R u6 Z1914 6),Z2687,Z3642⟩⟩,⟨⟨⟨Z425,Z3883,Z425,Z425⟩,(R u121 Z1261 121),Z2158,(R u51 Z2818 51)⟩,⟨⟨Z633,Z4129,Z633,Z633⟩,Z1550,Z2329,Z3095⟩,⟨Z849,(R Z1768 u3 3),(R u112 Z2473 112),Z3351⟩,⟨(R u6 Z1060 6),(R u70 Z1951 70),(R Z2722 u61 61),Z3710⟩⟩,⟨⟨⟨Z507,Z4038,Z507,Z507⟩,(R u32 Z1392 32),Z2218,(R Z2857 u115 115)⟩,⟨⟨(R u70 Z679 70),Z4162,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1640,Z2362,Z3199⟩,⟨(R u91 Z926 91),Z1829,(R u57 (R u51 Z2503 51) 57),Z3434⟩,⟨(R u70 Z1100 70),(R u71 Z1997 71),Z2756,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3782,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u7 Z1116 7),(R u71 Z2004 71),Z2761⟩,⟨⟨(R Z522 u67 67),Z4046,(R Z522 u67 67),(R Z522 u67 67)⟩,(R u91 Z1410 91),(R u112 Z2250 112),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u7 Z697 7),Z4167,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u65 Z1673 65),(R u112 Z2368 112),(R Z3210 u122 122)⟩,⟨Z952,Z1839,(R u121 Z2532 121),Z3488⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3828,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1153 71),(R u57 Z2070 57),Z2785⟩,⟨⟨Z563,Z4083,Z563,Z563⟩,Z1468,(R u112 Z2267 112),Z2909⟩,⟨Z739,(R Z1715 u2 2),(R u112 Z2409 112),(R Z3259 u125 125)⟩,⟨Z998,Z1881,(R Z2591 u122 122),Z3555⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3866,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1213 u72 72) u96 96),(R u121 Z2109 121),Z2805⟩,⟨⟨Z609,Z4114,Z609,Z609⟩,(R (R Z1528 u90 90) u96 96),Z2311,(R u121 (R u91 Z3029 91) 121)⟩,⟨(R u65 Z821 65),(R Z1744 u66 66),Z2434,Z3319⟩,⟨Z1039,(R u6 Z1923 6),Z2692,Z3656⟩⟩,⟨⟨⟨Z454,(R (R Z4016 u26 26) u90 90),Z454,Z454⟩,(R u91 Z1360 91),(R Z2168 u122 122),(R u51 Z2824 51)⟩,⟨⟨(R u6 Z651 6),Z4137,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1576,Z2339,(R Z3100 u122 122)⟩,⟨Z878,(R (R Z1796 u67 67) u115 115),(R u112 Z2483 112),Z3378⟩,⟨(R u6 Z1073 6),(R u7 Z1967 7),Z2738,Z3719⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3789,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u7 Z1124 7),(R (R Z2033 u8 8) u48 48),Z2766⟩,⟨⟨(R Z550 u44 44),(R (R Z4052 u26 26) u90 90),(R Z550 u44 44),(R Z550 u44 44)⟩,Z1428,(R u112 Z2254 112),Z2890⟩,⟨(R u7 Z706 7),(R u65 Z1682 65),Z2374,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z957,Z1847,(R (R Z2562 u52 52) u58 58),Z3501⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3835,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1163,(R u57 Z2078 57),Z2790⟩,⟨⟨Z569,Z4088,Z569,Z569⟩,(R Z1479 u125 125),Z2276,(R u57 Z2927 57)⟩,⟨(R u112 Z769 112),Z1721,(R u112 Z2413 112),Z3292⟩,⟨Z1002,Z1889,(R (R (R u51 Z2616 51) u52 52) u59 59),Z3615⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3875,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1234 57),(R (R Z2138 u44 44) u58 58),Z2810⟩,⟨⟨Z618,Z4120,Z618,Z618⟩,Z1534,Z2320,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨(R u65 Z830 65),(R u51 Z1749 51),(R u112 Z2466 112),Z3328⟩,⟨Z1048,(R u70 Z1940 70),(R Z2696 u115 115),Z3668⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u90 90),Z4028,(R (R Z472 u66 66) u90 90),(R (R Z472 u66 66) u90 90)⟩,(R u91 Z1369 91),(R (R Z2193 u44 44) u59 59),Z2840⟩,⟨⟨(R u70 Z667 70),Z4150,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1589 32),(R Z2353 u48 48),Z3158⟩,⟨(R (R Z896 u66 66) u90 90),Z1800,(R u112 Z2487 112),Z3385⟩,⟨(R u70 Z1086 70),(R u7 Z1976 7),(R Z2748 u125 125),Z3735⟩⟩⟩,⟨⟨⟨⟨Z187,Z3803,Z187,Z187⟩,Z1132,(R u112 Z2042 112),Z2771⟩,⟨⟨Z554,(R (R Z4058 u26 26) u90 90),Z554,Z554⟩,(R Z1452 u61 61),Z2259,Z2897⟩,⟨(R u71 Z721 71),Z1693,Z2394,(R (R Z3237 u59 59) u61 61)⟩,⟨Z980,Z1852,Z2570,Z3510⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3854,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u32 Z1178 32),(R u121 Z2093 121),Z2794⟩,⟨⟨Z578,Z4104,Z578,Z578⟩,(R u32 Z1484 32),(R Z2299 u61 61),(R u121 Z2937 121)⟩,⟨Z792,Z1727,(R u112 Z2418 112),(R u112 Z3298 112)⟩,⟨Z1019,(R Z1901 u69 69),Z2684,Z3633⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3880,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u121 (R u91 Z1257 91) 121),Z2145,Z2814⟩,⟨⟨(R Z627 u69 69),Z4125,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1543 32),(R Z2326 u125 125),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨(R u65 Z837 65),(R u51 Z1758 51),(R u112 Z2470 112),Z3337⟩,⟨(R Z1055 u69 69),(R u70 Z1947 70),Z2706,Z3696⟩⟩,⟨⟨⟨(R (R Z495 u3 3) u27 27),(R (R Z4032 u26 26) u90 90),(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,(R u91 Z1373 91),Z2207,(R Z2853 u115 115)⟩,⟨⟨(R u70 Z674 70),Z4159,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R u32 Z1610 32) u64 64),(R u112 Z2359 112),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R u51 Z905 51),(R (R Z1825 u44 44) u52 52),(R u57 Z2497 57),Z3417⟩,⟨(R u70 Z1095 70),(R u71 Z1991 71),Z2753,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3817,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1146 71),(R u112 Z2054 112),Z2781⟩,⟨⟨Z559,(R (R Z4062 u26 26) u90 90),Z559,Z559⟩,Z1460,Z2263,Z2904⟩,⟨(R u71 Z729 71),Z1704,Z2399,Z3247⟩,⟨Z989,(R Z1874 u5 5),Z2583,Z3524⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3861,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1193,(R u121 Z2102 121),Z2801⟩,⟨⟨Z592,Z4110,Z592,Z592⟩,(R u32 Z1496 32),Z2304,(R u121 Z2944 121)⟩,⟨(R u1 Z804 1),Z1736,Z2422,(R u112 Z3307 112)⟩,⟨Z1032,(R u6 Z1915 6),Z2688,Z3645⟩⟩,⟨⟨⟨Z428,Z3884,Z428,Z428⟩,(R u91 Z1351 91),(R Z2164 u122 122),(R u51 Z2819 51)⟩,⟨⟨(R u6 Z642 6),Z4130,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u91 Z1571 91),Z2334,Z3096⟩,⟨Z858,Z1774,(R u112 Z2475 112),Z3372⟩,⟨(R u6 Z1065 6),Z1952,(R Z2726 u61 61),Z3712⟩⟩,⟨⟨⟨(R u91 Z510 91),Z4041,(R u91 Z510 91),(R u91 Z510 91)⟩,(R u32 Z1393 32),Z2219,(R Z2858 u115 115)⟩,⟨⟨Z682,Z4163,Z682,Z682⟩,(R u1 Z1644 1),Z2363,(R (R Z3205 u122 122) u125 125)⟩,⟨(R u91 Z929 91),Z1831,(R u121 Z2519 121),Z3437⟩,⟨(R u70 Z1102 70),(R u71 Z1999 71),Z2757,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3784,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1118 7),Z2005,Z2762⟩,⟨⟨Z527,Z4047,Z527,Z527⟩,(R u91 Z1411 91),Z2251,(R (R Z2884 u52 52) u64 64)⟩,⟨(R u7 Z701 7),(R u65 Z1676 65),(R u112 Z2369 112),Z3211⟩,⟨Z953,Z1841,(R Z2537 u115 115),Z3495⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3829,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1155 71),(R u57 Z2072 57),Z2786⟩,⟨⟨Z564,Z4085,Z564,Z564⟩,(R Z1476 u125 125),(R u112 Z2268 112),Z2910⟩,⟨(R u32 Z745 32),(R Z1716 u2 2),(R u112 Z2410 112),(R Z3260 u125 125)⟩,⟨Z999,Z1883,(R Z2592 u122 122),Z3591⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3868,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1214 u72 72) u96 96),Z2112,Z2806⟩,⟨⟨Z610,Z4116,Z610,Z610⟩,(R (R Z1529 u90 90) u96 96),Z2313,(R u121 Z3037 121)⟩,⟨(R u65 Z824 65),(R Z1745 u66 66),(R u112 Z2462 112),Z3320⟩,⟨Z1041,(R u6 Z1924 6),Z2693,Z3658⟩⟩,⟨⟨⟨Z460,Z4018,Z460,Z460⟩,(R u91 Z1365 91),(R Z2169 u122 122),Z2834⟩,⟨⟨(R u6 Z653 6),Z4138,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u91 Z1578 91),Z2346,(R Z3101 u122 122)⟩,⟨Z884,(R (R Z1797 u67 67) u115 115),(R u112 Z2484 112),Z3380⟩,⟨(R u6 Z1074 6),(R u7 Z1968 7),Z2742,Z3721⟩⟩⟩,⟨⟨⟨⟨Z141,Z3791,Z141,Z141⟩,(R u7 Z1127 7),(R (R Z2035 u8 8) u48 48),Z2767⟩,⟨⟨(R Z551 u44 44),(R (R Z4053 u26 26) u90 90),(R Z551 u44 44),(R Z551 u44 44)⟩,Z1430,(R u112 Z2255 112),Z2891⟩,⟨(R u71 Z714 71),(R u65 Z1684 65),Z2380,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R Z975 u52 52),Z1849,(R (R Z2563 u52 52) u58 58),Z3505⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3837,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u32 Z1168 32),(R u57 Z2080 57),Z2791⟩,⟨⟨Z574,Z4089,Z574,Z574⟩,(R Z1480 u125 125),Z2280,(R u57 Z2928 57)⟩,⟨(R u112 Z772 112),Z1722,(R u112 Z2414 112),(R u112 Z3293 112)⟩,⟨Z1003,Z1892,(R (R (R u51 Z2618 51) u52 52) u59 59),Z3616⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3876,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u57 Z1235 57),(R (R Z2140 u44 44) u58 58),(R u51 Z2811 51)⟩,⟨⟨Z619,Z4121,Z619,Z619⟩,(R u32 Z1536 32),(R Z2323 u125 125),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨(R u65 Z832 65),Z1751,(R u112 Z2467 112),Z3331⟩,⟨(R Z1051 u69 69),(R u70 Z1941 70),(R Z2697 u115 115),Z3670⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u90 90),Z4029,(R (R Z473 u66 66) u90 90),(R (R Z473 u66 66) u90 90)⟩,(R u91 Z1370 91),(R (R Z2194 u44 44) u59 59),Z2841⟩,⟨⟨(R u70 Z668 70),Z4151,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1592 32),(R u112 Z2356 112),Z3178⟩,⟨(R (R Z897 u66 66) u90 90),Z1806,Z2488,Z3386⟩,⟨(R u70 Z1089 70),(R u7 Z1977 7),(R Z2750 u125 125),Z3746⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3805,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u71 Z1139 71),(R u112 Z2045 112),Z2776⟩,⟨⟨Z555,(R (R Z4059 u26 26) u90 90),Z555,Z555⟩,(R Z1453 u61 61),(R u112 Z2260 112),Z2901⟩,⟨(R u71 Z723 71),Z1695,Z2395,Z3242⟩,⟨Z981,Z1860,Z2573,Z3515⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3858,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u32 Z1181 32),(R u121 Z2096 121),Z2796⟩,⟨⟨Z579,Z4106,Z579,Z579⟩,(R u32 Z1485 32),(R Z2301 u61 61),(R u121 Z2938 121)⟩,⟨(R u1 Z795 1),Z1730,Z2419,Z3301⟩,⟨Z1022,Z1905,Z2685,Z3635⟩⟩,⟨⟨⟨Z417,Z3881,Z417,Z417⟩,(R u121 (R u91 Z1258 91) 121),Z2148,Z2815⟩,⟨⟨(R Z628 u69 69),Z4127,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1544 32),(R Z2327 u125 125),Z3083⟩,⟨Z840,(R u51 Z1760 51),(R u112 Z2471 112),Z3339⟩,⟨(R Z1056 u69 69),(R u70 Z1949 70),Z2707,Z3707⟩⟩,⟨⟨⟨(R u91 Z503 91),Z4034,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u91 Z1374 91),Z2209,(R Z2854 u115 115)⟩,⟨⟨(R u70 Z676 70),Z4160,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R u32 Z1612 32) u64 64),Z2360,(R (R Z3183 u58 58) u61 61)⟩,⟨(R (R Z919 u3 3) u27 27),Z1826,(R u57 (R u51 Z2499 51) 57),Z3425⟩,⟨(R u70 Z1097 70),(R u71 Z1993 71),Z2754,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3823,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1148 71),(R Z2060 u72 72),Z2782⟩,⟨⟨Z560,Z4078,Z560,Z560⟩,Z1462,Z2264,Z2906⟩,⟨(R u71 Z730 71),Z1705,Z2401,Z3255⟩,⟨Z990,(R Z1875 u5 5),Z2586,Z3539⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3862,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1196,(R u121 Z2104 121),Z2802⟩,⟨⟨Z599,Z4111,Z599,Z599⟩,(R u32 Z1497 32),Z2306,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨(R u1 Z806 1),(R Z1741 u66 66),Z2424,(R Z3312 u96 96)⟩,⟨Z1034,(R u6 Z1918 6),Z2689,Z3651⟩⟩,⟨⟨⟨Z434,Z3885,Z434,Z434⟩,(R u91 Z1353 91),Z2165,Z2820⟩,⟨⟨(R u6 Z647 6),Z4131,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u91 Z1572 91),Z2335,Z3097⟩,⟨(R (R Z866 u2 2) u26 26),Z1777,(R u112 Z2478 112),Z3373⟩,⟨(R u6 Z1067 6),Z1958,Z2729,Z3713⟩⟩,⟨⟨⟨(R u91 Z512 91),Z4043,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u32 Z1394 32),Z2220,Z2859⟩,⟨⟨Z686,Z4164,Z686,Z686⟩,(R u1 Z1647 1),Z2365,(R (R Z3206 u122 122) u125 125)⟩,⟨(R u91 Z935 91),Z1833,(R u121 Z2522 121),Z3441⟩,⟨(R u70 Z1103 70),(R u71 Z2000 71),Z2758,Z3776⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2306288 ok2306288)
