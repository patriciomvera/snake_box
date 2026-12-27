import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3293461) (lf 155653) (lf 155653)) (node (lf 55528894341157) (lf 10201579544) (lf 55528894341157) (lf 55528894341157)) (lf 139100905971885) (lf 69825364451359)) (node (node (lf 1433735) (lf 3342663) (lf 1433735) (lf 1433735)) (node (lf 8560118009301034123428) (lf 125359358771296) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 8412670172895966150788) (lf 130307497435301)) (node (node (lf 12282159251) (lf 3342715) (lf 12282159251) (lf 12282159251)) (lf 1450033) (lf 15906611405) (lf 68726792429645)) (node (node (lf 14832345237) (lf 12483354682) (lf 14832345237) (lf 14832345237)) (lf 100617327796375) (lf 1794139) (lf 2072701))) (node (node (node (lf 73733) (lf 3227941) (lf 73733) (lf 73733)) (node (lf 8412526040113556504708) (lf 116560312827956) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 34638576148527) (lf 6510338081)) (node (node (lf 1543675923) (lf 3359067) (lf 1543675923) (lf 1543675923)) (node (lf 129205167055019) (lf 138553901154406) (lf 129205167055019) (lf 129205167055019)) (lf 15637995717) (lf 131407277777063)) (node (node (lf 88520954912905) (lf 1089543) (lf 88520954912905) (lf 88520954912905)) (lf 3557187603) (lf 13893198023) (lf 1957999)) (node (node (lf 12819112095) (lf 16644104312) (lf 12819112095) (lf 12819112095)) (lf 833265998702641304) (lf 999920078253801626) (lf 69827243663455))) (node (node (node (lf 1122313) (lf 3522861) (lf 1122313) (lf 1122313)) (node (lf 127004935774371) (lf 15704965174) (lf 127004935774371) (lf 127004935774371)) (lf 175926021586976) (lf 1859683)) (node (node (lf 46732801122323) (lf 3506533) (lf 46732801122323) (lf 46732801122323)) (lf 11879686315) (lf 120410416455883) (lf 66528037642281)) (node (node (lf 102815008792731) (lf 14228168788) (lf 102815008792731) (lf 102815008792731)) (lf 1482805) (lf 5704933395) (lf 62129856946225)) (node (node (lf 123705863954585) (lf 14228267092) (lf 123705863954585) (lf 123705863954585)) (lf 103916399583387) (lf 68725987057693) (lf 3227907))) (node (node (node (lf 1417349) (lf 3440955) (lf 1417349) (lf 1417349)) (node (lf 57727649128487) (lf 123159530176596) (lf 57727649128487) (lf 57727649128487)) (lf 1613893) (lf 1876069)) (node (node (lf 6641530511650192507012) (lf 3482023) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3154468903) (lf 5436448837) (lf 130307900137643)) (node (node (lf 4093878299) (lf 16912523388) (lf 4093878299) (lf 4093878299)) (lf 846776247694688404) (lf 14765695124) (lf 2039929)) (node (node (lf 11476967587) (lf 16912621692) (lf 11476967587) (lf 11476967587)) (lf 33539064504349) (lf 123709890928797) (lf 3326217)))) (node (node (node (node (lf 9518817198302440767492) (lf 3277079) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517145063587) (lf 116559507521576) (lf 99517145063587) (lf 99517145063587)) (lf 1135011022429913244) (lf 123710025195727)) (node (node (lf 1695919) (lf 3391821) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034107016) (lf 136354475212896) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1468229558850871302) (lf 1062975421309026468)) (node (node (lf 18143619768341) (lf 3441021) (lf 18143619768341) (lf 18143619768341)) (lf 62125695672361) (lf 5436465223) (lf 139104127639781)) (node (node (lf 2214846491) (lf 14630838362) (lf 2214846491) (lf 2214846491)) (lf 855785096552431766) (lf 52232909905947) (lf 1711436586065559612))) (node (node (node (lf 1122437) (lf 3227943) (lf 1122437) (lf 1122437)) (node (lf 56627600613411) (lf 126455917625396) (lf 56627600613411) (lf 56627600613411)) (lf 69823216705567) (lf 12986944728738600452128)) (node (node (lf 5570224147) (lf 3178845) (lf 5570224147) (lf 5570224147)) (node (lf 1417261) (lf 16913350780) (lf 1417261) (lf 1417261)) (lf 15638077637) (lf 1071984270166769830)) (node (node (lf 828750302635278484) (lf 1187973) (lf 828750302635278484) (lf 828750302635278484)) (lf 3959840803) (lf 16040714439) (lf 69826572574799)) (node (node (lf 14966579355) (lf 1106046) (lf 14966579355) (lf 14966579355)) (lf 1116994424494424216) (lf 53332555817045) (lf 1720444884831944766))) (node (node (node (lf 237585) (lf 3375413) (lf 237585) (lf 237585)) (node (lf 100617059360931) (lf 12214845494) (lf 100617059360931) (lf 100617059360931)) (lf 5033730115) (lf 6913024067)) (node (node (lf 83417800140907063963435012) (lf 3424615) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11879686309) (lf 129207314784459) (lf 16712016103)) (node (node (lf 120409073885339) (lf 15033475168) (lf 120409073885339) (lf 120409073885339)) (lf 1387141674136125476) (lf 1744981) (lf 13577312605488510795824)) (node (node (lf 1008894837821472912) (lf 15033573472) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 102816351084699) (lf 105181121517887267174711324) (lf 3293443))) (node (node (node (lf 1679533) (lf 3408193) (lf 1679533) (lf 1679533)) (node (lf 10920940888539839889416) (lf 14227996756) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 11953868503918561476612) (lf 13134568226422340206660)) (node (node (lf 7822230220957885309060) (lf 3424627) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 7449468967) (lf 7315497029) (lf 129207851638955)) (node (node (lf 6241394717) (lf 1187847) (lf 6241394717) (lf 6241394717)) (lf 11437260579116744491030) (lf 14966907031) (lf 140754200363192)) (node (node (lf 12013854883) (lf 98966247473176) (lf 12013854883) (lf 12013854883)) (lf 4094074925) (lf 139103053717661) (lf 3260685)))) (node (node (node (node (lf 1204359) (lf 3244315) (lf 1204359) (lf 1204359)) (node (lf 125906229436579) (lf 126455112319016) (lf 125906229436579) (lf 125906229436579)) (lf 4228341815) (lf 14967070927)) (node (node (lf 270353) (lf 3342673) (lf 270353) (lf 270353)) (node (lf 96218878664867) (lf 15705342052) (lf 96218878664867) (lf 96218878664867)) (lf 1695943) (lf 61029942616103)) (node (node (lf 2214797335) (lf 3383707) (lf 2214797335) (lf 2214797335)) (lf 97318524526761) (lf 7449731147) (lf 139104127639725)) (node (node (lf 2080595991) (lf 15301927012) (lf 2080595991) (lf 2080595991)) (lf 136901614297269) (lf 104576584816600607743361050) (lf 141304224653501))) (node (node (node (lf 73735) (lf 3424553) (lf 73735) (lf 73735)) (node (lf 56628003266595) (lf 138550545711156) (lf 56628003266595) (lf 56628003266595)) (lf 105015911309471) (lf 123710025113761)) (node (node (lf 10403094675) (lf 3342687) (lf 10403094675) (lf 10403094675)) (node (lf 7315234859) (lf 1032304) (lf 7315234859) (lf 7315234859)) (lf 127556637982856) (lf 66527500755045)) (node (node (lf 1269787) (lf 11275378728) (lf 1269787) (lf 1269787)) (lf 12148170915) (lf 62128917192783) (lf 13503521126143398363182)) (node (node (lf 1318945) (lf 11275477032) (lf 1318945) (lf 1318945)) (lf 94905178124558541550665754) (lf 51133398294605) (lf 141304224751841))) (node (node (node (lf 368669) (lf 3522869) (lf 368669) (lf 368669)) (node (lf 6715398561535624495238) (lf 125356808634426) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 97322144410151951708749891) (lf 15369789635)) (node (node (lf 117108257235091) (lf 3309933) (lf 117108257235091) (lf 117108257235091)) (lf 15906218149) (lf 129207314768067) (lf 136904835899561)) (node (node (lf 120409073868947) (lf 15436128358) (lf 120409073868947) (lf 120409073868947)) (lf 1387141674136010772) (lf 46734814781461) (lf 1007699)) (node (node (lf 3422855203) (lf 15436226662) (lf 3422855203) (lf 3422855203)) (lf 846779546229620890) (lf 123709890977949) (lf 3449251))) (node (node (node (lf 647185) (lf 3547567) (lf 647185) (lf 647185)) (node (lf 128104447402149) (lf 123159932829786) (lf 128104447402149) (lf 128104447402149)) (lf 15369543875) (lf 130307766132963)) (node (node (lf 30238650327059) (lf 3408249) (lf 30238650327059) (lf 30238650327059)) (lf 12819243183) (lf 13758980293) (lf 1062978719843958954)) (node (node (lf 10805813403) (lf 10201653272) (lf 10805813403) (lf 10805813403)) (lf 1396149973036613654) (lf 1622166) (lf 140754200363192)) (node (node (lf 8338730055520019054755) (lf 119856968712216) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8389107741) (lf 9298167940976811278492) (lf 3211535)))) (node (node (node (node (lf 1597587) (lf 3277089) (lf 1597587) (lf 1597587)) (node (lf 125906229502117) (lf 138549740404776) (lf 125906229502117) (lf 125906229502117)) (lf 4228309023) (lf 6510338141)) (node (node (lf 1319057) (lf 3424597) (lf 1319057) (lf 1319057)) (node (lf 129204227498147) (lf 15301853284) (lf 129204227498147) (lf 129204227498147)) (lf 127007486173379) (lf 13208337187768711561254)) (node (node (lf 10330320810210796666888) (lf 3506559) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1466419) (lf 14027448523) (lf 1135037413930598572)) (node (node (lf 6375596055) (lf 1917063) (lf 6375596055) (lf 6375596055)) (lf 101716973658265) (lf 121510733373595) (lf 140754468831420))) (node (node (node (lf 1122439) (lf 3195179) (lf 1122439) (lf 1122439)) (node (lf 88859811084653856798556166) (lf 119858981978166) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 105015575691422) (lf 1013431976714698912)) (node (node (lf 12013756563) (lf 3375461) (lf 12013756563) (lf 12013756563)) (lf 4094009381) (lf 43435877294147) (lf 66527500754985)) (node (node (lf 50031738740763) (lf 12214902838) (lf 50031738740763) (lf 50031738740763)) (lf 12282388627) (lf 15101206733) (lf 131407344877742)) (node (node (lf 2214830105) (lf 12215001142) (lf 2214830105) (lf 2214830105)) (lf 105016045559979) (lf 68725718605853) (lf 3162371))) (node (node (node (lf 1286289) (lf 3473719) (lf 1286289) (lf 1286289)) (node (lf 8486322024707295297670) (lf 136351925076026) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 13624729795) (lf 15504007331)) (node (node (lf 99516339658901) (lf 3375473) (lf 99516339658901) (lf 99516339658901)) (lf 3288719403) (lf 5436448843) (lf 131407546245347)) (node (node (lf 981886983818403986) (lf 1089648) (lf 981886983818403986) (lf 981886983818403986)) (lf 103915996881045) (lf 51132995510293) (lf 679987)) (node (node (lf 6644097059) (lf 1187952) (lf 6644097059) (lf 6644097059)) (lf 4094124077) (lf 139103053766861) (lf 3383707))) (node (node (node (lf 1302673) (lf 3342661) (lf 1302673) (lf 1302673)) (node (lf 101716168319113) (lf 14630649946) (lf 101716168319113) (lf 101716168319113)) (lf 14295867589) (lf 125909316706469)) (node (node (lf 10268893331) (lf 3506553) (lf 10268893331) (lf 10268893331)) (lf 12819226791) (lf 14832771277) (lf 62129722662989)) (node (node (lf 10805813397) (lf 12080701492) (lf 10805813397) (lf 10805813397)) (lf 105015777091751) (lf 6510256153) (lf 8523833435)) (node (node (lf 55528894275619) (lf 15704719384) (lf 55528894275619) (lf 55528894275619)) (lf 103916399665309) (lf 69825498701915) (lf 3326223))))) (node (node (node (node (node (lf 286727) (lf 3162391) (lf 286727) (lf 286727)) (node (lf 88253503491431971867082756) (lf 98967321215016) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139100905971869) (lf 12913153249393756454942)) (node (node (lf 1695879) (lf 3195211) (lf 1695879) (lf 1695879)) (node (lf 8560081976655523119240) (lf 126458870415456) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1630279) (lf 1062977070778040516)) (node (node (lf 12282224791) (lf 3375485) (lf 12282224791) (lf 12282224791)) (lf 3288719401) (lf 8707854109071898132676) (lf 68726792429613)) (node (node (lf 14832607389) (lf 14227767303) (lf 14832607389) (lf 14832607389)) (lf 855785096552530086) (lf 52233044189259) (lf 68726792364093))) (node (node (node (lf 172037) (lf 3309861) (lf 172037) (lf 172037)) (node (lf 8412526040113757855876) (lf 119858847760436) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 34638576148511) (lf 53332689952801)) (node (node (lf 1812111379) (lf 3391835) (lf 1812111379) (lf 1812111379)) (node (lf 129205167022243) (lf 15436071014) (lf 129205167022243) (lf 129205167022243)) (lf 13356277897) (lf 1071984270166999238)) (node (node (lf 101715631349909) (lf 139269) (lf 101715631349909) (lf 101715631349909)) (lf 3959873587) (lf 14966972619) (lf 69826572574823)) (node (node (lf 14966595743) (lf 16912449543) (lf 14966595743) (lf 14966595743)) (lf 1116994424628740264) (lf 120960977551514) (lf 69826438225983))) (node (node (node (lf 9739988966106397196292) (lf 3178801) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 100617059377319) (lf 12214730806) (lf 100617059377319) (lf 100617059377319)) (lf 175925887369248) (lf 6913040483)) (node (node (lf 29139004497941) (lf 3539301) (lf 29139004497941) (lf 29139004497941)) (lf 11611234469) (lf 129206509478091) (lf 136904835916005)) (node (node (lf 120407194837147) (lf 14630469637) (lf 120407194837147) (lf 120407194837147)) (lf 33538661834789) (lf 6107586627) (lf 62129722695729)) (node (node (lf 123705863938201) (lf 14630469649) (lf 123705863938201) (lf 123705863938201)) (lf 105015911276715) (lf 68725718556749) (lf 3252619))) (node (node (node (lf 1679493) (lf 3522875) (lf 1679493) (lf 1679493)) (node (lf 57727649128485) (lf 125358553464916) (lf 57727649128485) (lf 57727649128485)) (lf 55530505150531) (lf 59930162520101)) (node (node (lf 7822122132367603810436) (lf 3539313) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4228243499) (lf 6241787981) (lf 131407411962059)) (node (node (lf 6241361947) (lf 1032197) (lf 6241361947) (lf 6241361947)) (lf 846777897163456660) (lf 14295793812) (lf 25233924200)) (node (node (lf 12013838499) (lf 1032209) (lf 12013838499) (lf 12013838499)) (lf 68723570860085) (lf 139103322218701) (lf 3178765)))) (node (node (node (node (lf 1204357) (lf 3424537) (lf 1204357) (lf 1204357)) (node (lf 125905424130211) (lf 119858042454056) (lf 125905424130211) (lf 125905424130211)) (lf 1135011022429847708) (lf 123710025195679)) (node (node (lf 927837191354318982) (lf 3178833) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1400875) (lf 138553498501216) (lf 1400875) (lf 1400875)) (lf 13893165251) (lf 1062977070777794724)) (node (node (lf 13745439023113) (lf 3473789) (lf 13745439023113) (lf 13745439023113)) (lf 7583703085) (lf 6376005711) (lf 130307900350669)) (node (node (lf 2214846487) (lf 15033171975) (lf 2214846487) (lf 2214846487)) (lf 855784546461073558) (lf 104576584825608357357961290) (lf 14020088513050138345532))) (node (node (node (lf 1220741) (lf 3309863) (lf 1220741) (lf 1220741)) (node (lf 30239724216359) (lf 15704948788) (lf 30239724216359) (lf 30239724216359)) (lf 69823216672815) (lf 141302345490653)) (node (node (lf 3422773267) (lf 3277149) (lf 3422773267) (lf 3422773267)) (node (lf 3288703019) (lf 1917054) (lf 3288703019) (lf 3288703019)) (lf 15637979273) (lf 1071983720075411622)) (node (node (lf 828746454143238280) (lf 10200743941) (lf 828746454143238280) (lf 828746454143238280)) (lf 3959840787) (lf 16040845519) (lf 69826572574767)) (node (node (lf 12819095703) (lf 10200743953) (lf 12819095703) (lf 12819095703)) (lf 1531963) (lf 53332555817037) (lf 14093884496544365527102))) (node (node (node (lf 368657) (lf 3391797) (lf 368657) (lf 368657)) (node (lf 127005338427555) (lf 116560715481146) (lf 127005338427555) (lf 127005338427555)) (lf 5033746499) (lf 6913024035)) (node (node (lf 83418980732527781374738436) (lf 3457383) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12685025453) (lf 120410416439491) (lf 136904835915945)) (node (node (lf 102815008776339) (lf 15301640197) (lf 102815008776339) (lf 102815008776339)) (lf 1387141674136125460) (lf 5704933397) (lf 13577312605488242360368)) (node (node (lf 1335331) (lf 15301640209) (lf 1335331) (lf 1335331)) (lf 855787295844221098) (lf 123709890978005) (lf 3326211))) (node (node (node (lf 918828892453732484) (lf 3440961) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10920940892388331929608) (lf 136353669906516) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 11953940561512599404548) (lf 13134568226422340206628)) (node (node (lf 1237015) (lf 3539315) (lf 1237015) (lf 1237015)) (lf 7449600047) (lf 7315628109) (lf 1071986469458690250)) (node (node (lf 4093878293) (lf 1105937) (lf 4093878293) (lf 4093878293)) (lf 1396149973036711974) (lf 1818822) (lf 17181909176)) (node (node (lf 15235080355) (lf 100065759117336) (lf 15235080355) (lf 15235080355)) (lf 4094074909) (lf 9298167940976811344076) (lf 3293453)))) (node (node (node (node (lf 1335431) (lf 3277083) (lf 1335431) (lf 1335431)) (node (lf 99517413531813) (lf 15704850472) (lf 99517413531813) (lf 99517413531813)) (lf 4228341791) (lf 14967070879)) (node (node (lf 401425) (lf 3277139) (lf 401425) (lf 401425)) (node (lf 102816082665643) (lf 15301738596) (lf 102816082665643) (lf 102816082665643)) (lf 15503843527) (lf 61029808365607)) (node (node (lf 2214797333) (lf 3408255) (lf 2214797333) (lf 2214797333)) (lf 97318457409680) (lf 6375989319) (lf 139104127590605)) (node (node (lf 4228112411) (lf 15435874311) (lf 4228112411) (lf 4228112411)) (lf 101717107875993) (lf 104576584825607806998102042) (lf 141304224522429))) (node (node (node (lf 188423) (lf 3457321) (lf 188423) (lf 188423)) (node (lf 56628540137507) (lf 12080627764) (lf 56628540137507) (lf 56628540137507)) (lf 105015844192430) (lf 141302345490593)) (node (node (lf 12013707411) (lf 3375457) (lf 12013707411) (lf 12013707411)) (node (lf 3288703013) (lf 138555109113976) (lf 3288703013) (lf 3288703013)) (lf 127557309087880) (lf 57731273498665)) (node (node (lf 32437673631771) (lf 12080021509) (lf 32437673631771) (lf 32437673631771)) (lf 12148170899) (lf 62128917192781) (lf 131407411994831)) (node (node (lf 2214846493) (lf 12080021521) (lf 2214846493) (lf 2214846493)) (lf 94905178124558541550600218) (lf 68725718605909) (lf 17249042680))) (node (node (node (lf 630813) (lf 3359031) (lf 630813) (lf 630813)) (node (lf 8486285992611741450374) (lf 126456320278586) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 13356277955) (lf 15369789603)) (node (node (lf 99516339626131) (lf 3342701) (lf 99516339626131) (lf 99516339626131)) (lf 15906349229) (lf 981897982156300482) (lf 15638241449)) (node (node (lf 837756402579759250) (lf 1916933) (lf 837756402579759250) (lf 837756402579759250)) (lf 103916265447603) (lf 6241820741) (lf 1007667)) (node (node (lf 6644080675) (lf 1916945) (lf 6644080675) (lf 6644080675)) (lf 855786745484361882) (lf 121510733455565) (lf 3482023))) (node (node (node (lf 385055) (lf 3391811) (lf 385055) (lf 385055)) (node (lf 101716705222823) (lf 125358956118106) (lf 101716705222823) (lf 101716705222823)) (lf 117111747289283) (lf 128108474425541)) (node (node (lf 10256524826167014998022) (lf 3424633) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 11745452199) (lf 14832738507) (lf 1071985919098699946)) (node (node (lf 10537361557) (lf 11274616839) (lf 10537361557) (lf 10537361557)) (lf 11437260579116744491030) (lf 14899789974) (lf 8523849851)) (node (node (lf 1351717) (lf 123155503644696) (lf 1351717) (lf 1351717)) (lf 68723570810925) (lf 9298154428528259072156) (lf 3244303)))) (node (node (node (node (lf 1597603) (lf 3293473) (lf 1597603) (lf 1597603)) (node (lf 6641602578041397330052) (lf 11275321384) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 8523341879) (lf 53332690051153)) (node (node (lf 1450129) (lf 3473749) (lf 1450129) (lf 1450129)) (node (lf 129205167038635) (lf 15705358438) (lf 129205167038635) (lf 129205167038635)) (lf 15503777987) (lf 13208364209916567142438)) (node (node (lf 88520954929301) (lf 3539327) (lf 88520954929301) (lf 88520954929301)) (lf 3691421747) (lf 14027448519) (lf 1067481769849749676)) (node (node (lf 6375858207) (lf 917511) (lf 6375858207) (lf 6375858207)) (lf 136901614280873) (lf 122610245001371) (lf 140754468700348))) (node (node (node (lf 1237127) (lf 3244331) (lf 1237127) (lf 1237127)) (node (lf 88859811120685952352403462) (lf 123157516910646) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 4228358193) (lf 1153045214564941984)) (node (node (lf 801725406134829203) (lf 3391845) (lf 801725406134829203) (lf 801725406134829203)) (lf 7315234853) (lf 50033081294923) (lf 66528037642341)) (node (node (lf 50031738707987) (lf 12482723845) (lf 50031738707987) (lf 50031738707987)) (lf 12550824099) (lf 1008921229322190992) (lf 131407344681134)) (node (node (lf 6509830173) (lf 12482723857) (lf 6509830173) (lf 6509830173)) (lf 105016045559963) (lf 53332555767885) (lf 3187075))) (node (node (node (lf 1417361) (lf 3522871) (lf 1417361) (lf 1417361)) (node (lf 1384489) (lf 138550948364346) (lf 1384489) (lf 1384489)) (lf 15235342531) (lf 15772442819)) (node (node (lf 117108525703317) (lf 3408241) (lf 117108525703317) (lf 117108525703317)) (lf 3288719399) (lf 5167996997) (lf 131407546245323)) (node (node (lf 1286173) (lf 16643981317) (lf 1286173) (lf 1286173)) (lf 846777897163571364) (lf 12544200348022960848916) (lf 1666398938913718322)) (node (node (lf 3422904355) (lf 16643981329) (lf 3422904355) (lf 3422904355)) (lf 4094124061) (lf 139103053766813) (lf 3178761))) (node (node (node (lf 1433745) (lf 3162439) (lf 1433745) (lf 1433745)) (node (lf 128105521160357) (lf 136354072559706) (lf 128105521160357) (lf 128105521160357)) (lf 15369609413) (lf 130307766132933)) (node (node (lf 10671562903) (lf 3539321) (lf 10671562903) (lf 10671562903)) (lf 16040452263) (lf 15906513101) (lf 62129722662957)) (node (node (lf 12684894365) (lf 12214255623) (lf 12684894365) (lf 12684894365)) (lf 105015777091735) (lf 8120868889) (lf 8523833403)) (node (node (lf 29140078370853) (lf 10201464856) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021045) (lf 69825498701903) (lf 3178773))))) (node (node (node (node (node (lf 286739) (lf 3211543) (lf 286739) (lf 286739)) (node (lf 88255274378863047984037892) (lf 100066832859176) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 851282596235411612) (lf 12913288357932668928030)) (node (node (lf 1433759) (lf 3244363) (lf 1433759) (lf 1433759)) (node (lf 8560118005452542083208) (lf 15705309280) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 56630151012419) (lf 1062977070778040484)) (node (node (lf 6715326495144419672198) (lf 3391869) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 7583703087) (lf 1695823) (lf 13429734148748914294828)) (node (node (lf 8117414157133615939732) (lf 14228185172) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 855785096552530070) (lf 52233044189211) (lf 1711436586065690716))) (node (node (node (lf 303109) (lf 3162407) (lf 303109) (lf 303109)) (node (lf 1368103) (lf 123157382692916) (lf 1368103) (lf 1368103)) (lf 69823216705591) (lf 6510321697)) (node (node (lf 3422724115) (lf 3440987) (lf 3422724115) (lf 3422724115)) (node (lf 837765199746654370) (lf 1917040) (lf 837765199746654370) (lf 837765199746654370)) (lf 15638077639) (lf 1071984270166999206)) (node (node (lf 101715094446217) (lf 1187845) (lf 101715094446217) (lf 101715094446217)) (lf 3691405347) (lf 16040714443) (lf 62129856897103)) (node (node (lf 10671579287) (lf 16912539772) (lf 10671579287) (lf 10671579287)) (lf 1116994424628740248) (lf 122060489179290) (lf 1720444884832075870))) (node (node (node (lf 11342651529) (lf 3260721) (lf 11342651529) (lf 11342651529)) (node (lf 127005338443943) (lf 136351656640566) (lf 127005338443943) (lf 127005338443943)) (lf 1597507) (lf 6778806339)) (node (node (lf 46732801155093) (lf 3359079) (lf 46732801155093) (lf 46732801155093)) (lf 12684992683) (lf 120410282221763) (lf 15638257893)) (node (node (lf 102814874558611) (lf 14630821978) (lf 102814874558611) (lf 102814874558611)) (lf 33538661834773) (lf 6107586579) (lf 13577312605488510992464)) (node (node (lf 725166411895472272) (lf 14630920282) (lf 725166411895472272) (lf 725166411895472272)) (lf 105015911276699) (lf 68725718556701) (lf 3260675))) (node (node (node (lf 1417373) (lf 3350935) (lf 1417373) (lf 1417373)) (node (lf 10920688686960707141640) (lf 126458065109076) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 55531042021443) (lf 55531981545509)) (node (node (lf 7822230218758660702340) (lf 3359091) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 7449468971) (lf 7315529805) (lf 131407411962027)) (node (node (lf 2214830101) (lf 1089662) (lf 2214830101) (lf 2214830101)) (lf 1499191) (lf 120960574849172) (lf 141303956185273)) (node (node (lf 15235063971) (lf 1187966) (lf 15235063971) (lf 15235063971)) (lf 68723570860077) (lf 139103322218653) (lf 3195149)))) (node (node (node (node (lf 1335429) (lf 3162395) (lf 1335429) (lf 1335429)) (node (lf 99517413499043) (lf 123156577386536) (lf 99517413499043) (lf 99517413499043)) (lf 1135011022027194524) (lf 15101321423)) (node (node (lf 1187857) (lf 3211601) (lf 1187857) (lf 1187857)) (node (lf 1342097980676988962) (lf 15033417824) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 1630403) (lf 1892455)) (node (node (lf 1677910037) (lf 3539325) (lf 1677910037) (lf 1677910037)) (lf 7583703081) (lf 7449747535) (lf 130307900350637)) (node (node (lf 4228128799) (lf 15033491552) (lf 4228128799) (lf 4228128799)) (lf 101717107974313) (lf 104576584825608357357961242) (lf 1711436585126035516))) (node (node (node (lf 1351813) (lf 3375401) (lf 1351813) (lf 1351813)) (node (lf 56628003282983) (lf 12080513076) (lf 56628003282983) (lf 56628003282983)) (lf 69823216672799) (lf 123710025212065)) (node (node (lf 5570256915) (lf 3277151) (lf 5570256915) (lf 5570256915)) (node (lf 3020251173) (lf 16643981424) (lf 3020251173) (lf 3020251173)) (lf 127557309087940) (lf 1908841)) (node (node (lf 828750302635278472) (lf 10201636888) (lf 828750302635278472) (lf 828750302635278472)) (lf 12282405043) (lf 8781650092566125297862) (lf 69826438291535)) (node (node (lf 14966579351) (lf 10201735192) (lf 14966579351) (lf 14966579351)) (lf 94902964506261946789871642) (lf 68725987057755) (lf 1720444884026638398))) (node (node (node (lf 630801) (lf 3424565) (lf 630801) (lf 630801)) (node (lf 127005875298467) (lf 119859250413626) (lf 127005875298467) (lf 127005875298467)) (lf 5570617411) (lf 15504023779)) (node (node (lf 86321931657363) (lf 3539303) (lf 86321931657363) (lf 86321931657363)) (lf 15906250925) (lf 129206509461699) (lf 15638257833)) (node (node (lf 120407194820755) (lf 15301910628) (lf 120407194820755) (lf 120407194820755)) (lf 1387137825643986964) (lf 51132995625029) (lf 13577312604388730732592)) (node (node (lf 2617548835) (lf 15302008932) (lf 2617548835) (lf 2617548835)) (lf 855787295844221082) (lf 123709890977997) (lf 3350935))) (node (node (node (lf 253969) (lf 3473729) (lf 253969) (lf 253969)) (node (lf 10920940892388331913224) (lf 138552693194836) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 13758931139) (lf 13134550210374361710628)) (node (node (lf 30238247673875) (lf 3252619) (lf 30238247673875) (lf 30238247673875)) (lf 11879702699) (lf 100344827939109294114947140) (lf 1071986469458690218)) (node (node (lf 6241361941) (lf 1187975) (lf 6241361941) (lf 6241361941)) (lf 1396149973036711958) (lf 14899789974) (lf 16712007864)) (node (node (lf 12013887651) (lf 102264782405656) (lf 12013887651) (lf 12013887651)) (lf 8389107765) (lf 8265136760400524181660) (lf 3326221)))) (node (node (node (node (lf 1597575) (lf 3178785) (lf 1597575) (lf 1597575)) (node (lf 125905692598437) (lf 11275206696) (lf 125905692598437) (lf 125905692598437)) (lf 8523341883) (lf 1008928926708908190)) (node (node (lf 663569) (lf 3375445) (lf 663569) (lf 663569)) (node (lf 129204361732267) (lf 136354743648356) (lf 129204361732267) (lf 129204361732267)) (lf 1892551) (lf 13208364209916567371846)) (node (node (lf 1677893641) (lf 3441023) (lf 1677893641) (lf 1677893641)) (lf 97318457376912) (lf 7449731143) (lf 139104127590573)) (node (node (lf 6375596059) (lf 15436144742) (lf 6375596059) (lf 6375596059)) (lf 136901614297257) (lf 122610379350219) (lf 139104127525053))) (node (node (node (lf 319495) (lf 3522857) (lf 319495) (lf 319495)) (node (lf 56628540203047) (lf 102266795671606) (lf 56628540203047) (lf 56628540203047)) (lf 105015844192414) (lf 141302345474257)) (node (node (lf 10403111059) (lf 3490145) (lf 10403111059) (lf 10403111059)) (node (lf 4094042157) (lf 16644030584) (lf 4094042157) (lf 4094042157)) (lf 127557309071496) (lf 66528037642343)) (node (node (lf 50029859676187) (lf 12080685108) (lf 50029859676187) (lf 50029859676187)) (lf 12550856883) (lf 12396644407632502292496) (lf 131407411994799)) (node (node (lf 2214846489) (lf 12080783412) (lf 2214846489) (lf 2214846489)) (lf 94905178115550791936065562) (lf 51133398294557) (lf 17249042656))) (node (node (node (lf 630829) (lf 3408183) (lf 630829) (lf 630829)) (node (lf 8486322021408760414342) (lf 15704997946) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 13624713411) (lf 15772475619)) (node (node (lf 117108525670547) (lf 3285391) (lf 117108525670547) (lf 117108525670547)) (lf 8707709976289488486564) (lf 1053955576194228418) (lf 16712016041)) (node (node (lf 981871590655615122) (lf 1917061) (lf 981871590655615122) (lf 981871590655615122)) (lf 103916265447573) (lf 6241820693) (lf 811091)) (node (node (lf 2886000675) (lf 1917073) (lf 2886000675) (lf 2886000675)) (lf 1548349) (lf 139103053766869) (lf 3514795))) (node (node (node (lf 647215) (lf 3195205) (lf 647215) (lf 647215)) (node (lf 101716168335497) (lf 126458467762266) (lf 101716168335497) (lf 101716168335497)) (lf 125907840311491) (lf 128108474425509)) (node (node (lf 10256632915856606773254) (lf 3449251) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 12819226795) (lf 15906480331) (lf 1941613)) (node (node (lf 12684861595) (lf 11275395112) (lf 12684861595) (lf 12684861595)) (lf 101717107957927) (lf 14899789974) (lf 8389615707)) (node (node (lf 29139809902627) (lf 125354526933016) (lf 29139809902627) (lf 29139809902627)) (lf 68723570810909) (lf 9298167940976408625308) (lf 3260687)))) (node (node (node (node (lf 873787397950718084) (lf 3178789) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412490009117514285188) (lf 100067638165556) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 8523341871) (lf 53332690051105)) (node (node (lf 1712273) (lf 3490133) (lf 1712273) (lf 1712273)) (node (lf 102816082649251) (lf 15435956326) (lf 102816082649251) (lf 102816082649251)) (lf 15503843527) (lf 128108608643271)) (node (node (lf 101715094462613) (lf 57349) (lf 101715094462613) (lf 101715094462613)) (lf 3959857203) (lf 14966989007) (lf 1135037413930401964)) (node (node (lf 10805829787) (lf 1106032) (lf 10805829787) (lf 10805829787)) (lf 136901614280857) (lf 122060556427466) (lf 139104060407996))) (node (node (node (lf 1368199) (lf 3260715) (lf 1368199) (lf 1368199)) (node (lf 96218610196643) (lf 125356540198966) (lf 96218610196643) (lf 96218610196643)) (lf 175926021685296) (lf 1153045214564843680)) (node (node (lf 1220629) (lf 3424613) (lf 1220629) (lf 1220629)) (lf 7315365933) (lf 1486230763086635074) (lf 62129454227497)) (node (node (lf 10404224882845128286226) (lf 12483338298) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12550824083) (lf 6107603027) (lf 131407076245678)) (node (node (lf 6509830169) (lf 12483436602) (lf 6509830169) (lf 6509830169)) (lf 103916399648939) (lf 68725987057749) (lf 3195139))) (node (node (node (lf 1679505) (lf 3359035) (lf 1679505) (lf 1679505)) (node (lf 26940786663461) (lf 12483280954) (lf 26940786663461) (lf 26940786663461)) (lf 15235375299) (lf 15772442787)) (node (node (lf 117110136316053) (lf 3441009) (lf 117110136316053) (lf 117110136316053)) (lf 4228259887) (lf 6241755211) (lf 131407546245291)) (node (node (lf 2214830107) (lf 16644087928) (lf 2214830107) (lf 2214830107)) (lf 846777897163571348) (lf 121510330671253) (lf 1859763)) (node (node (lf 6644129827) (lf 16644186232) (lf 6644129827) (lf 6644129827)) (lf 8389107771) (lf 123709890928845) (lf 3211529))) (node (node (node (lf 1695889) (lf 3211591) (lf 1695889) (lf 1695889)) (node (lf 101716705222793) (lf 138553095848026) (lf 101716705222793) (lf 101716705222793)) (lf 15369674949) (lf 130307766132901)) (node (node (lf 12282175639) (lf 3187075) (lf 12282175639) (lf 12282175639)) (lf 16040583343) (lf 14832738501) (lf 68727060930637)) (node (node (lf 14832378013) (lf 12214919222) (lf 14832378013) (lf 14832378013)) (lf 101717107859607) (lf 8120967193) (lf 8255135803)) (node (node (lf 55528357437477) (lf 136349643374616) (lf 55528357437477) (lf 55528357437477)) (lf 139100906021037) (lf 69825498701855) (lf 3195157))))) (node (node (node (node (node (lf 548899) (lf 3227927) (lf 548899) (lf 548899)) (node (lf 95119098552483) (lf 102265856147496) (lf 95119098552483) (lf 95119098552483)) (lf 1135011022429913260) (lf 15101321435)) (node (node (lf 1695903) (lf 3342667) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034123400) (lf 15033303136) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1468216364241534982) (lf 1044961022799544484)) (node (node (lf 1253401) (lf 3416479) (lf 1253401) (lf 1253401)) (lf 3288703017) (lf 5436465227) (lf 13429788193594314162220)) (node (node (lf 1302559) (lf 14630469639) (lf 1302559) (lf 1302559)) (lf 828762948696850582) (lf 51133398278171) (lf 1711436586065690684))) (node (node (node (lf 565253) (lf 3211559) (lf 565253) (lf 565253)) (node (lf 30239321546787) (lf 125356405981236) (lf 30239321546787) (lf 30239321546787)) (lf 69823216705583) (lf 53332555735073)) (node (node (lf 1812127763) (lf 3490139) (lf 1812127763) (lf 1812127763)) (node (lf 1053937981860438178) (lf 16644915320) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 15637995657) (lf 1044962122311188646)) (node (node (lf 720660063086346376) (lf 1089553) (lf 720660063086346376) (lf 720660063086346376)) (lf 3691405331) (lf 14966972615) (lf 62129856897071)) (node (node (lf 12819095707) (lf 1032199) (lf 12819095707) (lf 12819095707)) (lf 1116994424628641944) (lf 1810525) (lf 1720444884832075838))) (node (node (node (lf 6198790635083801870468) (lf 3309873) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005875314855) (lf 138550679928886) (lf 127005875314855) (lf 127005875314855)) (lf 4765294659) (lf 6778806307)) (node (node (lf 46732801187861) (lf 3408231) (lf 46732801187861) (lf 46732801187861)) (lf 15906218155) (lf 129206375243971) (lf 128108608659625)) (node (node (lf 120407060603027) (lf 15033171973) (lf 120407060603027) (lf 120407060603027)) (lf 29140480991253) (lf 12470404363979179180050) (lf 13577312605488510992432)) (node (node (lf 1008894837821505680) (lf 15033171985) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 105015911211163) (lf 105180088500219139439820828) (lf 3285391))) (node (node (node (lf 1679517) (lf 3375425) (lf 1679517) (lf 1679517)) (node (lf 10920940892388331929636) (lf 15705210964) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 55531042086981) (lf 59930162274341)) (node (node (lf 7822230220957683957892) (lf 3391859) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 4228243495) (lf 6241755205) (lf 131407411765419)) (node (node (lf 4093911069) (lf 139271) (lf 4093911069) (lf 4093911069)) (lf 34638307581975) (lf 120960574849172) (lf 17181909224)) (node (node (lf 11476983971) (lf 92369177608216) (lf 11476983971) (lf 11476983971)) (lf 68723570860061) (lf 139103053717709) (lf 3244301)))) (node (node (node (node (lf 1597573) (lf 3195163) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 125355600674856) (lf 125905692565667) (lf 125905692565667)) (lf 1564735) (lf 15101321375)) (node (node (lf 139273) (lf 3244369) (lf 139273) (lf 139273)) (node (lf 1342104577880973346) (lf 126459138850916) (lf 1342104577880973346) (lf 1342104577880973346)) (lf 15503777987) (lf 57731273482279)) (node (node (lf 18143619768329) (lf 3359103) (lf 18143619768329) (lf 18143619768329)) (lf 91882494582086001678942224) (lf 5302214727) (lf 139104127639757)) (node (node (lf 6375612447) (lf 15301640199) (lf 6375612447) (lf 6375612447)) (lf 101717107974297) (lf 104576584825608357357895706) (lf 141304224653533))) (node (node (node (lf 1613957) (lf 3408169) (lf 1613957) (lf 1613957)) (node (lf 56628540153895) (lf 136351522422836) (lf 56628540153895) (lf 56628540153895)) (lf 105015911309487) (lf 141302345490641)) (node (node (lf 10134659219) (lf 3318163) (lf 10134659219) (lf 10134659219)) (node (lf 4094009387) (lf 16912449648) (lf 4094009387) (lf 4094009387)) (lf 114362498449544) (lf 62129454243941)) (node (node (lf 828750302635262088) (lf 11274616837) (lf 828750302635262088) (lf 828750302635262088)) (lf 12550840499) (lf 1712209) (lf 69826438291503)) (node (node (lf 14966841503) (lf 11274616849) (lf 14966841503) (lf 14966841503)) (lf 94905178124558541550665770) (lf 53332555816989) (lf 14093884496544365527102))) (node (node (node (lf 368645) (lf 3473717) (lf 368645) (lf 368645)) (node (lf 127005875364007) (lf 123157785346106) (lf 127005875364007) (lf 127005875364007)) (lf 6644392003) (lf 15772459235)) (node (node (lf 99516071190675) (lf 3195245) (lf 99516071190675) (lf 99516071190675)) (lf 12684992677) (lf 129207314800843) (lf 16712016101)) (node (node (lf 120409073901723) (lf 15435874309) (lf 120409073901723) (lf 120409073901723)) (lf 11363464594523139899412) (lf 51132995624981) (lf 1007715)) (node (node (lf 2885984291) (lf 15435874321) (lf 2885984291) (lf 2885984291)) (lf 855787295844155546) (lf 139103322218715) (lf 3416479))) (node (node (node (lf 385041) (lf 3522881) (lf 385041) (lf 385041)) (node (lf 92919941079177) (lf 14228111444) (lf 92919941079177) (lf 92919941079177)) (lf 14295802051) (lf 13134568226422339960868)) (node (node (lf 30238650343447) (lf 3375481) (lf 30238650343447) (lf 30238650343447)) (lf 11879702695) (lf 14027432139) (lf 1071986469458493610)) (node (node (lf 6241624093) (lf 10200743943) (lf 6241624093) (lf 6241624093)) (lf 1396146124410372118) (lf 1818774) (lf 140754200363192)) (node (node (lf 15235113123) (lf 116558433779736) (lf 15235113123) (lf 15235113123)) (lf 8389107757) (lf 9298167940976811344028) (lf 3162383)))) (node (node (node (node (lf 1335443) (lf 3211553) (lf 1335443) (lf 1335443)) (node (lf 125906229469349) (lf 136350717116456) (lf 125906229469349) (lf 125906229469349)) (lf 4228309039) (lf 1843297)) (node (node (lf 1187977) (lf 3391829) (lf 1187977) (lf 1187977)) (node (lf 102815948431523) (lf 138553766936676) (lf 102815948431523) (lf 102815948431523)) (lf 13893165251) (lf 13208364209916567371814)) (node (node (lf 2214797321) (lf 3473791) (lf 2214797321) (lf 2214797321)) (lf 97318323159184) (lf 7449862223) (lf 1135037413930598604)) (node (node (lf 4228112407) (lf 1916935) (lf 4228112407) (lf 4228112407)) (lf 136901614297241) (lf 122610379350171) (lf 140754468831452))) (node (node (node (lf 581639) (lf 3162411) (lf 581639) (lf 581639)) (node (lf 88858040197222780681601030) (lf 116560447045686) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 105015844126878) (lf 1153045214564942032)) (node (node (lf 12013723795) (lf 3514795) (lf 12013723795) (lf 12013723795)) (node (lf 7315267629) (lf 16912466044) (lf 7315267629) (lf 7315267629)) (lf 1663051) (lf 62129454243881)) (node (node (lf 50031738724379) (lf 12214255621) (lf 50031738724379) (lf 50031738724379)) (lf 12282388643) (lf 15101206735) (lf 131407344877774)) (node (node (lf 6509830175) (lf 12214255633) (lf 6509830175) (lf 6509830175)) (lf 94905178124557991190806554) (lf 68725718605901) (lf 17249009888))) (node (node (node (lf 9887797121271134814212) (lf 3424567) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8486322024707362447494) (lf 12483166266) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 15235326147) (lf 15504007363)) (node (node (lf 117110136283283) (lf 3342703) (lf 117110136283283) (lf 117110136283283)) (lf 1433647) (lf 1679437) (lf 1117020816129425576)) (node (node (lf 981886983952629915) (lf 917509) (lf 981886983952629915) (lf 981886983952629915)) (lf 101716973625493) (lf 5704818709) (lf 811059)) (node (node (lf 3422871587) (lf 917521) (lf 3422871587) (lf 3422871587)) (lf 4094124085) (lf 121510733455517) (lf 3547567))) (node (node (node (lf 9961593105864873607174) (lf 3227973) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128105521160359) (lf 15705260122) (lf 128105521160359) (lf 128105521160359)) (lf 125908377182403) (lf 130307497681061)) (node (node (lf 100615582834835) (lf 3473785) (lf 100615582834835) (lf 100615582834835)) (lf 16040452267) (lf 14027432133) (lf 68727060930661)) (node (node (lf 14832345243) (lf 12080021511) (lf 14832345243) (lf 14832345243)) (lf 101717107957911) (lf 8120967253) (lf 8389615675)) (node (node (lf 55528088969251) (lf 126454038577176) (lf 55528088969251) (lf 55528088969251)) (lf 103916399665325) (lf 1826911) (lf 3293455)))) (node (node (node (node (lf 1089541) (lf 3195173) (lf 1089541) (lf 1089541)) (node (lf 8412526037914533249156) (lf 102266661453876) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 8523341855) (lf 6510338129)) (node (node (lf 1204243) (lf 3178841) (lf 1204243) (lf 1204243)) (node (lf 129204361715875) (lf 136354877866086) (lf 129204361715875) (lf 129204361715875)) (lf 14027382981) (lf 128108608643239)) (node (node (lf 101715094462601) (lf 1105925) (lf 101715094462601) (lf 101715094462601)) (lf 3557187619) (lf 16040730831) (lf 1135037413527748780)) (node (node (lf 10805829783) (lf 16643981319) (lf 10805829783) (lf 10805829783)) (lf 136901614182553) (lf 122060556427418) (lf 1153060608667254972))) (node (node (node (lf 1630343) (lf 3309867) (lf 1630343) (lf 1630343)) (node (lf 100616656707747) (lf 126456051843126) (lf 100616656707747) (lf 100616656707747)) (lf 175926021685280) (lf 1153045214430625952)) (node (node (lf 29138736029715) (lf 3457381) (lf 29138736029715) (lf 29138736029715)) (lf 90673421238059478307651620) (lf 113813212455107) (lf 66527500738601)) (node (node (lf 10404368998033204142098) (lf 14227767301) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 6863008549520194945170) (lf 5704933443) (lf 62129856946257)) (node (node (lf 87046200935750735069642768) (lf 14227767313) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 103916399648923) (lf 68725987057741) (lf 3219847))) (node (node (node (lf 1286277) (lf 3391803) (lf 1286277) (lf 1286277)) (node (lf 57727112241189) (lf 119860995244116) (lf 57727112241189) (lf 57727112241189)) (lf 1017924579749298371) (lf 8634112179769926238370)) (node (node (lf 117110136348821) (lf 3457393) (lf 117110136348821) (lf 117110136348821)) (lf 7449485359) (lf 7315497035) (lf 130307900334251)) (node (node (lf 1946378261) (lf 16912449541) (lf 1946378261) (lf 1946378261)) (lf 828761849185206420) (lf 14765695172) (lf 1851570)) (node (node (lf 11208532131) (lf 16912449553) (lf 11208532131) (lf 11208532131)) (lf 33539064504365) (lf 139103322218709) (lf 3227913))) (node (node (node (lf 1302663) (lf 3227975) (lf 1302663) (lf 1302663)) (node (lf 6789194545579406164104) (lf 14630764634) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 125908377247941) (lf 128108474179749)) (node (node (lf 10671546515) (lf 3219847) (lf 10671546515) (lf 10671546515)) (lf 8781505959783715651750) (lf 15906480325) (lf 68727060930605)) (node (node (lf 12684861589) (lf 12482723847) (lf 12684861589) (lf 12684861589)) (lf 105015642841239) (lf 189124053827608) (lf 13946306041455445753914)) (node (node (lf 55528894308389) (lf 138548666662936) (lf 55528894308389) (lf 55528894308389)) (lf 139100906021021) (lf 69825364451407) (lf 3227925))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2eee08880eb1776106c4b14bbb92c62eec499831b17c70094011856f0bee2f8a5ddcbbb184f2da44a74bbb984a24bc5dd890f12ae1f64186886708813096013802517321ab436886cb12ae252c4a787230c861e9c48787d9117219b2611c5fb0f59214e5f4892f0ea60094010822f06d6214c3ec882d17732ee41344b85804e00945c24c2188fa1a0a60fcad3109930763918c1b8c861a5260cc6430d31305e32187230d5e1a5a60ac2470d49304e013802500421dac3b383950d5a1b24367892f12ae253c4a5830d0c8609b43368c11917620ba607c4950d45303617c808a9817120c34a4c0987221daa603cc0310d1301628687a497b7009401086ad0daa2f6a601c90710952fce5f987a49803181c2b748bb920e22ea5ffcacd0e462e52561c6ad0d621ae44a58ac3125d2ff624a857297f711e42af4bf990a624444334bf7804e00942b8856f092a17dc315894f0f52157c487847d0fb2252c45c86b117092fae5b48bea97eb1f444794bf397262b325f8c843101b23f44064bef91e623d44354bed924a007c2bd857d127e251c2ef855f0ac211e43cd879702fe0b4c0354beb929e1b54117892e97d31b545cc4be78f52145c3d347f180ee04fc3f8880f91fe203a5f2c6f70d5e2d6a5f1c34d17bf2f7c4244be189a2168a5efc7d9121e1ea25eec3fb07992f6e134892e97b323dc5ebcb370d2d2f5623f806a97a70cb41c8838497a30f743c448338fa620ca5e7c75b109224444724bcd8c22133c2d24bcb8ee61de44af89430b9e2f26303859e978f11cc2af4bc58e2a01aa5e1c49b0ae92f063c48bbf91e22ef64838904969709a45a5890e97771e9c391895697731adc4ab4bb7804a008c18d834d06d62ed6577884897671f3c4634bb18bf21ea25d7c5f70add2e0e5c18832975b1c843524bab89a216925d4c5cb0b3d2e9e3eb8850974b1f6448787a6974723c45d0c90710960d3244ec32d071a0e1a3eac7d511392e7e3e788bb0cd92e763d8876a9737120c2b8489b917e238444d4897920e225a5ccc39b0ed92e5e595884e972b1e9c5c9c8ef172324444874b8f8dee252a5c6cb5f11dd2e2e47988f511b92e263e3813e970f16b43c44b858c8619b25c1c8e111ed2e063dd883705192dfe19c8337003920a6476882896fb0ebc42ec7d910b92dee19a838b124a247c218842f01152de6012802306992dde23e84b496eb0d344994b738d861d9a5b8c7090f312dbe24a86a696db1fcc43fc8ed10fd2cfe03b87f10f7f1efc41c828c907b2cfc42547c790261f1c41e828c96d70cb41c8838696d312542b84b6791aa20f25b2c31d07c60d225b1c31b045e0d345b0c69910922d7e48888c496bb13f40354b5b8c8619aa5accaf901ae15825a4c4f316912d5e18d890f122a1f643e8884910ce215c1a5843f02120db25a9c52916a52d5615186f296a70bf40454b518cb20072582cb0515092d3e27a85a2969b1abc3a7830d045e07fc34b8267118a2d2e488882c969313d43cb4b47877e167a5a2c293079d2d0e329875e968322ec59fc90711e12cf64f980c514492cee1b586971673216459bc8e111952c2e0f98688960b2c145464b07816e1d7a582cb0f15162c1458382a105460a6c4e4898d12921de45858a7109a2133c264801d011601ac0a8833d0bb62cca59ac18307992cce1e68b31835e167a597c1510b3d2cb647b866916571f4c45f4b29845e0daa582cb0705420a6c4e4898d12922c1454687730ef22a2c538814f02a205240458af915d201ac37585d90a561672593c5010dd52c9634a8b23890615aa584c6df0ebd2c16583829b160a27244a485a3151a1dcc5458b090bb601aa590c6550ebd2c7e36a876696371a2434186d104352bd6004820115e92c262ec85a2960f27244a48b0716121d741e88b1b151a1dcc3bc8a8b14e20ffc1fe85a3163b17640354b1b960e2c243ae83d116162a32584cb0915192c661ff8ae896132c1c4e4898d12921dcc3bc8a8b14e22c242688b0b07a22c5e19d833d00392c2e3b98a8b07fe2c2a584c6f115d2176c2d14b07939225245838175151a1dcc5858a8b15d22c22586c6ed0de60b4c27a806a960f2c1c5864b1588c2158a589c48d0ae12c364a4898d161a0cec00e8b05139225240a48afb15d22a2c587c77315192c364a4898d15f227241e581a7161a1bb437984f5161e00745828149099e01ac04582d116230be40f84b0f89a22c12586c1a7139226344a482fd011614945468b090ee61de45458a7102922ba2585c9c912921dcc3bc8a8b14e20ff4264806a961326344a486f10cb6197400e8b0782a22c165388b038ef22a32580c7f10fcb015c3df87e495ff1eec0608afd8f72002257dc65b09a21bc257cc65b0cba007257bc00915eb015c3dc88fd0fc52bce1b58af191de2bbe488885295db1aec3354aeb80ee14d43f788fd11152ba6388870f00d52b9e3ae8ac895cb10943d34ae38dee2b861f6878695bf12542b5448b89162b76265845e95b708cc11a8ad9801201dc3de88ff0fe12b5e3f8807695ab1e14569c7d112112b4622b84550dd52b3e07e8570959b1ad43b14acb892a2b2612386a6958f1aec3b14ac581ba158a561c47d1583085c3434abf94521ad45164abd94ca1ad45344abb95762a5454f86af15592aee55d8a8f0d6a2a4a55dc6b10d762a7255cc02b016205cc0a9807900d5) (q (ReplayFast.packedGroup 6 0x15dc4ee8c9f0ed9333e39187a5121e1f644778ccf136a334c56689dc99a70e74668c5791359333e39187a5122a1f44464890f0fb223bc424809b012e0c6c56689dd193e3334112822f13620e7c14189ad03e632e6062834c993f1ab436786d5139a26c43218bb3845e1a5a3d5c9e5138217dc2d3862b0c0e271429e8779197227743b58767198227443d589b50d9e2ecc36a89b0976727644e889cd0c861ab43918c9f13720c6c117875b0d2e2ecc4734c9f8e46027404b8397135a03143d2890f122a1f643e888951192156c64f8694999b106c6128ccb86d6332648a8cc791ea215a3d5cc09073626e44d887ab0d9e27323d5c22f08361ab43bc864313b21c8c3d58697198b2454661c8f5119133063648766997332e44f24cbf8e121baa65cc607138a1de44e0853d196217dc2d38cb90fb22284487858d0b1630943d287a9026212dc4dc8721081e10544de8335079a1e544ec8cbd8e4627444ea86550dd532ee3ec890f184932e665a88ef112a027404c80970ec61ab425984b50ad2118409380bd0ab532de07e812c996b15ec4d64cb380b224a407e810101c532c602e80590bea181c2f94caf8c9e2752656c0170032197a655caf913a92d464b689290cae2d42654c64d0ebd329e1ea8788994b07fc1a84ca3845e3286186826a993f118424184ae993b07bc3af4c9b861a1d1a64cc7210d29325e04d8097072a314a64ac3d50f39324e1cd876899232d043354c8f849a1aaa646c24d0d4d322e2e7879a991313542ce4c8789aa1692642c415176121be32f875e8faf1f5c4374c8386460db2569cad31179320604d8097072a0a2263fc5a70ac931f61b58c7b84ba10f263cc41106d931de37a879c98eb08bc34c4c7386620ccc00e4c7187aa0d6a3dec8ff0f7931be0de844296032c0403b4c6d85720acc2214c6b86360db2634c1b708321102633c39b05113196061834a98c70f5c21f4c61863a0f5c1a44c5f8d9a1a8a62ec24707151f8e3f1805695fb17dc2fc8afc95ab2b544794afd8b3a27123ddc7bb15f9316e1f6878898b303141a54c57882a1eaa204c45509e21202203c40900ca101a62ac0b70209314e123828698a32d242694c4f89fa1202626c951129a312e3268686963b176c58e4bdb89261a8a425cbdb109531263168126988f036c2f0856690a323dc3b147f990a21fe43b14c4588e21a1a621c7791849310611e8284987f08fc1c34c3d8c1a30ee2488572987308943554c378942158a61ac5df186711f42b34bcb859e01aa45fc04502551f4e20d87a68f9f1e6c3cc85db15d11f0e1ce876a8003256c3e187530e9e009c012802300021ab43e98933069a212c3e7884e8fa7256c5e580008f9f1f3c3e9882f117e19b44ab894b0d861b444a78c05125d00064ad80010ed92ede32a86a28003256c000892b073a0e5c1cf8933126e24bc4b1841b12a62edc112822f129e30c632a8b6e985f1e14613cb9112052fae3918ba497b7241c41747c392b6309c5ed893301d61db4356802500461b3c36487c31296253c1128beb170a24dc45f83870fa60c64427834c984f00044958bdb126603ac0128023072e24dc18d834d10921f644878c26985b0c3420d843c984f15bc2fb8963184b106c3d44c05804a008435b8c0498270b3c1af4c05861a09b25fbcb5f11712f6e000892b073a1db45e5c0eb179624dc5b582250f871ab436786c90f862f6a5ddcbbb129d2f2e000892b073a1db435680eb004a00845f48beb0d9e1b245e5892e97db18842204bcb84d21f0e4a787c312952eee5c2894a9773089434d4b758c9e1d7a5acc50b18092b0e24a84b28ff31f5c47d47cd80ee1f343fc492387c60ec248ec75d0dd9214e0a885a486cf0c6c1a640f587221db2000c107124a007c00080f512b615ec2be893f128e258c5e5877b0ee61de449d895f1286254c2ea8151029215840708ae904cb0fec3ce40f581d600045b4894f020e009401080f50ece304c13286ad0daa1b3c49b892f12960d9c13487c398222e12132c76b0ece304c36a893710a60e8207ac925123e007c4b1877b0ef203d449d894312a6103c20d89370ae215bc19a85270c261d7c1c5808b15f20bcc0cbc15107a503d65b4894f0ea6247c0128023003e1dec3b987791276257c4a189530f62255c4a385710ade1c8c2bc848d0bee1eb449f8b17121e17543af87d916b221245ba400184ca256c07589630afa251c0008bb917da257c07589630af624fc08885710ade12542fb894f0f52243c3ec886711de10fc3b183ed0d6224cc4a58ac30c9e254a000c0eb124a247c49180250042000448e840f032e106c20e841501ea24dc49d8807066a1f0c2b8856f07161fcc29384950bee183c1128077129e022c39682430f4a24bc48d86b904d220d63eb88349773256c4b1857d128e15ec5fb893e975f1cb43d24b7b91ea20c2132cbbb126e03ac000891d1772065c07a88070f861fcc4b1840f17a624cc491891d083a105403b893b0a0a0cd45bd8385044a0e5449782650fb2243c5d787a50e5a309a132c02500460084416884904ca10ec1a84bb992c630ac4978bb9184d2f8e0d782f9086d2ee66128933004a00845f1831d0ae212442b7893b16f617dc3d4890f0fb220b41128bb898570e54614c6d50ed930965b583910eda1ab41128025004230944978269105a1f644878baf0f51) (ReplayFast.packedGroup 6 0x1eac4798d1a9a6f24a44b68c730ebd23ce69889e119b627944dc87730e461d8c47988f5122a1f4a698c1150b9e17544e48d2f8aee2702690c64116a2350c4e84cab86da1d4c3d3490f80f225b40828c550be702d41e6437d99561d7a08ac7ab013a026402c805d138a0df44e681150bda17cc31e8d310f261e3c4ec89e513ba1aec3bc8d2f1a7a01f402e8723197a274469b84d2822b1eac4e2837d139a34842ef89c9022a27744ec89e50d761de42fc8adf13a2190c391890e9a2f2e4c3d24b259a761ea2584c33f0ebd243e3d2891511ea232459248df9a2e15ba08ac9e51a42177c4e48d4706fa04544ec483181d615ba08ac9c50bf21de44e688df07aa04544dc841b184a243c48888670ed610fc21e81bd061a26b41cf89b0822b30243b58767136a0e5c1ca86ad135a26c40de830d03fe110c43588f510622134136811506a1237e4e285f90ef2273402d805d0f321bd438d88df081e106c20a89b9137a0cd458483ca91bf027404b8cc113a21abc3918d450f52120c48b88e111be1d1c1868d4b93621b542594d4999ea26b26a3cd210bbe27241be89cd138a1eac3c989e513b21de42fc8d2f0ad6120c66b8d458d5e307466287a89a430df46a28d471a4227726a3c9cd13b21abc66b4cbd8e4232f26a2c7ab138a27843ba837d139a169c69089dd13b227942b586f709061e1448488f51192307466b4d438e461a52690c37d139a27842d389c50eea2b544ec437d86fa279258dcbd110af2efc3b1437d9636016402e85f1138a27843d585a706fa1eac04e80990f6618f21bec56f13b21dd41be89bd1a4203ac4ec877510ae26e419a8b7513a9215e4818911121e242447a885708360dc43d382250e421c8c4ea89d10c9e350636186a486fb03ac20a8bd11212240c47a891110ae243c3d387210e4627544e8864f0d861a943b6822506fa0dc44dc4d3f8d9e2dda69cc72313b132fe3568b76969b103c20d841516992c6e4ec8cbf0f262c6c4ee89c50f5627943bc8cdb1a5e34e436289d10e4634f63d38d3b97261d8a69cc09d012e12cc24a8bff13a1336e04e80970d5a1ad466d84b29a5f103c6974d37893615aa697c07900b2106c20a89b9137a0cd41e68155016a15ba65fcd2f138a1eac04e809900b201742d3863d0bda27645bb86ad197e1b144e84cbf813a026431e89c913ca1c8c04e80970ef217e43d28915122623d448388c9114611f425784830d2a19043aa858b13aa12dc65f4b1b9a5e2c6c4ea4d35922e1d2c699c8e111bd34c63d8863c963701ec02d892900fa0174384864f0dda1bac269801b08aa0a9468e8b1a962f2c5c1524d2f813a025c69789d10d8a2b0a697c07b00fa1a3439e4d2d86661d7a695c9b1073226d2694c4150f4d349e1eb831d069534963ab836a8fe71fcc03b4d2399920db245ac8b71169348662d89d5136a347e3278d1d865e1d7a68dcadf13a1346600c8151190d1f463e880bd109a0d2a68bc0eb06d934562688afb07921692680c6f70cd133c63a7869899df1bd43424cbb877a1bc264fc77707c61e225e8c77717a12dde04e809716ed1f663a9836a8f57340467789b919e227844f287ab0bee169c3ec89dd0ee6276456a8c9f13992b5656386f715a9327e3b98cbb013a025c47787630d5a2dda3ecc9b90ee61d9c3568c9f0ae2120c3ec89cd0d861b444ec89d113621c8c11787a5198a1a6a3ecc773184a243c3ec89030f0a344e37b89d89a1f190c63a4c9f8ece26e43b980eb1a1e27343b98cd513b2274437b87230f0a327c688cb5f1205343e35686c30da227644e889b10e4608bc3d289150fa2215c464836f0eae1a5a686c78903fe342e4868ba7069134066778cf10bee169c03e80790c5618542cb8d009a131d14683c90f1a0b244446c4d019a022782681c73d0dd534064dc89e50ee601ec03c8439184a243c3ec89030f120f541f683dd136a26f467fc32f079933f6613878899f71e1467ccc270f4933be67789d899ef2b543b14cef99e227844f287ab0bee169c3b98cf712061f6448787a50e4633bc4e84cf78f0a1bdc4e689d50c9e316c3af832d136933d604c809719e703f41cb812c99e31eac03e80790baa177c30a4cef813a025c4b68929092a2da4257810108de33b600e8b5119d70cdc3af4ce98afa26b25aac65d16a92e6e0758b9a99cf0c6c1a44c9989063262672c0bd1629338e06b836087470e8c06e83a699c332b43af4ccf83fe2d6a3d5c7ab13b132c60ff866c8dcb1b941e94b4d937a26e419a83cc8f5732c43d589c900ba01642f68595169a26e44e08cd913ca17dc04e809700fa01ec4b6805d125233544e8873d0e46275466789cd0d5e190c6708481095e120c2b4869511921f4448a87a50f5a1dec20789bd066a1d7c1c2838b0cba0e541294ce180f6016c00d865b0de61d7c19a82a499bf09743a34ccf80f6016c384864f0de21d7c19a833705492d364f289c10bee333c2bb89dd13ca1dec4de89d50e9e270404c809700fa01ec4b6892919aa274439e87230af226b466f8569091a04b458b839d073e1d7c4da89b10c9e2d344e64cdf813a025c02e8929095e12cc23086ad193e1b3c46289cd09021f6456888b919bb1bd43344cdb892a27425b6c48716da01da667cccf19b315dc4ee4ccf999e335e4e88cd5813a025c669c4950d9212ca667c7230f4a24543e888c9199e))) (q (q (ReplayFast.packedGroup 6 0x80a102c025040908e601a8238846f00d411b423b806a08ea243c037090d122601b848888d7009c2354469804e11a2021c0950a69008601080428193008c0644e1f8ee62b8270ec7730f4d386e367876c8583026c1604c978d96325a627c02f189d315601d8c548a77027429d40e180560382072c02b01c9038e01580e281cf00ac073431581360c5218bc09b062d071604c81c4839302640e440478072011a5a9c03f16a5041601d810484af00f412b4251807a0942074c02b01d10c4e04d8312844700b411141c78132071a12ac03d04a9096601e825884a700f41294481805e1202110c02d04410876016821c843f00b410f421b805a086a6e6c02b1b9931ce2788c72881300bc20447b98c8619243258009040a1ee447e881c9c331d5c19282030cd50b0616083129c2f0cd46cf4e15837a10fa709c1830bea3846034840c9c1f133c2ce4e0d8c221672705c49d0d55382668387a68f9f1f3c5334e07899e195439986ea9c0b12442b54e038bee18e2700c045025d37fe37085a29bfb0d24426c8f5109937ee10a86849bf312542564df788f61a2a6fac90511e137ce0d483cc9be32ba43cc4def85360f2a3f7c7ef00ed37b616382a69bd717046f4c3f50f11379e17582e906d537962168de38bfa1ea2061c0c307ea0d2a6f0c16d06951fae02b88af0fd5377e2d68a5e9b4f369c3a24ddd8da21db26edc7730f0d37663218a628f7b1ef40044dd78bee15d26eac4830ae5247648e83ca90ef23b443b4dd38e421c8c5328d5714cd374616e82db06d5373e05e834a90eb23fc43a4dcd816205cc0734dcb8b4e1e726e4c1e903ce0f2a6e3c7750b5a1e12482c907120a1e1a6e2c2c30795370e366876c9b8308cc32586969b7f0a8c1e54dbd865e0f2a6ddc4610cd936e60f983489b6f11c434145f3867a17ca6dac5f70ad536ce246856a9b63120c29784ae9b5f1b443b44dad8ee61bdc3c34d058dee36a2462cd0511891dbe36a876e9b5714bc2594da98e8e369e3c38bbd11b5369623d86829b470f4c1e5817516191c6637a874c8e2f1c5c034871890f723f443d4da18cd619bc32284689b3f091c1c148c991ea232434b4d9d8d7a326a6cdc323084a0ec26ccc24d0715365e03380650e3536562ea879b1b27167c2ce82d302ea2d24035449389261a9a684c1ab086b06bc2b74433886a02142194c8d9a122b92470c6591919232e34d87d99192232c47a88e1122a21643ec87a69b2328345438a8d149e363e18684150879363641e83489b1717a42f3806a9b13178c2f2806a9b0f09ec13c84b49b0b019c03484049b0704b46c0c4a70ae135fe0d784369afb1ac43b18b8d0d3135ee1af835b02fe038a6bcc3dd14a935de01786869aeb0c8c208836a9ae7241c29e88e791ce1d6a6b8c20b0d0935be0d5856e981b00f46064d6d805600bc2b14d59863a0c6c51a4d2183fe34846674d558c862a6a698cc1104d11fbe47e87ee9a432e5c1a44c7388aa13525fbc69517ee19a25bfc02b005e159259cc31d06912c5e3b9878495f30c343a6490f8d5e19a2479c92912da31ca44cc8f5113122f61e4875e90b723d445e437d822a1eac2b5856f125225b442d810111e60df2405c8f5101523ce698890f16fd216e4f287ab022a23cc4ee8af90ad6120c2b785d50132025c03d807900b60164494896d00ba26e421c841b16721e4c3c789d910b61db43568b170ebe190434e8d551aa227446ac8916962f02dc62a812f01ce0cbc1988ab9003a243e22c85a490b727644f289b901d601ec02d892912da01f4487836d10b621c448d8d5519aa1cf458b89d4921f26e418d8323136a26f41ce890e967326e43d5811511e627742b7856b08361dac3b38cd50d5a26e424180eb00f225b44e88b39020a0e741cf89b513620c6c117836d10b223844658d390d352ce64e886ad090603ac03e805d016e02d469089bd0d9e0c8c4e689d906da2ce460e4d6988362d42690cd1907a61d7c676c6e90b492be63d5856f01d615ac57c89b913c2169c4ec89e50ee6106c5a889b519da1e9c4898907120a1e145e889d50dee26f468f89cc99db27643918d5113a2126c69b4b518636358462d4af991e6277408a87ab0b4e33b42e589c10ade15ac67a8101196626b44ec89e509062784494896d1a4226d41c8832d06be1db43af8b5115f2116c33a81e50cbd34863b9809d012e0fb40628c5b121223d444c884d11920d2c18c87590ab611843af84b50d5a3482676c8f313ba1eac02c805d0b4e17d42b7856b020227944f0877319ea33b46b48d6b8f6a1daa6b4c9d100b224a41c88395136a03844d88c5b0ac6242423088f51a7e22f44e68d678c861acc6584d6596fe1d7a6b1cd3f139934463b986f7183a34443c24d619212357e663836c9abb21c442d4d5b8c9e1a0a58bc75f0dd61bb426881ed162d356659b869491e723cc4ec4c87803202d46434d578caa303a6aac75d125225b46a887a70ef626f44ea8af902a216946a9c6e907a5354639189d11a9f19544ea4d4d80f201646a3c0b902a5350e3848d1496ff24a44b68b7e9a6301e402c83350672054a68dc32d0ebd23ce3d5892912da169c69888f30ade040468d89d11a8626d4196837c9a8715bc08089e1125225b456688f1120e241464f89d5137a2be469ec3350ebd346e47987ab0ade04042b58ced925225b424d8cec91e7) (ReplayFast.packedGroup 6 0xf5c770cc0310d23ae4766c30d15613ae6637897114020e5c5244ce59176300c3368ce506993ade54c8a1b1cc23ad63b188f1180625e24a2c9451d6d271607e856e928b3b3475c85f9128a271475a8a7c9dbf150c4394edd845a08a456c4ecd9d9a3ae64b289e51d722ada76bc3d706953ade54589491d6d345e68b87629d9b3acc7418ed714322acc7668aa10d721d8c4778b911db71e943918aae9d9b3a0c3628ecd122a2fd476cc7630d822aba76bced71ada11f45bb855f1b161c5434582cf0f313b5e3568ed5122a2fd43b1895d13ba31445534ed59d06393a769cc611da3098c21e4ecf8c9a3b22766c64d0f4a3b2e3908c0e9d932b7c5b48c0f0a5606b430a4ec788c23b16343868305a2086a761ca171d4e2ab2760c0fd07093afe1ef8ebd83f60d2275dc30d18dd3ae66288aaa9d6f27246288a849d6b29dc628c70918a2362c3cb4eb38d9e1d9a758ce891491314638a864f0f320b3c16286890dda1bc423b852518a13abe2b0855f017a19ec1a583d50f3d3aae32787090dd61e5c3cc8b491d5539d623081f3189531f618e83ab072e28e473a841507ae245448d884d198e1f5c63e8b389d5b193c38487970f321a0c27e8eab830617b23e2c7c510113aa63eb891a9d4f0c3421e4ea5922a244c48d884d10be1f5c751c34b0762385421f815d01460624750c13f01963a7e3ff88109d3b10941b64e9b90e6244c3d24e998c9a1b0c3514e9781962e043fd4e9581b6159a749c429084e2c02748c3970ed53a3e09d8af69d1b029c2c94e8b938a0054008801311253a261eb8879861a247a235c46b001221e2743cd5d06d53a1618e88729d071dec3be8a7e9d03201c3f94e7f9c8e39f64398912910b12f43e088849cf708bc5eb4e79882a2f7c4bc4e77901e2b5a73ace731c9125e61eb89789ce71dec3bc8a4c9ce31dec7244e6f86460daa736c2950ddd39ae28e8527096539a672b845b0ae1399e1518da29ccb14cc2988b009cc72a342d68a7e9cc32a6435f8a1a9cbf0bdc17d81f09cbb092c3554e5b8112148c379896105493966293852308bd395e01f803b0ae139564f68e4713d5394e0de86289ca31dd453b4e499c92393e20a87a89c9b391c5204e4b8352054a724cc25146938be7178aa49aef00b46bb4e47884a1ea2722ca53147e0c8c21283ae9c872a6450d8aa31a1e2922720c02d00560d7a71fc65d1c7b0cc43af4e3b8eee1dcc52e4e398cb61d7a71bc46f095d38d632b86a29c671af43608a949c630d741b18331043938be37b8a909c5b2a04715c57d13e9389632d865d0039244671189111c4a1e12714c5630302157a713c101070938963c383e3144a16b45114e238eea1ddc5264e2188aa11cc4d04985802e0ccc4c24e198eee327c3c286f7144d36661f187770dee264460f87869a430cfc01d803d071130760338152935300b40158362934b00fc01e86aa93431bac4b0871e92530784494499d8d821d8a4ccc9e9072e28724cac64f0dda1a140f68928932307fc5b2498d8d5e28424c4ca3d072e27d24c2c0d713030d7c1ae82cf043924464888a4d0eea1e124bec6c90ed925e618e897583fe0d224b8c411087925b6327847712d7134422f49618dd60b1c37949298586086a48fc323082208bc1b58bf90879244652785ad1499241e0fe8b5a92030c6c70c48ff8d66348247ec6af183900764ac801c91eb250447f48ed927223f2475c96111e923a64a488ec91cf257447548e592ca23a246ac95511cd233e49a88e4916f24b446a48af92a2233a453c94d116d228e49888ae914324f44534893928a228a432c92911410bb64938892807300a401c42c1803e2192045c2ed0581011e01480468043023c0188020802b005404540138026022a008c011011500764ce801c91ff261400e48fd92fa007247ac9a5003923b64c6801c91d7268400e48e993520072473c999003923964bc801c91ab25c400e48cf932a007245bc991003922be4ba801c914f260400e48a393120072450c96d0039224e4b5801c8103020400e407f80fe007201fc03f003900f601e801c807300e400e4865923e0072041c083003900ee01d801c80af219402b400990ca00223f0c8650fc101de45780768f9322bc3e4481b915e206a400c8af10011fa646a87e88f9723543e547c591aa1f12422c8d510891f0647687c0904323b4410480791da201a3ffc8ed0ffd1f7e47687de911323fc467488391fe220a41cc8ff1071207e47f881e8ffb23fc3fe483791fa20da412c8fd1049200e47e88028feb23d43fa4873920e239a276c90709d91146483845090e3241c451485f920e217a3f6c9110fd9218e48888a0857f21c415f484190e2218a3fbc8b7114d1dfe480877e8eb723ac3ad47f591d21d6a3f6c8e50eb5151e449854689db2224276445190e6114215fc841057d01de3fb80768fd31fd403b40578fda015a3f3c7e700ad1f2e3f4805680131f2c00447c98f9200223e2c7c500111f063e080089a231ad44ec89590d5a1ae450a821708fa1a1c328899d0ca6007406b85650eba0d840c1868b05a614040354ce18d5e34425fbc64317ed2b6e01a8ada817302e467047b9804a1ee26bec6431af9315e3bd8c568edf0e7c3b74ccf866e36625eec32f17b92b963598cce81e700cc079430f81260c3a0dfc091037d032e01180ca8a6b1dec5724203804a)) (q (ReplayFast.packedGroup 6 0x25cc49789af0b022ce425c83df00e913b620a80750f5112e61eb81b7087d0f7e1ef831d055a10541d74075922a2134752891b0fae244c42f831d082a0f5c4a2843d07620ebc59c834b00ea028c0e7813f1022204c41087c1108a1f2c1028465061e16ec25c86f90a6613b2752c31d07c239de063834a928b246c3eb891310be2454426831d082a0f5c1d883af069610f4051813f05b239da3e7c80107561f3c3bd89e51e122ada3e7c8010f9e25147528ab69e370054008803c9e330d2c0af83b09d4b2acc50c85811d493c5e4078839051a0ed4051813e9e0f20e456b4ea593be268c20a8ea30f4e1ea428b85f70bfa3c5c3b186b915be2a824a2c3ab128a25944f28a1b14de2ad42ea879b0f2e364c1ea82d30ff22a643848f07080925164a28ea514d53bae37c85330e893a965048983137e3a942fe85fb1dd63c5e47888fb1806217c3eb87ff863a10541eb87fe8ff307fc35f87f916713c560ff866e9e272454788c84d1e170d2c776c0bd0ac11f3e40085810f9e286455b8f0b0bee1d9c2b780eb1d463c4454b86c3155e3bb45504f118ed60c7420a897907ae21246018aef10d20db470a8a47072e27fa785cf0b1d662a5a751c91b0fae244c42f8915109a0c7420a83d71d453c2e73c8a188f9f0eac3e789e51e13365453747cf863a16044a289c1128228244df89831d4a17dc2fe85fb1b262c743e78a630e2a10541eb8f091e161e9c4358869109a217c1a583b1075e028c0af8f0f85ca1fc2784c3d7063a2454489891b109a217c3eb87ff86960ec421e8e15087e028c0ae830301961ffc3f947cf9382250475285f71b26176c3e7886b1e123c2e3cc83d5082a10f41868a689b271e6c6c987968f9f07fc4a089c1109a2ce41ea87ce9e132ba45334ea5863a160420a83d71d4a1ea2750c0a31d4125161d585d50f3625143cb4f0782ea05fc2d185651e07148c6394d958baa1e6c3cb82d316fe365475b817f00d62d242d180b11c953ade2ea8560928b0b4c2b0817f080920067418945100228cc5108a03144a3adc2bb8a2e9d6f289451185f914423aae2bc87670ed626643648323145208bc6664801928a20045458f0315123aac5d388fb1d5b3c2c3b14eab9d0629845068a711e0e2a04546831d1e123adc53886010bfe29845068f07150214f44e3894713160c740608f0d122a3c2c3b188f110e62a147558ead0e421b143d38a83084e19243258ad89e173c2c5064f0d941a2fd43b18f0b8d822a1a784ce8314c229c45068f0715022a34727891517ea1d8c3568ead15093c1e29e89c7128e262c18e81ff0d7e1d8c47888bb180621cc75f834d0c8a191c06380c10f761f8c233866f0df22a1a781c94510022984538853d1d063c0c7598a809d131d9c3b586c3072e2a0c5438e8914753c16420891a9e07283418e897910921fb43218cc115053c063618eff95061c8c5434eb786960f545b88a84900325144008a6f1d6e3bf62bb8ab49deb1c245554eb794de286c75b8a991d623b362bc8a009d631d9c3b586c3072e2a8c7588ab09d6f15e4500876b072e2924208897907ae300c4348ecd087920064a28e831d6e200477a85f91df715dc52f4ebf863a3afa77ac5771de93be61a68ef78eaa15443364ef59d6e3bac4778b911c9d3bae3b186c114d13b5619c875e90033a0c4008a7d0bf2393c48d87d7082a0f5c21e830d155d200674188011daa17e452f8a7b1dd63bbc5394ef38af227c2778c7230a693bbe3b386c314ea29e4776c7231a513bae2fc85f7063a15e44f8876b0ade0e5c0758a39082a0db45dacbb512f12e5e5cb834c9dd315c42b7849b092e185404282529003244c4388915063a0eac4008a6b14f614f42d485f90fea162c32084b71cf22a545538eab0e121e643cb86f103060b1417b85ed054a13f40f08688900320042fc8ee91d6629ca774c915109a25e2400c8011cf229cc53b86cf1d593b4629f85410f75200648d87d7122621c442f8915109a0c7420a83d71c2a0ec459c834b087e0ebc21e8b79026e04ec0fa81fb01220c34181828d107e20ec40087eb019616ac29e858b0fea113c4cd87c09d6f282475b8577142d3ade5058a090b5214f42fc8973125e0c7420a83d70f522454489891b198e1fd442f88710fae0ec41d7858b1c2a04ec09c81dd089e279c3de88050ed603cc6e8c39706da28124a2c9451ba22a045128a0d075625e41eb8c0310d23642418c5f7106137464a28e831d6e37445018a27144617e420a87a9122a246c66387d71da228bc35f8eb49da31dac76881bd133239bc1178cc114513b46220830d145915162a287c09d6b10545924dd19d6e2514741831d1ba23ba475a8a730bf210541eb87a9122a246c4268bf50fae0d2476887629d6b1afc75a48d38e0e015c4694ee99d063ba45398a950bf2393c3b589151236213466387d7082a0f5c70a843d1672262412e8e6e9dd33a0c73c831d0bee17e453d876b0ade03ac20a897907ae21246018aef10d20db470a8a39072e27c26e8c31d1d6e25142a48e83141e282c50985f9082a0f5c3d489151226246c4268cc717ea217c3eb83b1075e385409b813b1ba2285c3b186b10d5a284432a8ec89ba3279c1eb831d0ed60e5c21e8b39069628141598dd103f23a5a773c0fd16d13b964e7899316013b8e0ff8ce49d6f25145198a1b15323adc55a876b12f2) (ReplayFast.packedGroup 6 0x3db449789af063a0f8c78c8f790f522454489884d177a217c59c834b193e0ec41d782ad039e028c2df87eb0f9620fc4098f7b027d3de678c8973135e0c741f185fd0bf63de44848903109a21745c8834b07620ebc3d380a31e1d3db61d58e3b1ed93e0600988e69efb29147b189fc9edb3db42c0831d07c63c647be8f13863a0f8c64f85a71ef23c4c3d44f7f8fd63dfa78cc31d07c63c627bfceb1107e3dea7bec9091206213442e8b9116723afc1a583b1075e1e9c3d481f501460b942fe8b889ef701cc1464f798c32327a7b6c31d07c63db451b8f771e3337ac4848903109a217478c4f77937e24fc2c0831d07c63ddc3d48915122621346638bbd10be0db464f83b1032216fc7584f77930626fc49f8581063a3dbc7bacbbd1e653db64c189bf127e160418e8ea30f523db47b980c39bd6307c0614f738bf617f418e83e31ede2424481884d10ba2e441a583b1075e1e9c7b8c0bf1e1d3dbe2fd85fd063a0f8c64f87870b7e2df43f287eb15ae23447b787a7122a244c426885f1d620ec27b7c31d07c60b9439583af0e0a2184426899096fb0c745be4f6d86ca16047af85f71ed73a8c3d44f69863a0f8c47888ef177a300c42f8b91193e37ac1d887a90b7e17f47584f67839e0ab41464f658c9e1a227b1c5f713893d860fa828c9ebf28dc4e289ee9ebb11f43454f5b88fa158a7acc0fd02553c5e78b8ad69eaf11f42af4f5396723afc0fa8af69e9311dc2af4eb1863a3afc1a587cb0146204c09f4547800a001c2a34d9380ea364c5468a1b1d5b16f464f8909109a0c741f185770696264455a80c515323ac45004d9380ea0eac71d84151e9228347568d93063a0f8c7a987a9122a244c4268bbd0696155464f4f53863a0f8c0ca83b110c23a26426834b13223a226c9ca0d0b023d4c4e38947063a0f8c7aa8d930f4d3d563958a869ea728344e38947131616047a74f51863a2424481884d0fea21741d883af03ba0a3402881fb027e03041a74f4f863a0f8c7a68be71b272454489884d177a217c7528ebf193e0ec42e18d93101a1f8a7a6c31d07c61fa43f788131e9a327c3c385c30b8a1f8c5becebf05622df44244f4d863a2424481884d10ba364c1d84ead941a0c741f18a890ff22a0475688f111de2ef442f8b910f0e0ebc3d386f505161c8479b86ed15093ab67568a889e93160418e83e30b7a327c4848903109a21745c883b1075e1e9c3d482e50bfa17ec7a489af12e63aaa7a4c9090b020f8c172884d1e913d2e063834e9e932ce475f87c79b2607d43e34eab95ae203c6c9c31d1d4a0d2c060813e90030a341da40758756200403a8a33136a28c46c98d951441364e5188a2514063d0451784150ef63aac2fb8d931e893c2651687231451364e4da89351b262c742ed85d907563a447848a1d0ade1c8419185351e8f03ac6914f458af227a27a1c79b0f321c5458e4f418aee2892786c56f01d603f46418a1c9163191c32287bc80eb20041d58075151627244588d9514c122c65468a0d138e262c18e858107ae3c34458897906963a2654080c51d1227ca79bc64f150922c61eb84150ef60c74424885d17220ec41d787a70f52065417285170c071f3445886029e1b0f5c54483ab1e1a21ac6c847cf9a9206641b640758f9e01d455b8f371e7f15e44ff4f3d8a7e15043de4f3b8c9e1a1279cc1e705493cde3bd8a19063a15dc559841507ae3cd44bc8a971d221d9c52386c3155e21e45504f359092300c5c887a90bee15bc79980fd148d3cce42a891306da20c43d44ee1905e099a03ac7cf100201d43bd8ecd0ef63b82798c7df04520084134407580ea0c747988ee114023c7e1eb8f1e9dc3286c2bb8ab507ae3ac454c876b1dc225e2798c577156a15e45008e911e5f10445244f298fda22e43354f27866e0ce44724f25811e024c13642e985be0ba41334f2382620ec2740cbf510c135261b68de71d0203ca4a2c3d50f350f7e6a489b880eb01d44a283df063a0eac7938f230bee1e8c794886110d63c943cd83d507623cb6098859e8c43188421f4f258e420eac2ec85db07ae10f418689591e4a2c72795c6550dd93c8e03a83df1e52245472743df87be07fc1d58e4f0bee3c9c2fe8f231e553c9e02c805b06fa10143cd4f239e463c9c38a8b1d1b253c9e7918d930bb63c9a795c3ab0f321e5c6c285db080a1e643cb85db06fa0f543d185f70e420eac7958c0310d23c9670a843d061a3c92795c7990f2e176c1be83d503f607d4390831d0b020eac752834b01820314792830d0e5610f4434885f07622e241d74f2580c23c244fd43df87be10a479243df8b020f7a794c84d18c125164a28d289e431a243278954928b01d479085fb0bfa105448a884d1d4a160448d87d707ae10fc21e8091061a266c4a24f218f4a246c3eb8f21085212e2793cae915213c9648d87d709713c8e4a6870912a93c862c080750f4a0f7e48a891310be246c3eb884d1d4a0c7420a83d7087a2ce41a583b1075e0c0c18381f501822e2203ac9b112620f7c2fb8d93163a176c2ec831d075601d439087a307ae3c244f38f1f818a385478ecc0706953c262b7856b01f603e40a985a50a42116426a8e57108b2ba42ddc65d05321bb203ac931136216044d7892f12e60f7c2fe85f71b262c74154841500ea1e9a1efc4150f52246c3eb891310be245442683d7082a)))) (q (q (q (ReplayFast.packedGroup 6 0xf5c25c843d16720ec41d78ebf06061f1a7b8c5810ef60c747b88e4f0bfa10541eb830d0f4e10f4395886b10d2213442f8ebf06962ce41d883af0146057c0fa8b889ee316043bd831d14d2266c4eb89fb082a0f5c3d487a717ce17dc4e28a431e66300c42f8ea51e1d374e7b88fbf0ef610543d387231cc629943648dd29ee329a4422c4151cc51ffe3ff8549108a3dc448a8913123621343eb8f989f8310547d7c3d71d4d3e6642f877b063a10541eb843f087a0d2c59c83b1075e3afc0dd830301463f027b8c8450ef60c74642841507ae0c343d4843d0bee17e443589f10ade331c4e280eb06da28e2642c77b190a29e2422cfbf10893cd63208c0a98cb146c29d4845882a1dec18e87a90f4e2f9c2fc85fd130e270c53c83d71f7a3e64395886b0fd221344098c65069602fc09f47ff8a92160420a88451f5e1ffa43dc87b090d2dfe0d88cb69573120c22f47ff93be268c2a4877b063a1ea45f385f70bfa15bc0758ab913fe2714523836d1e663cd4577885f10ce1ffa55cc77b0f5217f45f387a713be268c2c0831d07ae3ef47cc886b10d2213442f8c6506963dc41d74845882a16042a4877b108a3ebc3d348458b0215243bd83ab0e423ebc2ea8b7f0f5217dc2ce859f0ac2157c27884551f36036c0688ab902a6016c043807f108a31ca725ce4b0b453f1e2b08f9b0b3d3f1629084d49f473e8c2ce4fc38d1224a43784fc183ea3a5a7d3c5af1f4d3efe48d87d71f7b10547ddc3d71c293ee63db80749f6f149c30a4fb59f660db2769c3d71da53ece0758b689f6316042a48faf8ef63a8a7d6c3371f5719743af4fa987aa31da7d3c1370b1913762c684dd0b253e967cd85a29f4706a42d14fa18fd220627cfc24f0d553e7612483829f3705cc05880e09f330c741eb8e1507623e5642f88689ed30f5c1d84de1863a37827b0cf6107693c7e3628c0e9e1f0c741a583b1075e03040ca8f0e9c9f1dec7274eef8e121e726f0c3e11bc13ba627587e498cb0c741f08c649cc70c7478f491191ee2cdc34d47f180060a3203ac3ab00ea38ec3f88a331222289451185ad1ddd24463f88075075638ec5198a250b02244473189151226246c6638bbd10be3ba47ca8a1d0b8216fc7b44f9787ca1e1c15883ae9ed3109419189b312663da43f183dd06da20347c18d9a9f2b1f5c7488ead13d13da61f287870dfe28b2731c7f100ea0eac71d8a33122228947b48a251cc627a47c8cbd1121a1f5c7564f798e06241a74ec3231d393ab620a8ece9cc73a4450e84251c8e14d42fb8e63177a3ab2488c7f100ea0eac71d8a33122228847bc891512262fd45de8bd10b4e3e427c9c57d13d13e465178f9114063ad435f8f929f23280c2fb87630d723e427bcc7f1145e01d41d58e3b146628942be8f789f232b7c5144f7993d23de45de8f911c9d3e4e7ab8a269f2317dc4e28a1d064610947994f79944a2f447b4c6191c9d3cde35686bf0d72289c63e8a289e031ae41178af395e61d8a777ceef144632145124e638f121e141f283e71cc53bbe4898ee9977a2f42488ca25082a24444818bbd17221ea42fb8ead1e893b3e1ee8e149d5b271450e83231e6524464888a249d1326d400880150026233a731ca250bf617f44d989771266398c56b87e50dfa28b24cac9950ebd398e3958a2c922316f45e847f180ea1fc44888a1b1d12398c64f8909109a264454c8f791d662ad2744cead1519348607e8389070a0cdc19c8ee91a41377e2de8dde92231fc403a83ab1c7624445068a0b082a3e2a488c7f1063a01d41f183ab1c76244453884151d1221245d3885d172224341d887a90b0a327a744c4151d9e3a24530831d07c60eac71d834b132202f45408f8f12062e443d38f010ecd3a26538831d07c616cc64f8e8912113b3e538831d07c60eac71d8a890ff22a047778ecf193e3e44424885d1ed13b3e484890317ea2e443b187a70d5a1ae43908f371d9d3e461f1831d069602f47c7cc9f1edf169c2b04f6997220ec42c287a89ddf2a2418e8a610b6614f464f890912062fd43fa8b910ec619043d386ad0d721c84767cc0f150531f63268c2092231fc41d580751c76105478c8f8b1286261c4e18f691d9e29ec4888849174e2e444868f6f0f5124467c589c3130e250c78c831d07c60eac59c8ebf132207d45398c7d13e23dcc3d48913177a217c4888c9f07620ebc2758f7e98fb3e2c63e890317223bba63ecf8b1386261c4a18f191ede31f43b54ecf87c61fe43b18a730d5a1ae47678a749f1b05f40974f8b8b5a17e464f8967984e1ea2443ca650e4629a2004c4bd110e015c4b380089f0b0e5c70d4f838322029c09f4d93863a3e0a3f8cd930fe2286c18e807507c63e14484884d0696264454c80bd1eb629ba7c2ca6f14363de455a83e3193e3e144278b2b14de169c2af84611eae330454c8d6715453e2632186b30cd93e162d38f6c9d63064c7584f7994de0c741f187f915323e141f187f915323de45374f6d863a3c2a7aac2e305191fc66c98581075601d471d8f6d141a10544e3894713160c741f18f871212240c426885d17220d2c1d887a70f522f9c0af80a31eaa06543f84f87863a0f8c64f878709d62df42e3816302da0ec4455c34b109a21822e3c5c70f9622aa7c2c909109a3e0e1a58f7b817a3d6a7bccc9f0b4e3d5a7b6cd930b0201d41d58e3b082a) (ReplayFast.packedGroup 6 0x105475a87a9122a246c4268ed28c7b026404e863c9fbb23f45324fdb8bbe1e6a7ecc04300ae22427a5c31d07c23d2a57fcaff0fc53f5e23386f91e293c7e3268f1e9fab15ec5344fd3832a2cfa7e8c77b082a3ebc7e7cea90f513f365d38c0311f621a47e64fcb986a10543bd8fcf0e421c8c7dc8fca9f9f1e9c48a891b17ea1f5c7e6c99d1d853f2e4ce8aa7153e25e475c8a949f9321ac4348867109a217c5c88ebf167213b61d884ed075d3ee647d8fb58fae3eba7cec5df1ead3cde4bc8a629abf25e45394c358bee1dec18e8617155a266c4eb841507ae30d44fd8d5f0ec623c447788fb1806217c5c887d706960ec41d78be70f4e10fc0b2819505ca36426afcaad07ae1fe454984150bee1dec18e86ad0d722a743268c0f092a1c842b987a701d603f448a8d5f148530d655683d70ff22a4c18e8f370ec623c4601834b18b202f461a8a689e6f2ab435c8adf15393b4e3eb8ed29db3172c7ab4ec387ae3b0a4ccced915651896312843e80eb26643c087b500e939962e083e70f11364e19b8f9c99bf0f945bfc6ff0f0d235e60b86f719be2d6a398c8d70e6126665bf8a330ef628945018a311b2628b420a8e650bee0c342b58483092a28a435b87230f4e245448d8cc30fae23f434d8fb1144e08bc4cc8e1a9ccb289420a877b0f52246c3eb8a03061a11040db843d07b20f6c7d889171a6624546638b7b136625dc4998f371cca105435b8a2912fa26641918fb49ccb1d2c2998e650fca1f74010826b045608b44cc897d14513cde4d989771266280c39587291e6e2b5c6908a270fca1af437c874c9f6306f42204d9396fe28c45128a2f1b2615dc5104bb989062ee2114c64b04521a5a79bc7210e4628ac5148eb98caa1c2436289949b272dfc5178a031b26289c35f8eb89e1b21d43f281fd1b413ae65bf8a330ef6289420a8eb50ec617dc2fc88ef14462bbc2ea859f1d6e3c347cd4d9396fe28cc5018075145e1dec5128f570baa1e3c5118f370bf23ad263ec4151c2931be3628c7c96ff030c7dc8a8d14362ac418683d71b262a640ff89790d7a213c601883310d209b44b88c6f08863ae40208a4916fe28027d0c5d50abd364e50d8ab1061a0f5c7d88d9314de286c558830d07ae0c7462c8a011f4221ac70d8cc7072e2924208836d123e03ac5b48aa29b27286c558830d07ae364c7d8cc0310d23e826c9c3d71b253e8675c8e1a9f1715dc5374f7f8a6613a43a24f77817a15927b5c0a101e53d7e3218aa29ea317547ab4d919f4206fa061c0c31b210d3e409883f0c9e3dcc0f9834f0182153c09f87f500e63c660ee828c91570c742d385850ac20ec405e88aa9d6321341a54ea38e421c8c5428ea315053aae3f5883f07c60c747584ea18dfa1d126c8ca0d138e262c3bd831d075610541eb8d9110d621a4433884d10be2e4475f8b3907620ebc3d484ed97ce1e9c0fa819505ca2cfa061c77b063a13b41f180c3135e25cc7508a090b7a327c4848903109a21745c884151f160ec41d787a917ce1e9c0ca82e51d553a8e32a8c84818713b41f1877b063a3a8420a8f8b01863a8c2de8c9f1212240c4868cc710ba2e443eb83b10f522f9c3d381950bee3dfc7a8809312e23daa751c0c30ef63e2c52f8ea31e321ea47bb85f71ebd3dfe019803512de0dcc7d84f51863a240c42e83af05ca0ec4484884d1e5601dc3f48ad7107e204c7a885411e7a04fc0fa8f4a9ee71b3c34240c38ef63e2c1f1831d1efe1ea406185bd18b2307e60f8c9e81873c4c3bd831d01863e2c49f89831ee53dfe789831d01860f8c48a8913109a2ef442f8f2b16ca3afc64f83b1075e07d42df8f7e9f6327144bd4f6b935627144db4f61983e0d2a789c579137d3ac65b28eb11ec13a8627683e30ef60c742a48f6b0bf217f420a8fb11e323c4c4848903109a21741a58ea107613ec63bd8f13121a1f5c7674f6b8a921dec20a8f8b1ed53dc618486ff0e8d3cae0118025069d3a5e05e8f6e9ba30a2c390872b051a20fc3f589d31e56273a690c0951cc91ffe46887048f8f1b0c3b644ed9f721dec18e87c7143226bc4b9841507ae1ffc50484ed0bee17e42fd8e6313ce27142b78a0501d63ccc1b68c0310be35747528f0f12361e9a276c3d7082a25cc497877b063a1ea448a89131236331c42f88710fae0ec41d78fbd0516279c2768a0b0a7a16a409d81390fea162c32081dd096e113c50987bd100a1bc43848a0f0c8628440798dd112f913b64b9892f135e160418e83d70ef610543d4891310be0ebc48d87d7122a213459c84b9055a13b23ffc7c714320eac3ff85f70bf2282c2ea856f0b3e15840d280b51f36036c0a947ff8a921f1c7dc841512621dec1d587a9122a244c48d884d0fae3ef44f38fb114161ffc5028397138a348407e85711a123eda3ffc31d0ef60f5c20a885f076204ec09b83af199a2ce41a582e103aa0ab474b47c79f7201d43ff87c70f693c5e1cb876c990b1b2460747c78ef60c743e38c85082a0f5c186843d10d621a4433884d10be2e441a58b391d7e0ec43d487a717ce057c0fa81950bf21cac4c389c31e2d374e1cb897c990b1dec18e8a6914f232142fc853d0b5210541eb89131cf221cc42f8871152619041d7858b05162a9425b87090de11f1e2c08dd31ee22454489891b10be1f5c7e087c69f3321f424347c7909a1dec18e8a69082a)) (q (ReplayFast.packedGroup 6 0x17143f58823115507764b9892f135e0f8c3bd831d0c2e210450b81dd0fe2244c44fcfb90f4e2f9c39087231426284444f89091206213442e83af0762065403b883f1ece2d9244fc65507c61dec3c386f50dee283c361899483bb24bc4d783e30ef60c740ee87a8908328244b9892f135e0f8c3bd831d0c2e227c3d48fb917ce1fc447888411212240c426885d075e0ec459fc1950fe62084455cac70692073c1568204908325cc49789af07c61dec3c388410dee282c76c8a0e913f0f8c18e81dd922a244c4268bbd10be327c3c38cdf075e0ec437e86f702c61fac2e388230b0e1fd40ee820506911f3e35d8a0e89db181c4e2425f83a608120fac11b00ea07d412f84ed082a1f3a400cba512051fc61f1877b063a2ef442f8c9f0f0e337c42083b10dfa058c2e347cf9156227c3e78b3f0fe221245bc47f1993e17143bd8cdf0b861fac41f83e30b660c7442e8b9110020ebc7dc87f096f31f3c73c8c9e8f9f2cfc45587ce967f0c7479b8b78915736641f1877b139622ac4e786c31f8221ac434864d109a2ef45b2878703e633ba455c6b70e4638247e547cf8c2e1f3c44fc90d0fae3f023e7c3e30ef6327c7c388411156260a2bfc7ef113e15fa276c25f082a275c4ab899b0f9e0f8c3bd831d09da0f8c3bd831d193e1e1c2e185c516fa1fac3f288d10e0a2644424885d17220ebc1d887a717ce06541728ad68f9f275c4cd83e30ef60c7430b87cf09db2424481884d10ba2e445b28ebf09d91f3e53489d712ae0f8c3bd8c9f11563e1a12fcfd107c61dec18e895713ae10543d4891512262ef442f8c9f0f0e3e5c1d8816309d61fac468884d13221c120fac11b00ea3ad420a825f0f9e276c4cf895b07c61dec18e8dd10bfe180442089091206213442e8b9116ca3afc1d78fb903ea2cfa420c6010bfe0f8c3bd831d193e337c2c285b70b720ec43f2884115ae246c7dc4dd184be1f3c4ed899f12b60f8c18e8a7b1ba22424481884d10020d2c53580bd1fa5374612f87cf13b6267c4ad877b0c2e3e1c40088671d8520061f1877b063a21745c883b11f722f9c0ca8f4c8ff31bdc3a247cf87c61dec18e86c1133a23c447b88ef177a300c42f8d331722327c3c38cdf1e560d247dc8de10dea1bf40fa87cf075e1e9c3918dd08f9f378418e83e31e561dec3d18fcb0fc63aac41b85851001097e4eb895713360f8c3bd831d0c2e105412f8849174e21745c8890d075e0ec43d38c9f05ca06542c28f4f1f0d097e556841507c61fe454989d7133617dc18e834b017a3d6c5348c5913f6097c4e28a4284bf0f8c18e834904be0f8c18e834b018231643bd87a717ce39e464f8909198e1f3a73cc31d07c615562aa834a923f13ac3ffc7eb0ffd206e2db85b91d25202648188630b15200e420890c8f7f04ec09b80ca84bf24546638bf51cde097c3b1411b80ea206c48f8a19142a200c2fb87b112e626bc3bd831d0c2e0eac7f2841507ae282c2ff86010236282429e88091092300c42e8b910fda21a41d78fb903ba10f456b830b0f7d20261eb841512e626bc3bd831d06963a9406280c113ce3a445028e79198e35241b687a701e6246c40487d70fd20c1421e4e79882a21ac48a843f1f723642401c3d7082a1dec18e87a91226217c1d8891b0fae2454663884d0f62185c1a5843f017a057c0518189186a282406289e7037e3a4440a8a05100603cc1b64beb8f62177c2b3863f09521d9a48fc81b0ef60c7403a8e79123e268c4ef8aaf082a0f5c7e4491f923e1ec42fb83ab1fca2fac79bcc031abf21a47e0411b8f62177c61a856f1abe046c31d4f078f623aca6afc7b10bbe30d42b7863b015e05e40704beb8f621dec18e8beb0bfe18046af8f071e6e10541eb89791f5e0d2c62c898f139621ac43380c113ea331c5c88e910f4e352451e4f07863a0f5c1a58eaf817a30d26afc6010bfe3afc3d8877b063a2dcc20a83d71f5e2ce4434886703ea217c5c883af1f721e9c391828d1326273c7834beb8ef6357c20a8faf16e6219c5f58a74923f0f5c20a89d713361ec42fb877b063a0eac7f28a790bfe180448f8849180621745c88869075e0ec43d3843d0b120b9418387ed15ae07743df491f8f621d9c1eb89d712ae266c18e897916720d2c54981f516e63abc54e8a690a7a316406089fb1d22290c48f822f060639bc56b88550f7a3f9e32488729fcb173c31d87970f3605ec7f1c2d308093f4e2e585609d7339f43d34e79903601d473c8fd1155d39e67e88e789d5f177c7574e798f621dec18e83ab082a0f5c73c87a91526245448d884d198e1f5c59c834b087a09747378a4312b2276474889fb018a29a46ca8c51154926663d287231535206e3bd80750c2e266450c89af12e6285c50a841510361ea47dc87a717ce1c843918a1314223f4c75c8a0e9d030ebc74087629fa70f5c18e8ac711e2300c42f8c61075e0ec40fc82011fa5206e1eb831d122a244c48d884d17ea217c3eb8c6106962b1c1d783b1087e073c156815f0312044c10281bf1036208a7f0c88b00853f7e307860d1e353f267e48fae9f9b07fc1344fcb812a024c3a54fb98ef6109c39587a6978b1c4c5e24ed39e4a07fc4e547ab8c9e1c24016802f0d1118f631e8099013a1eac31f4c358bbe15824ccc075186a2abc4cc84151f7130d675a8c351f9610547e64eb59d6a3f445564eb58ef6) (ReplayFast.packedGroup 6 0x35dc3b989649aef002c007800d11d6411c450832f119e35dc4788bbd207a2b82823d04712122fd46bb50478eee40f4822c3dd0f0d0d4e007800d00160d4c821c8e7207300bc015857b2071410682080eb001e00340058d7711de2e44818856f180217dc4498c4312c941066bb831911de2bbc1b6903f8836259281ec00f001a002c00e875d203f00bc016901e9aef003c006800b003a0d4c473875d0ec62b1c6bb5031a062252281dc42b1bce1e9a818c00f001a002c81850398ac623d281bc2a10dd940c61a988e70aee2412817c1b101d600ac0148111024e24b2814c41b06d53ff63bd8d289aef1ab46bb894c99231dcc62d4c658fba00825cec6bf03fe26a66488762927b06bc0d483ce920b35b447a435386a624d448289a9065e018402f840b127a2e744a4493d920a003c006800b003a24f44988b618daa40c249ec353126a0cb449c890513520cbc4b2893d0ef610441ea8d6d12820c644938921061a10f4435886910ce331c42f8b9106da0ec429a8be71bca029c2bc8d48920b2414007800d001600748148353126a003c006800b0736228c482832d12720cbc49e8411063208bc1b58859166e1b3c4a68c1712c924161a98935065a24e4197893d08220c643ae800f001a002c6bb8767129a2d843d8896511d600743b983dd0dee24147994b619ada25041a98935001e0034005839d1ffa22da1a9c00f001a002c5b088eb06a61ec4817892d206a1d94632503580be00ac014819ea067191432387baa0630184014802d050a0a241778312a05f35b44a0800b001a003c5b088eb06a61ec47fec57912910d4e3b386ad001600340078b6111d60c6436786d50d921dac4a688a3115e00740ff8ffd11862b9437a879907aa0d4c1a48939109e08bc419830d04cd3ff66b68941063220d45d3834d018a24b41cb8939061a08bc1334b618632003c006800b16c21b3c36a86c9129a228c457801d0dee3ff2816c6ad001e00340058965003a1dcc23486f715c2254448486cb1fde228a810c7730e4636a27acc02b00523d625b0c75d1aee25346b68941063200bc014800f001a002c25884b50ece1db42418495115e190c81080c5125a0e7c1cb88a3127207fc35983ed045e2d841a450218c8635b44a08319001e00340059021114607fc359834d16c621344768909066a0ddc49e856f193e18bc81650219ada250418c800f001a002c1cf839507da0d2c42689092042169c2d985bd11262524303859f19de3002816c5bd129133c61178cf0a0570c344b850298d922542813c1ff0d7a0c347a7886b08790d4e1a9806100be0cd4202419f825e04ac0cf81c698cb00bc01480630962319425a50258dee0072811c46708ca2bda810c75d005e003c006800b005a2f44450832f119e0fb43c686f50d12007437b894ca03f1bd437b8689129940763f68902a037148c2d15019929235b42bc8940a02f068c0e350158e1a1c2c0355013873a404606e835ca01f1004201806a96bb1e643cb840108062d725e5c7990f2e1a140c18bcaa0170ff41ff900aa01b35743ad500b9b1601ac27f8796a01336542ea879b0f2e0ff41ff84ff00d540161679004a00f05242d1500582ea1032801c2c707a140061e682c507a53ffe18d8ffd87da23fa7fdc3dd10f13fe63a28b8b0ec53fde0ce86389feb33fc1e882f51bd93fce10b86849fe30c34360874a9fdf0fb40ff8f4e9fdb1d7c059833b007d358620d831b1ac2387a7f5cd9d1fd322ec46d4f0d80863c344464fc987e206e42214f878f0e1e141f883ef09c63f627a7c85b109a19ac7a6c75706913cde62b8d071b392fae2ef87970f360b4c5f5806b09f63cae31b863f034607125f5c17b02fe2faa761c2170e1a1c2c1ad835f02fe01aa6e8cb05149d33864e48013002223a257ac1f915e9235e1f987030f0d21d6323831f10e511a63b986f70c861abc39188d70f4a11a434a8bf719c2231c661802709ce22ec5de88dd16b61e1c7e5874502de0ae402b8b590c36224402144698e461dcc46b87a50d5e190c37b85131ba2237446d885b177a19a43c284471f32139c43a855308d13ad61c88382974b00dc5d24dd18ee61c8c46b87a50a2600dc3d38dd103361abc32186f71f961d143f787cd1116220475a86691656242c3c284e30c36010a75ac5131d57111c24348d78e461abc32187730dee2454489891710b6330c5de8d3316b619a45c28c1711ae1e143c38fcb05720734273816f0fd6208c70f8202974b1f945d24e798b4e157a6e8c7230d5e1bdc17382dd182e23143a34cef834a04125eac6570cb223525d2c51316fb066c56b4b79817e0c841a54b3f8ac2158c0c18bd4932b011425848ab8d7e1d8a44fc013002a00ea430c5ff175d1fc6230855e8aab14f42c6434f815e03820eec5df0b9629f208dc075023607d450a841512e626bc1f1877b063a07742aa8a17069e227c3d4434f925e26bc1f1831d122a244c4268bbd10be327c3c38cdf075e0ec42d985c30b8a1bd437b87cb0fd6283c1a78a128aab07744b989af07c61dec18e87f10aaa2424481884d17ea21745c883af07623ee45f38b3e8aab25cc49789af07c61dec18e8c9f19be170c2e287e510c221342aa48618ef6218448a83b11f722f9c0ca8ad6908320f41a547f183ba24bc4d783e30ef60c743d48915122621345fa8bbd10be327c66f83af0b86))) (q (q (ReplayFast.packedGroup 6 0x3e0fc831f0699003608183848017017c007800d0016007c49a802907220e3c77b88e680530d4c00fc05f005e00ac014800f001a002c824801f11ce15ec2bb892d129203f4093802d12a212542b98631095d00b6016894d001e0034005801f11ce41242bd892d00be3d641c988a30d7e07fc3b188f11176405c2ab8f88803f412402f87d51292007c498839516c11f5602f8579125a0e5c720401f803e00b44a6800f001a002c3b6876b0f6240b4475401f805a25340ff904900be003c006800b072e22dc062903f115e405c359882f10d2007c57286f50faa0074186826d022e110a3eac00f001a002c1ea83ed11d61ec43cc401f805a25344938921003e230446187d5174e0d341a890350eb20c8418f83eb20ca169c811855a983f307c5b250378caa1cd481b503f8d9200bc0148495096140e63d88766a06b0fa4100835083fb0c1c0fe8266a02f00b44a681ff1176300c5728f8906a20d3415e83eb202d40c61eb831d11fd405e016894d124e007c2748465202e1f8a817c6010f51407e234801c86a70d4c49a50179242007c190831f0f753c8620f8b009c833d6402f435386a63902743c59d0f5714ac375471d831a063c3d4402d8f5600b2030c2f904a500b6017802d00c23c82031c30d07da36a2030c06106a619c43af406180c200bc031802d0e3937d621e87871adb2ef443449659bea1d8a4aec22507150b6e17382da92ab075c0e6834885b70b6c21e47ab8f5625524acc3270a8221ca49cc0a115ed017e005800d001e017c49a893912b20c8c450901711d61d4c1a9802b005a0d7c1b083d5003a2574743878692bb24e44b2841b00be24d4484890d17ea1f5c6b6843d12ba0c341cd8930a02f0d4c015802d1e8f0fec1b04959927240fc4ac4e878dee407c46a864f1299256602f893506a600ac007800d001600b47438cc71aba21ac47d8d6d12b2257277bd039116d3a1e007800d00163a1c4358bf51dee239c6b6c05f126a0d4c015800f001a002c016835f1ada24b41cc88a30ec61afc818894c9def24e41b5836d01d6017c49a83530056003c006800b005a0d7c1cd88a3045e2da44a84ebd8b661dd43c44e8792720db402f893506a600ac016836107aa40ba4acc35f06c20e6c1ea88a3087a0c344ac494187d23af2482c3e9069218b6159843c80bf2504496862d120a03ec02f802b00522cee09390170add2416007800d00162cec4824c7b8b7a324259dc93912ca106c3168941125a0c6c1a9800f001a002c63d874f11aa3a1c3af8b75206a19544a6839f115e228c3598b3b0e462562743c62d1292003c006800b1d0d31ee005800d001e24e44b2841b0c5a252402f81c7128224b418d802b0052049c075836d10aa331c48a87a90bee31ec743c57711cd31ee45d862d128224b481a893906360d4c007800d00160e7c3af856b11461904241887311aa2dd432a894d115e07fc3598ef716c531d615083d2989b208410248df8a261a521b4c31b121224344268cc70fae0d2463d83688c5b18b44b2489390d218ce5de8c5a8c5b002c006800f0c5a23ac1f68941125a24e418d8927124200ac014841b0ee618cc1b680eb024e06c421f886b10ce21345c8834b0f4e2f9c82a80a11a9118ce3b983ed124e248400f8855198e2ef4601886b122a387c6488349209610fc3d487a717ce0aec275816905be063c580462d928224b4005800f001a24e418d802b0052259420d88df0bee181c44987790c5a18cc6128f47024d1d6e3ad822f1d0d18b64b2800b001e003446f860711261de42fb893908362504496831b005600a461289151236331c3eb836d01d6049c0d8862d128a10fa46fc93912ca106c005800f001a0c6c63a87b111ce0074626876311de2bbc46f4c759272259420d8941125a002c007800d063615bc075836d10b2357459b88fb0ad6120c24a88af18ea239c566895898eb0d4c007800d00161dac1cf87670ebe228c356864118e941a64148238a0c70bf421c505f87da106c18d89151236213466387d706920dac12e904b87da10f2821c2a707a139de1f58e7698c7104463150198f522f9c3014941801e00340058941208535b66b6904a928340646b6894120c6169c062810712720c6c1a0800f001a002c832834b1806417c4a690670f6223ac4b2841b0ee63cca833c76b0ece1b441d05065801e003400583d507da23ac3d8879aa0bf0d04007800d00162134484905f11d600744b286f71c3d417e083905ea0c7002c006800f20c223ac1f68939063603141a5884d121232444b25061820e0d0482fc7b10ed61d9c36a83a0a0bb3d843c3505b9e7a2b5a82cc2510d55415e2d38788a06300bc01686ad0d7240c282ac42d06da06643d450538e023c542738784a0a3028c09e504f85e60a9a5bfc3f316fd413621680ef06d91c76345871d0c9e1a1a825c57b12814126006800b001e2412820c5c30f093136356802f005a1aec35a8c4ca063312c4a84d778fda23ba5ecc22f17b2267259dc22f16750d4e1a990308973104c25c4c498ef610a46f14353801e0034005904111da312419a832d1aee018402f802b00520d4c49680fd0ade101409386330f353126005800f001a4104476802b00520d4c49680fd189215ba611c729184540be817843e82cf11040b3843ca08f1ca42fd87a4a07b0c146f387469aef003c006800b11d6) (ReplayFast.packedGroup 6 0x335e31e89c1022a15e44e4463d86fa2bf402c8be90daa1db41cf856101c202cc3af411599b6278431e89c1022a277469f89e513b227342348cd6822b276431e89c1022a026404e863900fa27948558f57139a336c4f087730bee025c02d805d08d22b1c38f89d111de12545c88e370f4a134c65e4b0b8dea2c2a861c169087d430605e834b01ba26d285fc3ed21770c6c1a54e218b7216dc3f24dcd88ee3882695c2a519671cf437641158c7a27042e58114969b0fc4561c5c50f1118f64f28cdb13c21dcc31e8549013a026404b807b00f2016c02c807d06fa42ac31c8e8b0bee16cc29e8cb3158630943d489b901fa0e3c093840d1b9a2d32561ccdb13c218f44f287732176277404c809d06fa18e403c807b00fa42ac74585b30a7a32cc48a891317ea2ef4561876318b6274435c8d2a996717dc2a4809d0132025c097812d017a32cc2b489b9184a2454257889908c2156a85dc9e50c7a42ec20d8cf5137142ee04c8cdb13c227941be809d0c7217dc3b987a9122621c45de90baa17b026404b8059025e04b405780e6a17702641be809d0c7a18e42fb89e519b627843b9807b00f201f467a860708723a2c2d98ebd18b62f442aa83d5136a26f40988cfe9587027404b87630d5a2b0a5aec30516b942e637f830b0e8d42de5b58438a16b1cac2158e1ca14303141a84cb584220d8231eccdb13c22bf404e8099012e01ec03c807d00ba0df465a89dd0c7217dc30389e513b23a2c3b985b30c7a273466a86cf13a21cf425a872308e21e942698913177a1e144ea86f50dd518f631e89d92142335a859cafd0b3e1d7c1978d4ca08b1ddc82250a987de10f2701c50b0a2e1d1266dc09d013242a431e87b113ba380c66d50b189a21672564c6c7159142be186844299b7279457e8cdb083610544dc90ad9a7a26f2855c09d0132181c31c50a98b9e0452853c6c11935336e4f290a7139a2764854891517ea336a854cafd00f601e403e87a90f5a27543bd87790e421c244de8e8b0dda173c77783c11791336e66d8762a14f429c4ec4c7787f631da853c37d0d76027404c807b00f201f431c86071d161de43b188ef172230943d489b9082a26f484dc335195f1d7c57eccaf139a017457e909d06fa279484d89d8a13f0d7c0578af4a12b0adc21e4d7d8dea1d043ce83d508792bf61be8d5108ae15844ea865d10ca02bc57e857084ef0e2c13b838495fb32bc4e6807d00f601e41be85611aa2115c4ea865d10ca035c744864115fa277432a89d10d6211843b188f1117619b40ff89b100b6088404d8097090612846be8225050535461be855e9a9f05441e84b7796ee34ba6a5c6f7212a19a257ecd4f06fa427c4e0855f08ae32bc4e689d90ac202f4230809d012e01ec03c807d13a21abc4ea865d10ca035c74489e515fa354448a885b109a330c84788fd03fe120c6a550a59ada10fa851c6150add427e84f89d8a1431ec44f0846913c9427e02e8549195e42744e6837d13ca426e57e909b166e245c6a8509d88ae120284dc09d012e12d4257869d090623f44e84d519aa21e944ea877b213626f257ec09d013201ec03c807d00ba17dc31c89c90ad615bc2fc8afd08b63a2c26a859f0cba02d4432509b8cba196c432875d00f601e403e87a50f5a1de42078e8b02a2354c2d1509982a2168a84bccc50f4d4256595890b0f0937266e48250a127026404b838f0259424606e8560a11f19b43ab834ca11b1c2c23a86eb0a52117a845c32f065a42261ee8a34a10f1b1c38f4dbd87f636f2842c91b1f2b1f5c21e4061870e01841c2497188220c8c4b88f95075d420e15186f0a0f70d7c1ad817f20f54206197835b20ff0fdc1fc806aa0fb0cc4329835f06b61a14343817f09fe41ee169806a9623197436d82d116222c3283cc33b067a23b283bc2a107960bf437650758d962e62839c7850f121bf41f387e2a0e30e6c1ce8046a0df05240c247058cc61c123fbc7f7123141b632986888a8b14040c1806a8a87150c2a2506b865e4042832c17102a541261fe8798a07f2534201879aa05b216c4268f4d0cd9406e12286a4a02f123c35350159372004c008801511d9403e328865311d9402e56f8b69035a0412804d0090c321e22804c90d0fae18827f6c3310666017a7efc7a717ce1c7416f8ad69eb3009c012866e9873109429a836b0e4230e27a1d01b0b3d3c6e18d836a9def05fc0704ec3940628a450e8a2d10f2287a5aec30b1601002e0058b5c9cd3002c8044e678016402a72bc00b201d39060058fde913f002c44f4bc580162f126f8c00b2029368e0058df09b1b002c7614bcb80162f2a59fc00b167d362e0058fec97d7002c5f54d8980163d0a6bdc00b1e3531460058c5096fb002c73340818016020203fc00b00fd00ee005803a8107002c041403d801600f201fc00b007d269600589a496c3002c7344b1d8016362a58cc00b1b112c360058da295eb002c6bd4ae980162c72035c00b00d525460058b0c929b002c574494980162c6249ac18302ee0f3a498c4f509a924b627884d2924f05d40a9492185860a9245bc00b116d241e0bb815491d30c6c6c687629183142c5be48b78e421c8c4d288ae8fab23d42bb88e88c630d741b0839b04390d4e29d84ae80bf002c72b402f8caa1aaa016c1d5047100ae1f6878c8053119c2328af4803f2d6c48381f715ed)) (q (ReplayFast.packedGroup 6 0x26b424184951c3627441cf89b113ca1adc117841b1a72232a02cc05900b6273408a89c915fa1a0c23e8d2e98cf103c3d3437d86fa016c7ab89cc93c3109473749d5873a386a4dec01704222bd2492c41b045e3c6a3c5c33b0ebd0da605f834c80b3275402d89cd0dea1c2402c4099865a03f41c78386811b005c070407d865a2bd484f801700c101664f08059195d01ee0f9868680b302344e081151392016466c40798eee0f8c82e4059863202344e08115139216f403d807900fa0164059833d016e0ccc4de8e890eee0f8c3c58909109a026462c89ac8133026404b812680b3016c4e686cf06d20162432c3dd20550da67fc89ad01370e743b64059822a272404689c119a2023402c80e7013601f403d80791d1226c44e08115139216f404c809719ea0fb401581271372016c4e6809d012e03ac1b48411137a0cec4328471091a12ba04dc92500fa01ec03c8c671d12016c4e686d1011a270408a89c907da2b84484884d01360e7c668409b8632026c04b8db9051124963b989e4811b016c4e6808d124933a6368896c997f106c5ab8c2498cf016c4e686d10136025c633408d822a27240468ce891e717ec5d7408d9a16023402d89cd11e6082c43280d11a2523ce03e807b00f223cc744808d00b6273404d80971a6e32fc3698288997f016c4e68393197e26e43b183ed063623c460190c09a6f0234689d093072626e403e807b00f223cc744831b07da344c484837d1e21344e03e807b00f223cc7448d130ac123ce685808d00b6273410b88f31a6e354606e8d4d87320d7a69bc11519d22722685c05b1a162732689c5a70055342e23b8d5099e30fb46854c67842e319a565c3e30f0d26d62b080af0add25b61cf876c811b26c40468d6313ba1b044ec496588363c6a492cd3f13b902366b189dd011a274408a89c9136225944dc876311ee2cdc4788bbd00f601e403e896d0f0e1e142d385ad1d16275457e875f124a016c4e6833d06763d24432496d80b6273457e807b00f201f43ba877719e21d7c4ea8e8b137a120c19e833b12da21924b2cafd136a1d7c03d807900fa0cd419689bd1d120f8c4b2408d9ac62774565808c936b016c4e6877713aa26f44b4c33516e9023604689e4924b26f46a683e30b4634dc4da408d9ac627744dc811513921d8c4778b9111e22ef44b4808d124a1dcc58b8de50f0e16fc2e089d91a2642d456b83ef0fc9358e02d8d62975b08945d650c7873e30a2862c1e10439302e60584aea16703742b250ad85461bb284dc0dd06c121465958850a127026404b812e990710446414fff8dee3ffa7fcc115139206f4197832d137a26e43bb83dd082242943c34d3795fa134469b42dd887e110c16e830e9d6b005c0ef8af49c130c6c1b7405b80b627926e4c647039a19aa6b2c72f1c3a0b9c31e4d138a621ca47fc4cdb917619a266bc01901c1320666287ac87bf33f43d3405d8b7a2c5a02dc05d07be016a629cc0306a10f7e1be8365022a272457e83df0af227042af846f1ac9016e02d805d022a27244ee8c5313a21c8c2be89ad01fa320264bc2b7057a110a640c6b10ec623c460188bb0c86026404b808d00f601e4492807d024e04b484980bd07263a2481a89b103fe2e747c4835109d20fac1f688d298a7277402e8acb822a27242be8ee71359251615a830e8c4f0e3c1ad405b80ba189c356866100b6314c56589dd128a274435989b1072a320466d8220928b2514565c6ad15fa1afc35889b115962742629c6ad0136025c64b89dd0d7e1ac44d889d1071a314a64bc6ad01e918f632186968c4f189c20a89bd21360172313c62713ba325c4e8864300ba0d941ef863d122a246c66187d70d2e089484d8115139201ec03c89bd086e3ef44da8cd5865a3ad2313c05d15fa189a64bc05d15fa33544d88c9713ba189e3b188ef1722189a66ac05d0c7a24545fa88ab13ba017408a89c90c7a246c3eb836513b20c347d883de8c7b2bf4313cffd2159017608a89c912d2023449289b9083618f44d8837d00ba1f644e88cd513ba1afc45588f711de23ec6998b9115de1f5c3d6862713b217ec2fe822b061a367477587ef02ce32f637d87e28fb3106c32186b3045e1f6434b405d9a72274431e89b100ba24545fa88ab128b33544ee405d9a7227444dc872106fa2bf44a289d500ba32f43bd8d1d1379017602e89d906fa26e431e89b1083601ec03c843915fa01f4744811b137a335c68986ed0f3a0ef43af4d1395fa01ec3c88dc90d921a9266bc7970f361bd41ea9026928b26e408a805d06fa18f44d8841b13ba1afc3b188fb0fae27643db830d128a10f265ec07900f601f408a89c9188642cc745462780f201ec03e81151392310c745841b1e3640a44da8753216501764f08d1313aa01e403d807d022a27244dc89e121563a2c02e87730c7a26c420d8afd13b21af41be8e090e4232f437684d119ae189c61285f70b3d189e1868913122e246c5de8d330fae2c5c57c8627088138267048d9c80bb198402d805d0e3d42ce61285f7216542f611788c88c7b18f44ec50ab8b5a310c6138b1699b7026c04b828903be0a1a66bc07900b2335c00b82a302a5335e03d805b10ca05441524c438bf2310a31ec9b90c7a277456388ef15de2e4420d8cd7195620c43d64cd795fa1c8439189d10d9a303a31ec63d19ae26b41cf8be92179) (ReplayFast.packedGroup 6 0x5b42758938a2c3082c343515f977a2e1a8aec30d1f613886104835a979f25e43218bce90371df447888ef177a2e447dc8e2110361ca42ff87a4903710a45ed877d10361fbc8394e2191de2e447dc88f1177a2f6c3be87a917ce18043f78ad71c4241ca8adc047095d2e062088b80853f0a7c0094e81882a3a028acc3d1034e05528abc79d22ab0ffc8a9c3fd00d545463cd879707fe2f121d1c35b07460d8284ac2bd212918b615c862ca29f0c941139028a29b055403581a707fa452e14b83ca970f16047118b86a29303442b04b119622283c35c8a8e96231ac435f8a1080b30164588454580b21512838c05920e141ee02c907aa1030164840507d80b241f2005c059001539a602c8e689ccf01647334e5780b2395a720c0591c812f1602c8bc49be301646f84da380b2368a6c6c0591b192f2e02c8bca967f016459f4beb80b22faa6c4c0591b11365602c8d9498a301646284b7d80b22df2009c0590025004602c8010802b016400a4b1d80b22c7258cc05916312c3602c8b0c95d30164574404780b2011a5a9c05916a501ae02c806a92a301644a8494d80b225324a4c0591291241e1e883cb034e241a8a3c53f0a822b6a8a2c6b104022d6c15e834880b7016402d8011002a004c01f86a8a287190c3588668996f0e4c65b514180b2175c2e9806aa27f037489ec17d0ac135de18e8d77159908861678220a2770e4c76051398ca2194c473513780b2395c3cc913585a20d827c0c059002a3e02899c7bd0fca0c7c4a0513189fe14042b2512f80b2085c7f9868709fe41ea896c41b156144ae51d822f150544a620d836c97032e043b1507f80b241fa893c2cf224b060c205512385a60b441b1512188222e0288fc059129a1bb26b1c059070e1a9c6b186a4a23b05dc786511b8ade446605781049be706bc6f951179a623e2221dc22f0d66190c0ff866d1172230c5778835174e0dac133843b0691445617d8250a22701642ee85e100d54446662863c99031c8c6408c16a21f174c2d1510d88361eb2881d0fb156e1dd453f50fb8ee61de453e4e2b955e1dcc558479580b240fc87e910d0dea1c243ca894d0e2205dc0c085e522060cbc87d83d1160a0d8415181f3043a18c41cc8e2b2222443c558877914f1444653d87791569443e3a789a98d7626a2715ce2b1529442e02c8011002a017a881c059207e44344a685e50bd2440c885510d80b2440c81f879908020fec58e8b192217292c8858a4e854b1bc437582f70549442e2bb857914b21f0c4f651098af227b2883c0590026004400a88a0a2031bac88086eea20b1ff44025103a07e43f474151018cba43fe17a82a4a1fb01642ec85db1cae368a81fc059207e1e5a87dc05907f6368c3cd818106b943e602c847d1eae1a0c3438e290a020b4403550f78d061a2c25a8653008a086a87ac52108b2134a879c01b099a0a9a878c6cb0d492dbe3668b6ea1df04041c550ed8416397a786c1a51e1943ae0bc81c4a1d306bc87250e78b662c5a872c1a70b3d438e0a483d0a1c318347024825904a20726b9c77d1ae5437e1178233040543761f7830b0879436e3f187e70fde2084480903c970323ec3eb88ef15de23c442f8bbd0eee0f741918bd1208a2f6c73783b1075e13ac0b187e305b607545c050518b22162c0ca9050a1b303fc03f50d7835602ea13ec05904fa011a86ac8731e65434e489853486e710941918372a0cb069405a9064a1a31cd45148a33219f11a451650cd836e3482865cffd184e4112864c425218321cc48987ae83b7076c146509380b21344264814902a201ac5888080a11b4114841cc271c9d40ae50f832314393fe627984d49faf40743c24fa794ae29445038a531ffe28d27cbca5103fe281a7bcca1f07ba3b0a79cc0650be93c6652b86f714a13c4606280789e1b02d40a94ee5943a27a450f84111d9d227e02c8011113d3b767458a649d13190c744490f8c86243a745ca830af227da744c6950d661abc50a4e719bbe29842d98a709ccb39742d2859d02ee13e42fa4e5d8a3213bc29d4e5b881216942ce817709fa17d2726c0fb0add391e1218382917f071c0e48179117d389e0bf840c9b9b0e541e981e704a536e602c8013002a00444754d9b896212cc27b84809af71f5c70a4d6383562d4a69fc045051134e617d805a9a6f040c2b74d2f8af227aa02dc05900b530e61918c3883eb096c0fa40c38682030a25fc65b097d1ce619c8e268e6f01640b9806a8bdf1cdc04487388bd717ac03385ee9a2702547864029804a00a25ecc6b917b1046e1a0811a9a171ddc7cb4cf5806a3b72677c77b1c9912fe25f908c99bf115c6e64cd9929e3b92668c3ab1ce132be3bb8e64981b1af47eb4bdb8eee337a5eac77d1f4d2dde2958e5a95971ddc5654afd8d663de2460c095118121863bc886093cb196472e49dd8ef6391a4ecc77b1b35274632e908285630ac478c49cd85e63ce2490c1e11241272605a8cee938319545ea49b98962146c25a49b180b2004c0088015115d26b65ed837d80b2004400a80131349045650b8247153d027602c8c0c80b7004c6bd4059822a272402d89cd00b21b3c4ee837d1a5d025e10d868880b3025c02d89cd022a272402c89dd1a7e33d466889c0812f04544e4809713ba016c5bb89cc812f26e408a89c900b627344ec8d3f1382027404b85790966))))) (q (q (q (ReplayFast.packedGroup 6 0x16f45335275a4c62aaa939c73b06f9499e9338a5aa4e3294c3918a56a4df296455a811b145d49b652c8a2f063a0ec2935c2d500d549a652d8ab724cf046c518525382a6499421b8433017212842389252a4cb021c639921e9ed30c747b452639456046c52a526180ea297292fca6f140215ec55a40b98172054c8e78151078a1d7c22b805ea4bb31cc22a8082a4b70cb41af52599f2e287a92bc611221549561ca876aa4a715c40808080a47f294454c8a8113ea48fc727525187320d7205cc0b9239e069c82cd1950ac1108e36590588173054c05c8409243e108c2ce40b9817210240a985a302a20f1404084570ebd02e605c8409243e4944706879ea4a310242d1524f949630762bb8a4e8f3f00540088c1d0901108e30880150022235205cc4090b46108c042879f0d9202e4926c9270f391e7e20485a30846167425086070f6e15c43cf923782ea3c3290ccaab0ef62952211c4090b4616742fb840f08c21ab421186c9246d108e91382f905fa128420784610d5a108c533519581624862211c5f7155238bc30391951aaa2a9c21187a9122a216c334920ea32b15c405a9194a417355455587a9122a244c42d8bbd155238bc905524b9c5e1e1a924ca4b2212293a922c469155948ce536857715154876531920f8aee2a020a9d20f21d2004c90e92452466054a922c6530cfe48f20a9d21d241e054c8748013239e0eec3ce8c730b3a17dc0a4833b05e20bd4207846123ee49146aa91f90d5a2aa47178aab0f522454489885b177a19a43c3924787da289a922c47900d6083416a5243867647da90ed20f21d2487400952418afa280291fcea91d59487690e92338cba48aa90ec08502a6005c90e91ce82a7483c0a992330ca619fc91e8013029e06bc2d08c7305461bb4362873ca47b0cec17c923b853a07c2919c153241e103c23086ad08122744250859d035e466400989e5246648e62fb9237a3f235545558a910f52245442d8669246b38bc55452338f3a0eec2d15225a3f22a9c5928aaaa44311a455251f9a3f24892725c8ab1435054e00d801702a619cc240840900ce392c2ce4153a41e128435681530cfe1b1436986cf244231cc9158013035e48ac00981ab0ae548c671d877b14b548be52c8a4b245b15ec4f6522b85fa0bd43765221881e48842ce85f7035e4664009809d0dd60bd40f8831906620cdc2d181750f3a489c91487a9122a2fd43b18a1714b207d4517522994362a8c55a8f011491054e00d84810812487c0338152a40f481c48a52279c7648969048ab693332e444cc8aaaa447108c537522182a6487e0d781a70b41054e00b81530b45487690c8560a42f485c03a921b94ba2944529846914ad48660b98152a42f01d452d4923863a248a073c12b025a05e407352159506294c5148fbb13ed484e52b8a2d150e398c4fd512ba2562832908c07514a9483e308920d894215aa905c6690f0a47c68f88a62a40f216c90352098ee62aa2903c66d152148168e98a6e9c430e6c710520387360d6a900ca97154228645238a3108770c6c21d4fff94362a645518a331ffe29228ffcea922b947f612b81f09aab355454851fb90b647a28fcc773155547de32c875ea3eb1edc3cb51f388d22a0a8f8c5bd150147be1ad83610732038a8f6c577150d47ae18d8f00a3d319a454851e787fe01aa45bc8b70e46270445751e5865e3e6a8f1c4e30b8d47860a4817f07a1477e37a8784a03f407c45350e3a0fe438a8eec1ab034a0f4a8edc2f9087147662eb8560a3af2a842d98a74a3ab1ac431e8b8d971a1d8a8e9c5771519108e2bb860715191086210842315ad4746307860d2337004c8cd4f47865e3d1a8e7cf4318e6168a8e6d17706c1472e2ea8d890f2e1c245e2817502fe3d0c2d18c730ac9215e42b8ae2a3930cac3f651c78ebe0cc4199803ea38b1d741af51c3958a03742b084fd163a395c1098362a19b433422051c18c9a1b1c3524e8f826e3a3a8bdc49522f546fe07b83a8a37b0ce419b805ea377193436290f8a37306a419a83d31be60b1415351b790060ec28dac84705b946ce121838aa363158c71480e0a35f090c1c44ae78d9a123c57351ad8c56157a6f6c1ef1bd946ae24d803ea353005446a51a7a302468401d51a587da10fa8d1cd390d4d01ee230807a9593193456451a189361aaa8cfcb69020246028cecadf0a3a38da8cdc011002a23928ccc52b035e0bf40095197820215d28cad1810d55464e39a8733113d464641087e6a31f13441524f95861a3e54486518d865a0e346cf518b861a36a28afc6c114213b3e1ee8ecf22be21a28c4c18101c50a1e143828505920c4a8c3c32d071a391a8c2c06b230711fc2af51818cb2195c01d517f81c6019410e517d977a371a8bdc6cd0d5120968898560855b086483d8688839b073417082ad104945e60f481e3050545de199833111c945d606c835ca2e7091c1c35171987a02728b7c5b30b2145b62b0855f02fe13fc035516b8b3e16740a484c900d53ba61f682db087a0d24482825d104b08e4412820492731dcc20d86930c9224e215bc3ed0ee621ac4848915209610fc70f8c5b056e3f7c0b48ee8a2d310f46038348a2cf0e5c1ca80469bdf0ff46f75165872a1db28b1c7990f2e179c72b493987da0c6c3d389151226246c4268cc7177a1f5c1b5836d18b62b84482834b12aa) (q (ReplayFast.packedGroup 6 0x15ac5b48613113e464c37686ab052a273234fd23508c21ab434f91f30b4e2aac3668aa911ea2c5a8f9c37f23e54bfe109835aa5fb28f42348a42a3e71024366859d0c0e299c5548aab154e15dc54091f3150d4a6e51b857714751a7e05c84a10d3e0dfc42992110d5a2aac36b92d30ad615c402f85f702024a6a969c33123ed0dfe1bf91cf25ca158234fc6d70d5a313c240840900ce16742d18fa30bee3c346a3869f25a54bee20d8a34a5f30f8c1da52f78ae24bd6057805ea5e7197414f86eca5e3197414c86f0a5cf4bac2b0414d82860534973806aa37f0e2c1c191bf00754bbe03a8a5914b6297471d8d16998b33147fe52ed8ae21d7c080865d00754bae2ce92e50b454ba62cf90590e6e02c4973c5bb00fd40ae45788a31142239c47684111e0135666ac902aa5c7109451b528990de4a24250886f25c6473c75b92e583524652971c86f25bd1a7e3af869f0715489635685f7244a2aaa970c6110c2615c439c889f1b26017a96fc4810812168c0338f0d0ae14b768a487a8a44b452491252db951227f42bc8a6aa5b3474c55a52d395564a6e94d9224a593296c2128a46a58b3a74520529b9482109452a5291895218da944c59d06fe102291cc41514a147ee20a8a5aa293105452a496783fe28c2437c5d5189d214e2e58c4e86ff167482c808718e502e6429847106fe214c94d929108ae11544b380b909fa118436a86c90d5a21bc2d3914923f514b6304852ca29334f41fe843905e24a243af486f881e2ba4035814924721692429c967229221bc05c84fd12ce0dfc250848122821b2414d92c10cba4b4c37782fd24fe14ac429808290df259c43791498ce619fc7b9486f817213f44b3837f0b4e118435684a1090215742ea91410daa1b24437914891eb355447a486f865e383c106886ea29348d496291f922924802944c32f2591259e4b3847125110bc617a82f105a94b5e533857b13f1410e217833520854a261bf896725124a6e22b84550de248ac56883c70b4a06bc94d528981720dfc9448ae907fa173c3db8798a513259c05c845708a61184944856aa5ab0f143af52c785361bc295ac57714194a260d791f90c224a2400a4967a56a11f405c92b512ce0dfc23086ad09421b342ea85a7258e47ea680ca991562340455b52c7a2824b1c17e8e6d25a716542b551fba3f247ea962c42f2589259e1bf89670ce64b3a968c439252306bc94852cf8ebe4b3619e833b00bd259e05c837f256a169c2ea84a10dae103c56f92c70bee40dc8fc8966a59728ac54d8a1323d62902914ca4914660c6c91452c98676087a94cc75d0cba4a62963d2c5087206ac0d78572a58b10c42b5861124af004c92b52bda46a1d8c4788cdb1521383e1978e0ea56b02e41bf84fd0d5a313c33984a10d8a4af42e8806b25824ad2961c29711a94b06915829b0dda1bc495fc4cf0e794ad62e785a723f2347495a8aa8a57b4ae491592b3257a133c37883c70b494af69158573257706ac44f52b9954e4ade542857714cd4ad6553876311e22ef462d8a2aa5671654375852b0e794ac65fc915c9ef33de451852af8ebe38fc199807ea55b2a34955cecd14dd11d62e8806a86ff11d433984a106fd4aa63088012a54f181c2fa8fed254b06040c18360a5470e3492d52a183e2020294fca4b14de046c510529d871e496a94dc52b00294a6605d807ea51f2f445284475a51e02e4250920d035e16543088475113e15c2947d20d0bee02e494785d5244e169c2078967a46a259c55452978ae63c342d2529594b6291c5508aaf10f228623cfd235244e1e143cf890910d2216c3348a51147a2a4c4328a0ea52719043558d548f3f48d43cf5291810e069c63985a4a51f02e427e84a1213a0dfe219875f06fe15c2584ce5716114a363088014a5134a2455449678f0a259c555528985f20bf42d386ad0d5638bc8a451fb955248d48a4cd550f0a23d68fd89088f3f2ef43c28aa882a73bbc1fe83ff077201ac27886f0817302e447a867324561e7c0a99289035e11c48a44e0fa0fe0d8247ac8f521d21e7c9448e0f02a611bc8a4d28300bd383e47a90e90f3e02e40a9842f1c1e12848a48561251744642b84fff9ffe2ac2944c79f0172054c90fd0b121cb2cbc670c03b007e15ca47ac79f0172054c204921f2132167470790e50a56005447a808324fe3e04303857719c149fe364873ca1cb1bbc1e385a29c1f0bf456880808f3f02e43cf86732456054c70781af24ad383e05c879f0ce648ac0a990b109424394707803b0ae5383e70780108f3f054c05c879f21d2416493f815321d2495a82cd0590b3d49fe0a980b90f3e0bf45688081094249fa943ca59156a28bc727831d250b3ac448a5253a2021d8c47888ef18062e443d487530ef649161a58a1ea20329745518ab114662b3418e884096ef2a5455a8ab3248a2a7a3cfc409243e11d43cf859d16ee14ac84e806922011e7e204879f0b4511d617e8e6d220102e60a980b924a611d423b9265a39e054446a447581721b3c0a980b90cfe494c23a926524d6181c308801500221f563ea88e6a4d72cbc92e859c88eb022417a82f118e642642d180810776052423a926aa50700442919098a503426446a4ee992aa3ba293fc561015e15c293ec763156949ee54d87231549338e1998ce2a4f32aac3d48913177a2a14554878924ef) (ReplayFast.packedGroup 6 0x1cf233fc67f065e11ec83f8e0f079633fc39b8ec385364b0a3cfc32f09e2102483f867f079633fc70781510e6e0a6c14b925c84ef02e42308277254e1e7c43787970f3a1d943d883d5242e3614250848106fe1b5436492e925c23b0c03a8a51140e294c21d8a34a42f1e7c953886f04ee1e742018e5709e20a543cb87650daa1d7c975933b23891e7e13b86c90f3d214e040808300fe407a3cfc2770daa214c953921710a61ed413b86d5254e11843568c091ff64b7c2d39337247e35543cf523f8daa1ed46048ffb266e11843569341247d4cde5508a97155e286452393238e461f6291fcffb246239244898bbd0f6a1f0c99b8641247e352c99152f988d2294296fd2df0ac24be49a453418bee483297cd2df0ac2128471f92f69ff73fec55b485384ee1b244294d93849e0e0a429d35104ee1b5425492df1fa64a9c42980b926a64be406a81790c7e18e43b286090c16407c0408d9326994be695392df1fa6214c9a492a704ee1b549a8935324624b7c23c84a91fa6214c05c92e925424a1c2fb901f25f239249a58915198e4d0c7d352f9a6824be46c9875d26ab4bd403053539532297455b8aa315624cce50d933314654d4696f8fd301ae4a9c429847926924a849438e3f0102407a9a6cd5926964d347d352dfa54e128496f499995522a94925899912054d3e5218faf140921e652e8aa31562286c43c8a48a697356452d8aa1155e286452392c9045e1c8c9a5534d823628b45148a03143a08bc39184252697332c29a52c59ffa245466392c4a6934bac8e78c73268f021c8ca5345823a1daa9a1c11b1452280c9958a1c9a074c041608d029ff729745518ab114363fec52453379a5a38fc99b53418eca0e5c7954fa79f4e287a99fca0f1ff628f299ec32d0722496c3af933b83ca260299cc411147d4cde45188a1003a23b44578ffb11d54cd65048a2126671bdc81852a78d9e09da6a3caaf0b7a2a1a60ec36106b60e7407142958b463e8c6a3427784ee0a5495386d3183a4ccc9374c1d8b9e1754999929f00ea3072999c5cf0f6e002a953c2770d8a4a9a841d08317a14a9e14a85a7254e2a7c55a8aad0e462acc998ca59265f2f446138ffca54f0a549538276a65b1c8c7fe53078e424c1a953c67f0d5a128423e86d3254e15ac2fb860700ea49845298a570e464c3a994ce3b26514a9e27e92a724194cae1178d74a6531e241ee8c5b143d4c9e1ee83ed143d4c8e5e88a56a6433aa47fe4295852a1e5c990879c985b4c4c3b188fb0fae4c8c6168a06a64b46f43af53238236363c5014c2d985a28d2990c4a1246e1eda756ca5515522a1475689f8a63f0e0c08e838aa63b05a4221525393c6258c52e8ab124a62ada98dcf0d0b3d4c6629a8a40852b0a5413b86ad0d8a48342fb8aab24f64c3c553531394ae046c51652ef816a00ea957c075149d3cbe7978a5ca057296c52785bd14953a1e20a8a52852b09dc36282949c1b046c29a8a1c880f036c2b042c1899e3a1a14ac295099e383214ac27708f61ab495786d326260534203867f0ce648342fb829524c201d493892ee852b40ac1ad8361074e0364067806b05820a54942429f853e4a12989c7b326251eae26787aaa5e70cb41c6835aa55f09dc25084a908fa1b4c95792f3065a4bb2957c7b30c0e18da91bc607246d101e13b86c5080d40ae1988333255e40aa98bc06b01be2092929cb81149140ae04082c0880f101c92982770ce61b4c3af8319066240aa91bc59f246e15ca0a6c087029a184c2cf53138c0e4a42815c33320554be6944875ea5e74a7c03a8c1d24dd4a86943860b029a167a944cf27066e0ce4450811b119d4a1e26786090b394a163768d3925421cf2929c407065a12849765107875e064c09f501593de3aec5044f55876a3d541d842ed8eee4be2160cf810026441c6dc9015003a0b041768b80a48b296450b8a9f155a3fec52251f3a322080a82cc41114853fde2088a36934b0c34507469f864629121bec37d13ca269213bc69f10de09dc25487970f6e182c7fb859e908321043b142778d3e21bc05c86ad25124c4c98b879d20b20f542fb86091fa602f4975817f099201ac72b82c523e61b5c94392f3223e4bd43ae82771ab2491452c8ab5145e4a146685245a48a494c880841524e14a1e3909287248b44043b18d1711e21d4c3bd8c0324894c5e989869f10de102498ac6070b394c4e34f886f23e947ce8f9928899df33bc52a5311874e2602944d2890d3d4c0637582f70de13406528853514791a7e90686130d3e4c04366920d1a022dda868cd2b0e46290c4ee8a569a57294c4ee8a3e9a031b34308901f09424b7c23c85f708c21ab469585612282165414a8e6d0de21c843208763261e23c445d8d009a57184480f8d2b21a24c4280fc011203d4c462fb82950dda1c843b188f111764c3c7afca991ebe3402987d2311a2d407e6dc89b10026407c8cd528b852a4c340404d2ba1a201ac06d80df01aa34aa868c65d25ed34ae05e8d2b0102434419b928aa1a34bb46ac90d09a57004c69550d181024bcc72f81f30ec623c4601834d1462434451352df989e4b7a986c23d03e14c2e0088db91362004c453801d0dee450a984c20703e14c1e52d8ffd156d0536042873d02994ba62ce84cf0ac241649749305810a1cf2981ca57193e28b2980c69f0dae47ce25086551c0e))) (q (q (ReplayFast.packedGroup 6 0x2aac90c927b15222a6c3cf8915198618f4509822f14810f065a283c115d12d1635685f503062d1213bc24b0b2e02e48a0846f04ee313c800525d942a2abc5498a57244f28b40ff8c1e968b0f341978335258648041f68a2a89030bdc17986aa87830ff45a2437f86fe12041e0437f88de0dfa437cfef121112061bf845704961654980922486ff092c2cb80b904ee0dfc240886f15d24974627c9272509120627e85f70d5a313c240925d0d8a0cf419d9368989f165c8a0892720020cf446a492786760a5c1e9437f849602e413b936d250a165c1e9925d05364504627424b8496006422a845708da0dfc2ce446d8f3a168c7d1875f077e249a1bfc46d0bee092c22a8457053e0dfc3039226a49b1ed460452279556489c5548a55082a35e493c52258c22184c00a520b8a561cea8fec6090c160052872ca6d1e7e2a2a236c607049611542fb8457053e11b405c84610d5a47f4237847121ca1b2c9058335072a391a905d1f91556482c97092df155211a454850e58bee115c23086ad155647e469e875f065e43943cf51fd88aa3e8c9465153947616f451b514ba4ee2a12872d235122a216c78aca91168f28ac78a8a1288db092c22a859d0496115400c846d168e168c7d1924c968f092c236845508ae0a7c912452d944207fc504446d849611b412584550b46052429691530f3914b6125845508ae0a7c35684570a5a2aaa4ccd07f079514b669e8aa723f217dc29648f58836291245ecc2514791f56128934a8a5b1f543b143c18c0e4ae214fcfa305824c0400a424ba4ca09dc29680b908c21ab4125829f07aa2664597859d0b3e49ac9b18b4718e60f048fb83fd059e02248728409246a1b542b088bd1dee07ac98f920111ea47e492550e58ce61b4445e4999853e092c932827701723c0c84c85a31f460efc1e0899907fa1d7c02f91f703d617bc308801305fe1b5418b499984ee0a7c1258f030b460efc1ea935d23ee17dc92e91f9133122f669e91fc853f092c13b80b9053e49ac9b1833b22950a7e7818fa325020cec954424ba4ca09dc45e90e5165e16742cf916b26b62d1c0a783c1059e133c13b927f0cba092c14f527f899e020493f86ed0ce64d5a872c8bd04ee02e49b690e507fe0ff403584f1269b426402f50e5917a02e413b936d21ca4d3484c936726af1954429534d817209dc9b692650a46354c3648cb30ebd439605c827726da499433986c3058232cc5ba48bd84ee02e46df879d117a43921e4c3c90de122f605c82771b7e49949a693572132168c4298655117a1bc29abc59b079a1b249b7534d817209dc6df92650ce61b0c681859b079a4a1619e805ea4cb49949a6827701721ab4942936d26ae4d646a990990b46020404183c10e7a1bba9acd36709e24d629abd34d26ae02e413b9265250a4db49b88d530f3a42644295371a69a4994160921724ca4d349ab80b904ee4a149b6859b0f3a0f349b7c33d10a54db64e8859b0cfd354e3ae859b1aa536fe19d8dbea6d7054402f530ba6ce166c33f82c10bee32cc1e9829b054201ac0bf936926164a0a9b4c8e7115e007447288eb26bf1c8c9534cb3867a0ef40408cb2a6a317dc90b859b079a0cf49a85357a4ca4d7c777867305824a142fb934d04ee02e435692170b3619fc9ab53678b460f04378535f8ce64a14932934d04ee02e4356847b26b3455416092170b364d6433fc33b0cfd4c2e0d680baa50b49949a6827701721184597859d0b3e45ac9ad84cf029e0a6c9af928507960cec4738081115e4c2c00e52858536053c5978b47059e4a1432e8852a6174c2c5a0cb4115994d7e13b926522d60a6c59780b926be0f2c19d8ce0a6bf499413b8b4716e94af60f5931ea4cb09dc05c934d26be499495e8f031f464d9c30391f484f708fc1c1827b03e14d9e2fb833b23f22aa49b3924b07aa4aa61e5829d25514d9e4818b9115564d9693d87a4a57b0cec9b1829707960ff45bb8d5508c21ab495e53638b3a167c278814900d54d8655391f90ec623bc5c88aab24f63b0c3d3535f84ee4994339878aa4cb499413b535d9e064a029a6c27701724d34703903726ba0cec1518013029e0f4a9aed34d0caa09dc9a9805ea6b709dc8b583fd0f394d662fb9357a6a24d4e19e875ea6a3239c00e88e511d622dc953534d84ee473c0a8924311a94d2e293852b0d554d0e19d824b8cb248ec1258012a6830a5c0f8533b867649ca974ca99143628cc21d8a4892cf259c50c52738102020c03f9272a5c344b452152df883628fa6a3cd4714d1371655290af142519fe15183d28a5b09dc05c832f0a5a19fc27e855d228241fc6e28e0ea4bb19cc3af4ec3883629023eac8ef17221e7e6128a408cff02e413b852d0ac2035c06f832f08f241fc0358ec3079514b613b80b90a5a13f4627907f19fe054433f452d84ee02e43cf909904ca1184356925d090212a4250806700d21f5436a86c90a5a214c4e892df07aa4b0e6aa9235152219a4595890b25862aa296fc32f0796078460e52c3a4961e3493b8b048a5b4264132832f2586214c4e88d5523f217bc296901f053a0f2c1ea8aab062e49ec54d82ff044a092434b9337118e2ef492547d584ee02e43cf909925be1f544e892b8a5bf09dc05c879f26294b0e0a7860b0b4148ee91d8012a54f1dcc68b525d84ee19cc68e523f93a2020c90bc6eb2602) (ReplayFast.packedGroup 6 0x4d942fb927b11ee2cdc3568a9b1a363cd49a544e38c9e346a04fc8a10cfa48c449386ad0da62db43b192311c1a23bc5c8809f15422abc7788a46813f23bc5c8809f21a2145c3d184e3148623b63918a3e89c71c844778aef172223c442f8bbd0646342c27186f51be21c3458b815b259623b4391872b14ca170c82a8cd891db28547808a9c89c70c8c4778aef11e2217c327936f0d121bb4375821904220a2c49084c9076e020403581310666034c05d80eb1d39027e4778b9111ee2cdc69988f1177a14d43d387a5140a25ec49b89b7148628fc2138f710452027c6ed8b170e8a380c1f384e31d25027e51f8a43136e24dc4bd864f0dea1bf49b786890432084415288ed0992027c035815b0fce2e943e086490d292db652d8a5314ae281c51a872317b21d8c3ab88f711de2cdc5c88aef16d9383652a930b0ec5228633e92310d5a4c6432786d324d23834450928900e9228635692310da64c4c4938a530e464c3c2fb876311e22ef4706864f114138369898d590ec623dc4778b3717222bbc5b6811b1e1238325b6c97f1376294c5038a350e462f6411790b520aa1e94324869b0a262db2585cc03177a2b2c5858b6491431d7c19b8339114242c49b785a723bd4c6633e86d324c54c2e93d88ef17224c62944c6070ad61d7c2469288a597037c9b4491f82da247a953c3e3063a0eba914c1b91601466e2e59090924f19ec05c480194aa0f8c515467d803a19c433e89270e1637c48cd8d3d1001466e0a4832f20fe4a946ff83d0900300744938df10e1a1bd4369919b153e2ab455a8ab3145e1c8c400519b82b61bd4356876311e223dc4778bbd180634cc5c892cb23364a9c4f18963134e2adc50d922914662924558830d07da339c57c8419082e1d1c0fd850d09c62c02965c76311e22ef42d3919ba3362c5c523841b2519200655a877311ea200470f52a7a50617dc8b55283a37e38ac3b98aa1148e1c8c88651bf8f521e94970872325bd466e55b802b1465403e3b18b93136349ec3d34927803a19c469e892691eb23d455a44cba282167a260c149081909de1e284cb0b49007605c801d0982193c344936f04ee2ba477783ff00d6132484c923e84ef193c16792c104ee3bba473c9290dd913065558aa70da6130400e80b90d5a239c8fa8ae907fa1edc6c448e78ca619443ae927b0b9e09943ce83ff07fa1d8c03588ef0a722e44281900f0bee166c47387ad081e26c2807cb2f0b3e0eec80744c189822a9a827c431085e004a260c6d3003a02e4344848b0bde1ab4494904f041e077c57491f50f3a0f541ff831700d61d8c29c88fb0a061f5c26088cf081e2a947538a12a09f1a24245821b059e353e3ce8d890b9e1eda4d8c3d3209e46fa473cec32595233e19d83d305fe053c00947ab867a353a245c26504322ba200ec0b90d5a122c32788e7119e00749b788e526c61eac985922b035e466a467c8cf0f564c2c91581af1f01239e327833b13a20a8c9b684c9099e1bb4107806b0e7a0524915867e919f4dbc9b188e6803b122c68f848b0c9e1ab446787ab242e1654268930b245606bc4d892830026007439192a6a6171eac90b84d10b361654264867f26164d42467c48b01721ab47b288f7119e2cdc3a78e2b0ee62a843918697044a193c9b79363247e23ac26484cf06760a8c9b881f09ecb1ab43b148cf8916193c05c88ef17223d949b79363119e23ac91f8aa1155e0a8c10784c90e4645ac03587a7081e24d2467c0b909163d944788bbd0c9e4dbc9b1923f119e132426782a326e3083c376916b00d61cf49158934a6c70cf40a892c3165e1694960922b0992133c03593630021233e05c936f119e020c040873d0dda0a6c8b585a718b54dbe268845f0dd614a490b536d93a20a8c0f884cf0dda0bec39e448b955647e4245936d26de2a9c8fc85f724f61ab468b536fa6de2a9a617cc2f0f4d4dbe197927b0d5a1d8c4778b9111aa1e9c20792c2a6db34742455369a282159289cc48d08bd122e369848aa00b167c2ce8149098a01aa245d27b23f21ab4802848b0eba403c96185f71a2e2a9a807d00f22714b0e0a88b2f20020f342d2914108ea060c27985f4a01f194c328875d0c8249fc00e88af007a228c1c58bd9201d122e35690050172122c0a7868912524a0419d83d2a00b4b0c553448ba6ce1ab405c848b04360cec49483cb200a0f4a8d4d1410abd122e49485ef05920b3c1078aa725860f2c19e833504aa0bfc8d4848b01054d9e05c8688a587103c961528192524a0410d52a78bee4a9c6dc536383564d8a7c0c0111f014d8e0c080baa6c311d48b55079866a41e223ac5cd08e94d7610c8e0ea697465c9a5535ba00245029acc0b926af172c2af4f3980d23ce246ac6510ca623529a5d27f0ae94b0e3b18bf525854cc667f83d105ea0a9a961ca2b13a6265c4a982b715514aa693f875ea51b2a8450c8ab3148e47ac5185281859e0f3a93fc6510ca600ea93cc015029e169293bc3ed145d49967fe8a54996710547974c4fa6622ad25a2d27b15552666268805e817302e490649278d5a4d82250ca09045e28da1e0caab192228aa1bfce0f065e0b0c4cc4277a58e0a6c2cc84cf124e400465983ce84970b1437840b986fe092c2cb85950bee13f405c84610d5a181c308861304ee128436786d50d9215c484e889f242e0f043af9211065a)) (q (ReplayFast.packedGroup 6 0x11a43b989d712ae266c543919b145a1d8c47888f711de2fd49bd8bbd25122cdc5c882b7175e4d446f58d651e41466e356876308d2190c47888bb0afa337456289fa8aa7129400e8b7726c648749e8855324653f9e32e81f08aa711a48f644a58f6600745bb86d70d5a12942a985f7200a3f9c356919b15264d7c54b519b8a92185c12d86ad0b02190c8cd8aaf274e2b328cdc4690ee6275c4ab899b145a1d8c68b88f111f62fd4396872f177a4a243eb82b726a246d2802c5cb23363f4c2af80df09523caa2a9c5cb25224d5a252c607003a2ddc35684a50aa63f9e54e8a8f154228a442bc77310ad154e25287b3003a2ddc2a986ad152e289c3b188f1177a32442d38fe68aa71ab400e85530f663f9e98c86368aa7169c5bb87630c86185c2c088f111ee23bc5de8b371722494c2a98e2b164623f22a9c553155e277c39188fd182e1e9c7f387a48aa711a43c483ed145912963d9801d16ee1b5c2a98a9d151e2a843b98ad50b4e1294653cb2f065e40142cf93d3029241fc8f745538f6600742a98ca715262a5c5288723265e169c2525265955e4cb452d506582f205ec1ae4ca7a7a2154c3d9801d16ee12942bd8ca6894b18ec31b84a50ada41942cf4d4d9b663fb2653c01d0c862ddc3568ca70ec516ee10991391fda353483d80170cba4bc42dd928b257d329e23a85a7003a1ecc9e992310dae23c447788bb177a2e4466e93d5194e49ec9324ca78732084c89c8fed1a9a0d6c83d8ca7260e16ea9eac9ed17a227fa2a9c7b3003a2ddc36b855314c640149e99081073243122a9c01d16ee1b5c3d993d10d5a154c3b150058426082423a9005165e214a9e9c5cd0a7218da9e8ca6908d229b22a9c64311e222ec66e8bbd279e48d48a18553162e2aa29e7d139279e2cbc31d859f22d64a1c429819d07ee084c80f865d247a36fa9e7c32f0ba2173423a907f04260a6c3d591eea79b31fc62d53cba24602e29e4ca6f239315ec5004ed19da247243dd53c7890630629e2c22523a94d0619d9340a7870ed4209813ea7830a843d553bf86760f429dec2f507994eee14983ca8eb70c8c3ad4ef99176300c77c8872a773005c07153b7995a4d4a9dacae90b2a165c9d9c3fd05364b1c3ae83d0a76302d42ba53af87ae10f29d6ca4f063a28929d5c16905b94ea67278a1ea74f23c445d8cdd26ad46d63b983ed18b6107c2e3807702d246d29d2c5bf0e022c5a9d1c63d05ce1e9a9d0c3f704260cbc1ad43e58e060f946ed4fe785ce144c7f3539f8f0a2b2c815518f8036196c8c74207840e0a6416a539d8cb613444b04d4d99c23fb40678d4ca7370654301539997a2294a9cbc4c913a14b0e264818100d5435e19e92c321ae00429cad0e309921bc2871c32f21c601aa9c9c151067a4b0c5e683d32723184c150801096fb197419d8b7c8c531c74314538f867a4b0a9c6c77312120adc7b8c41d1ee14e2e786856ea71310c42178f80a70f2bf4569935083b70ecc0ed83b0a70b1d8c4788bbd15c144e632d84d122714e0e8a0938181be15829bfc57d13ed4df6010826ca6f34de4527537b91e223dc4778bbd25122cdc5c893511aca4c3a9bcc57d13d94dde048809308814dd603a8a50a6e7142434a51e7a59637bc8f353719cae1e729b6d07f065e4b2e1e683cb02924b2a9b1d36314c94ad695a8a08a6d30c3c0b34dd18ef637429b1c57715054d4638183ef1bb54d2e4e289f292d7196c4b55319894a15aa987c7730bf617f456b87e50b820fc43c4422d845a1cbc31e530b89d619a2965c29b00d5430e47d87d711e22ef41f890c30f114a265de88bb0e02450c2738b16a4a700dc01a8698a3bf2ba48b5518b8e5e42a620e87a68a0713242814307860e42a2862c57b13e92b0e1fa8ac29fcf066c3014cdd8d5a118466e80b89f6b0b0c8624f71969a3c826a7c4670e0219a2675c19d038b05c40e2483d890636d233eca0f176628f2156c101091a00fa04fc0690559007633e8ab51546027c4938ab119d6193c384801d0d1229740f98b6d14662b3441e8c6099d719f45554c2d81ae15925b6cf7119d519f604f89270cfa2db432787090d1230b454f8aad0e46353c1058215054a2ba42648eef0f2e01ac3db81751791353e50b8a59155a1c246a78ffd082a3dc448d8fb5145d30b63698927013e2db4384864f0d1219f43568c2c99d708645748eee985b1c243278d4f07aa0b3c7b8821b19d630b27b8c2cf0e12193c1088e5709920a9276ccffd149534a67fe8a1e96db2a9c33e927b24321ab43b18a5511de2e446944b0b8c16167a33ec6d3013e007438486f50d5a2a9c93d876311ee34cc5528c9b1425027e3698b0b013e19f455186ad1556138c50d8ab714ba1ddc5588ab5134e258c4f18a3300ea0c741f188411db21d8c94f88f1018e03045de8c030f0e327c37e854f1fce3d4a585c09f0cfa2ad43569252914317142e187e28adb181c2b6409f924e2db47b8918b013e0cb41c688a0813f027c7b8864f153e2ab4391867d14b22acc4938a2f1ffa2c2c489518b96da3dc4327809f0cfa296408d8d1b145d3dc604f8aa69b1b0f748c54b6d8da6027c5228a9f155a1c8c356867d14b214d448a8cc3198e285c117837317361a6a450c2170c9e3634344409f9142027c33e86ad16da1d8a79ac0f700753836196868906be1944329935496db48c427188ef1722) (ReplayFast.packedGroup 6 0x167c0e293190c71329e7c98a2498170a6c3d5427f8d5a09ec2ea85cf0f6e339c9048723030a09fc2fb8d170ef648ba13fc27f094e15aa13fc01d0dae061405c91390d5a156413d85d50b9e1edc9048723278a329c2ed8ae90bb2401416282cb04fe0e943b18c0b0cba0cdc9844ce78bb245543cc4c8d85e6079c12c4c0b91e223dc45d8b3711fa302c2418e5d0a7614742d2929702a2020a3e4c77b1d0906160c28aa7030a2a6c00e86d7030a2a9402287c90dea4a423e4cce70f6e1f240c2827b24f62a9456688ef17223ff43cb85d91919339e0c28a9b003a1f2436b8185154a49ec022827b159a23c447b88ef11762cdc5c88c0b1ffa14e4646d15514a91f260c28a9b003a1b5c0c28aa504f61f243db87990dea4ae23e4c1851e1e2a6c37a8185257e2a92188c23f04fd06162ac827b003a1b5c12d8311153e2ab40c283d5191a1edc22689491f0111363918643145e267c4ad8a590ef6105418e8ffd122a244c4268cc30fea217c60b88fd089a49b41d780ad03aa0b843e4882b107e08dc7b38ce69f034554796c5d90f2d323639180450d5a173c79686f50f2225344a481c302fe296431f812f0ef614bc1c98c8d14893cb62e787230172140c8aa8a591ffa245466190fc830b0c4413d81850f6e3c8c4a685db0f353c8e3cc827a830b2ab454f8723003a1b5c022827b0d5a173c78786f5129a1c440c28a591ffa245448b885b198634cc90e4185838605248b581850c12182c0668f8105420f4419d85a309a20202787c27b0b9e1e72188c55904f61ab42c083111e460f5479692370dea25344a4817f0ac23c3a91bd2370f6e0c443cb827aa46f3cb479183d50ab209ec3568581246e1bd44a6894925163c3e95f8f0ea46f3cb479183d50622156413d86ad0b0202e4281915526ae48dc787c9cf132628a45328e8714a61dec18e8763108223c447780c71806217c5c88ffd0f522f9c78752378ec623dc59b90fd91fa120c91b4f2d9e460c442ac827b0d5a2a7451686430ec623c447788bb10be2e4466e8f2d0f6e1e5c4a6817f0aca482282dc4c922a93cb67968791129a25240e18a570c7617dc7274f2d87aa140c8aa8a570ef6105418e8e4f076217dc7964f23862209ec79187b70f353c8e188855904f61ab487e8e8103861e7437a905b257e28a47438a5307ae0c743bd8763108223c405e885f1e46061295fc01d0dae4ae602292918d5a49069208762a517036c7e952418e461ab447888f7117634cc59b921d8e8a14bc605c6ad0c861c8c66e8c0aa1fb1ab42c089d7133628b43b188f111de300c42f8b911d02056c82d8a570ef610541eb831d1ffa393c5f383b11e1e17dc0988ba914d1416e0328f5f8c0e45aa740c94d0f390c462ac827b0d5a175457485db0b9e43f41ea83fd0ec623bc5c8831124121c8c39587291e123d7c4e78993129e2a0c5328a530c821d8c3bd831d1d0231244788ef910e6073c82d5209950e47be2bb8a68a1fb09ec2e787b7200b176c6d143119ffa493a045c71101160c4488f86f10a4a1cf27afc7210e463c2488f8a5305161dec1eb831d1d01329e13d85cf0f6e2ba42ed82cf1b4515662ac8aa70ab22a7c55687230c8609ec00e86d70ada1edc7af900514b23ff448a885b19ba329a7b2c56d0f6e3d947af4dff829237fc87150058b9e019c032832f23ce438c8b582f505461824305910a9ebf173c4a680b91ebe1e727b2c39901b2070c7004f5f8b9e40fc72b87910a0714e4281455984f6007436b85590f6e15b47af85d50abe15843cd83fb26913d7e13d87b70ada4ae257ac32d138a026476086110c2602722b6d0fd207d156635685590c0e48349ab45598c0e35342e7859f262a10242ac85bb194e2bd43b189c911ee15b459b848311fa2a6a57ac75f071a15ac656845b0cbe079457a4ca78c0e35342e7859f262a44e42648e5726e21c444a68737028e0d841048ce08b77154c53445598c0e35342e7859f262a0e6427685590b7648641fd826502920d6c27a821300d516ee761900e8ab30e643038d4d0b9e167c98a84c91cae16ec39b925084f709ec2ac8a8d1562007454c8ab70dee2a8c3218b770d5a329c5198acd07da23c445d8bbd19ba2b8401587530b4e16f44208f7714dd329e13d8559151a00745bb924104f61564546801d16ee1b5c1cc857723da29ba2acc01d16ee3d9400e827b15322a8c47888bb156e2ac45f286ad1ebe2ef430b86f716ee16046538a33040228cc4b189e315c20fb401587531082139c0b685590b8d329e00e860704f62a6455186431176337455b8ab1177a1bdc36b87b3208a401452e8ca70b4e1e149e791f8a3db424406e8ac5279645028dad37f1505466e543857d13f542e62348a869c3b15ec4fb45538af627ea252c2a303e109ee00e8b770dae1ab4252855304f62a4c5478a970e461dcc68b872315022a5c4c789cb12961d8c47888f711de2ef46998b912172387420e930f1e431bf42df8b1684f71ab413d8a9d15422a0c79087630ee61bdc47888ef177a2e449a88b170f4a411c3d485bf0b821cac20f8cd89e432a0c550894f1326273c3b186f711e223dc5de8d3326a22c5c30d85bf0e8a1cac987427b8c863c845578723159a23c447b88ef11762cdc5c88cdd11fa4994241919b241236d494187ad081e0cd489c939300be1974151827aa33736d43d24f218d5a)))) (q (q (q (ReplayFast.packedGroup 6 0x3f92891c01d0daa448a9eac3d716ad4cd653492e12425448e891825526ea498498dc075140e28d498d9323274d21165288a271532298c540884513e9448e04f856f020244742b584590a4200fc19b875f0cba448a98dc07514a5095600e86d5013e09542b7911d0ad61164290912389aa019c2ec931a9ef30b448918f7906b54afe3d88c08a44f2a045468a0d264628ea338c6d1072219c468d4fa7861a45a27bcc0b301c5027e04f8f791452027c551809f14a6007436a811a9ef3027c54d801d0d9e4afc12a409f803a1b3c04f4d4783f22e221b9cd4706e62a4a6a3cf791ab23e9c6a386f7208a242442d8cc715ca31e45024d4794ae28546a39226a66729a499a8a4a813f4afc04f9305a74e49a497c930526662a629d3d31315614cfe248848d09aa4472982c4690236289a910c2f904b146a65578723156d38f654987231531383604393049a03140438f409f803a1b3c04f49bd8ca638f204fc01d0daa027a1b9d33f14a1027e04f825506e519d66808a9886e72aac5489221266d027e1b9801d07220cb44de89270da219c404f91a88ce319d43388e0c937b00741b989bd0e2e02e49ab924c937b1b549e24373803a1b3c1b946e3866226f21b9d2bf0dc62a5c3218aaf156e1c8c52d801d0d5a286412a856f246a15ac07584831d12231c46688bb1aba19ac0f993a706e6291a9d3c391274d1b8e371801d0daa095454853d3a5ea2602371c01d0daa1b8a95fc6d500391b8e9e98255803a15ac24684911a9a15bc90693c51c7e1d7c88e92bf04aa4bd437186e908660bfc18b82c985920b2c1b053d3a4422aaa9e7c4c90b9a1672462c8c517654be652e92f914ad4f2e5fc932a86e708bc1b953c5872238fc196933d0ebe018432d92f4a74f271403e538b9212376a9c1c01902094b8e9718a4a9e5b1c4c796511d8b3a44742d2537f96be219a9bdc4111cc500a60638028a6bf20dc7b34b27964e26828dbc3230eee0f748228411236d341618287271a094d6e38a820f0d114cb610c8688a633149426a530f953a4c2e521932b14294c2654d8a412656284a983ca85037a27e2951c21725454b5e777859f059e05d403552bf8ade4afc07f889e971310f421f82d903122e2295fd13919c14ae651d8d2f146d4a9e273930aa543289c3218a28a52f084c979529187ae28b2945c817037d25864b084750b39321e05a8c870b4a13cc2cf524185862bea4b0c4cf12c148de1eb8840a43b2544162840aa3bf06840d5812c9e1b167c31c8f0d038627228e9c7850f120f7478c50258022004c81288a6964f1324593514580ca4e2a676cced153d44062de8a6491cb294c51f83dd11c9401627985a49eff292c2508e6f146d3d96501822f14513d7e3bb92a699db4cac5224bf18b2e4d6a472c32307611dfe09f8bf1061d0a7e32d84d1053d140e0a88ced0f5509ee5778370838b03e401d41858536302c57d88e4803b06140e2801d156a09ec54c8aa30c862ac456688f1117633742814029818200a2281d1d31f4229ba0e2c1851556061400e8a991546190c5588ab5134e258c4f1827b0f021ab42c081c50dea25340ad850314662b344d488f1040222ec66e914326ae29bc791846701820c842a08057108221cc1eb877e8a0709ec00e8185156a0714388894d0dae3d949c193c8838b173c05c93570a0629bc9b88a331ebe28040e280c514ba0f5c8804f5f95622a8c2e780b90a064dc45198acd11f61f5c4778aef11e2300c45d935714de185c54c89a712c6278c3568107038a297418e83d71d4a451488080c11e461be43f2881709da29246318c790ab3062c0df444da5d615920c2c01d030a2a440c2801d04f62a542268a8f15261c8c54a87b7159a23bc5c88ffd14a23e4c67391f4889b2a445498a8f0b9e1c8c56688ef17223ff452881c50e223d7a0e2c5cf0172140c8ab4185830a2a9c0c28a9f0ab209ec00e86d704b607147bf844c9e47190c7914f7f945e2ab43db8f7f1f2725342ed8f8192921e6a791cb5b005219a2226c1c5030a2ab454f855904f6007436b825b0f6e3c8c1ea8f81089907160c28a9f155a156413d801d0dae096c0e28711145e181c8ef8f7f94b20f5c22641c584f6173c0c28a9f155a156400e86d704b602e4281879d07aa45542264185838a15640c291b513ee15ec5328fd31f36181c5d441c584f615640c281c51f263dfc802827f21fb15847ea855ea00b1ab42ac81c51efe49ec51586f50c2e2a9456688f111ee401445d8d33166e014c8a1874511fa142443dc043088e21ec4454fd59f36473a7bfc6ad04f615640c281c50dea25340ad90fd1faa1d8c39188f111ee401445d8d33166e2e145ad91431f961d147bf88fd040214c402b84471102121a7eacfd5030a466a7eac27b0ab206140e286f5129a056c87e86ad0c2e3f5456690058e4623c447b88bb1a662cdc5c28b5b22863f2c3a288fd040213848024fd58c861ab44fd876311e222ec66e93571fa943f651689e9194e1ab42bd8a2126ae12ac92050058a123f627c9c5d515d2173c38890049d0b3a144fb41c5830a02e40e290fd0abe4b5a13fc27f1f2627ba87ec1c5030a09ec2ea85cf200b299c2bd8f938aee27ca787c57b14cd09fe2be857b14c1071613d8185038a27dc13f80b90abe3a162bd8a6484ff173c8da41c584f609fc0c291f5017244e428186072542) (ReplayFast.packedGroup 6 0x4b1c96093eb8b320f3a87bd001054d00e687b86830d1612d416782c3160e19443d58038a7d3105c1828440a7cf0cd41c147db8fb61f8c01081fb04d94f6e1ca8ddc92730c6c49c93daa7cb28dc25089649fd73fac5724ce799ce1e5a93cc4d124f14f8e26886f2a7c33ce46804dcd866a0e146e6838aa7bb1ea43d2840f0e422df29edc7730636106c9f453d7810a053c2cf85a509e6384c79c85f507a2060486b93d709aa006c15353d789a20a8c03f53cfa5fa291a9e5d3ed14dd4ece3688ff2a7371ddc3bd8ab69cff1d2c37c804285df1dec1918e7e8513085c7728258850b1c245b693671e090966144828505de09629adc39b1bb9231635788c51b3946be1c991aea693173c3d887090f2d3bd677a8a98927324e4814533f98b2280299dc3d7141240546038978a66713ec29d533188263da2981c6fb04022d6a962c3ed27c5007e359801ea0e72f6c8394ecf87563b3a0a9c70902a5453600b914c97d71ec45f54f2d802e3cb292dc33d24b546e60d791b880b30cec02c52998e224eca8e5c65b2531470e1cc91c2a2db14f48b650ed88ba43b2877c33921dd31468e58c50a1b73d6486d4f718ee63dc200fcf59003d344e7ac8d129f0f02547c34b09a2aa2c22839c77720e537fe6ff806aa1af054486b4939806a24e27efc0931fbd36867ac8da09b1b1ddc6c6514da29a056288bc6b3222d24067ac89009c8b1dec7224f2d86723cb2682c6af1a09496e3ae933aa4770cbc998501f802a407a8dcc0852371424e3709092a26f01a489b4059854601626b2c6b11ac93fd61978ff483eb0d040fa42318c9608c2116c6b304590dfe034837ea43715749a4519d867648ea8b7c49123392ec63bc8bb0a2db1dd48b74079863a01e263cc31b18f145162eb840695eb0e3c57a50f38d1a2d12176c31d05d9248e3bb89229c430cc471050ed85a645b2647c659191d361e32990ec99670eac6594b078ca64d6a496c08921e5151622a892c88bb0b4c2a244098122024c22143778e123cea118c72704621a5a13ec72705b61a5a103c72515ad053604f814d08ba40e41038f050ade1db488e90711cba102425a4207813e053422e90390ade15ac3b68767223a123472e8377081212d48b3811f0742272413e8d870b3e2ba43c9878f040e0b5467086e9160d0dde32787091ee61d7c05b837703c60cfa7f2cfe514ad3c16327870916da1a1222ec14d013e4f6c3d8845d0eda0e7c1ce92109c8b10547fe8f051ed107360e68e4488bb486c04f845d0b3e4fac2b780b524fe1d7c1bb876c9bef1e446fb8e5688bb486c8a2859f0b3a4f7c9f58391065a4cf492d875f0412117432f5145a43605342cf859d228a4aa43ce817508094aa627a871a855b15bc156856a9fcb10547f25295a7ba245290dc14d0bb215bc99f856a9e1b28047318a32919715e44fd414d813e05342b584830eda15bc0758f0d07220e6c465864f1a9a1d7a465cffb24f64b145298a57146a281c20d822f0d6e232a786c14d013e1db42b78f0d06ee04049544f0da43615bc075814d013e15ac94a864f0ebe02dc19f81e30d0e1a1424f870d08ea3c3294acd591556295493d8ffd122a4f94520521b813e41f63da8766a0b315e44fc50259d9a2a32788c21725e53b96108907c9ccb15e45274d258d6e08bc6928bb29a1f10547324cc590b220cc13348e5a602248437845518ca21a0a1b9c41113d505360a6856b09062a5c5508a5b03b72adc55791a9198a23f20a6c37324361ddc2a8894b151e2a4c4e58a6307ba2a6471e9239265e432c7fe85a70b8a170c37a8e2f0dfe244c8589287279e1fac42f814d204a167c41f82d70262076a2a8c3730ade15ac30b8581091a154454e8a650dee41144818b9110ba2a8c74388e5138a04044fb88af139e264c4a790cb1cca49ec71f8a2891cb2a8c7438a9d139e264c3bb928311ca3ee45f3939a8aa315ac2b780eb0906027c77285511a1e11a437b8a49208a0c8c9f289089a1f2ac44ab899b13ae290c82c8d0f13f63c44857c09b14593c4619193e69a1f275c4cd89571cca28b474e8be910b2285459b86b31a1d3b969e88a6e9ccb0f7418e93e28aa31db41ca839126090dce1b98a5b154229b45458aaf27c21544518839107360e745238a1913fe104470cd3cb22b915465578a8b14b60f5c2a889ff073e0e5c94a455187ae0c740de8e63018a10441a58a4718060e5443490af14310dce1b993e120e2027c72d8e6509690dce9f093d72666027c72d8e6506e615446b6c9f50af22a022a8d3d7266615445278a87275a28944f986f71e210dce9f093d7138a0e7c2b780eb06e515462de84b522ce15445168a1f1dca35b470c45518b7a44246ac864307ba1ddc64f930312121bdc35787f520ba15446a553d794a62a745478a291dba36641cf8a10a667292c5318a61144229a4999877715c60e541cf890d1fee4f5c4f750b995162a0454190b915194c0e6ac8a2d13f64c0c1f180c51ec14fb69e88a62a7d727242b753e98fea0ada9f3c2b727cb331c63c53e3818a3ac675882b6a7c3027c3b653df816205cc07153dd998e4c229edc09f0ecd4f6603a9108a7af1f5c7dd4bb5942a295c54e8a93145a2ed49855213818a27e2891ca271b3a280a7f2d21314d1027e00e86cf013d3cb608080608ce336247968e5684ab249c338409f803a027c12a91230f62)) (q (ReplayFast.packedGroup 6 0xe4403e82550ebe3cb499e81e522fd266607e83970eda360446548a7914e2daa12ac39104aa1db2465caf501fa0e5c79680e6914f02745e94339807205343088c2b114e4f149308c2b0072053430888a7278a4abc01c8c2b029a184445393c50c26362419c8fe5108a232c510933b1495232e01c814d0c26362461583390c22229c9e293d8867303f41cb857106723cb424682490079229e32787090ebe3b5490b833713310ce61c383890eba0cdc19c843705ea0bf49f180808a073a1c4fb8a291cc6294a18bc2cf1ddd0a761ca8dae807300e43da8503053a0c5c91a90b92796232c55488a70bee3cfc55548a78ad615bc248848d114e2d864e48b4f8b4a3fe42cf48a795221f0c45348cb8072501218bc03925810a76281803923f21ed42f78eb321724f2c92a829d0bee2aac91a927b155216f467d429d866a15ac2b782ad0922040c8278013053a09241e5831705fd00e62818039276e140c01c8b4f16c237ec2fb8613020a15c424188ca891749ec45189151986122a465caab1146245466188cb14ca298c47e8a68919735b474588fd11962a1a6fdc56f0e72272408285a50b3e021c7fc4b61969e00e428185ef066a34f46158dfb1b1210bc5b085691556362430880471a7a391c72e876519ce4ccc25784ff21392d865b081eb0715397625884571b35391e21783351aaa1db49f386ad044a0bcc1e583d524f62a6c983869726fe37126fdcd3d066a15ac22d805f03d607bc248904f119e0f2c18bc2cb062d3626308861324ad340e19a842f1c8d2d3e2818039218e2aac4578a9124f62904498ca9b0fb2284a453caab1482106c2b5856f090603ac4538c6b1eca0dc2453d27b10b22cdc245ce89153500e6281803914cd039610a868a807300e432986510eba122c281805f02a2039430886130022229c498846d0ca2194c02f815101ca184430980110eba03e405d8e1b0d9e3acc0928b4f213231cc72e84b4926305444578101085e02ec1e6817f01d1229e28180390ca2194c02f815101ca184430980110bee1d7424586d11bba1d9c1ca839f169e426449888a6969f2ba43c982930f55229e0a8879d07fe03a405d80eb204a228c48a88a716120c6c5154b099a5e28ea453ca41198e44a2451cec3256503962b5856f190e14842d2403981ca34f4245803908db0e8470d40398a0603942458d3d0ebe0cec19e88a30bee184423685db178a176429d805f0d9e11c401c446d8ebe0cf419d805f1a7a0c64330846d178a05242d184590ae203ac77a927b1482443420d8d2288db11b43ce84c522a9228e02f856b08a61164762859d0bb22c246c487651c35039624580e48393176c5748bc51bf50396368875f067a0cec69e8ddd0ece017c1cf80e50e72184c0e481050ae2114c3418bc50f221e3c83747398ad615bc22c89c90b49140e281832f1c7e2dd43af8e391816214c9c98151216e2f343098f930022418c15087ab20fe0fdc2648b4f0ddd140e91f850314ca298c53493cb14de1c8c39c8a09114e1f6469e8a368a0748fc4518781217216f4a038d030cb61974429939302a22f347c98fff203e140c7098b2ea03f05445e685f70c264ed400883d527813e4e2178431203d340e91f88a30f023e4c681878b10a54e4616782229a07501c91f88a30f0242e4681848d27221bd42b588af28113e4e19e8f92a8170b4411154099ffe17dc79f540791461e04a02c7b5163d3e4e9c98151179a50143098f93002150160a88bcd0ade2cbc9eb8e1327c241dc44f53b58f021dcc67e9282a7231e0485c84d11a061bd49f090b10b4617dc912814905421bcc17e907907960cd479f8ecca0f30b4c2064f93854248ac3d582d3169d3cfe3c0805d12062e449414c3f81fa30fa451d23f280a228c85c936f115e3cfa45bc2cf20ed22be19a89c501fa0e5c7608611209e0182451c8a3114f3e4c3ae88a702a2501c5e683d12722140a453c65d0cb6017a451d4091f261d7c69e93f111963b349da833d067641e445188af114e22dc3ec54099f264ffc3af8e390cba017c07c8151280e15bc5e693910f55501691f90c70e723cfc85c47398e723e4e7c98ce68e731ce4a02875d0cb6197402f8151280e1eac28183cd0542184c21c54078f2645542649098a80b4ffc3af4739866a34f41ca8e390cba500439c8151020210c45e69403813a0e1aa00c03b007a0e1a9ffc33b067a017c9dac4d1276a25343c79006a76b0a7c9da8d14a47f48fc960c7b51d6548fe91f864f0e124554960879ca7d74fac9634ccb99961e9a9fecf610f114fee26785a2a7f3085c90153f7864e1f029fad0f311894fce1ac83d0a7e32a0c9138a86a56749ec3d650b782a2140c95985a49bff3ed410e82cf0f55302e19783fb1bfe302c6f7803d010201fc01d90b69bff2ba4132870f1bfd4f2e9e58a64a6df4cdc55b52b3899241fa5a7c71f1a022d3a681c4d11a064dbc98092b31cb54b461ce90e2a47f193c38584c92602485c68192b3097e16940a8923ea1c70cbc83f908106ba086406c806a8ce31c2c871448b865e19c41fd93ef27e24fcc3c785d90bb62ba42458c1d210205443d5876517ba0a4c968868aa7e70fec1328bc50e261c540a490e317ba3fd414e8b31966210e29f8d3ef07f60cbc1c882551dca0d6c2458bc502923fd29f7c64f0e12122c9f6c68901721a12960cae90536) (ReplayFast.packedGroup 6 0x17d60a686c315ba12042fa8151078e338485893e115f517d60a686c315ba12042d2859f09e613449f085f52456060486b8ce09e5b2b74240814d260e49ac8d1814f029a347479685a508b2496a935c14f24d54c1e643809d16a61a92935c14d1a3a167c2d28e1309e613442fa803d03020cf47d5cb0921ad2b760a69307090205343c58adc9a2b0bf439d4adda6a62b743af8d3d078a167c2d285db1a2a49cc22c912305fa396e17c86aa9a2b0f0c68a911f00fe418a56ec03d0ebe2b741e285db0b4a345422c91a2807b00f401f86a695bb16742cf814f190e116401f449989322b72498c9c1029912060a6893126363eac9c793e11cb64c3c9358e07090149ae0a68fab271e4c3c4988e5b26364f8493584818f163ce493991ab08be13cc2fa893509020a9a935d38f1eca40dc00a801319c13eae0a6931b1f56127624e856a9f5717647d5865524d53eae2ec8fab1a324c2298dcb2f26124c3e32b865919c14c263af833b11a90df69c78f65206e0054009803f06f9468e35386a305f61cea1bed1a306f94c1e32a916b0bb249ae68c89c0a2d7053459789c0a2471cec21150b78836332a7d5c5d922aa2ba42ed894d05364faa7c9c7110f39385e1ca8e169a2b253468a4c878d4e34e43514931829a1934589875f067a23568d5856a9197006c858926a915f149429086a290a7496c3af44c188f6455212ac0690b9a45aa0a6c0390c0e05342b7856b19160954197875f08b612445f488af09823ffc42989311555214e197875f1c7e42dc42944c18ebe2dd464388d484ab00e4303814d191615bc2b5825527963bd4248848d119617bc9db803f06761d7c0f781eb23ba227c260840f085e0414863912289830cec46783cb07a60b2c26048cb81d60c5c7c9885325ea3ffc9c9833d02a203e486b831b081e2c241b683d510aa300c8379305267d0956303856b1626232c24682ad04aa3eac01f5305a0b227fa498ca9124f624c2962c4690fb22852959ca13154a4abe35b8c9a924b2a8455b8aaf148e28c44928a1923520c6c42c86b7045e2cdc34b874f199549fe58487ab06760202891d123155549e635b8062a24748d493d92790ee61e9c4898917177a34cc6ed83ed224628b293ccaa1152e2abc5188feb1431495e18d8e7ca4ab02040cbc33d032d4926117923f8e46332a8e6c7730f52309c6ed43df8ee60f7a8bfca5114a6297452b846914b54346327829b1be21bc2867c773185d41be18d8c58a0b327dc4fd846913e93e4e19a8e39062e214c0a8938f0b4a133c7c950258e3a10fa80fc68705a21a0a3e9d27b0fa53ffe52493cf147d3fe618d93fc9f570cf45ba4f6599ce053c9c7867f00fd339e042808724f1322e3d885cf1916339c8aa84fb0c6d3cfe3b284b49e5b021c9eb4f0d95621bdc54c4ef5945228cc51890cf144d3a2e4a9899713a62c02723c94b131e272c5804e198446397a6fdca31148e0c6c5188cb913fd36be07e839728063b026c1cab719f633247244d6d949e28ec9958a0c99f7296c50c932b148d138e27193c4995b0cbc3af8317007e054485b86130ad2004405d835516112d862388ec49627194c3c54b09a77a0f42492caa1146228644928a46919715bc2b580f9091a49fc3c5805e915f0cbc3af88af07223cb403e81e52802194499e8fb527be4fca43cca670e734164542456d81f215c2281c103113d11b602f810516250c5e19d8faa850b27bc5368a2107da2d5a12ac56b0ade1ce42488b6080770c6c962403980720954281803b050a4fc418b8a5d1e5e2a8c5588a491436386450043178a060954142803b008e00e40a686130c2217dc3b888cb122a246c66387d718fa0c5c39189990ef6105458484691a8a4dbc241857109ee041488c8c55002e1d7c4c08cad0eca15b2142c50304aa00e42368ffb24c20a14555446d8a0600ec12a8039029a17dc3b88915198e11b436787670f6a3c14984924889ef12cc25884f70a750c5e5418e87142245744fb403b8a06095401c803b14ba49845518ab11492286c43c8aab073a275499586b7061a08bc1ea8e3f0eda2a6442a88590c8622ec4198b3719ba1a641339139090607cc97b91cc8077140c12a8039029a17dc3b88915198e0c5c465839d0eda00ec63ed30f14ad00ee3b8891b0fae24546618cc710b631f43918999261238fc01d4c81a5c6298c2508c8098fb3a1c5088a3f14a60c3474e844101d606c46c1403b8e46266458488fd0c8600ea584ca3d2656283a4ccca0714a21f6451a48cba6364dd218bc039029a140c36789d51d661ed493186110c9e1c241bb875f242e078c10d8595062d0a1632782848a07095401c814d0bee2fa46ac90c7266a2f4c3b88915123621346638cc30fae2bd446585031089232e01c825517d2431c5e986d5029a17dc83388cb0f69140e6ac89990a0623f4241857101d644a45844bd394ba3cbc5378f0d1519232e6ac8771122a21344658af5949e29844f98a2507ae3162465c77112361f5c465905913334b8c4f78a211f76292a465c64f06ee07240f98eef07aa232a3b8d0d10ee1232e6ac8915123621343eb8349143e31f44f4477199a24bec3d6433998d6288201dc4830ae203e401d8cdd12d5095601c82550f6a0ce460487711dba3acc982477181fa0e5c4658571094e1dc219cc2550f6a495212ac039067230ac4cc9211065a))) (q (q (ReplayFast.packedGroup 6 0x213442f834912f20d2c0f98a1b017a158475b8b1d0f2617a43c78e83075e0a2c16a827316de022c5554e5b87ae3eec72d90c7140112760ff86bd0dee3d3a159c84d1132041c537906f18b203145248759063a0d4452e81f3032e29fc2bc8a8d1856286c02381ff15321b3c81c8ab70b66156c23084b50d0e1274134c6530559042e18d88b911862bbc41a8ba71c1209a4085834c84bb2d6c3a38dc9056609748f95421951a15f4a10544594c629cc2d48a80a88739c453e8a8b0b5229b2a20c7b1287f1e643cb83fd1631338607e8335071e0fec132879901320d741ad862b019e077c670543d980621cc43a835106421eec1f587e29d630fb4758516388ba458a3b4c6cb0ed1404e80980dd0f26395c23c85669b3f19543658d9e9a0f326c6838ffca45322bc26a4303887a10fc181922899c315cc2468ce0a87711a453c54398aee42e2a1bc01b04123b9462080130922366a1b4c32106d150d632686c50d0518fe3cb84fb0c7d50ce23b8e28a27f037c1ce913f025d50c629e8a7ea85f1ec43cc87970bc7178c72b51a781f2469a955c39f1b853fe65e98c019b8605325e9c39518020e6c1cf8bd298030e6c5198a6f072a29241cf8a01018a29fc9558a8d20722adc88183ed0b663fe25e9ca3314920c6c5008a6f032e29741eb8c5910922bbc63c80eb18022f4aa16c64f155550ae197835d2102037c168806a984f3924613932891270fb41868893087950a666382b683d307a43ae84930d4a1cd436d8fa30025509e52c8079145d50963278df10d12086410882a509e601aa920c5d50bbe29342fc8a4ea31f49048c75423831a062c1b65421a1222802a0fc611092a468aa0ec763172644327f9c2190d0936463638ff282bb06240ae8d90a83727b48378a1ea0831bf482054199f0e2be299cc30d045636442204b8d971a1a5274fd2a51839032674f80c8969f053c5a752158a5215aa19cc339146d41ce7fb94149adb4ce490a4bdb9ada2a0a450cbdb114241caa06c7272819505e0f38250a82b29845108fbb13dd188e311874aa82719644c050cd82ce4332a08c2c3054d503e1cc835aa81b08d431e51c1848e47029ecc1f3017a3d1a719c7cf155a4f6454947cf9c661f3c50b53b7a76e1692a05c4590ad550265328a630d621d8aa03ca4f082228eaa01c0450511500654186b5150d0f661ec843d05560eb29bec30d26f94fce32a86cb20354d9e384936706ed4fc686389f8a6134c24527526b8d9a49aa7f1c79b1fc61e5a9f5cb110ec54f9e0228126a7434e842d253e1808a0a0a769c9b31da626ba9ecc6bf14294f5e54b8f89143144d622e9134a79f2a5c60d8aa0a7830e9414051618da645829dec0b300bd4ede9d0856aa437486c75b53a18a4211645a7506d842241b25d1cba30ec54e3e55286bb15214dfe5578a2d07c6295a9bad3711cae44d29b0c48f08bd4d0e51686bb144d4cfe6c2879c8103195c32c8080a03f193c80f533b8eb20ec24aec95d0d31083e329820f0d094cd65e2806b0f3a0b3c342531b873244ba7f1cd971fc5399e733879aa61f2abc35d8a9680ff195c32c807ea61335d451d530787da210296ad1cf0abd39a63b280b91cd21c5a935c2450d51496e0dd843ea4ab035c4e05213865e383c1fb82c307a138d622c8e34a32f195c3af516b83fe0f5c8b2c31d22d144f63ae845ea2470fb47fc4f6187da00ac18d8f6082f3071c0bc913ca1ef193c87c50d7839e028c5c450658d7a352a19fc01900360cfc71c505f87364e82821ce691f41406e39a901a9b3f091c1ca8d631b3d40164578459190d3ce636591649cbb1cd437948d594ae39bc521433d873a25f212ad065038d065e0a6825511aa195c32c8655032e053c0d7833c95bb193424a8e5d0ae21db408f8046832f2b740cb4f2d998e31aa1bcc439093d065e0a68495029a235432a86590cae1d7412a8197011214ac0418151093e0de421c4197832e027468a86a8832f3cb402d86a901020bcc0cb4f2da4160bdc92a433d810a01fc19e849e91ab095430988d499fb1dcc67e87a491ab053412a86c9191223546434e138836291a645c96514613226293852b0d452b76364814c91ab126c96748538f121bdc923449fa1ee0f4a24ec62f0ecd126617982f70d4909de315876684ab053412a865504ee12740a6427795ba270212acc89029a095413b849f1916235436187170172126442948d5829a095445785a502a223524b0cab11436367454c449f899e1ccc4b04255991205343648255029a468c56e91aa86fb127c31c42559912053436482771916053412a93611c264c1c9c7837d007a1c3426880150e6a2682709cce726a601fa56ec15115ba2cba708c0671c2117d651d8f1b1449120682f87a684ef17d413b814d0cb2195c04181510b4a148404480870902465c21c4d19a42628aa1bcc6a906f21db23c5c4cf0f15322619d91f702991e2e3998b5484ef1e2c13b4931852e0f4213bc4810bea4d4c3af8277010517d60a685f50caa24c48b5815115bb401468c45f595ba053479686c30d9617d4821833b0036053468e8e132686088c0348f391911410e0a68f2d0d861b2c2fa8add0676053468e8e1300264d0ca0590369e5b2b7483e4e5b9d4e286a709cd1d27ad17d624092d5029a34742408f2d0bea345456e85a50b3e13cc79c8e1309aa410c22c8e5b2245) (ReplayFast.packedGroup 6 0xc745e7458f9c361b3c2c7876688d7136c23547ab88360c6c758458f8eca18bc25940138026442a251c0650536447a189c55f0b2a117a054c41b19561e9c3d680eb0e9e17dc6ea8b8c81074394054808304431ed466040a981520e6c6b540a981521ed483340a981522a84365907c815302a43da876e81532a5c3218a4714622a2c55b89ff037a0c4c1d588eb044a08cc11a80a904422aa2054c31b156e106c4ef89a312be29f4881807f18863ccc43989b516ae21c4054854301de0fa41f588110fe61f9c09e85ab0976163a110c317152e190c5238a310636106c44f87ab07aa3844110843f10d6216c4268cc7069631ac05e80eb0ac647642b88cdd094601ac1658282913f34243098f648f57227c24883171b720a843d5846c91d7291c545831313fe2adc20d8c8b198e21ac48a8e1518860f5453e8aa9062e227c24688eb0f564e4c1508d090871227e2b585710c2618444e4889f18aa2c22041ca47156e106c4928aa1148e28641178a8b13fe06f40418d831552193c5ba8fed286626f26c1caa1152e2aa46c1832f062e38e4a2588eb01ae389e2b184fd0ac1020e55b841b0ea647e49188e2706d60cbc6638b751c7221ac475843f07aa020a6c1ca190d66291c1178d8319f617dc42c856b166e4f1aa25d07f062e020c4754313956e291c518831b24620c4aa1bc6570cb24bd45b4403f808a0e6407d80f9286e00fa88aca6f0b7a2ada877c32d225d33ce2b481ad190d2bfe6448c87035a15c212ac30d03fe106c612831b199a24548b4822710b621343fa83e907d630341a6864515fd0436196833118aa46ac08641a1873a0cb46798ec103420952642c49519a6321428f91a29bdb193474c8d87a22a1a9a667c75d20fe383c39b83d116121b7c6f64ac99592126c12386c70c9a124c8e090ef007a0cdc6678d870a05512627e8361254a15742f64bc197821d8a125c45d0306196c27e8455049601aa9ffc4770aca117434449bd9a5a26f468e805f08ee50947a441bb83760584221538b8c2615aa97dca3f14921c8c2fc87790f494bc67a7938aa36317dc56f4083865e005c06b80830ac6158431884fd22f301942f84dff8caa3472041cdff19c501fe55b85f914f9016e32c807f0102020c02d5153a2a6291a8bbcb91188542262d98a769f4b42245234f2f87a20f2c0d390629e5b3cbc65992fa9e4f16cc6174ef78b66299a76dc41b1471399e714806a9cb7038448a8cc708360dc2713d231062e47e2045c31b011535168818edb156d32f61f6905c9933400471383cc97f3177c7334b1fa0fe11e456249b5984a106c79689148ffb45dc2f9ca3b0bf228e2189cab7151627fc5238a3114b602cc7de410d835a15aa07fca33149242fc55b4011963e1ec436a876d12da0e543fe80108167219c5c8886b198e392441891288023004423e80b281cb2c241bc40b38daa2c7c2af8b1d0f1e0392008c6d50eda0e545cc896d163e1ec4008855f0ac63e848d885e7163a02f47cd8017003202bc05992f70ade1d7c24190f50bee197c94c8d590be62a345008a33149229740de808b87ae3c7463140118daa25b45cc876d072a2c7c3d8846f08f200442b8856f090612442fb83130c2a34240d4808b17f203fc90c8aab197a04342f9408b8ae212442b787b109060c4c30a80850e7a06a4684847921ea11bc4da80bd01162fe68aa92cd0799022e2b785f70ae2120c2f9808a936b15848e5878f0dd5022e6ac856f03522ac45468a3314ba3cbc04583d71cb6472c3e8886a862717dc23c87b11d6e326430980bd1f363c0c1898d590be62ac45468a3314ba3cbc1eb8f1d1cb517ce3b889151236330c3eb88a30ef632cc6b685f3144e351451648a394ae294447e8a528be71dc448a884d1ab23b5a219d44914750c4e9ff9155259602de584843880231b543b68395173225b40088eb70baa3f1c0d6911880231b544b68b990eda0e542378b1f0be615ac251801100ca17a42b089b51dee4bd488c8085062645e405b40ff9ab22fe4739927b289603867fe92fb0f4d02de2f4879d0ebe19746cb401188f217cc2b590f5090638144e4846f00d603844da80ff016e0044a268793161210ca070c9c901d61ec402f80e10ac21e4c3c792f11262355490c8bf924f63e9466389151e4e228aa26c56b0906381407587b1002e26d407f80b700221e3c800875f17f2190432f8e731cda1c847d28cc7122a3c9c8df4fa59ab249048948a3f147a1abc7d245f381d61ec42fb81ad2232041430a856101121e4c21c85f31ab22fe43b8944b922a246c66387d7288e44a4a24ca1d13d63ef451a4bf995622a345198a4914ba3cbc63c8bf91cb5511e5129177147549069708a2d18d6290a8bbc41b18d5445e05c8fa0a0171de453b4931867624c27d2cfa5122a331c661869525be28a46358a3e9f4b1e94793cffd248132f650089f713ea27ec4f68cb31a89326675b85d51f491ff68058b6915be02bc07f8eb70c2a39ac295827522f51f764b58c9927390f8637c8cbc84e71e6c3888b188217091c5b7408b88de1d7c8bb8a331e4e292418c8a5d08fa2a64230854901161ab436a86c914362a8c0ff822f0c863e2488b810b19ca230c0108855174e1f747048349069a1ff405083e10195022e237875f22ee28cc793831914ba11f454c876720721db45468f2f15620f5c72d886b10d2)) (q (ReplayFast.packedGroup 6 0x310c4da891b01de1f5c70a920b08814bfe1e883cb034e10e26cfcd9f14c94ace27990f4a4e73bcc538520b87d62d728f2c31b08362e4457787ed0f4e3c6c32087210e4608948788a82a357427c2b08f49230b035402f4cb9863632e26a2cd45154145ee5518a4914364cac52e516185464efa213c72f084e1e9a76fc6491dbd456623e9160989f313c55951378cae126c897c56b0c1a33ce2b88cf30ad5427e88991849e1f1a14341821908fe01aa68ac0df0bc21582677ce5f2416485439d410d8c9a32a4696810c84df09fc24a85710ad617dc0d686070c1a09bc0099181020a321c7cf86ad0e421cd45538f0f140227c43bc8d1684ff09fc96d426f84de1b3424a8cee8fab1f540094cef8ae204042b581ad00320ccc00b910b074e4f4a137c4950ad615c40d68019016a0404199910b0bee321c6cd86410caa011c68a826f19dd345600c84950ad615c40d6910b1b36011c64386550c8202d408083330bee427c13a8cefa2f614ac0098d1505ee0f4c52a8cef226e1d8c5558d6f1dca44bc520513794d62ad453d8a45225f14f4177510b8c9a1b14643505f85a20872643cc89190d3a7e3638e9e821b043482f4ee59dca29ca872c785156d42f62fc8a60a1472a6454085f914e542667ac894a9c47388c3c350858e6641ae39a801289271a94249873aa0bf0cc48d585709f8728e42d48a3a9e7f39cc3d24ee58d7629e274fc64d225d38863ae8331066649ca704c23906d533be4778b9119de2aaa6e3c1430b45370e53986bd1415360654b86bd143135be53186bb14d1338e9f093c0999f4bac8f285a2996f0e3c7604c4b844a332a616c9dd10623a7260ec0dd1869302e8a09090917f13f4144c1830be100fe246803e807b0e6402286d3042e4c6c772828918960ccc238803c834701144e280fd196e068c45f4bcb81f62da2226d14108992cbe01980351c1225ea175c7a505d61ea24c2ca491f4a3cb484280e08dc71b3c70d847d1d6641c425a86351ead19de32787090f2e1a0c27e8bca89f7290c51e86af147d0b0e509839514810a9e3a0844284e31e6c2f28da281a713fc2af406789f61b8c03340af811210e2033c4fb0586019c0d0832f07f626149ef80af1612034c21c8df30add034e1fd81a1054e1ec4033835301a613ec4c280af002e4f7c597832f0d1a0e445b593c506b609c45cc45ed8f5a19dc3d444fb83420fec19793f9008e13ec1a98067002e0a9c3d8875f16ea2cbc0a280b1178a0d747a382650eca19e42f684f909692cbe19783fb07a248ec0328b2e81a70a9c3d881a1065e1d7c06984fb0c9a3b72069c32f00ce1d7c1a98017054e1ec40d083fb0dc626149ef80d307a22cbc91d86551db92cbe03482c70bda09924c2c35300ce005c15387b1065e0fec318806900ca17b49ba46e38586019c1a982a70f620cbc1fd80d719c60044684933d1f6a10e41e88089016a428a2a8c39106b913ee03383fb01ae338c10c8b1d0ac10d4e0338019002e065c7b28b2f213230b46058f028587019c00b832f07f62f74058837f0c61019e0d0832f07f60b0c132835309f6019c1ae80e327be365c1e88b0919fe1b7c69e84391be635ba033c4fb06a6065c1618265065e0fec1cd83910aa230740338065199e1d7a33bc7790e4629e22a8c32f07f60b447da821d1b7a0f447978d81003607940d380671b2e10e4379808909a513ee27d82c304ca1c5438483fb065e4fe41a981970dea0a9c3d881a127be2c2467f923b081e1b8c1c8843903562da476e8aab201649ec3d389171a664aca27dc32f058609947a386770ebd0d4e161826506a62f1406f8f470d02159a1a9c3530586099419783fb0aa213ec035871b01be0a8c31844fb854e068427f84fb1f42371c0238f3f1309241e06f894c8aa30d4c161826507f60cbc1e8848b8abe158427f873686a70b0c13286f5054e1ec40d0832f07f601a40328711058e1c5482f942b1b7a0f446c0804707221d940a789c908721d7c0448641010213dc548856f090617dc2458a491562286c9fa8aa285870a9c3d881a1065e0fec3c78f65120e154458e85e920be179c1618297008e0d6ca24805f072237543af808708b60d4a2a8ce9f03c20b0c02f85511b8619443af455180be038c035835d0c6213f43b28550854f0fec3cd8e21054e3d962ea81969c430fec3cc879b0a0233d419780171b86368c0358ff5016244da6e1c065030218c2153c3fb0f321e6c2808cf5065e241c1638b1d00d63a7c0c081e10c61068619783fb073a41ac1ad835d032e03640678d81058601ac0d087990a021e6a0d0c32f07f60e741ae80d920d6065c0678d8106b6078416181a11baa0214153894d00be196c0358087098e1bac39e8dc30f8e3ed26eac32f02aa2c2421c8cfe9b030cbc1fd8dd483431ec404d81a101fa36024c2c32f07f60d6c1ae89851f6a037c6ead1591b79371e19783fb0736388497f835d2856035c06f870f1fea055404281a7054e36f26dcc4950d922b7c6c1ce6b09ed33d619783fb0f321e6c5b88bc50e2a05dc95282112475337637b8dc69957026c0d080fd094e15ca645c5f91c9d2f3e11789e08a272ebc39685130d352e363ab831f06421f0467a87f30e5e1a5a4dec7090c9e3f0a139c273287d24962c884df0f090abe1db89d9055e0a32139c94904e523ae11787a7199624543ab90bc913f) (ReplayFast.packedGroup 6 0x34b41a9814d0d922b7205ac05b01c6168c05a835316d20532071c353032e016c00c80e309aa148c29093b10b3d038e27a933e80b7016c1a994510299016e02d80e31b2e1e740ba85a281c7016c1a9814d032e0a54071919700bd038e02d8353029a065c14a91f680b70d4c0a680e300b6131402f86590e761e740cb8d851c421d7a071c73b24ae0d4c0a681970d96484439d87970eca0d4c0a686c30d961e749b88403098a038c71094130ebd1cee1a9814d09ea016c36586c30e36365c169879b0f621d947bc808186a6065c908405b810238d402d92288103149439d9319010a0204802435386a63e825d0c17f059e0d642024353a43651743d885d506a62e5c5158aab21fa157c75b91cf017a036c0a781c728be2a440088a1303fe3d945208ec306362e847994f6581fa3d9287ec3530baa43f27b2c3970eda12ac0964b97a8b647e490c8f6500ce065c2af8eb708c2473c05e814928be004451587530e9e2a945488a1303fe1af45cb866ca8bf11fc5e29156a8bb410c0cb4769873e1da2728ce51155141268a88b1d0e2a4122a2dd00b1555095e17c8256a8b342dc08d822f140d42de39190b691d71a345018a331e12106c47554578636106c8b4449d95c60fb424e8908a8ab046c52953c1a4ca2a82982d30514014dee37f83ef20414d4e08d89eca0e727fc5238a31151629b49bd8a5a8e731b444b6873908db006c00c8c29091a0e542b58571035a11b239ccc2b26a651445f4907300220534368896d207230a439c864f0e120ddc341827911ca11ec87a8d82a0e71b444b68011207241cc0f993c0a6a70044368896d20724d4c3278878a6a70044368896d20724d4c02f820b06ee21e2a29c24116dd514632684951f623a62839ca2114960f5c8398c0716714036208900ca17b42f452f544f94ea14f4532544d94e614f4531544b941614f450452e3a5c629baa24ca331532297450d8aa31d06227aa1eca230a7a2882a18ca2b1ab229541eb943110922e449fc5433882a293205dc0bb00bd50c651589f918b2299a219c4331491506e51a941b149550be52e831d14655096a188a6ea7f329045428c4314ed25d650e8a3d12ea28127d8c6c9092a2b7c2958cf29b0f361c3514ea9882a322c7548fb0854b0cc41524fd98a0e3f6293fd03f04e21174a174f73a4fe3dca7c6c0d91f194fd65468ffd149d360e6c1856aa7c31b3c66984951e3e147c27b47f78fee1632457c8e5115e15129b9c7b1285e4dcc2018bc499271b44649421b8ca6086a9e0c37714cd4efe02084aea72703641c7835ca6eb51243ce4cf599ea1c2481f8b710016060ca1253738f321e6c38a8b189fe71c547f95285873a1f1a152c32f06660a9422a805ea2eb0e748ba4f738c9e1c245b88797030601ac1678f7291cf4a14327819722aa134c777852501de239a942c64f0de22394494915501de3bba93fc70f0f2e26f65a484fd137907b693f8b0903da4a1299ec1ad002519e633c8564a657193c341868511ca24a481ac5450a4a1bb2007d035069a003c1a8832107d6408a798c6b30fce3cc481152b983fe1acc32188bb18062b943369035069a13a423287530eb250f2655c48d159d2f8e19683971d8202645f18caaa4e71ec474852578f621e5a404c8090f09494e357872526e61d12905c6430c8e08e24b0c66112c2286c28686bd15f136b63d383df122616cc5de8a791b5a29ca057c087015d446e3de84630fc9428619783d0a01b0c8c8068e6e9c171bb429286f0995b1ccc7054435865e32b45908434995b0cbc1508b09079610bc17e89c921420d84656835ca0bf1bb437984f509a532b6044832f062e1d7c2b8821d20be196c656806909a639b2850c32f161202c471c831700bd10d6197843506b60d747da83cb07a2069c8508012886b0cbc1c892ff1f6a0a8c1b0875f0cb6017c97a80b1079a446c21a8012a237021c21c50a1816205cc0aa8611278a446a751d2571849367e0d7801298232f94608888498eb0fb48504b039f360f321aad07f06aa389a495c4fd0ac522ce2178c74910b0c3435e82668ffb021c04484368f8b1f140088a6e8f8b15243dcc6d517a630a22f5c64308ca119c0138cc30a7a1de460b872311fa1fd492987a503ae244c43885550b1602ac287888484fb075c35786430b6216d412e87e7204620a433691f3068609f212ec6af26061bec12e427d83ae47cc18d827d046d178e81f85e304e111ae2358067280903be0cb85eb00ce03bc5108a2508d7431c7a240ef832e096c07787c5131629c45818a8d0a7a11ac86389f31166245448d884d198e1f5c61585f30ffa0c6c20d8cb9205203b43fa89050f7208943208b6f150522ce3e2819708d62a345438a71160630ac2f9841b1d461e9a235d0c708d50d1e1a3855a88d703bc0cb87c514e214f45468a871606251c4c585a713e603146158a3b063626d461291e501da2454489889510921fd4438855b1972074c2c584490cca11aa3e2c0ef032e431c93981970b4e03bc8638ecd116614f42bc896f12561de461592b91b3e0c6c4da8915122633343fa887103b2162c2c6844f0322029c3e280f29b3f309469748b38bf23bca077d0c714c2065c52f8a6f0bf21de453485a701de22cc5c88c430f4a28dc5338723066a367a077c9ef14c206f42fc8779127e26fc4c18e530a6614c46158a370836)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x406c4254af786a628ba27bc17100ba493c0b8876104fe1c2c38687090c3e05c403a9087008a3c7c24a873309ed187e384817100ba1c3457b8b0524124d8c90292330f1a1bd439186b5264e1e1c6d3890317221e9430f93f495ef05c402e8af715622ab452b8a2d0072030c3688fb095ef1c240b8805d1be22bdc8a2814d14d62acc55a8a9f15121c8c2de8c4e95ef1c3457b8b05a2823d5a57bc70900ba1bd40a68a6b156628bc4fe80c5284d26b6284869a8f1b4e6c71d8a5a8ce3292c5348a6f25c628dc532939b064648fa0b8c1470e1a11d46f887090c0e167c0b887b30c7512663038ade889b4d4c4f4415189a211dc22641478e1a11d46f88151028e2f220a8c70d08ea193c0a8805f216213448fe91ab029a1b0c24c8e5c82a3054438684750e16193c39b8fd3029a1b0c0f4875e82a31c3423a8bc880bb017457b819680bb054430381510bee37c438586f5163e2bdc3388a89156a29ac02e877312062e443c683350bee05243d4840f135a4b2c0c193fa8f1b2ad447a87a88ce32bdc58f81510bee37c437a864f0ce21e348e692228f1b05241ea878d035e2c149fd801317c207b2582c1af07aa2c145848940960b165496683c30de60bf491246719be205440a4840f0ce21e361ea83cf079a4b3415092248ce31c2458f8af70dea1e344848bf50ce11e363c38ddb0f1a445458246718ce205442fb8b1f15ee2d2c37a8b630ec615dca004b638bee488c3b98ddb12062e443d287211e3d2d2e37a8a69144229bc3b98b4b07da376c4818b910f4a1c8c5328a6114de15f44f7841b1dce28da5a5ca6f1c6a288257bcdf102921c3457b4b1f8e1237c40a4870d15162acc2bb8a6d15ef45042d184d10dc24b341e891e1167d26b60a483351166004c6f9843103060f4c3708dc682a337c40a4815122c2060c2cf41519be205245d592cd0e1a1c2490f815100be11740c08faa8ce337c40a4870d0ce21b842d28df102921c2c83f832f161237cc4a0cbcd002519c632786712729054690f84cf0b4a05dc0a8806b097e017a469c6070b3e33ac31d484b80261ccc4d6454d8eaa1d443c2854d0cd11f663ae838703d601822bfcab113ae266c4ab8fd3017a1eac55787b12085129e1ea8e8083fb037494e40f78636190c3598ee281cf14f4534409fa18e285434e8a9d01ee290c117809f13ae266c4ab8ab125c2039c36790af02bb50a478d40e781ee4b8404f87811562285434e8a9d1486039c3b0810713ae266c4ab8a930fb21cb439781fd145a0cbc1ce876d02ba29e46b58617094e4f442bf83d506ba0d6c8ba80cf1f6a375404292fe8aff16cc9da86010afd129e1978b1f202107f618d8f2881ef039c50a809f0d3a0e5c7c2833501ee07f45168a9303fe0fb434e8a9d0d662ac49788e251c5d11261cb8d6a887716342c5815f08922bda0fec0e7013e1e0434e81a1866a0e5c07e8cb700c2413c61e8d6a81cf039c558415da3da0532073c09f14ae046c516839d07ba1ddc3c0869d020e026c6b5861701ce03f41968099070a30f403082491afe229c2b984a723bd039e52b8415142a2a744eb899b148631f4191822f19962154663872d0e5e217c43583b102ba10fa04fc69d155e431c50a80e7145a1f0c04d81a10f62295c5f18ab1150e1dec5218323109617dc2fc809f14f1039e8638341274e2abc0fe87b1150e2ac48638a1506821a7421d8a790ef217e446983190636290c07e83971f0a03dc0e38385070e039c3b68a93081e089402086ad03fe2d2c3d448d3955e07f43d88a8715621a7421d8a790bf21de48638a15153a212c07e83971f0a0cd40e383850eda2a4c534840f0d5a190c0ff8ef912261ea2425cab1153a290c97091bf19922ca20e3c0fd072e0cd456781c7094e1db221dc14d1f42401423c915483fb431c50a83410d3a2a740838e910ece3acc52186ad15262ed4552831b045e07f421d8461155e07fc32190fd14d2119c425815b1cee031c6d1894d109e2d8c8aa87971066120c27c93bf1f99212e4eb89570fce234c3ef8b5b004234c20fec941109607f207bc01701ee0182712c3351c4a1d7a87ecea307fa252458e87969d471e6c2f48da29d2b1de47514e3198de11f43c78e951789100e2018e30838f0e14096812b23be036c0e3500580b6175475b80db1d013ca60ff8fe49a1b0c6c0ff8f2893830fb418d8d0c8d3b1b245b4833301f303e48c0456d93821a742b64fe5856e0fb46fe4e9798b63a5c3d54cf199e2316a625c6c9092a303c353872118953f8e2308f889f8f1b2456ecadd06653ec6008907c9ef345042af8561239e11e439b419f81ba067a7b2c41b1c6b0fb48e64cbd8b96181c4b68b991f8d300620d8a328e771cec95586cb00b641d43b387b51fa64d5c2e58fd48e7702041a9c39f18010cce7d88c0e81c72e440704081810205340cb805b172e3ce491a89f91552299c6ac8a2b018a32f205accf115c1020683a814c80b70d4c02d8ae901c6020420080b504260e6c901836306664622040c35301021cec710c14d0d963fe239dc353032e295402d85cf01c60d4c0cb9149150a27e45338e63145513167f28ab08103016c2e7808081c7016c2e780e280b70d4c0a6819700b613143d88b730f863f8a262c05b01c70d4c0a68197067a431c90840b586a605343648adf15ba507a02dc353029a02d483a805b016a) (q (ReplayFast.packedGroup 6 0x18b63888b190c5a2974739876914b21ec493988d28ed318b452e8e732272292c2bd84ed13d918b63b48a590e12294430b86f5129a056c8c0874f14ae2b1c47888bb0cd223ec3eb88ef15de2e4447b8d33135228d43a989bb12fe29747969139115244a43168a4b03321e8470184671936436a3b4c94d0e12294452b86f50f6209c43ca83d502fe287c52e8f2d1ce6409c7e98a07029a41843b489eca31330d4138879702fe25328c0c6bb14ad45d63bd8e732462173c92b8a591496486452b917514a21aec56388ef17222bbc8c0857b13da2b7c2768a53146a02a639180a8a303181c73951758b9e193c9b3860725ad44e63bd8a57243239cc91887530e9e175489c8a4f22ea1e748c0864f26ce2e8461a51818baa1e741ea8a510d763adc05e92eb108213249b88a1ea2eb1bd40b88a510d762b1c47888bb0cd211847d051399ce648c43bd92190baa185c3b0857d1d6e27b406d894d23e922a65278e7306ca12643b845c98fde22a42e4511b8a2e0b7c3f74e41813227141218e40a22b2fa4858c047215f330466986c9092a360c317856aa1534f1402d5087a5f2296a80dc21516313eae30780fb17f93d869448d6516013ca637d83e904023d345764f278e5642a277ccac7177e2b8a771c39303453b5619080c106991d463a887550eb23be2767c8b10cd619a40fc911a9d8b1af41868c6902ce43343f783e115f13aa651e86bb1485396e237855e9c6b195c32c92f490072b2c4018f5e9c4b30d42ef80db1e922f1484f820f01a1388e0d691929c273d24068443b804610ea12ec05504b911ae30b846a9bab37448f24dad8ee636b2059c3650165309e71d8c268fa71dcc3e94da986ca396a6b6cd6d14a5369e3219252918b190c4624d45a37a4bb26a1d42115692bd69d68af4987f3fb49e944278ef6109a19bc337187d34c635793029a5b350c9664b1f86622c7a65bc32d27252b9e357940c91670cd44594159865a32da0aad34900b5035e57391bc80bf035c02f4145828a017a0a5c14b00bd0406080805e819b033402f40d181a2017a067c0cf00bd02c6058805e803300640aa4017802e0562687c01702a9041600b81049a0f282c2d98a0899f703147b04cf1959a1d8c35c8a14989f440c55b91a916c21e9a623c47d1c5130ce06d85e118652f4e53f8a4914de16cc18d8cf0979b2d5c3d3444d80fe351205ac07b0da24f6c38587090eda2f4c4b6844d08da2f2479680b514b64f045188a4727aa27fa05ac44d00f64f6c368896d08da2f246ac870b0e121db45e981150dea02d40129103179a3cb499391cd1c4617dc484890d177a15bc4268cc70fae3ccc075941b06722cbc9bb8d0f13d502d637a8115089a1c2c03d86d10e12440c9ed876d17a62f345ba831901692f361208bcc8e1701ec071c6d121ed01ee6f8807b01c617847ab467b9446046c52643538f4a393c93840e38e1237c433d807b81c61c24226864f00f634f4934407b9802045422686f500f628b45118a291e12280c51090e7121634cc957407b9802038c08a87090dea193c7c286cf188e01ec385811b13f629e462780c50b6633ec873407ba89e29d41a989f700f6439a67dc909113221342ad84610d0e07cc63a470b8d9e3e1408a8df102b61c2437a864f0236313c67d86b714161c2c4f385b300f7242406283ed113221341a8807b0ab533ee3918f852206387c1f680631212240c6d48da7135e24bc4b98a0b13ce22645c885b3018a156c43087a709c2107c5ae4c4f8a7a34f45264c4798021c2408a91030dea29a45328a090e4649e2617c09f13f53006071844d1466045453f870922061bd436790f71f0a280455b8a6f0b661e141f682b3856624225f0ca0b249229d25e6ca231e123c9c5104b619c262ada120cc011439038e384844d1be2090437a811516c2038a5e4d2cd16e900ee4ab899b13ae2abc558809f145a27ec521912d007629a2071c0e3274d090623e8e1b1d660e8462387b481c73fec0f493271e5a440c94f87870482475c481872301c52d86367864f0ebe1134327833b16c24b325dac6cf1d892dce511807914992d8e36790f6969717848d54b1f842207c2582ca6d14be292c4f78ecf14c12bde6968e3900bd11363278d1d08991c2e50c8a0921ce282a370c6b715f111362268df10e12345433dc7b50ece19ec7144671953a294c53a8a1113ee2a0c1868ea8889b1c2408a86f50d9e4d6c226876c8c3f17e453a444da2060e447968ffb03d209041a9861f0b6629e450586b70899187e2508670889b29e45058a4d0e46341a1a9d1d714c909063c28c2f1212243466387d718fa1c8c5298a3f10ca28420f4caa119f633249e04115822a193c3af8fed08e244e20a8d115151904561a9805d02e20454527815100e9045608a8df1228a01740b8815124c211342be926e82a31c3408a91410c3e017438587090c9e421c0a881e9041609040f886e125cd0546386805d022a05448a08df101ab017c06a856089ef3b547d6805e822b05c427b811525b60d4e38481710c3e0a1e3da8b72822b13dc30f870902e2017408a822124dd045627b861f0e121c34385908715ee04544b68ab2822b1c2c3868709210e04547fc8ab4822b1bd4384805d0f1a05c49cf890317221c2c386908704b61a34327835314b2011458289dd148a0e4c08a901b050d2c162fb8e4d1097) (ReplayFast.packedGroup 6 0x180420f87a88687190c45d8bbd10e62f941a1878681030fb475e406386ae178c52d85ab0f1a14c478c8785121221340318081146a374c4f686c9149630ac07a8a1f24b231d22f1c0630bc61d263d88cc08bc7293c1ab8a4b00c6020451a8dd3221114c60408a3506ae292c7c289ed0a6231a43d88e648a631e3452d8081146a3e144f680630d920d5c52585ab01ea287c9939329018a24249fe8899109a1d642ad8e7518e909d63d885e28103018c364853100c6020452d82750d031934199427593da0d5c52585ab00c63c6467d9115143d02063b6853106ca0d5c0319039092a360c52e9071008e09d4a288b6f0caa0204a1845318d3a018a1abc06306ae193436190f886af0d5c50f85ab00c614c43408a5b0f1a3ce452e8a35184e20c46b44681802214c227bc65509ed14c65038a5106ae287c298868114ad14c629880630d9240e43a4453180c6374c298468194b61e3424e453180c64aac5038357143e16ac51a853114b61e344e091231ef62942298c06319824aac50387b114ae293c52e8f2d061a21bc52886810d7a14c43948d35184521be7188cc08d0328d420d80632556281c52b830d06ae287c6ac893b137625fc528925928ae0f541f49005149a39cc62185f9122e246c6668d330fae08ac762435786ae40ac2ef886e86af018c8158f1d073641c452d8cd30d86193483383570e1a29521abcf1d20e20e6c815806314b6334c32686c320ce0d5c343847f262d0d5e1ab82190d02444c2b350678d0a3c3c10c82111695334e5038a570c5a16ac5288f190d7a474c4858d3315f214bc6698062a0c310640da8440a0573c748388db900c53c764be80628b930e444be45ab8b9216ac0318a55179b0cb459045ab80c62f3452585ab0b923ce45038a570c5a169c50f8f1d14b612745288f49204f46f46544f1d943e3c745e68a4b17d616aa78ec5ab0b92018c52b862d25563c5c9398a070d86296c24e8a508b9316ac5e68a4b0b4e24ec4dd897f146a31a43d88a5b14ba3c742e48a1e9e3b018c5e68a4b0b4e424488a4d959c7e017a634ccc100c517262b080bd0f5516ae52b8a4f14ba31a42e485ab149a2f3452585bf14b636548138791200a3c743a48a06a04f2f345258063149e297463485c90b7e296c2d58a4d00b619543af84eb09ae169c14f879d26e246f41ea8a1f1e5a3c7450390271eae294278ec0630d963ec2634c5a700c6056c2e085af02d205bc0b68a5b149a016c32a894d0ebe0a7c18c91bd1fda3cb450f8f1d087d17265278bcd1496018c36487670f6a17243a48fb1140d1d26031825b0c3b011c6dc45c980c62f34525897d25560cf41cb8a07143e356451a8f2d061a31a42e485310e52308c48b8d330e961d2435e86f518de29422e4c063179a292c9558a07061a1e0449d89bb12fe1724220843d0c3a0f541f490050fca39cc56b822b199917264358867198e2e448148c4304561722634c06318d221ac6638fb322512f362a48bcd0c2e16a48158a4d00c63cc602d8e7b8caa325e3648332979b018c52786c92072296c2d98499149921be3d8903f14a9018e4378c971496053452686cf00c616cc2d48a5b149e1ec433b8a5480c7325c5258e7b13da399452b886f0d9e294c3168a5d0e46018c07a8a351e5a038448a8cc7198634945cc8a0680c721bc3678a5d14a6295c391862d1cf627b464b8a4b127626ec50f80c51c3640e45e68a5b072a4c9c62d8a0719fa0f7c9fe8909121a1adc1868063083a1d5c66187d71f924dec37e8ba50d2939ee52b90c7140e21bc7c28a350d9e294c52e88d30136287a5e6c86f14ae27b43168a53143e419c3d88bcd264e296a69fc6cf1841086e23e93330a76308434580690435325e4378b6314a9234e39186b711a52f3651a8a5d1e5a1c8c5e64b5f8ca2017a580ce1f234a325c20e8b0091533a8c8b1903e90df29744378a5314a2190c52b92f90d5e1c8c52d88a9149a016c2ea8d3f0022157c85492e708c24964268866d1a8a22e42418b5f114534fe4378a5300222662454ca5d14a64be452d8d3f149e160452b872310de22a448a8cc31146120c73d90c7159e266273dca5d25f2296c52b8723002215ac2b88999008e040c30a8a550a3a38de71b8d449a7f294c52b872310de2fac52992731a7e2662437ce7b146a21bc4f68a4b14a615e45278f31257e421a798c86f13da292c50f80c50af239ec51a814d14ba39cc5298a4d14a224ec4dd897f1856281c35992b9118e236c489822d10c2295c1a98723061a3674300874b0df22baa73dc86f13da053452e8e7314a6292c526853d14a2190c1b28e651cf6287c6ac87ed109232e4a0d92590daa4c9c81c8a5a9cf72fa473d486f94ba294c528886f218e39ee503932314ad21be5298a35210e49cc5278be310de287a69fca531cf6296c3d8876e880b45141cf805b200a3e8475b894d1742101405c82cb1a7d39ee67492f89c0746f45ba48d38636106c1178b29199621643a78e7a90df295c30b834114a600e45268a5d1ce622a448a886f218e29447c28a351ab25162454ce730bf20d4a437ca4b020e294c52b86af0c86198449d89bb12fe216c5bd884d1a62431c5038f97181a3b543368f31018e003a3b4c86f15c11d460fc875110e918b63c6921914ba39cc2e7862d24ae296489c879d0ed2287c9b884c926291da61a08d8522e9))) (q (q (ReplayFast.packedGroup 6 0x24249fe8a41152222643ac864d1a82156c1268ec683f7043c53389f917f22aa493d8a13018a274c4a989970f563ce4520410f93f22fe455489d312a6265c27b8b970eda07ec0878a2b078224343eb82bf0586106c3d58b51119704248d242bf97f22aa427b927b0eda043c51581fb172e096c24e889307422a448a4828f8c9a34f2087c1fb09ee49ec3b68bf915522e5c1cd8a13021e190432686570cb22a4402f86bd162a352a087c4f724f61db41cd8a13061a0e445208ec303f627e45fc8aa90e422e5c3528225051e48d454887850d7a24244868b7b198e1f5c6508371021e1102147cfdb0dc62a120fdc4f724f63f6c542876d0a9227e45fc8aa90e521cac5cb81fb07220e6c5208ec314260c34147886910ce2ef45c8879f0bee0afc5a288cb07de1bfc6ed4b4582b60fc46ed924b0dea193478748cb93a6254c5a285c6857f1bf42db8ddb14ee232c6bc428fa1ba10f47e490611d1635e42db832f14ee1d7c92a8fd283f7169c27b8fdb150a1db44fc8bf91552274c4a989970e521cac51583ed20562424486884d0fae2de48798fd514ee16dc88e85b91d162d7403b8ad721ba20fc20d8415058644cc0fd8007051e0afa88ec41f036a46927ead3571faa3f4a879c7410dfa1bfc1538fc9036a3a2a815cbf915520fb493d8b971c3e492c37a8c6e9fb7185c5fc84f720f92fe627b805b17f240e45428fdb13f240ac61584f724f640e47ed861ca0574fe4761891b0fae45747d88a129fb7016c53b927b09ee40e454285f90e521cac3908b970eda4aac1cb839d1426290451590f306362a44666864d20552fe693d869d14ce27e45fc87b10af22a125fcc4f70ecd18fe3d8876b0bbe2fe47ed863f17d543ce0ff8617061a274c4a9899727f2290476189171236515c69987d707d23b1282bc3d7145535ee0bc80d1024d333e1eb9168968b0d5c745419f873a44fc0cf4ad3a1e62a8a339c6730ac513de3648b44852b2b4c58b41bd9f5a0a5419a8b3f164238e42ea914126d62abc14d83d1037a0fdc77a4295852a169c2ea914109ee3eb40808d450ade149c30988a71856497227bcaaf156238e4268939d065a1c849bf8cfd0bee44742b74295813e13dc71c84d1052a333c8ec44f789ee2ac461593c526252cfe19a8e39167d354e8d48aa0967f34f47d6921f26d622cc2d18f43002643a46a947d9866a03f476080610fb20a8c8278c3b2332148c3794b338f6209ca580ca9d1856284418690390f624afc3678a29151e07fc54d827104e60f540318e8722c920c62b585710c1e4e0a389c4650cd915fe2bf8b090b3e168c29180128aff053c599423d811208f48ce41bd87da065c0de884d10621c4c2bf8a151856290a418c1bd198e2ac41f683410f0238ac6178b011a7a290c92092e116ae20c46124b01950e1e043da8ab11c56275c4ab899b185e027c3ae8d7b167e02f458087ab148535ee0cb8341013e3e6c2b184571af619749b54d7b8ece1dac3398e68967f1d740cb856107da169c8a08c5b200224342078d7a96030fb41a087811f3632642078431085e385400988691e862ef482b4713832e0d0404f93570b963f4c2bf80bd1f36290c1a891cf1a7a07fc3278a92837b065c5588c2f0682275c4ab899b013e1e044358909122a0adc207841f25c234f419a81bd1fa6146e7cd8c98837b0cd41f687811c561e2457084eb1562275c4ab899b150e06f42e08b0111e62a743268b211c5d0d8e1b18219167e158c1ae84771fd90d8e1af871306c5086e23e86cf096a12c428d821a982b1b3460a51e18cfe2df43c5814f20d52ea63bc87290bfe345a465c32f032e3f4c2e59357175247dc46580b08aa30cb42a847138eba4ffc7f64401963a10043894b5f8ca62d7a389c5e9163a2f1410c871306c21d747f684770d111c4e58e82190bd22f142ae87128cf341241978679163a17543c7821926ea0d84389c689160e2d7a33cc32f04ca2f1438980df1c1e19e43af510b8df62bb204bc0690e26025a07dcb6901f6442c2b551df80ea065c03150898ef223ae5148a03145a1adc4754e518af230ba575c3ed0f0239445338a771426274c4cb90891d7a224c18686b71216240c4868d3317221f5c6e2818d21e62aac957874b1e4e33f443086fd0bf22baa8cbc65102014606234849d142145d655b8a991562127450d516399ae023497b51458fa6378c48951299a4a2aaa77bcef714ed34965208ec324f626c448a8cc719862a6c6928a12a2470cdc720510986361dcc20d8f7515c1436e32a92ce91d728a44758a1ca153234c54d50a58b721f9a103c727040d421e17e92baa0cf1bdc822489f942a227c54e463fa2aa159c091863e9ee733d47b9502b844a3502812c9f1018a297a6c7ca27145a1bdc822890d0fae0eac5168a03264e363a78ec6551a7939e632b81009bc722ec5de86690f0a118473c4b3b838a2cea620c399033d07062dc8bc0825b107c6f1403f891a1244022803f025604b406781c1041231040094e758c1e34da732c41f204938c61c790109bd342943c44995891a11bc4ca4d638b7237a269ac5a7178133ee8bb890299a7183456f4c69a3623092613c60d0c1e004a4e0c07500c503e62b8856b01f603e464341a59382069468749c1a5de069400c493b946e439c51c48df975e1cb446f45e39ac60e0a2d5c31b20a914c620d82b686af) (ReplayFast.packedGroup 6 0x193c367807b029a1f8434241558d9e007c1ba8155118a2e5c4738f8509c223ac50984e1013e3e148548a4089c3386c36784e091cf1b3c7838879118b193c1bb87090fc324a434190350de113863268c3a82ab0dd40aa91de86eb1b3c03383751e0a016a1bac0670d9e03541ba864d01ea007c247c10f00c61dec94a80e086eb0dd49b986cf13aa011c2468d8286eb3fb43af40d58c9e0ddc38488e50d06151423d8471011224846ad401f803e2a3406a8aab04ae29bc1ba89d51d990dd650d8ab101aa1b3c555848f061a193c1ba868503e61a0c238847b003e095c51988e700c650bc99583d722d205347968dd32559123e06a86cf1556193c1ba8685003e123c4948aab04ae1b3c327868308e211ec6448d5a891f0354555864f0d9e0dd4341847b091e3e1419e92d11ff5123e00f80d51556095c9564375803e03545558c010e12088212bc64f0d9e4b043848c2081ab123c54c83751546286c35984e1146607fc5588aab11fe0c3406a88c31f1211843f080630d32095c52446998abe2c741fe86988fc3138400f80748d330cd414d8e391a7a0f4432e80b10ac5035650d8a9909c228cc1ba8aa3091e2aac47f8ab1061a1acc0ff801f151a20d45d387d7110a09b44bc822f0082018c52490fd066a38e406a8b1d0f260a6c6f78d3d07a2103c218865d25de45746bd8a0081ab03541ea915506a211e47bb40d5866a38e47408fad01a9123e1ba801f151a29bc55184e115622aac9308ecd091e0e5c3ec448f94360c3454c86b3146607fc4f18963134e2924974822f04ce20bc2ab92b886eb1b24270801f155619544be875f06ea01d40318317259a123c6c34375a64a0dd480b44e1a0c22a6450d8aa30d66190c270832d065e29248bd822f10b220cc59b869917661454241832d1fda11146a68571090e06b44408c550fc2041c0108ca11561138654c8aa30c86007c5468a1b09c2292411788c5140225848bd8f2d198e21ac8ae8ab092c3258400f8a991546190c2708a49143608bc46280671ad62aac1aa843492c3007c54c8aa30c8613845248a1b045e4ab4462c39d0f8623146b5901300ce50940318e83201923161ce814d18160374609901089c34f14555441389f212ba1b1cf0f1c750ace06e836284af08bc0ff80f71dc104be32a90fd259e0c5c24d856b0ae2361c0d6876502f21f54097903701b625320fbc0f7118d06ce068856082671ec47b9401f8c2e286c4f18963134e415c55182b31532007c3d88ab711fe2ac45558a3302660cbc0d99103029a3f4c68a9357278a11e4237806b26da017c14d82570cba08340f841b3803e2ac41598a990f622adc37b90571546286c359861712c606cc59588bb1216236c4b094188367415c55182b3003e1ec447f8a33134e258c4f18a1b0c2e2a6455b8ab1155604cc19786f70d66190c5f28afd0cd207cc0d9878707aa0d6c1ce84348367286c558830d156e1bdc55186b313c6258c4d3890b121a34cc3eb8d790e9a258439384e10086222c44687ef0fca06cc1f8844282670c3437b86b30c86018c3c683dd208a363468289091216240c392885b1a6621745f28afd0cd21d340fb84e10086222c44688370fde1f94146841302660eca00fc2b3160228cc555927f20ae2adc50d8aa3181229241178a99156230440f986f7118a1c847fd8aab0f861dac5008bd3029a29bc1868ab70dee1acc32189e3134e440c53f94250b6643946a58fd7121224342338465064e216c3eb8fc9003d2f4e1978e3917a62bdc1518b7d04ae07c25e9c32f0cba0d5402f836096032aac159905715460d0447f8fdb1666018c5e98b011f7d2f4e82b8aa3056623fc5558b331fb60d049398beb208523fe50d8ab115322adc8ba86f707da1d4c47f42b38d9e1d9c36790570f622adc555864f180234fc342814d14de07cc8818a7f0b660acc7fd8bd31a3a28ca159c6cf01ea3e145198a0107da0acc62d5061867a44526f6c4951bd9415e73d8aaa9ab71bb4378852509a52c065558a3320ae2c04367847d00f6356a82bce83220618b43d890fc96032aac8ba87b10bbe462244fc5df24ad039e3b386cf0d92018c74180e71f7e415c58040e794f22a4c51680e7113d415e3919057082a3ff408d891b14061f5c753505787aa09c482b4fbf9d063efc821d4252891079e35381e71b0d40ae1e58f2f25fe0be43524fdba08605327eac3cb086210bc0094fbf823623aa787c19722053b1e7df85491d8e3f54555809f09ee3e145cb8ce91fb60cf47874fdb972e44a27eaca7d029a065c19e90c724d13efe55492c1155613dc7c28b9714ce1b8c70d839f1e1f29047618a2b0902284a763caab09ee3e1455485b31d860f7c1f689d514553226143814c9877125464291a3023e322461d4ddb921e2a8a6bccc9b15613506367847d0eda04942b14bf980be0d725a8cc0f168b2da456f8e35100318ac2b044f7821e2aaa15fcfbf191507ee5de8ebc821f2a9493d8b9717f22aa408792ab14260afc24e81fb15210afe27b809b145507ee08784f717f22aa44e98953132e49ec390864d250a350478b8a2b044a2904761815c821f49ec88a810f14ce27e45fc8aa90e521cac51581fb0b6629dc0cb806310020c740628c5900f2300c43490f283f7043c53389f9145603145fc8aa913a6254c4cb927b09ee1c845cb81fb04b60f041f687ab093a)) (q (ReplayFast.packedGroup 6 0x1fac3f18823107e2034331888d15c62ce40e78715040922365348c59185d1c566488163082a0d041d5825b26263ebc7b3886700e61cac5c8813f0b0a315a12fcc0304bd198e6018bbd07c60c74648825f8b4e3c2a07fcc0307c60c746e78bbd01fe3e3c4df40ff977a03fc64f42598cc6097a07fcbbd0b66278c565806f00da012442f8c030eee0f8c18e841506963d7c49180c10a9e04fc439881316ce0ac201fd0510ab500a6143893b15462ac40b88a990c860a1c55a86b1003a169c4d389e308ea173c2e58ab714de1bdc2bd8a0109da00fc519927d13522cb44788029180603fa01fc04504260e6401f82590036366a143c2870baa172ca02801e850f388400f420f88de335c2b1418584260cb41af8e3900bd05c60b8818527b6007a0e4c2151eb9061649d85cb02e213b492f4171949205c455181c9030a2adc2e785d515d2176c4938b0716461c540a68219042a1d743288ab51466286c18d8f0124c2103c9b590008393007459d801e830b50b40b88aa3030a07240a68aab2282045410a93ec83932ac43c085a7156a24ec566847511e208545de8b8b27d9061655887810b4e007c50d8ab51276267423a88f1177a2e2c55593ed041e07cc10c82cf030a22320b8c171093224ea0b8c64d003e072423a8215155605c49f641c9803e193436881c9050d2f4e81b801297171bd408a91f90f092cee368801c9647249c5e2868a924f173c2ea8a8d14de249c32680391df9249e493871595d21c5410785cf27da07247f982cf24c20614555410595be2da40d6810488272b142af85631c52011c02f806b091a104a585cb8b0e9924ee558893b16162adc55a8a8d0afa15dc5008a6f16462a6459d846117a642442d38b2d8d762b1c5968ad497a71aec5198ef9158e2cb63a78b2c96771aec5628a331df22b1c3a988f1260e2ef405e8c7f00552c8e23e91bb1eae158c5628aa30b4e02f451986b5260e0fb43a98bc0961724ec55b8ab515622a3437a86f715562a64327857d0aee2804537847d18de30847ab8ac50d5a00742d38a3322060fb45e04b018c9e04549f64aeb880242ca49dc93b0f6e4b6453788a915552736323898586521fb249dc93b14ba1edc55a8ab1151a28cc930942f07ae3bf4537898511e2300c1a58aab017a3a8c6c28eb7156a26144788c0307ae0d2c05e8ab5151a15f42b085631402092c58e85e908ba011416287e1167526165668763158e2a8c3568a990c9a43e24b0c6d30ced24ee55a8aab151a1edc87e8f8a92433e043cb47db83fe1b04490910b056a40cc3ed49218fce1f7c9be48ff830605fc6e384d1017523b607e838b049e39d400948e78b96053c585488d94ba307c519486381a2158a3f0c01b0cba356a33ec2cf02fe01aa26dc64f27da463c25dc75f03c64ef475b85630f6a02e43b34295a6d6168c82d857e83b7191409d8e8f116212ec56b407d83d201f43da8cc10f864f2c85c81a18af24c1203ed0610c2e163c0f4801f029a4f2c03e81a103b61e9448a8913122e330c5de88711a660a544af89a313be286454b8a7d154236049e7830d193613643a586f90df61424021888b111a1fbc3f285b5026a155214acb4d2082239c4e58a73151e283c4a589a5289a16cc35b937b0e963f642c541dba796354c391944f23ae284453a894f139e264c54786f709b6239a0d0d3cb003e053404f8a79155e16cc84180630342043c21a83d5278a4ed20d0caaf003e420c031809f19fa0f5421a8aa480fb07a49e5801f029a163c2fb807d1336255c4eb8a15152630bc53c8aaf153a1acc9c386430c0217fc2d98d4d052a13643f787e303b64b843d181a089b308b4397841d212d0a5638082951a9d076e0dc83f11bd101f62fb81e92796007c0a686170b1e353403e81db23ae284453a894f139e264c54786bd0c0217fc37b88e71212242c48188991a66218c64d8af90e561fbc56b888b0086119c26c916d289e1f820edc1e92796007c0a6858f0e4611a45398a0f0b661adc0d08fff083608bc3d390b7122a1d5c661867c83434cbc031814d07220ab40d08eb519aa103c6d690cf07aa10d491a407d83d2007c550933707220ab40ed8063034201f40f28d1c83b72a5c59181da91cf11a437b91d7162d202658b84db9012240c431858d0dee2c5c4818b91121222643d287a905d61ca40c98ad711061f8426d846509791f86832855b014622c203fd0b9214613842fc807f08d229d22c7d103032e1e32270ca790bf22a1a0fdce51150d07a6367807b028e193c19984e0828f055403d87e1008e051c0a68a2b15522a945758a9a80f7007c03d8b970d9e03d43f08047028e349455241478d9e1934642407b8d9e055483e86cf02aa03d403d864f0fc2011c00f8d1f0f1a3cb40f482110d0a1bd40a384950d4e3a642c78573044a1c840758da91486291c5028fa51f2a24ea0f4c6cf01ea37b403dc64f00f61b3c3428683043208440fd847b00d611c405781e920fe051467f41e98fc20554327807b0d9e1a143418219042207ec02381e90dda14a428f84b283f705342a2921683d3018c0a6801f0516273487f8cd503d20f744738c7d14d229e40fd885491cf440c1ee88e71422341c391932e91cf0c344b888ed13091f860aa86cf1d8e193c3f0833d00f60534342868308f611c49688d5b11ca248404485448fc31a740aa8ec709c3) (ReplayFast.packedGroup 6 0x19843218c17176608944db8ed300ce33544dd840f0ef61e9a099c26b13be01c4037806d009a01240258133136609d4745413384d6277c3d8825b00f63f6c4f1834102662ccc13880e721da227a135c4bb16f609ac4eb806d00de012c0388049009a01ec66c89e308d2386c4e5426b854a26cc036806f009601c4024804d00f633644eb86b70126023c1c8826b045e26da25dc9d700da01bc02580710092013403d8cd90d6e024c04a84ba854b275c15289cb0d9e01b4037804b00e20124026807b19b21adc38c81f30f12238c3eb87c587da10223c4c9d7012602543a6874b0dea3cec27b471993ae01b4037804b00e20124026807b19b21adc04980951e4a2dec25dc8dd0e961c8c4f142a580da01bc02580710092013403d8cd90d6e024c04a81ff0dee2f947f4874c83eb077c04c407b80e201bc036804d0092012c03d8e8a83c7078c10f4133809601c4026806f009201b4745407b8f12195403d89db0266272c4eb8093012a1b040fa899d03e623dc3428d330e3104ce03d88d113b501ee09982a513be1954049807100de01b40268049012a012c03d89d70f8a12ec72386f70e9a236c5de90671a3a26ea25dc07b054a096c25d47c5854a275c12d86bd139612ee19e804727c101ee152825b13ae12ec35e89cb0dc601ea25dc2a513ae278c09989df0caa1f14204937707aa0f74207841b137636fc8458af6854b04cc4ef809300e201bc036804d0092025402589d70976391c37b86bd0e9a04cc4ef89b313ae012c026806d00de01c402484bb1c8e1af437b82a48977275c4d9813313be096c049809107da110c3e286c113b646ec0f442a59fde23720fac6c1133a2e0c792413390da272c32a87890e121a0c0998ff3054a32a20a9c37701aa4fbc5b6413384b61e2443689cb026619dc32a87090d060ddc4d988c51252381c37686f113c61cd427881f50f6e004c4dd85cf0c1634b40a991e682671c241bb8655026622bc462892915f612ec0f448af8caa1c24341837700ce3c14457486d91a2276c4eb86bd01260244473806713761f14220841513c51f163c486550126023c435886d16f634cc3e248e78f12275c35e86610caa096c049809513663b4c417883316f6300c43688dd12f210243a68fcb13760f5437a872109461e7435186eb15d24aca468c9d70d7a1e2432a8093011e2b1c47b8d3310661f167e58bad04d51e263c486c913b509c63d882708f131f1447b88330f11208e08191928f8b012c026806d00de01c402486c51156391a3dcc46f0ac51c5632a87148f13024c04786ad04d60894362825b1da619545908fed0e2b126c355856b1c4615c2382c11d16d10f8e35d8ab085c7017c2b042b1a282488a105c3992391038e07185b90b6e1faa071c7890f0a0fc438087ea815b01ac8898bfa803f02b43dc801e815b2aac0568e7b154502b6105801f0f8a2adc5588aab01c62a6437b80ad15c2242442d8c2b14920c6c1f6905d017a2c5448740ad803e1f1455b8ab11556038c54c86f7041630ac524831b015a0fb471d91030b964d5c94388e71e161184009884f27e62cac6ed420b803e1b545cc8a3283271a0c342847f041608545a5806a815b02b400f81638daa3ec2056c01f218e4ab2039c4d12599000e056800318060f8c18e834b05c6286c75f8991004a0ac407f8bbd0eee2b2c48f87888007096c0c980030326096c05682e3004a03fc42f8bbd0eee0f8c18e83ab151a2e1c5658789057613ac3e58b07102621cc0b18073000a073c9e1419398062ef43bb83e31bc21e220b1cbbd0eee0f8c3c482e310be3d7c49181cf032502b65de8acb0eee0f8c3c484eb05c60aec01282b101fe217c18e84151ebe248c0e781630fd6234405688730327161c03940ad85761c12039c2e3177a2b2c15d877707c61e2427580ff004a1fac41f87cb1026217c18e8f55015a04fc039819316c9000e3bb831d01fe0b8c0128bbd07c61e2456584eb160e21cc15d87eb107e185c42f8c030696153c2e387150b0e000c7aa471585c62ef456582bb0eee0f8c3c484eb004a03fc59190a485db4bbc2ba42e398063182158cbbd07c61ddc3c482b10b4e300c7b642b196762ef456586f70eee2dfc1f1878910be1c541588a6f03ea208c0b182ed05c6073c626883a904700945de8acb0dee1ddc1f1878909d62dfc07f885f063a1f2c3f58b071026208c41f8873040a0b8c0568b3885631c540128bbd07c603fc42f8c03063a2284406883705c60ac41a54b39839e441a158cbbd0eee2b0c1f187891596217c18e854f018221cc09f819305611c561f18c0316710ac67af89230e2a0ac259dcbbd0eee0f8c3c48acb09d62dfc07f8c031d7a16e4537893f13061f9c0fa8b3916472ef43bb83e30f1216e456584eb01fe217c18e8b2316752d967b38f5e85c71ddc1f1831d07620bb41718f6696772c1c4394b2d94c616cc5394ad9933e256c56c4b238b0e150c0e782ec960f0aec8c88258924f1bdc5584287850e198c5de83e314fe3af453742878cc6007c49386cb1ff2198c1438c0307c63db2493c663050e300c1f1831d1e160532446cc03177a1ddc1f1831d111a2b2c3c48b6506961bd42d381f3017a1a14326864f0ac2053477b488d8cc61b4400f471580e604fa331cbbd1922217c20a892302c6387c2758f5f063a342c07f8c030eee0f8c1a580230146)))) (q (q (q (ReplayFast.packedGroup 6 0x25de0188ed092e701240188f2292df00c4024938c8c0701240188602924700c40248f70884301240188420923f00c40248e8e856f012401882b6922300c4819490780922e0240dc0490062206a473c0492241238e02491468a8700c42a148e180623f7a460c031118123660248ba491a300c479e48b1806222c2466c04900623d4a462c04900623a4a2e3c0490b8d22be0188d20913f00c40248d488f7b00c43de47c180621f023ddc0310f752276018804915ad1fce01880490fe51fbe02480310fdd1f3601880490f991fa601880490fd101de018804900ed1f2e02487ca8fd701243f540578092015a3f3c0490fcd1f9602487e48fc701243f1486d80922b6a219c5d526e2241c75b440580c632cc50e8433080a4d3a429c9d109e61f82425c5f721811a7e34f8a58906b34ac551482d8d9a1954425480b995a41aa404c6570cb243623e2c6c10f731ae454e4719834a15c2157c0490062217c191853513ba109474e903b20aa145c6a48077014e20fc15744ed8f2a402a1dbca790b6629a20b0c3af076e05847c140378ee6292201ac049006216cc29e87730dee2022019cfed01ba1ee2018c71912f6202c018899f006613b401b89931aba23ec45591bb131d00ce4168d5d11f613b401989a30062267c38c89730f8a25bc2be898b0bbe00dc41a899280671c644bd8037132600d401989a708361dcc1b88cc7122a31a241ac7630d5a15840828495226e4bda416c71912f6202e01b8993006a00cc1b783191642265a3e2c03704f6264a38cc9a70f8a25cc38c898b09da39d401b89930062267c24a8adf16d243848dd84990bee004c4c78987049e1afc3bc8d170e421aac4f28e788e3300c44cf8037132615f438c47c5806e264c3c4c6cd048e2da424a87c516dd13b6018899f130613b43c447c591c239e2276c037132613b413d897289db00c44cf84ed0d82266a3c4c57b12dd1c66773896e89db00c44cf876311ee20cc276427b8d9a125407c4031806e264c6608037132609ec0188f31130d00c64d38031131600dc4c980330ef217e4364876d0e3244544bb89b512f6459c6dc4719934e00c44c585f90ef200dc4c980331ba60cf43c4897a84f71ed4018c719131e00dc4c987b1134e266c4d186f704f625cc35e86c9006109ee01b899300663ce483a897b1ac225da018c7730e32263c01a8031006612744bb80f512f6328420d827b10591e264da89768e3300dca28899289db00d40188ca1133512ee30689c4866f0e4c19b42a5a1f2097e23e8b5f0ac500de4d3899b04be267c01a80370d6a1c8c4888acc84bf00d4018825f131e269c152899b0d5e305c46688351aba3f344b28973185625ea152c9771336269c12f898f006a11a43918c1713462cdc03389171ffa25fa135c9510546487212fc9a704be25cc01a8031006e266c39186b70d36233441a8ca084bf097c5f4897684bf1ce44d189a70d1a097c4c1814d130e16cc39c89a30ee600cc6b493db12f5097e39c89a30ee600cc9ed897b165e0c6c6b4885507da097a005c21700161a2a10acf5d042a2c720a0c7b11fb503ee329865110c5024e362864d092a303c256851f19e5024619293f6811f2a1c506912b1941022e151829b02960504263806a80f702140438fd525fd01c687a89a080df01b45718b2c80db214c58b404d8dee2a02025cbe91de90126036806f009601c4024804d011e276c03d89af0122024c1cd839f072a26cc4d589b701f6277c00889bf018a022c78989bb138e2ccc74540fb80f626bc04789db01260e6c4d98395136e0c6c1cf89ab07da1f144358869109a2ef41a58c59017a26fc2b085a71922278a049c08f13b601ec61489ae811f012c026806d00de01c4024808f1c8e09ac35d89d6811f0a94047807100de01b402680490096275c04980fb19b21ad44e9864f159a23dc6998fcb0e42323437640938126273c07dc4bb1356025624a80fa81271bd44eb8093012a1ad45858acc897701ec4d786d300e201bc036804d0092012c2bd89bf21ee3a2a204c64d16dd0a96038806f00da0134024804b1d1601ec4d782a5139e19545b742c781d62ff2152c9d70d6a09ae04789b704d6106c4f142758da6085c1ad875d188a3fb2135c76317de4dda0d1c14500d5046641280db213d03fe163848a811f09ac0d189b300f626bc047809104ea26ac2bd89bf21c239d4009824301fe26ec19a842f0716278c07582a510d621a44058bbd023202f461a89df1ede3242152c9b308121f141ea89df160630d207fc26b034626cc1eb8409063a21ac434884d01fe0d2c75789de84eb09ac03d89af01fa13b44e18e75138a17dc30689e300261de48d7840f1f9e4dda135c07b135e271c2be8ee31355080e101866c83470cb403d89af071a023c04881a3135615f42bd89c7137e39d487080131a06461c121840f113a03ac9bb886b1016046405e8561186a0d7c893835c834701ec4d7838d2246068a12bc0dd1aa2084c41241339cb646f203dc9e300da01bc02580710092013403d8cd90266276c35c825b13ae1c8c7e588dd17ea33c2099c9e30266271c036806f009601c4024804d00f6336413589df13ae1adc12d87231f9623645c88275139607a47a8825713862e5c2fc936484eb01b4037804b00e20124026807b19b209ac4ef89d70e461adc7e588d9172223746618b7b04b6) (ReplayFast.packedGroup 6 0x12061ea848102e6007ca19806301c629c40158a0b0c6a29cc53c87b1061a10f4435884d12f2288c93f8a768903007c53e81732866038c53884070056282c31a867b14e505ce0718a710056282c2408a7d0c6a29cc20381731446127453c467b94f2172637b830d1be905ce31a8a7714e6120453e801f14f211a46ff8a7480330cbc1ae835b1f6a428403d93df02e6343c00c80ce8903038c5388b3314ed101e00f8b9722062ccc73940e3803e00ac505863514e60d8c52f80e30e9e2e5c8818e7314f2019c6e18a2303fe120453a93230e4628e47f583350dea101c34c846108f219b48aa88b90f3a2e4458e85ed081e37ba240ce7300ce2e5c87e802b0c6a3c742408b1d0f1e1e4c14d903710a60c5410f8b3a81c729e430b801f0c6a29cc0718a7d08d2088453a41e38e522272071c63506c6297c53980e31472078c2038a771e3a29d4321802b141618d45398067144607fc6e1801f14ea1c8c3d28a77122a1a6442d8dba880f17dc69e82ad0cba29da0f1c01f2866018c0718a390056282c18686351b8629cc4a181e314ea1c8c26c8ffd122e246c69987d7255e1d2c37d897e83c7007ca1980630056282c186863514e617248b58a2281c700ac00f83651416038c31a841b14ee1954186836314be101c58e87110d86457421e89f107aa0cf433d84a3053640dc797831503c62cea361c41b10d6219c6638b910f4e1c8461684a300c5101e015801f06ca038c20d8a770caa0d8c52f840710d6219c6638b910f5217dc2af8561185a15ac2298d8b00c5101e0158a0b14ee0c341b18a5f22ba10f44f883d5080e3a02240ca790c6a00ac6e18a39141629cc4a1874f0ea639cc0338a231db607fc186945707aa0fa43ce86f50cd622e446188bb17222bbc3eb88db184640f44d04363803e29e431a802b06c628e45398a0b264615e453a869d13e10d8e1b18a7d1de6007c31a8a731ba61b0a1b1c61706c6019c5f18ef286c73bcc00f802b1ba60e5c33d87d914ed00ae01586d5207229c42408a5f218e3bca015c8cb14ea00ac83a8a228057232c53a86cb12da29e431a8a7314fa1204015836315c624343eb89031722242442683ed06821bdc4658a75003e297c6ef89f1204a41bc88e8b731472385c793840f1355232e00f8a7d0c6a50ec5394481890200ac2d380110abe158453e8461017a232c53a8a790c6a29cc37b890f11862cac5d3890b15c60fb43a9834a9197250c79c8a390f56007a015cb8314be00ac0088a7c805729e431a8be9144629cc4a186f7174a29d495589f1005624343eb801f1e7228e476d87ab119635825d2ca790c6a29cc234801e97072e0c86389f097072e0c2404b8da2221e9a5c1c63514e6250c062857914e21b5481c801f14fa1eac51c8f390d8750ec53a402b8c6a29cc53c86f700551a9622c8b828c6b0dd400f448197d2288a1baca7909020dd431a8a7d12861c8427b87230c9e29d436192850d4a3c5c511822514723b6c0ae448186ea18d45c6910309023e1407144818c6a2e34505837514fa440c36192851e2e288c51c8edb090118d65c68eb3008e2e9425ac1e90d9e11f425a86350abd038e53a872314161adc51c8edb045e2f8407187a6974b3acc1ba87b4932f3dd44cb4b8d86ea29f44a190c726b6288c9ed8a390f5602f47ad902486eb2e1c39c8374971710047ab4b878e722ce40f44b83892e485a5c0d13d25992dbe3f98829046d268e4d187e296db0e4410c907f06b50ace1ce82b296cf1f0c019901296cb24f430a4b3980223c1c10d8b39008d08563698f57188e2f1410a4b17845e2c5a5aec06922f12d3e1968e3096971e3c203894c96771e7416a8b1c85e30bc49dd4b399a82086a597c65726c1263659786bd13192cbe50a86b315392cb684a87fe964701dc423830e962f310c6649028962b07140934b0b81be2d7c996806a960f286c6458a0696074ea45194af7835a3152574c65d0de12b6e5118dbd14992b6627b8aa695af194432980ce862712341894acb82de171a4f2cec3219d278e6c493b6810f021c0a780851b124e849c54087810e339c268865b1f46450414d92c705a624f24efc11d0ac5276e5888cf691ff38bc3c2449f829e021480083cd093e23fc20644cb956a2a648ea8aa2810f053c04384cb259a34248004087810e4b340d781ad17e2276c7d14087a59a021c5a781af17e2053c96a49db829e0f3480084c90cfe23fc03549d788ee2f248e749d385463f9a07bc0f710a9273e1f5925a939737645324035806a2a3a4e3c2b7198e24e24e1c7bb0fc526fe3f787e29377422451148c9951e283c4698a2681c724543ab88c8812328442348a0e806300c404840498092038a4dbc04915b126ce0248b068fff01243ff47db809200c43ed41db806201240ed45318062012429849af8092478a4d5c03100924062103c0310092081a4d3c04900623b3a4d1c0490062446a4d0c04900623b124cfc04900623d8221dc031009210ea0aec031009205724cdc04900623f924cbc03100923a5a12ec04904b909f6018804904f90f8602483e0932700c402492b8801f0124018800e932301240188b8c931f00c402490228f5700c402487aa931700c40248eb0860700c4024830284ab01240188254930f01248f94983809200c499c497f80624332450c049114124e60188049127125ee018804916b9)) (q (ReplayFast.packedGroup 6 0x31d214ecc9112062e444858d3301220c348c08893151e38f420f841d0d6e4abc43087ef0e961bf47f0407d97d201f20d0c0270046156a01ac97b0e9900c614e80350f02123c22480310f0215240f481a0853b30ac01a42878146057c09e427589ee33e447f4039827e203c44e4019873a006201ac031007209d400f8549029a00ac2fc878103d201f47ff8ef506360a1c04f8091162e253c01a42878f02068213ac6c90072152456e40398062152413a87810b1e16f401c8633122500e61438031003e152401c8197005617e43c09282850f152401c8197005609d4018801f04f60a7201cc275007200c400f87810a92163c03182871226149c2fc8363029a39ec39d45279c92007a13ad0c700622fa47a240398062007c2a48ce90a4e00e40158d2f19d2310c4898bbd1d7a15e41ea89e9073609d2293c031003e152401c802b053b16f46488cfb1a5d00c62a489470062149c512801f03d233a459e829d0f5628ea14ec0310a9207a43c087b50539149e01885490f0201f43da8c92806318fc36a86c90a4e00c451d93c5150900c62a4863f0d920534015853d15022a0c73880308a4f152431f86c9029a00ac29e8a811506190c36a8a0d0d5a2a1c37b8b0f144a149c6868a3a8c7f2a042a4848f029a2a0c0158e710a7a18fc51d8031950e1abc32186f7161e251c3c28d4b1fae2424485846508ce0c94193803110b6330c69987bb111e369c40e80430dc21d3418589008c7f03d4293ca870dee2c3c512852712122b8a293ca2510b62b946158a0c891f1e04110444d884a41347dc89aa83a725ec21e4141803e15ac2b885f701d6348c3d740e7803e012c3d8874920721dac36786d501ce041c3e19273013e050446489888283007c0a089bb03a6007c08d80631666510427b8a9b0dea3faa0e9c141080e007c5028a0f1422106c18d86430e46046c3d38999122a18fca2587f481cf012c81c86d501ce284c02581d301ce2a920e9c0e709ee074c95f90390daa1b3c3a4801f15362a4451592631fd61bd4a2040e783a64afc81c86d50f621d240a0801f16662fac07341d38e921ec43b590390daa007c1d0806724fe123a025c04b14da074c54b8ab7155e149c545822115420534226807f105e1abc0159443122a286403e896710b617ac7c4482f97d228c46158a470636149c545804b0b1e29b40e98a971542053422686430056245429e87f48a4f20bc615882f17d228c436a804b14da1264015853d0b1e074c54b8ab7148e2d8418d8891154212546258adf0a4e190442548918c8639f4627482f80963f1c025807d1462074c54b8967155e360450c8a6d093200ac29e86170b1e2adc4af8aa11aa6200445d887527ae34c460684651386264a400c643118e236c48988df045a1e9430087ef1b3a0c344458e7e8d033e242ab89928a4f1c845db84f6847f08fc4e94083810606fa115c72b0456332a0fac4cf002503de488866c809703dc02581f50d963ce483e8767226e041456f8b6925ea20020fac04b01ee42c2041c7e91031012e0258a1903a62a5c55080830056354c29381f51d11149e55b8aa122061364557830d0d5e354c59b8cc3122e2374226886106ae36743a587ef0df23f820facab703a603dc0258a19155e0c3499b80470106440c54b8aa10d5e354c241856b0bee1e9448b8d331b3a1d2c91a852f1c6d015e02180571121012e04181d3152e2abc55086af1aa630ac0258a4716c2313c48a8cc7198631ac5cd8c1a810707d4a0281d3152e2abc55086af1aa628640418a3124d207dc5238aa9010e0c5c69e865b09c74dac459894083ef190c0fb8bb2810707d407b8aa909c6020a0facaa903a607d49ab846f08c2172c7e98d9524d22cfc90041f58daa32f207bd0c701ee07d4934833501ee0e5c4e28acf01fa3b04293838706eb06bc04e41f581ee0e5c0e9832d01ba07f40fa898081ef03dc0e9936e81ef291c19e8a310636286407b8aaf03a62a5c4b38ab71552499c32a92cf06ea20bc44282250e290dd6601834d017a158c66f86a10e2903de5238a1903a62a5c3b68b61073a28c407b869d154103de18d80f71651074e3678eb30f6a074c23e90f90ac646b4328865325ea15ba0e9ceb30f6a1b3c3b68661156e257c536858f03d2096c67483950736291c5b08a31063612641ba88950a7a16d42d8868110ce21244828dfb0fce208410281d321a9126624c814c912b1b3c3b681e9072a291c1cd8a3106362adc5368ce913fe03145b0858f06ea14f434088951092156c6fd846103e61a1c32090d48d032adc5b08b910fda313c3d386411d962a8201cc6cf0d0200e25d3d2a300c12e9626986ee97471ef47cc425385e6505a0efc1df04a52e0e27e84f10b390cc61988cb496e712ac2b34b3b82ea06924e1c0c1018e270a4d0d045236e24242c487f489b7045426d461f9dfe187c27040738baa3a040a4900700e615fa30fc7230c3d25fe7418e7314b9232e56f84950c26321a461c5e7163a17548aa914d1261214e336846110c51f862f38b1d0baa0a643f046c3808a0e648488f8d18811a663f588468cf71afc0ff8ba289030fb41a88f4d069202f4336875308c24f32138c3931c0109ae2fc85f713e2271451c417394be15dc53840e38cba09aa015ca79090205cc03180e314e2101c00f802b141618d4539943314ee09c453e83dd0b91) (ReplayFast.packedGroup 6 0xccc49b8fc3147214f452186bd061a04bc20283e907d610ec1a68ed5131e136c606866d0c8a270a26dca39146e00c40738a43147622e45c8869d25f510ee76a831f068a263c2ad889b211d101650e8a05146e00c45238155147a07fc76a8a4914821de452180e7147625d41a8831f080a4bec9ee86550d9212546c344058d7a07fc29e89151226216c8168f4f10e2303437d843a866728dc01880e7024a0e7c502839d143a291c4248b910f0904be50e8a351e5a35646674125946e00c41cf80e7073a201c50e409b8136291c01b839f140a0e7450e8a43093a28f409287af1d8e30cc6f84125873e28141ce8a1d0136291c01b8a43093a28f410d81251eb5026e3b39039025e136c04d412f8baa101204dc767147a29045a5809b0ece1e4c1ea8a43073e281435e839d143a07fc52490390ac2157c05e846106a240b4427886b122a20cc7e0812f00c5026e52490390be628e41ce8a1d073e281451e8a4114861af40ff8a3b0f3a2c743f0821f066628fc97d809b0c86244c0318ce505360c6417892fe8667195419944db89b61c2452044db873e1eba202c561073e0e7402d900516960f5414f80d1062e356420284db180e25d2403c1971492030c51a47af83d2308423e80fa8137290c04d8a1d1fa229223c2ca391476290c97d884f1066300c4348fc100c61b2412d878502aa28f44428a41044a30c23c2ca391476290c97d812f10de28f2097ca43061a28e451d92fb04b61af41368a41008204ba3a4c47f15d51c2e1cc8e008dc31dd4452890912491b5611a841706d51a2e2e187e48d0f23ec3eb88ef15de1064a11843e8c7f1d04103818d887a0634221432791de2e4420d8be723160dc478087f3064e201c07943718d7208bc3b18af106e118d61f8931c8c671f94945462f837e110a312cad72389178620d85bd0c3230922dec91b0fae18922c7ca830afa3b8c4fb4507821e039a25ad1131ead12668aa8eef20360dda113c8ef15de2e4447889e1044e0aba247c01f021e1e043b98341050a01d403187a9081e07d419a91be83eb146c2b081f50ac50b0e0a689ef146e42f465f42858f02043ca024277802618542b79119139215842b188bf161107d627e85f102ee2cd20dcc1f50ddd064e9ed8e1b1d66459c25a410f803e043c0c98a8f037228fc54e86f7221106e60878193151e007c3b98c2b23022a720c9c1b90326043c142801f0236018c1a090e1062e0b0c19a8e75055a38e40098daf1a8a22cc7cd8561186e09da161c7730f023ffc18d841b09323ccc2d38bbd192106e600f810f07da0a143b987811856431c7ff90590636106c5ab87a70e46255c4cb4193821e007c3b987811c5e387c4818b910372007c4d8841b032506e654d801f021e38bc70f890910b62a445728a12832730ac7ff410f87da007c1428773021e096c67493db1bba06e4368870b0c9e064a0dcc2c31d8627e45ab89b0821f0a141f6801f0ee6185c1a0848f0b7a046c031858f0c6a25a408781b90bc2254c509830d0d6e0a7481086fd0c5e244c48b891b177a21c469987d707821d2c6e2904b0b72107c20e87cb0fce3a2c40988190bfe141c0df8915109a330c11485430b262de409e462f86ae218479387a51d1617dc0ad8561138a0d3c2b745e1891e007c08d806312d22a920dcc01f021e046c031858f0c6a0fb43b985a7222632441ef8cfd055224244858903121a10742fb8b7b1a662e443eb8527154a284c1f68c05061a4abc22186fd138a1f8c0dc89f88b7b123c00f8a9d142216f40318969153516f64468d5e891f0a1400f811b00c6123c2c7c5cb26ae275c7a48b1326d5123e00f82850236018c1f687730b1e169c2ee85e1222632449da8bbd0bee15ac24790f514864344692458f803e046c0318f49259a12645ba8a4089330fb418d841b093200944ab8fa7125d126677687aa850b00c40a68a6509320a142c743b788360572142c1e90062007c36883b70e460a149ed8a36850b00c43b983410f02106c3d3896d0509163e01887812795149e1ab88610fdd12660188781093219849e54499803e32444818b91006229943b98a6314d207a439193db0f4e112620d8a36853b0c2c9bd403b81420db2018c549006200ec24c802a80771e0414e854900fa07a486385b308da00ec9948bc9078100ee00f87810a92163c14e81e9185601f42d990c708da112401d852708360a742a481e9218e007c3c0858f185601f423686cf0b661124484884d113214f44f580c518ea156c0f984610d0e1a2c32786f509ee2792293c9031722242442687a90f4e17dc3918adf147e27dc1f6906e88930904224890317221ea43d385f715be3c22224d329179228aa14ec29d00c6007c293811b053a149c0188549093200ac3c0807d264e3af44818b91121221342c7844900c60c7400f8adf04f63ce42fb8c591ca9149e0188549093200ac3c0807d053a4c9c00f8ebd177a018c2c78d8f1dea3ce420a8d591e6628721b1c0630236007a14ec7810a9200c403e8197005616cc00f829d06c63bd464883ed12122134224448f8636106c79944499856431c7ff906f26090d8e36a807d1982125413d857115be3ce489b89c90c5e183430792cd0ebe37e4009909d1c222c2214ec5491f8e1e042a4803100fa065c01585b30b1e007c30b8ef519222424426829d013e27ec5498a1503fe))) (q (q (ReplayFast.packedGroup 6 0x309c2f685f7083609c411282f315b60c6c78d8ccd1aba402c47d87ae84e329fc20d860d184e09c42fb8409067e23bc5c883ad0d430a8453b45ed84e217dc0158a7b081e309c04482f905ea29fc2048d3b075b17b453b8a750caa468482f42fb805629ec87d8b2484e314ac3c2827114fd09ce51180bf149909c617d87210bee09c450583ad14f200ac53d86c11a2e25fc139900a875b00ac53d87210bee43ec68b86c114f109c60158a7b0e4217dc1388a4d1e7e50cc48a891b17ea1f5c1d68a7d0ec60f74865843d0e8629e21d6c721005629ec2fb82711e7e24545fa8cc7149a02fc51182fb0d4233d41d68791947235d411284090ec51a8639085f704e23cfc48a8bf5005629ec772876284e31c842fb827114723b6c3d6891517ea0cfc53b86a10f5e29f2350c6ad0bee1c840158a7b0f5a246c3eb891517ea21343c88a751dca1a344a186610c9a1014511810d065e4c6a202c3ed02ba0c6c7744271805629ec39085f7066a1a8487d87a51a2e24545fa84050f2209c453a4791805629ec5668a788d430bec1398a76880b00ac53d85ef15923b921d6d18d0bdd0bee17d910314fe402c4bf87530a561c842fb87af11e223bc6018b91221a28e419a8405075a1cf40098a0b0caa06a40d68df317ba19fc940838b07aa1e4451186a106921a140ff8a728f5f29e40158a7b0ec626743568ee514161264384864f1b490bee390802b14f629fc2fb8c2705f6102468b478585fa367a204ca79005629ec36086b51dca282c2048a748eff0bf40d7852b0025130e74e904d01da21b20d1c31b2075022e150829b0116004c261892d0345091653a824514151dbe53986b114e91b860158a7b0d721afc53a91bb14e51af656f8b690ac2183c88c46258f9620622f9cbc705c50d661ac85608aaf3ee43f788a08a97190c46f899e807b1b4c10b862521de00f227dc4191139136e83487f289633724192836a81531ad405444a587321b4ca0144638afa27c221dc6d321ed10ce1e583d307fe0692202c33505ee0bec45983cb16760e2a1d6c721066a17dc29587a528b609c439e82f7116646cc59d83ca84e314ac1238735267a0e2a05fc3ab017e50cc53f413f94e200ac53d857d1dc627c205fc40511e2300c63081f3000629f418e83d7069623ec3eb88ef15de217c45d8a790756241421f843d1f5e282c21983050e9e486405f8a730da60dda05fc1b102ca0f5c18e802b14f6250c0fc86bb017e3d9c1d68189014604fc4088813101a1f043e583e108c619a205fc02b14f61aec05e8943107e20ec41b87eb07c219a423187c1014202fc64189f104e228e2219c3d7080a23ec3eb843f063a23c4601834b02ca2414630885f075e435c7b4440594f200ac53d8ac7159a26745398a75141646ec52f857b04f627c2172d1bb14bd00e61eb831d10d621a4426885f06960ebc7b482e5032a028c0af803884c70f5c18e89151226246c4268bf510be1f5c630834b0ec60ebc7b4843f120a10f4131816505b20624051877e873f14c44268cc7217e152c49c433f80561d8c53d43338676129214aca45146e15ec4f5425f960a41cc018827e845b1bc43768e0d0a4a34e2114c65322b106ee2af856108f246140354073a1fa175403992cd052904962db86e0813729241148a3f024a281412f8a3d067e291c52180e714760e7c51c92fb122a330c116891b0fae246445a85f30376026c4f58937080a169c58e82a90666457475d8e5300ce107c45783eb14391016114833f148e290c0738a3b073e28e497d891b0fae245c6998a3f0e460494502825f147a1acc04d89eb19363ea475d439f845228fc19f8a4714861c8c12f8a3d03760494502809b00b63e8423c8433143a0e847f5876d0dea02e219fc25f04524bf451f425f8376026c09280470d9e386c23e84b10742123412f91c684371e040738b8b04350cce5248125140a026c4f58a351e5a47fc66842298136049485840738baa01cc3c8829e824b0a1411486cb1f62049451b428584521b2c0738031146e1d9c5a28c96845308a45238be9050a2872114c011037728dc01880e7024b28ec697809b824a026c50e4125824a0acc19e8b671ffd026e0dd809b0eca30a40dd809b0eca386c502809b147a0ccc52382291485026e092809b0ed90cce0dd8765140a28f40ff8a43061a29243d88a3b024a25f451f87231fd61bd419992fb222e00aa199c6430e461af448a891710b62dec6618d330cda09b447e874b08c201046d841bb824a1dbc3e18a05143a3acc5218a3d148208a452390fd037508a601b849c837704946608a3f1d6628f432187c3143a1dbc50281ff0ece1ab451a8a41206225e419f86f5109e1e5c59587e110a504961998a3d146e00c452180e7147624dc5248125147e053427d872314723f0c2f9853d0ef24bec86389151226245c48d8a0510b6226466185eb10e234cc3eb830d0452243c2ad88fd0b1a162c775874b0df6028c284844b03760022092c12512f90cce0928e1a825f119c23288bb132634c44e14125946e049451c853d0062039c7e18a4714860e7c502830d073a287449b8a490be6055451e81ff0d7a04bc199840507d20fac21d834d0aae28dc0188a47073e0e740928155147a1e143238a43140a28740ff86bd09b619b23c2c39d143a29241cf8a05146e00c452380e7024a17cc0aa8a3d03fe) (ReplayFast.packedGroup 6 0x9c45138c2b278a2a42138c66107d21e04015801f0ef20cd473a8d3d0c8209c461590e108c636bc858898c84e339d404f8c2b21c2011c00990af085e141c77a8cd5114e0bcc13844639cea007c33087810ec21bdc6f18c2b21c2236c6d78047215e02442838d9d1dea4f1456c43e988c6012c01885ed00fa28841f485068bdb118c025801f185600c40cb802b0eea510c3198a21192224343eb85ed14d118ce231924c8bdb00c45308a09093a0fb45318f85202916f60878a208a4b00c453344ed9dfe1c8c7288a6883f707ec534446388c6019c5c344638f02039c615819700560fa42318b9709ee355400f8a850bf213b40e58a670b522a6c29e87a5122a244c44c8cc30fea21c40d085550b1602ac548898d1836143c2258ba289db0fa4231878101ce30ac0cb82ad1a7a46e432f848d0c2a115c567851d22b5118e1f481971a7a0c5c32d82ad020235142488463010a10c40a58dcc88c71e0407386148887196c36f814507a10fa63648f3915b90cfe4a586af170906de0db841f087d0c9e011802506a10c3e27b879d0dea2a9454d92af1856284a113c97b08864fa41f489be833b018c52c413f803e2ad205fc57d04f62802052d1491761018658e81ba805700ac53d806114e2029409f8a7d044e288c05f8a4d28b615dc52f87b721f905e64ca92cd01a207149f380bb033a05e217dd0770de21bb497f85251fa90b961f5834a82d707fc5ce867b069205ac1f0427395da31b44c74227827e29f4052802b00c229fc3db84ec827f02943c09102814b00ac53d80a5144604fc53e8a77044e17b2135c7a70b7a0f7a113c0a5144604fc53e83ed044e293453f806114e2193c1358d3d14723b6c2f083de84d729fc53c872305ca29d20b0c65d215904fe17d88ef172229fc0158a7b00c229c42be89f1027e29d456f8ee70bee3b6c3d4413f82c200ac53d806114e215f44f88a7f05f623bc5c8812d11ee2cdc1138a4d027e282c1938a3904d60cd456780fd1a7a1ea42418641081e257209fc06114e229fc4778b91025a462c47987ef108623ec3eb88f118060294511825b027e28e476d827306363094482830f17d905860308a71005629ec2be89f10aee058452f42fb805629ec0308a710aee15f43b18a5f13e205863708a0b04f608543b740a5805629ec0308a7108c6089c526832f068229fc0158a7b00c229c408386a114720bec1fd81610cf21a4c1d18a731f6a282c4558adb1e5e01ec47780af23b62e445b2812d064e29d496991a70add00ee052803a85f700ac53d806114e23bec0158a7b00c229c453f86a11db628e40838227149a0cbc8488ac509fa41fc3498a0b0dc20cfc17d85fd064e18ca350c227149a0cbc0158a7b071e1cc4505873d21c61a8453e81611c620374370847f07aa34d42b246a1871e089c526873d0d42438a39ec731141600ac53d806114e229cc45588ef17220e3c1b28107044e29341978a7f02c20374135898127ba29da398c061027d089e3988a7d005629ec0308a71017e288c53f85770afa297c4f886c30066424450584010bce29cc72b88ab1c62089c51c42af849a26045e180ce800b2f9c19182af000a227a30cc4150b7a1864727473194fe10540308a7107ba40243d485bd21051c3e06e8f5a8e1b194c3268ad71e6a0e3c5d346a1805629ec0308a710e923bea34dc0eb19051a4e06e925085cb0184538802b14f615dc17245338c921a4c3dd87450a661f8a339d0fd0f1e247414d8b1c8bdb29cc77c8a7882e70c843e04161805629ec0308172805b00b40b045e98d2e1a6c32484868a471fa445645219b660712219c5331d410bb632e865b0dd2148c29082ed214109162f488c280c300ac53d824500c210cc2f68a38886729fc53c8365086609cc53a463394ea37fc53b462585362c62306c1f304262bb458c8c768ab318942ac45ed8af627144f842c7858e31aa25ac8ef15de31ac18d88fb0fae23c460183d522aa10fc1a5868709ae04240b2863280c310cc53a806114f229fc139c02b14f628e4116cacd11de2bbc5c880a880c310cc52f806114ee07765398a7514f2183453a8a7914e612d40ee9113026606ec53f879d0cba09cc526826522aa0ffc15189d108f2254411685250ace07c4827873d011a088c13891ae84e700ac53d877b082a2ffa0eec06900ca17b453e81dd1d024dc41fe8272896b29cc53c8a77096a1c4430644b594ee29cc53c84b50c1b29f42f6c46914fd12d688986f50e1e253425a81bb9cb606ea25ac02b14f612d42b384611682243a25ac73702fe037c8b0827280c310cc53c8a5f00c212d43868a76896b12d452f4061896a11f453a802b039217b430686890eba194c328867325ea1024030460d805629ec0f9821914463e747ad8acd14fa02f447883ed18a517b623e901f14ed072636981c88867091456f440981a2017c1d443ad83fe1202171ce5b05c5093e3e68730848b17dc6138a7f049e43ec53c824511de2e4472787a90f4a293453b8edb0e460cd45908a74848b29e40158a7b0ec626745668245081109c619a8fd516760f4a127c02b14f629fc61385ed0bee29e41278a4d1c9e02fc48a8a23198e2fd43c8802b14f6461c4ce8a0a849f29e453f8c270bda17dc1388a39066a093c1c586a10865093e0158a7b044a093c53a87230d6a2b3468b88f70e9e2f5a138c3ab14fe)) (q (ReplayFast.packedGroup 6 0x7c3bc81a506324b3405b807f0112034c24b8601085a01cc8df89151226245c48d8571198e21c469987d701d6021c19c40b7834a0c6403881970056007c3bc81c7013625340ad870912921bd403387210dba06ec5b28adf016e15ac30084830f4a245448989171236330c4388d330fae07ec0438fdd14c506ee2959214834b0c5c4a4894d0ebe05163ae844280ff25340ad87090dea0c5c038807f0542004c0c392cf01a7019c0cb81c70ebe0c6405b849b00e502de015801f0ef2026c05b85f90c3e42f48518a830a7a106c3218eb8816f00ac3bc809b237e245448989171236216c66388711a661f5c0fd8087127e29845108a6314ca1b543578d3109da22bc3a2408783f6213442d802b0ef214f43fa92a1010e2a3c4a78edd04aa431c508408780561de4325833f0c862a04a22841b136a33342c68905014e1a3c299407f80e2065c4a4905f16ca502c379407388461a8a038c07100e60c5c03f81bb028a034a03fc1a5062e01c4039807f00d6389c04380b701a74b3437292ce816f01fc0358e3908e6131c0694087816238e432d84c7079101fe0d2831700e60a6c03f855f0ac202dc3ae92cd08aa4b1a03fc073034a06cc1fe829b00d2071c03f90010eba4b349638afb049611642f885710ad620c44ef862b0ed501fe03981a503660ff41fb829b00d20c5c1df8e3916ea021c86d807e83670a6c1e583cf0eba4b349638afb08b21c620d2c0710db21b6c3af92cf08de034e2468b8080e301c414d81a50eba4b340d980d300d606ee2378e2881a7140406941b38dd62b442638e66834b01cc5be8071053606ec03981a5079a01c414d818300d613f42b1807100e60a6c58e81a51c72365464c41a580e201cc5be8e3905360514058806b125601cc5be8e3901621582038c07316fa01c4043875d27c64b32043ce3926d60f4a038c07316fa021c03880b79c7202c41e9407180e21d7496686f308aa157a038c08700e624d405b806b03660b4c4a68df107960f3c3ae81a500e215c20d9cb7d123a1bb483f91550eba196c0588c98810f158404380b78a0213cc377408780e6158449a8087259e447c66f8562810f01cc035837f0eba19543278def0ac201fe11185f080e7071c03983c5078e069c71c831726d602c40a290630ac201fc4a685e7015e2e9203fc1c7015e071c03983c7078a38e418b936b016205140d3906300961d7c32a8b750776026c00f80870dde1bd4898806b05a20d841118ef500fe3d92043c4d30a8a13cc2b24073862e021c03981c7016e38e432d83c31a12418c379845508b213342af8e290ac615ac2b891630c2a18ac9a240b7a59a4b3c0d986e907a202dc87e91550f2613c42af41b3843e4b3c96681c7015e02dc94c8b1d0366004c0d591cb230a253474083b90ddd06ce17a8b0912921bba05bc1c7015e4b3c32a8bc9259a021c0398223016e342413b40b7a59a071c06881b301762d740d581f5016d088e156804a843f071c6849062810f0cbc71c81c7062e347468f8d95017606ac0439063043e0a6c1dc8630843f4284377913120fd021e37490a120fe13cc278856480e7071c043843900e60bd4850907f0992443a039c31700e6012c04381c70872418c11185a309a22f2496781b30caa087c156c10f1de9087e18b8073038e087a111c31700e6071c2e59141273a07b422e8e6d0b2a15bc0e2821fa80a0e846b541c7866a0fa40e38087043e38e47d684e2843f087c1cb8391038e016c19a83e90ebe3de4032820f0446194c7ad936b0a3610bc4f1422387d2071c7bc8065043e0e5c1c88223011a158c1878e6905590c3e0e3805b0096087c1f48391072e3de40328223011a0cd43af85610ac611840f781eb248638bc6158bf1079615ac1658e050906233c3908a9b1522284c3598bf6855b087c1119167209e0dec735856e8447087c1c8839707d2071c7bc8065041e459c19a875f010e197c9b586c9200210bc1bd801301763d0c2ae89b8843f071c02d83e91c361db438b93591ad507d60c1840c838f07d40e38f1d01ce0cd4111875f0cae04042b7857123723eda0e3c1f50096039c11182ad07d20cd43af80671856087c0308065061e197c0e3820e861f0ff4388829b05aa0bc418a42ad83ea012c1f480671671088e19a8b4324860fa40fa804b00220ab41f4833503ea012c122806701ce007c0158223150a17e4187422386664e447c98222861f0ab40fa804b00ce007c01587790bda0c3c9c883330cf6123c50943338cba0cca187c9171a660fa419a824500ce1e7418787110cba088c199467b866a0ffc1dd81a5071517b69ee9364891f0ab40fa804b00ce123c32e916127220cca247c1f50096039c015801f0ef20cd49b28a85122e246c69987d7061e0f5424783d3081e38547538c2e891f0cd464e430f87d20cd4122830e855b0cd40f5875e84eb26345498a8f0d6e283a138c3351c720c5c08041f587d20cd413882750bda1e0400f807f21721ed4748848f1c72351418b8c0909220ab40fa84310c29123e01587811c5e45f4489848f249a28aa33cd07f285518ce1dd80ba8bdb1e0413892c084eb0a3c13a4463944a2a043b48a0c84eb09c400f802b0ef23c7454285ad0bf209d2138c27108c60a3c78e8a9088c7043c23185ed12d228aa2f6c3e9072217b488991ab0422460c84045ed866a01a45b64463821e) (ReplayFast.packedGroup 6 0x3ccc09f4091821231e2039c09100e501f65f1809a80e7012403e804913e60cf4039408390d624540b3844117ce0d5c0414073816601cc0aa8049003230bc54189f317c6489a059c073009227cc5b380b280cf2a0c09f80671f8102ce024807d80322702039c04913e60064031804b01222834039807d10d22a0c19e8a250166026c1cb87c7185e366454040b3941a00640318865150d024602490c713e501f602489f3009600c4530868d003201cc42a8bdb072e3c5c03e86ad0032018c3bb80491c3630bc026846280fb3c5c0248019033e03740fe8551224e2dca039c04913e600c4530801900c62ef40018a2505662a048338c2e80e302cc756404981ce00c4024807100e6288483a80e700621e049ad93ca80e701c40738031009224fc2838073255627ba039c0e70032018c00f866310d221541ee8415087e01cc79c828480e73a7408487aa80e3039c01880490032018c50480711442007c33188691f8229a2038c04901ce1e0403e40498032018c0738777003e01245f4807127b6026c7968d591e66198c21d8a2a80e301245f4801900c6039c3bb807318561b2c04d8f2d1ab21d9c24a8b510e420502033c7232641012605b80710032018c0738777003e019c4be876d082a01243d389b10f521c842fb856b0ade3534906848d187e157c32e91130bba083414c907b0dd90126073801f00e2019c4be801900c6024450a8a93153a4e1c3bb84d90c86255c61783dd082a1db435680b7122a244c48d8cc719862ef442f87d72616492c82291d3087e06f40ee84eb0b4e06d402482e3060620fc0e5872d051a1a541d98485123d02461ee84150eee02442e4830d151e10f471e932080cf034c00c8063016e0e4404d83231e5a41c403880e70eee007c6178957142a2a4c1ee90af01663ccc54e843f060e2ef403381b5208a474c39684eb0605034e00c8063016e0e4404d832320e201c40738777003e42bc0598865012102de03880e7003e0064031932726260d8c3bb8a03144e10542e4407381ce1e0415640718032018c07387770dc646ec087819311d501be0f0941080cf039c962801e803303a405b801909ee01bc069804b00ce01cc13a8071038e026c54d8a1303ee28aa074c0b700322a42069c019016e38bc038806f00e635545cb81c70136007c548898d228901be00c806f17d228aa037c0b7003201bc008804b068238bc069406f80de006401880e7150a15e49f840b781de03a405b801910f103be05b80190a4a039a074c0b719d200640a340b7816e006c328847701d20acc6748bb481d302dc23b85631c52194468e8cd6816f2c4c05b40d3838e007c00c809b221228aa05bc0b725ea3d6a05bc0b7259a15bc05d805f1d6611f459c91ad258102de58980b11eb502d602d822080e7071c039906112fa1a741d040738d9601c49558019038e01cc3b38c97020a46ec56f8b6908da1d74404873b1c6a4bbc71383790ac22c24315828880e70044038c06f0062012c0e3809b003e00640338197005614f41d5876100e216a42fc8001145501c6037803101ce0064542406f94ce00660388073003201bc32780e70062007c0cb84071666071c04d841b00fa288418d8c4a80df01bc03881e9003101be00c80b50c9e01cc073803100e24ecc2de401980e6039c0188b3300e24f2c0e3809b00e6007c073803100e2006420d893f032e101c32a90751442057411290f10e421e9c5348913177a01ba00cc07301ce00c40388a63003e065c20381c701362824534841b093a172451083d50031021e12986f280ff4414079407380e6012c0188071032e00ac3ba81c70136007c85e8c2512262ef403f401980e2065c00c843480ff012c0188a610f6a29a466e8eb314c501ce03881970056007c3bc81c7013601fc18b807300ce021c069879d01de04f448a80e9259e051481b80b6828b065c0338cc70056007c3bc81c701360eac3b088eb005600044b2853d0942513a074ccc700561de4320865511d60c6c3fa853d27ca513a069c08700e2065c015801f0ef2071c03f831700e6019c1ea83ff01a605149678655218e46fc4898871122a065c0158779038e03a4098855505862882074ccc7259a071c07480bb01d6511c0cb802b0ef2071c04d841b136a11ac19c4145a2aa196c2638cbb0ebd034e1ea808700e2065c015801f0ef2071c03f831700e6019c069813da37e1e9432a90370e424b3c12891a081a7065c0e3809b07561d8448d87d703f600ac20d843d061a280ca258000810f1d8409f831700e6019c03881970056071c04d84e10bf22894043879d01de28344698a830caa40dc96780b784a21c52043c1c7013601c40cb802b0bf2106c0338a250636251c30085ff09c242f43bc83d522aa135c04387a7122a246c42687d71cee074a043c3ff00e2065c043407f80e6019c03881970056071c04d85a70f3a0f541ff915509ae007c3bc841b00fe1ea43d380878e42187c32a875f077a447a03fc41b122a246c4268cc70fae01fc5308a25128e511c83785b5063624142ac843e80ff246c3eb8915198e213420d85af0b5224fc5108339063624145ab834b036e1f944028f6a80031de418d8c25136a3a546668915122600040ec884d10e216342c580a70322113c3e08811050e0b9409e4073862e25244a6814502b61c2437a806700e2065c01581c70136))))) (q (q (q (ReplayFast.packedGroup 6 0x2c0454c401d802200dc9fd8773146604fc96687530536400416582cf05a61bb420790e9013a1954327801d15462a6478083e314364c1c1408283017a0e9408f80ba817302cc3b98a330f1a02dc09f83d5259a1d4c0fa845d02e202e414d9001153202f4377840f07c602ec267876301d64774477801315de22cc6358036816702dc3c680bf07ee41fc1fc84c901c602cc9a640bf816e1e3496680bf1166034c06c80bb02fe326483c83b9086206e206cc78d016e0404069cb550cfe133c82740bf9c2228c41ea80b70f1a4b345b08a47017e034c071816100ca045438f40d58f1a19fc32e923d1661034e069878d259a02ec0758c6b198e21ac21f8113038a27fa069c01115661e34966875310820d2c4248c0315de21a41b58c6b087a10fc11280eb04c206c40888a1913fe04a40938279066602ea05fc0111c2228c455983d50ea602f40bf867d19322104035907901c60ee435682cb0dda19549108ce3251902de3c692cd016e133c37383d3210e1dfc2b740b9827e05c45198a9907c6210205bc5a50f1a4b343bf83d30542362205ac78d09a22eac2d180b30137026c9ce40b380222acc23a91412465026e295865b05364b1c16983cf127a0bf400a40918f1a1664048936b0cb601f459380110f1a02449b5807d152e196c2cc814f15664c3c04d80150e6a4c0455086f50a021c7c3b1809f8e9e23c447b88bb166e19a423087dc813700443c6809126d601f4559930f152e196c2cc81490e9e14a44b5846109fa01ac96386f510a219a2048c0110b321e340a78149156e1d3c559833b054619745aa8ae90dea140422e8115155e01ac9658a97261e0b449a08b53044a02743c5851f1542007460b88c7117619a423084ac80fb053c0a484d10cb60174868930100d612fc009407980222adc5598577262a3742039c011154d01c62fb8aab25ba24545fa93ea80cf00442b1835d06c2115c0f28213038a04041d34063958a13f43498d51238641fc893405b9a7a0cd402d80bb0296004c2178385071646cc1798fd500220d541d4403180622ac202dc33503d6413c1c54049951a04fc3b18e4b0d6202fc55140318022280455b813f0092292402d8a33063600c454c893b186a38942ef80bd01b61ab44208bc51929016e0088c1d127501260088335138a2b3c69e845b127630d48e880d1085e4af2018c011146604fc35d8a01156e0c6c01885df127500c609f8561017a036c42084a71555007e200879a8033191c0ed40118062012400c806300ea004402481628023016c00c8f2d009200c40318075218e007c0a6801104be2e1c422401f80b600c4024801900c6026c00f877b1e5a356462584950c8219542b8856b1e6621cc07585f7016a26d4a1e40118032012401884c500b6007c031877b1e5a3564008814d005617e43b8891b0fae35b4a0a87230c8614f4860405b8062012400c8063185601d2025c65516424c9424d8715070215c2018c04b00622d9c0394031809641841ce8e1b0062355400880490032018c0a6802b00ce14f400f85f905de01f2025cbe9008e012c02d821b02a9016e02492c0809741840188a9b00b6012c015405b80622e5c024801900c6016c00f8d6b0722026c19180708097012c07a86ad006213dc2c090611aaa2e5c00880490032007c2fc8353122a330c34b8695044a120c5b58cd50ffa06ac30a856a80cf00c4533404b97d200c4509809b0032018c208801900c6026c191803120c22ca442c8b371aaa13dc13a8bb280634184008801900c6012c0338079006229944f78a691fee2fa450492b11efd00c68308067029a012c03c80310122026c00c806300561df4008853d0af22fa44fb89f506e6279c321875a8123006436780d480f341841c88c291c364f12033cb6300ce2d8c5f4807880cf012c033808f9fda35342468af70ae1019e71f82e317d2012471c8d950ac62604047809116ba44d405c8066812300648928630811f0064031809b0646012c5f4804720c2004402488a90baa1d94015897f003e360c2fc867109060d4c58b8915142a283c66188fc80e703741ce876d0092067c00c8033095640441af91270acd012e4ea90c70032018c00f877b00920e7483080110f862f8c3da809b1e5a027c5b38323029a00ac2fc8e491226217c438804b129a023c2d4853d0b160bbc25b8641242e1bac378852b1a9a01ca047cc8114c901ce1458fb518e20eba025c06501b2100a018c04b0062012400c80631fee2c12033c04920f9004600c80630ec201240398a250022283454380b300cd01ce00c809107220124a038011141a2a1c186807301662a0c5ed86b710b2331c419886b011e045c22040b3809201cc08380110c39024670d801900c6012400f84150ef601cc0088a0d128e2a040488a830d6613645438eff061a3ff448a89171236330c69987d711fa4abc3a5844102ce0f8428481b50fdd02460248a810032018c00f84150022283404893ad144a0f5c0ff9169061a2a1a048c073020e445203ccbcd278900466148073020e0e6c00c804900f2012c0088af5109221745778b91150e018c51283d7275a0e5404d801f0ef627742268dd50b12276203cc0490032018c1cd8a25000621a442a8395013602cc5408073150e1bdc631809100f102ce024801900c61d8439c86d100961ddc9ed8b990136501c9d68a250006) (q (ReplayFast.packedGroup 6 0x1d4c2fc87f70f4901be8508b0900dd0216042806f00f50d761fd8dbd17ba4f7c1ae8361071a3ed21d9c0e90af202da1d4c0e7113a05343f281f91e950b0618182c100250abe196838f02b20be404c80fd1afe0aba1d3c0e91cc625e405b81b701dd055e0d48156874b0cf4972802a87473c0c639934706750e8632c865701a10e7605c90bb01a90e6e32c92ce872f150c3f3439590e2217c5ea813726750e4651680b90ec626742bb81e1140608545104231890e21f444087bd04621f321c4c6830d121b4c494438784f628a21c0c53d203a3af21bcc74709ca1d2a1bacc271c0a004a17cc09905f205621b9cc2713890d8e165833c825f009c097404f80a2013a14ac2950bdd006609c8018830b0e340c2402982c200a2128c65104a10d7e03290d086b316042f843578b02185200bc581002d0d562c08d0e867f160426941578b02055a015c5a300550cf62ce802a8677167c0154339a6d600aa19bc5d300550c5e2eb802a862b176c01543138b3600aa0a1c143005505260a4802a829f053c015430f8baa00aa183c5d900550c0e309802a85eb182c01542f38c1200aa177c60700550b962e8802a85a7173c01542cf8b9a00aa165c5cb00550b0e267802a8583184401542b389a200aa158c4c900550ab63c0801515c50aae3c080151bd50a8e3c0801515a90a7e3c0801518b5097635785ea809f013c12e42958cb233ba144c327119909ae3b9826a850b106c4e3422b885608aa141cf59134d003e013800e811f00cc04742818ef2149a13fc8cb1d9109e6a0480be8397072c72142778046270a13ac77906ad09be013898e84c300944c3425f80d2484a12cd233019909467f6870c847f0cec11f424d8caa202a125c0251365091619a8fd4847b021411e4243866e3902111c655195906de1c981b6807b0e6401e42218bce2fea10fc33b0489086e15d825883f70f8c09f41f78ca62c7a0fac65928a507b675480d483d716ec06941e99ade02fa0f2c64d1b2107869a180b883bb500407441dba49e06720ead30f0199074e65380b88397398409f41c7957a02fa0decabf017106ee3ca8014836f03f40db41afa2760dd40d741b98b4200aa0dbc24722e60e243ae91bd093646843bf8574836b169401541b181fa27145678c27048646bc0d782f505fa1d748de84590de506be07e8393070d06ae32886530201069635a8696833f1dec3d441179ab2067407480b901aa1dec66883d7136a3334489891b10be1f5c08b83af139e10f405382ab032f07545c4401d838a0072008c0110811064e00882948323004471941718022132a0b1c01126210576008893a82ab004434f414d802226da0a5c01104dd051e0088d42828b00443e7414180224e2209ec01119d904a600888f4824f004493b411f80222dda08bc01124d90456008922e82270044922411180220e8a087c01124dd04260088f7c820b00441d340f580220ea2079c0110f6503be0088a1681d3004454440e78022256a06cc0110f6d03560088a4481a7004455640cd80222aca05fc01114d502e60088a2e816f00444fe40b580222a7a059c0111529027e00886d6813b004455d409b8abe11848a1409184124c32045c0111dc609fa03ec7630d6246d2031c063212101e671686b10b1d0176008827e802b47e400a9102806f118466d40298dda022c375401d819a02ea00dc75315e500563c6801d029e0054966936b0546197400d86f3161a058484984cf209e10e200dc78d003a00549b582a30052166400d8ae8805300443c6801d029e00dc00a92cd26d61dcc49d80290cba052403c92870db6004c2ce8e5f05fa0b446df840d06b2488a01bc01d0f1a00549b592cd029e0524048803700ba01e201bc01d01221e340a7801526d64b340a480790db616748cc91e11b7e0b4c245803680f319749cb82c100d6004c45b8e5e8053004409f87731565006e00881150f1a00740a78721002a4dac048845d1a021dcc6df82d120c60ccc112824d099500560148011002a04fc3c6801d00fa01e41f184d10cb605242cb829f127647f41508e5d0de62a8c39087630dea134432d874f11ee027c59b806b0d2a13fc55c401580221e3400e807d00f2134432d801b029e1d3c3b98ab30122487c14f86f51c564c3c04d88f111ee22ec59b866908c2117c72c8483002a23f41508e5d1541026e008878d003a01f4559930f0ec501e654b8773153100de0088b7724464f2c3b9807880531e3400e80370cb6134496386f500fa16740488773027e2a641f18adf00522a8c04f8e4a806f134432d878d003a052403580370b3a2e0c280845f09361a9201bc0110f1a00740a4806b00fa134432d814f0b2e0a7c27f8e59002a0a8472e8b77006e1dcc03c831314d900de32d806b053e13fc1899222803b1e3400e84d1175602d42d18773027e0ac45d584d1013500763c692cd003a07b41e683d122c20a6c2bf8941035e06ac2d292c30175007600880b70f1a02cc3b9801d07ee41fc1fc84c901c64d3423a893a803b1e3405b80b30ee604fc1ea8a33003a038c0b080d30306045401b80d5153207cc1f188e8803b1e3405b80b31c224b3405c921f27f600744598013035e06b424f401d80224fec90f8773146604fc1ea92cd0ea600dc00e806b02fe02ec07581ad00260a841e9840f18d621546ae8c0311f60d2493e81f307c6) (ReplayFast.packedGroup 6 0x15840188065122a21345fa801f002e1d8c05e830f0abe11bc018807d0afa0e446938a5113da22ac35880d1140e07d45294065858217dc187855f08de158402487a91c92103c6a2813300ca3eb42b491b3002101f69d68a81149e289406f83d71c9e210435d826280e30c3c2b08031003e0cec8ca8e4d1f35019659091bd00c30acc22a403180c204fc00b8a8d0f0215f40184061802e02840398017044245540658061122a2fd43b1857d0d5a01c413f865902ae19540324071802e1d8c35693eb00e201f44fa407180e2087c0bc406584fe2da456f86570cb21d740d681c513920392030c0af019617e411091550ef2005c5d887a5081e1c84030867300e101861109155003e1e7c19a8d3d079607bc030806502ae197c655820e82af39e45b44121922a2fd45638a868197005c0508a84815f005c187807197f6455403840a181b243f203fc5f9033a105405c83d70ef2392406a80af057e2454489891b136a331c1ca87d70142032c25c807e81ff15ac2b7849b0736071206dc08906ad02be1ce80d522ee212200bcf9d002e036c07e85df0abe2b3c22991bd1cea12ec0098c3501a2092498f842f138a06bc05e801f015e486408781a901fd036e7ce8c35002e39d4875801f02ae177c2af80bd01b64384099846f002607b42fb8121017a03fc3bc81a9069e040403281e1013a058a0f6c37d0ad5078624a81f50cb2386464741a996d215bc04e85f702c71d8c5c98352824304fc05c819d0ef20c741eb841517be0d2a07fca33153250bc0f640db8bbe157c2378479186a3e7409991550f3a06a40f080db01a2058c0f8845901fe01ec16882cd0a6e0bcc19e86390792048c09084b30622027a0d4c55f08de11e40d48f9b03e1058e1d08d3c81ff1e7407f8244802f058c00b80af8bbe15842af846f01a2036c110806b03c2253432e82990de21bb4705833f05de2b7c19d8e0d2329005e0b185df0ac2157c23780d101b602f411080af0092005c14a40af80d64b348aa829700f60f2c17780af09aa0cf20f0d0fd17f62d2c8ab4163803e177c0b180d5025204fc05b80d3017230d40ab8f9b0ef207840d4819d07ae2d5c7248ef10bee2b7c05a41e19eae157c237822103e20a449ea8a5482c7007c2ef8c351eae055c05e8f9b052a06a46ac8f2d03c224540b18a33153207b652e81fb246d058e3bc816283c3331c5fa876303c207b404e8fb318d5058e6ac80e102c617dc56f809d1e121d8c42088ef07ae2bbc51a8a530152295a14ac01f1eae157c2378221155628ac3bc81f11ab23cb452a8291122a213476b42918f3e08568d889b083e34554966845920061e720d4cf9b035205fc1fe808d00c106a6740916100ca01820b1d1391c91055e2ef8c3505de3e6c19d40df951a1054527401f88da007a047cab1082a295a024c3a30ac1007e00f88a90092177c06c4067811e1d7a024c157003d00ce428866e803f118c3c08067020e03745a78033186a1a4c84d801f1f6a07cc06f830f163a08342b1846108de058c0e28b69150a06a454c803122f62bc402441a9962235549038bb082c7103c6de8f2c81bf4244033c067186a007c06f830f163a158c2378fed06c2058c10681010ae215bc05d849103520d5a06fc56100cf019c06f830f0aba007c231815d03e2027493d845f150907c624a821524aa1b3422740df80ce01c606c879a80cf037c110806b08c6177c7ce855f05c611bc1068aab1fda0d6c14a83a50ef201ec1f18e75252e43840098249052207c4033879d059a0bfc1bd80710add0f8e2318f9d0bbe2aac35e8f2d013a403a03dc297126201ec1aa43a58bbe157c110806b05de0e8c1f18931067a272461e8c72803f036400f43a3874a0e8c2af43e3852e24c403d824519d60d5429b83e288e71d4c3ac859082c70d8410683610426058a236c2211cad055e9c08e8080b70cb471c8d951a8a0404248805b0176055c2b7446b8be601aa231c07308c6177c61a80df1d02395c71f85f288c701cc06c88a880cf2da492a806688bf1de42fc8d16819700ec0654417882e13ea22cc71b00d62c742b0817f0f39115e06a819d02aa432222ac46f165d0b0e161833c889f2bfc2b5442b8eba197432d8bf8846b10ac39782351719113600190d2882310ec0e443d18eba196c19c83d085eb4c0400982f506790d7e161835f0821078e39581e2885b1954399842c88871bac158806a887319a433786470572098221ac6430e463a6a216c2c30dd5108e035841382920cea208c2e505860bcc19e440d85620cf21e0c7bb07c108a6390911e842b157c562849515be011c25784f90a3a14ea0e4d1bb04523d6c36990f90ca24bd42b785f7042a2d7c23e855f0b4e00540e4927b0f4a244c5de83c1081300540668aa117e62aba0e4c21508fa157c2d38015039204fc5588aa3156e1ad467b41c988fa157c37a81c922260572203c2d30679100e6c98503070906ae36983bf0ae206ac6db810088030ce419d43f9930a25da172c2cf05ca01aa1f4c14f05ea0cea1f1c2f30c710f3e1698264879311647e243598bee0cea008d1bd00224d52108cacf091a218a0bbc57901d1007656284771fda2b1484884fd06b24a940bb821100390f1e04a805c878b091c24943c3a2a21e641839154877f194c6b843bd88fa157c8368e290802104c0348358877714842b743b98eb2))) (q (q (ReplayFast.packedGroup 6 0x1d8c4778b9101be1de47938ba904ea1fbc445889d101e0eac47b88331a6623c443888971176185c01a87210f4a1e9c20d8241146e24dc0f640358caa1aac11282530dda447c37986f502b612dc84c803500de14f423385b1007d01465498ab1001e074c3b1805111de058c0478b9117ce04820e9c6ad013a055e24a8655225d048652b8163002e29a430b876311e223bc47d8b9115de1f5c72785f715be2a74321812102ae09d438e80b1087e15bc1599291034738fc08041578c861d8c4778b910f4e1cbc47d87d711e222ec53489570f0226ac44e853d11121f244e68873145a0c6419587bd08ca450c336909503e61c1c26b8e570c4e07aa090ca5712ae290c46a832320aa055a028c00f002e037c3bc80e50ec6014447785050bfe2e4468b87a9175e1c8420792e1153a3b9c0e980a5066a03d607a840281cb027403d819080a3014400b8a69001e037c29e877915261d8c68b88f111ee23bc2fb860111762cdc5c887a7081e44b4970841d014a1fcc516882910fe2b7c54e8643183618f44398eab1ace0782028ca93002e29a44ab800f0e4204843b1805111e223dc47788bb10662e4407281a3153a07ac0d88a150fb20e3c51681ff0d01068e007872102422a4c3468dff03a6093c5168a1503fe0ba2090c6ad1aae0272028ca4325c22a4c00b8a69001e185c3b188f711de23ec59b8b9115de1f5c0728121153a1cbc03b87ef108e20540d1857b042206fc0289368842311044a2843e83470dc4780822f01d61d4c60c91bf0906375a090c00f0d1a04846ff824f0ef2068c516415791c621ca02ac7ef03f601540ab420f860a0b6c1f5805681af1954366824701ae178a057c1e100a602ba02bc37900ad07ee44e87ef0fca0f84233890e83e31de4395872903c61fbc407815708ce16c426e82870ab507be0ff88f111ee21d4419823b110907b645d8c031e52225c35d868d024214f45d4889d0f9a1fcc4408489003e1d5c4588e771daa03043f286650b62156a00fc53d112e22ec439801f08ca11443368583068d07860eb823680932b1c4788c0311761fbc0b58b6f1b9201244aa406f941214b444240338d7614f456388f111ee22ec44b8d332132055c23385b100664f642ad400f802e003c039806f1555074e24a926b010b309c56f406f952201bc04e807d83221aec13d81ea80df486452a91490ec623bc5c882151c9d003e555801700de003c04e807314ce1d8c47b88ef166e2e445778aa515222a6c47e80a9090629042bd8acf13f1010618f8b6e801f125403d819100fa01cc5338a2b0ec623c447b88bb180634cc4198aa51522284c37d86f9061a07fc442826d044a010400787211fe214bc25784610cda423c323864504ed003e54886a925261aac336856d1a32003a03ec191154a01cc3b18a6711e222ec6018a911456284c5a38f29173a07fc60684650eae191c13b834c80f7125456f81f50d9a183c61391370ae249ac96692ef02020bdc83183d280df005c19783fb154a01bc03e86f500e609941e7943f00f618ac3bc81e11482106c5ff8a9a80fb005c037927b013a2a940398d550c2e005c5338a9115361d8c47888f7117634cc59b86690e8a23f46d3846710f501be1fd832f03a6365c0378f4706b61c1403e406f83a6365c1fd832f00de0b44042806b255214e427f80b11bf20d54366821c83c334f42b5845b0cbd029619780a483a70994a1f862b15bd055e445815683930cbc1fd82650c4a0bea0e2c77917222bbc5f38f2704ea136c4b241b985a602c4158937082430bbc09041af81620acc70141038e6a1ccc201801311da03d40818c5c835325ec1f0874682f33ff43d3877901a218b202bc0570e950486169865502e6128c09041738e6a1ccc009814f03720ac436d915682c71dec316415787c200d602180348287253422141339162078a090c2d3080e0ac4159915500d610040a4916081a3193c384835f05a6034417a82b122a9039613a80df85de0b4c058833b056205248aa8e8081a30b4c3ce40cb8c9a1b1c8e08ac905fa0f12058c2ef080d01ee3ce8b190bca01ea057c0431fe102960ac835c80ff0e0c07e80f480fb4ee49ef8ff4806323bc5c888f110be294c743877b1ed2393c0988358803f0c7c0b94017803e005c018815d01b2314482481c924c501d63be8139266101c613d80ee80cb148c302404987d60f82018c031002e0572018c031002e007c2a48065017202cc0ce80e90ef6105402485f90f52245448d884d0fae25e47de80ef016e3b8c03f4049803e019405c8031033a10543bd830f0ac202f402485f70f5224544268d2680930c3c2af846f0ac20124110833b0262465405887370286391432e82990451019600f80170062019403880750ef2152403e80a5122a244c48d884d17ea217c3eb87630afa02bc18e841507ae31847b493af06960ebc16c87bf26be1fea057ca5113da22ac3588a0704f6294a052c01f002e00c4032807100fa1de43d487a51c92393c91c87210142029452986b11f5a1d8c47888bb0afa27b47718211160e49647f140a196d22b7c24a8ee7233e040c6478c5f06ae0404023916e80eb289c50f8b0300ea24545fa876303a61ac41c3407d9502293c0908e4e80e31de42fb85f915be4eb45408a4f144a037c54186b10c861d8c478885f10e616247b44065806244e403885f7061e) (ReplayFast.packedGroup 6 0x1c8401782251b6a333201ac01b01aa04a40598017017e034c09f80e7001e074c06f87790a7a00d43d389151226245c48d885b198621c469987d700a202d43219323046a23f460b8dc10fea256413e804f063600cc02b86010b16155412e844b026a0f0433440578c861fbc118881d08ca080a028c01b025204fc00780df0ef2074c06980b301aa00d43d3891b0fae2454663884d002e02fc29e80e70c2e01ec6ff80ef017207fc12a831b1cee259465c85ff0c02260a01ac13f0e421c8c05a807b1bfe00bc07780b9044a0c340ff8cc512c900c601980310c0204e42aa40338ef217fc287858a80630cac1948b6f04620c142258057026e11ca00dc00f03a6005c3b188f7166e006c0188a6f153200cc01f8aa3006a05c460d848300a2014e177856a80a30894478864314ba1df429e8873285e02648e440358062003c019803f1546006c52e8a99002e29bc02881d300ca1df429e87270c8629744b1876311de23c430b8053139a21cc519832b006a061c2bd8a0102b20be421b406585de02c42b782b31f5a040201fc03f01060192019c01b0062297454c801714de003c0e9876311de2bbc47b8b3711e229241918c831aea03ac1128033015e2a8c3218c1b090615cc6b982ee815f2ff401780838e6a309a019c00f03a6005c3b188ef15de006c0188a5d149235d41128c8306463cb454c8a6f12c623ec3eb88f71a6623c442f8c031176014430b87211bce00bc551864304661c94019877d05a60bbc19d81311afa0f648a18b5b0106508c34380f107b609ca041c89d00aa207c75290de806703ac52e832311e221cc29e82ef0add00be24a802e8063006c007801700a200cc0e980170ec623bc5c8816311ee2cdc0188ffd0f4a3b642fb80651146120c2b980fd2459019601f882317f900c60e980170ec623bc5c881631e4e2fd430b87210e4600fc4438e87006215ec04189f7061a06c4508403194a623bc5c88e4f0bee0b4c05880310ade0acc0d18f08807f195401f403382c6074c3b188ef17223cb472480e10bee058c5ff81d30ec623bc5c88aef11e22b7c5298887147e0c8c82a801f8af6001200dc00f03a6005c3b188f7166e014400f8a6f153200cc551801b00ca306c2418acf239101965518a9914de258c06f81d30ec623ec3eb88f7106634cc4788c031176185c3928727011e28cc02987531cee01540328a1b061a264c606818d018203143ed406583624722029c7270c8614f44b1876311f61f5c478861710e61d4419080350af628040d88a1b061a264c1a2818c8037007c54c80331546190c00780df002e29bc29e896303a61d8c4778aef11ee2cdc69988f1180622ec028861714922b9c00d8171176637040278a1b00ca1d4c0298a331cee02bc02b80550602061c20c836d096a03ac0788c3d04de25cc009866d0dea0a840f982d516321e72057c76311ee2cdc60d8dc11a6623c460188971b4e121437a86f904ee0d9c1a5866707aa372c2ad4053802e29bc45d832f07f6014a032ca1b11e222ec321853d10e60c6418d857b146628041fd860d281d006e00f8a99001e074c00b876311ee2cdc0288033154629245738a6f12c6037c47d87d711de2bbc69988f1180622ec30b87210e4a01943a980af00aa1064a11868700360db422082b5046603c43a0826f228502be3a9801714de056c73b894d1466058413283fb03762c64315856f05360eec4e490a080cb1d8c47b8b3715ce190c29e896311f61f5c478861710e6256418c831b064a28cc01a841900ca286c186837103161102032c3fb11e222ec029c60d04160d6a01ac7250a7a23dc69988f110e2225c45d820700ca01543de85b508ca16340af855a8067007c54c801714de003c0e9876311ee20cc02884950caa37fc03d8a33143607fc44282250d5609347d591c8803f003c06f81d3002e1d8c4778b9111ee2cdc02886170ef22ea413a8f270fe621fc01a801f066a00cc5318a8f1c7a2ffc2f4840f044a0e2c07e90c480670d943b188f111762eec4778b910ef23c9c5d482750fde222c3f9882911ee2cdc699861700a61e943d3840f014a040c29e80af0c8600cc60b41038ec623c445d8bbb0fe621fc41488f7166e272c5328a21034a23f40248eab19620782029c76311e222ec5dd8ba911de2e443bc8f2704ea227444183ab11ee34cc43888970c2e1c8c443853d015e07c402985b50b1a162c0af84bd01db11942ad40af8bee271470e408f814a10c42178374803f1d8c4778aef1722007c51e80a9151d007e00b876311de2e443bc91bf11e222ec5dd8f27175209d43f7888b0fe620a447b8b371a66007c3d3841b25be28dc3218c170a7a00ce02a80af10e5007e3b188f111762eec5d488ef17221de479382750fe621fc44e88fb0fae2bbc6018723110e1e8c2448a3f006628a418d8751003e39dc6358965038a22c4076898280671e8c391876311e222ec5dd88ef17221de47938ba904ea1fbc47d87d7011e2844186816707c200ca047c7a30e462ea43b188ef17221de479382750fe620a444e881f15de23c445d8bf504b615ec0418741061612c44808e08806b003c06f877903a61d8c4778b910caa37fc01a8335007e1c846338102807f12547cf8084806b003c6ff80df0ef2074c3b188ef15de2e4401a88bd144e28f42fb841b058d00d6007807b1bfe125402881d3002e)) (q (ReplayFast.packedGroup 6 0x15dc0324027804e008c012908f126501d681f8315060e395c6d1406580aa010c00f8655000e03640ae801714c607a40328ed900de28dc563845f11ee34cc03a86f5206e10b41608d37002501d6853807480df24fc20d941d0ec61e9c61185fd11ee23ec0dd8d330fae288477589cf044e25ec3114065802e07a45318055003e19540328a3700de22ac03ac10b141101be39088f710661954085802f044a2f3403740658e421d8c47b88ef10662bbc00f8655000e057400b8495005e30e462f8225149637fc03740558086005c8f74043803e001c06c815d00861c2467a8b710cee1e5c51286c70186293c4de91548087001c0ae8dd1002e298402a88ef1722010c3d387a5083617dc51d857b269501565438ac71501010e3908007150e2a0400f80430d7619540178c15044a283418688ab11ee20cc13381ff179a2892021c007150e05743908a810d76007c51d841b0ec623bc577804300a708940174043800e4c246ff85f4803f007c039403583ba1d8a00fc017000e4ada007d15107860c545e2400b8e262642003c00f000e002c039864f1a36007c69e810e803f1c243278d1b035e1b4c02180648017001c069813f001e04a406a800b016a1c8c00f80b90636234c07786d300e61c24327817906ee015448a81f307aa37f200fc00701a604fc00580b50e4604a4007801f0e12193c0bc81c9122a06740a98cc7027a1b4c077401f800e01ca005c01b001d001e0078017000e007c005808f00a6193c0d78d1b253e4e9c29e803512c62a8c50d8a5d285e28cc56686b5061a0f5c3be88411aee23c447b80c70182192c3248c0310be34cc14487bd00ea081c1bc40358c2e058c04986b50e4633c45ff8ba911ee23bc6998b911a52046c503841d05020c347f8888b0069024e529811b1451014e005800700a649d2047c6c5226e409a029c00b003e001c007832d195201fc555805324323a1c50889b11726267203fcab114ae2a7493d8ffd172633c2005c01f000e003c00b86d300160114384864f035e01961bb81ab00aa239424684911b0a0cfa022c0cb155601145528053a43245245ff4045a4f648647438a5314523ff401883d7063a245407e8393008a1f44095401f800e003c796806500a6007c6ac807f274e023c5248aa31e02286a047c16311d62ffca2a407f803e001c007806500a6193c38480170da60efc02a83770cee1a0c1ea8d850f262e840f98471266a05ec03f81150b76064c7428acd0d6a23bc4748b911de228ca03fc0451629007e007800700ca014c3848f2d002e054c0dc86ad0da61d8c47888ef17222bbc8bd8c7d02c603841a98bff110e180451f801f14a5014e32787091e3e1b1424a80930e660ddc89b805308f60cfc4724065800e3cb400786610036019412d807f1556356490c927b0f4e2454489884d17ea217c3b181bd154a2ffc51f8a53199631841eb81cc80cb3cb4555921924f61e9c48a8cc717ea31f4678806480ff003c00d800724323cb400b803d155600c693d87a7122a2fd43b181c70af607ac5ff89f680371b1424a864d225d001e00780070e12193c00d81c90062383403f8d3d20c501fe02180d10e1201fc7778b190bca06ca03fc64f22aa0ffc23d809706aa19fa032ca1125be2e544ce4047a5c2290c50a91eb1539001e003800f008e019419a8ca9011e2aac19a927b0ef22a9454d8acd0d6a2ffc47b8d171752103c0cd8b37013e089403f838a813f17a4440841d0f99023e003800f008e019419a8ca9002e023c5378ab11546286c5698acd11ee34cc95786f519c24722047c3fb002e49ec3bc8aa515361ad45ff8d17081e17dc0ac8bdd27be0cc468d91970add001e007804700ca0cd46548aab04b60d9493d8aa50ef22a6c56686b517fe23dc5d4841f083a2cdc3e688810bd22dbc00381d9090e1a52041c335227610bc1b9406585de015e1348d3c808f2aac552804715362b344778b9115de02a452040558f3a406c3424047801e1b14049913708f64b348aa86c5092a193403d81e72055002e36992a3042e3c440bf8df7178a002a021c64f0e121b4c6d28498806b0de402140318c9e1c2425186ed16320e242608eee8037003c327870903921b14a1a837708f611c48aa8499259a24a417d400f803602cc00b80bf01a604fc073800f03a6185c01a8365007e02d4391864300aa058c0ce8ffd122a244c48b885b198634cc47e8c170906089402780530a7a1f243fa80b9013200c412d830d013e011c6d5874a80630cac29e87231ffa24546618c1711fa246c3eb89171a66244c438885b04fa00c202ac0b3007e02d432180bf01a6039c0e9861701be1de429e808f0172015c3fa84350fda237448a85ff0c0222e44248f271cee015202bc7790c861c8c30b831f00ae200409781ff173d015e190831f0a7a1de41b280e70c2e03bc0d880b7018a015c60b88c7166e330c45d8897122e237413a88611e4e01540a685b501d9015e190831f0a7a1c8c02889151226245c48d885b1132330c4388d330fae34c447e827d0066156c1078b6f0c020972028c77904ea21847938b6e806b006c0598017017e034c09f800f0252035401a8163033a055402880b50c863bc448a8cc719861fd464188fd0a7a03ac24182ef0ae501460aa819d027e058c06a80510f4e332c48a8225198e1a6c0574051892a055409f816301aa) (ReplayFast.packedGroup 6 0xadc2988e3d23160a7449187e511be2d642898827007f192c7f88236801f2a640078001152e252c3b188f117ea2ef400185310086294478e8a3c8017185c01f80150002027477a876311e223dc4778bf511762cdc5c88bbb00163be400a8bbd11ae2ac40438a9c8017000400a809d1dea1d8c47888bb177623bc5c888f7166e1d446a98aaf156e2a8420491d50f4e190c8c588df0836107c301804900a2096c005403f814a00fc03e876311e22ef40408054807f000400a80a50d1a257c0ea8aaf156e1d8c47888ef1176300c3a88b9115de3ca4793803f148e2d8418d89650b562f9c73b87ef00ee1f8c4158c0d047100fe000803f1551029600080a4815700542a5400f8af6003c0c840a5946228b415185b300a901d64a380751419027e00a83f50b8a031c9fe409787e608049784093802a1cbc9d1408f802a0fd45e0816d1081002e000864312be28644b3800a810f190c46f928912dd01d600a86bf03fe22ac47888bb177a300c3a888d71586414c76a87e304de03da032c33d0566100202ac2ef15bd013e0008aa88087000400a8a971c5e2b8200ac001002900ae32a802b0d9a12541818c8680731fcc2a1860280670be40ef8098805f0b0400f402d8ef63bc44f08e9d06461094016402b83ea2ff441689c921b20acc0da401f85860cec0a7801280331b346ab40178d9a195413f400f84f627d2004c9c925ea097c91d4007800e0be41604007813203f411293c70ae90006003801702ba036400f804301d202fc00487090c9e33d45b887970172169c00c83ab001e455429e85f90af22d2427e8001016e274404b8ee301a9006600f800701b2002467a804312c2043a004c043003202d40178017017e034c00380e901ce0574059809d005600e43bc85a90a7a1e9421a89151226245c1dc80ab10b62264661825d10e234cc60b88fd0ab6162c775804f03ae00cc0af844b001100e60158043002e02fc00380e9003e03640ae8075017200e40ce810f082a398c08b8ee3016d00e600f800701b2027a015c019013a010c05980b5005e005c05f80d3000e03a400f80d902ba17dc2fc85fb0bfa01d405c802b033a00e402a8315082501568aa801f000e03646d14039860e1032015c6430ef610547fe831d07ae245448989170fea216c4268cc310be34cc29f85411a62305c1d78eeb05c20ea200cc007002e0f1c00f8655002e010c05f800701b2057400c877900aa1cd40439084803300e40218019017202cc00b80bf01a6001c07480e702ba00ac29e8579016e09ec07782551dce0352015c039005624544268043003202cc00b80bf000e007c06c809f00c9021e1608e4d0765019605c815d033a10541d381168073010c00f8655002e02fc00380d902ba17dc1d98e4d210a0154003804301d205742fc80650056246c3eb891310be24544268019017202cc00b80bf003e036404f89cf033a00e418e83d71ed20e744828349075e03046a3402b8086007c32a802f000e03640ae80870f5a315c2078129033a0cd43d2877900aa1cd43998013029e0f341e991550dce0c1c0154087803e19540178043000e03a406c815d0bee17e403287a70ef601540ce809302e50196003804301d205742fc801f01b2105404f819c807302e40ce8e63016e06dc0874019805e010c0598017017e034c00380e901ce007c06c815d207e06ec03a85a70a7a17e401c891310e215542c58177016e37fc13d819d01de0abc79b80d502aa115c37d822b003100e6003804301d2057406c801f00ea17e462b8dff033900be0218017017e034c00380e9003e03640ae87210e4602d40328039015e244c438802f011e04a2017c00702ba036400f8043016a195402a8017017e03a405285a90a7a15e42c580b7096e12540178c5f1dce021a052c0430172007c00380d902ba029404f8116815f001c0ae80d9003e010c39080d30e4602d432a8055007202ba02ac7790ef601540ce40af8086034c003815d0e4602d400b80bf01d2309406a808f8af2023a052c017008602fc00380e9003e036404f819d1cc6023e77380b6807302e4069872901d217e43d087a3013e06741eb80390c41019600f804301a6001c0ae8723016a19543908017017e03a406c903f037601d42d3853d0bf2019448988710b1605dc25b80b70dd61bcc4a6845d030205f465b870b00df094c017406580ea034c39180b518862f3406a4043800e036400f8065011e1c8433b86ad002e1d8c4778b910c9e010c0ae806f08be3ff400781da811f1c243cb8b710306193c37686eb058a2d24035406f9ba23bfc7fe87a7149e106c69e8a3a80cb010c04e801f000e03640ae801700ca023c05280af0aee1d8c4778b9111ee2cdc5318a651db201bc8ea88fd146e089424183351b6a1eb4207838b01fa0172057d1ef011d029600b800702ba010c032808f0aee221a04fc92101270c5418391551b45023e04e876311e222ec5dd88ef172223dc59b8a61150e37445418eff1502289479387510c8647545ff88df0f4a34c420f841b0c0607ec02880c713250196021809d003e001c06c815d002e01d40328577110e117a032c00701b2007c0dd804302ba005c77f803511de2e447fe87a7149e103c20d80a51475010e00f800701b2010c362867680ab128c0a183151241010e021801700aa019448a8bf50aee2b1c53140658086)))) (q (q (q (ReplayFast.packedGroup 6 0x2ef446b88bb0dee0a8c1a18be50f0e4a9c0fc816f072e2b2a043c25b00e30054358876311de2e4447b8b37012623c4944864311762ef402c88fb0fae01c438e841f21861a641084071802a1ac432188df012602ac03b83f1108e4eac5e04059802a1c0c3c382b90cd5010600a86b10ec623bc5c888f7166e23c402083e70381010600a8bbd07ca1ac432188df2512267c462902e804f000400a800f1542190c3588ab71462257c00b825b0ec623dc4778b371722024c46f8aaf1aa62ffc60b8d170336106c0208048802f009c00b800f1622002c9f588f111762ef46018059075a286a02cc015002e009c00793eb11e22ef446b8b1111762eec4778b9111ee2cdc601861700161524030846901264a2450a81ff1922006402c4061813e2a72013c001001e3bd200cc0150ec623bc5c882810fc60fc40e04017800200540078aa10c862adc4b38a191462257c58893eb11e223dc47788bb166e2e447c4809311be2abc6a98e8917fe305c5ec8d17088e066c4c88048801f000400a800f004e005c55b8ef91531005e0078027002e006403880ca8033005400b8019004e003c005814502361d8c47888ef177a2e445bf80a101a2021c5408a510556411c00a8a810ec623bc5c888f1177a018496691b105d61ea49ee840f06720f341ea8bc10f0e16fc37a8e47030e030a043c01501a202840078027002e05143b188f1177a2dfc45d811b00321bdc0438f590f0e0fd43f388770ec623c445d8bbd010e002c2a480611b42436c7cb40d180020054050800f004e005c0a2876311e22ef45bf88bb0016152491a8a8511fe426415585bf0fce21dc548876311e222ec50981ff1b41028600b800b0032009c00786170596028400a81450ec623c45de811b01a229441f480c30dea2b82068c14510ad02860008015028a1d8c4788bbd16fe22ec0058549246a492c47f90991596139c78a4017809e01c400b800124ce0064027800b00c2436a038c0550033009c007807100320284065c09f002e2a42050c015028a1d8c4788bbd1ac62dfc04f80150ec623e445a88ef172223c4063894b15021f942d685f908be45f40f1873f0c5100660008071004e002c54b81d515162b1c22f88ef0e422e4455480190002005432a8a8b0bf2499c9ee8adf16d202840d680db0fa9031e00a86fd0b6e33da038c00f004e031c04f80710d9a055c54840c7800201c4366815715510316669849519e501c600a8027001e05143b18ba911e223bc47d8bbd17221f5c0388d6316fe027c4d2806d248e06342db8f271c8d027e00a8ef880e3000400a8027028a1d8c4778b9111ee20cc4788c031752003c346895f152e28644b38f27061a09d43f9826d0fde22743ef882900420da4458816b0eb20c6c0f74027813e009c03840c3885a2f4a013c02700a902c62988a3a815f2e4400a841b184a1e9c5f38199113d027e04f8a92814b106c202409f8002003c0058191155e28543b181ff11e222ec5de8c030901021e00a93a520a6283202cc0290b8d009e5498ab1004e01c400080590ec601440e98adf246a03942fb908d14ad01c613d919a80b30144013800f11e223bc5fa8bbd00062e4400a88d71ac6255c52b83ed1c3e0adc13a924b0dea1c04207841d25c240dc3f2889d048e0cd428285030715009e5498ab1001e009c0288191002a4e12013c00f00a2064400a87010e061d8c47888ef11f62fd445d8bbd180621c40018b910fae358c01387eb0fca1f8c4238817101a0fb415b829f04ea14c4207841d0b5a227428285ff1a2e144402c8a05140e0b7419a81bf020e03d202cc01503fe32941a482870eb2164a028c001155d00a60b6816f06a1003e0008015146224cc5138a33001e2874028825b145a1bdc1518ac70b4e23c44778bbd17221e1c038841b184a28ac99387a70bee1954390833d0676007c15882b302920ce4014805900d501c600a82a30dee2b1c4788bbd0f0e05bc4778b91216a23dc69986bb175216dc0388015054616dc56388ef172242d457788f71a6623c443886f70d760ae415a89a90e8e1d543ab864520aa010c3f98883116220a425e920b06d60dbc3d18e8c80a3000400a800f143a28cc51389331462002c2a48a030d7e22ac47888f711de2ef46998b91145a1bdc15180510f0e05bc9a88af9184a186c4d7400f800200545138a31145a1bdc56388f1177a1e1c007932680e309d43f2804280a3005415186f7158e23c45de878702de23bc5c886bb175233742db80510fc63c9c13a87ee80a32b1c47b8d3311e222ec35d83091a261d32007cf1d1455002e000800b023e000400a800b01660334069800f017e03a405c8579016e1274038400f8016003c0e98072801f0004005813f0166033406986f7017e02e4073800f10d2236c4898127055a4bc448481f90402216c44c805100fb005479380750085014646880510b8a031c04f855b064211943de40518d16014203ac0151cc901463f2828308ce03042ad4043802a22740f18b590ff1003e000800b0166033406980b9177a0ab2005c0150002003c021800b000250e2021c001002a003c005920f0086002c7a0805d0aee09ec03a404380020964005c001002a002c007ca2114c629b477c8a688017000400a800b12962a5c5138a93248e003c04e8a8f17821d8c2e185c511e223dc4778bf515322ef46998b371722) (ReplayFast.packedGroup 6 0x1f92000c011001602840d980cb000201440e08153066a2b3447b8b370bee103c35a857b01a203f41c58bb90ae5002e0088365001624cc0de8a29145a3c245108763053a070420e88f111ee23bc5de8d33166e2e440c6813d12461f9c07981b7034620a401f400b8022008c022800b03fe23c447b88ef11f62fd45de8d3317221f5c095807d129e299450882b707da01d40c68171061a1b0449181e301e61d2a03ec8f1177a04ac47d87d711de2e4447b8b371a66300c1b286170e461ad40e083ed053e045c19384eb0062248c09e80f3036e3fc403e400b808a004401180810ec62b340e3800b1c3902060228011004623c4001808114a6020c742408191e22ef409588fb0fae23bc5c888f7166e300c12d83650c2e1ad40e083ed053e045c19384eb0062248c09e81b700fb092c7a640458022008c54e807d03d633c4005c00b010606c4022407d802229a44ab800b0cc2008c4788bbd180604f4040829f022e00942e1816513f500c61f68075035e1c8c35a80190062171c1868634806300642e3808f0eae0c7c0d281b716dd0046007820b01f60042011c15d0046033407380b9024e034c05a87230062035409482850f560f7c05e854f0b4e158405f403182ba008c08f80e9017200c401ac07d0339008e0ae808d030207d40118947006a2fd4058402382ba02340fa8145025a008a0fac1ab03e90516105802382ba02340c0804703fe23c44778bf5177a300c5c8812b0046059c05882ab0bfa06bc0a24181945209040e08a2c811b081c02e800f040e082c008cf571eb6060466b808d0021082e208800e840f3b8c0ae80fb040e025e04b809e840f081c0de8f09041d081e95a87c50ec623c447b8bf5177a34cc08b820b02561bf410389471dfe29847f8815b0a1625ba103c76311e22ef4103820f9ec6056a07dc9c50bee03ec0d9800081f7003c7ab847d0b4e03ec87c86ad02b6066c1f68f0884172a1c63d8a68840f31ec443420385de0b942068422821310a40844145828a227479087e484032ea406389be804b0bbc4e24023804600941b3893682e304ac0c681710fc907fe4ce8acd142107ee20881ea83f3384c2b041f5814207c60e0805081572ef46578c49015507be2d68a60801b10c400641ed8dea07120efc019113a13a426f880f029e156a0cfcbbd0fae2cb482241658ffe0aec63a412d8aee022c51080cb127e29941f68a3708360edc0ef826b0d22066a04bc577019501f619a8b7500e500c60668003122600c201dc00f027e02e405980cd024e034c08f86f7055a025c484890b1206243442d884d198e34cc5c887d700fa04b406a8129073a00ec8d28165050504b600780cd0172034c05986f7012e049c97881f9055a240c5c8890d0fae242c699807d107204b40ce8f1d00e504b60d78415051a200a084c601033d00c609680cd01ce0c740018ffd082a393c42a88690a2e3eec4c581090076227a00ac015006107a600a83f880030004204401d800200720f3c01507010786000917e800b005400241df802a17820ecc0150455038e00080e283af00544ed41d5802a17220e9c0151341073600a88fe839300544e641c5802a33da0e0c01517fd06ee00a903a837300544d541b7802a237a0dac01511e504b600a812c836700046a94151800205420d7c0151e4d06b60009304835700045b041a9802a3b7a0d1c0150a25066e00a8bc0833300047d241938002454a070c01501c1063600a9040831700544d84187802a332a0c1c00103a905fe0008ffe82fb00049e5417b800242e20bcc01523a505de000926482e700548614171802a2b0a0b5c0150f3d059e000928282c700549b2411f8002047a0afc0012469056e00a8d1682b300049644157802a492a0a9c00123f5053e00a9050828b00548234143802a25c209ec015169904de00a88e0826b00544ac412f802a4152095c01516fd048600a8554823700547c34117802a2b8208ac01517cd043e00a88728207005472440f7802a379207ac015184903ce00a8b5881e300044af40ed802a1e92072c0150f4d037e00080f281b700541d840d98002291a066c0010199034600089fe8197000453640a180022a8204fc0011515024e0008ab6811300541da4071802a0eba036c001081501860008a96809300543c340298002286200fc00114b5005e0c6862e801f000400a8017152e289c0078a8f15262b34478800314a22ef45bf88fb0fae23bc5c88c03013a252c0058549153238f43d28a910bee0124540806d1e4e387c2d386fd00320d8c2e3801f06760acc31a8029067226940f9865d04790126000801517fe2a5c56688ef17221e940cd88f1177a2dfc47b8b371a66252c47982ab0866391c3f382e710fe17a200bc001002a005c007815d013a42e477a876311e223bc5de8b9115de01245508a9d004e000c46b82ab0dee0a8c66e904722fe1e1c2d383d5153600bc00a808905ae0a8466c82450b5628fa024c0150002003c04e80170ec623c445d8bbb11f61f5c4778b9111ee2cdc6998ef52172057432188df012604b43f787f3105201848d48aaf1a2e3bac3d381a5035217dc5b0841b00920fac4e281e11d764c12030c015177a235c155899e804f005438085bf19ed005e0008617001e002c2a4801704b6009c04e8ef50ec623c445d8bbb00c2027c0388ab0813f0054321876311e2)) (q (ReplayFast.packedGroup 6 0x2ef442f813515de1f5c02c807101b6065c7374005800e0064796800b03c200144a7803a800b001c00c81e11e5a002c358876311e223dc47788bb177a2cdc5c88aef17760f946b28005015600e451b92e3064604bc0dc4007800e006603080a10d62024c3b188ef172205da003c001000e002c00c8a8f153229444a5923914c6009c0198b10804f07043b18b1b11e223ec0b985c3033d00660038617001600645518a6f12c6297449380268033002c00c894f14a63a1c01dca65013a00e61ee8763163623c447788fb02e6170c5de8b910fae0f947278ffd00ea268c21e4019800e002c35884690ec623c445d8bbb0032010401281ea8033190c358876311ee2cdc4778b911aca23c445d8bbd00b22eec94480070016292c00c8025245900ce12190c4804f190c358876311e222ec6a781c50b661ac43b188f11176190c5de805911de0714024914307ce2b2c23287e30a9a07a2003c00b012e002c01d8b1127d623c445d8bbd1776009c0198039000223dc59b81db0082001c02e403b8016022a01cca5d02a22c6a019d1f1251d009e54191012731006e0bd857702f9002e0198b11001601843b188ef172223dc59b8093014206cc60d883d01d9002e0198b110ec623bc577801b22f6006c0198b110ec623c445d8bbb11de2bbc5c8885f177a002c08180270072001451f939907ba16144ec40278002038439081030bee2c4468a82cb0abe1184013840d262e0b8c6a680e3041a044200dc03316221d8c47888bb00362a8c54c803f1561006e005801b00662c443b188f111762eec47d87d711de2e445de803907ba00ec58d4039962223c445d8bbb11de2e4447b8b3714a6281c52892891aca2bf400c401b8596006c2b04033801600cc050809300c2190c358801f01e2185c3b188f111ee23bc59b8b9115de109c0db804501b20c8c4ee89e1025e043c1198038808b000403086b10ec623dc59b864311de2e440db801f084e23ec3eb8d15008a096c97983d502a601b403a81c1087a0aa459140458002084c104911308d500fe15186f70b4e026a002c1090082218451e8675064610944f080050352130a019c1e100660274001825b0ec623c447788bb177a217c5dd803f15462a64321805907ba2f442d385b90b6e157c230866d04c20ca40e481cf0b0e022201fc8fb0fae23bc5c888f1177a0f745e8803ba08a105421e843f0b7216dc84a87e5026d00ce00581e1013a0b2c2af84610ec623c447788fb11762e443eb803315462a6449391428067185c1ee8e4f00ea3ff420a843d0a2e0b7c30140279c5e35548f4401b85de39d48ca833a8017002c019801b16224fac47888bb177623bc57788f7166e2ef401d803f154629245468a991436072c3218323004e32bc57e8bb316521f9428a8420807f2c449f588f111762eec4778aef172223dc59b803f151e283c5e78a3c807f2ef41f2803f150628fc41a8027195e312419181bb0bf626fa01fcbbd07ca02ac5068bcf147500ee58893eb11e222ec5dd88ef172223dc59b8a53146a29745038a4f14a22bf407b81b5133e170401ac3f1033500ce050801f0126018404f80d902b21ac43b188f111de2e4457780e5189215f4002401b83c2006c00086c31c5a1ac455183dd150627dc30c8f90803700041ee800b1e5a1d8c58d88f111de23ec0b985a711762ef45c887d71776411421e843f212a13ac3f28137028d003e19b8bfa8017002c04f800f006215f4068400f801e013a005c01b162200c400593788063000401981fc8037078400086c300f2002a007c001071a0cb471c875f1f5a36542158101030a02ec0ba806c801700041ee8763033623c42d38bbd0ac2157c822846f1b2a38ba001c3410003002c09f800b0172039c066800301aa04a415b8cc718d603ac5b480008007002c00780010062006c0778003051e0672018c0010f120642007c00b01a602e407380cd00021a3400780d5025200ec18d87ab056e19844268cc7014a21a44338bbd1722045c14f812b035e045409786fd02da26fa007c00b0076006c0778003001e0672001c00b01a602e406680031abd006e0088000801f0a3c000400b8016003c000801b078d008e0d7820080231934085400b801e46ec000c001019a039c05c812701a602d409f811f0e46002c06a812906360a143d583b7089a03941ef899b0a9e0894039819d16ae169c0f980bf016e0ccc0fc400b800204fc06980b50e46047c00589131ffa00d2005c0b9019a000c01a40018002003c3308011012628cc5518ab112c6292435a8acd07da0c6c47888f711de23ec343819b11d2023c5de8d33166e2bbc3eb812b022e1b5437e800b0fce1f946e08821113a081411789ad1fe1004601f8011000207d40c0800f0cc2008c30b8031129e299451f92df063614c43d5857b109a331c06080a518d602bc433403187da1c8c35a8acd053a0704018815b033623c447b841b083a170c2e28bbd180634cc59b89370fce1f9446c81171042230434a8ff104363d3201fc011000207d40c08a9d12ae29a41cf8a42802300442a4800103ea060400780230c2e00c44a78a3f1ef61eaa018c3ed0d6a2b3414e81c1033623c447b88ef11f6106c5de8b3717221f5c49b80310dfa045a008c0010302003c2088046800300045518ab11466024c56688f11556000c52e8969001d002e153863f02d2) (ReplayFast.packedGroup 6 0x945518ca3143500963b188ef172201fa011c76311de2e4452483f1003f09d4011401d801219840478ab080370af449f8a69146e282453283f10dfa01746514017800e185c08385b30b6e16e43c1893f14d228240e387630dfe0c3447d87cb0fae206400b4015807a0022009c0b705de037c00982cf05ca030408480b105e2032c97f811d021a0a5c2b9868908a6033a009c2ef016e020419d83e90c7618dc0a484ef0a320304084806b0026048c058829301ba0b52004c0070c2e0054004801d0036064402687630b6623c447b893f14d2298c5048bbd1a662be46ce850d0235006e13d801a803b006c00380050dea057c81b80848037006c0048015000e185c04e801d004a01343b185b3003e23c447b893f14d2298c5328bbd1a662cdc57c8da70235009600480150036007412d801f013a071200fc09d0b6616dc2dc893f14d228dc53182791396299447888f711de26a445d8bbd1a662cdc57780591b4e1f94070841709610076786801b02fe00140af86f5013a106c3b188ef1722059c07285f70e4205841dd401b8112001a004c007000a0bbc07f8005000e002404e81c5000e00940bf809d01be0bbc00280b70b4e02041f4863b0c6e070c2778519018201ac00982930796476c3b188ef1722006c3e98aaa803701940578332801302dc37a815f04060a6c05a800905f500560038005016e02f4081808b0ac2158c41285a70bba02d406d80cb02023ed4026815f01ae03440d3906308de1bb43778125067d001e00a8095003a006c03380150072006c00f80150dea057c003865502ba09ec0c8845f0e4201bc37640318146044200dc005002a02dc6548015003600c401cc27b009900c600e8005002a04648a5401b800a00545e5801a803b00c400e807d002a00140c8876311e22ef405e85610232011a018c0830009007e773801480371bd4061815e802b005400d815d007200c400f801503ba15dc04b40318ec623bc5c8929b0836039444385771dfd007e01e801a802b005400dc01b000a02dc05e801f006215842b1809f0b4e13f437a815f000e01549f580c1019623bc7da815d17220bec62180098cba0f42000c0090001000e001843880b7016c00041278856000200ec01d000102460488000824b0bb4000403d807a0002090cd95000104666ff8000822f2b0400041119d3e0002086cad70001042e96980008213438c000410384ae0002080cb4f000103f668e800080bf017c00040fb83ee0002067c0cf000103e67f6800081ef345400040f382960002078c1e5000103b6086800081c719e400040e18006098206ec2c90001036e89a800081af097c00040d186fe0002065ce0f000103268c68000818341fc00040bd81ba000205cc361000102de1978000816b0fdc00040b184320002057c20d000102ae1c68000814b0e3c00040a38732000204fc00101ba0014197801f0ac2169c0eb409b80020374562811908fe4d7201cc039000102660df818f0312048204bca090d722992047c0030ec623c44388bbd112e2fd40838005075614f42d981a121ce3af415e813d0ffe049427484df0ab6053c05180c8811b1d8c4788bbd027a23bc5c8827521ce3af415e853d0b66225c0d08871000a0eac20e92df10c2077a045c00105964242044c005001b00041c7832f01323b0407e800d22e1020e00080dd2122158c18b833708de01ac707820d0672097a040c2ef067901f60008005065e007a03ac001041208fa031c07d12ad014e35a915e807715ec0be401f80c60002002c03b0126007c00280530c9a1b1403a80d902b20c8c24a8f1f0d4e1c84112818680a700ec0288061158e23bc5778b910126007c002804f00ea036429a89e10e42014a03fc275040101f65c7909880cf16cc0f7405594860a8c51e403b8002001401d8095021900ee01d8aab007638bc03a8f2d000a2b7c5b485f701d605ac8e689150332331c5fa8e9d0ec6295c35d8a508077000403380050caa01d424a805500761d8c0a586ad01f10156002849500ce195403a805502ba076c01581910ec623c44778bbd17222bbc0bc8c39032500ae13d802a80cf0004002865500ea019a03cc001071a035a03ac00500e30004196919f0ebd01360c881c4807700ec54c8ab1009a29ba01dc8ef15de2e444788bbd000a01c461c803a80e3292c78c90e680db1b34062405d8fca3192026c5b30545011e2d381cc80671d8c5df815680171044019800a802b1c3c0004007809a2a1a002c0050142024c0a981f0800b00140038aa312c6297455886b5120e017452440078002001400a8007129e294c51f8a9d1536239c0ff843b094a3a12003c001002a3cb400286610382295c4ab80071a221ae40e38a15094a154a00ac005008e0004002866100da45240e08a5712ae01fc0038d11007a0052036c027000901760138aaa808f009c54d403f8d5a00fa013c64f004d01160008d15001601a405640418f72285201fc2a5000100ee49b881b148500e612880268017000423e8f5700163d6a019c0011eae14041de40279a36000200cc00108fa3d5c7ad800f00172c2c2d381ec800f07043b18b1b11e223ec0038bbd0fae411484a84eb0ffd001e20a8172800b001c7968005151e2a640e08a92800b001c00c8f2d001600145518a6f14ba292432186b107ba0c8c0f3876311e223bc47d81731176))) (q (q (ReplayFast.packedGroup 5 0x1e0008072800b00040734003819a0006001800701da00049c7801500070014000801b0006001c00686b503f50016001803f0001000e04e8001800e0004076800301260284028800503560702002c003009e009c00040038002001c0768003000205740228012800700143b188fb0fae23bc5c8800302ce18042ff800b0012031c00b81af001e07040468448801f4b7c86e8cd88017000400180450015000e002876311de2bbc5c880030a9200242a480070af6003405489ea8013001c0f54003800629a4532844903810016000802715561d8c000802711de2e440b185f70002015c002400380320006000804f002a000403080a100a22b1c47b8b37000a024c0e08c17081e06ac112804f016e09c41c540018006001c0798001001238bc001800701be1d8c0e2803311e223bc2d385b90b5a22ec5c8806307de003c2b0855f01ee3caca1b84a90189003e0ae801f150d00060048003000a001c08580fd00e22da400786570182000200bc5b90069005608c80048013001408c8003800600247178d55152200cc0eb93eb02de23c447b88ef11762ef46998b911776016495387e51556062c20f841d00862a92009c0072791002600381ad0076000c0098007035a001405b857d02f603dc056800900d202d414d810525fe0f2c09380e32455004e00381ad0076037c00381ad000a15f40bd82cb05de158431d83e921d500360038e848013001c7d6805a8007000c003803b0359000e0068015000a00240bf800315262a3c1168a98800700140068009038a169c3b188f1177a01240b788bb1776152412d80130b6e000a009cbbd00920f542d3800504b602dc017801316120a843208f2f0de602441898064802b355454881c50ec6169c47880370abd004e5de804902de22ec3358059254e03843e5854703a2043a001c7f10005003600686f7151e38bc002800902fe08b4786400d953a2a4c7868957010d002605b80ab00ea34f4138865b024e0e140908632800f001405b800700a200340c180090d8200c4014400d800e00343b188ef172203640288093035603d40e085f715be0282006c007000a024c0528051016e3b0420781c11dce0282004c00d0139001e00280b7001232a40048007001b00f400d4007800a001c004800d002a026c0e287630b4e23c45de804907aa004c2d98a670c9e03f2009c0b705de004c040833b01be18ec27a8149021201ac09180b1017100560048095002a005c00dc0530081005e002800700121bd40068013020e026c00a801703361d8c47b8833003614f44788897034223ec3eb8871057a185c00e86fd00460fc43f387cb0fbe2064010809927d2) (ReplayFast.packedGroup 3 0x3432a80132156005a009c00b0002000c004800f033a0f7400880d5027e003412d8049219646dc846890912061cac3948195198e2e4442e87e900ee204c415802c801f000c000800b027e003c006801500260354855807b01d1005e03680e88027002c123822300250056000819d001e02cc09f800d002a03540aa80030012001486591b7211a04e409d813303a5005603c800a8027002c00081410191003e00580790055003600480030016000437a86f701e202ca005c00100e60004001800d0016193c00780fd0225003e006864f0da6045c23880f90ebd002e000800b001b000408f400b804e01ca004c00101a5)) (q (ReplayFast.packedGroup 2 0xc3443281d9028621ac43488670516331c5de885f1722453c641902913b2045409780eb044a04c4053855701f6053405f844501f2017c05d40118096002a007c00f0232002a007c0090002000c0ce813f01660034077841507ba0752006c00b001e003405b803101d9003600180010016003c00880d5027e) (ReplayFast.packedGroup 1 0xe002c08c800900060014000819d001e0034077813f002203540aa842507ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1030 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h28 h32 h44 h53 h58 h59 h64 h96 h100 h105 h107 h120 h122 h123 h125 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3418,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z863,(R Z4031 u127 127),Z863,Z863⟩,Z1525,Z2398⟩,⟨⟨(R u71 Z309 71),Z3651,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z999,Z4140,Z999,Z999⟩,Z1744,Z2586⟩,⟨⟨(R u107 Z516 107),Z3872,(R u107 Z516 107),(R u107 Z516 107)⟩,Z1163,(R u70 Z1951 70),Z2770⟩,⟨⟨(R u70 Z677 70),Z3952,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1362,Z2276,Z3158⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3491,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z896,Z4052,Z896,Z896⟩,Z1545,(R u44 Z2442 44)⟩,⟨⟨(R u1 Z370 1),Z3733,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1045,Z4156,Z1045,Z1045⟩,(R u100 Z1828 100),Z2627⟩,⟨⟨Z564,Z3897,Z564,Z564⟩,(R u57 Z1226 57),(R u71 Z1997 71),Z2806⟩,⟨⟨(R u71 Z720 71),Z3974,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1422 u96 96),(R Z2326 u125 125),Z3225⟩⟩,⟨⟨⟨Z141,Z3534,Z141,Z141⟩,⟨Z928,(R Z4072 u53 53),Z928,Z928⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2488⟩,⟨⟨Z431,Z3782,Z431,Z431⟩,(R u70 Z1086 70),Z1880,Z2665⟩,⟨⟨Z609,Z3918,Z609,Z609⟩,Z1269,(R u57 Z2074 57),Z2863⟩,⟨⟨Z772,Z3994,Z772,Z772⟩,Z1462,Z2345,Z3321⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3593,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z958,Z4115,Z958,Z958⟩,Z1693,Z2541⟩,⟨⟨Z468,Z3830,Z468,Z468⟩,(R u7 Z1122 7),(R u6 Z1918 6),Z2736⟩,⟨⟨(R u6 Z641 6),Z3936,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1320 u122 122),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3052⟩,⟨⟨(R u65 Z824 65),Z4012,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1487,Z2368,Z3359⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3427,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z873,Z4037,Z873,Z873⟩,(R Z1530 u96 96),Z2410⟩,⟨⟨(R u71 Z313 71),Z3672,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1003,Z4144,Z1003,Z1003⟩,(R (R Z1771 u36 36) u43 43),(R Z2592 u122 122)⟩,⟨⟨Z528,Z3876,Z528,Z528⟩,Z1176,(R u7 Z1965 7),Z2784⟩,⟨⟨(R u7 Z688 7),Z3962,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1373 u123 123),Z2289,(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3501,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z902,Z4057,Z902,Z902⟩,Z1550,(R Z2459 u64 64)⟩,⟨⟨(R u1 Z383 1),Z3742,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1057,(R Z4160 u53 53),Z1057,Z1057⟩,(R u100 Z1837 100),(R Z2645 u123 123)⟩,⟨⟨(R Z576 u108 108),Z3902,(R Z576 u108 108),(R Z576 u108 108)⟩,(R u57 Z1234 57),(R u71 Z2003 71),Z2814⟩,⟨⟨(R u71 Z727 71),(R Z3978 u127 127),(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1427 u96 96),Z2330,(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3563,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z935,(R Z4076 u127 127),Z935,Z935⟩,(R u1 Z1647 1),(R u57 Z2502 57)⟩,⟨⟨Z442,Z3787,Z442,Z442⟩,(R u70 Z1095 70),Z1886,(R u100 Z2681 100)⟩,⟨⟨Z616,Z3924,Z616,Z616⟩,(R (R Z1291 u28 28) u58 58),Z2117,(R Z2883 u64 64)⟩,⟨⟨(R Z790 u96 96),Z4000,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1471,Z2354,Z3325⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3615,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z975 u28 28),(R Z4119 u120 120),(R Z975 u28 28),(R Z975 u28 28)⟩,(R Z1715 u36 36),(R Z2562 u58 58)⟩,⟨⟨Z473,Z3837,Z473,Z473⟩,(R u7 Z1129 7),(R u6 Z1924 6),Z2745⟩,⟨⟨(R u6 Z648 6),Z3940,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1343 u28 28),(R u107 Z2214 107),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u65 Z832 65),Z4016,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 Z1492 32),Z2374,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3445,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z880,Z4042,Z880,Z880⟩,(R u32 Z1535 32),(R u107 Z2419 107)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3696,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1031,(R Z4148 u53 53),Z1031,Z1031⟩,(R u107 (R u100 Z1777 100) 107),Z2601⟩,⟨⟨(R u44 Z534 44),Z3881,(R u44 Z534 44),(R u44 Z534 44)⟩,Z1190,(R u7 Z1974 7),Z2788⟩,⟨⟨(R u7 Z697 7),Z3966,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1405,Z2301,Z3199⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3510,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z911,Z4061,Z911,Z911⟩,Z1572,Z2470⟩,⟨⟨(R u65 Z399 65),Z3757,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1067 6),(R (R Z4164 u120 120) u127 127),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R (R u100 Z1849 100) u108 108),Z2649⟩,⟨⟨Z580,Z3906,Z580,Z580⟩,(R u121 Z1251 121),Z2019,(R Z2829 u53 53)⟩,⟨⟨Z739,Z3982,Z739,Z739⟩,Z1451,Z2334,Z3302⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3570,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z945,Z4083,Z945,Z945⟩,Z1661,(R u121 Z2522 121)⟩,⟨⟨Z451,Z3816,Z451,Z451⟩,(R u70 Z1102 70),Z1895,Z2688⟩,⟨⟨Z625,Z3928,Z625,Z625⟩,(R (R Z1295 u28 28) u58 58),Z2126,(R u57 Z2924 57)⟩,⟨⟨(R u1 Z800 1),Z4004,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1479 u125 125),Z2359,Z3333⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3620,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z981,Z4132,Z981,Z981⟩,(R u100 Z1722 100),Z2568⟩,⟨⟨Z486,Z3859,Z486,Z486⟩,(R u71 Z1144 71),(R u70 Z1938 70),(R Z2751 u125 125)⟩,⟨⟨(R u70 Z661 70),Z3944,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1347 u28 28) u59 59),(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z840,Z4023,Z840,Z840⟩,(R u32 Z1497 32),Z2379,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3472,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z889,Z4046,Z889,Z889⟩,(R u32 Z1540 32),(R u44 Z2436 44)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3710,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1037,(R Z4152 u127 127),Z1037,Z1037⟩,Z1784,(R Z2618 u59 59)⟩,⟨⟨(R Z548 u28 28),Z3885,(R Z548 u28 28),(R Z548 u28 28)⟩,Z1216,(R u71 Z1988 71),(R Z2801 u120 120)⟩,⟨⟨(R u7 Z704 7),(R Z3970 u53 53),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1415,Z2311,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3519,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z921,Z4068,Z921,Z921⟩,(R (R Z1585 u96 96) u127 127),(R Z2483 u108 108)⟩,⟨⟨(R u65 Z411 65),Z3775,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u6 Z1074 6),Z1853,Z2656⟩,⟨⟨Z596,Z3910,Z596,Z596⟩,(R u121 Z1258 121),(R u100 Z2048 100),(R (R Z2854 u120 120) u127 127)⟩,⟨⟨(R u32 Z751 32),Z3986,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1456,Z2339,Z3317⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3577,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z950,Z4087,Z950,Z950⟩,(R u65 Z1679 65),(R u121 Z2529 121)⟩,⟨⟨Z459,Z3826,Z459,Z459⟩,(R u7 Z1113 7),(R u6 Z1909 6),Z2727⟩,⟨⟨(R Z631 u69 69),(R Z3932 u120 120),(R Z631 u69 69),(R Z631 u69 69)⟩,Z1312,Z2135,(R u57 Z2928 57)⟩,⟨⟨(R u1 Z808 1),(R Z4008 u120 120),(R u1 Z808 1),(R u1 Z808 1)⟩,(R u32 Z1483 32),Z2363,Z3341⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3641,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z991,(R Z4136 u120 120),Z991,Z991⟩,(R u100 Z1730 100),Z2577⟩,⟨⟨(R u107 Z504 107),Z3863,(R u107 Z504 107),(R u107 Z504 107)⟩,(R u71 Z1153 71),(R u70 Z1946 70),Z2765⟩,⟨⟨(R u70 Z670 70),Z3948,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1353,(R u44 Z2236 44),(R u57 Z3117 57)⟩,⟨⟨Z854,(R Z4027 u53 53),Z854,Z854⟩,Z1513,Z2385,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3422,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z866,Z4032,Z866,Z866⟩,Z1526,(R Z2404 u43 43)⟩,⟨⟨(R u71 Z310 71),Z3663,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1000,Z4141,Z1000,Z1000⟩,Z1746,(R Z2588 u122 122)⟩,⟨⟨(R u107 Z519 107),Z3873,(R u107 Z519 107),(R u107 Z519 107)⟩,(R u32 Z1168 32),Z1952,Z2771⟩,⟨⟨(R u70 Z679 70),Z3957,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1370 u123 123),Z2278,Z3178⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3495,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z897,Z4054,Z897,Z897⟩,Z1546,Z2444⟩,⟨⟨(R u1 Z373 1),Z3735,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1048,(R Z4157 u127 127),Z1048,Z1048⟩,(R u100 Z1829 100),(R Z2641 u123 123)⟩,⟨⟨Z565,Z3899,Z565,Z565⟩,(R u57 Z1229 57),(R u71 Z1999 71),Z2811⟩,⟨⟨(R u71 Z721 71),Z3975,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1423 u96 96),(R (R Z2327 u105 105) u125 125),Z3231⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3545,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z929,(R Z4073 u120 120),Z929,Z929⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u57 Z2490 57)⟩,⟨⟨Z433,Z3783,Z433,Z433⟩,(R u70 Z1089 70),Z1881,Z2675⟩,⟨⟨Z610,Z3921,Z610,Z610⟩,Z1274,(R u57 Z2081 57),Z2872⟩,⟨⟨Z778,Z3997,Z778,Z778⟩,Z1465,Z2346,Z3322⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3596,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z964,Z4116,Z964,Z964⟩,Z1699,Z2548⟩,⟨⟨Z469,Z3832,Z469,Z469⟩,(R u7 Z1124 7),(R u6 Z1920 6),Z2738⟩,⟨⟨(R u6 Z642 6),(R Z3937 u127 127),(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1321 u122 122),(R (R (R Z2167 u105 105) u108 108) u122 122),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z826 65),(R Z4013 u127 127),(R u65 Z826 65),(R u65 Z826 65)⟩,Z1488,Z2369,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3434,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z875,Z4039,Z875,Z875⟩,(R Z1531 u96 96),Z2412⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3689,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1004,Z4145,Z1004,Z1004⟩,(R u100 Z1773 100),(R Z2593 u122 122)⟩,⟨⟨Z529,Z3877,Z529,Z529⟩,(R u32 Z1178 32),(R u7 Z1967 7),Z2785⟩,⟨⟨(R u7 Z691 7),Z3963,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1374 u123 123),Z2297,(R Z3183 u58 58)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3505,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z903,(R Z4058 u53 53),Z903,Z903⟩,Z1552,Z2464⟩,⟨⟨(R u1 Z385 1),Z3746,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1060 6),(R (R Z4161 u53 53) u127 127),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u100 Z1841 100),(R Z2646 u123 123)⟩,⟨⟨(R Z577 u108 108),Z3903,(R Z577 u108 108),(R Z577 u108 108)⟩,(R u57 Z1235 57),(R u71 Z2004 71),Z2815⟩,⟨⟨(R u71 Z729 71),Z3979,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1428,Z2331,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3564,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z937,Z4079,Z937,Z937⟩,(R u1 Z1653 1),(R u57 Z2503 57)⟩,⟨⟨Z443,Z3789,Z443,Z443⟩,(R u70 Z1097 70),Z1889,Z2682⟩,⟨⟨Z618,Z3925,Z618,Z618⟩,(R (R Z1292 u28 28) u58 58),(R u44 Z2121 44),(R Z2884 u64 64)⟩,⟨⟨Z792,Z4001,Z792,Z792⟩,(R Z1476 u125 125),Z2356,Z3327⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3616,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z976 u28 28),Z4120,(R Z976 u28 28),(R Z976 u28 28)⟩,(R Z1716 u36 36),(R Z2563 u58 58)⟩,⟨⟨Z474,Z3841,Z474,Z474⟩,(R u7 Z1130 7),(R u6 Z1925 6),(R Z2747 u125 125)⟩,⟨⟨(R u6 Z650 6),Z3941,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1344 u28 28) u59 59),(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R u65 Z834 65),Z4017,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u32 Z1493 32),Z2376,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3446,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z882,(R Z4043 u53 53),Z882,Z882⟩,(R u32 Z1537 32),(R u107 Z2421 107)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3703,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1032,(R Z4149 u120 120),Z1032,Z1032⟩,(R u100 Z1778 100),Z2607⟩,⟨⟨(R u44 Z540 44),Z3882,(R u44 Z540 44),(R u44 Z540 44)⟩,(R (R Z1213 u96 96) u120 120),(R u7 Z1976 7),Z2796⟩,⟨⟨(R u7 Z700 7),Z3967,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1409,Z2302,Z3200⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3512,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z913,(R Z4062 u127 127),Z913,Z913⟩,(R (R Z1582 u96 96) u127 127),Z2471⟩,⟨⟨(R u65 Z402 65),Z3758,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1069 6),Z4165,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R u100 Z1850 100) u108 108),Z2651⟩,⟨⟨Z583,Z3907,Z583,Z583⟩,(R u121 Z1252 121),Z2025,Z2844⟩,⟨⟨(R u32 Z742 32),Z3983,(R u32 Z742 32),(R u32 Z742 32)⟩,Z1452,Z2335,(R (R (R Z3312 u96 96) u120 120) u127 127)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3572,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z947,Z4084,Z947,Z947⟩,(R u65 Z1670 65),(R u121 Z2523 121)⟩,⟨⟨Z453,Z3817,Z453,Z453⟩,(R u70 Z1103 70),(R Z1900 u69 69),(R u100 Z2689 100)⟩,⟨⟨(R Z627 u69 69),(R Z3929 u53 53),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1296,(R u44 Z2128 44),(R u57 Z2925 57)⟩,⟨⟨(R u1 Z802 1),(R Z4005 u53 53),(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1480 u125 125),Z2360,Z3335⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3623,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z982,Z4133,Z982,Z982⟩,Z1724,Z2570⟩,⟨⟨(R Z496 u43 43),Z3860,(R Z496 u43 43),(R Z496 u43 43)⟩,(R u71 Z1148 71),(R u70 Z1940 70),(R Z2752 u125 125)⟩,⟨⟨(R u70 Z664 70),Z3945,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1348 u59 59),(R (R (R u107 Z2221 107) u108 108) u123 123),(R u57 Z3106 57)⟩,⟨⟨Z845,Z4024,Z845,Z845⟩,Z1499,Z2380,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3473,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z892,(R Z4047 u127 127),Z892,Z892⟩,(R u32 Z1541 32),Z2437⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3712,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1039,(R Z4153 u53 53),Z1039,Z1039⟩,(R u107 Z1786 107),(R Z2619 u59 59)⟩,⟨⟨Z554,Z3886,Z554,Z554⟩,(R u57 Z1220 57),(R u71 Z1991 71),(R Z2802 u120 120)⟩,⟨⟨(R u7 Z706 7),(R Z3971 u120 120),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1416,Z2317,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3521,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z924,Z4069,Z924,Z924⟩,(R u32 Z1589 32),(R Z2484 u108 108)⟩,⟨⟨(R Z417 u105 105),Z3776,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u6 Z1076 6),Z1854,Z2658⟩,⟨⟨Z599,Z3911,Z599,Z599⟩,(R u121 Z1260 121),(R Z2061 u120 120),(R (R Z2856 u120 120) u127 127)⟩,⟨⟨(R u32 Z755 32),Z3987,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1457,Z2340,Z3318⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3579,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z951,Z4088,Z951,Z951⟩,(R u65 Z1682 65),(R u121 Z2531 121)⟩,⟨⟨Z460,Z3827,Z460,Z460⟩,(R u7 Z1116 7),(R u6 Z1912 6),Z2729⟩,⟨⟨Z633,Z3933,Z633,Z633⟩,(R Z1317 u122 122),(R Z2142 u58 58),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u1 Z809 1),Z4009,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1484 32),Z2365,Z3351⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3642,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z992,Z4137,Z992,Z992⟩,(R u100 Z1731 100),Z2579⟩,⟨⟨(R u107 Z507 107),Z3864,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u71 Z1155 71),(R u70 Z1947 70),Z2766⟩,⟨⟨(R u70 Z673 70),Z3949,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1354,(R u44 Z2239 44),(R u57 Z3118 57)⟩,⟨⟨Z856,(R Z4028 u120 120),Z856,Z856⟩,Z1514,Z2390,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3424,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z868,Z4033,Z868,Z868⟩,(R Z1528 u96 96),(R Z2407 u43 43)⟩,⟨⟨(R u71 Z311 71),Z3665,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1001,(R Z4142 u53 53),Z1001,Z1001⟩,Z1758,(R Z2589 u122 122)⟩,⟨⟨Z521,Z3874,Z521,Z521⟩,(R u32 Z1172 32),Z1958,(R Z2776 u53 53)⟩,⟨⟨Z682,Z3958,Z682,Z682⟩,(R Z1371 u123 123),Z2280,(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3498,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z898,Z4055,Z898,Z898⟩,Z1547,(R u44 Z2448 44)⟩,⟨⟨(R u1 Z376 1),Z3737,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1051 u69 69),(R (R Z4158 u53 53) u120 120),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u100 Z1831 100),(R Z2642 u123 123)⟩,⟨⟨Z567,Z3900,Z567,Z567⟩,(R u57 Z1231 57),(R u71 Z2000 71),Z2812⟩,⟨⟨(R u71 Z723 71),Z3976,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1424 u96 96),(R (R Z2328 u105 105) u125 125),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3548,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z931,Z4074,Z931,Z931⟩,Z1640,(R u57 Z2496 57)⟩,⟨⟨Z437,Z3784,Z437,Z437⟩,(R u70 Z1091 70),Z1883,(R u100 Z2676 100)⟩,⟨⟨Z612,Z3922,Z612,Z612⟩,Z1275,(R u57 Z2083 57),(R Z2880 u64 64)⟩,⟨⟨(R Z786 u96 96),Z3998,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1466,Z2348,Z3323⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3613,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z972 u28 28),Z4117,(R Z972 u28 28),(R Z972 u28 28)⟩,Z1701,Z2551⟩,⟨⟨Z471,Z3833,Z471,Z471⟩,(R u7 Z1126 7),(R u6 Z1921 6),Z2739⟩,⟨⟨(R u6 Z644 6),(R Z3938 u127 127),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1322,(R (R Z2168 u105 105) u122 122),Z3096⟩,⟨⟨(R u65 Z828 65),(R Z4014 u127 127),(R u65 Z828 65),(R u65 Z828 65)⟩,Z1490,Z2371,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3441,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z876,Z4040,Z876,Z876⟩,(R Z1533 u96 96),(R u107 Z2413 107)⟩,⟨⟨Z315,Z3690,Z315,Z315⟩,⟨(R (R Z1027 u5 5) u53 53),(R Z4146 u127 127),(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u107 (R u100 Z1774 100) 107),Z2594⟩,⟨⟨(R u44 Z531 44),Z3879,(R u44 Z531 44),(R u44 Z531 44)⟩,(R u32 Z1181 32),(R u7 Z1968 7),Z2786⟩,⟨⟨(R u7 Z694 7),Z3964,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1403,Z2299,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3508,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z905,(R Z4059 u120 120),Z905,Z905⟩,Z1553,Z2465⟩,⟨⟨(R u1 Z386 1),Z3754,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1063 6),(R Z4162 u120 120),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R u100 Z1846 100) u108 108),Z2647⟩,⟨⟨(R Z578 u108 108),Z3904,(R Z578 u108 108),(R Z578 u108 108)⟩,(R u121 Z1246 121),Z2005,Z2823⟩,⟨⟨(R u71 Z730 71),Z3980,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1449,Z2332,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3566,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z939,Z4081,Z939,Z939⟩,(R u1 Z1655 1),(R u121 Z2516 121)⟩,⟨⟨Z448,Z3792,Z448,Z448⟩,(R u70 Z1099 70),Z1890,(R u100 Z2683 100)⟩,⟨⟨Z619,Z3926,Z619,Z619⟩,(R (R Z1293 u28 28) u58 58),Z2122,(R Z2885 u64 64)⟩,⟨⟨(R u1 Z795 1),Z4002,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1477 u125 125),Z2357,Z3328⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3617,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z977 u28 28),Z4121,(R Z977 u28 28),(R Z977 u28 28)⟩,(R u100 Z1720 100),(R Z2565 u58 58)⟩,⟨⟨Z477,Z3854,Z477,Z477⟩,(R u71 Z1139 71),Z1926,(R Z2748 u125 125)⟩,⟨⟨(R u6 Z651 6),Z3942,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1345 u28 28) u59 59),(R (R u107 (R Z2218 u105 105) 107) u108 108),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R u65 Z835 65),Z4018,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u32 Z1494 32),Z2377,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3469,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z884,(R Z4044 u120 120),Z884,Z884⟩,(R u32 Z1538 32),(R Z2432 u127 127)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3707,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1034,Z4150,Z1034,Z1034⟩,(R u107 (R u100 Z1780 100) 107),(R Z2615 u59 59)⟩,⟨⟨(R u44 Z542 44),Z3883,(R u44 Z542 44),(R u44 Z542 44)⟩,(R (R Z1214 u96 96) u120 120),(R u7 Z1977 7),Z2797⟩,⟨⟨(R u7 Z701 7),Z3968,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1410,Z2304,Z3204⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3515,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z916,Z4063,Z916,Z916⟩,(R (R Z1583 u96 96) u127 127),Z2475⟩,⟨⟨(R u65 Z405 65),Z3762,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1071 6),(R Z4166 u127 127),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R (R u100 Z1851 100) u108 108),Z2652⟩,⟨⟨Z584,Z3908,Z584,Z584⟩,(R u121 Z1255 121),(R Z2033 u36 36),Z2845⟩,⟨⟨(R u32 Z745 32),Z3984,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1453,Z2336,(R (R (R Z3314 u96 96) u120 120) u127 127)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3574,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z948,(R Z4085 u53 53),Z948,Z948⟩,(R u65 Z1673 65),(R u121 Z2525 121)⟩,⟨⟨Z454,Z3823,Z454,Z454⟩,Z1105,(R Z1901 u69 69),(R u100 Z2693 100)⟩,⟨⟨(R Z628 u69 69),(R Z3930 u53 53),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1307,(R u44 Z2130 44),(R u57 Z2926 57)⟩,⟨⟨(R u1 Z804 1),(R Z4006 u53 53),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1481,Z2361,Z3337⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3633,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z985,Z4134,Z985,Z985⟩,Z1725,Z2571⟩,⟨⟨(R Z500 u43 43),Z3861,(R Z500 u43 43),(R Z500 u43 43)⟩,(R u71 Z1150 71),(R u70 Z1941 70),Z2753⟩,⟨⟨(R u70 Z667 70),Z3946,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1350,(R (R u107 (R Z2222 u105 105) 107) u123 123),(R u57 Z3111 57)⟩,⟨⟨Z847,Z4025,Z847,Z847⟩,Z1500,Z2381,Z3386⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3488,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z894,Z4048,Z894,Z894⟩,(R u32 Z1543 32),Z2439⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3713,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1041,(R Z4154 u120 120),Z1041,Z1041⟩,(R u107 Z1789 107),Z2623⟩,⟨⟨Z556,Z3895,Z556,Z556⟩,(R u57 Z1223 57),(R u71 Z1993 71),(R Z2803 u120 120)⟩,⟨⟨(R u71 Z714 71),(R Z3972 u120 120),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1417,(R (R Z2323 u105 105) u125 125),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3522,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z925,Z4070,Z925,Z925⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R Z2486 u108 108)⟩,⟨⟨Z421,Z3778,Z421,Z421⟩,(R u6 Z1077 6),(R (R Z1875 u5 5) u53 53),Z2660⟩,⟨⟨(R Z601 u5 5),Z3912,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u121 Z1261 121),(R u57 Z2070 57),(R (R Z2857 u120 120) u127 127)⟩,⟨⟨(R u32 Z758 32),Z3988,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1459,Z2341,Z3319⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3589,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z952,(R Z4089 u127 127),Z952,Z952⟩,(R u65 Z1685 65),(R u121 Z2532 121)⟩,⟨⟨Z463,Z3828,Z463,Z463⟩,(R u7 Z1118 7),(R u6 Z1914 6),Z2730⟩,⟨⟨(R u6 Z635 6),Z3934,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1318 u122 122),Z2161,(R u121 Z2943 121)⟩,⟨⟨(R u1 Z811 1),Z4010,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1485 32),Z2366,Z3352⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3644,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z994,Z4138,Z994,Z994⟩,(R u100 Z1733 100),Z2580⟩,⟨⟨(R u107 Z510 107),Z3866,(R u107 Z510 107),(R u107 Z510 107)⟩,(R u71 Z1156 71),(R u70 Z1949 70),Z2767⟩,⟨⟨(R u70 Z674 70),Z3950,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1356,(R u44 Z2242 44),(R u57 Z3124 57)⟩,⟨⟨Z858,Z4029,Z858,Z858⟩,Z1516,Z2392,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3425,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z872,Z4034,Z872,Z872⟩,(R Z1529 u96 96),(R u107 Z2409 107)⟩,⟨⟨(R u71 Z312 71),Z3670,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1002,(R Z4143 u120 120),Z1002,Z1002⟩,(R (R Z1768 u36 36) u43 43),(R Z2591 u122 122)⟩,⟨⟨Z527,Z3875,Z527,Z527⟩,(R u32 Z1174 32),(R u7 Z1962 7),(R Z2777 u53 53)⟩,⟨⟨Z686,Z3961,Z686,Z686⟩,(R Z1372 u123 123),Z2283,(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3500,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z900,Z4056,Z900,Z900⟩,Z1549,Z2450⟩,⟨⟨(R u1 Z379 1),Z3739,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1053 u69 69),(R Z4159 u53 53),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u100 Z1835 100),(R Z2644 u123 123)⟩,⟨⟨(R Z575 u108 108),Z3901,(R Z575 u108 108),(R Z575 u108 108)⟩,(R u57 Z1232 57),(R u71 Z2002 71),Z2813⟩,⟨⟨(R u71 Z726 71),(R Z3977 u127 127),(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1426 u96 96),Z2329,(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨Z188,Z3550,Z188,Z188⟩,⟨Z933,Z4075,Z933,Z933⟩,(R u1 Z1644 1),(R u57 Z2497 57)⟩,⟨⟨Z440,Z3786,Z440,Z440⟩,(R u70 Z1093 70),Z1884,Z2677⟩,⟨⟨Z613,Z3923,Z613,Z613⟩,Z1277,(R Z2086 u43 43),(R Z2881 u64 64)⟩,⟨⟨(R Z789 u96 96),Z3999,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1468,Z2351,Z3324⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3614,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z973 u28 28),(R Z4118 u53 53),(R Z973 u28 28),(R Z973 u28 28)⟩,Z1710,Z2560⟩,⟨⟨Z472,Z3835,Z472,Z472⟩,(R u7 Z1127 7),(R u6 Z1923 6),Z2742⟩,⟨⟨(R u6 Z647 6),Z3939,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1339,(R (R Z2169 u108 108) u122 122),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R u65 Z830 65),Z4015,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1491,Z2372,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3443,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z878,Z4041,Z878,Z878⟩,Z1534,(R u107 Z2415 107)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3691,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R (R Z1030 u5 5) u53 53),Z4147,(R (R Z1030 u5 5) u53 53),(R (R Z1030 u5 5) u53 53)⟩,(R u100 Z1775 100),Z2598⟩,⟨⟨Z532,Z3880,Z532,Z532⟩,Z1186,(R u7 Z1971 7),Z2787⟩,⟨⟨(R u7 Z695 7),Z3965,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1404,Z2300,Z3198⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3509,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z907,Z4060,Z907,Z907⟩,Z1571,Z2469⟩,⟨⟨(R u65 Z396 65),Z3756,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1065 6),(R Z4163 u120 120),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R (R u100 Z1847 100) u108 108),Z2648⟩,⟨⟨(R Z579 u108 108),Z3905,(R Z579 u108 108),(R Z579 u108 108)⟩,(R u121 Z1249 121),Z2011,Z2824⟩,⟨⟨(R u71 Z732 71),Z3981,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1450,Z2333,(R Z3237 u59 59)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3568,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z942,Z4082,Z942,Z942⟩,(R u1 Z1659 1),(R u121 Z2519 121)⟩,⟨⟨Z450,Z3811,Z450,Z450⟩,(R u70 Z1100 70),Z1892,(R u100 Z2687 100)⟩,⟨⟨Z622,Z3927,Z622,Z622⟩,(R Z1294 u58 58),Z2124,(R u57 Z2923 57)⟩,⟨⟨(R u1 Z798 1),Z4003,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1478 u125 125),Z2358,Z3331⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3619,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z980,(R Z4122 u127 127),Z980,Z980⟩,(R u100 Z1721 100),(R Z2567 u58 58)⟩,⟨⟨Z480,Z3858,Z480,Z480⟩,(R u71 Z1142 71),(R u70 Z1935 70),(R Z2750 u125 125)⟩,⟨⟨(R u6 Z653 6),Z3943,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1346 u28 28) u59 59),(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R u65 Z837 65),Z4021,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u32 Z1496 32),Z2378,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3470,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z886,Z4045,Z886,Z886⟩,(R u32 Z1539 32),Z2435⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3708,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1035,Z4151,Z1035,Z1035⟩,(R u107 Z1783 107),(R Z2616 u59 59)⟩,⟨⟨(R u44 Z545 44),Z3884,(R u44 Z545 44),(R u44 Z545 44)⟩,(R (R Z1215 u96 96) u120 120),(R u7 Z1978 7),(R Z2800 u120 120)⟩,⟨⟨(R u7 Z703 7),(R Z3969 u53 53),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1411,Z2306,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3517,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z919,Z4066,Z919,Z919⟩,(R (R Z1584 u96 96) u127 127),(R Z2482 u108 108)⟩,⟨⟨(R u65 Z408 65),Z3763,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1073 6),(R Z4167 u127 127),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1852,Z2654⟩,⟨⟨Z590,Z3909,Z590,Z590⟩,(R u121 Z1257 121),(R u100 Z2042 100),(R (R Z2853 u120 120) u127 127)⟩,⟨⟨(R u32 Z749 32),Z3985,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1454,Z2337,(R (R (R Z3315 u96 96) u120 120) u127 127)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3575,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z949,(R Z4086 u120 120),Z949,Z949⟩,(R u65 Z1676 65),(R u121 Z2528 121)⟩,⟨⟨Z457,Z3825,Z457,Z457⟩,Z1110,Z1905,(R Z2695 u120 120)⟩,⟨⟨(R Z630 u69 69),(R Z3931 u120 120),(R Z630 u69 69),(R Z630 u69 69)⟩,Z1309,(R u44 Z2132 44),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z806 1),(R Z4007 u120 120),(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1482 32),Z2362,Z3339⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3635,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z986,(R Z4135 u53 53),Z986,Z986⟩,Z1727,Z2574⟩,⟨⟨Z503,Z3862,Z503,Z503⟩,(R u71 Z1152 71),(R u70 Z1944 70),Z2764⟩,⟨⟨(R u70 Z668 70),Z3947,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1351,(R u44 Z2235 44),(R u57 Z3112 57)⟩,⟨⟨Z849,Z4026,Z849,Z849⟩,Z1512,Z2382,Z3388⟩⟩⟩,⟨⟨⟨⟨Z35,Z3489,Z35,Z35⟩,⟨Z895,Z4049,Z895,Z895⟩,(R u32 Z1544 32),(R u44 Z2440 44)⟩,⟨⟨Z368,Z3725,Z368,Z368⟩,⟨Z1043,Z4155,Z1043,Z1043⟩,(R u100 Z1826 100),Z2624⟩,⟨⟨Z561,Z3896,Z561,Z561⟩,(R u57 Z1225 57),(R u71 Z1994 71),(R Z2805 u120 120)⟩,⟨⟨(R u71 Z717 71),Z3973,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1421,(R (R Z2325 u105 105) u125 125),(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3524,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z926,Z4071,Z926,Z926⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R Z2487 u108 108)⟩,⟨⟨Z424,Z3780,Z424,Z424⟩,Z1079,Z1879,Z2662⟩,⟨⟨(R Z602 u5 5),Z3917,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1263,(R u57 Z2072 57),Z2862⟩,⟨⟨Z761,Z3993,Z761,Z761⟩,Z1460,Z2343,Z3320⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3591,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z955,Z4114,Z955,Z955⟩,(R Z1687 u105 105),Z2537⟩,⟨⟨Z466,Z3829,Z466,Z466⟩,(R u7 Z1120 7),(R u6 Z1915 6),Z2733⟩,⟨⟨(R u6 Z638 6),Z3935,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1319 u122 122),(R (R (R Z2164 u105 105) u108 108) u122 122),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u65 Z821 65),Z4011,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1486,Z2367,Z3353⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3645,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z998,(R Z4139 u127 127),Z998,Z998⟩,Z1736,Z2583⟩,⟨⟨(R u107 Z513 107),Z3868,(R u107 Z513 107),(R u107 Z513 107)⟩,Z1158,(R u70 Z1950 70),Z2768⟩,⟨⟨(R u70 Z676 70),Z3951,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1360,(R u44 (R (R Z2248 u36 36) u43 43) 44),(R Z3129 u53 53)⟩,⟨⟨Z860,Z4030,Z860,Z860⟩,Z1517,Z2396,Z3415⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
