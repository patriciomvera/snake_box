import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 131407411994831) (lf 155653) (lf 155653)) (node (lf 125905692598437) (lf 3490133) (lf 125905692598437) (lf 125905692598437)) (node (lf 68723570860061) (lf 125359358771296) (lf 68723570860061) (lf 68723570860061)) (lf 122060556427418)) (node (node (lf 1302673) (lf 16712007864) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034107016) (lf 3219847) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 17248428193) (lf 17114587343)) (node (node (lf 12282159251) (lf 3195139) (lf 12282159251) (lf 12282159251)) (node (lf 62125695672361) (lf 589831) (lf 62125695672361) (lf 62125695672361)) (lf 1486230763086635074) (lf 1062975421309026468)) (node (node (lf 6375596059) (lf 3457321) (lf 6375596059) (lf 6375596059)) (node (lf 101717107957911) (lf 139649252048936) (lf 101717107957911) (lf 101717107957911)) (lf 62128917192781) (lf 130307900137643))) (node (node (node (lf 1597587) (lf 62129856913489) (lf 1597587) (lf 1597587)) (node (lf 56628540203047) (lf 3318163) (lf 56628540203047) (lf 56628540203047)) (node (lf 16980091061) (lf 138553901154406) (lf 16980091061) (lf 16980091061)) (lf 68725987057693)) (node (node (lf 1319057) (lf 141304224522429) (lf 1319057) (lf 1319057)) (node (lf 1053937981860438178) (lf 1105925) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 97322144410151951708749891) (lf 141302345490593)) (node (node (lf 50029725442067) (lf 3227913) (lf 50029725442067) (lf 50029725442067)) (node (lf 3691421747) (lf 16644104312) (lf 3691421747) (lf 3691421747)) (lf 1679437) (lf 131407143297191)) (node (node (lf 1297054836638056464) (lf 3506485) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 1405189058262892584) (lf 116560447045686) (lf 1405189058262892584) (lf 1405189058262892584)) (lf 6107586579) (lf 68726792429645))) (node (node (node (lf 581639) (lf 132507191877809) (lf 581639) (lf 581639)) (node (lf 8486322021408760414342) (lf 3539301) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 12819325111) (lf 123709890928797)) (node (node (lf 10403111059) (lf 141304358887647) (lf 10403111059) (lf 10403111059)) (node (lf 12684992683) (lf 14227767301) (lf 12684992683) (lf 12684992683)) (lf 97926681115943859833552900) (lf 13060754226330580041762)) (node (node (lf 837756402579759250) (lf 3178773) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12550824099) (lf 14228267092) (lf 12550824099) (lf 12550824099)) (lf 14832771277) (lf 57731273269289)) (node (node (lf 3422871587) (lf 3195197) (lf 3422871587) (lf 3422871587)) (node (lf 16711622837) (lf 15704997946) (lf 16711622837) (lf 16711622837)) (lf 14295793812) (lf 132507057823917))) (node (node (node (lf 1417361) (lf 1007715) (lf 1417361) (lf 1417361)) (node (lf 89464347826477860678565896) (lf 3457393) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 9371806279240076607646) (lf 69825364451359)) (node (node (lf 12147990677) (lf 141304358904033) (lf 12147990677) (lf 12147990677)) (node (lf 4228243495) (lf 16912449541) (lf 4228243495) (lf 4228243495)) (lf 127007486173379) (lf 59930162274341)) (node (node (lf 10537361557) (lf 3359011) (lf 10537361557) (lf 10537361557)) (node (lf 846777897163571364) (lf 16912621692) (lf 846777897163571364) (lf 846777897163571364)) (lf 14027448523) (lf 136904835915945)) (node (node (lf 55528088969251) (lf 3342663) (lf 55528088969251) (lf 55528088969251)) (node (lf 103916399648923) (lf 123159530176596) (lf 103916399648923) (lf 103916399648923)) (lf 189124053827656) (lf 69826572574767)))) (node (node (node (node (lf 548871) (lf 140203773452495) (lf 548871) (lf 548871)) (node (lf 8412490009117514285188) (lf 3342681) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11658900734477227884572) (lf 136354475212896) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 1810525)) (node (node (lf 1433735) (lf 8389615675) (lf 1433735) (lf 1433735)) (node (lf 1342104577880981547) (lf 3441021) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 1153025970829394080) (lf 6510338141)) (node (node (lf 12416376981) (lf 3285391) (lf 12416376981) (lf 12416376981)) (node (lf 97318524526761) (lf 14630469639) (lf 97318524526761) (lf 97318524526761)) (lf 129206509478091) (lf 61029808365607)) (node (node (lf 10805829787) (lf 3244331) (lf 10805829787) (lf 10805829787)) (node (lf 855785096552530086) (lf 116560312827956) (lf 855785096552530086) (lf 855785096552530086)) (lf 101553901350691461298487312) (lf 129207851638955))) (node (node (node (lf 73733) (lf 111225344864161882050265136) (lf 73733) (lf 73733)) (node (lf 96218610196643) (lf 3473761) (lf 96218610196643) (lf 96218610196643)) (node (lf 139100905971869) (lf 16913350780) (lf 139100905971869) (lf 139100905971869)) (lf 105181121517887267174711324)) (node (node (lf 1543675923) (lf 140754468700348) (lf 1543675923) (lf 1543675923)) (node (lf 3288703019) (lf 1089553) (lf 3288703019) (lf 3288703019)) (lf 13624729795) (lf 1153045214564942032)) (node (node (lf 10404224882845128286226) (lf 3244301) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3959873587) (lf 17046757502) (lf 3959873587) (lf 3959873587)) (lf 7315497035) (lf 1071984270166769830)) (node (node (lf 15100813471) (lf 3424567) (lf 15100813471) (lf 15100813471)) (node (lf 136901614297269) (lf 126456051843126) (lf 136901614297269) (lf 136901614297269)) (lf 5704933445) (lf 13429788191944442740780))) (node (node (node (lf 1630343) (lf 141303419347153) (lf 1630343) (lf 1630343)) (node (lf 26940786663461) (lf 3457383) (lf 26940786663461) (lf 26940786663461)) (lf 12819292335) (lf 139103053717661)) (node (node (lf 1220629) (lf 140754603065566) (lf 1220629) (lf 1220629)) (node (lf 15906250925) (lf 15033171973) (lf 15906250925) (lf 15906250925)) (lf 125908377247941) (lf 15369789603)) (node (node (lf 1286173) (lf 3162391) (lf 1286173) (lf 1286173)) (node (lf 33538661834789) (lf 15033573472) (lf 33538661834789) (lf 33538661834789)) (lf 15906611405) (lf 66527500738633)) (node (node (lf 11208532131) (lf 3211583) (lf 11208532131) (lf 11208532131)) (node (lf 16711622825) (lf 139650460008506) (lf 16711622825) (lf 16711622825)) (lf 1818822) (lf 139104127590573))) (node (node (node (lf 1679533) (lf 811059) (lf 1679533) (lf 1679533)) (node (lf 128104984289447) (lf 3424627) (lf 128104984289447) (lf 128104984289447)) (lf 17248542909) (lf 140202833862875)) (node (node (lf 7822230220957683957892) (lf 141304224751841) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702695) (lf 139271) (lf 11879702695) (lf 11879702695)) (lf 44535120453701) (lf 13134568226422339960868)) (node (node (lf 12684894365) (lf 3178789) (lf 12684894365) (lf 12684894365)) (node (lf 846777897163456660) (lf 100066832859176) (lf 846777897163456660) (lf 846777897163456660)) (lf 13893198023) (lf 136905372803241)) (node (node (lf 55528894308389) (lf 3162443) (lf 55528894308389) (lf 55528894308389)) (node (lf 105015911211163) (lf 131955623329876) (lf 105015911211163) (lf 105015911211163)) (lf 51133398278171) (lf 13503584177088541343790)))) (node (node (node (node (lf 9518817198302440767492) (lf 8855513644349823500462) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1368103) (lf 3490139) (lf 1368103) (lf 1368103)) (node (lf 16980091067) (lf 15705342052) (lf 16980091067) (lf 16980091067)) (lf 53332555816989)) (node (node (lf 1695919) (lf 2072701) (lf 1695919) (lf 1695919)) (node (lf 102815948431523) (lf 3359103) (lf 102815948431523) (lf 102815948431523)) (lf 4765294659) (lf 6510338081)) (node (node (lf 87970997764232) (lf 3416479) (lf 87970997764232) (lf 87970997764232)) (node (lf 132503030849705) (lf 15301927012) (lf 132503030849705) (lf 132503030849705)) (lf 120410416439491) (lf 13208337187768711561254)) (node (node (lf 10671579287) (lf 3211569) (lf 10671579287) (lf 10671579287)) (node (lf 855784546461073558) (lf 126455917625396) (lf 855784546461073558) (lf 855784546461073558)) (lf 132506252353741) (lf 1062978719843958954))) (node (node (node (lf 1122437) (lf 132507192107241) (lf 1122437) (lf 1122437)) (node (lf 127005338443943) (lf 3260771) (lf 127005338443943) (lf 127005338443943)) (node (lf 34638576148511) (lf 139654083887216) (lf 34638576148511) (lf 34638576148511)) (lf 123709890977949)) (node (node (lf 1812127763) (lf 2089087) (lf 1812127763) (lf 1812127763)) (node (lf 3288703013) (lf 12080021509) (lf 3288703013) (lf 3288703013)) (lf 55530236715075) (lf 1153045214564843680)) (node (node (lf 120407194837147) (lf 3162383) (lf 120407194837147) (lf 120407194837147)) (node (lf 3959840787) (lf 12080783412) (lf 3959840787) (lf 3959840787)) (lf 6241755205) (lf 66527500755045)) (node (node (lf 15100813469) (lf 3211577) (lf 15100813469) (lf 15100813469)) (node (lf 12416639145) (lf 138550679928886) (lf 12416639145) (lf 12416639145)) (lf 46734814781461) (lf 132507057873069))) (node (node (node (lf 237585) (lf 141303419314353) (lf 237585) (lf 237585)) (node (lf 31339370061861) (lf 3162479) (lf 31339370061861) (lf 31339370061861)) (lf 17114325151) (lf 9298167940976408625308)) (node (node (lf 10182981046450943836164) (lf 140203706269886) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 8707709976289488486564) (lf 15435874309) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8412670172895966150788) (lf 15772442819)) (node (node (lf 6241361947) (lf 3162395) (lf 6241361947) (lf 6241361947)) (node (lf 31339638464533) (lf 15436226662) (lf 31339638464533) (lf 31339638464533)) (lf 5436465223) (lf 66528037642281)) (node (node (lf 11476983971) (lf 3547567) (lf 11476983971) (lf 11476983971)) (node (lf 94905178124558541550665770) (lf 15301640264) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 14899789974) (lf 9298240007368015970476))) (node (node (node (lf 647185) (lf 1851570) (lf 647185) (lf 647185)) (node (lf 128104984289445) (lf 3375481) (lf 128104984289445) (lf 128104984289445)) (lf 12819243169) (lf 15101321375)) (node (node (lf 1252030384766599174) (lf 17249050849) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 12819226795) (lf 11274616839) (lf 12819226795) (lf 12819226795)) (lf 44535120453641) (lf 130307497681093)) (node (node (lf 14832607389) (lf 3162407) (lf 14832607389) (lf 14832607389)) (node (lf 34638307680295) (lf 119858042454056) (lf 34638307680295) (lf 34638307680295)) (lf 16040714439) (lf 1117020816129425576)) (node (node (lf 88255274414894044026257412) (lf 3178833) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 855787295844155546) (lf 123159932829786) (lf 855787295844155546) (lf 855787295844155546)) (lf 104576584825608357357895706) (lf 132507192090831)))) (node (node (node (node (lf 1204359) (lf 1974385) (lf 1204359) (lf 1204359)) (node (lf 56628003282983) (lf 3342685) (lf 56628003282983) (lf 56628003282983)) (node (lf 139100906021037) (lf 139653278580836) (lf 139100906021037) (lf 139100906021037)) (lf 53332555767885)) (node (node (lf 270353) (lf 1711436586065559612) (lf 270353) (lf 270353)) (node (lf 129204361715875) (lf 3473791) (lf 129204361715875) (lf 129204361715875)) (lf 5033746499) (lf 123710025212113)) (node (node (lf 101165808386184) (lf 3547567) (lf 101165808386184) (lf 101165808386184)) (node (lf 16174686381) (lf 1917063) (lf 16174686381) (lf 16174686381)) (lf 981897982156300482) (lf 131407277777063)) (node (node (lf 14966579351) (lf 3375413) (lf 14966579351) (lf 14966579351)) (node (lf 66524279136297) (lf 138550545711156) (lf 66524279136297) (lf 66524279136297)) (lf 6107603027) (lf 62129722662989))) (node (node (node (lf 1105927) (lf 141303419363561) (lf 1105927) (lf 1105927)) (node (lf 127005875298467) (lf 3391845) (lf 127005875298467) (lf 127005875298467)) (lf 69823216672815) (lf 139103053766861)) (node (node (lf 82814444134824463330082835) (lf 1720444884832075838) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7315234853) (lf 12482723845) (lf 7315234853) (lf 7315234853)) (lf 55531042054213) (lf 6778806339)) (node (node (lf 102815008776339) (lf 3293455) (lf 102815008776339) (lf 102815008776339)) (node (lf 12148170899) (lf 12483436602) (lf 12148170899) (lf 12148170899)) (lf 13758980293) (lf 62129454243913)) (node (node (lf 2885984291) (lf 3440955) (lf 2885984291) (lf 2885984291)) (node (lf 1515701) (lf 119859250413626) (lf 1515701) (lf 1515701)) (lf 12544200348022960848916) (lf 139104127639757))) (node (node (node (lf 630813) (lf 8892402629997261095088) (lf 630813) (lf 630813)) (node (lf 89464347826477860678582308) (lf 3342703) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 140200551866543) (lf 53332690034719)) (node (node (lf 14295408787) (lf 17249067261) (lf 14295408787) (lf 14295408787)) (node (lf 4228259887) (lf 16107044869) (lf 4228259887) (lf 4228259887)) (lf 56630151028807) (lf 59930430972003)) (node (node (lf 4093878293) (lf 3178785) (lf 4093878293) (lf 4093878293)) (node (lf 11363464594523139899412) (lf 16107315312) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7449731147) (lf 136904835916005)) (node (node (lf 15235113123) (lf 3293509) (lf 15235113123) (lf 15235113123)) (node (lf 105016045559987) (lf 16643981384) (lf 105016045559987) (lf 105016045559987)) (lf 8120868937) (lf 69826572574823))) (node (node (node (lf 385055) (lf 141303956185273) (lf 385055) (lf 385055)) (node (lf 128104984289417) (lf 3473785) (lf 128104984289417) (lf 128104984289417)) (lf 17248526521) (lf 17114587355)) (node (node (lf 12282224791) (lf 17248952545) (lf 12282224791) (lf 12282224791)) (node (lf 16040583343) (lf 12214255623) (lf 16040583343) (lf 16040583343)) (lf 4899512329) (lf 130307497435301)) (node (node (lf 4228128799) (lf 3326247) (lf 4228128799) (lf 4228128799)) (node (lf 11437233557518980268054) (lf 15704850472) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 53331750412365) (lf 131407546245323)) (node (node (lf 99517413499043) (lf 3277139) (lf 99517413499043) (lf 99517413499043)) (node (lf 33539064504365) (lf 131956025983066) (lf 33539064504365) (lf 33539064504365)) (lf 122610379350171) (lf 132507192058031))))) (node (node (node (node (node (lf 286725) (lf 131407411994799) (lf 286725) (lf 286725)) (node (lf 125906229469349) (lf 3178841) (lf 125906229469349) (lf 125906229469349)) (node (lf 68723570810925) (lf 126458870415456) (lf 68723570810925) (lf 68723570810925)) (lf 999920078253801626)) (node (node (lf 1433745) (lf 140754200363192) (lf 1433745) (lf 1433745)) (node (lf 1400875) (lf 3375485) (lf 1400875) (lf 1400875)) (lf 855787295642878112) (lf 17114587295)) (node (node (lf 12282224791) (lf 3219847) (lf 12282224791) (lf 12282224791)) (node (lf 11215841098488869093392) (lf 1105992) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1486237360290627659) (lf 1062977070777794724)) (node (node (lf 4228112407) (lf 3522857) (lf 4228112407) (lf 4228112407)) (node (lf 101717107859607) (lf 100067638165556) (lf 101717107859607) (lf 101717107859607)) (lf 62128917192777) (lf 131407411962059))) (node (node (node (lf 1597603) (lf 62129722695761) (lf 1597603) (lf 1597603)) (node (lf 88858040197222780681601030) (lf 3342687) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16980091053) (lf 139653412798566) (lf 16980091053) (lf 16980091053)) (lf 68725718556749)) (node (node (lf 1450129) (lf 139104127525053) (lf 1450129) (lf 1450129)) (node (lf 1053944578930204834) (lf 1089543) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 13356277955) (lf 141302345474257)) (node (node (lf 50031738724379) (lf 3293449) (lf 50031738724379) (lf 50031738724379)) (node (lf 3959857203) (lf 16912449543) (lf 3959857203) (lf 3959857203)) (lf 5436448843) (lf 1071984270166999238)) (node (node (lf 10805829789) (lf 3522869) (lf 10805829789) (lf 10805829789)) (node (lf 12416639157) (lf 119858981978166) (lf 12416639157) (lf 12416639157)) (lf 12470404363979179180050) (lf 68726792429613))) (node (node (node (lf 1122439) (lf 141303419347177) (lf 1122439) (lf 1122439)) (node (lf 8486322024707362447494) (lf 3359079) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 12819325103) (lf 139103322218701)) (node (node (lf 12013723795) (lf 141304358887615) (lf 12013723795) (lf 12013723795)) (node (lf 15906218155) (lf 14228168788) (lf 15906218155) (lf 15906218155)) (lf 117111747289283) (lf 15504023779)) (node (node (lf 981871590655615122) (lf 3195157) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12550824083) (lf 14630469649) (lf 12550824083) (lf 12550824083)) (lf 15906513101) (lf 66528037642341)) (node (node (lf 6644097059) (lf 3277117) (lf 6644097059) (lf 6644097059)) (node (lf 1515689) (lf 131953878499386) (lf 1515689) (lf 1515689)) (lf 120960574849172) (lf 139104396091597))) (node (node (node (lf 1679505) (lf 1007699) (lf 1679505) (lf 1679505)) (node (lf 97318121824421) (lf 3482023) (lf 97318121824421) (lf 97318121824421)) (lf 12819341497) (lf 12913153249393756454942)) (node (node (lf 14295474325) (lf 17249067249) (lf 14295474325) (lf 14295474325)) (node (lf 7449468967) (lf 16912523388) (lf 7449468967) (lf 7449468967)) (lf 15503777987) (lf 13134568226422340206660)) (node (node (lf 12684861595) (lf 3391779) (lf 12684861595) (lf 12684861595)) (node (lf 846777897163571348) (lf 17046683665) (lf 846777897163571348) (lf 846777897163571348)) (lf 14027448519) (lf 136905372803301)) (node (node (lf 55528894275619) (lf 3408201) (lf 55528894275619) (lf 55528894275619)) (node (lf 103916399583387) (lf 125358553464916) (lf 103916399583387) (lf 103916399583387)) (lf 1794139) (lf 69826438291535)))) (node (node (node (node (lf 286739) (lf 140203773452463) (lf 286739) (lf 286739)) (node (lf 8412526037914533249156) (lf 3359067) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12685107381) (lf 138553498501216) (lf 12685107381) (lf 12685107381)) (lf 53332555817045)) (node (node (lf 1695879) (lf 8523833435) (lf 1695879) (lf 1695879)) (node (lf 96218878664867) (lf 3473789) (lf 96218878664867) (lf 96218878664867)) (lf 1153025970560958624) (lf 53332690051153)) (node (node (lf 10805764233) (lf 3293443) (lf 10805764233) (lf 10805764233)) (node (lf 11879702701) (lf 15033171975) (lf 11879702701) (lf 11879702701)) (lf 120410282221763) (lf 56631493189671)) (node (node (lf 10805829783) (lf 3260715) (lf 10805829783) (lf 10805829783)) (node (lf 855785096552530070) (lf 119858847760436) (lf 855785096552530070) (lf 855785096552530070)) (lf 123709085573325) (lf 1071986469458690250))) (node (node (node (lf 172037) (lf 13577312605488510795824) (lf 172037) (lf 172037)) (node (lf 100616656707747) (lf 3490145) (lf 100616656707747) (lf 100616656707747)) (node (lf 9298010295745849426076) (lf 17047568510) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 123709890978005)) (node (node (lf 1812111379) (lf 1153060608667254972) (lf 1812111379) (lf 1812111379)) (node (lf 3020251173) (lf 1187973) (lf 3020251173) (lf 3020251173)) (lf 15235342531) (lf 1013431976714698912)) (node (node (lf 10404368998033204142098) (lf 3260685) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3691405347) (lf 11274616849) (lf 3691405347) (lf 3691405347)) (lf 5436448837) (lf 1071983720075411622)) (node (node (lf 15100813471) (lf 3473719) (lf 15100813471) (lf 15100813471)) (node (lf 12416639145) (lf 15704965174) (lf 12416639145) (lf 12416639145)) (lf 5704933397) (lf 132507057873125))) (node (node (node (lf 9740061023700435124228) (lf 141303419347121) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 22542605918217) (lf 3539303) (lf 22542605918217) (lf 22542605918217)) (lf 12819292319) (lf 8265136760400524181660)) (node (node (lf 29139004465171) (lf 140754603065534) (lf 29139004465171) (lf 29139004465171)) (node (lf 12684992677) (lf 15033475168) (lf 12684992677) (lf 12684992677)) (lf 954875284410613892) (lf 15772475619)) (node (node (lf 2214830107) (lf 3211543) (lf 2214830107) (lf 2214830107)) (node (lf 33538661834773) (lf 15301640209) (lf 33538661834773) (lf 33538661834773)) (lf 8707854109071898132676) (lf 66527500738601)) (node (node (lf 11476967587) (lf 3277119) (lf 11476967587) (lf 11476967587)) (node (lf 1531963) (lf 14227767368) (lf 1531963) (lf 1531963)) (lf 14899789974) (lf 9298240007368016167116))) (node (node (node (lf 918828892453732484) (lf 679987) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128105521160359) (lf 3473779) (lf 128105521160359) (lf 128105521160359)) (lf 12819308721) (lf 123710025195679)) (node (node (lf 1237015) (lf 17249050873) (lf 1237015) (lf 1237015)) (node (lf 12819243183) (lf 1187847) (lf 12819243183) (lf 12819243183)) (lf 4899528773) (lf 130307766132963)) (node (node (lf 14832378013) (lf 3195173) (lf 14832378013) (lf 14832378013)) (node (lf 1499191) (lf 102265856147496) (lf 1499191) (lf 1499191)) (lf 14966972619) (lf 1117024664621465828)) (node (node (lf 55528894341157) (lf 3195211) (lf 55528894341157) (lf 55528894341157)) (node (lf 102816351084699) (lf 136353669906516) (lf 102816351084699) (lf 102816351084699)) (lf 52232909905947) (lf 13503584176538181550126)))) (node (node (node (node (lf 1204357) (lf 9372026984762365821102) (lf 1204357) (lf 1204357)) (node (lf 30239321546787) (lf 3178845) (lf 30239321546787) (lf 30239321546787)) (node (lf 103916399665325) (lf 131956697071716) (lf 103916399665325) (lf 103916399665325)) (lf 68725718605909)) (node (node (lf 927837191354318982) (lf 68726792364093) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204227498147) (lf 3383707) (lf 129204227498147) (lf 129204227498147)) (lf 5033730115) (lf 6510321745)) (node (node (lf 101165808402580) (lf 3449251) (lf 101165808402580) (lf 101165808402580)) (node (lf 16174686383) (lf 15435874311) (lf 16174686383) (lf 16174686383)) (lf 129206509461699) (lf 13208364209916567142438)) (node (node (lf 12819095707) (lf 3244337) (lf 12819095707) (lf 12819095707)) (node (lf 1515577) (lf 15704948788) (lf 1515577) (lf 1515577)) (lf 1008921229322190992) (lf 1071985919098699946))) (node (node (node (lf 1220741) (lf 141303419363565) (lf 1220741) (lf 1220741)) (node (lf 127005875314855) (lf 3309923) (lf 127005875314855) (lf 127005875314855)) (node (lf 69823216705591) (lf 138555109113976) (lf 69823216705591) (lf 69823216705591)) (lf 121510733455565)) (node (node (lf 5570224147) (lf 69827243532351) (lf 5570224147) (lf 5570224147)) (node (lf 4094042157) (lf 12080685108) (lf 4094042157) (lf 4094042157)) (lf 55530505150531) (lf 1153045214430625952)) (node (node (lf 102814874558611) (lf 3211535) (lf 102814874558611) (lf 102814874558611)) (node (lf 12282405043) (lf 12214255633) (lf 12282405043) (lf 12282405043)) (lf 7315497029) (lf 57731273498697)) (node (node (lf 1843361) (lf 3277113) (lf 1843361) (lf 1843361)) (node (lf 136901614297257) (lf 139650191573046) (lf 136901614297257) (lf 136901614297257)) (lf 6241820741) (lf 139104127639781))) (node (node (node (lf 368657) (lf 132506789224625) (lf 368657) (lf 368657)) (node (lf 26940786647049) (lf 3211631) (lf 26940786647049) (lf 26940786647049)) (lf 105015911309487) (lf 1826911)) (node (node (lf 10182981059645553156100) (lf 141304359002361) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1433647) (lf 15436128358) (lf 1433647) (lf 1433647)) (lf 1026937276964839556) (lf 15772442787)) (node (node (lf 2214830101) (lf 3195163) (lf 2214830101) (lf 2214830101)) (node (lf 11363464596172608782372) (lf 1916945) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 6376005711) (lf 62129453998121)) (node (node (lf 12013854883) (lf 3391811) (lf 12013854883) (lf 12013854883)) (node (lf 94905178124558541550665754) (lf 15435874376) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 14899789974) (lf 9298226494919463764140))) (node (node (node (lf 253959) (lf 2039929) (lf 253959) (lf 253959)) (node (lf 128105521160357) (lf 3408249) (lf 128105521160357) (lf 128105521160357)) (lf 17248542897) (lf 140202833862863)) (node (node (lf 1252030385236402182) (lf 141303956250849) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 16040452267) (lf 11275395112) (lf 16040452267) (lf 16040452267)) (lf 4899528713) (lf 130307766132933)) (node (node (lf 8117414157133615939732) (lf 3211559) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 34638307581975) (lf 123156577386536) (lf 34638307581975) (lf 34638307581975)) (lf 16040845519) (lf 1117024664621465768)) (node (node (lf 95119098552483) (lf 3211601) (lf 95119098552483) (lf 95119098552483)) (node (lf 846779546229620890) (lf 125358956118106) (lf 846779546229620890) (lf 846779546229620890)) (lf 104576584816600607743361050) (lf 132507192090799)))) (node (node (node (node (lf 1335431) (lf 62129856946281) (lf 1335431) (lf 1335431)) (node (lf 56628540153895) (lf 3162463) (lf 56628540153895) (lf 56628540153895)) (node (lf 139100906021021) (lf 15705358438) (lf 139100906021021) (lf 139100906021021)) (lf 68725987057749)) (node (node (lf 401425) (lf 14020088513050138345532) (lf 401425) (lf 401425)) (node (lf 129205167055019) (lf 3506559) (lf 129205167055019) (lf 129205167055019)) (lf 5570617411) (lf 141302345490653)) (node (node (lf 1269787) (lf 3383707) (lf 1269787) (lf 1269787)) (node (lf 16174686377) (lf 16107044871) (lf 16174686377) (lf 16174686377)) (lf 1053955576194228418) (lf 128108608413863)) (node (node (lf 14966841503) (lf 3391797) (lf 14966841503) (lf 14966841503)) (node (lf 66524279119913) (lf 139650057355316) (lf 66524279119913) (lf 66524279119913)) (lf 5704933443) (lf 62129722662957))) (node (node (node (lf 73735) (lf 132507192074449) (lf 73735) (lf 73735)) (node (lf 127005875364007) (lf 3424613) (lf 127005875364007) (lf 127005875364007)) (lf 69823216672799) (lf 139103053766813)) (node (node (lf 10134659219) (lf 1720444884831944766) (lf 10134659219) (lf 10134659219)) (node (lf 7315365933) (lf 12483338298) (lf 7315365933) (lf 7315365933)) (lf 55531042086981) (lf 6778806307)) (node (node (lf 120407194820755) (lf 3326223) (lf 120407194820755) (lf 120407194820755)) (node (lf 12550856883) (lf 589841) (lf 12550856883) (lf 12550856883)) (lf 14832738507) (lf 62129454243881)) (node (node (lf 3422855203) (lf 3506491) (lf 3422855203) (lf 3422855203)) (node (lf 16711622837) (lf 123157785346106) (lf 16711622837) (lf 16711622837)) (lf 121510330671253) (lf 139104127639725))) (node (node (node (lf 630829) (lf 9445818464107209818288) (lf 630829) (lf 630829)) (node (lf 89464347790445215167578120) (lf 3375473) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 140200551866527) (lf 69825498701903)) (node (node (lf 99516339626131) (lf 141304358969585) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449485359) (lf 16107217008) (lf 7449485359) (lf 7449485359)) (lf 56630151012419) (lf 59930162520133)) (node (node (lf 6241361941) (lf 3211553) (lf 6241361941) (lf 6241361941)) (node (lf 11363464596172608667668) (lf 16643981329) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 6375989319) (lf 128108608659625)) (node (node (lf 8338730055520019054755) (lf 3342661) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 105016045559979) (lf 16912449608) (lf 105016045559979) (lf 105016045559979)) (lf 8120967241) (lf 62129856897103))) (node (node (node (lf 647199) (lf 17181909224) (lf 647199) (lf 647199)) (node (lf 6789194545579406164104) (lf 3506553) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12685025441) (lf 14967070879)) (node (node (lf 1302679) (lf 9482770506747171700960) (lf 1302679) (lf 1302679)) (node (lf 8781505959783715651750) (lf 12214919222) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7047028745) (lf 1062977070778040516)) (node (node (lf 6375612447) (lf 3375401) (lf 6375612447) (lf 6375612447)) (node (lf 11437260579666835849238) (lf 131952670539816) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 62127843434569) (lf 131407546245291)) (node (node (lf 125905692565667) (lf 3375445) (lf 125905692565667) (lf 125905692565667)) (node (lf 33539064504349) (lf 136354072559706) (lf 33539064504349) (lf 33539064504349)) (lf 121510733373595) (lf 140203907735759))))) (node (node (node (node (node (lf 155655) (lf 140203773485263) (lf 155655) (lf 155655)) (node (lf 125906229502117) (lf 3227993) (lf 125906229502117) (lf 125906229502117)) (node (lf 68723570810909) (lf 15705309280) (lf 68723570810909) (lf 68723570810909)) (lf 120960977551514)) (node (node (lf 1695889) (lf 8523849851) (lf 1695889) (lf 1695889)) (node (lf 32438613270563) (lf 3391869) (lf 32438613270563) (lf 32438613270563)) (lf 1153025970829459632) (lf 9371954918371161129118)) (node (node (lf 10805764245) (lf 3227907) (lf 10805764245) (lf 10805764245)) (node (lf 11216124826914795126800) (lf 14227767303) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 113813212455107) (lf 1892455)) (node (node (lf 6375596055) (lf 3162411) (lf 6375596055) (lf 6375596055)) (node (lf 100617327796375) (lf 102266661453876) (lf 100617327796375) (lf 100617327796375)) (lf 101553310987325458780586000) (lf 131407411962027))) (node (node (node (lf 873787397950718084) (lf 13577312605488510992464) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88859811084653856798556166) (lf 3375457) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16980091037) (lf 16108044400) (lf 16980091037) (lf 16980091037)) (lf 68725718556701)) (node (node (lf 1712273) (lf 140754468831452) (lf 1712273) (lf 1712273)) (node (lf 1053944579064422562) (lf 139269) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 13624713411) (lf 123709890896033)) (node (node (lf 50031738740763) (lf 3178765) (lf 50031738740763) (lf 50031738740763)) (node (lf 3557187619) (lf 16912539772) (lf 3557187619) (lf 3557187619)) (lf 5167996997) (lf 1071984270166999206)) (node (node (lf 123705863954589) (lf 3359031) (lf 123705863954589) (lf 123705863954589)) (node (lf 101717107974313) (lf 123157516910646) (lf 101717107974313) (lf 101717107974313)) (lf 1744981) (lf 13429734148748914294828))) (node (node (node (lf 1237127) (lf 132507057856721) (lf 1237127) (lf 1237127)) (node (lf 8486322024707295297670) (lf 3408231) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 12819325087) (lf 139103322218653)) (node (node (lf 12013756563) (lf 141304358756543) (lf 12013756563) (lf 12013756563)) (node (lf 11879686309) (lf 14630469637) (lf 11879686309) (lf 11879686309)) (lf 125907840311491) (lf 15772459235)) (node (node (lf 981886983952629915) (lf 3227925) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 6863008549520194945170) (lf 14630920282) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 14832738501) (lf 62129454227529)) (node (node (lf 6644129827) (lf 3309885) (lf 6644129827) (lf 6644129827)) (node (lf 16711622825) (lf 136351925076026) (lf 16711622825) (lf 16711622825)) (lf 120960574849172) (lf 139104396091565))) (node (node (node (lf 1417373) (lf 1007667) (lf 1417373) (lf 1417373)) (node (lf 92919941079177) (lf 3359091) (lf 92919941079177) (lf 92919941079177)) (lf 12819341489) (lf 15101321435)) (node (node (lf 14295670933) (lf 17249067233) (lf 14295670933) (lf 14295670933)) (node (lf 7449600047) (lf 17046683653) (lf 7449600047) (lf 7449600047)) (lf 15503843527) (lf 13134568226422340206628)) (node (node (lf 14832345243) (lf 3424547) (lf 14832345243) (lf 14832345243)) (node (lf 828761849185206420) (lf 17046839422) (lf 828761849185206420) (lf 828761849185206420)) (lf 14966989007) (lf 132506789388457)) (node (node (lf 29140078370853) (lf 3424585) (lf 29140078370853) (lf 29140078370853)) (node (lf 105015911276715) (lf 126458065109076) (lf 105015911276715) (lf 105015911276715)) (lf 52233044189267) (lf 69826438291503)))) (node (node (node (node (lf 548883) (lf 9372026984762366017742) (lf 548883) (lf 548883)) (node (lf 8412526040113556504708) (lf 3391835) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12685107373) (lf 139653010145376) (lf 12685107373) (lf 12685107373)) (lf 53332555817037)) (node (node (lf 1433759) (lf 8523833403) (lf 1433759) (lf 1433759)) (node (lf 102816082665643) (lf 3506557) (lf 102816082665643) (lf 102816082665643)) (lf 1153024871049330848) (lf 53332690051105)) (node (node (lf 10805747849) (lf 3326211) (lf 10805747849) (lf 10805747849)) (node (lf 132503030849709) (lf 15033491552) (lf 132503030849709) (lf 132503030849709)) (lf 129206375243971) (lf 13208364209916567371846)) (node (node (lf 12819112095) (lf 3309867) (lf 12819112095) (lf 12819112095)) (node (lf 828762948696850582) (lf 123157382692916) (lf 828762948696850582) (lf 828762948696850582)) (lf 132505178595533) (lf 1071986469458690218))) (node (node (node (lf 303109) (lf 13577312605488242360368) (lf 303109) (lf 303109)) (node (lf 127004935774371) (lf 3514795) (lf 127004935774371) (lf 127004935774371)) (node (lf 1564735) (lf 136355548954736) (lf 1564735) (lf 1564735)) (lf 123709890977997)) (node (node (lf 3422724115) (lf 139104060407996) (lf 3422724115) (lf 3422724115)) (node (lf 4094009387) (lf 11274616837) (lf 4094009387) (lf 4094009387)) (lf 1017924579749298371) (lf 1153045214564941984)) (node (node (lf 87421711769747) (lf 3293453) (lf 87421711769747) (lf 87421711769747)) (node (lf 3691405331) (lf 11275477032) (lf 3691405331) (lf 3691405331)) (lf 6241787981) (lf 1908841)) (node (node (lf 1319069) (lf 3522871) (lf 1319069) (lf 1319069)) (node (lf 1515703) (lf 131953610063926) (lf 1515703) (lf 1515703)) (lf 51132995625029) (lf 139104396091627))) (node (node (node (lf 9740205138888510980100) (lf 132507057660081) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 57727112241189) (lf 3309933) (lf 57727112241189) (lf 57727112241189)) (lf 17114325175) (lf 9298167940976811278492)) (node (node (lf 46732801122323) (lf 140754602934462) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906218149) (lf 15301640197) (lf 15906218149) (lf 15906218149)) (lf 1026932878448541828) (lf 15504007363)) (node (node (lf 1946378261) (lf 3227927) (lf 1946378261) (lf 1946378261)) (node (lf 33538930286629) (lf 15302008932) (lf 33538930286629) (lf 33538930286629)) (lf 1695823) (lf 57731139051561)) (node (node (lf 12013838499) (lf 3309887) (lf 12013838499) (lf 12013838499)) (node (lf 34638710399003) (lf 14630469704) (lf 34638710399003) (lf 34638710399003)) (lf 1818774) (lf 9298240007368016167084))) (node (node (node (lf 253969) (lf 1666398938913718322) (lf 253969) (lf 253969)) (node (lf 128104447402121) (lf 3539315) (lf 128104447402121) (lf 128104447402121)) (lf 12819308705) (lf 15101321423)) (node (node (lf 30238650327059) (lf 141304224686305) (lf 30238650327059) (lf 30238650327059)) (node (lf 16040468655) (lf 1105937) (lf 16040468655) (lf 16040468655)) (lf 40136939708425) (lf 128108474425541)) (node (node (lf 12684861589) (lf 3227941) (lf 12684861589) (lf 12684861589)) (node (lf 34638441930791) (lf 11274879016) (lf 34638441930791) (lf 34638441930791)) (lf 16040714443) (lf 9150666052579048063144)) (node (node (lf 88253503491431971867082756) (lf 3244363) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 855787295844221098) (lf 138552693194836) (lf 855787295844221098) (lf 855787295844221098)) (lf 104576584825608357357961290) (lf 132507192090855)))) (node (node (node (node (lf 1335429) (lf 9372026984762097385646) (lf 1335429) (lf 1335429)) (node (lf 56627600613411) (lf 3195229) (lf 56627600613411) (lf 56627600613411)) (node (lf 103916399665309) (lf 136354743648356) (lf 103916399665309) (lf 103916399665309)) (lf 68725718605901)) (node (node (lf 1187857) (lf 1711436586065690716) (lf 1187857) (lf 1187857)) (node (lf 129205167038635) (lf 3408255) (lf 129205167038635) (lf 129205167038635)) (lf 5570601027) (lf 6510321697)) (node (node (lf 101165137297544) (lf 3482023) (lf 101165137297544) (lf 101165137297544)) (node (lf 11879686313) (lf 15436144742) (lf 11879686313) (lf 11879686313)) (lf 129207314800843) (lf 128108608643271)) (node (node (lf 14966579355) (lf 3309873) (lf 14966579355) (lf 14966579355)) (node (lf 31339772813353) (lf 131953475846196) (lf 31339772813353) (lf 31339772813353)) (lf 1080978823360118928) (lf 1941613))) (node (node (node (lf 1351813) (lf 132507192107217) (lf 1351813) (lf 1351813)) (node (lf 100617059360931) (lf 3342691) (lf 100617059360931) (lf 100617059360931)) (node (lf 69823216705583) (lf 139654620758136) (lf 69823216705583) (lf 69823216705583)) (lf 139103053766869)) (node (node (lf 3422773267) (lf 69826438225983) (lf 3422773267) (lf 3422773267)) (node (lf 7315267629) (lf 12214255621) (lf 7315267629) (lf 7315267629)) (lf 55531042021443) (lf 1859683)) (node (node (lf 120407060603027) (lf 3244303) (lf 120407060603027) (lf 120407060603027)) (node (lf 12550840499) (lf 12215001142) (lf 12550840499) (lf 12550840499)) (lf 7315628109) (lf 57731273498665)) (node (node (lf 1335331) (lf 3359035) (lf 1335331) (lf 1335331)) (node (lf 16711622839) (lf 12482838586) (lf 16711622839) (lf 16711622839)) (lf 6241820693) (lf 130307900350669))) (node (node (node (lf 630801) (lf 9445818464107210014928) (lf 630801) (lf 630801)) (node (lf 57728185999397) (lf 3285391) (lf 57728185999397) (lf 57728185999397)) (lf 105015911309471) (lf 53332690034767)) (node (node (lf 10537312403) (lf 141304359002353) (lf 10537312403) (lf 10537312403)) (node (lf 3288719403) (lf 1916933) (lf 3288719403) (lf 3288719403)) (lf 1630279) (lf 8634112179769926238370)) (node (node (lf 4093911069) (lf 3244315) (lf 4093911069) (lf 4093911069)) (node (lf 11363464596172608782356) (lf 1917073) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7449747535) (lf 66527500509225)) (node (node (lf 15235080355) (lf 3195205) (lf 15235080355) (lf 15235080355)) (node (lf 94905178115550791936065562) (lf 1917000) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 6510256201) (lf 9298240007367613317292))) (node (node (node (lf 385031) (lf 8121032761) (lf 385031) (lf 385031)) (node (lf 128104447385737) (lf 3424633) (lf 128104447385737) (lf 128104447385737)) (lf 17248542881) (lf 140202833862815)) (node (node (lf 12282159251) (lf 17249018097) (lf 12282159251) (lf 12282159251)) (node (lf 12819226791) (lf 12080021511) (lf 12819226791) (lf 12819226791)) (lf 5436416069) (lf 130307766132901)) (node (node (lf 1302559) (lf 3227943) (lf 1302559) (lf 1302559)) (node (lf 11437260579666835947558) (lf 125355600674856) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 8781650092566125297862) (lf 1117024664621449384)) (node (node (lf 99517145063587) (lf 3342673) (lf 99517145063587) (lf 99517145063587)) (node (lf 855786745484361882) (lf 126458467762266) (lf 855786745484361882) (lf 855786745484361882)) (lf 104576584825607806998102042) (lf 140203907735783)))) (node (node (node (node (lf 1597575) (lf 62129856946257) (lf 1597575) (lf 1597575)) (node (lf 56628003266595) (lf 3211615) (lf 56628003266595) (lf 56628003266595)) (node (lf 12685058221) (lf 131956831289446) (lf 12685058221) (lf 12685058221)) (lf 53332555767837)) (node (node (lf 663569) (lf 1711436585126035516) (lf 663569) (lf 663569)) (node (lf 129205167022243) (lf 3539327) (lf 129205167022243) (lf 129205167022243)) (lf 5570650179) (lf 123710025212065)) (node (node (lf 32437673631771) (lf 3178761) (lf 32437673631771) (lf 32437673631771)) (node (lf 8855234388183685070992) (lf 16107233392) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1053962173398221003) (lf 131407143526567)) (node (node (lf 8191210140627843104918) (lf 3424565) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1405189058262908980) (lf 102266795671606) (lf 1405189058262908980) (lf 1405189058262908980)) (lf 5704933395) (lf 68727060930637))) (node (node (node (lf 188423) (lf 132507192074417) (lf 188423) (lf 188423)) (node (lf 6715398561535624495238) (lf 3457381) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 11732412989545260630046) (lf 123709890928845)) (node (node (lf 10403094675) (lf 1720444884026638398) (lf 10403094675) (lf 10403094675)) (node (lf 11879686315) (lf 589829) (lf 11879686315) (lf 11879686315)) (lf 97926090784102505085681668) (lf 6913024067)) (node (node (lf 120409073901723) (lf 3473683) (lf 120409073901723) (lf 120409073901723)) (node (lf 12282388643) (lf 1187912) (lf 12282388643) (lf 12282388643)) (lf 15906480331) (lf 66527500755017)) (node (node (lf 6644080675) (lf 3522875) (lf 6644080675) (lf 6644080675)) (node (lf 12416622761) (lf 125356808634426) (lf 12416622761) (lf 12416622761)) (lf 14765695172) (lf 139104396091621))) (node (node (node (lf 9887797121271134814212) (lf 9445818464106941382832) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 89464347826474012186542088) (lf 3408241) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 140200551833775) (lf 69825498701855)) (node (node (lf 117108525670547) (lf 141304358969569) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228243499) (lf 16643981317) (lf 4228243499) (lf 4228243499)) (lf 12027628456416746422278) (lf 59930162520101)) (node (node (lf 6241624093) (lf 3277089) (lf 6241624093) (lf 6241624093)) (node (lf 101716973740181) (lf 16644186232) (lf 101716973740181) (lf 101716973740181)) (lf 7449731143) (lf 136905372803303)) (node (node (lf 1351717) (lf 3211591) (lf 1351717) (lf 1351717)) (node (lf 105016045559963) (lf 17046683720) (lf 105016045559963) (lf 105016045559963)) (lf 189124053827668) (lf 62129856897071))) (node (node (node (lf 647215) (lf 140754200363192) (lf 647215) (lf 647215)) (node (lf 8560118009301034123428) (lf 3539321) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 17248526513) (lf 140202699612367)) (node (node (lf 1499287) (lf 3162371) (lf 1499287) (lf 1499287)) (node (lf 1450033) (lf 12482723847) (lf 1450033) (lf 1450033)) (lf 99135754491495030974873608) (lf 1062977070778040484)) (node (node (lf 2080595991) (lf 3408169) (lf 2080595991) (lf 2080595991)) (node (lf 11437260579116744491030) (lf 136350717116456) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 62128917192783) (lf 130307900334283)) (node (node (lf 125906229436579) (lf 3391829) (lf 125906229436579) (lf 125906229436579)) (node (lf 68723570860085) (lf 138553095848026) (lf 68723570860085) (lf 68723570860085)) (lf 122610245001371) (lf 140203907735727))))) (node (node (node (node (node (lf 286727) (lf 140203773485231) (lf 286727) (lf 286727)) (node (lf 6641602578041397330052) (lf 3277145) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11658617006051033448476) (lf 131956428636256) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 122060489179290)) (node (node (lf 1302663) (lf 8389615707) (lf 1302663) (lf 1302663)) (node (lf 1342097980676988962) (lf 3416479) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 1153025970829459616) (lf 1843297)) (node (node (lf 10134659209) (lf 3260675) (lf 10134659209) (lf 10134659209)) (node (lf 11216124826914660876304) (lf 14228185172) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 120410416455883) (lf 61029942616103)) (node (node (lf 6375858207) (lf 3195179) (lf 6375858207) (lf 6375858207)) (node (lf 105015642742935) (lf 12080185396) (lf 105015642742935) (lf 105015642742935)) (lf 101553901283135817486237712) (lf 131407411765419))) (node (node (node (lf 1089541) (lf 13577312605488510992432) (lf 1089541) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 3408225) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 139100905971885) (lf 16644915320) (lf 139100905971885) (lf 139100905971885)) (lf 105180088500219139439820828)) (node (node (lf 1204243) (lf 140754468831420) (lf 1204243) (lf 1204243)) (node (lf 1417261) (lf 1187845) (lf 1417261) (lf 1417261)) (lf 15235326147) (lf 141302345474209)) (node (node (lf 50031738707987) (lf 3195149) (lf 50031738707987) (lf 50031738707987)) (node (lf 3557187603) (lf 17046683655) (lf 3557187603) (lf 3557187603)) (lf 6241755211) (lf 1044962122311188646)) (node (node (lf 1319071) (lf 3408183) (lf 1319071) (lf 1319071)) (node (lf 12416639157) (lf 125356540198966) (lf 12416639157) (lf 12416639157)) (lf 6241820755) (lf 13429788193594314162220))) (node (node (node (lf 1368199) (lf 132507057856689) (lf 1368199) (lf 1368199)) (node (lf 1384489) (lf 3424615) (lf 1384489) (lf 1384489)) (lf 17114325179) (lf 139103053717709)) (node (node (lf 801725406134829203) (lf 140203773386943) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 12685025453) (lf 14630821978) (lf 12685025453) (lf 12685025453)) (lf 125908377182403) (lf 15369789635)) (node (node (lf 981886983952621714) (lf 3277077) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1482805) (lf 15033171985) (lf 1482805) (lf 1482805)) (lf 15906480325) (lf 62129454227497)) (node (node (lf 87650737709102135901454371) (lf 3162431) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 2039993) (lf 138550948364346) (lf 2039993) (lf 2039993)) (lf 14966907031) (lf 139104127590605))) (node (node (node (lf 1679517) (lf 811091) (lf 1679517) (lf 1679517)) (node (lf 128104447402149) (lf 3391859) (lf 128104447402149) (lf 128104447402149)) (lf 12819341473) (lf 123710025195727)) (node (node (lf 117110136348821) (lf 141304224751857) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702699) (lf 17046741118) (lf 11879702699) (lf 11879702699)) (lf 1035941177349128326) (lf 13134550210374361710628)) (node (node (lf 10805813397) (lf 3522851) (lf 10805813397) (lf 10805813397)) (node (lf 846776247694688404) (lf 98967321215016) (lf 846776247694688404) (lf 846776247694688404)) (lf 16040730831) (lf 136904835899561)) (node (node (lf 55528357437477) (lf 3457353) (lf 55528357437477) (lf 55528357437477)) (node (lf 105015911276699) (lf 15705210964) (lf 105015911276699) (lf 105015911276699)) (lf 52233044189211) (lf 13503521126143398363182)))) (node (node (node (node (lf 548899) (lf 9372026984762366017710) (lf 548899) (lf 548899)) (node (lf 8412526040113757855876) (lf 3440987) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12685107357) (lf 126459138850916) (lf 12685107357) (lf 12685107357)) (lf 68725987057755)) (node (node (lf 1695903) (lf 8255135803) (lf 1695903) (lf 1695903)) (node (lf 129204361732267) (lf 3539325) (lf 129204361732267) (lf 129204361732267)) (lf 1597507) (lf 6510338129)) (node (node (lf 828750302433935496) (lf 3350935) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 11879702697) (lf 15301640199) (lf 11879702697) (lf 11879702697)) (lf 129207314784459) (lf 13208364209916567371814)) (node (node (lf 14966595743) (lf 3178801) (lf 14966595743) (lf 14966595743)) (node (lf 855785096552431766) (lf 125356405981236) (lf 855785096552431766) (lf 855785096552431766)) (lf 132506252353743) (lf 1071986469458493610))) (node (node (node (lf 565253) (lf 13577312604388730732592) (lf 565253) (lf 565253)) (node (lf 100617059377319) (lf 3228003) (lf 100617059377319) (lf 100617059377319)) (node (lf 34638576148527) (lf 138554572243056) (lf 34638576148527) (lf 34638576148527)) (lf 139103322218715)) (node (node (lf 5570207763) (lf 1153060608667254972) (lf 5570207763) (lf 5570207763)) (node (lf 7315234859) (lf 11275378728) (lf 7315234859) (lf 7315234859)) (lf 1613893) (lf 9445746397716005126304)) (node (node (lf 102815008792731) (lf 3326221) (lf 102815008792731) (lf 102815008792731)) (node (lf 3959840803) (lf 12080021521) (lf 3959840803) (lf 3959840803)) (lf 7315529805) (lf 62129454243941)) (node (node (lf 15100813469) (lf 3178809) (lf 15100813469) (lf 15100813469)) (node (lf 16711622839) (lf 136351656640566) (lf 16711622839) (lf 16711622839)) (lf 51132995624981) (lf 132507057873101))) (node (node (node (lf 756683911430455428) (lf 141303419314385) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 31339370061863) (lf 3342701) (lf 31339370061863) (lf 31339370061863)) (lf 17114325167) (lf 9298154428528259072156)) (node (node (lf 46732801187861) (lf 1153061708313116862) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906349229) (lf 15301910628) (lf 15906349229) (lf 15906349229)) (lf 1026937276495052932) (lf 15504007331)) (node (node (lf 4093878299) (lf 3277079) (lf 4093878299) (lf 4093878299)) (node (lf 33538930286613) (lf 15435874321) (lf 33538930286613) (lf 33538930286613)) (lf 5436465227) (lf 66528037642313)) (node (node (lf 15235063971) (lf 3350935) (lf 15235063971) (lf 15235063971)) (node (lf 33539064487963) (lf 15033172040) (lf 33539064487963) (lf 33539064487963)) (lf 1622166) (lf 8855504637150434525356))) (node (node (node (lf 385041) (lf 1859763) (lf 385041) (lf 385041)) (node (lf 97318121808009) (lf 3252619) (lf 97318121808009) (lf 97318121808009)) (lf 17248542905) (lf 17114603743)) (node (node (lf 1252017190627065862) (lf 17249050865) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 11745452199) (lf 1187975) (lf 11745452199) (lf 11745452199)) (lf 5436416071) (lf 128108474425509)) (node (node (lf 14832345237) (lf 3309861) (lf 14832345237) (lf 14832345237)) (node (lf 34638441930775) (lf 116559507521576) (lf 34638441930775) (lf 34638441930775)) (lf 14966972615) (lf 1080992019110461608)) (node (node (lf 88255274378863047984037892) (lf 3342667) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 855787295844221082) (lf 139652204838996) (lf 855787295844221082) (lf 855787295844221082)) (lf 104576584825608357357961242) (lf 140203907735787)))) (node (node (node (node (lf 1597573) (lf 9372022478413690945710) (lf 1597573) (lf 1597573)) (node (lf 30239724216359) (lf 3277149) (lf 30239724216359) (lf 30239724216359)) (node (lf 139100906021045) (lf 138553766936676) (lf 139100906021045) (lf 139100906021045)) (lf 68725718605853)) (node (node (lf 139273) (lf 1711436586065690684) (lf 139273) (lf 139273)) (node (lf 102816082649251) (lf 3441023) (lf 102816082649251) (lf 102816082649251)) (lf 6644342851) (lf 12986944728738600452128)) (node (node (lf 101165808402568) (lf 3514795) (lf 101165808402568) (lf 101165808402568)) (node (lf 132503030833321) (lf 1916935) (lf 132503030833321) (lf 132503030833321)) (lf 129207314768067) (lf 131407277777095)) (node (node (lf 12819095703) (lf 3326257) (lf 12819095703) (lf 12819095703)) (node (lf 66524279136309) (lf 136351522422836) (lf 66524279136309) (lf 66524279136309)) (lf 1080987069898653840) (lf 68727060930661))) (node (node (node (lf 1613957) (lf 132507192107185) (lf 1613957) (lf 1613957)) (node (lf 127005338427555) (lf 3375461) (lf 127005338427555) (lf 127005338427555)) (node (lf 69823216705567) (lf 139654889193596) (lf 69823216705567) (lf 69823216705567)) (lf 121510733455517)) (node (node (lf 5570256915) (lf 1720444884832075870) (lf 5570256915) (lf 5570256915)) (node (lf 4094009381) (lf 12214902838) (lf 4094009381) (lf 4094009381)) (lf 55530505183301) (lf 6913040483)) (node (node (lf 120409073885339) (lf 3260687) (lf 120409073885339) (lf 120409073885339)) (node (lf 12148170915) (lf 12482723857) (lf 12148170915) (lf 12148170915)) (lf 14027432139) (lf 66528037642343)) (node (node (lf 2617548835) (lf 3391803) (lf 2617548835) (lf 2617548835)) (node (lf 12416622761) (lf 116560715481146) (lf 12416622761) (lf 12416622761)) (lf 5704818709) (lf 130307900350637))) (node (node (node (lf 368669) (lf 9445818464107210014896) (lf 368669) (lf 368669)) (node (lf 89462576903014139050622984) (lf 3309935) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 140200551866551) (lf 69825498701915)) (node (node (lf 12147925139) (lf 141304359002337) (lf 12147925139) (lf 12147925139)) (node (lf 3288719399) (lf 1917061) (lf 3288719399) (lf 3288719399)) (lf 56629748359235) (lf 1876069)) (node (node (lf 6241394717) (lf 3277083) (lf 6241394717) (lf 6241394717)) (node (lf 11363446580124630417428) (lf 16107044881) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 5302214727) (lf 132506789404901)) (node (node (lf 12013887651) (lf 3227973) (lf 12013887651) (lf 12013887651)) (node (lf 94905178124557991190806554) (lf 16107044936) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 8120967253) (lf 1957999))) (node (node (node (lf 647175) (lf 206716307046456) (lf 647175) (lf 647175)) (node (lf 128105521225897) (lf 3449251) (lf 128105521225897) (lf 128105521225897)) (lf 12685090993) (lf 14967070927)) (node (node (lf 1237139) (lf 17249018081) (lf 1237139) (lf 1237139)) (node (lf 16040452263) (lf 12080701492) (lf 16040452263) (lf 16040452263)) (lf 44535120437257) (lf 128108474179749)) (node (node (lf 2214846487) (lf 3309863) (lf 2214846487) (lf 2214846487)) (node (lf 11437260579666835947542) (lf 126455112319016) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 1712209) (lf 131407546245347)) (node (node (lf 125905424130211) (lf 3227987) (lf 125905424130211) (lf 125905424130211)) (node (lf 1548349) (lf 15705260122) (lf 1548349) (lf 1548349)) (lf 122610379350219) (lf 132507192058063)))) (node (node (node (node (lf 1335443) (lf 62129856946225) (lf 1335443) (lf 1335443)) (node (lf 56628540137507) (lf 3277151) (lf 56628540137507) (lf 56628540137507)) (node (lf 12685058205) (lf 136354877866086) (lf 12685058205) (lf 12685058205)) (lf 68725987057741)) (node (node (lf 1187977) (lf 141304224653533) (lf 1187977) (lf 1187977)) (node (lf 837765199746654370) (lf 57349) (lf 837765199746654370) (lf 837765199746654370)) (lf 6644392003) (lf 123710025113761)) (node (node (lf 50029859676187) (lf 3211529) (lf 50029859676187) (lf 50029859676187)) (node (lf 1466419) (lf 16643981319) (lf 1466419) (lf 1466419)) (lf 1053962173263995074) (lf 127008828350631)) (node (node (lf 1318945) (lf 3473717) (lf 1318945) (lf 1318945)) (node (lf 1405189058262908968) (lf 12214403126) (lf 1405189058262908968) (lf 1405189058262908968)) (lf 6107586627) (lf 68727060930605))) (node (node (node (lf 319495) (lf 141303419363537) (lf 319495) (lf 319495)) (node (lf 8486285992611741450374) (lf 3506533) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 11732696719070832476190) (lf 139103322218709)) (node (node (lf 12013707411) (lf 14093884496544365527102) (lf 12013707411) (lf 12013707411)) (node (lf 11611234469) (lf 1089608) (lf 11611234469) (lf 11611234469)) (lf 97926681079912863791333380) (lf 6913024035)) (node (node (lf 120409073868947) (lf 3490067) (lf 120409073868947) (lf 120409073868947)) (node (lf 12282388627) (lf 14227767313) (lf 12282388627) (lf 12282388627)) (lf 14027432133) (lf 66527500754985)) (node (node (lf 2886000675) (lf 3178813) (lf 2886000675) (lf 2886000675)) (node (lf 136901614280873) (lf 126456320278586) (lf 136901614280873) (lf 136901614280873)) (lf 14765695124) (lf 132507057823949))) (node (node (node (lf 1286289) (lf 9445818463007429755056) (lf 1286289) (lf 1286289)) (node (lf 89464347826477860678582280) (lf 3441009) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 140200551833759) (lf 69825364451407)) (node (node (lf 117110136283283) (lf 17249067257) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449468971) (lf 16644087928) (lf 7449468971) (lf 7449468971)) (lf 13893165251) (lf 59930430971973)) (node (node (lf 10805813403) (lf 3293473) (lf 10805813403) (lf 10805813403)) (node (lf 99517816152213) (lf 16912449553) (lf 99517816152213) (lf 99517816152213)) (lf 7449862223) (lf 132506789404841)) (node (node (lf 29139809902627) (lf 3227975) (lf 29139809902627) (lf 29139809902627)) (node (lf 103916399648939) (lf 119860995244116) (lf 103916399648939) (lf 103916399648939)) (lf 189124053729352) (lf 69826572574799))) (node (node (node (lf 9961593105864873607174) (lf 17181909176) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034123400) (lf 3187075) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 17248526497) (lf 140202699612319)) (node (node (lf 10671546515) (lf 3187075) (lf 10671546515) (lf 10671546515)) (node (lf 62125695688745) (lf 12483354682) (lf 62125695688745) (lf 62125695688745)) (lf 1663051) (lf 1044961022799544484)) (node (node (lf 4228112411) (lf 3424553) (lf 4228112411) (lf 4228112411)) (node (lf 101717107957927) (lf 138549740404776) (lf 101717107957927) (lf 101717107957927)) (lf 62127843418185) (lf 130307900334251)) (node (node (lf 99517413531813) (lf 3424597) (lf 99517413531813) (lf 99517413531813)) (node (lf 68723570860077) (lf 139652607492186) (lf 68723570860077) (lf 68723570860077)) (lf 122060556427466) (lf 140203773485287))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x23cc43d4ceb8842229a674ca551315339e19183fd06a533965498a4299c712e43734ce18d6e1b9266fc79d0f3e017266ec41d00d5332e29d8cca99b71bfc37e85470f8201aa66cc6ff0dfa151c2654cd18ae2334266bc80b0ae2024a66ac29d0f25334e3f6879299a30be40494ccf91b62322648cc911809333629e8604999714f44524cc987c21802663c6c910e133163fd88d51191330e51c8cc1950e29ca65fca631491325e1a98c9383ba1c02648cc97181a324c64887870f120a6c14e8b49161a2b2c65980930ad2144c2b585d3004a030c4384cb388b61a0c4684c979966302c6488c9305360a7414a8b49161a2b2c4458c9717e2145c28a850f004a024c035813f068618ec65d4cb39922324c14d829d052a2d245868acb110a221c6068bf10a2e14542878025012601ac659813f0686116c0b883ee99770fbc0cd860099673244649829b053a2d245868acb110a221c6068bf10a2e32cc0128cb9827e180265bc44507dd327e48a8a3c992b086c1ba4c9199260a6c14a8b49161a2b2c64a8c91181a22144458c0b17e204f409f81370126320c639806b0f1618e42b985fe99233254649829b052a2d245868acb193e302c4438bf1027a04fc09b8cb31922320c03585ff195715243c54c9f992632541f58c9f196e324c64a83eb19561e144384cab99262d24565816507d231cc14d8b0d0f16320c46881391955325665f8c93193e32543038bf1111630344438c0b197232ec44f88c89977327c64a860717e2222c60688871976302a65fcc93193e32543038bf1111630344438c0b0ef632ee46c88a6997332e4456877b11a132e61f28cb7915a1dfc4384c95993e324c14d8295192a2fc44458887181a302c65c8cbb196e32fc46288a8997f324c14a829b192a2fc44438c0b193e222c6068cbb197b23644654cbb8ef623044534cb990de1dfc45388c507dd32de3c5889f119632d61f28870992b2d245868acb0c0a32cc60688851816325431d806a993f324c14d8b49161a0f8c64f8c0d0822302c4438bf10c0e32ce33f867d012532c63658870995f1fbc4654cad92020042655c681012532a638086fb0ece081a650c72d10f5327e64983e3052a2d2456588851116302c5f8841b1951325631c860499272d245658c93192a21bc1f98c9f19423034442888b18162fc420d841919531814651c63900d5328664f8c93192a21bc1f983f516922c34565845b08b23244049878f194e302c4438bf10cfa181a64fcc93192a21bc1f983f516922c345658c97181a116c22c80930a12145464f4c9599262d245868acb192a30346548c910f26328c1f983f106820d0c650802499472c345a48c95181a32a464887930f1a324c5658ca71946302c4438bf10a2a024c22c8c9b07e932a664a8c0d19262d245868acb08b60fc41fa8341068600946518791194e302c4438bf10cfe181a653c41b18e5328e5a48acb0a2e143464fcbf1110e302c20d841900d532566498b49161a2b2c442888b18162fc464a8517192e0fcc64dc3410686009264bc8851816106c64b4c958f2231cc31d860499272d245868acb1926058c64d813d027e320c64e8c91181a221464b8c0b18e6325264ec78d0f260b3c29e806a9937326c649cb49161a2b2c649813f01820d0c099813917e20fb44458887181a302c22c8c73012632542b4856b0ba5326625785c099272d245868acb1906326409e8137192600941a083ed193a1e343c98c730a2a302c0498885193d32665658b0d17e2222c6068c99004a0d0422383ec9933328c0a1816502c22fc44438c0b193230245658b0d1906329c1f68c9d19421e4a653c86106760cd44568ba5171a1e543d687b3072e301c6008743189629cc4888a390dc612bc2e18c6917c1328e5f888871816222c6068acb161a2d24097845b032a064463983ed192a0d0401284a90ba532665658b0d1906329c1a083e7004a324c5f88ca31116221c0ca8c0d1932302a649cb49161a2b2c09e8137190a145c6398793181622146494ca795962c346418b4907da064c64e878d0f2614f46508025194604dc28a806b01260b34652c2f503b5328e5f881431116221c0b28c0d1816234c4544ca196922c3428b851317e2024c4458c9f88b2303264ec19316922c3456582f9012620142b68c0d192a22144458c0b17e204dc6394c9b97e2221c2088c0a9933234c4664c9796922b2c442888b18162fc420c850f00d532565a48b0d15961e443c786d10da6009409f813917e2222c649cc0d1923201c4028092991f24cc646c05d1917240c4934c8991fe0334643c8fd0021321636885170f21320e36886d300493206008805d11fa29fc4924c7f94fe23f263ec37518f729c463cca93134931d663a893098ef27a463aca7f13e131ce3dd87b900d531c628a8c6f8cfa17fa636c33508160fba635c433117131a625c8bce98cf14442564c65843e0884631c01100fe2404540893298c3240c62fc93300fd317644a8c5b92262a2262ccc0917c2315e2ec8bce98ab129c252878a98a708bc049809f01420ec408b4c5181fa173a627c73710ed3136119872698971d0c43b4c4981be1702623c4c70b8131160fa8364988703942e04c4197221cdc5ca4c3f97ca1cdc5f44c3d9876305460f872f185930ee61d8c0f0e6e304a61dc7310e86307261cc033017a05840a0808100d5) (ReplayFast.packedGroup 6 0x2a0c48d8a9118d536d62c88db49a5f10946974df38ff208dc3924df187560e226f5cdeb1bdf190c3e388a49bd735846f54ded836219143564deb914a229c3228d2e9bd3332c28c4de7919223342288cd09bcb1d4c5ec4d4789ca351a6f0c5450995377e2a284d09a7334e46eecddd16da1d1c5e84ddd8ea61d145ba4d399a72304a6eccd8b0f8e1f246ec4ddb9b161f143e18dd9994601ac21288a89b1722944538423194534e65eb874d16f534b632b8bfa9a4b062c0cb8488994718ec6514cf1889a2332553c3c31b151a76210836280031a74556800101d62a9c5508027157a013c3aa85db159206cc6ec8d250b9a045c32983b91a5a2ac24c0c66d0d5124564c0891518a729e443b49e3836634e24d1c0e502251a7600080eb154e2a844f1869d15620f0c4d18397156a173c2e6856f0ce2314c04949a380022af42ec8ac10d3a2ac41e18cf11336244453980eb13c606cc0898001157a038c06c85cf1bb621da48cc9a3123221da34ecabd00021a742ec8ac08d3b0ef44f180eb01ca044c2df869d0b99278e55e89e3000133c6075802d00560d5c6808cf093cf298c4f34ddb954e2a84013872d0e921d3c39e8acd15b22b443618cdb09c607dc0124dd9872603ac6c5c1b3022d314e2248c53071d351e3fb87229a5b0004075802d005600a443b8a7114e629e448d8911122a2a444cd898106ae340412e831f06422ae41088ab5072210b422b8d2c9a1708443954d03859601aa4f1c5db15910dce35a82110e49000656e8a3d15ba342c56e837300020e761c9887e80030dcc56e8001072603ac017802d005600a41ce872d11ee23ac46f88f515922b845728ad91a062ad46b98ab906460ff41ac899b1222278c55e858319f613f2681c3951a8e2ab24a4c0f111290e761c9888081e3347c541400195ba0dcc1c98ab11102000454f8d0301e20e744a48a7f135d340e47a8ad911be2b9447b8ac9072603ac5538aa1004e351c55e804f022a03946f0437395ba0dcc51e4cf186422ae46b98ab4947b0f1c43f437395ba0dcc55e85d514790dce56e8373147b23dc564437381d62b742e68653078e33c455888810e5a00b40158029147a0c841ab89991336237c47a891b12222b9456c8d47152225f455688bb06e6097251ec0eb15ba17342e7856f09aa1cb4017802900022a7c55a80f1129223fc50185df1a06266c4cf8911122a278c51e84fd1bbe362a681c02d00560d5c680831f1572340c1c54d6d952628da678c3c1110221fc0758aa71542009c6ec8ab51ada33c423a811704da013a6ecc3c110fe23d456c88df15ca23dc56488811a8e37741e080eb154e2a8401380e51bb5351e39687670ec237645668ad106e61adc3ec8d471a1d378e6728a369bc317545604ddf8e5a1d743b18dd79bae2b426eecac10baa2af26edc04f0229376639687670ec22b345688d0f0fb228f445c89151531375e6878acc9bab01fc21e89cb926e29544e549c1950227026e9c6c510e1364e2a98d929ba30edc6bb4dcf876e34e248cc91914f9286e53f8a1a9b9b0cd4205836092770edc18d8482921f01fc487893a9b970ff41e94dc990de1e326e3c4a309cd371619083569b870ea44404dc1882e22b26dfc7bf00d536f621088a8930724644c14dbb8f5621626dcc7e3116d25fe53b897e9b6f36c444c4d0f805e00b46874db58f7e217a6c3c7c31b0d36ce2268d3e9b63316c4ce4daf8fb236b635b870c9b571adc3884da98d6e1f64397870e9ae711046b94da784661c926d2ca3912f9368e3408da1901223226cfc8b71a3e28926cec54f0a01366e17a80929b331d8c43d4d978eba21ea6cac3a910fd364e2aa88b69b2326fc2044d8f877621fa6c6ca871335362e2c18ad89b1319942e64a39950e28e26c3c7c500d5361663c897a9b070f144404d23989e1f646914d81922629d24a8ca7f12a135fe45d855f117135f603f812b1266254e54089529af71e5c3978ce09af322dc172843c9aef0c6c2454d75882e0fba6b9c33b071535c653c8cbf0e1d35be264806a9adb0ccc1d4838a9ad724544c04d6990da26645498a649acf19dc28a86069acb19943004d63898616f26b0c7c900d5357e3b083c510f935764a98a811295356e32988b69ab31fd44654d578c8e22926aac8991aa729cc6a8ca871509353e47b887a9a9b19c42e64d4b8ca622ea6a4c44718d9351e51c870f1a8b24445224d438cae22ea6a0c6530b9934fe19983a3071534f633785cc9a1b34344c04d3b8cf6174a69cc31b091934de3eb87249a6b145c3034d338c561802698c919134534be211806a9a5b22ec5724a0194e62a1c4cd8356922f245c5004d2b91d621fa685c8df11d6342a4feca8713f934a61df88809a4f327c4cf4d258b9a19bc3328ae511162b12691c8b91a4329c468fca93152134763cb8acc9a3733945384d19905a345e53a8a7714bd345633c85d2921324240954d138c1e2262688c4d90e19343e35b86e69a1b298c53c4d0b95ca22145704d099542009c683c33f067a00924baca6f12e934161e889b5923626d2681caa71542115422980929a030c8c67fc02d00560d5a67ec3af10fd33ee26a85ce99f31d6443d4cf78f66229a67ac3bb11ea21f24efca6f13bd33ce03f89331206261c1434cc19982266a4c5c421091924264ab890913160a1a678c33307520e32677c75d19db)) (q (ReplayFast.packedGroup 6 0x22da2e5c5cb12223af44c58b651192246c4648e9d1c1f21ec43f83c90edd262e753863f16923af44888b450cae222c4c58b3110fe0e4c1d78b350642383c45d8a9714ee26a41bb8ec381d61732707c0a30142383a75ec8eb1d4f244405280a100be018c32686b11d7a38e47534ea1814a028c3ca8ea110b13a9e48880a50142017c031864d0d623a9c75ec8f716b93ae611687249d4f244402f80630c9a172c5a68b610c12029405086b1168a221c62e8ec28b97244405280a100be018c753864d0d62172c4728b649d2b354c43b45cb9d4e017c031864d0c9e2d145b088871222029405086b10146020c042860911623af45ae8e9516a23ae471c887714e629d45438a77150a2a5c44a88990f2a0fdc47c8b59102a1f6445c8b55085a1b143c584830a32129425485c10212172a75cc73d16793a565ae8b611d2a3afc5984e958b92138c05280a10d623ae45448a7714ea38e474a8ec391f22d6271cce871c722cd275ccaab15de335459c8c9b1d713afe1dc8ebe9d8311a41b04ebf8142027c7424ebd814a028475dc8f70d613ae66e98b549d6f1d643924ea79d4e2cf2759cd2110ed3a9e7538b5d1d662d2431f85d916813ad627185c89d67176c5ae4ea98bb62d22753cea71d522d52758ca99105a3abe5318a609d53020c0308aab010a018c3d986c50f1a1e2c28c8023094a0a7c74b8ca89d4f2444041806100be2aac577808500c63a9c7588eaf16ba3acc75a8eb7102a1d6437d86fd10f63aa4474864b098e1464438879119360a7a75bc8d3114e21fc23188cc9d6b020c04288131022234c67c4eb38106021444f87b319f22042758c083010a1b1436188109d5f38d4756c63f1cc53aae19c88709d5302140318023039614643c84ea7922202940508ea716ba398c47686b09d4f1ef405280a311ce1d8c42f4ea58d86080c3ad86fe9d471ecc5aa498b814602841dd898a926b24d403f49e98eae1bea492c05d124a29fc4f485009d431fb45aa4e9f8fae216a74ec7ff16a93a6e46c8cf0945728b45154e998d8a3a5e19a88709d2b3a5443b4e81804204fc70c4e7194e6313a734c517190a0fac3034e678142027c1e08e849c9307743724e3d8f2a1bf266ac88907fa226263fc21b06f1246e3f78b549227004463f895892233354489891110fe2d72488ccd51c7a2cd47338e6916c22d9472486530c123a1c488491399aa38f459a8e671cd22d845b28e490ca618241c983c716ba2446442891116b231744898b4c9223221405280a31ce21cb443b8a7114e6246c4888a91150a22dc44a87d70f2a216a738c885014a028c7404c5d98961e5c62e4913910a029405180a115de2aac74b891b152222dc45d87d7085a10cc59c848907ee102c44c8b31150a2a241908911122629cc4ce887706aa1cb4064885d0b822d642638c9b1ce13a5e44280a5014629c45418877112a1cb43ca885f16b23a563a78b3c9d2722dc72087129c0f1adc7034e8b99ca2a0a66ace3d1cce39a43298609010a020434d86850bee17e47458cd516b93a464128e75952238be5498a5a99ab2cd45b28b61110a23d45ac8e7510f20f141dd846f08f22cc466a8a9112362a0c44c889507fa1e543cb8b39169a2d541f786c51c5e1bf266acb3501062bbc45b88bb0fae1f642198b5516a22ce4365872519aa08f273acb5916ca2d8444288811d222254541891b152222ec73a842d086631b459c4e9196b2021404187950f2e2d345aa87590d8a3a3e40a878a9d1b0cd41f74e8b8d36398a744c42d07ee120a743c0a1013e0e4c1cb8b311d0b039408c4e8381e22262740c85f10ba1e543eb8e7f912a39f607888b69cf7317443b4e798e9e21da731ce63169139de2208b389ceb2d8444280a30142018402f88b711761f5c3ec842d16aa2d4424186cb0f2610ac739c3df10e139c63ec8b5519622d42737cd51144d39b6050809f1cd703f41da81169cd3392404280810c6a18fc3424e6780be018c33786790c9a2d2472f8e6596ba398e2ed8b3c9cc31b4c66a4cfb81d633ea711c4d51c45397e4698a3c9933032464c4e5d914e1e543744e5b81be0d9a6b6c1e919c126966b689a49c9b39345a44e5983d21b9a72bc78507e939267248e539ca62d2272ac249104d394e7268b409ca31d6440a4e4f8f2a1b8a726c5d51679392e10d870e9c931a6c71a8a3d16b9351610d886d0e1e35145334e4786ea391654b8e4394ee26a2720ca971c7f29dc5234e3d8142027c71dc0fd075a045a71cc0a1013e0e4c7184e378d961e2a71acb411c67176459e4e3181fa045a717c061155607341034e2d8d8a2d52641cc8316a938ae1998e298d8621c2713c3f7113138960ec88709c471f5c3864e21877e21f270fccc30dc9387611c872a9c3718bc4544e198a36181a70bc0a3013e1cb43a5828116591b5636a887098b7316c51d4e1587520ccc1b04e138b062092708c583105d383e21684330912104459c4e0d87461232705c6090b85382625b86e29c0f086c3884cad866e0ce4012490195022402481c903096a32b2647cc8f00fd381619083769c07194c3004e01924a017262ecc5d14e9321e25c86e298c3318449348ff91fe321a6ffc07f0fce24e45108a569bfb185430b805c9bf729fc4f44df9894a14e42684df783920e0c1b24d5791de37dc69787c31aad37de45488a70c92361a6fac8851132) (ReplayFast.packedGroup 6 0x2c1455387970f3e2f8c7a38b8906420e5c43b8a7314f229d45438a6314ee2a144cd8a6714c22a5c45c88b7087210ec2f28f8d05fa20b42bd807f126624dc5408a55124e287c66f8663080a37f444c45e58ca61e5c5f18795167e2b045a08ac307ee103c2068899125a0d4c0358609037a077443687030bca14e42ff8bde954f09e47c58bef10323d1444888fb1e4e22145f58f3317422c1c5a08aa705fa0c3c4138a5f14b629dc5498a4714ea2a4443b88b9116e0e5c1b6865317123d1c5f18f2117ca3e3e2e485cd09ca03ec0494aa7910a2e845538f8c9e4f2c1c5a08ac30fae1f645f28be70d961c8c39284e509c608c41168093004a19c40d5813901fe067213ccf4517d62f2c13c8e9d97da23c47c3492d8f3e22641a9835503de056c4b7892d19bd326e02e892d944224b2553c3f708fe225c7938e949493360443b42799e8a3e2c5f78891103223ec64d888517d63ccc5d08b0716822b0c52482fd061e0c54240847d04f23a743ad8be30f2e209c52f8a5d14b629dc5438a9314ea2a145488c4b112a22dc1cb86090ca62e2455381190d56038407d806b0b16024a74ec8851e8a2fac40c8f3317422b0c3b58f4717120e5c43b8a7914ea298c53b8aa70232298454b8e9d105a22dc07485770ca605bc3554a499e8a3e2c5f78891103223ec64d888517d63ccc5d08247167e2b047c683f7081611fc5c48f27064221dc5398a79150e298c542899b1492225c44c835306aa1e5c3cf815b17c6337c3ad892917ca29bc7a6896d03dd326e5838b4115861f5c3ec8be517ce1b2c7398f8d061e09a439584e509c6024c64d8f2907de0a7409c80249ce72d04561840f1ce632727c6c1b309053e2e7a28beb179623947c34f8997963e1e2ed8be09f0b183c5ef4f8390ae150c42e4f819e8e2e22514ca6114c628a27a2cf451eed3dfe53b8a3b148e1b8c2748dae9eef0f1443f4f2d9e5a20927a2cf77078a2f2c46f88f511d623dc5f78be917da2f842c18f4511021d845f24f7d81d60de27a2cf451ef72f8c7bcc76711013d164428797104a297c52d8a771526291c5488daf09aa3d127bbc3c516822b0c3eb8f771ef22fa43b4831b10ae121442e840f081a150c0354f798fae232c5f787d91abe2f927bbc7d7160e2b0c46f88f517de2fa43ec8be517ce1d84365872309c6326c4384f7589361c327b9c1b109113dc644288969edf1adc5f149d98cca1722295c4910a55240648080108a57209c41283030a56265425e8a2113b13db638980eb1ed713542e84c8b8606017464589909b9337241f649d794de275a7b4c2d905ae0dd27b3c29b07d93d96064835493ab2a044ea4f638f2a1e5c5f68f618822229a7afc4111e1a22aa7aec0bd02c203a27adc1cb041915562aa882e9eb3074c0e883ec9eaf13543914f55910e183c44a4f53857e0fb27a8c7d711a11a8635084829e9f1fb45f34f4d843e1afc38749cb8fb61f7403f89cb087d31d62c38c7500fd3d2e14e83ec9e930cd41f64f478406373274ec3431d393d1645b8f438ca617227a0c1ad02313cfe33c88d09e7b37345c44f3b8ed221f279cc76710f93cde1fb88969e6b1e5c44b4f33875638be07e8d72948738bc5214f318a2612b2797c8271e5b225c795cd5114b93ca61fa83ed02c63272793c393072e2e2420584829b7f1e543c647cd8f8236fa3e5c7cb00d21f32792c39708822e82791c6e50dd21ae425e4f218d6e1f643874f1f84660e2278ec32908660f4a78dc23907213c6603380650f9d3c5e31a88a91e2b18042ff82cf02c6332c0354f13832e066c2e64e919d2231aa788ccc106a53c3e324864700d53c36321864500d53c2e39888771a361c42784c44b01f20e2a66cccd9006e1bfa783c5430b253c16533886c9e0707dc37e4d9b808e366a780c7fd08b2232a77fc033006e170277ecbb71df72ed477cc5d517753bde3418ef5919a065c2e64ef38ed221ea778c32306422e72777c1e91dd235b2776cb2101253bae35b8c1a9b4b369412e493194fe24c2774cd2706a53b9e252851a9bc71c346f186e29dcb00cc01b85c29dc7111c4684a5194fe2942770c32306a53b7646988c89db3221444a4ed78e5e1b8a656caab15de32b26ddc0a501461fb46dd49ff94ee27fa769c3eb10e13b363ff88c89d971d1444a8ebb98b61b9271aca771475320e7658a989353172c4d48635168218bc72649a99d9a2cd45b08e3516ba2444030805f0c1217340758ebb1da62cc46418ed7167210ac66a8a8914ee26a476c8b651dba10b476fc8df11993b76190837707263b6e46f887e9db32ce466a8a8914ee26a459a8321014602840418081116210cc23083770726120a76bc5cb122217342e480a301422aac5778c9b0952128c30385c107c20f9c0848482990724442e68aab15de03dc6414ed591ea365a769cebb1c6a399c5ae4ed191be2322767c8f51b1d3aee4888e3516ba0294050805f00c63aec3284ecd9c6a39b45ae4e598d6e1cd472c4e8b910a1e5c6d78e8b1129279653b89e49c6b38d42e5862b1cc526b64e889ac9d9732fc3864ec996a21b2c5aa4ec7818a0502683caab15de341a762c33310e1321e35b8797190d3af619d88709d5b1f5c3c64ea78786120a74ec0c107dd320e64188708b97244405280a100be018c2e5864b0c9e23c435845cb8b962d747568ea6931707a41ab491b9a42))) (q (q (ReplayFast.packedGroup 6 0x334a183c09b060d068604c81a081a300ac0684c6b911a31aa181c09b060507c601681f083db00b40f641ef805a07ba079c03d01e5089601f8224844700fc1114227807e089a26ec04109b912fe01784be897b00bc25e44c1805e13022c2c09d0b090136014804c809700a402540d38056034a2c4c09d0b11161e04e85869e77221445c4f25857e3d6a783c8eb1ec13bce1dd8dcc9dcf0edc7a34e73814a3c1a6ddc7571b75371e0248dc69bc300dc6f04ddf806e377a273c04909cd133e01b84ce809f010c0274597814a165a2c9c0a50b251656052859481d300cc074431d81460c72668c04919a1090e0238242847b011c11e44cb806e132a107c035041d09060238240848b011c122423f808e08fa268c03709a1133601b84cc89a700dc269420d806a0832104c0350411082e01a820a840f00d41034df980663d72542c5391dcd25a601b8df891fb1adc35e86bf002207bc47e8a7f12d129d619d8f1e94cf14543c84a618cee17fa523c8f51e7509e6523827917c114ae272872a84f314ac13c8b071682110c2228f4f0125291e7398f948a5714ac5f28a6104f22c1c5a08443088a024c5238be10b1e3bcc5f58a6708da19b43584a679e4a2c1c5a0827908861114049858f0636111c5f7842d1e7a299c7b1887714ea29dc54b88b9110a2fb42088a849ec72d04561872d0e6217943e68be29e4b09e47928b89081606cc6e74a6796822b0c3eb8a6710b53cf62078f2183621232523c3c3148d39263d688a6948f291c7ca4c3f835a1232523c52b14c23cea51dc5730aca21722f2c8570ace217a295cbe504f2111c5f78be90fb229842168e7317d614ac5f085e50726118c6278a7514ee2a5c45c8885150a2fb22f2cc3f17ca09e42238bef17d21f6421685e517da10445238be30d6e2a1454b8a77147629d46278f2517123d8c7248dcc950b22e44458e1b17bd179613c844717de1f642208ba1085a221445c85e5152e29dc53a8c4f1e4a3e045c48be3081606cc3cb848d05fa209a295c3c317ca2fa47398beb187e09e42238bef0fb229842958bed0822291c5f186b71ec6229c4548a8514ee28ec53a86e5189e07747928f3c950b2d045618a5f104e0bf45f3848d02d631ca523c279088e2fbc5838b41088611140498441174210b47c08f208a5709e42238bef0fb211045d0842d048e2cfc56088851172179454b8a9514ee2a1c51d8a4714ea2a14627852b1f022f8a739ca611eed13a6274882494c339cc5f08279160e2d042218445012629847a7cb07168219b47c74e739ce63e5279cc5150d9620043c54e7384f211bc5308a638ec22202530c27908d211045d0844717de2c1c5a08443088a024c2168a6117d6298c5f18f811ce63c865f28b4115862fa461f87d910ee29d453b8a97117222144458be717da2f7c36287b30a2a1e4445682951945298e5308beb14c639ce47c8f8894c72f9435b8a6117d61cc413c846f08822e842238bef085a2fa43ec8bcb0bb62f844788bed110a1e5c45c85e5152e3dfc4124a6197ca09e423784411742111c5f7842d048e2cfc56088f511d623dc5f48bed17c21f6444288b9152e2a5454c8a77150e298c51d8a47150a29847bd852b910a1f643978f210d6e1e5c6708daf044220943718897056e160c295427997963ce45f28f8704f239cc5f5874f1e9d3ce613c87390e7a1ccc5f48beb17c60f1447a8f389e9f3d3c5f44f978ef61bf27c3c2790e5a2d045618f8717963e5c5f28d5f17d61d3c3a48be917c60c6c42b86c310ba1f3420784890362351c7834f9784f21cb45a08ac30e721cf43998be917d62f8c18d8857078a1f3420784849f271e043024f8784f239cc5f58bcb0e9e3e1a7c0c393072e3e024ceca7713393d7e10086fc9e8b057c2434f338f6a1e2c29c86fa9d3b1cb44404e7384f21cb46c14cdf832a0fba630c5910d5d299e5f38a1f8f5e1ec40354279878609e24cdcc73114d24ce14a83ec924f22143ef87e114ce2a9c6308e9c84f309e47cb8be1124e2fa418d8f26924f3e5c5f08f4517d63e6c13c8f3317422f2c59f8ac1160a2d045618f9317120e5c43b8a7314f229d45438a6314ee2a144cd8a61152e39cc7cf82fd062a20b4413857b0f2a249c7af8bec924f0e5c1908885117210e421d807f12662a044938a1f19bd3e7e7cb8be104f23c9e0d9848a9ce73e5c5f0827916822b0c5f38e73062a3c9c5f684111e1a121c45581b118e53c9e7cb8be11f262e247398315061e3e6c3ec8be51e662e847a28beb072e21dc5398a87150a09e47cf879717c61d6c7934f9f910a1f645838b411586225c1fb8487036206ac0358f9f012539ce7cd87d917ca2f9c36587d704f239cc2424f9f97ca162c3eb8be70a1219b42728574926324c403f4a67910a2a9c7c88a669f3b0b0c1504f9b97de09e47cb8be11f3319bc4664f979e8a3e565f585db17953e4e7a28beb04f22f2c20584870bb606cc5f042799e8a2fac5e582791f0f2fa447c8f869f2318847c5c40511313a7644b8895080a100c30f805c9bfb0b941718374954f10ec548c65d117509e61e1827894cf318466f4a1f880a2264496c15b06a909e67a28beb179609e474e45e594be296c53b8a93148e29d4548887711720e5c1b68b891e423d1c5f1427984f23e2c5f788191e8a224447d8f270d0e22145f58f3317422f2c1238b3f1582) (ReplayFast.packedGroup 6 0xb341035053957e176c80f50518b7a22bc2648d2ea09f0eb4826c0fd0715412e1fc81e506a54126130825f036e089a6f4cb49180a1ecc6f48f0f1149411e2d0859f024a318a822c3af173d410e612858317a937a63e486c5114e0b2c16087010f1a1e44263856d1bd124964fb85ed0bde1af4291854f02462492820c6c50f661e2c45288a7199605c4325503f9f6a10cc1ca821b207b39147f6503b8ec61bf281cc433192940de1e38882a06b0e5464a503388660dda818ca95116d2afe5ea8abf167a402a817cc2516b22b6c8054ad395a62d448058c1aa05b038c2e2502b898e12b2814c6c30df5409e2b18592a04b2b3c811cb4d20163042810c437086a323a80fcadf16ba402c613501da0162fda80dd00b172540660938c80a02f402c5bc5015928a24a2809cae716ca402c615500f8866403c5d55011816217d2807cab7166a402a806cc052017400c3248647201331cc69788a6a00f0c8c5065005911a223c5ff5003914a22a42128c72a003253449a4fff867a08fa7fecfb5141a2a527fdcccb095a151c2a288a49ff30684486895c9fef1adc5064ff592b606827f9c9eb0a013fc67f8839907362e0a7f8cb67072e2da27f7c88d11162ee27f6c32906e93fae147878e9fd3170425185ce9fcf30243078bfa9fcb1a04341801c9fc73efc25585ce9fc30a747944fdf8b0215f46474fdd81ce107c1b14fdb96e6176c5b64fd9973e3ed45da4fd7981a183c5ff4fd598321d2c5c04fd38f9a01ac26487009fa30bcc17b81da9f9f08dc3954fcd975e2f147da8c349f970a7450f878c9f93287c3c54fc7812215ac7e2c79315760a7a7e1c88917813f062b7856b09593efe02480450b9d3ef64438bf69f7730143078bf69f733ed45d54fb7832a05027cdcf9b18493ed621988ba9c0f30645c08c231c0e2eca7d9c5730d0a02340cc88150e2e173a7d8c6d31f5f0cdc4384fad9072210c3c54fab911222145e44fa98da221c27d3c6cd0e453e961b18369066e08227d1c09f009d3e862e085bf0a8a19340b58f9f809e04627cdc79718213e3e36284c70a2e170c3c58abb0c0a1ed461c4f8796fa2f145cb8eef18293d767828f5d0f2e30043078bf29f03008c0eb85190f253d6e36886d300492a867a78aa11eb622527bfcf630c9a16f27bdc037098e37aa7b1c5c102de16f257dc9110c662bea7b0c10107153d767828f5b912e0ff45c6860f17153d3e443888917713d1e18e82c91e7b0af43c64f25894a130c5904f059112335444a8797171d3bbe1fe88890f2e2c1c6d888969bd70d140228047071d36be3028b211653019c0a04b258092011c3954b218f162aec3ea4b1d975e29a40e8838896331e3458ac7011557072c5554b118ea221da586c6c50f1a1bf40eb8aaa960f07a46734b038faa2bfe2a385490b892bee2fb8637157601aa57bc36506c60b2c1044af38a2e143c2fb84cd0b792a865508bb9110e2252577cb9f067a0cfc51a4aed8a2e12b255dc78b05861e4a555c2bf040d2a865dd860f17712a4e0f38ce094531a5c514882e950f1cd47774a8191e237aa53fc72f1b5d009656d802494ef2b0c53f4a6f956e29da536cae314dd29ae5658a6c94d32b7c5354a6595ce29a252acad714c928d655f8a5494672acc51a4a3195a628ca517cacf146128b65578a2e94432aec5164a15955628824e7caa91429010e018804280732a8c01c4027804e273a049c0351e49013e018804e809b025c026404b812e012a026c03b0099012e01d804a803b0074049401b8036024a00cc0190125009658e802494ff2c1c0124a7795f60092537cb25004929b6586802494d72c840124a6996520092532cb19004929565818024946b2bdc0124a33962a0092518cb11004928be5798024945b2bfc0124a2195de009250acaed004902260448024810f021c012404980920092023c0470049010e0218024807300e401249cf95420092045c08b00490116022802480bb273c02e4011939e00424cbc9cf132d25e64e7897880ff288403f490b9442242a4afca2112bd248e510892292cb29544b2492b94aa24aa486ca551219241e52a890692c729bc4b1493f94de24fa482ca6f120928165378a0492db29bc4b6494d94de25324a2ca6f12892486537892094232a0450a49eb950227aa4c3ca81130d25ae540896a92872a044a149c794fe271a4c2ca7f130925c653f897093ef29dc4fb493d94ee24f2506ca871e09128654384a0838f2a1c0e34a0b950e28324dbca87136d274e54989d2926f2a4c49b49d19526282a49cc9d1127126f64e889bc817328b405c49f9945a2842436ca6d10d927de534886c93a72994436496794d621b2360ca350d81259651886c092c728bc360496194661b022d1c9f90b4524fe4fb85a28943274c25041c792c6071a49ec965038d24e64b381c6926f25840e340b9927e02e2497c93d017101fe49c807e925724dc03f405d925e0172494c92900b92436495805c80232434008490b92160042483c9070021241648280109d171cbc74549cb8fb2272a765c7971d95378e35b8de298cb00fc6324c878e72321a6f3c0491bcd376e4778dda91fb00b447e4f0b8d6e3c2a799c6c51e6537de19e8df69e370cf478d4f09875a3c226bac3351ae935b639a8d6c9be71b3c6f94ded91e237b266bc04919ad03be01e80ee860b026c1824cd38d96)) (q (ReplayFast.packedGroup 6 0x36e412b81c3044d1b666468c9b121a25cc4c88c5f149a255c6dc87df02560c143d2800b03d21b641138258a1ff0c8c8258355121a02ac4ab812a89f72a5c4dc8cd50c3e0ff444b8f91086a0c8c34484fb07aa0abc64d890d131a0a1c87ec00b001e168a27dc435086610dc05b812b12aa255c4908975127e24ac486800f1b72079482582b5044e267c6b5825784b2095c27d804ca1f728f461a4e3d86460ff43f087e505be301c6028c0307a21b2c3ae89b9137a26745478ee1160e225c0ee8e3d180143e64c68286a1ef0c8c5448a83133a27dc4da83d307a20714143805703ca04ac87ac0cd06b143be19183fd21e635fc54b8a95133a35444db90ad209633541e9862321de254470050f386460ff4495893112ae43cc66a88970c4618947008d05a0960abc6828998a1e70c8c5448a83133a26d487783d2a1cb2dcc19183fd18120e6c48c8c0121e229cc5388d51136e347c44b83d111721e5414187d721ca1e3460250f1981242145b950c1819e0d62807c65b0cba194c807861b19aa2a244ce85e307fa175c58f8b5b18be254c8778395218143be19190ad06aa033409550e3947a432487150ed87360c8c1fe8a731aa236344db8cd5112e41f477090ad06aa14d40ef80cd1c0225444c2812b1d470a1c1ea438387960e0c7518b31173243b478b8b88a1db42245c650eb972a1f645c850e99152229c3e48ca2a1cf27ac62f4903a1be274c373832f1205437e35d86b912013a8e1c18ea321be302a872c6c51809288e4878a230cc5438e62b8c08a1c340040c28376a1bf2d245659009180943762cd859d1201436e36286fca07b22343b18759185e30843ec821b207a22e286cc1d1053d435e4cc8d8d1a3e22ec32985cd2196435607e8bb0a197269c54a83771bd222ea751d0cb1d45434e4e98a370dc9434619e833f14c9433e86682390ba619dc85450cd8472139485450cb947a43262eb90c4a18f025c04d8260a18b17545ec50c386ee2eba85dc2db05c60962455d0bb115540061bb8dfd200203ba860d05f175d42fe2578700a17b0fdc4544e6d9cda2cd285dc3f707a642e608d8600a16f1b2c3c650b589721ba2859c3c7090942c6413882505fe3f7a857c6d305261e32856c32307f6033c1aa4ea3870628f4751905ca157063c24450a9803a006402350a786aa05341e950558dfe1bec0e49054a14b254c4c3828707aa428e055812aa143084412c50238d861eac811509f8d8a1edc380508d8d86408e3ab86fc9d473a8c846501783421a5a751d0171d460e6c80f4ea3a02e18d445483f7114a3b9480f891920463a8c6ec50238c6a3b94811491983d21d2c48c8ee0a13b05b42df509b83d21ba284cd097152d405e31a8ee5165a405a84bc99d212b0d54849c0c90b7d424661787d9184118a602e8a190c51423e16f8d7c9e2b22a478a88a4a11b2b0c5a08be72013400c31c863b2011422e2b58a84a10342041e94f178c6a22a445282cf1dca3c5c291816d00d6332c30280bd1f6d148e31a85be87070e0c2918b8d171242262ea8b868a470e0c2918a3d18b1421e6988a7d210b21dc3aa8bcea1071fb43915081937a2a7283fc7590ec6404e60187d9180d148e1c1852317de28f430ec5d71869148e1c190050a46404c32b85d717bd186630e8619191941f61cd904b8646412a809c5d7202541061ab85b190ce16c43735013a0260e6c5ef8bed20ea29cc5388a391b1a282c68f88bb116e410483e8be2a0831f5c8208be6a0fb2b0c5a0839b03d21d2c77083f7079a2f9c80188a70c121e542f788670dc941d643b875517952b4e19f88708a472b4c802852320ea195c83dca3d17f541e63ec8c6a892f125c25f50779a4e0d5a83ad005117610b41e58a3d15be3f3407e83ad07160e3c19e833f008e41ce2e785cd09c6137c342808d047d41be67e8ba08a472a6c5158a9514162a5c19183cb147a2fac56e8b1f17f61664305865713ee17bc2f686b50246049c09284ff0a46305461390410f66229c452879102e20b04179864b053e15140e587008a47127c35d89010022256c4f781a10d2e148c6ce506d97be41ae2ea8bcca0d3166c2ce88fea0371d34671491392260682809cb6f147a403e2eb8b7ca01b03f40894e5d8baa2db21c1c38318162d24565900c9bd3194c761438387062acc598901b1731365e2d089048707404c6f4900520da0e0c8078d9703d20e6c191874b10ee29cc6c6835314e2347c45d83cd1cba2ff46c683570192282c2df90610c12219c2f74e5d83d20e6c6c6835307ee1d2c6c68357019228e42e084af1cb940763d3805d149d0e0e1c1900fa04a305a1c1cd9707061cb43a3906b10f641a26cbc657158e2d1480e8bfc87074014837838315a728f46194383a03e401456981e9064621ec6cb887f07062a5445d8cfd201d0e0e1c98d8d20c20d5c35a80c90b7e170432384cd0046128c7f485c903323ecc342872b01220e0c11e506fa07e41bc619907199fa2ec2837d01f0d6e07a4191887f0726418454a88bb075e403a836cb7f165a2abc80b506b90f630ca834ceff16ba355c6165067969e2c4c647506583d24182831c75517a1404e8098c36a0c328e46c686e719320d5a82fc0fd0b99414e2cf8a0c9bd3414c6058acb1bd1246e48d8876a0a728f4829905da0b230ca82dc8770eaa2f6a82cc5db17b5415e37f86fb20ab) (ReplayFast.packedGroup 6 0x10cc216913706460ff444883cb09f6183c32b8cd515122a0c4ce8d1f06aa2c1c0648aef175e3f661d685bf0b8215143268fa302d60462577c5db0e132f442e084c71fb22bbc82744fb886a10dc19183fd16122d0c5fd913f15122a0c546899d1b0226d468f8a2b1dc2412c1aa887703be13ec3a880590c42054c0a6870907a944fe2198ba3158e10b466a913d8c120eb47fa513786460ff489b913b158a2c245a18bdf0c36335454189b51a3e0f4445c88bb1afe0b7c32e90f2a277183c32b8cd5227303c445d4d2d8c3633545418d1f0bae34b445d5137947a44c289acbe50fb22fa2899c50113de01745748010a2633e5421a843706460ff430d8cd50bae2a245418bfb15ba2c7c5ad899d13a2347c32b85991dc20d5445b85ed13ee077c0668559093e318a0bec17d016204aa897c3fd06460d54064912d99aa44ae30485be9213242487dcc0d1c7a43ea88fc21b0e25438e35b87350dcd41be0bf90fe9c7b176c5ee4d0985ba0a1a484d0e30bc60f2c1c18fab12122dcc684906f1afb2d1c5648b0b06460ff488f8c091a0a2a24541899d136a347c1aa83d3117222ec6bf814d015638f40c08d7c9a0b0c8c1fe8cd5112e14d46828a1702a2056c1e9912586aa26744dc511f97c22d1c564832307fa259488f8a83136a347c1e981811175447e19183fd19aa225c30485351a0a425c50b89b9210b05441e94d099a1241be1cd8a3d181134262198ba5086e259450cccfd1811285e313890d142d25964b28a1395123604842496597c20ff448c8b4715920c8c66a88970c12425c4dc896502b6421c1aa49658a6a0c8c1fe86271426286450b895100ba412c15789991a620f5453e812b10ee002c00680b70e7e25944e94909a1c6178c1c183cb1f563424484906f0726449445d8a951aa23354304911f22530e4c5b78aaf165a3fc482f8ff50cf619dc224801d0032449e00d8a2ca24b0e4c88d911f90fe2df288dcd691fe141be5568b2b06460ff4853906f11762a5c54a899d1aa226dc770835519aa0f4c1e882ab037202ac30f8c9b121a26344ab911b025541be8538af116560c8c1fe865d0cb644645448a83133a26d468f835507a60f4445c80ab211d24261e58fab20de24241c983950736447c45d8a951aa23354304887f1ddb3bb45d7512386b202ac0684eed96ba2b7c82f8ff50cf619dc2248eeca243006c534511f90fe44766b48bae921341bc2f1832307fa429c484909986460ff466a86092232426445d51138cba0ff444b8d0519aa187c853832322262434002803d15f2255c1bb812b134e26dc1e950a786460ff485346d98bc60c8c1fe86d912132a24541899d136a347c770904b06aa0f4c1e888b91176077c05582df0cba242236cc5e306460ff466a88970c3e341436c911911762a5c54a899d136e33fc77083d307a238040ef90ff130a446e03c8286a2331a2466a506f9f2a44641ca906ea2330c8c1fe8cfd1742445c853cf9115122a0c4ce89b5214d445e59f8ac10bc60c8c1fe911711762a5c54a899d1c8635444db837719aa0f4c0be861f21fd445e5828b3f1582178c1919113222b354486551138cb6197419183fd19aa225c30f8d05191a326c62f8a4d222622e454b8a95133a26dc87f83d2a2270c8c1fe82df0fc20f443d289b9133a2c1a682c3231a09405680a80d09a1310cc684911196d23f6c67e8b7ca20b06e415582869a13438c1e583831f5634241c9887f2209443e0648358a21b143c266510998b6225a882c38307963eac8718d0907360e4c219842d17d62ebc6b491051506347c45b9107a20e4422885c6c50e0144265d78adf1fe9441e3eb8adf20be03f41c5886f15f6309a882cbeb08662ebc56f842d19aa440e3048ff4a203424c1ac50f983ca0d627fac0fd0716173c1c7833d067e16f425180469ad3194c82f4d09947a070a4b1c3fd133a3b840ef8b0706460d548258cff086a10dc66a8f910c3e43fc48689291c02251c4c2893101a2003405789f7050e0f544de8a9d1b72258a63ac1df050d15e682f8ba083871b641fe832303862a244ce835501923b840ef904b151a28ac5418d1f136a360421a8433086e178c2bc88770bb613ec3a880590c42054c0a683d516021c262ed87090d2e364c63a47098cb633ca2bccbaf1f460eb407e811489f7176c58083fd1512267477081df06460d548258cff151a28ac5418d1f136a10d421b85790c3e13ea2bcc435086e15e4646895b18be068432d8d930d2d15e621a843706460ff44bc87090af21a5c8528ff492f310d421b832307fa196c384d0a518bd070e19183fd19aa3e44304861f0db2070c4ce8d8119fe3b848258355160e077c64d890d0192251c49180d1001a02bc38489f6924716fc5f5470990ee1cfc4b046d996b61b062ed8b3a89f743fc64d90f907a9070e66a8609086610b41fe83cb09f6070c58f8b0515f224641d680fd161e0e2c19e833f1ef616f227dcadd15822ad448c83ad01fa2b341c58d0904af131c2de41c3952e26e466a861f07fa225c7c88435086e178c19184fb0d1222dc0e183d5055e323464d8c5f131a29343ef82870f4a07146b48b06838722dc21a8433086e0c8c1fe90ff133e26646b589d30db207943d182b5038604ac005800d0e1236e44b086c1124625e411382568e1301fc49a896112421c2412b41c392aa255c49089751256)))) (q (q (q (ReplayFast.packedGroup 6 0x2abc5968ff10726223445d88b7085a1f5c07e905f1fea0e2c31b85f710de3f245bc44fb9fb6175c7ca870909f62a546a88cd50c1e1ea227dcfdb0bae13ec7ca4aef9aa633520e1c88d226243240e144fb8e1213ec32b87a9a2821b662d2888d0386429c2d2888d03861b6227dc5a507fa2464446832307963ed445d842d038613ec3078cd5151226741aa80c915dd1c261c18709152e36043d48c0b16e630241cd88770ea223bc603457d8afa140281fc7011bcb2aac3c8491395561bf23d4c7090f52244c63dd0c517d5244e54b8d8122a20e6c2eb90748f53223419183cb0f5231ec5be8c3322d245923d4c70915323abc44683230706416c63d8b7d18662fec6f28c1f207e2ebc4778c2d0f521cec3ec8301105a160c5ec47a996b62c7c56e8c3315323abc54a8a0b136e2a5c71f888d185a1cec3ec917b141a30e44898c270d6e1afc35e86090c1a30547008c9b22ba23fc52687a907ee049c858843707a545ee433870d124b13546284913953628ac54a8a0b152e22345068c390bde249435f86bd024e049448986969bcb0e0c4778adf16fa2a647578a9713ca390c4ce832307060f2c6168de522f63e8c5ec858322c62ebc219837506ee03ac2e685cf09aa15bc2718685031e044406480d906ae29a40ee81e90492092c3678c15105e13f43ca90bea2c70eb407e9163222145ee56f8b7d07260e545d780fd22223e8c8b1c475022d30e63088c38931703244c54c7ba0b23f6c3848a971b0231ec1c1505b8e122a5c6c0916316fe30cc1cd905aa2c71c2454b89e51c86267419183830c6a458c5be88ef185a45ec5d78433072a0ddc1ba80eb17b2160c3a985cf0b7e16f426a80c9095e13f41258356a2f70f2c8bd46298a6a18a28b1d1631fb545ee31a85bf01b2038c2de8ee520be19dc07e85cf094645ec0245163952e360463dc39b10ee176c3a891628e130c8c3848c0b16e630241cd917d0ca6417c5d291610b9a2f3c075875506ee31ec43b5189867a461e3698870a3030cf4663517d96922b2c446838307963ed445d88b7174a10b44778c070fb245f46014c39824617ba293c5ef0a4e17d2384c88d07060f2c61c88bb116e10b43848c3315be2d747e688ef185a1f6460f917d875a45ce69d911098b30c8c6c68a0b06b2034400681270a0217d2384c88d18723ed462c83830e1223ec5d883ad20be22347da8bb115c622ec21683cb222222347da8bb116c22b8c45b87d7117610b407e8ff5071618dc2fb886f1f9230a2384c88d187222dc45d842d1f6a0e0c1e5870916d223bc5bd87d916ee0eb45579111155e2cb469d516d832a181289ec1990b9d1c2662c888d187222ec21688b71f6a0f2c1cd917d0ea21f7c43b8a7314f636345158d0120fa45b48c185db1dfe1c241fd913d23022cca89ec435086e10b48a3892b12ba45cc8c2913d17451c261cd888d117610b47da8323079624641aa80c90e1146167ef9016a3072a8c57c9181875a44428b6c39b0ea221dc5398d8d064618d477285db0b7a16fc064835506ae0fdc0f488ad17a2151c8b6517da2fa0e0a8bfc1a1125625728bec5db22c545ee7db833d0c0a21c43698a84a2f308ec3955177a0be2e7a8bad05f166545ce7ef8c8d0342183434b5171a0be2be28b7c235071145b659e8bd51a5e457261ccc590ca6195c61c8c3317f62b7c5ae86350bfe1804613850f0a2e34bc456915d18e613340b085c2a2cb195c5fd8653223a0e548b2916b9b1a432a8b4c4332239459e0f48c16a2c723bc5eb4c3998b2176c5ed85db0cae0e0c7ed8653111a0e6c8b388770ea2458c5e68323079618d48b28ee50c0217fc2de85bf1332046c29c8161136a0f4c61c83f700c222b46c38bd6a2cf194c19183cb14e636345e691658c6a3b942de85bf0c0217fc0648161017a0504252853906aa023c04083f70a3631cc4565163886623bc867515b8646456a63acc7507a9433e82f8bac98b3433c62c507381fa34ec1c5838f1e360cfc8398a6aa2c310cc8afd05f1749423e191835507a60f440668181211d45763d988aca2b70fec496515988662be48a351578bae2e828aac5d716b5454e0ef8356a2a3175c5b7514f94f232fc38950cfa1923e5269dc0fd07160e3c78d833f047637ac86784e31a7545361ea82830f190e0e51e8382a2970a1c1eb514987fe225c15783d0a28f10dc21a8c5e95271e8c5495033865240ca1c1c383228b2e5c89fcb8d0bb62e1a89bc73f043631f663e8876a1f735a445d507b8a6e164a586d05f17060ca48654a199662006400e801b146524265868870870743ec48483cb07063eac83d8a1916e62dc489d842d08662da455783932221286683d890907060e541cd9137227e28628a1cd5119a944fe1e58fab227644fc5fd4a1994322e9289bd07b072621fc83d8393072a0e6c484842d07962b7c5d7911181fa0e3c1c5833d067e41cc6f54f858c363e1283dc90907060f2c7d5907b16e62dc489d8433222141ee484838320f644dc51e8a1397e20c8c1fe83cb1f56302462c8a1319aa44bc4cc89b51a3e0f4c2f388baa26f0f2c7d58433174a33f4843cc09210e302450983fd2096302448c8bf1086a10dc5a38ac916160f2c5508cd50a6a185c6468c9b18be293432f87a50ea21f7c48d507b92120f2c1c18fab226e44ec83d91418bb62f3289bca3d226d44fe67e8ba2a26f) (ReplayFast.packedGroup 6 0x1d640a08d670c0e145c273505b9d3a194c412858322ed40f6180879f104d3b96015802d06b12bae21a890f14123f7c810879d0bbe1d4c4124aa3886610b477f8609207a1a2c310861f0ca645d445a865b228e408483a83010f3e267c757882a9317077c4bc44c189f60ff40e1888d06460e0c1e584c115460f1c5758a97152a390c6a889b719aa3e44550861f0c1e1e7c5628b431c02254477283d302fa416c4c58ba2a0b7183c5638fa322c53b963078ac7079610b42198ee495d7130444683cb11763ed421691831546223445b87df117610d421b8fb5038613ec26083c70b4a0ff44398aeb15122a0c546899d136a28ac82d9087140f24ac8a38a07130e4214864917ea10f027404c8696a0b710b41e5860f158e3b968888ba295d722341e58cd51f222a8430f860f0f3e2b145a1902095470e0c0e184fb098223d444683cb15b62fe41e3913b085a10cc8888bac8d27183c66a44c183860e0c47a85a509f60ff44468aa3152e2a5454c899d13ca35444db8eaf19aa3e4444b86090c3e2bac3cf8797078e1a4c0208a9f15d2002401d892913ae2c0426085830ea613f2349c88d07fa225c3cf879519aa187c3048f9106463b9484c83d10b7e03241ac825504a2416c3ec8692a0b718242df80c906b2077c016900f0d271a4c416500f85061f5c3f08287131a326c5a990b7169d3b9644683fd112e1e7c66a86091dca3e44191842d086e10cc21a903d0b7e3f7c064835506b20954128882d0fbe1f6482d4fdf813a3f7a575c32315b22d5c2df80c91f2a0d64526cc9b03d21e9652687a4954723d444683cb11763ed445b842d078e403c5518aeb16362be43ec8d3b1625403e4468fb5078e22ec21a8437085a22dc47a88730796403c3ef87d91cda3bfc82d8a8915062a344ce89b51456421c5998d3b169d421e21a8437085a16941fe888d228e24c44c38a03210e188484290c980ae0c8c0a9814b18ea0d62843c931140616948bf9075210b1a5c2c185dea0eb3bfc304861f0b7e40f40648f951919416e4408eff07fa33547c888970c12187c3cf8797207a419c3ac8ff5174d40f67fa8ab4a01f223445b87d7117610b47da8adb175a417c7fa80fd071621bc57d8c249fb3219c3734f8f8eb2220272ece5d16dd13ee27d8383038623ac5bf44fb83860e0c27d88eb1a5a2fb2776c3b51101354e2c187d9104934b62ea8bda93170e541bb462993ba137230ccc5f125618644ae918489f713ec6968bfd0cae2b8c0e185a507060f2c47a8c2f078e262c54b8a9b133a390c5158fa317b6160c8b18881176210cc1ca903d22ce2b845af832320960d5c31480c906ee435408a498b838613ec6968bfd078e195c571888d07963ed445d8d53176118a6075832306ae3b8406480a907f60444068819f128e1a5c306890c89f7070c191838309f634b47768a97152a2a6454d899d1c863abc51588f5078e18a45d8839506ee03ac4408fa3207a04544c58c168c5330bc4db8ae116be178c2d2888d06463a746b48fd920ea3e8c5ed85831f1e209431483fb21093f666b48881185e2b8c3eb87d918523084365875910e23e8c5ed833f067a3e3c59286091e4a16f27c7c5830d2e067c7184eed95c22d7c591888d064622ec45c8d7f0ca6197482f8bb1072a432c86b89b7209623d41e38c2f1d3a22043f0903d18be305c4c381e920c20d5c35d90df050e02ac1eb4d2d838623ac1c144fb83860e0c2168437086610d46968a9715322a6c4ce8eaf145613ec1c988eb176223d46178e9d1dda35a47ec83231f1e0fec1ac815b20b53f66128900e9f1f41d45708b5f16460c8c7c78fd8a0eb0c04807d00f10593f665708b5f16460e4c7ef882d0d2e0bf4128819f09060fdc1ac80c91f4604627c7c5e30b4a18247c785bf01923e5619183f921f113ee1c181c31a5a2a6c5158a991d5e2a544db8a97133a10cc4758bb111ea13ec6178e9d1ad22d7c5918323086a10dc21685e30b4a22347768f951fb20fec1aa905b82a61a5c807c58317b53f66825832319fe3f7c8c2882d0d2e256c17e819f09060fdc1aa8ee103be42927cad04b064633fc8ad8f8f8c5242c2776c43317622d84571842d07961f6469d8c209a5b10cc44683cb1a5a194c475905f176136be2b4851a9a5b22dc3eb8d2d0c6626a431b863515c62ec403588f5185e1f646148c210d9621c455d833f067a145c5364d2d916e1f5c47a88eb185e2ec43ec8c2918421b2c438833f067a29b4509cf8f0a2e25966d78709a2da17fa27dc3af11d62ec20e1c4fb03861b665f590c91811070e27d8b7d0e12070c1ca8baf07262b7c604888d07961b647ca8bfa8f531eac37d46d989f62df438481c3072a0e4c36c8a951aa233543048eec8db313ec5be870903860e5488e8baf0726223445d88b7085a441a0e1cc0916fa0ff444683230db2070c5f58d2d0c36335454189b51a3e0f4c1e888b9201e22ea36ccc0916fa0ff4448888d06461b645fd8fe7227633542198a89175e26741aa80c91fb113ee384888d09f62b245a38b73073625942f187a917c243c48728437086a43b24b2c88d210e284a3d4c5a5073622342f18d7d086e259227dc4fb07361ea48a8500f85be403a3d4c4fb07362abc7f8839307061c2444888fb111a0f2c3d48b711f2b44ec6a9c42d22211ea62d2839b0f522a546a88cd50c1244a23d4c39b2236)) (q (ReplayFast.packedGroup 6 0x30143ec8c030d961f5c1fe888d112e1e543cb8c010f1a41fc4894a0797c20ff45a38ac906462a5c54a899d1aa226dc66a889707a60f448a486130c4618943ca879705062fc44868c9b180a30044c5c957131a1b1464287910a1e18640ee8359019a16bc09589f700f213ee0e282868983130432984fb072a457a27dc4c10b4a0ff444683231dde35f460084fb19aa2a0c6a88d1f219622e45d2907f1dd913ee19186090bce16fc1e980c9224913062d283fd168e2b24585888d064622ec54b8a951aa226dc66a889722920f4c1e887950f3a1e5c0a88a171252326c02e8c051802380409385e9128a26344f786c513ee071414388ff00fa1af460187590dfa077462c4251838609546038433174a0ebc26084fb04aa070c2198ba5085a0e0c4758c0b16922b2c44683cb04a22a0c68f88b70fb241cc601492783d243d486f425186460ff45b98be116162b245a3892708662e9421a888d19aa225c30986230c4a1e7c81087df116e2a5454c89b71d5e25e47d18bcf0ea615ec416825101fa0d64064811492f3326c4c683fd06462d12493c3fd111a26646988d1f151e22dc66a88970fbe188c312879f2041130612a84fb098115e63ce882489f7194c8b044c183860e0c12a88eb08662e941d7842d180e302c1fe888d0796130454a8d5119aa225c3048797180a300436285bf0b7a21c406c833d1ef513061fe8b73111a0c8c45b8bcf0ea6220483f8c0103d21e5c44b8a891c6a2674575909a84ab095472e825509f6070c1c184c10af223d45bd4579911a44ec5788aad16560c8c2bc88bb1afe22e4329865d0fc21f642e485cd126a2de45bb84e301d625d43658871018628b40da833d044a2da41be8927104335444d34579955a2cac1fe8323152e2a544ce8d51136e33547c8889707a60f448a486090c3e1e5c494890d193625b44ab898d0af204ac00580ab03de0d622bcc079050e16fc0dc910e8983070c12a8af1165613ec1fe8873111a0e0c21b8433086a2da41d788f516f635a444084c10e5a33545448a8b150626747578d1f116e1f7c3ec893116ee263c4d78759073e2db45ba8ce70b061e5c0f58303105d13065bd843316d210d421b842d15e22ab45958891111a0f2c304861f0c42183c5b884c1152a2a646a88eaf112e1e7c3cb90211fbe326c5bc8b750fbe2654362830310e220b419f833d1ef61cb482b44c196f62abc45b87d70fb22de45bb86cb10e20cfc19e8a131bd5095627d81c30706130412a88f5111a44ec1fe83231042194c32e865b0af2186c66a8a89150635447218d1f117225e44b19175072a432a4bcc03d007e0df48b8496386462a0c4da83d105be0f4c544899d1dca01fc4958c5f131a255c87b859d21ba04ac0ef90c08af32084329888d22762f7c2bc8395214e445a410c3fd111a0c8c45d8a97152a2a6c4ce8d51136e28ac7728cd51f22225c1e983d12292357430f861b1f0a1e54141892917d225143cb8be717c61b1464287910a1e18640ee91228c33132c38042859b62335212ac43311ea0a1432986190af245d48b884330ca6433c19183fd19aa2a244ce8a83136a2a2c75788b5104209544b1879f06021a3c41549638646335454189b5111a0ff421b80cf0cb6451c4a98657019a04ac1ea8a8912f207142d589f684ab0d6412a82510d1e17544168bd690430c8c1fe8657111a339c1aa904b215a262a30cc61b0af1125e6d88354850b0ff41e38963151a28ac6ae82850c1e3a744468a831a3e22dc1918a89133a3b945468a2b13a226d421a843710e6125c2cc85d5187227dc2f686191932127c02d8ff3228d125e44688b7133a10d421b8be90fbe281a142ce9d12c62a345158d5d111a2a0c68f88b7136a2a244ce897f086a10cc21b83fd0646125c02b805b03ca3e546418fa1019a175464c9147121e24d48bf895313ea24844ba8697025601342c383d50fb20c044108285044e096a641c433085a0f2c30d8f8516822b0c5d08d3b17d1125e4b18a8d145635744468a831a3e22dc19183fd151226747728c8320b641bc02c80cf06b2077c0f485d5092e32648a3449793fe275486e89f7092e16e2837c88d116e0c8c1fe899d1dca10d421b85d50c33326430c8bd6a0b7223445b8fa1886610b41e58b4115862e845f48bdf1a771f6469d8be4990718846414e9d960a17545804d5d967e186c8434c998fbe2f5a641c61f0c3640843ef8be892c710d421b83fd111a33547c888970c3e186c3078ac1167e2c145f4879f0f2e3f7c8108be30fbe22dc54b8a991c7e258c7578e9d110220b43ac8bcb049e2f9463ac4d90e252d16673906f18e92bae64c835895471f8c26c8c831b7113060e184fb07fa2244446832307061304329865715462d141e3905f1f422e8c0648433072a45ac1aa4aa38cba195c47a83fd111a0c8c5518aeb20b60e5488c90a715122a0c4ce8e43136a0d541bb83d3015603bc6ae817ca0b7196c32e86570ca60ff4446832322ea45c43448cd515122a0c4ce89b51a3e0f4c1e888b90fc201fc495898d12ae416c0958057029a0a1c0ef8358a0b7002c0558f95050d2bae32b8653111a0c8c56c8b57219e417c1ca911522252a8e32d865d0ca616941fe887306460f2c21988b5078e433c8ba9171154633545448a8b133a3abc74e8ee5207a2bac0a4905b0f2e17242e6888120be2eac5d380fb01ee) (ReplayFast.packedGroup 6 0x32245f5905b182a1dd46138bd909720c8c446875316b62c7c5ae8adf15ba194c78a8bfb0cc2166483a865f05fe267c4cc8c9f136a347c4e98fdf2136435445c86bb0f36317c810898707f6048c75142ff96b62c7c56e888d1efa317c8a382ff036615dc358507583d22d6c58f8add111a1f5c2af87d90fc2307c36587250422317c7be899f193e35ac84d881f04b13df60f48323209642b41ab8c8d019a3f7c86f8967993e259a78ac62f2005322631f8ad783661ab2455ceaf104900de7d1839b0ea22c4453c8d6b15ae43045388d1f14e622347be8c89115631ac2ec803691570e6c5888a731efa1d445388d1f21aa26dc51c888d116a157c45586610bb241d2455cf7d0ca60c8c78a8acf15862b1c25c862f11561e5484d50dd807600fc58781e904b941d61cd8751162229e46b590c114e6363483e832319fe28e45f18b051232317c1fd8c8d0f3212dc84d4f159efa194c2ec90751e2a2f7a644c3231b1a33fc51c8b0117a22f2c0f48fdf06ae16c46448a0c9efb0e6c31f8f7c95af194c83a8ad6a1af027404d882c95af194c56b803520a32f542ec8be695af18fc56b80a1014a1aba56bc03515ae414286ac88d086a43263f088b8a0a341446f68d618f8e3582860d0c703d22d2a85fc1b3075a121a85bc03517ee2b5c6ec4fcd84963e8c85b90bd17b2416c60a81e90ea62d6c58f8add203e2fac7e68a971c6a26747ef8c8919c542f61ca8d7d175d3f367d1888d04960f2c6be8fcca0a318fc82850b79f4622341cd8b1114e629e45388a391b1a35ac68f88bb1f6a22dc3ef90b71f46244401a90bd0b4a429c80550bda0fa0e6c1918cff0ea200dc8568fa103d23f7c8638c8d1afa45627d0c5d917a100de6be8ba0806b3e8436287b3006a00dc38050b7911a0e6c5888a711a3e35f47dc4911922241d2853c033006e2b0c31f85c49223028405289110d652b6e6168c2f17ae0e6c3aa887714e6363456d8c1307360c8c0f483570192424c84cc5d917d1322635c86bb1911424e31f85bea10f29744124f158c5e3c5282dcb5d15be416a842d0031336108c78650758142029435850738c7e22a2837c26104ba0b5c1824adb95b62d647d08c24a0b73e846134ff386460fec8604c898646412c8568357191238027efc4bb0f32426a7d0ccf71f2b10945404f7da04a42f448c4f7b84963e8c446832311e22c8c5af8c3307060e6c5398a711b1a26dc63c8d1f209636fc0d98e3b176210cc1bb8fed18d6084c6bf818505c601fc800898d0162452a6dfc38314e2347c7d1888d1f6a36c65d88d7d836638ea586c82d07ee130617e8482870730cc617839b1621092e1c184c111ea092a4b2c75d1101092e6d8824b173622345978af515622e345b38b9512ca194c32e865b170e1d4c2c18f7b05fe24c47ae8a8915162a0c6a88e431d5e347c45c87d70fb22e4c5c886cb21f62c345c185c90b9a0ca427184e501d603ec07b837d143228cc12782991b7e20ba17fc7e105fe35f27bdc6530866417c5c14f5d9d6238c4700861f0f3a2252718c62108022262559c33d22dd25961c18db104962e542608b9b111a2e345b38b870ea6160c7d18ab311762a5c54c8e431c7e3abc4b288250f2e2e3c1e388810eb22e4471887130e1e135443485cf01d603f41be8b829c630f1c108821b170603f47188475071d25964468b9511762a546a88b8d170e22441e587d70fb22e4c5c886cb078e17545c488810eb23c147ae86090b7e16f406c8f25221a2592559c24b17362e342608b95170e3e8c2c1888d156610b42198b83075e3dec45b8a9b145603f4718838b022a067c0d6833f0d2e440c0744f7b84962e6c2198b83085a13045ca8b3115660f2c3ec8b91075e45ca758c3ff1d3b1e7c44b4e559b521e5c72a8ce09cdf0ae444b4e3d886a10dc6ff4a5994b21f9a6d8c24b07062e6447584c09afb3ac445c4d5d84363fb210ac6bf042a1c3a69dc5bd1907129462cc5390999079e4ea8c8d03ce3c8a260d14504970e0c0e1824b09812b9e25c8bdc84972e0412a8c3504963e8c5ee8c3915ce2fba61cc5d518192b9e60688f518620e545d9839317ba160c573905f1c62194c0cf84751fea182466a8aeb9cde1a5a125cb8107fa0f2c7d5824b18323bbc0f48b071862267c6988c9f151e335444b8c2b0f2a303430d8bef0c122b9c89585bd01b212bc8718c230fda1b2c4388c550f1a075c592424b9702095461a83fd07963eac5b28c0d15ce0c8c12589991a6231e45478cd5112e18247eb861b0f2a2fbc2df85bd098e132406c80e314ca01ac36481fb0dfa1d646118c2b052621c43c890d10a2a2ecc273821b1efa173a125cc0d15d60ff419183550192339c5c08c0d17ba30e4329868f0d12170466a84af1512417c2e68e4313ca17245d980eb09aa0de4126824b09f930e67d18255186a0ff4191835501922f7460688f51862160c8958cd5078e0464546819f14561a5a260c1c3070630dc47584c0968b18d42de4aeb97de17545ee4a1383ba42fa503ce3d1869258e06485c28983070c2608c34924f07a4849835692270b6412f44c18386095671e8c0c84a3457461541c38706070c47a82550706070c4758c0b07fa2dcc5a38ac9161622341918c0704a213045f08a07117635fc45c87e1078e244c5448a83133a26d41e9818118be258c2cc89f7124e300483f88809227))) (q (q (ReplayFast.packedGroup 6 0x22bc53e87bd10ee1d2c566498b96462c1440dc8ed20e50f361fb839b086610b455f83cd10ee1d544c543cd885a10cc1fb8abf111a2a5c45b8a0f079a0fe41fd839b064629cc6c6881b158e451c81089430a4e16842cf80d122a62402563c39b0ab217c430489271f4636c447688af0f7a409255fcbed174223b485f4aad8366121a40dc3f70866206c7d18db093172f6c4768abe9213089c1828258903723b44888ac6838b23b44544037849600dc0278b7b19e62bc45568b2b07fa223419181c510362df44c588bb21aa22e46bf87d70fb22de45bb890915122a0c4ce89b507a20f4c0c0892b00fe317c4ab898d220a339c1ac8ff307260334095859913ee437c7c78b74931716945568b2b07fa0c8c54b8a95133a35444db8cd5112e3ac41e883d30c26188c31287950f2e0a0c5b8890d19362dd44c58b78903707145788b2b07fa2234191881b19822a24541899d1b0226d468f83d107a643546bf818118be25ac4c3900f220a3fc41ac904b81922bba660c65315e22ab459583fd111a0c8c66a8eb10c4618946468cc1133a412c8524cc1911a26e454b83d321aa35fc0c08c5e953b33041aa481b838a2ab459583fd111a0c8c45d8a97152a26746c08d51136e335475883d10c26188c3128b71193625bc8078d051fe107165788aad16560ff444683230d0e206c5be81c5153a2a5486a88b91afe1f5c3ec8b7916ee24245448a83133a26d41e883d3030201fc4c6910519ce3e1e1c988f710fd242636583fd111a225c3ca879716ea1d6448441c5955a2cac1fe888d0646071445d481b95e22ab459583fd111a0c8c3438f871176435445c8d7f0ca62a74539881b15122a0c4ce89b507a20f4c0c0893512da403c825d05f1fe1403e625835303720aac0f7481b87fa223444b881b10ee40368248ff09f0f0ff419181c5952e2a544ce8d51136e335444b8eb107a20f4c3ce879702a2243464d8a17128e25bc2f489f7038a07bc772ce3d06b13416332905e837b06f40f74cf3886641245b4404f84962b6c0274a9d87fa22341918d51136e335444b8eb1153a0f4c3ce8151142d29261268ba292f31e5c417481f8d7a27da126c8f719f9013e01b824b103e09344bc8b5d009e2924126897916b62c7c56e83fd111a0c8c682865f0cc22a745448a83133a26d468f8ce720960f4486a81df19e52a76330865f07fa22341918cd51d62179c30a861707a632344de8c5f153a4352682c24d12f22d6c58f8add07fa0c8c5fd8d0515122a0c4ce8ee506aa2fac0648fcc9a0b09344bc8b5b163e2b741fe888d06461a1c66a88971a0a1e743128ee513320d5406481b31f0e06040c283d31372403472190c29f0f0ff4446832321de43fc84090d49dcb0ff44468323136a347c1e990d51afe06048794ea38f2e2092524c24d22d225e61fe888d06460e6c3a88b1114e629e45388d511b1a26dc7578d1f19aa225c7588ee506a643548ad87950f3a077c4bc83d111721f648074979a2b60c8c1fe8ee5111a22d486b8e0112f226142f38ea2849b30b41cd8b5715b22c6c1fe888d06461a1c7c3824d133234c44da8d1f151e0f441e988b919aa0b7c0c085e721de3412126cc2d1f0e0e6c1fe8b571636194c1918355019229245f490cf07360ff41918353049a0ff41cd832306aa033444688b91afe42f466a8a891c86438285ec39b06460ff4852c5b506a929261cd8a489f0f10cc32990ce993314d43d2cc9b0f492bbe0d9900c903f00dc1fe888d0646092c64c881f11762a5c54a899d1b0235444db8cd5112e3ac41e883d30f3a2bbc0a8832307fa3b9467383551622077c5ad8e01121a26144a3828700f243fc3098e3c903f207c577c39b16ba013e02790bc903f10d41fe888d06463e1c67f83552096032440f8a97152a36046a889b71622335444b8b5b0c12456c3ce89790c26248a40fc32307fa3e1c1aa80c9086a10cc21b888d116e1f6440f8b5b214a2c445778a731aa244b240fc433103e2ebc824cfa31af9207e3ef87d920960c8c67f843508660ff44468751162229cc53c8d511ad6335444b915b0f3a207c494902112ea00ec82450f18c2a185c8104aef96b62cfc588861315dd439654189d10bd9429667381df20962d6c8728b11044e29cc8528972a1db26f454750a586460ff41aa8d51136e33548ad90a49f0f0ff444683230796266469889b51a3e2a3c53e88bb116e335444b8eb116221f5c3ef8c270f2a1e7456e8b1f16b63e1c362902102a24532872c09701362d6c842c7511622343412f4e3d824e048c0684c99911a30b458d8b57073642144cc8d311a3e29f445d88b710ee1d5439f8c991c7942161cd83fd111a0c8c6738355019206cc8068bad08663ed4126ca971c8636047f6824d10ed40361d6900c949316fc3048cd517ae2a243aa8a48a0eb1d545eb505b8d5a1ac42a085630b293f7e25184cc9f9b18ac2df4f7d956e0e0c5d54ac7958e386c5fb4ac7870622a43178ac69ef72b3c1c18c109e2b19144544dbf8d5a1acc2b28594806f00dc644c24b15b723dc51e4035806a1ecc4d488a4955f22dc3ec8c1a806f00dc5bf824b16f223c45578b2d0707400c322908485ff19c433690a8806f3e8c7bd832304962b6c01b8c33070636fc1cd8a710ca631e40d98d7d0d5a1ac45d8854108660ddc2ca80eb0ac6174201bcfa304963f343298037217a) (ReplayFast.packedGroup 6 0x46c1f7517d881224344e1517b8c4622528bbc88d08660ca468f8c791f6a37a41bb508fa11e285a8bac36508c60d9a8b9c90d1386101a7aec8891eb935c610d83991ae22c428b7c41107d945b620583eca2d70bb418e4a91911a10dc54851699ed220b28b3c7df0cb622da8b2c3df053d458e1189161861e0bea8afc66911993bfe47888a8958708bc224838e802f10e46fe88b8802b0a6c3c64013802e00540098ac31dfd45663a581e91c3f387c43b5153833606541f851518ce633128a6c197021d2b0e00b801500262b0c534914b8bb228d277fceff14ed2b2e35c86bb11fd2ade0f48ab69587005c00a8013146a3bfc5618a3d11ee2b2a774cee92135379e3378de6a28b22143ec8f2ea2631ae435d8c80a25f0f1c4404acb8baa2b2a894c8f71b1d3b7e2238edea24b1e5c0125123897612d4640511b93a62a0a88cc801159d445e2b58604a22b1edc3da806aa22703941b1511180ce01943e9510f884e10a40354d03914e229437e81711a05443620c841b1e1e01ac2a388a49e2f3c5c31a88a9114a106420d854700d5441e09b8604a20707a45c050ff87de0b041fa50fb86421cbc35b8d6d043628dc6728c790e1e0de487cc3750306272a87bc8251a2e21da87ac2030df943ce51c8a5c83cf16140f389f2a1df38d44ce90e18dca433e4348352a187115c1f650bf8a4a12f285ec9670dc5429e10187b70f6a0d841b2816d00d5420e4448e8b99222eea6f1cb49003600645354d0f8d760c944fb4a438d96420a314c4030f46225a274c6bb064a2832248c8850f2e1adc39787d91a1e22dc248870d1bc63a2c5228e3f005e14c451c8d5114be338444b90d7104a057415b805d1b261a2c4fa84f50b0912463ec88851a1e22dc39786b70f2e13a42ad8a4314be297471a8d510dc6225424886290a6227542d984bca14b01048524a43910a1f6468788b70ab613a402088b91486061c39786b70f2e435c4128931121e27c44f090a70dc6327c54588950a5a1a2c2c250a78ab6395624884dc9a1f1f6439786b7110a1e5c54b8a95153238d471f8d511d5e33843718d0f1b52395444a889721ae209c15b853105ae05746454c8793220c0a274c7d90e5e1adc4428797190e22dc54b8a991c6a3abc27486e2990f1f644428c870fb21cbc3cb90a709de2092853c0410fb21cbc35b88850f2e297c52e8a5b1c6a354468f8ce10dc6343c44a889711720adc25b815d148642966468f9e990f1cbc35b879721ae297c52e8e351aa21b8c6438895095e2cfc840c6090b79290e3ec872f0f2e0b8416c8da91486209a6f3cde70b9141c61dc8dcca04b1a0440488d0a01f237c51e4ff391ca3e627e2c6cd0d9e29527cfc55b1b63061c62f4d6f86ee0b841bc4cdd8b7e17040b88d6e99833f7466e4acf90de3f1253ec74b10ed00ce00d801d008900c601b824b079600c44488cc111f20ff4219842d122200cc48c8ace806729f401b824b079600c44488cc111f22444219842d00662e9a53ec03704960f2c0188891198223e44888433085a29f4567c033175d29f601b824b079600c44488cc111f210cc2168a7d1f4617645678b9e94fb0e6c01b824b079600c44488cc111f20ff4219842d06463e8c6d88a7d151226746c083551d2a03245548b9e9f2b06cc08c4db197422b3e1d681b3091604641638f9494fb22341fe88970f2a0e6c1e58891086636c46988a7d1d2a2e7c56783ad0366423408c82cb1f2b05b42154db199aa0ff4304839b1b613dee32f8db899e719b46e34cc1998210cc2168037049633cc47c8f7a99e710cc21680370496176447c8cf292330e6c48c4f7d8fda1c926d8c3232129330601b824b11f200c4219842d198233cc6d88f7b1d2a29cc6a88d8d225d3dee85f8bae9d2b1d5443b4db187262ab26b4c32307fa4252679d0bf173d330685f8ba095c73a5466a49818b1e260256fc5cd0b9e15bc6e34acf97b22f4c563c73f10ed16c62e485711b8d00c601b824b006216c4479843320e12ade1ab8d2721c516c64798911086633f47be4095899227a2018c037049602540188c3311da2d7456f8383184d00c6219842d079616c40188b61176223e4019c1b3075a122c163842b02da3e7a018c39b07ee2464219803311da24445678423006206cc786898b8b221aca019c8ed122210cc4c58643006334bc0188033156e2aa60d983ad0231262e3de890991da2292481c47b0d6516c61cd8433085a16c448c898b11da2aa485f8ba68b6310cc216898b111a2064219843507f22b1c1cd83230dae07a43a5887714e629e45388a391b1a35ac67f835721ba03342d88903141a25cc4c886bb0d6e2422563c8ed12222aa47bd4abf86321222554c8ed0f7a229a0e2c5990bdd025601b809515be2d746198d5717d5025601b824b012a07145f688ed15862d041c18be6838b2afc2198d691761025601b81c5155202545af8d57167d206e5398876838b0e6c2168037111a092c0e2891910362fb45a08ac317c61ef47ca88ed115e3c3418c84890d4a216c42f87d70e5a246a40dc433085a00dc12583cb10362afc5718bb111f206cc1d6848b058e10ac3208ff4957f23b485389111aad206e219842d1036262e5d888f9217d0f3618c885a838b0e6c19183f713162afc1e68d8110ee1d545e581c50c7e2f6a0e2c1c517b52afe1cd8ae1158233fc476863f1a62)) (q (ReplayFast.packedGroup 6 0x244605180a1013e045c08c80eb12223a241bb427f80c62d742e58b4904fe175c43b8e39168109fe719806316ba1b5c030872d0e962cb41e1827f1c2d38ce7198ebf168138ce0318e3296c311842414063967a39345a0924f147a23ac47a929716c22d647508745010a020c0408a190dae26a4050809f0b7e16f406484af1c7639b40318321165a07a484d839520ed4a5e7268e67168136161bc8d8504b9493e5a88a3d11d623d492752959d0622e2726c5cb1c994a4e30d8ed884ff09fc10652918d6e1c3a4b2c3a912c93a863cb8b590eba3a82946c1dd06c14a260e48208a4e71e6c700427f8146027c14081c904fd49be25484e69d0f2d74731c5cb1cc52ce63f0882c80c726a4051809f0106018403185bd0b7e133401184a30b9e04240728881041a1d84122827a8b97172c59e4b318f2a324a488c0c906aa039459845cb9222172c9448b4124e62d8471680a50142027c47288f711f22d945ae8b59110a1d3c355926f0ca635f459a8e8710ee29c468f88b71f6a1f5c5aa8b39251a21c2947c6170c2a3232946c5cb25122d049398e2d010a018c7c083430b7a2854792c4c71e494a2e40a878c8b974a245a0862b0b954a2648888f71c654a1e31288989c6738cc5ae4fff87163ffc1c752858df61c041398772a4f317b444a84ff24f14a0e3ac887ca5031f8421c8f3aa4ff0eac78f527d83fa0d9a93dc7e51e7549e63ca878aa4ef221445b52758aa6157c412527391e22442938c5170bfd31363ad8c4ca4df029405086650d5549b67168870a4d712ac27348d791ae22a2716c9a91c593b2609f83f29c5b2cf47648b5d00c617647164ea99d522d72931c9f30b0d49763cb925d0dc53b2603189a91d9238b65a085bd094e38b42664ec9a4c63b245ac88f31c993b267168b4d24c62cf476485d5169223a446e8b6109222d92934c4a709a1499e39c8e12a4cb04fc30252639c5a498a879c5830972209487986e2a4c724445a489a900c62cf492d92618b7a497e2ea8b40a4bb327c5458894a4b7129c2665259894e480292bc48b088e10aa73bc321064639dc59a52559eb208f26ddcb591b762d52929c0e50b7d4946373886906ad493e5b0849116b149363da84c50f1615c4256524b888249240b08c6ca4930e8c1b152478636215a922c42518e53d2620b8f4898b3315462c5243871a46f41c55241853a1e4291fc33506c248f6209841500d548ee19b86c906ca0d8437e86ff02da151c167806a994b1b4c3bc82cd194a3ca291cc80711a148de14d83ed05f21e3291ac2d9219148ce3b08d28a463225444c879d08023802917c2f908c2023c409522d8d921c02915c6c50d962e9c2488ba8a453200c4038ba909222eca913c54902e201aa6cbc59f1b2d48963fb866d0ae9488e20c88a6a44322a4452841b1b0d487e63984291151487671a899d219e1b9a90dc75f243308c439252178f42382290ac80b2427113c4655211966a006c00c801d14dd483e477920d8636217a905c33724130ce47df520786721b2c19b8b2506660cd4567853d094a12a4391872b047a3a943af87d4a40b00bc01686e8a22f1b748674d0b886631ac1ba87d71a153c5e88b86008027004c78b510d80264432660c0131981443e009910e85ff004c17f4033802600ca6b0c0131ac1445600991149337004c4cd500b8026402a853c013214d340e0098d0299bb004c66e50e9802643a27fac0131fe9402600990089b17004c6c550cd80264332854c01321513f4e0098fd2a007004c8014fcb80263f2a7f0c0131fc1022600980889f93004c7e44afb80262bea043c013010d011600980449bd7004c6f5408b8026022a023c013008d01260098048964b004c5924fe380263f8a787c0131e1d1f3600987cc9e1b004c7864f2980263ca250fc013143d361e0098d869aaf004c6ab4dd980263762540c013150134be0098d2e9bb7004c6ed4ca38026328a66dc01319b532a60098ca880d7004c0354c9d80263272639c01318e5329e0098ca6a40705c40b283f0a1f70e5487d52018a8e13328ffc5390a3145961609164a3fb058c0a051fb857e0a7a8f9c01323e547e6210816b115147de0b38488a3eb0e5c1908f119e2221da6d8c5531b6147ce3eb87d9164a28c27dfc0131f7d47c6365872a8707004c1c151ef837e08928f6c8d7114947ae10c90bb0e1d0e0e478838294eb0eac2208a74a3d3078c1928356a3cf0eac1c751e5889a3fca8f1c76919d90a161428ce6a3c31b2c4018014a3bf1ffc46551dd91aa232a8edc8350d5d47663af8da6a3af19ec2e651d589ce174a8e9c661117547460818390a39f124401251a1847e0bdc8d051cd890e120c42888faa39712c435c86e6a393163c42a45899b2616228e3c8d51199471635e86bf1209470e2ff91c18ae61e2a0bdc17902f622ea8dfc3ad1c5d46f617a823ea3770bdc11f4f8d875a3e328dcc211072146de0d586aaa36b25d44c951b3827a18028d8c41706cd46be3098887113146b62c1882ca357186c66a51a98ebe1c928d3c29b07e946964b681eea347156c38651a185de1e328cfc9750449467614d845907e9466e45d8d7f144546660758d3ca32f125c44b5195847a1caa8c9c5590be9464647788a6a31f10ec1bb8185117546363d0909b0a6222528c5c0ab02513a762018e9ca30b176c51a51838cae222c45d85ef085a) (q (ReplayFast.packedGroup 6 0x15042ca523d80be48f2981c05f1982444a980c2cf059a0da297fc0e107723e928edc05f18e61e32419c83323b5449e02f801d224d44ee02f838d0e4e44ec39252fd9e56209297dc16524d9337e0cd8cde9b4b36948714d91872a086c39a86b703d21b9c51b8a4119ca31e44c18d3125221c441ba837923d609641a983570aba060c15981591262364297cc2f704794bde02f863d0c8201aa45ec8bd25eb390494852f38c661812978d2e5186e221c5ff52e5910a222c5fe52e3985e2214618521f80be487c97887b3114631cc3dd816502de4b9419a92e307e60d9c14e83bd0411387e3a18e1ea5db017c00c801d1f7d4b9602f921f25e231cc322864925ca4bb2978c05f25ca487c4538427082e3c3c78692ed976e4bb45dd52ef8f221e2c179829ea5db175c6c78bc4a5d7017c00d8019003a2882974c78b25d21e3a972c42125c94ba636992e785e20a7a972c05f111e487c972899b0c8a2fc43248bdf0bae363c5fd52e580be18e431d910f1335487e02f921f11494b8e02f8417133622a40b78362a013017c4759008a5970f145318b911db62e6c5238b9510fe3de447592caa5c3086c3a08710948f0f1452352df8ad212a428c52dd8046144c15052db80be143c03586310262180296cc10107214b5e0fb8fd0a5ab0d0c1a08a32a5a7202c468526d832249b2424c6ad10921aaa912c4e50b1e4892968c7570e494b3e3098ed8a59b04dc1f952cb971e12445cc52c991f2491a963c21b043e07b2962c1b30d61462e2f985ed0302462a961c7fb11914b061089290a57f0c6424652bd80be215c42a83190b223c3469788aea57703fc04352b9832e031a83dc56120f54ade54a8c6aa56b10cc194837ca567165435452b183561ab273fc8851cfd4abe1258b84a55b12445ca52ab80be1a7c0d88a1f10b537c61178df0816b02d409452a984761c9245fca0d152a22fa652c05f0a2e143c09b813f00d6329404452a79a3e274445d88b70bda0b942ac8dfea54b08ec1d78388a54708dc0ed52a1970a0ca45c1529f8a76146a94ed11b11294a6e5de81e916d54a6630385ff02ca050294bc0650ca149be5e18797177949b60608140a4c3017c466913b1191497e02f801900653b5e35b8ed69f0b3e145f0861317e149664b486070bfe05942a28650a49b03ec2e65241845e0e2290dc45d22fd47ee34091f1900a23228bfc807119545961e38486a2b3017c00d801d003229b28a4c7950f163e6a89dc19719a143ce17b80a0a1b3040c2e640a180be0282861c05f0d063f9400d80192422011c0228390a17f3e1444a4d0b8652342a018c3470061013e123804e806f22c401b41c3868e070a282c6d10a093d8619f8f60901f017c0b0806a901b2034048880e83cf02740f34031848e00c2854c74521e5013e458804e96831d145a04d718e7e35c201bc347006d419e4449148a057222489d41c39162070a7dcc88d1f711416282924c9f9f0e6c8ac4fc7813245fa792c4a71e493e064378f809f8b2b448334e31911238c204ac7bf01293ac64448eb09f6b15cc7e34dbb911236ea549c73515253e7e3fc921a9b6302746d84f7b91163dea78ec0411f3d3a263678fce9d0f22347da4e2d911a3c726cdc6d32481341e3ff91f095870eac5614cad892642fa5b0c33b218513ee15784fa96ab1b1c8154b4d85de43625a4c56924dd1bc63789258967b075c8b24a15839647ea4d4c6cb1f89172e02f801b0032007451840a580be006400e801b1649028e02f8d9a8143006c854405f80be2cf204fc41111510216194837881070e8c226838880c710cc7f64061868221c202fc09f1d12018c5a680a50146017c3b188f510bd017e5aa85cb24c238b40418061010a017c40a926d0f1a075c50a8343053d017e2e5926100c62d347448e2d0eb21bf493689a900be020647588a480bf028c05080830102018402f8cad1a0e07341038a15078a0d0c2158b608b97172c5a48063169a3a1c263925ea4c3403c7444b39a46a2ce204fc795013d495e19980fd074e0e3281bc0fd075a3ffa743c5cb169226a49304e638042050267ac76319e9394e44483fd232d2d761e08880813f394c7318b5d013e018c5a68e6d8ece360a733c65b1b7139960728e5f877a0d926ddc3fd112d2d461018b2d876e0d8204fcb2d013e397c5a88063169a2cf43a98dba9cbf1d0459e4d37856e0acc12c4c7f8676374a04fc5cb1692027c7324b6583a608f204fc09f16592d661088d36813f018c5a6809f16b209fe3b188f5206d027e04280830102399c50c8063169a2cf42e58b490142027c2c1900f078e2d9408b80eb11021d645a887d9104a297c7368e4304fe0e5463f4e538b96394a031ce5f00c62d947438ebf91be363a72fc06316ca3a1c72f8ebe9a4f0e540f4909b1a4e3b8275fce8700c62d9446f8e8700c62d941e38ebea49f072c10450fb81fa36ca870c29d0f19314e64f8c529d7f028c050806100be495c2464ea984560e22750c01f01d13a262e58ea89cef28e46c690e09c9b1e5c87d4e3b8fde238c71cc447119538ce46c8dbc9c2f0c841bc4b418972186c92e4b358d7606dc3724927889a37c2488c7e51e760b84948427f863e39dc190904f1669018e13f8a7118f229cc6c68085010602047198a1900c62d742e58b490142027c2eb89a9168238ec71c8b35064224441e189271659) (ReplayFast.packedGroup 6 0x30946159415155d364660b8b2316be30845bf8bb117320c846c8541b96c62c9c5c08c1918462e6c7268bb2a833090c0ed4eeb9dd63042a0bc8bb152e38d4a065415952e501671a9404a827221461554119e2e29842b485fd0b91503e3678870a81b1ba4608540b882222b2a04c61b1801501e3648060a80b1b8c60854038a7e132a8f9d1f30fb226a451854018a5a285a9ffc13702da0fca8e7d1cf145d4ff6035850f1f914b3691e92cca7f7065c0c883f4a7f3019c034842aa7ef04647bc8fa2a7eb23e49624d1b8e624a4468d8876a7e7175c60653f18bae199460653ef885e10c462f4f1584060edc1b44a8191e23c54540526b8d86173c2e6856f24d54e7600d939c931723e44c553ed8a7e151435953eb861e4fa6224848aa7cf0eb424253e5884e1f1445351b1866a46c29f1cf17150a18129f0d35f06cd4d56035934f26a90cc619889d2a7bf1ffc46853dd90e20cdc19c8048a7b721bc1b253ab8d8608b49d553d98d861c8c395875b04794f5e361875b03ee33629eac339066e4eda9e9cc4301ca16fc2a28f0f221e4f460ff8368a79b17242e684e5276b03ec92f53b198862e82394c72b0e521b0c3ba53998d861d6c3925019824640629bfc2f504794c36341930ca6cf03dc063530d8d020282861c33f067a3efa019d3670d061a0401988c511824c34861886f01494c363418681261a08ec9bf886f067a4edc395537f84760e449d885c71d114c3619f801904764b62019d3670d021a0c0198101067e006422e930c80674d9c34086832732232c22e937f00663f8c0525399a6ce1a0c40587ff1fca4dfc52a5367a7324d9c9e65399803e4e649da845d08be4e029dad399067e234439092d8a6cf4d9c46893b51e364edc2e953cf808e0e429b3c45d08be230c9bf9381279e022c3669367070e1caa9e7c03326f54f3646688c908be4ed466885d0a7970ff46dd90ed07a54f2619e8086a78f03f42e88f991192117c66853c581fa0eb41c751dd8ffa47729e1c0fd20be0ec47f293c1845e0e3a9dfc69b0b794ef6187827aa6cf007426f9366a77703e41c751a98fea46a29dcc5170f154ede2718048a76b040c9b453b3803a29529d8d1d107224b649b493afa6e24e9c02251d188be47429cfd39b273d4eb68798726989b1b0c62653ab8eb61c9a9d4c6cf0e561fdc3fc801aa7271394225844927254e9e271872aa74b11041f753a382024dc29d0c2eb10b54e7e0cd857305f24e7600c801d14c94e6e2b9819b05f2006a9ccc1010ba54e5e2008c8aa72b112c05183330746112492f838ca727006c9c053919006200492f538f8fee1fe492f538d92da24a29c5cd6b04bd4e263fa88e3119d4e1e28b92eea70b0ccc1d28f1ea7071ffc52a538189c6139400c8048a6ff08e4367801b101214aa9bec333074a4d4a9bdd31b014a1c542e95379847643342e9537786660e94920537580d613242de537380ce059c2ca86aaa6e31b3c3668044a6df35447aa536da5ee16fa9b5c1fd06c94da6404880b24bd4d9e7f285d2a6cb115c46852db8cd64b6a9b1c3c326c306cc0894d9f9b3e1a5a9afc339066e29929aec2e9063942ce47590b30a920b24035816524060fbc1738341063a1eb4150535b878a1214243831502d601aa9acc78f0f16076414f53579e02232c3fd925ea6ab03841b1535384660e329a8c85110860b429a7c41f083a01aa9a6c5bf0b7a05b42a3806aa69718042ff81370a1e01aa499c4191265235e31f88d6a6931d4487b53479b7a0b342a487cea68b23ac805534383ea0d82947c8a9114a1f0c88750f1911e29cc5388d511a3e435494790f10fbe197c45b50f1886e3ac444790f1126248c2947ca711a3e43545398d511d62223c45d8d7f0cc224c462f928f24614d0614c801aa67f202c465533d847208ac3b9484f8d56213c356533b87e6064c0a15339881e1034035533788364cd620c806aa66722a4452841b1ac14cc62208388a65f22e46bf8dfea65b0a441f6532b87d24b9a994c7f10fe60062993d3270da21b4c51653278f161e4417987f1224d344e2f18f4f1a254c9606c85bea6474c8c5ba873f181d4c8e398874b16ed491660b874b16fd017e02f9244a44f017c913523f80be48fa910c05f244148ee02f923a8707017c1c1401380be004a886c05f2219330602f8cc0a21f017c88742ff80be0bfa019c05f0065358602f8d60a16f017c85b511580be44524cdc05f1335402e02f900a9bcf017c6f350a780be429a681c05f1a05337602f8cdca1d3017c8744d8b80be362a866c05f21993f4e02f8fd2a007017c8014fcb80be3f2a7f0c05f1fc13f2602f8fc88037017c00d401980be006200ec05f00393f9602f8fe49e1f017c78747cd80be1f32786c05f1e193ca602f8f28943f017c50f4d8780be361a6abc05f1aad376602f8dd89503017c5404d2f80be34ba6edc05f1bb5328e02f8ca299af017c66b4cdb80be336a668c05f19a101ae02f806a993b017c64e4c7380be31ca653c05f194d4c8615d9172a63f166c2ce8c64a63b1cc40f58ce105760d4a98dc05f0142006400e801b00921ca298cc6b70e621b8a98bc05f0c6e18cc035531581ca05ac2df5303874e4c0a989c2cb04194c461d8904ca61f0b341b3512180be0074890530d919643cc1c8530b99ca31e4970930990d20de2983cba50436300a982c6ad0d62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xda2a75d4e90cee066c26885451fbe532ca7085cf24be0be4315948129d64c5aa70d4e90ca6538426894cb0c6a3f0c304842d29de5286a2894a1185153be396842d29c21344a65863529d2194c3158545033619dc051938f28f60e4ca4093170b7613343b8801d05f20bc41e6846908ea4d44a76c27502314e3e7ef85cf271e496c39553a185f24e82728ce51185153ae47a83cca9d313442a294e79fbe1722a72c09108c1538e2e8926d0c0d538633c94e0a8e3007400d9470a9c31344a6e94df80421294a0254dd89a2536e2a284cc996b514465a54d9a9ae2a1400c9404a9af023c0c98a850c0d53564758cfca9a723ac51e54d1863251baa65c4d10a8a134aa64c6770039528644a9411a27230aaa02ca610c0d11b6358846d10fd39467758895280a2a22660ca73196b354444a8c2894c305940c9814089a3504453084d129921bb4a268cc1098e50f465a8e51297a022c51a943f0ec61d6440a878d07ca374a65ace51118e32d43c64e518c020f9c6e94cc1a942066c2688a6129921bb4a2694bd29965044a5a8cc10ae6007451a8e51287d533e91e8366a9931344a5094c914c25044a1e94bd190633042b994cd803a3efaa65c679294153262688a6105f2320c66054a189a22984a089465a4e2509665c92e9808a01242e84cc18f1e0fa430244d189a24ba42639411287a2984376944d0dee13249348fb5003228d4975942508c229946608a19287e1d9c12681c2a87f0064a545425a5d250f433c92689ca31d8c72852e994c21344376944d28224ba40cd9488a5d3298426886ed282249c462cd4b5284a132a268d41114c21344a1e926918b25044a1e9488a4d351fc3004c5994c20be462c8fea92d3305461a8c3328ca307a268c969287e3fac26885ff1f6a15cc934806925d113464b484d10c09509603492ee9fd70be47f592e894c3504453094252942131ca63d3e3027e2952a54c08b14d2176c3328de2a943504453086f7284a52a4a5094b524ca295400e8677298b32e4a4b85fea953024417882eb150a4994302808907ba04dc26294a8a97b00642b59264a887499452a5425a84a5284a419442a95b30d4a488876a937306c3ec8c249cb74d3c19c8e5a99830ccc1d18cc106c1510ea568a610dee526ca2187630ece52f4a50846101222a141dd94bf08d2363aa61c8992983186c5f354bda93e30aaa5dc32327955266a1194b0a8833f0ca205443a95a526c5309411085a526432994431f861cb45c98c2b11762a5c6c08c27291621daa2fc6530e5a1d6ca5894230cca29c41258d1f11762f22a21d41114c252b4a4d9499294211840488a8505ea0be4a5e94430dee1dcc1db94bf269e1314a5d8088a88752b4a50949b08c202445428a610dee10b4396945f297e0e4c7e19442a97f0da4a1c8604a97b1bdc376872b276e52ee19c80d722e952663769498a9375284a0894b7293552e640980a4a96f1124a4454a5a94a2f1aa5ac539094a132aa59d26d0c0552c65e28c35006e2e5aa56ca612822113c37694aca95f4d3c1b354ada942526433e9472a9572f145cb832307a552a6168806aa94f2f1c61b94a5806e2e62a21c653184e21dca218a70a9472a142ff54a1811e2a14a1f549f972600dc5e0549d84962f22680cd011571526e53086ed2822526643886010bfe0314a4b53b38cee4eca530ca6128224f8c09f83e710e2129c7df5497950a12940455495821a16faa49c33306c94a6e94d8b84a9232ecc1cb8b9aa91f0e8c57b548d8bb63002a45c3971755522633b92eca90f23d467e54858b9a172492f810109be0122a41c5bf28724f8aa40c53f0b25298653093e3032651fea1c85bea8fb082c16854758ec24652530d41114c225a4a1f94750bfd298653089692822181409f83e70112129c438547ba88e30ac45d8a971b02518643b8c2694c35184530547986661a72530c969287e51e453084d0a8f325a4302547784962edc594c5d71775134600e801916521342a3ac67728e70074a38c01914a951be477885aa8db47f4456546b82c649b2a34cc2b111a2f02a30c08d12d251843025439817a50e26e5cdcb137a21b27e1cfc3185150267758c2b11762a5c54a8e351aa230a47cd9408a8cf3e6c44b5465892230b2a31cbed0bae302aa30c4cf09a60084594545f85d60be49a78469286314fc42d5411a8625044a1e945d8886006aa2dc1f905a1516642d853f09995106a208a70a8a70d04a075431a82250f4a18801aa87b066c0c98600a86350c4369944ca8630234a1e801f28624f8aa1ed411004650f4a2986c90dee516400d813d0336180c542850f099551661a082f528af0a5c0ed545588b2116c00d54538046133aa28cf9b1851511ea099446a89f3eac4468bc6a89b0be4178878ca8972e0461a8b9b07362e046118c35226e2ecaa24c9b71b95511ea108c36955f347c5578c2aa88b23e442d54439a3e22ec9f8d3f117dd510668f88bb185550f601184cb00ce14e4a1e943f8336064c301543d803e0504302543ba86a092c5e48bbd177e12445e1543982c20502a1bc767285950d61258bc6a86723d443f5431828205842df542f8646372a693c3fd1a4d4c1e9838b72a85b092c5e0542b9a5e22b2a14d34f284f0e8c1b054098dc62254a048be2a84b22b423488a4a8473fc443b5421910a30a2a0fc3b9222550769f98beea82b) (ReplayFast.packedGroup 6 0x56063c582f30f2155feaa085beaafb2ef46358ba6aaf755e43ec8bad1d0e2f0aabccbbf1d0e2ea2abbd44f116d473e00c91ceaaeb513c48d51cfa2b2172c00d91cf273955ce11481daaae32eb45ca839706a955be00c91590b96006c51780250f2e4c62ab6c1f303b554ee04688152a7149a62ff85150b7e49a4a9d956b811a205244ec89d113222249375569978633545ca5567851e1e3209dc13b010d4f2619f93c8aacb1e5c6dd5563901608c43955561a71e22e2aafc1ff06c155765d384911759556e6dd8b8caab32e842eb8ba4aaaf0cdca0743d987b24f8ca6e85beaaab15b4542555387fa0f52aa8c5cf2a9f02ec7df554d8b7e54f428a95492a820a3c15e92eb288a494c125554b886644daaa4c6d32a8f4d043c655458672031aaa1d53d0b7d54e6098813b2a7201aaaa0c06b053e0374044553f8b9e21c408086d3008954f62ff94dd0c0954ee3009269101e02f4a9cd0af010d4a8677892a0aa6f0e2c1c48045046a497aa98c3b9022d53ae2198ba0a9bb0654a1c54d78ff20c4ca225325a64a3942a65c6770cf6173c7b0925f15663efa992cc83099a133c033854525e64c947db547b976a176c5dd5411a71e51ea9d9cbc708662ec29c7cbab08662f02728cc83099a15142ff457583d22e62268c31310b50f7600c814087b317fc934808f15090a96396842d09a21514152938f29ba129425184a729d6535c1ec86f7098e1d8c3ac93b3101a394403283dd003a3c1c2068651288e199c303857507d215dc16882fd1856526c45c8a991d5e20b461243dd8c1210b4a2083f707ba106430394470ca630a4a0888989ca301ac09b8607088653221ecc2a529ba53aca6b84a709461294011938f09a21824257872d299618d41ec94512766511ca9b801d1ca23af4a3a88710ae654c2a9bd44728a21cb417c82f50e563942a9ac3bb06c50f6626894cb262e0a949c794dd094e53aca6b84a32a421da417588712a320f62a8dc6670ae94ece9d9951aaa670d0452a55218b9254842e7553187ce181aa8cc3352a3154be3b184cca71f53749c784c7054a53ac981544185e20bac168538fa9ba129c251938f28821daaa75c4a7094a1e44a268c5507d2181c0cd94eaa88351042e453b388b219f400e538fa9ba129c25282a509a2532c98b952529ba532c2689317094a008c01082a5095e1cb4a6b938f0ee20c5c9d9551b8c0e0f9c43853b3a62e103422084430c56309c775951b2766181c1f482d103ba30445c986e7193e29e443b83972a5b2e7ca95c5db174954a671a8d810dce21dca93cba7072e2e3a9c7c4d1054a5374a6b84a7004615143af8ebd088608f49c75525852a1e42a91c7650999548633b925ea9bb0a94a6e86ed2a3d535e0cd94d6aa3f21c4a8ec34306823efaa50d4472941512e5d98b9b0642512aa8dd317081a0cd4a0f55198682082aa8bc6790b91533e19a94ceaa2b513414a878d0f22145440a5513832e497aa7ccc27280b30142eb8be69fd7328c20c90e887b30f941ec82d0854b13447f586ed054a5134a02802322ea3ed40cd801ca80b13441528feb0dda5134a7c9317280a066c5339488a9d317dc3c5857310295016a0282a51fd61bb4a2684d11bc216ec98b94e9292e11840cb818d2a261d6c8ea55139f460442a74d44d29d2299ca42551184964baaa02c2a51fd61bb426894050bee231c3c5550d978a33545cb5509873244daa81c8711f620ce40435405854a3fac376944d09a221c48ba8de1262e17340cb80c314ce01128bac0210a2e5012152cfeb0dee13442a282a522ea131ca8195090cca534ca864efb84963beaa87c5d5176954363b3865102de05c4a16950b87760da2a84cfeb22ea131c98155078baa3022a2fc63100d551060cd86770146007417c872aa2eb13447f594f90b7645d41e38a3d08ea4fda8bad50328be1344a7c862b0c6a3f0c98b85bb1fd60a940cd86530dee1514304842d0e5a19dc27391750ee6314423094d9062a0bc4613944105a252b41fb88bb152a354444c950597b652de2ed8c0aa2eb066c3b2942d296e396c8ba833701121182a2fcfeb0eae540c26894f90c6a3f0c152819b0dda10b433b80a329720be439593dd296e517aa81c679054952dea5b844929bf19dc00d42a589a2537c152550181461caaa7fc7d70e5553ee66a8b92a60741446134a6182de05c41b342a59fd61344a7c82a514c24c0c82f949729cb139c2e45497811e5392a49c3a529254c0e31585bb0dee1bb42a2875b260648bca168e5b22ea0cdc59253038eb618ac2a2942d06664c0a530c2a509a253e42dd8feb0c561bdc2a28765285a396c8ba8a61066e525a152c4d129f218dc7f586ed29ae0a94a7d85c8a9b34d3c78a42a589a24c5c7f586f70dda21c422794d91b4211cc23482d103ae0a92a7ec2f9119153ee5a488711d8e181aa7ccde109a150a61999428a9ef076c04454f5976e2fbc01b8b88a58b239496254f1874e524aa4bd4970c0d53ae2b9801ca9d34624a704a678526006c3698a66a91f0ccca4754e1832e064c043833f018d35767218d8110ee2f145be8c1f1aba2eba7f5d4e109a215147ef94e9033617dc33b8feb24be173aa70d4e129d2066c26894cb262e16ec2a28fdf0cee028c2e7925f05f253ac22494f0a9e74d3c1b154f19fbe496c266872b10e20084011876f068a0f14a77c1ff269e)) (q (ReplayFast.packedGroup 6 0x4c94acc8e450b764c5c31595a5293a0f1c51e8119022a11fc24080f705a23efc149949eaa774a845e38c21185e2dfc5cc8bb12766086c3ec8c6b072a391a868c7d90e253916acc84c902821d9c3ac87630dda4c94152956107b243442df91c32a76180432980c92542139cad389d90b9e5544a9080eb020a552417683c70fae120c1fb95bb18422dfc61b8bb12766086ca2788b71c8a0df2addd2a11f56527445b8a97133a092c5b58b85173a0e541aa55b996ce392c5c155b7aa7a4f8c54295b5811e50e2ab0d5990992050437b83bb269e5582aa6c4e70b9d3a3eac091c31d1d52cea5985cca64b0504aa687592649349e3cb8d26ab67320c26685452a8556c60e68870ab3f316c37155998dda3784a5a86f70c32019c93488708c07180c5f2533d985e186c60346038c063082934c6050e123b1a8afc8dd22bd05060a092690c6a3782594d4f504962ca2934c1410a8a4c9437b933d0eb637842dd862b2b32567cacc9325267a05046f0862b0b761d6c2a286f724d2396ca578337230b461453555a5a41621c2accc2a5267a545c38b8f3ea67b55340a08545264a1bdc99e87651bc216ec31595992b3f2f141258e5b295e0cdc53455998c5649a490594aeaaff3eac44c533daa9a050499286ed054a4cf46f093170c5623ec3b983152b1a309c16087910bee55d65a485c8aac3482c1b0533daa9a05042a28609264a1bdc1528de10ee616ec98b862b11f60c54a6c958d07ee54143b983150e5a3eac44c8a891506390c6c08d1f10ee0e4c24581a7267a52b4a3d95610ca6172aab0c5cd01d6042c07b827b008a084411492b514ce2eaa99ed3c51ec24cf2aa6c2a52a2e3cfc2b884e6aa8303e492f4141a64a050445695410dda52d430287092b31552e8618870aa831324697532998362f045bc954b175509de32986ac8143028492f838e828309dc0a09328aa6315bc27354a3a9363f0c5388d1f2ac1520e12a8c34a903176c6065329a9064c0a975c397172548460d99530a24f31ac5d55097978600dc5ca40c181820112685c24b177509de0a0827698b306442e945cbaaf622da13bc08f150a1c220a0d4a3264a1bdc37682a502821d5c3b282770992470c62c90970b961e34aa48d0b0c02449ca4091c30b9655343c6512791f255022e5c7f32652484400d85cb25d64e74893954b14d1425e99286ed02821d5c8e184e72b4a06442e74c59a64a1bb413b91c30992528c0a087650dee0a9462c95752852092c84b92eb2a922b4c0445575a38623e4a1490970f1a552468586012a8355fc1e682c106321a7c24450978fae1fcc994801b25d64e748ac9127143229a4444832307360ff40189097152e22e2a4cc019287f50fc51a4d0bab263f4c14783dc98b34c9437693c910e10e0633586012a72062441c883b0d5d09de99281410dda52d462c878b0f221fc438493408283528c99286f70dda0e040a08f392aea132413b88710e5a1d6c79c959f293252c45388ff11a3e31e468595410149342e401871724224bac685939cab3f396c7d8935f27ba3a245108a69145a29bc3eb83991d6631aa13bd3250dda528c0a0875b1e7255d426482772a0655da934c24b28f509de79c85952b3d0506a519269264a1bb4152877302821324ad888fb04ee16fc0b3806b062a563213bd1cd04ee1222ad8d5a728fe3592ad7c0e30b7d56b6071936ca38714548e155a3851e563e18582d0aa970ca41cc954a9c574d04a7b43819c560e02a65c045008e479a715d4a3264a1bb43ad8e2b21a10e06a5193250dda0a940a084c90701470628a91c0870316fca9e8515169254ec30085cf29960e04a9f553baa7650e299ed33d008d51ae19983a506c149a6a5193250dda1cb4ad192690eb63ce4a35957509924d3cabbc24b28f652c2abad4b50e12563aa35cf3928d613249a78595293252c45388d1f2aee180432995750b7d56ae163842aaaef3ce40b1842b05821e34401959f07b951ae265958f0a7e567a934d4a3264a1bb41528773028213249a7946b11f649a42df8677078605b4273842b058e173c082848aaaeb4a841fb80c902da10ac160878d0fae55d4abb9490aaeb55d454e8b9aa8d75684273946aab530e5c54e4141a96a132c62c878b0f225604033801f0282023c40a546b8cca1804a3585d0ab4f023ca9d95a58cf61802ad1d4a3264a1bb415295a30eb643449a78333074614e41c487190f1543468688870ab474c9437682a50ee621c4acdc33d2b354346868833d067e288401b8a32ab43145433385fea9ef1e3487994f71029567e33591b6ab33058c7638870ab2f1804302867d150956561e8958b82fe04aa15ac82d056a2092684c3d51a120f4aaa9c8892aa5528eac5867f0c020a94a51819127be023c68ac4e71a29528e33f808f29455506aa085beab17565cac59595264a132437682a510e219e4acc559d99fe2ac2acdcec5067e0eac6f5559998e2180446893df2872031487988070ee6006c92f94d923ce0d12acbd5950fde0a9479f5595a906562a7a2c1631e8947de0b691f6ab27019409a8089053d56460d68110ab1f52d462c9581003556361e18484ab1719e4a5a85feab134e340f6558786522eba744c0a51d122c9254eca9d10ed5616641953cab0719942ff4fb99f722f02301c61b180505060a093410ae6180aaa0d5810a1e55243c6828f2a81) (ReplayFast.packedGroup 6 0x38acae38141a88e0502715c76d004d330e75e94188edb23d451e44cf8026020415284cf298a57c41a0932c899f422c3849443068257f2009c02701020a943b68013197217fc300934b2bd2332409e83e30596133c468878310e1133e29c952f0a2a020426786d32bae38aa267c5392a5e14540448ed30f1a1bb47a940138eda020415287850026106c20c806b0a7207669328fbe80270a94040878500261db433c82a501021e140ec84cf24ca330c7a9c6cb2ac1133e64181d9854a02043c280270dda1d648e1928b1ba5004e3b6802701021d8c64184cf0c0a0f8c3c787ef1072004c0ec476d81020a947a588ad0eda5092769c8150eb2320a3b6c6790ed92cf61f587908edb1db415280811e962cf464192650c0a55843658caf9da61e4259ec76d054a02047a580270dda1d6474785fd07de273e1a18fbe8edb0a940408f4b004e22b40ec88db195d076601387630102320c9328a2f0ed228b43ae8a31095e3d4c51981e921c629044c18a371a3e29b40458089008a011c72886530e1254bc0348067054a1cb4532888524ee22dc43787d7072229bc10d839511ea096417e9458804f576c59e876b054a02040ec876d0f0a194c7a9872d004e4b54a91853924ca18145348a3307c657ac3c787d70fde20e453288a51236221453647859b3617f4a634039a3ea29ba013cb3d0eda194c0ec95db01023d4c15284af0e5a3d2c96a952300ce01a429085390a7e499438488ad14d228cc0238045011228c451a8a6d145e022caf586b710ee29cc53c8a711472354465f8d1f18f21b8c3d1927710de0e441f68a6f0f0a009c33c8a64804f0c8435b89cf004e00e44428aa31222463c4988e0106363e44a228a6aa4ef56f49fe939d0fae49da7a5c3411e954b56aed8b3d0ee147ce47188ca967b1db40ec95db1ea60204152872d0dda1bdc8e18b3d0eca47cc6618539266e19e4886ccc30bfa531c8e1865325160fd414a829b00d605b496a910d29794b565348a33146200945328a6d2bd61f64adf528b86860f7c044928aa3e745749938679213b194ca0685fd07de0d0c96a8a69004a299453695eb2bbd2cf637b86ed0eda07640408f53054a1cb459e915d213a47cc993c341053a3d640ed51f38cf2194c8f985fd07de0fc41a1829b010e52a451a51f3a4ca1c243c5932714d228cc5328a6d0fae578a84ec1d9167a457437691c30eda194caed80811ea60a943968679281a17f4a6391f2967b1bb43b681d901023d4c152872d29be2cf466185390bfa52d4a6393370ca64274a7bc34306760f7c5348a6514da3fc43c688852b85427666185fd07ea0a5484e806a998718141f18790967b1bb48e180810fde19fc661878d2a92022459e8dd2a9bf576c3b954c7868256ea886c199018d330e33f8343027e4674a5e476d83b2576c0408f53054a12bc65c85ff0c024d2caf485390a2a04f414a910d1fbe1db4a9194c707da0d0496a8a69011228c401295eb1985531e14a813d19723324165951729ee1b4cab04cc3aade330c627476da21a0764040934b052a576c152876d081a0fb46e49519107a0b42886c08103b24d2c14a8cb9054a44341f6834125d144360ec80811992374a0ecd5f7298e574c04082a52c02422c302870903b257e426788ad221a0f8c41c885129be525611482fa83b30204b00908b0e12531c1a082a52bfa57dc0ec95d3099e565ca238f530102580484586050e12194caed94c71dd60a94257872d07c60c6c6158c270cee006c11482fb0fae20e445b891b152e0e4c24593c52a520774a4a827a83b3565c7a980812c02422c38495f7298e0d04152872d2c060fb47ac8aab03b257cab01d08b0c0a0f8c61594470e120d04329801f10e2075433b801b06260bec3eb8c27116e2a5c6c0942312360e4ca9b5601aba63942affc22b071209cc0ed55fd87da0a5ca6f55fba93622daacbd4c72ba602041529597027a57dcafc8c8318de006c3fe829704520c4417d55f9aba6576c3b844d18ffa238c26855f7aba6576c3b555f5984e560ca0255f38cee515aaf8c5ff0c0214e409b806aa98f531c04055efa116510aaf5c045008e0e4c1cb838f14dd576e04082a52bb63ce48f095eb06820a7400d95ed827a0fd2af5d5db0d960204af28fbeabd302049a595e7883222b28f9d1f32bcb0d0c43851f394d228cc0128a65145a29b48f995e3910a57861cd891aabbf47ccadf55dd984e30445c98b79175607a48fa55db81024f8c09f945314a957662b785730e55575e3679457046e006aae9c0810dda574c9f155d58522076aae9c13f2a6621c2ae8c3412b9539f6a4d8e7cab9f099c17d45758aea2dfaae6c3211755572e044808b010e52e2ae4c8f90d514cf699e8be8ab770a741fa4f5381020a9419a95bb2b9215142dd9317247a3d4ca6755c9a4a656eaae3c6ed10e1571619a840b283d570e3eb891aab7756ec26755c19222323aa2bd457003556fe442891aab7b1fbc9fe55bb81021bb474b55b39b36022ca06c78b2b02205279bca97152a38d46a8940d03ba3cdc1b044819906550a040c481010256caaccc10509055586044808b010e473a992c4911779349ea4f8d269c8b08ec1c44d2798322f2461b8c3117022e6c6938bb2955f553c92144818102133a0a0cc29184a519c5578a828103050424095990c6a0202240c1410ece3e8c3b186f70dda))) (q (q (ReplayFast.packedGroup 6 0x530698b945f054552fe0b780c6a9435284a0a54a9a8be4d2aa50c6c50eca004c58a948b190a539200ac7f30029517e316945ea3ab007492f91d4a91714543f8878a9f13110c7c4546d88062262a2cc7e51261505661394151b21510e87f9316a82f24c44c78304a82b4c0c00994118c5616f2a04c51101154a5e0349296a71f1b1c3648a54a51706cc427461985960fc20a0c6c70d920112040c01d027a181a009c0130a8a02047ef81410b9102063768619098e547c04046198282004c2a2928b099509ae13580130a8a186426952a597c2160c5e546198dee1bb413581410026151430c928b8946172293bd49b185548763528488a3fb2dbc10d8ba09e6f06cc2444efbaa4a0a542fd8515052243fc94583f084d7004c0a0854504d6539a769cc271b232f546c5c5db180909ae009931702821bb426380812aea54941354cb586324ce4168426b84d60d0cae347858eb2134a152c2c10f21050665a867b0cee19e433281410f0a004c2fb8545054a134c26586ed0dee1d6400e940d1b1619440b781711b22542ca1b4d9182e205ac90182e7198532d60098635262e050433c87850bf217dc2a28609054a12bc3968d911fbe496ca0a85cf2b0232d43b0830d07b20c2c186944718563b4c9a7949e9da7514432982d103ba03f49c79416996b30aca2386531969364600993170cee05042fc82a50eb2571c2638dc70102505414883430111362e4758d8a9a4f3beca7a4cc3891221e42414cb5abf632d454a47858282004c2fc85f70a8a182415284af0e5a1d8c3b4875d2a5e3f7c92d84d3262e18d431587850cf65484438958119863b3ca164cc3a88e0f2c75e828d066a36441f883f7182222645c98a8916f22eac1ca81e924391e1646d8ed2861b0bcc177872a828305041868cc287c32f4c2ec8be482830c340a084a30026194c30484c70c6a18ac1f08785184e545c2e78c2b294251ec21980fd17551e161f080130c5618d498b85bb0282131c18684a70946194c2a295170f0a3b143968c2b184e50441c98d270ebe377e7ed83992a59349ea7787708f0b194c3968c511856309c996941087c30a9400985f9262e15140a09431051a0f6699c83f0861b050425380130bee5604a18414180260a9404081410a8a132c2fc9317052243fc1a18a5485230d0414883f484d754ccae3414180260a940408785139e17e41fa95c7052a4c5c6ef40138026008425284a704d605042ff426b915a1814384887107c247f20a0c67902820c343298013094a129c267826b054a50c404683d90cca510c257872d09a6019c9348d270ec249dc7e18c2b271e5022693c72d0ede3f0c6158c2928a24a9469383bb1e6e3ee2a21c4a50dee1314a1b83bb269e52faa18c6770cf60072a0ac67b2a414cd6333866b003949de1d9924090a3124460841418cf2199400984a50c0a04dc384830d0ca6129c267826b095e1cb4a23814129922144a2893350ec249da99ac85128a2129c257872d10e20cd46158c2918220c2464f8a8b1db24b56a608c048283004c2528605026e1c241868653094e133c13582a50282532293bceeb282920366088309a5aa2e4a0a0c4a70946131c261806b266a1d84184880d24ee0fdc0a05335851a1dbc43883e12a320b44993c2ed28614b5684d8b789f6f0fb4173848490a31bdc262933910a201aa7c4c31309113b4e33e867f11961ff400e430d8eda09ae00984a50bfe004c2528021061a09ac302870928d90dfe1cc8ba08547315c7c4426b8cf20a94009830d094a129c267860500423edc135806707b2134a135c023004212943028fb700ca0a8c0af870923fa129c251837f04d61d6c302815f00ca560c47d848922d64d74395426b901a1dcc33b801d061e120c13582fa86ff008c01084a50c0a3edc03282a302be1c248fe8677003a1d943ab83130912120c41c82fb04820dfcae346a1971207a45b7430d8026129425384cf25aa004c2528605026e0c3499a88ac861b19e400984a5094e133c3028709061a57d42619339026e130c0358ed30eea0a9418a93270cce007442882730d421212993c8fb2b193b4e37b84c500d65324715c40d10a30a34ac7430d8026129425384cf0e121814186885107c221c2428ce2b0ebe1d5c4288137094e3a5c96a8023041601ac76982d09c5704dc9938e2aa84b08bc17d4c578bae315a715c85110720a947158677003a49dc96a806aa6a317645cf532da9162e4a93bc28d2b9e0b42715ce2b0ee13b4e14694c89c571bdc262867700d600741469350861b004c25284a7099e181409b8709054a49dc3af830d066a102c25383ed1c560b9c7694e2b80464cb4150430da4ee004c25287090e5a181409b84a7099e38ac3af82a5061a0fdc2538ebd2bb90c36011820b094e128c186806b0a7e3af4a1287f910b650c6174872aa84b008c00e9419847a5762186c4a7265a0c3476982d0a65b00747a982bd07da0cec5b295d8a5ab4b5461352778026129438484a7099e49dc993cc2726724b562619050a4ef38ac3b882a50cee0074188958c9ea715942b9885a9da70a34179943100d538ae2638cc38cca53e2267c7092386560400e4027861e5252009c0270102004c2678e2b0bfe1804a6295f119922a141f1940f0596024472886ed0ece330a715c02701023c1c33c8081099e004c845860507c20fdcaf7940f0ca6) (ReplayFast.packedGroup 6 0x2bf489385e314421e5493a929314452886080872d072e21dc5398d8d0ee61b14455908f29ee4a1438081dd03ee09d41ab8a21019203dc08a512791560404396908f224e44dc5ed8d05296d44de4558101289e1cb484791271782417c32986652bf60a8c54a85bd1aa21824a7d512797823c74a4d8a711a3e449a78ec8771632176c2ec8a6f0b7a18ac788cb8d072e2e9258ccb87072e2e7a537cb89072e2e82080c8ab211e040436287ab14de2c64380820503fa4bbc287851700d64d7c78e8a64963330dc5e487650f561b148478b9b06460ff43808c3517022e6c1cd872d03ba3c42537c1010f561b14455908f16321c0410281fd25de143c28b806b14de44dc5344a6fa11e2c6408087ab0d8a1c0410288ab03fa1d94762872d14dd3576194950894df4bbc287806b274a29bc5b785d916d929be97785170a1e35741c9839914de0ce49aa4d5da5de143c0358517239a4c0c6ae53a581ce52629c7c1350c013576977850f00d6145ca278d5d152e22e445d87d70ca61e34ac994c10c014c0e0358433269e29bc19c80db07720d8a8e6ca21226f0ce478ec13501b64d9a58cc8ab289e04043d587650e5a2c646198bc504962e5c5e2832307fa2df436280311d5a341478e4c9982b6326278ecb7d175e0e546ae4ead93722a5c1e888b905063ab258cc8ab02021eac3b2908f0e5a2c62649c3fd06460f4258ccb19192634141254c939a0a51ea489c21912252c66a27942314e2347c58c8c93177d2c663628b19117231ac5b480311705324e9508ff1284629cc6c6959d14e231e453c8cbf0d8a2bf459b8b6b170a2e7410d913706f210e46498b198fae2c62649c91b0e1e08543898f1d0d7a24040548c9306ad04060808c2a9f8718ac92941019f8622ac3b2810123992956407860082033b1436386c914aa040493551cda652309a8e0cb9f0bb24ec2847c6f304d53f0e39688ab0eca30ac6148c2717264ca47e18877073634147ed4fc39f86178c5398a711aa236344db8d1f1782092c66a8dbb0d0e14d45bc83fd064600c483e839b1e7622ec6bf8cff22b62d4c58b908e9f270ff46fa4efba6723faa660cf9307e522ae2858efb222a1edc3da8cc1026e1e5439691c1183e30b461a8c3317b21f644559339269618143c0851507b2454c221912091571824a2f8ed918122a2c2c188aaa38304dc99c94c1269618143c085150a2e0f641f98a6d22a6110c1a0943ea21b2e641cb8bb0a217526c45c509d881a0b0c1f64efb984e142c37990510b7a18ac6c84cc18a161e5439687ab0f821efc3e68843108e3bec6604feb86764e9277dd339026e3bec0cd844326064c5c3028f17003a146a660d339026e1804a23860902d612341c98cc128c13bee0d684889b834c5c3004c6fa81231ba518c3e70a22181a50cc7fb10b5142e009850b14321b143808a311b823b24a7b8efb1946457420d806b0a1e4994ad94efb8d8a0b2ca8a8efb22b93b26362876510722aac3c64dc19fd6229250ccc270a16370450c940a9b83370428580130c5e22949c78cb9277e4c0a6e0c50b00261c046e082011946502a6e0c7731bb6142a536c3431d9128c66e082051945286631a82a28a17004c3968a190a161b14885909d146253dc5328343027e47348e0940d0a1e29b4a26819b2739427684e91c1281a143c2fe851714d20d0c8868a6d94da48f41f7510da89a066c890510b8d8a0d046cd829d29be143c28a878d03f601ac40a8137289a531a84ed4f7239a29a2518c50b1d32142c3628a190e5a28c48e0940d0bee145c536944d033652f400d943e94db4704a0685170bfa17dc28794c7221a4272518c50b1432004c396910b14f228c465f886125c6221461087d90e1e084436294f7239a56cc536850f0a2a0d0414e94bf03b5442e50c872d0a161b1400994f7239a442c97481f71d7a508a518c0131432142c8858a711a3e1b14a7b91cd2b6628c42878515053a52fe0fd878d269601ac40a944d240547361a1813f294232e43039515289a143c28a806b297e0062518c01329ee022c04495b31462009440a850f0fb21e3445c8295155610b49a5806b28be09cc0b8816b239953de28b84ad0f1653be2b8940ca9bf366c14e81db0a2a1e3417b88149293252445c5499a62e170a285c0130a161b1c3649499184e539c935954f0b8152669c7813f2aea181a285d499002653bc61394df0e0207dca608cb90c0217fc09b806b0a164ba2a77cc2729ce16f43808201262d539e33282a2946718042ff81370a1601aa01cca33299600e2a6fc2010e01528609f8cb921fe0fbc303931728be05c429d8650a93328643b9544ba62e16f2a0ac40d1eb2575258ac6a908fe1aaa50cc0130eca505450c8e990d8a522c00a939d027a512ca638b14a89710b422a944a9433505436280152916528450c867b22412c563808619955618641034a19a9425054362876500261cb450c870103fa19ec362801529160074a4c4a2d87724d5250cc6c5002a522c58a8653190a1e343c887d70bfa28640cd9153298e53dc1fa4a198ca6006c8ac801914322214af08a2ca94350543b2801329423a64a6f54bf832e52faa6fc6c5291600548908701027a1b145558c850f22537c287934b1556537c103806b068205c41f954df859607ec1f9834314d1448600c9120a9435054362801329421c0410294c9a696)) (q (ReplayFast.packedGroup 6 0x3eb43038fc9003a20ec0c486b081ff07fc18b944f0ca6389c1688293051e010ca4c86070a2a2d2400c80ff0ba1526619c94988087010c02383b704f532d63298cb50f625322acecbd12b2f17645f151858a1e366a8a5c50f02de01aa65ad5192296565c3299517052a01a48c281f3196946163299517052a55b48c2840d14d9566e7c895c0ab2f194c315934b062e0a54009928711f2103465a8273294306cc246514ba2960a8a95cc34329424ae400c556d8da2145ca45801501014b3619a92cd00d54b06857956d0fae4b028a5c0130ca654648a594a8ab2728d42ec8a76a2974a1c14a8317190a4ce48a58278ab1f341478e514b85a229b40f9914aa50f1644943558d88260c5c14a81ff05a155ee0bc869699830cd491e8cc08b6f36342db8356a7733f8453486d1277155be09f83432942359c1fa867b053600627f0c6d306823f82a9bc17b0d2d54ce6cd8f4b2a5f143c99c552d86865282a94c33307460e22a91c443088a4482a8cc0390ee1545e98b934aa8b70a4ca2d5515802616f2a85c0e70b7d53ee9d2806aa9f346fc5c254df9f22323a2a8c5510e19530688788aca97f36e481088baa97b38c481054a393e2161aa4cc0bd06cd4aae3f9831308864aac2445461a47a0cd4a1fc3ef07da04dc9814e8b911a3a2a16cd0bb1e760b641708258a8131ebc009928695db1b44576535f967e175c5a3535584321f9494853298a6a1b8a981c29500d54a1e3d7850f0a9718b42a5524f9aa228e43d093190a623b62874c041007e1c42764c405250d393e35487b128bd380e39684af1c9e09aa6f5c2bf249d376625d87a10dc535d62ad849b09b92cc647688ae9653517c354450b91f20e8c2c888530b1e4d3c9ca848488374e541c5410191f2530435686a9036216440354039820200e48478dd911e22cc436287b30a161c0420d8b29293933ee06f85c2883733ec6ba41018072423c20d8b310d8a1ecc380810116522f141c18deb04950406847803916621ecc362870108360404594c1f704024bbc651850f28550406847803916621ecc36287010202106c5948deb884235d61028ca322b92ca61c187b30d8a2aac3c8850f285618d45944cfb85961ecc36281fd221e143c9774b31984e00e48478dd911e22d141514b1d9d5e24266128c05208620923e3cbc318d62eb220dc0390a1635843e386f5026e106c8748909247e11bc6ba4a218cd61802484c0390a16358431d813702021ecc3758795211e1cb475e8c27293624246128bd517262eac1cb90f70b063594648490992122a5c6c08f1c9213380cafd48ab96f22eac7258c1a820300e484787bd0a16040445586c50e0208140fe8ca325de4574287910e9157309c01c87bd0a1604043b293032651040601c81010f7a142c3b2908f285a1ef436287011d92229487482cb194504063de862f121100e60808039186a30ac5988039186e22ac5e4908f0e5a2c7461586c51442080c1db8701214e1ed488a935f29b2145c0b7953c944330d45cd9491295a28845394b1d82021dca52ac6250c46380201cd08f14aa33ec9aa803906660e948534039a6aa29541d58a5500722e5c67d86c511562f146198101211e2c7454a8d511b7654343ca860929ee3a3c8e1850f2b4e4484a268ab31ec237aca9b4b1d94aa4d5467d86c506d600e460f8101185a1f64455944f211e22e445b842d0ca63d84a04959b163a57fca6554098d8a145ca7b92712763181c0b29114a6ab295467d86c5007204044558bc5006e3b145cb4cfb8072309a52ac039183e040461687d911562f14619944f211e1cb45d7843318d62a5c54a8e3f1aa226dc7a68a5519f6080c61386c50e021e5488a8f7107ee038478a4cfb978a30cc6168b5b15ba309c5cb950d1d621b146dd942f192614d43ca815105061e343c88c9b0a2a263440a82d3050d295601c8baf183e040461687d90e5a22ac5e28c6b152e38fc7218b7d04364ad467d8712807300e452a93039d8a49ac36386c901e9429e10186c5214e1c0207ac0f500892abe199870106ca1b1c3648aaea1231b147624a55807222aca278101211e1cb43b9820321221b1484f8701222a4e9452a913797b617645f64a558406427c3628701222a1ed43ca913710ee53041c98a55152a35447b883f7250b03841b451378f6a1e545398a711aa2347c76c860914ab44dc52a957aa26f22dc52ac65314aa5362893cbb50bb22eda848cbc121221e5438086c90d8e526c5d58c6b152e360443b839327b6553c935509198522f04a4d94a310ee0e4c8e08c6b152a35447b88ed907ee18241b485bd2a7a0a8c756cb4913b100e601c912702022cc684786c520be21c4332833d067e3efc15194f71ec64452510cd8d1aa236ec5988ce6807304043b991271156423c3968a2125421b14a278f1d14e629c46a88d1f1d5a10b49d98433175a2ea45c187d907fa36ec66a88b70f2a182432994f70e0217fc30081dd03ee08042878039026a01aa756ca711a3e22e4875909114e635446c083fd1b761e547564a2191564a845ce81010e5a22ac5c2839710ee29cc6c6944f177e2f0c3ec891b0ca61dcc89386c5211e28845db91370e02427c3da93171b82473640785c2a26f07741008357262e258a510c8ab177e04045e187d9289e1cb45c2839710ee29c468f8c79231e2f1c9408a791d5e29cc6a8891b166e) (q (ReplayFast.packedGroup 6 0x493c68f86291f2220e262bc877072638bc58c4839957a2cec7008bdb110a2c046dc88b711761f94216893108762e7c19d93108a072f4c35b872d1072140c43b8a731472380ca08450396320cec22084a1a67250fa1c0d38f262e0e043d7951487034c5ca3092cd00d60fa49d28cc104d5040607f80392a321cb42f1810115ba2c7c5ad8c1f182a2f646198beb0d6e22145518381172e128454a88b711761f5c2168503178a3a1c5d795070b4f0eac18d88f91e4d140e5f58bd92a0e10b4ab78665277221149fa44a189721adc51c8d5119c637643148ec903c638044948dfb20d2140c5068327120a135c250438198661adc5f58381178a22145ec85d5181234145d78e8706522a545068d510b4e389c0d98cb487034e3c5ec85d518121994a54410181fe00e4a8c872d02020f841c0959d07c244dc35b944f18ae2a8c2ec8b05167e2b045db8b891f5a21dc1518d0514dd3eb619183fd14e629c46a88d8d136e493c68f8cd52b8e22ec8a39021130e056c0a883591a67078c6844c57957a2c0459d8bb517962e1c699887718ae341458c4d3394e629c46a8924f1a3e571c76494be8703567489b82a3110a1cb441c84d32b1e29cc53c8a71197e347c4888db911760e042cdc5d904f10e065e58b87085a2cec5808abd110a354492786291d9238044989339087650fc19d8b9e820300e4ace83e102020a8a08ed5c72979040608e80ff00725464396883909a6040435b80650f620c5c0ff8381152e38fc33295c10b350e06a2783808203199408048398b2250222cdcfad083a07ca1c0c317117610b41db841d11f2121208ed4e72a324e3c08040ff81fe309c07f8c33110a194ca8c811d0b362e5c41c8bc506460e0498b8dc124e217fc08d850f0a2a01ac0988135224229a43f9831105325254ac9842d0f2a4f2a1c0cbc5172e00e460a8c1f0d6e194c39682a700ca1ec41c08013181234cc5448e3f2b821a2454189b507fa221488e84331bea38b464987d702360a0c857878d14d221bc727c0d926cd34ce32d8b97178a0c8c4428b5b163e2b74329950d0c12187c30094bd250e046ca248a949073194ca8b87b1062e55b4a2c459b823a194c01c859b262e49c42ff8e510a1e53ea2cdc11d0f6234ca2c4c61f0f423b6208ec0ff1866221401c8c15183e1adca8c8bd9048e20643968beb0972531441c8b97023a18a43d1959e823b2b7458f8b5b0baa2f1419183fd0972221435b85e31c9e2a245418e3513ca27dc68f89b5242e338c2ce859b03c624044858905123e27cc50e898d12521624684811d0cc6012c26c84fc9c9f2f1419183fd09721adcabf86090c46393c3738a371482274c69885af06b1393e5ad8ec915ba38044c2832307fa1adc58f865303c641a44fb89b92172342241cc0ff17d62f6432985d51812393c07f8bd917d653142ea8c090ca652849c3801328be20e2a50d4c50ca60194a5092972b795286a509518a98b03fc5f58bd90ca6175460494c51c9f210c4228e4ea98b5314a5454dfa5220b8445c54c5aada546418b9459881a3c729c7c7b12b194a1e442865b0cba38c4a5e8e0128b222e278ec29514da07cc5344839a50e01ac41c938f14d103fe01c80ff182203fc614959701fe00e4a8c94df1e3a4c5c2de826b0a8e1f4a78ec0391dd6194c03480651e3a09ac9008fdf1c06320c3ca8023193e2a2c76c8609298a538a78ec72d0ca6310c78e54dfa88e3bac5398a391c061cb4a6f8a731aa22f04acd95c78f460ffc7b8559b8e5a29c468f8a79197e29cc6a88b53162e2b5460d8bc1249e2444a088c050cb619747188c8ea9bf29c468f8a79197e29cc6a8865316a62c5c56a8c1b249e2444acd93171b8217fc09b806b0a6e570c5c9862929be194cae455c381ca170aacdd5c3054e29c468f8a79197e29cc6a88b53162e2b5460d8b93249e2444acd94df980a196c32e94deab370c5c206959aab8701a40ff80e5299d565e07f90508203040415151cd8bb22f5278ed05f1e3903fe07f8a1f0f62211442186530072473498b8dc10bfe0584aa4cc830b8547363298b29054503fe07f80130ca6552498b8dc10bfe143c8e655938da6522cacb801aa70f008c3689386aa9303fc15180130ca64a1ca2f806b271e194ca2f927100264a1c0359593107320e4369948b2a92069442755978fe6552265ac8f91b9d03fe65a8653007203fc5e8948d17a20e04acb559b91f2470207fccb50ca603fc1c0959b2a0957063688517095a388c7e4559b81fe004c2de8653196a03fc1c082a7289e1cb43048d3328fe29cc53c8a711aa232fc68f957f1db21e84adf865b0cba566c66a840117222cbc5588af52b81566e55c959aab7f2eec66a8b8cab372e1457e8b372b362efaa3fc87720be3c4658c85db1e2134ce0098c42870301a43158d3324e20e04a3f40ff81fe0a8a021c1ff1c4e07cc02140ff81fe32d403286532b7b18042ff926d2b772d242e955a7970e53262ec8b8883e707cc14982d0907320e441d86a8a9430c5c03488f9269e470207fc013196a5464396860901fe44dca508a891b02563aa50c609062e55fc47c83f723830f0ca5040ff802632d4329951903fe03fc5418d1f224e34148e08c6b0fae42bc7d694998da2145c55d4fada5d2482c72fc0d71cbd03fea8c8cb5289e44dc0ff831700ca194c71380ff05a21b4428b828f2916) (ReplayFast.packedGroup 6 0x1f3ab12c85f0bca164ab11d6230e821ce45bd562397ae1cec5b6562191ee220a91dc1fd2475379636287ab0df61bf4a5a8de4ac3f1b143d586fb0dfa52d410281fd25dd58760fe8cd8ac3752d4b0cd581142a1e42930c5cd0b92237493051b39816300460191b31819585e1dd83c52875389e7138be2ac2b15242a0885eac27092c5df561197ba2fbc8548c0ca2630334898560f8baa2f4a5a0c6b709222fbc5ee8b411819583684b8c30ac1700dc5c7560985ea0912b03cc2f0fb230dab02cc130fb23062ab5c08f2ad5580e2a487d49f5f1b247d74aafaafa3062375c6ef0dd62abab00c5612bff14dc2ca55198d8a1c04a7b820503fa4bbc28a95191d560222a8cc8152a3157f62ea8c06a5fb4bf444a532597924c945e155f997ba30e45f755f78baa302aaf8d5f10b9957d65f38bd50baa3012af9ca891ee153aea758bb6abe317245a492faabdf0b141658488abd70e545cb52fb8bfe4bec30355e984020b42655ccab1641448622784512241578e3e481fb0e0157861028700abbf15b428d55db88ba2342aebc16300d54ca62989328abab2e3c35b8b90aba7239477a55cf8d7a12faae4c2bf19094ec628b927127624e1aae0c201213d56fe43786ef06c154663629518a14f0edc85355bd8a2a2aeaacfc18d032e045a892d3b50b9928be00c801b224a28baacdc3b703ea0da2a79c3b729e532ae2878caaab2f0c54241558f82be1aaaa5dc889297556363fe844f119d55d622d952d010d0f76357818902be0f72ab6c53b0c0d324e4448c92aa4718042e18193287154663c68a150e01541e65187c524454b3628a92cca917287ca4554fb87362c1aa21c5f9288553b6aba85fea9cf4b546144e1987ba007470c54e38bb22f6aa65c45d119553160d886aea97f0f0c24554bd88b23f8404454b78c0250e42e144cf8da2145c2675495877a5252a50c67911915256a768368a91b03dc0225481a5d203dc2e6547f997e3abc3ee929105ae209aa2cc29528923214532544faa7a170aa24c29514d9502631c9337114d4f2e17781d104894ef67208a7ea77304fc0455007911a401a9d2c0e31f994e3e63988aca6cf175c5f44f4181c23d02966cabb2a2d393e09f83431c9d4b069809316a50f3414a5651b38922301a89bc60915321aac7578577104942e62bb86aa845308a49de4e05872e3812021c29d03b500e602180390ed542ae3ce861f1db141062eb8be29c4f2fa42488bec8087010c61a8bdd1c4e52027d6c0af01a1389e3328e269e3b23bc457848d035a361a713c043186a0954713862b25153aa667d8c34866341a419888fe9cb70d04aea4e27808630d46f1cbef19f717645ee4cc18bb22fba62bc34107e529ae0cd90aa94d30bc41f74839803a378a418d339088612221c0ca391b1a4104506426b876e07fc13d40439bb6010a080c3ab01ff140c7b094ca81431b9c29987a68087010c613804320a200e45358d90808702841358bc510723024396951917b203fc6198885183e00e460a86b715462d6c58f8add020216942f1804310622a5c54a8e351c7e35444db83811c06485cae38e31193624344c68c57172e170c67d80e72a7a5704287806b143e29a414986d3066e4b0262bc957064650bc64989f7016e04ac2d18079001e0a1a418c88511763a1c2168baf07563fd2281c33d1d510e0651c8d51242e0472021cbc5110a1cb430493170c6618dc3d8831700260e0454b8a951c7e3544ae0950d03fe396c02143818f6222dc45d8e870fae10b45d790af07563d8453486d10a2e3f22135c72d0202028460f8039182a1adc1358a971c7e38d47018c570a0655bc53488310701140ea8c803902020284619888504d62a546a8872d183e305435b8a971c7e38d47018c570a0633043f887f32242066c8d94cc180720404050826b0e5a307c60a86b7152e38fc71a8e0318ae3304534813f1ace548a281c609262e22643d8831707ee3c72135c0a11866221408080ff007222dc45d87d7085a0e0409f834321fe09aa1c0cfe1277229a43d88a1f0a2e4c5c88340a1820200e40508bd114d65232050c10101420e047138a97152a38d46a885db1f5a302c60186b71c06140c84095be9f5b00e45354e2790720e04a2780ff116e22ec21687d701420404a8c85db28f63a1c5d283c3209a417c7fa886f15f520e6080862b107129ae31595831906504241cc66525150e06050872d070220e45358a971b0221dc2ed8393171a0e5c7178ba494d70e040508a6b296d20c6a638831027a564a660c6d3053a39841a08fcb0f1a145403287952a2e338433d81dd0146515a62bc5172b8204dc31b860494d70e04050810101fe221445b88bb0fae10b47f085db2ade29ac36885170f262aec14d94312a2d20e6080951900724e3c135d31704d50e0608080390c5609ae2de826b1906441c50f40a1820203fca8c872d17b60e045da8839170e315c0508a97152a36046a8887728fe36ec58c867b0f2a03f4ac98ac3291102865c38bb5110a2f4c59d8b01157a36e445d8e871f5a10b45cf947f075619dc33d80a1045e4f1262bc88517a61adc3158c57152e38d470185bc98af2ed445d8e87085a169c5cf4839976a22145e986b70a062a5c45d8e87085a2e7c1db83332099140e71a8e0318850e06a8c8bdb110a2f4c08080ff0e5a0e045c38503179e315c5398a711aa2))))) (q (q (q (ReplayFast.packedGroup 6 0x15c439353d3a7a621c2a39d45528e5585e3eb9294a69701a4316934aac232b6c5a0408994d229b41a08088ab672a2444b556f9ee61f32ab0c1b10d65557644288bb01e23dc294ac88525295466166820ca9d32ef45df8bc9178612445e3416782ce1232a66c1b102e550ee3628295222a1e42a04d0910df614f40355361878e4d829e7c88512914ab6a03833b1d7a1b1c0a093cea39f489c1f950918dfe0b3437d508f976655745d44e1b9bca04f4a9694c7010d3796046808f2c7d34b6474862f1c36502499b85430d512d0601386791dbe57c244ec4471199180e7829568804f57d43b680271bca402430195f10cee423c43794e92415042e5c88b9b17324ab45c740278c0657c433d8677201237948e7909128760c3cb0b91b31c4e194c51e908f10de53341a2802303ae074c0e684e704f6173c0858d2d1f56186c0138483289a1e5444a8a831a3e172c6118c3116823062013cfab07ee11a401387d7113a2a0c68f85cb155e308c5a08c30a99b0084061954ca11f3ea443884e70da659c26f2c603211e291cb0f87631bc9423e36288710c0657c433d86771cda349c1dd8fb1067255848479519222a1bd420f836902de54f428b8089299955863018e6d16ba349a848d0090c0657c433d8677075e42443b691cf08923d8455995611f521b44a74c51729d24884934951180ce01943ea5091875e180caf8867b0cee4244362887115a60cf4b228eed211e544404484490a2e2bb42e3838f05de0bdc3c94e7d9cfa3b628eacbd509722f9a854cad5162e2d4c6474e8f959a2c3c5a58c8e8c0757d43b694d31d1e389c85486530cee19ec8c38602a1533a3ca69918723a93a3ea698dd3280e590cad98343215219dc33d8e8f08865332747d4d3280e590cad98dd3068642a433d86772672533414d808907e2145c2fc8e8ea15359eca764603a366473c221829b2ade55843688517190a1e4c3ca87d72152308c61086031cfd42a6854861b1cfe30c460c86b72c2142a660b8c2f17b61adc8545675811e023409e808701020a8429d83d8a3ab4964a7692212cea5584ab7813f088a110c6b391d4aceb59d4a7b567b8ca204dc30385cd0a2e0112b3cc3af1c5d59de07e83b52ca24132b0fc7632c3d29a653483f2aceb12ac2e4567381ae3efab38cfbf2cdf03dc2e7566da9ce22628c3c341230d590e36296430f5652d400a8caf0c0e1814a188de0acd71f3437d56698b560d52b33c5d517ad59962ea8bd0ac47588c60e8b770ea62f4a94fc607253e1802b31c6770cf6006c9a652418676114c9205661963a2a62b2fc5690c0d59762ea8b9eacb718ec6518d611ebd5966165820eacaf0b3c66656558a8e134a91bc2cb246d5946051838cac97171c0884e8f8d8a3a3cb288604a6b7592ca924e479c8e22e224bc4971131228e9ad88a2ac6f23d4b1b56538a2a1812b28c1372229389e7138be4999b1f54b018ccca9d3145c74794f72b0253a492c564f80ce01943e8526580ca081466d4a65a4ca2992ad9c6c50f6a143cac0940d1d1e53a42828607027e56ca91ec335247a48fc1b1820501c201aab26c70100261bf2b25c5fb07e146b639c91acac9343fc150564786760e2248ec91d1c0201340f28260ac8b0ecc7bc56438ec61ea2b20c45b11995026a0488a4aaeb116caba54bda97a0d0c09f919caaeb04f4a63808d0cfe55d4b1fc517010152f6403829b297a1b44a83c5170f25488694b960291cf239ca839220ac7b22ec45b842d0fae3f82aaed55d1761389e7138beeac771d9c87a56399112223461b4ffd911a0ca47fe47a98d8a1ea2b1bc763110557460be8e2ca9430efc7bc548991f20c4c3d587f310ad4f061d893c09ce721747398856a2ff113c8bf541581e23a1a53bc019003a29da51ac019003a006c51a4a77803629da9f2c02100460d122a9c55f0aa620aa3cdc79b03d63382918ceb124611bae37686eaa7a70d0ca0a534d8cf6522297fc6870385228e4518f06a5b3107c97f528f877a4f4a93bc81924ed492e913934c9bdf0cfc96c4415882a492a6d1c7ff29421b2c8ef8da311921a0cae848ed91da4f94786928e950323c45408def1a5d58d63ff88dd119219a436586731196066cae8c0a30e5602941788793289a14f496f52a791164a9a0f3d20503cd42c686b90b0a463222491852b9827e4ae2791d2051e45369639a8da4806322c40184e91911a3a42375c6c30dd551fe397947ea82f026ca0b541590de57427dbc4431f6d4dee1a09414a39f00748e75373a4be4dea859c16f26e5228e45190b2994b1e04652530b84364c2a97fc06525fd24463988910809f0d1c027421d8d7e0872517c01d145d4d5639a9354ab6f16ecadb54578682515a9ebc02327ad350e4458d42a57b23e495e4e538646394ab19c6372b5d52f640394bcaba719d4ae9426b862a09aa93bc70524ed53463e294d0aaa70c8caa95175a2ea49c2a17c889285d4d36167934c9c3b1b3c70e53eb87564faa9e3c66f278d4b5e36492d6a4970ccc92551f988ea47e285bc8f1216d58c64728de6a19b08ec8664fcb8da63f2ab17c66524c15636471958cabc71b24af15479874651e29b5c33726d54b7604892dc812b1b0c04a403591e200d29cfc8c7273d47fe25291fea44f0b3c91350db8f66436a10ec7dd043a1c3ab16c7db18bd58ae0558d08ac53586c37e56278a7a) (ReplayFast.packedGroup 6 0x56f4a3a8451014950263619643150a1becb279408aab71d3c5e85383811e4e0a8cac745182938666178743182d2d96807947511a211348ca8b651c323b1cb2f8728aa5b008c0e695df0a7a1c02a67c6f3002552e62ff8091011a2a14a5b5195811e064c22f929f0c0e008c36684a9232951d622792d2a8e7556c5dd5455896e323a633c6cd18ce0072a24c40d0616120aa20c6c3098e501ca208870945f29dc7288c8301021b34517544186860122637d6430d9e31ba753c1a71d4d503e3a4874b16d94f8e1189398a7a74ce41f653b98bb62f52966d3e30b792c9697d851b253e019c936467d99621ffc3659187297a0d0c9668b250cfa58fa9d6c0df1351104e19a94cf08260afc1f9538391a2064c94f860709523e9a58ecb1d15154cfe3fa8cce8cff117499f467d8cfa19fc00e53619c6a35ea966c67d100a145496686070da24ee299bc74724b94c9e3db86fc868b008401183451f514c6e06c85c0a583494c07283c125820f04621801311014966641878f0de3320c3788792a4331bc400950879472160c8434a358eba28d28afc8df0cfe3bd28acc80324313b7e5da8bc30ea62daa741d643095259fa3c2d6110f0a004a65cc8030f252ca65e18fed1759022e030808b0cfe3b7a51ac7f52635022e030867901152376367834100365154405968081172374030961114ee2ca451a94532c221d6446e8b2913522374594961100c229dc045801d27060292045c0612c2220240458c671dba4962594d61100c229dc00f813f1972006430388090a2a141c76e933694ef11649694a35946a006cb0886cf00c220242728722946b0184b0889a9009228bcb3a92d3003928be40484e10e45237603096112c6a2374334915f1b421164a394061ac2201843658b2880c3584476a8060810f023404383431a5917f66f9801a80c3018433d85fc9073221474188b68bfb2ca480480612c224c9c3ac85fd107228c400d4839ac22018459490090cca4c9c3ac85fd0e5a4d8441c80a514ee4e748ac801d003228d43eb861b145e2214012858325f94d8680487590bfa1d84aec8ebd04794c9e7ce8e812cfd47564018fe096532ca4afa4f9d8ade15cc39147858a8e1e12740c4e32a3d17f68f0880305361e4c2fe85172cae0222696d64907e92ca6332806094db0bb4174872491cf0bbc179872480c3584403086cb11ce5a14b0848e79ce626a2030c0612c22239c536875d11e61fdc2c7885d10aa0b245944cc9872a2eaa536d40f2c22239c0308a6d1a5a33243ac87cb0026319c9e94e6983d22db2664d61111ce590c303813f2cf529b628a88012b7a517c2ff48e7ac22239c3ae8ced00c128ce14a87b10f19239ea0780611a5a58444738e732b963a043b087591d2e082c3e594510e5a511c6648871067630a4734813d07d652e4519860914da2252519ca330bfe0b4425493269cd339ccae587610eb23a5c1058d2d0f96181c30084a928be51d4146944107e133260308d2d2c223a5c473875928a21d84396944707ee21c466486091cd13a064739611275a39cc9db4e6998522264536ca891c6a30448ea830891cf503cb088a6d0eb20184696934b29523a5c03288e71d0203a4734939126c13a0665c94490032489c8f04e69964a145c5904a6d80c234b4b08934b2952239cb3a952d2d1201243db8517003a200c59048e79bca57940434061ac2201844738e690d9e1b2c4d4813f197239cc30392970122141c5364e73827e3a0465c4e69ac2201843ae8d4700c239ccb08875d088a59d2030d6111cd2024403086cd0d9e1b2c045813f1972181c29d8f9d266f4a5c536c651054205c45364f9d9cd20184b0886cf0d9a022c09f8607197214ec3658091266e29b47ce8f0694631454518540f8682503cb084a3190023982030c061146151762b685691c3928c67398a311cd14ae627084ac946357944388a31011539a6b088e690d965a44b41813f1d0355b47404e699ce639a4222945c9cd339ccb088445088659d4a5c96110eb239a473992b9027e0fa497492712442321295cd6110eb239a473986070c0214ec28b92210ca251340b792b925d159d6b3f80a319a21c929adca69257139a6b0896871ce658440308e6890270be44094e69abca39a44388ebd07ce181c80495cb095251d417c82f50e5539a602488712d2a0f9c31d86071cd212a49d64e73ac224d6c3ae88e72a5a5a3c6a3945311ea239ca9696110eba5a4c0249695252e59d400e83130ff239ca024c04700921c9ab4ac5ff0c0204f4b3f84a900915a4ea9696890fda287c59281371a69319e2708c66ad2326a4b08567d91d6027a9add6112cfa5a449ad952d24424964b4796931e725a52b49d61126b654b4b47967d24b25a4491096932d2b018494b95cb276e12b429d865124060c341505693aa5a386c8f0968d803a006c974535bac225a449ad968589ca17229adc63926b61b2cb42535b8c724d6c740968cad2332e4b46968f8d9a1b3c974568d90e20d04b3d568b971e0c845d35689aa5a386c8f0801d0036012474453ad8e4e1c8c17b88129d134eb474456878d965a0c31c96859d0226a2b41d611197226a2a3ac81328e95a06392823703a257b498d535b8c724cdc651863b18e60a549ad4e6998e639a2b3fc72721e61c8ab3ed6110d86501c43883432cf74edc2e456438ada15a4391561f8e4a)) (q (ReplayFast.packedGroup 6 0x17dc25656d7a722541ab6ac5c10a8a16fab69cbef0c3630da022c0fb01ee17f402256d18b8e0664b3f513d9f3a44f4b3f56cf87ee46ba97cc8eb2d814b5e97c87269bdf313427182330eb61b0cb0f92991bde012419e8f1b25ae55028c8c4210f7a4642b66c39917660ccc5164d559aaa21da152d22702e21b442a284a5054a01aab65c4c70b86489c3804a65899e2992b64cb4300322d8ab63c887176600645d154bf9d563ebc74b8fbf098e52fc12b56c58cf61722b61d4cf28215b06b1a92c11886494cb5fc5450c995af676c8c5b21353f067e08684abe743bcaf956bb985600645fb56b980ca1932b5bc3f710715ad63658e96ad6730dc32b8bfc9faf3f5c61b56b18eba2d72b57c61312915ab63098be6ad573d8c03556518ade3c4cb2856a9a5e230dcb0388b689b3086c26c87db0e25249e1178926ad4f221476c88990a52053c99056a5974a195c5d156a391d63dda06ec0dd1f7d5a864458bf6ad3f2fd432b8c02aabf557c035569d9b8e1722b4dc5cd2a62173ab4ccaed1c47388ca4c52738f3249cab4bc8a90f763c32b4ace6b08ea413287ccc230e762ecc10d839506422d8c593889525fa2a2472190f92d272ecc611821b1c2d5a46102806aad1f07a43a3879721dd5a3626b84d918c53e167c28bfd1816182c5f64419914e229420c8f0cad131b0c6d38c4d08963342b43c86f09595a0e34085c8ad030f0c07081052cf500e600c8038965b07d419b8421165959ee9a7959700d5597e1318726acaf4d3c9e8806aac9f22942a186b2ac93159c2b986b0ac8705c42df563f898e3d8ab1ac0e707824c5408c562f884223ac45353af81ee4ebaaf3c3c914c5577e1e28a632c2157263628c2aa47f0cd41b1923f01ce0b3403551b5836e0b5c1588225236a0c0a930c66f24c1120624085bca4bf2ee46dd8b8a9ca72e746dd8b8291872f147298b9691832304461819c9f0317242e786810d06030c022925f100e3e02a5fc6c5222a1c0410281fd25de14ec03553f19772195c5dd5387ab924e1a0bcc0190072533c2de961082ef05e40bb8376a3e3176c5eb4f3d803230aa573c01927e119e65f78ae7183119a66678bea814b07a46084019803258bc33c4019814a19e433494bf23e20062768c7b11e7a215a00cd4bf0031362610286fc803319e43348f991da200640cb8d88abb704ac68454fd900e576a9a8d351174152fe4728678a8e31d6c87a53dd82fa0f5a052c0a5184d45ee1008cda814b0294828515f8f3a45ea1b9ca0d06e60dd2768d4fd1f31368636193dc98f7069ca5f4a2f8ffa532a33cc0a50cf231ecb088a2f0ffe3b42517cc7b22be31ec46f8c7b014a584451786791b4251c294fc13d253d56ae3e08858a4631b0c3ab8722a35308b48d4403386d600ca00cc0192d1929567588a55246150963ee9424ab17074411e55758436097aab6cbad072e2e52aadc12b07a955563678af6a84b0884948529984664e62910c74f0ea22db28cacedd185a304c3a48bd69dbb55548ca8bd8999f2f6425c8c1498d32f846348c00945f19e40528c7b2c22022c969880b05e2333c76e8a2f0d965094a2687930eb2488429e87d50b9a1804032926c945f31ec33c80a52c220234405808b25a60bd494c8091145d31eeaad8c09014a31ea963d2c706e94b4636192d0aab7029415155558e86556aa9ccc030e6e301aa96ccdb040201aaa91c96b03d908360e7820ca5330084366872b09524a62a5ec6cb0ec245620b4c48509164ce49a782cf02d210aaa5ccc030e7a2f3aa5bcb2517a651d63a48c0ea54b4a945f44c6f98de2f4c3a78c1ca84b023404893df0d9659d2a04d32310ed427e84f8606846b117411a833d07214e0e59790c116554dce1889424a61f305c8718b7ea5f7489c98752e9982e36b461040bf817e3efa916c33906c5148eadb8522a2eb080413e509f8ad212a494f4f3f83fa48b2500ca0110ed3b4e6178b9507fa2f0a756c2cf0f9d3a265ca8743171d39ce2278807119d345693885ff0c02143c0988a1f2a713166102909e814b19e405295f118b219e4a8b8e891ce60294b1f88052aea497c00e8d149d1318d43dd95e69ce7029433c8c59297a57c2728c9311eb9335e46c900a98e3562c1ea4c598cf2029462c862b1d5a17fa637c7370e7a2f5a62cd00f1da52d9636481fb0df92c96398873d17a1031639b80c48cfb03941b44291890e56ac24540c58e9e2f4a052c0c50cfa19e414880a527be1b2c63886012a46064ca6796748523031433c93df0cfa45d4728956c818b19e414886c3018a1fd43ab8f3f1a8e4e0cb3a40c5852219e4592880910162d94062863518b2502497d85cc98b32c9433c95de818b1b0c43885ff0c025554a9680c5296e4edc62c4b658d8621c433c940706864edc97485d301f60072592c2910d8621c433c8f3f2c7e2c9431b863316ca51d43ad9399045a11449c08722964b3cfc36188710cf217fc30094b92a46064c0629373299e31ba22dcc1717323f3c5bf42918522116c33c88090b92138c517cb250b9923763a48c1088b758d433c96850cf24e0ca3a9372852358d433c8a77145e58fc4048e732d1e237498b8cd708b604f4148967a99af20246338cd71d1123763009695027a2372b1fc6791dc558d633c95df0cf251d479f84512d0a4dcaaefc7170b9155b69ef9523014b1ffc9ef86cb262e) (ReplayFast.packedGroup 6 0x50662e4866d282931262668c491f7d50562e796d10b914dd697b93748a3b15ac28e53c98dfa1bec10284c900d54cae07386410b7d4b9ea0c801aa45f4e443c591e10a12006a916c2cd041144667ce967e9e331b2c3ff93c91a0d1f1e3e38c30965b44645f942638d9614f496f826284cf195ca0a42658cae3a1a0a3c65717c1035e9028acc808f0edc59680d7008e3efc19b9342808f138c59680d70092043c0a391152caa1b2c1db82651002099c395822d008e144cb43836084cb1b2c1db82650e461cac118826d1e32567c00d42658092043c0a391152caa1de4401801b0d960edc13283612d0e540a132c1a70d960edc9168483245e1c9c132959ea45f09d4acf522d84e2597a741c44507d92cb636583b706d22cb40d38e8304ce47e64008f1d9006006a741cb2d034e06cc1db810f028e595c29e930109ca566c1db86cb00363a0c401830f046252f465c829b090a23ec00c8145276e4ebcaa24b2d876e043c0a396570a7a0da488a930100925954596826f02312cb61db922d1659099e39182670e553a0e3658e831972006a596c3b70906566c59683629d074b9c1788e33888a006a596cfbf0d960cd4b4392e70f263344135c1970225051e0338065083e038478a87d4821f0edc21094f3165a09ac3dc8c730f7606b40708a2d06d2566ca3c833506723efc71988d9113e05cc08784832656064c23081470a2e32e2087c30f04e209bc7418191021d38ce2468487061e09c4137914d1d052cb621083b7063623bc6c38dcf02d63c72135c3b70842012413588d9165a4c0478a83632b36589cb2a833923f24edcb434b2d809203846b0965501ae2cb47df826b11b20edca798e33276e12b429e96810b9d3c6611882691d4e006a719c0d71c660edc78c8dcd245e525c9bed3b70e5628540514f1986be21c2719c0fd26f909ae1db94f308420124719826b066608cc9be938528f251ac082913b04e21232719c421003238cc2a4934702de3c5478c534780d6192c18a91c084d710841db94d90eb63c649a383351b7a1524b2b806b062a1234242810d034e525c051826aa68f53643ad83b708424d1c1b054f390de1b3436796730d395366a7982cd040653643e754f388420edc1b480e11b7a152403583150502043424654d98a9236f291fcfef116d44663a18bf89d071b2c00d8e83223147e643783370672572a024c04902be44462a394d895ff1d7c18d827c8de34e549c2415f876e3f749a7955e80930edc43783370672057c02486f123f248fc263854722222bfa91fd23f0a92570a91fd1f90de23a9488883b715fd47e60af86f106720cdc4378049076e355c8fc8ea51e32536457f51f9876e131c2a391f882bf0edc3af875b247e151ca7991f92de2057aa79c75b0ebe1bc43e5523fa47e53662a485bca47f1d6c3af83b70de247e678c8aff81ca595a50ac19b0b911bc6072815e84c71de4391415f8d96057c8ac826315fe0edc98094d929e61f543f6920684c7057c1db93010d961ecc639805f0f723c3c34e83692b3648fc19c8fbf142a170c25186f10e4e200413190f3034605cc581c1930905057e1db93011606057cb938cd718e6017c3dc8f0f28f20da40b9923f04e2120c0c9846096071d6c3af83b72602200c1188b0326021b2c3dc8f0f0e563f7c2e1415f8ebe1d6cb9283b700362004b938c7300be47e434e815f2b363a3419c8fbf0a262b3ab93c75b0ebe0edc9808b02ae4b0edc98081a318e6595cb0185470b895c8e0d29482ae3f1fb436587af10b25c7629b878a834b23e40d252db826218120d2c75f0d965c7418881a51a8e006a0d2c7ed0ebe1b2c0d28724862f1ebc2c88854834b5c7418883170ebe08b43f686cb034a1e2c42a853725b5069650f884d034a0bfc358571d8ebe1fb442b8f8310ba163cb8f801b2e3a1ec43f686cb0f264b6e96d8a42ae3b1d7c3f6885d0b1e215c50f971f00361ec47c186cb0e4a0694116971cae43138c256571f8d963e7ab8ec08d053e5c6e99c844509114b6e96d92deae3308cc3af8f7cae2f1fe43fb801aae2b0bfc2e94fe397062d9c7f8821b1e15050636481411fc55c4e4788d2f090d522e6b385150cee17fc0b288010d963ce455d948b18e6580a7bec6cb1ef95c463658fc8ae1f30cc41c8c34ae1b2fcc3a38b70a42b239490a570b97c61d0c5f45709857a0c72253c4a7004601a42a392eeae0f0e9c826570591c219bc4674de99d0e37a481951e98b324a7280ac1e3001647a41a9815920294f265a687929bdf27445414c4da53237bc1198c4d19a2065c1c684e327915c0e34186810035513e98b944eae0300f401f8e1715f15bfe45b82e511755bf63ae8761006d35de1e18d76adf7261c48081271a115be62c1860f25f9340e36287b3114a1bec2a28d02adef117c00d56f5915219144cd56f3877634aab78c0e718e55bbe2de85bf0a8e203ab76c63500c14cee19a841726763d228c1cd1f13a2460a37ac6f525095bae46f8ef7a2fe47ec77b801aadd31e5c7aa56e7884e229a8bec35706a6056415d917cadcb0e6410d80629a9710b46a556e39b721f8c2ad8712adc321ac433873f1c9622d4a8456df9a7e092a81fc7b30d8a40fa653cca708315b762f9852911295b6e1eb96979c5a0ab41434ca7994e5a5a0d7c0e3035e0442976c7952631006e00d92ec9c9323bc72456d98b7a))) (q (q (ReplayFast.packedGroup 6 0xcfca7685bf0b7a1814a188adf0986203c1f3810528910cfea2587d70a2e182498b95250f2a39fc44a86531512172471f8e22867b21bcaf88af315f649a2012cc2f00c2403c6188bad22620cf419f802506760cf4437824d0ede403c07e905f18a22b7c5618653269a3ecc25485bd22922b3c3048e7ca2632eb467e80610ede0f1c07e969504da0e32832c3210d6e0e5439a9064a22f1cd410d897d134e291454a8259231e4d54b719416a1a701e403d87e69c2b0c840f490d280c3018470a88df00c13d8607b937080c301846c792331f463d84353c3c124a64be43538e849ec32f5c5f48061225257f2030ccd1175a2e54af38b7b072a0f1c7d18d2b185e30c484b8f61085a018456d8c071c9e2fe430791169c9f0f1c44089a91f1e34ac8eb8e4f28a6547c9db8eb50b9e5484b6c830d00265b5c3e55117910226a47c78c1303d233445d68395185e0c8488b8357019216fc2e081190a8a05ac3265117986226745448ed9184a1e54a8f84e32ec136de6db835280c330bc5d68b7b072a3e8c97183c706422f5c5f4806117f2184c2ea8c0711ee06cc7ca848701920fdc24b4f61878e3e3c6098d2b25c630bc6688bad172a0c845eb8c31219636347b084051da6445caf3888116f63e8c4d481e906ae3094064951f0b82046408a8f2503164e4288bcd510c5227f46188b5716362b645f4806109722fe43098599259e16e450687a122613d866a886291b1a30c45ab8b1b15b20d4c7b8889906aa078c29a91170c12056c0648e01141a16fc8348be8935326a438a966e9c2b368c6124cd1876a417c62884e51c2a066c668886f2ced38567b08e1499a33144272905f033659dc668833d067e4df2956d39308961c9c88c838726f13cf620f84829c2b4edc2e38f1a9b9b066cb3a495d9cda58448eb8909291652f400d40bb803230acb088881299e170400c96c31ef237344ae9437088235cc05d92ac92bb30143b1949b2c22533c2de9317054e170406486090e5a148c4518c2516a62b546148c1b16f2410c5d58b93072a086c19084971c8e4bf4202843b08721e74854890d0cb625740d08d9e9b9b584444094cf0b7a4c5c43f942d0ec61cb479e841d040a526cadf8e151b9a1c04af887950ca659847dc55f592121dbaa16d6112d8650b4479876ea85b478c484d5e72bbe148c3e58d830e5a004c00c852328225144451942d0b7a182444a8a8b1d5e30aca28949b121150b62918c28a213442437451d781f6475a7d3c86f1b7b0cdcbae45238a4636f431795f49b7b148cb08801900c223ac6af88a91b7a34bc665958328593116475887a877f0efc6224b4589c63e9a291cb450a4618d4b3e48a391460064a2394692dda59f2451c8a326673ef461448a3ad425d5c469809f1e0e111c2a488a2a4474ccc78787c924455a86b508c2aaeeb0bd412157738baa5bc2bb8c24b2a1e53d2b5ec75309725af2bb7c7ef2edb19bc46456bd8f2e5af2bb5c43320555da604781ab0ce24c12bb3c2f900354b0e34092c2adf3221cb7c4805900a201c00d576582061742bb1c8df19f95d862e485cf03323ecc342856b0f155d7e34285c8aebb0ccc19c93b725ad53ae3218d2e9fff006c07c844b1ffd4d5e0cc9356828f051c5ef51dda9d62fba8a8d15123ba28bcb7b40c7818e3efa8eed1dd139e471abadc45109115d665e4832317355d5e5e0888f17ed5d5617b82e910ad5d4e46f8e38882f0cd420b91b107e602f40b0933aa5674c14033816b25655d460d988f909195d3e1648f0cae9b0c4c227848aac4f15249139626a01b40347ed574b8676120cba582bd07d95d2e19d831d05ce0fb295fcf0d08464afa9f4c31327d13a6e4e78cf08ce7113474d95d3119619cc176801a966318fc59852d7a5ae1c8aba0c3372e814a161de9284ae93086c723574791e222baba2c12307a51bd637a91149b43138c6d0561d80461b24b0e4fa58df63886262806a8f8b1d9c71041678842361c3e2884702ce3e924f4c6c313d1036e06d8fbeae871f246c449cf8ce6273aba0c33506724bbc2528fbea0771b143d5903aae7f121c24682eb063940fe2a2903e9ceb39d445b49cf8cea006a044c08914d2075c4e753a384661d7c78f9353274644ea9ddc3b127755cf647b824aa1f3160c87c573b8d8a461c6e990570686131c7df5739a882415ab9bc7f10fe6006ab9ac8e91149439687288948aa31cbc3ed855110495cce35b86bb044926961ca89a4896724042598c8c934b0c846b689a519295cc619a83f2ae5f1e342b687908a572004295572d8f1a1e4c29e8518ae57461c7df57298336006ab93c3ab1ae55c962a285c0a34f114c8d3564381c6590aa25cf252932512ab78cbd717b62f442488bd2ada3201cb8156a98f5a2fda451d33911d6228ab40c6571cfd597e31b9610ac4f0fbc84e816500d5572e99c83ee9ca3197472855c39f523efa75fd6a9184111d63ac82471f463afc606907f0776363c23a8ba506665a5223acc030ea638fc1238fa30436392c3898867077634ac6c78c0d1c8627fc97c96111f0a2f8423a80c909d616e223acd8f07764fdc08a81ad034e11d407580f702864ad46368bba8dd71bac4384c57853a315aaafc7e5086a22e2aa2c60f21ca3d52a62c8f92989414e35e9052aa071144a79c44f003508de00d82372682200c17d51b78ce246daa6cc6cd09c6) (ReplayFast.packedGroup 6 0x2332259d0df0dca1b8c0f184b2a4d34bdc2de52679b7643b68768c92a48712fc2dc50f5809243d2849d0930c7e038c12b8d6124134dd45b280d8a34f06649c8412d825a031a8a2c5bf04ae0362898c5950ac619b42e44f4389aa3d0a28ec4e304ae2d542e4863d0a3943e66058583185d3e0600c8f80a18b5084b3645518d6e1542532c01914c9425e00c9458a06b0064a7b502fa18654fa804c87300613f9600c940c854b1ffc1524fbf911a557a043c139010d1e6e397879a83b70cdc0ed4fb38fda5c4275fc72f28493a6e19d91a69c6f0cccb8345238ffe38da09fd0090a45037e06f8fbe826704cc7df412d825a3efa09cc1391f7d035606a8fbe81b303647df40e9827e3efa061c0c31f7d02f605e8fbe814f029c7df4021804203a20a1c0210285007e00f81429cbb313c43b873f16f5390688a8e411cba39d632095ae9cbb1ecc4a4905d181539063d98bed1292538c6194d5391ca349e90d8e9a9a175acc75f4aa1aa3a374a4a4ce6d0de920865c5803717711bd688a86f51f4606b473546f595425bac3d980270dea1edc88a87b50f561e546858e7525e2349c4a48c2317362ffc5c08bb317de184c1908395112a208464a4949a5e2349c73a81b111ee354c01b8949177e4ce41e3973e9aa72e2c87596af171125269788d2712921f64012494991ee4bc44a486091b7d342e55096eb0f66009c97886f50f56342c693cc37173230845d88b7f2c0e3eca685d6eb0f661eacb118aa1004e4bc437a87950496342c6938e4111762a5c54a8a991c8635447578d53171a300c5d28b73064240d26a9cf5517f22fd46a98bcc9c83009c88a8f630de65cec9f84d279f0a39744a4889521d62a245418e431a3e22ecb528321072a3254b4f4d0b9fca30da550c7ab2c463e8c550842d2dd61bd43db91150f6a1ecc3ca8025035a0f1c6858d2702d2121c17e83f702da3e54a4e9613228a529a693c8f71a4d342e1e3933909060c7417383f1101e4fda550d6eb0f66009c97886f5222a05243da87ab0f2a588c73a8e41293a54ec5508a8b15063abc68f85cb2d4a061c45a8d0b08661f1c81e8ab915fa42c45dd4e418f561ed488a8e75085a5bac37a802702921ecc3ca86c526723d2c7204e7591ee19046dfc1b11b7d3906b1192f11c8230bc61b8c2117fa581c5ed8e75181539061e5962325e23f947208b95171643ac5c38b8d1ceb195c73a8e129c83588c7208b7316f640bc5b64e41ac46009484b8bf116162b245a38c03174a2f3c3ec84390876431430a90f9191a317c7bd8e4109b143e618084032289431621c889525fa39fc545857f1b623abc81e8c8ca12f40bc5e98bcd0fb216c2817d02f0c12579412b8fbea05f160c44a92fd15062a343ec87e10fbe22d468f8a2b16262ea434b8aa71f8d3f969788c3117362e045ee8fd721f230327d9c321072a5d22755cfe50b9139f6b20801a83b707f40ed4e659d56570a37ac7b5269e0eec37a8b5c9cbb39745b94d0b96e6195c5b84027a22a006473e8d0b1cca3ecc013965f2a15399668586c51d8a342c3d58e7d1cbe1edc3ca8fb3205e3994151502f8032307c6168c35178a30245d787d918d62a64757926717b13d6eb698c0c9ccb1b147328f5a9f67342c72f87b70d8a3ecc28b93b109c650c41868cb89f671b147adc8711f5e4822685cd0b2c664452569cad323123efa685c0191cfa397c7ad8d0b1eb61eac73e8e5f00325dc27adcf5b1cfa1eac7d9895d18113ece3d58fb312ba2faa7d9d0c50f5625727adce7d05453c6673681c2826b04d47df4ed3ac723eac5e34e7d8f561edca2f91150f6a39f428a86650c021654ac74e7d8f6e517cac14e658a2e131ca274e5f9cbe39940454e5f9cbe199473286d90546399688a81370f6e4c5c30285170f0254741f993ff19b9397e88a81371cbe315c0b886009cbf445409b8d352a3a1edc3d994651cbe3efc913816f26b5359e6b3801a9cbf519428a860702ca04fc03585051f7d34a60b78f0f0c6a037c15f933a8b5b219c43188950b5a1b8a624c549090e12140b582c900d50a963658abb1e3105069d593d881ef108408788a680c321bc1c681d5248500960128be917ae2b6cafe402582820a9403083c7201e30c46248339110200943b384c7212e309407b972a828305046178c4991d640ba0a0cc49077e0a944488061263644bc80785c101c62b6c61890970b7a30940a09115230e0cf4a7b8fbe989339b41df96a3185d0efe4488025067330bc44392e300322fe2152c0e50b82388c19c80e507820efc19b92531a523efc2a28c4906d20a946124c4983fe09d4b1a806a877f03941e08e6522260efc0ff8fbf0986590c0354339803e008419c931b1cbe494c10185451891388e7d186a78d4e363a57dc0e529e10cfe07e8ade804b018480794d3225e009403280e30b7e18dc97b8c2501ee17047ad833e8687320c1a1402580c21dbc1e3802501ca595cb929252959f004c7929200804b403c618806115b6301c567802500c203dc7ad887081ef03dc56f931a959f30bcafa945129362fe42d8c60f2d010096030900f15b621bc012833d0b7a0cfe641833f06873c94900878a867f3ecc2d8433d8c9a14ec2a4878b29de5d82012c061201e00946178c31183a304c35b8bd70e660cfc5e18ed3067a120421987d70c124a5219fc86f078e461c1a18fbf0a2e)) (q (ReplayFast.packedGroup 6 0x1cb47cd875f11223b0414b887714e2347c07694691856504c2229717003610b445d851b18f2021c5d5870510322d4c0c288dc8a37021c5d58f9b0f2a19845538bf7180a13942834185802e0c845c995c520a103b6216872d1f361d7c5bc88911d820a5c43b8a7118f2347c53989b7010e2eac382881926762f041948b1716a603b47f68217030a4cbc615418598221e8c216845f003211445fb801b0a9a42a4200974481db30443d18ad517824cec2168bab08be05d4230801917ee21dc092807b065229cc53889b7141631e41e983d71fda0ddc4498401037e03b40c285f10bde1274899429791223e6c3af8ec10e5a021c5d5870508be20641698297085a110c227933b185621dc5388d1f18f235fc5e08329231e53dc02888dc852f146c14b8c2a8a373e6c3fc8bd52e0a362a14bcf9b06260244448875f1d821cb40438bab0f2a221443b8a711a3e31e438f8aa708764dc460288bb172623e4a6b86530cc2164475a8bf7269e146c24482970d4a06c4a59471f97aa1c7c6c54297866a3a341f68871052e1b3407448dd962e4cba38fc8911f361d7c760872d10ee29cc6c6888505a6021c5d5845f0f2a535c2c8871f29ee24b45c983b929dd1c7e7cd879529ae164447c88910ebe3b04396887714e2347c44283130122021c5d58d7f0e3e10cc329865f1d6a2fdc28d8bc110621a942ff471f9f3623e443b8a711a3e0c4c7438bc1036620c222fc7a1182102962b785690bfd021e46e8bd51f361e548de808718565c14602845f0bb6309a043cc5109c6430c8de871f02060e441198b791e3602946688e37172600c40438bc08e3f46f462884e321861c7a052d1bd18a2138c86180a50e3f433407e8390814b314427190c3237a040c1c8871f1f364ee44b28d4d172630140528ebd02ed4ee662884e3218646f4081839104662de41c58393110a2f546138e9514e2347c45d865321b10e1e70e80f5070e1b34395533f8cda19c400d48dda67e138c86188dca67f3e6cb8b93b9180a19c4bb248dd9f361fd4615933f184e5c5c08187d717aa1c841c68391072610b479d8a971b02237443b53b9a67e4ee4613533f9f365c5c08189651726353460280a502ee0cec22a83910e42173a51ac7a1162e2d4c56a811d1781286659294748cff238c50c456590ae179440b40a5912215947608b7907fa0c8c1e5933b0cfe2fdc30780a51b6d19fe2b283470d0e00641254565948e3e6a22fc75d11b619fc3fa933f1ab2215422f856514694836396920d264554fe1258176a9ff0c6497b514d87724d3c070914d090d472647c9717239253faa8dc4512711543e47c866d0ce253feb8b801b0626215a7b0c5cf0b9203ec7b09118808b138c2728044a9ef30443d190a88a0f23e42c7951b0cce0f3428394f68a9723e42a583cd29ef01aca2f94c49d832de4a7b94ff184e0e645d58e3716f253fc613839917563b048dec0fd2726173a760d4f716f253fc613839917560ccc1c994510f2a38dc92b91bd03923b0492b8e37237a07249ca83332a1e11941b0550f8ee21792a7fc76d28a153dea288b7917260e6c61388f5073953c6224844b0035106e199841aa72b4e5471b54ef91f24d3c243848503620c6403554bd939e233aa34c8e30fea38e2a2cd4590322007aa2cc0c10322050aa2ac1ab2eb5468e700927303d61ba26dccdb90fc6468a89dd13b0711512e3ad8038a86f2e140bb8bc5173a4a84ad4543383c61b9a9b8c3970642463a688c7e31a2124b61908397080a24b46aa529b9efa3b445a64ef98ebe0c6c923885911f241ea76fc6b7147235445068d7b0692225a67cc1b311f235da0bbca3d02ee2edc5da88f71df12b4e3658ad282ef05dc6688bb502ee579c5b59433170a2e741ca92a119f22ae459b8afd201e28f41e38adb179223d44758f8f17762f0c76f8bc727ee2ef494d926f0b064bf49b88db70fbe1f845448a830806101471a8e431a3e426c8c79454a86705dca16d5e71c454c9697b85c4a5670ccc6584cf9a64a093499288f7264a44a40bb92b3176e4c9443d876116d621fc1c98cf9177a1cb46778bc30c122e14950929b0b7e16f406484af06ae267c64f909b17821e5c1c18bc6a64b4c945e388eb0c12400c5e0532597764acc5db860902ee183c5dc83c70b7e16f47c79584a567543c0bb93250eba2eec30488f729a62f1c3098bb90cca5a1435492b30b2a14dca5953259a9e2eea936c1b124d933b626a871295bf1d8c676483981ea2b7a0bbc83902ee2b6c5dd495b8d8e037a41cd00f177e0f1c6958bc728664c920bbc27f02ee543c5db417797860f1c5df8ab9166e403ca168bc916d63b7c5da8fa30fb2160ca6988810d4e2f1c9fb8b85286e2ee432b860f2df222dc6cf88390f3a1e7c54b819f02aa32347218e6b12b62e7495081a1072a05daa1bc0bb2be205e44a486c50bee50c6b0c964ca85b2efc80783c7148e3de499294d3178d1c2e434870b06f150ae2679425a186374a971c1e325c613a2a10c1b3075a122a9ffd3f707064cee99d9756a7ef2f1c76980191e9d4fc62879582a76f18d4a1553b1a4160d9a9d5ca6b2ece12229beccdb083e4a129bcc82710561d3c2c24c8fa49e244464753719f5649bc44a535b8ca6171ca7f88b6a6ab0a240e3534d8eb65a2493f533b803251a298dc327019a0d5a971c86310ce21ac1c048cd939e) (q (ReplayFast.packedGroup 6 0x30ee6128c1b201e49da569c95b0ddb1bb42e048398b7a2b4c8c48838956700649cb8c3b10ee29c468f8a731aa228e4a748ed318ba3ac43cb92c70c12035c44b8dbb211e0fdc200810b066651d461187df21aa526c1d18ab30a624a343744ab3874600646118b13169e3f148108175152222ec601865324e2568430094f10836006c55980c0a8eb0ccc6bd946d83ba509a9cbd60718414b1e43b8a7118f20ca46fe836b1a3e29cc6a88a390032178c62e8eb10f2e035c44b8dbb08024b1c5a78b13184655e43ef918f1ca2288a963c329092235ec3ed86b7164e2d8c9948c8d12524fbc4b692c68f8f30ec43b8a711a3e53a48478ed3155e1f1c43b8a791d5e435c5388d1f197e29cc6a88a3918d62b9461b8c2318ba3ac43cb86b71d7e4ca441388971c964e5a653c8e9194d40a63ac9028a8d31e141254dbdacc6345400d47858d9621c49058dbd0a2e138c3c29686a8ab1fb43c653b98dae21cc7ea87312e46308a65dccbb14d21804302856b003532ee09e8cba9cdf100c73790cea2d703f43fc905f158619b400d42c7889a0eb40d99421090e0b1c18e916b29953376213820519ba17041b184c72415109e1b2842706d14ea6412882f05620b6c645538981a2002cb1552eb8a0217b2912d4c71fc228c409e8f1ca41b222c3ef865f123547367d88e64a37b547471450d98d8e5b2a213c86f2d96482a1b3cf0f084e0d9a4adc6c912b50d9e3248f0f1ac2081486c836721db21bc90590e7898e1c0286ccf0f040a19246b085bb0e02578c4ad505b8c1e51b27cdc5db17193dae7b587129cfb273c73e4f8b83d257341ab47158e2a138cad24f53ad5a2fda78dc6cb2a3d33b667685c89d83185c4944dff8cde416c2e44d8b8fba58b2644c06b25ee1aa429f85bc98cf0be4a8944599196232422c89ce93b306ac00d48dd916232245ca88dd110a2e3c3cb889708023c14ae388b1172e092c6338b670e8e3e8c5c389d91afa508a4ecc5a50d0e1d1c3cb8b2f15ea2ac45398a7921e228e475789e71716285c4ec85310afe1354374882f04a613f2633d5a7172d28d62ec8b8691bb2a246c08b8f172a2d9c3a388b111ba2e5ca11904904952596a78904c91bb35441e588b1110a23749508b830866092c47b887f0726432a46ec24d1162092a463d0ed19a921063658ebc902f28e46a886e3112a12bc84047f98ce2436238fc54524b50b8e38882e30e191a0e3078c048ceb0e9c88941af835e309c3b68f9a835f06bc6c8437186e228322b4c19f0d2d152e1d592408a37185c7c541af9f3623e40408891036647345f381af0a3e2b5c9fa8bd500d20c64304862b0b1e2864999851b0a9635dc8e094f107ee4d3c5d592eb1aa9152e0408bd5143221cc7cd879511223b043b88d5510ae15941fb82f90911146e44891cd17ce3e6c47c81af15ae18ac999808117aa28649fa858f0c12147c18c81b32b1a006c22894551aee0fdc7608d54835f06cc7cd88f910e602043ca81af139e0c4c2278d770a3506be3ca8f9b010223e40d9854b0ca647345f38873112230aca0985691d82246c3eb81af0d660f3497b41af91f216442c787711f46215c18c831300d6006c0cc81ae8ad3504c61587951f36020447c81b30a96194c18d8d771ea6470421694f1033622ec5d5801b152e4e846c0859110ee4d3c975454b8e5a4c8c9068d77248e159c17c88c7102d147e97b8ad68a371ff43b888568a0f163c33f40818102309c76a8f9a893b238478089cf1191117eb42801a8103364404082978ce249320c2c6b101db06ac47c88410b225c6a043c6752a3502067cd8795010247246c840819122021c5d5870508be3e6c40c87950e5a1d7c760829710ee29cc5388d511b1a347c63c80ed093a00640098c2b28260614040865316a630442a597170036319c2a6851b0a0e53dc46e8c05125a28d45c984e50816147c636454b98222d4c0408891010e2eac3968f9b0ebe2de47608bd510ee29c468f8c79093a0064a098c2b030a03b45398d8d10e61c1422f881902ea23742198bc10a962e4caee8321080a07a4a7b83570cb617640648c051f9a2f9a2a5c13d18d9147e92a93a901d1020644880871756127400c8c2b28261cb47cd875f1d820a5c43b8a711a3e22ec21d891b18f206143828819162e2d4c040801b0a9a37fa040c49d11220064615808717561cb47cd875f1d822f5414b887714e2347c7438bc12826246c3eb80ed10e6023c09e8c6d2bba0fdc1f792550bb621bca8e872b180a12a499a8080893b03b47cd82970a3e006c24e8c2b0d064e2224ec54b052e147c00d817511222fdc999872d1f361d7c7608bd510ee29c468f8a7314163634439808717561c1422f88192dfe246c7438bc1093a53dc038807715aa30443d185d912522f9cae28b932bba0c8480a88931b2e4a9a24ec0510c2e35540a785f10bde12742ac8501162e439a2a5c2970a3e006c0ba889117ee4ccc076872d1f361d7c760887714e231e468f80871756117c32993891856195c32f8c0511f206ac0c294f70c2e35541fb848910a61ac20c2c017065206145e0451f9b223e6c3fb854d11222fdc99980ed0e5a1d7c760829710ee29c468f8a731416021c5d5845f11f252f4615851f2dfe22ec21d94f70c2e35540a785f109fe489228fcf9b0b1e194c75a92250a3e14ec35445078b1e141c2b4854a81db) (ReplayFast.packedGroup 6 0x283418d822b168617a46cb89891a1108ae26795fd01b208ac13e512d9aa233a48968b3e9f2b1d7c9234d6990e633a459f8d8d1aa222241fe832307963e545a196c91b7622643ca86091ad2070ca2585bf1f9b03241ac81dd2c9a1c0c36295b69ad3354444483fd1f2a22643048dbb0f2a33a459f8b4310e635a41cd8b2b2896095c9d292091f9935a66a8888907fa22643048d689f2b450c304860f168e35a41cd8397165645ac5994d6999d22cfc6c68d6899d3354466a85a51b1a186c3098b4716865b246748b5b2c2257240648f9516962b7c73680369f2b36349a68b2b160e0e4c7ca55c98b4a5844038806f00da0154028805307fa0c8c1aa835907263e3c74781e916564d363b08d4e99d3184c5a1861b168e36341fe832319d216bcae44ce999d20c8c1fe86131686186c5a386091b1a4d3406695c986aa0e5c6828b32a69b22241918a0d1aa236ec5a1806f00da01444db934d12aa262409584fb2aa54d364448323141a2cac3ca8ae9154a014c6c683fd12da06f477083971666572448286bf09d22d4c5a78b4b099e430c9a655c9891e1ae435e90c316964d345a741bd8dba06f2674cd510c265b246dd887300de01b402889b71b1a22241fe8323073600c41aa8c93285e03342d7812b141a255c67484faaa37185c6aa549d91e2402aa3ac31311f206ccba8848b244e4e828bdc3f71aa942461c9848c9f8300643e4c61d2906006430e965b1869187630e8019077e424448487c90c6a30c460c95e7184630dc3cb917b1c6a3b5c2578e3f0e5e1adc98b96992a261b4c3158c0d230e2f74af88ed30b0617dc7e0517b8032187460c909118620efc3e495e718461cbc9608635186e1e5c3158c0d262e24243048a5f151251d414a918717ba384c3eb949924b2544a848c0191947291c1df4b419f52037a3e4c0192bbe0efa30ec0190c3a1f24b2283be8f930064a418d050c3b00645d99641184642445a08c370c5e18d4651863b0c3a578cae687c92c220814100886f0d8e30d45cd8b8106425424a4e842d01d243fa848c019007258ac1df4b418032572484880192c82308c8bd8b412c2230ac98b8027040259325a0c019186222445a08609186a520c627945f14e608046a896352c9945ee00c8c3111222d0430483bf170230d4a418b1128be29cc6a89635185659345b281dd040a0b2c84b951aa1230064b20917b186a42445cd926528be4c5ca0e5091803259048bd9091186945ee00c83bf22f65842848c3470032597cb308bef22f64244a4e566180324fccb2fc0192cb718ac6f1564180325904a4180190c562fbcb208c35003233ea8bdd3170c6e45eab20c0192bce0efab1ac0192c6958e68f0801aac6b1e5401394471129424698b863721221f042068cdb098e2d9415f80e92a3a0fcab15c7670071573630e8d610e052d065a080192b992d0600c962b173658b4b1a964d04024c5caef8b41186958d600c95c8ac5b0efc5c0839b186958ae00c962b186a52841df562b803221ccb15820528be520ab15c393003258ac1b0886f2b9a5932b15c873244e593436180390e0615149a7561397660e645c04b4180320d1ca4888731a0a0064a41461d803218bc31a8c0d17de584c3618b410c39584ea6787c999461f245b280190c5e5934b2d97430596527484b8c2a996f04f465b55fd8ebe00e2afac3fb1a11579622195810a1e1282aeeccdf033957360138c2aab87345c41755bf81ce3582ad4c6bb065f0cbc4e9558f846609f264bc86f063e325aac2d2f11fae226461b52db82e205b496d8517018d0e2e72295410715557e315813d1441546e5c083bf17922e6ca58839b0509544e06c85c0a8eb51d45e454f780461b4c82154cb859605b403540a587562b0c1c5966329e202942e954b38fe61e3414793fca66f3b648728a8313a217bc3cb8ed91506347c54489ff116e22ecb7f87df02fe317c4f593370a4a12d42805337a66e16e405590dea89f4bc40458ed2a83703c4967412da57604b29b0d6e926c22a227e0c6090c664bf43eb8b209ddb2994a9293169873039466e43bf9f462b6c61c8bef077e33f46688eed067e0ed46288e6b01fa417c5a4818f00c215bc27394f10d0a23d46b98023278a513c615876f0f6e46821dfc3bf29a630da1dfcfa318722fbc3538b9b17022ecc1ca8bdd15b6303444883bf078e44bc3b68f8f0e5a26a46188c2b18321e5c77781771c9e547c5ff84e32df217242e787d703323c947e043bf9f4630e45f786a715b6092ca59941b0eda0efaa59cadb1f4630e45f786a7293a22445f7912f0eda30ac4a486c51542131c12b8f63206a0cf261ccbdd15b630e2a3accd5173550464798a3ca58f03642df528d83565c6a93bc4af2821064e0c9801e9f2b3e8c7ca50438f1a1e442b6851888ab0fb422a845300353eee06f83628e3f16fc38f85c09f17255c09485f2987730ec8974ecb8ea60c043cf8e109877534c61d4cc981b2044261dcc3b15b6301261dcf8b18761d646088c290ec22f543e5801328a21a1c66486090b7a4b52664c8a3184a17545f388951512267400c8c2b16f24b045c985c103d20324765949f0d6a21a475e8cc906ad3e2e61d875928a21d84614900f078e30445fb8b7917aa3e8c6158adb180a3eec8218ed90cae2a24546899d1456175434b8be7033e3344353811917562e4c06483951f15))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xac77086dd10721a4c11589b7068e13a460a8b0f18321e941cd9527055e419c806971907aa303c05586bf0d7a241c4858957128e263486291af01a113a66a8888907fa22640ad8dbb0a6a00ac11589b7064618a4274890d1936255c4a3898d27123424309887c92471b741fe8d8d1dc21a4c6168397175a0c8c1ac8d511112224444c8609019216fc577933c8dbb08ac4db8d8d1aa222241fe83231b76226474e85351eba169449186171e3e0d6401586dc9e3f248c4db8d5107fa20e440c88891d3a22646dd85350456185c0168c9b131a3de42f4896f1eba18246c68323141a06f4123804f2c5a4252491cf5d0b4a354444483fd107222646dd85351d3a08ac6c6834712463c7c0168fcd048e0e6c125915b0d0e285a7e6c9231e3e35446dd879711120ff444c8e9d136e450a491c3cb068e35443498839103236ec3ca879711120ff444c86091eba16946c6832317f63054a58944b1f9a248a7aecd5104561a4c8968add107220645f58a55130a25444448ec9186a3d741fe88991b7626dc6c68323009e44041ac85af019a21f450690c507a544b67ae8d51107220646dd879711123a741fe8899136e3c7c8968bef009e450e88081512aa63de40dc91a5131144060168d511b761e5c44483fd113214d474e822b136e0c8c4868c9b1e32255c4b7898d141a07bc7bc80b7220144b678f802d1aa236ec3cb888907fa226429a8e9d045626dc6c683231d92295464d8951130a25bc7bc887d06aa0e6c0f7800b220306e4aca487d9aa2222476483fd113236ec4db83230b5e0334506812b02fe21f278fcd5111120ff441c88990c1236ec29a87951d3a08ac4db8d8d06460d1c770835907260e6c015815b201a243464d892912ae251c4c693890b5e0334506887d085a43145938c2b17fe524426790c31e3e471461150c5886a10dc27d955a90fb324ca17887d09f53d766a8888907fa20e440c88991b7614d474e822b136e363419191af0c2e2fbc5608b05121a326c4948947131a013c574938906b12ba66a8888907fa226430b8dbb0a6a08ac4db832315d23d727f3d10519253de644483fd06460f4caa982dd22093d7678c8a0c9ce719bc4728e7290731a4c7a9883911ca19bc6138e739ce63d727b2c8e50ffe5db27a9c8391eca3d4c7aec8e523f6574c00d4f53907236341fe8323111235447ae8355019200647a94f659b1a0ff419188891aa220e47ae8355019200647b28f53913218242df8f529ecb20e4472917e9ebb23941a383930736403444c8f5d139e113c1878f269ebb18244728ad69ad305c42b386ae919b23843fe88cc98c72c7c56e8c6299d31d949234ae98bd2365c0dc955290730ff41e58d511072344c5648889113236ec29a8617045636345748ce7057224a44a28c9b131a0c8c1aa889100323e142d289b727112ba61fe83cb1aa220e46898889113200643498fe711223e143048393072e2ba45d24839912200646a8888907fa22647c286931fce182441c8393072e2e8c574c44d1fe920e66a8888900322fc47c88ac511220ff444c8f850b4a36ec29a822b136e36341918ce706aa0ae436ecc9b125226344a293888d271b7441c8d511b7606bc3b09261136e2ba444483fd113218246748d690f2e30043498bf29e330ae49c681bc99d3236c3f788cb085a324c14192590b791b763b088390dba35441fe889118320efc6dd95850f2e478c6184ae999d21d8636e8019077e577c36e8019077e3c643b0861d1b1a0ff41918ae89e3320e436e8019183218746c68a3907fa0c8c61196110d6e16f47018ae89ad3301c3498bf8907336341fe83230dba39b41df8edb07260d540649261003235444448891113218242df8f848dbb1b7447b883910fe0f1401b4839a8221b7636e8d5110725594012487d80f204aa41ccd5111120ff444c86091b761e5443e8d8d064620e460081c3180a1d9c36286fd03ba440241ccd691e32354444483fd1162226431083cb1a2618246dd879510fa08ac4db8bf3181e2b3460994672c0a3a747ae84cf12a2261441c83fd07962e9cabe8e2d08662a5c0be8c931c864ad410f8221050d35a6b7e8d83038521f66a883cb19d2584443e8d691eca46ac60086c31b7630143ca90292c3659327b2c87d1aa255947bc88f51aa221f4ab28f7919d258441fe88911eca1b2c8624f7991224cf466a4f6599d258446a895651eca21f41fe8891079636ec86287950fda3de26b4c87d19d258446a883fd11220f2c5f08dbb0f2a35a4ab290c517d21b2c3f688f50eba3de694d878c9ad3354444483fd1b761e54b0883cb17c640a43ac86c30dfa586ca61487d99d258446a88d692aca0f1c47b887d1ecb1d740124d6991ee33a4b0883c725060d1cb10875d0ec2582a674cd5115b622447c28cd495d322042df83931ec909363659454845708ac5ad876d04562d6c6a88b57049a2ccc5ab822b16b636346a883fd079636ec3ca879716a62d2c3628ae919ce077437e964d0ece2d0c01b8d1316c649845a34ae9872a39b45954aa589223de45a5424d91120ff41e5824d168e344c6dd889916861e543cb860916a650ac5a546dd948e070a115cd8d07fa0c8c89680c906aa0e5c599805500a201bc038805300da35a4747835903c607741c994fb165621cc6748b3f15d22a944db8d51111236ec44c8795035e1e5c36e860916ae) (ReplayFast.packedGroup 6 0x4cd414d844307d9222628b9499213a4e7c7e085fe8587547407483f305863332148d2f10c6204dc20782909067103484b48178cd6111470d47dd8da2145c267952528bd1f061ea95f88f13143c30e933900d6579465b8a67212d0f5615794830f122e045ee82af186a224497894131f56169c0138c190e9218acaaf95a100361f041ea88768f833eac44892f128262f741578c350b4e009c60c87490f2a21845398a3924ee1b8a3c4c2af186a224497894131f56169c0138c190f2a21847e795c51735169e2d386d10da603a430e83bf25e64c5c99c90968c3b1b4436980e910de1e24287933907e5169e2d395e50c3a143c28a9339196e006a30ecd9b1dd9169ea8e83410a2e3bb21eac2af186a0e4c9208fc329210f2618a806a855f2b6c15743bf9b362992157c3bf2bce308cafc8ca3185630c460683bf1b065a8c3968767186e30645ee87970d6e0abc30e85bd159e380c3eb9086855f328c6188c0d077e57e46c18bdd0b061d9c60c86b72d4630dc3cb872d048e2b945938b6317fe3f5c97896e926c25be492e881715061f743ed84b7096229744e88e11023f0ac49d48303131e37ec4988501023e19642f842ab87920394889925325821704b2196be85231814135ccbb0a2e5472095c7cd0f8256b205bc6931072003c61a80b71b1a0ff4191962d06aa0abc5c0907d29f600b436e822b1aa222246dd8c99113102de1358291048e20e400782af005a08ac4db8d5111120ff419183cb181a344c6dd8899057214d44868f1912ae283409580b7001606e4638426b90721b740078c3106360a443498c35055e08ac4db888906460d1c47c826b072652442d394f1085a16d4649942f2bfa06e41558bff024e0f52135c8390dba003c618883318321d941fe82af03ba36341918355019223e418d826a906720e400783fd11120abc0ee86930dba30c46c6832306aa20cc05580c911f20c6c148822b03d6078c1ea826b83660f0c67c85b504fa09ac051483387fa0c8c41c86dd001e30c44db888907a616be2168cf887ab091c593802d14721cb4afe87650ebe2ffc60c8bdd184623f4829921719010a4641c86dd001e30c43498c35136e36346a8888907fa0c8c1a388991c6205448ad8c0d07a6524421685a68257354444483fd11320abc4db8c93285e06e42f480b6814b4334392400f8dba003c157802d045626dc6a8888907fa36ec44c82b90a6a02940958c93037229346a88dbb11120ff444c8535055e0ae4016822b12521a4c58f83231e322ba405b8a0c82570abc0168d511b7622241fe88990a6a0ae4115800f014a24344d989470d263634191843300623c641cf8355141a16bc7d640a58d261b7461689b71b1a22241fe889106460d1c1e581490c4205448ad8c0907a60e4c47c81b3085a0a42007c9b71b1a354444483fd06460d1c44c8609001e02943108ec902a2456c48583d307264034216831b10fa3d747fa8be0814b35446dd888907fa226429a82af057200b411589b70646243464d8957131a02940e182471e3228344918833016e002c0dc83d107aa10dc09540b7855e35446dd82b911120ff444c8535045600b464d898d121a255c4db83231a1202dc095807902fe3f9a491c8890796001403980071616344caed40a5855e00b46a88dbb11120ff444c8535057208ac48689571c02003c4db8323068e1a1c47c81b312163c644918a0d201a35dc2168c93285e06e405b85e9142e04ac0399068801f354444483fd055e1b746c68323068e2c6c027883317f2003c60380a51d92248c1a88d052ae1029636e8c07079620e41a3960d1aa236ec44483fd113214d415782b9005a08ac6c68323142e056c8b59570801f1b740278b1b10662fe41e58839068e58346a88dbb11120ff444c85350c120abc15c8795005a08ac4db8d8d064646ac7c8890d1252326c78c8947131a283400786d728ce4e242679571218603f4052400f92da0ae40f7800b001e24fa4a0c3ab2b1d248e444832304560abc0168d5107fa22646dd85351e32283415c8c9b131a1a1c4db8d8d06aa16bc50b88330bd2001c684490b855e35446dd82b911120ff444c8535005a1b741158d8d29f60e6c8ad87a490670abc6a88dbb057222241fe88990a6a00b41158ae91d8116d60d9975109d3163c2f2885d1476489c41942af9b1a0c8c1fe835900561b741158d51111236ec44c853502b613a436b87a51b1a0c8c1fe83591aa2222444c85b5055d21f61a3839b201a0e5c7bc42af9b1a0c8c1fe8359111226dc6a88dbb055e0f54055811b20ce05fc216887d09d222640ad8795124603247708891068e0f2c485839b072e283480680d10d6a25044a8812b0bc6344c78f8f7999f22e9278fcf1f0b4e3e127aec8f928413c7e3b286fd0df607dc26390c301ea031a485cd8d06460ff41ac8889136e35446dd82af07aa02ac833889902b63b8441c8693186a10cc0688943136200c41cf487d89d2363419183fd06b23544444889902b636ec36e822b136e16bc057887d055e419c1ea817f0bd204ac4aa894501a121f636b815b0a6a00ac3d244e99b1a0c8c1fe83591aa2222444c815b005613a42d780af01a2354444483fd113236ec29a8839045626dc1918941128e25444868629055e419c60c83d5086e17a409544e991120c8c5068d511b7606bc6c683fd06b222640ad85351246)) (q (ReplayFast.packedGroup 6 0x435c41787d70f2a1e34b9a82c11e19205e5a385d5268a2cfa40ac97916bd1f763eb90d68f9323a4b7a47c7813602744bc47898f8e29e46b587888f8f014c02a806d00de01c4028829114fa3a3a3c4c2910e5a091c04d80972706097c1088cb124161e0e36584e30e5617248d385ce8eff0394394cb3f0e37176459d467981ca2cfa148c2910eae1d645ad872d0cf22cbc1cd8b3b16b6091c04d80970bb62d1c2e485cf0ce24e4443b872914f208449c546798eb22d6c59d85d9167e133e07283b919b90bce365872b27220e32161c6cb0e3208e411d96730036144c3c542918e36135459d87570eb21cb43658b5b05220e641cd8b3324ae2cba148cb5716b6026c04b809d1d2a29e47578d6b13ce20bc86384fd0f2a284a0e5d235060504ee09d86d305221f2426792c706b904ee0e582910f92133c1618bc9055e30d440b8b9b016e29cc09d867918320bcc43b94ad0726430c8e189648cf307dcb26413b8f920a448e182c31792205c5cd80b714e6072c26782af186a04ec60c82f3295a430ca78931082770a4409d964c85e74ee43a18c3082771f2414891c305862f2440b8b9b016e29cc0e584cf055e586428782f31862520c09d939d289a0c3c33c806b026a359233cc2af186a08041658c1918963e34a4842f385220b0cb0c850f0f92470c0e5831b05e6019416594b3003650f475342f385221f24267806b01aa16fc1ae41cb85221f2426782c3179222441578c3517021dfc61894830ea21a945cd883300720bcc3c1878b0f1a143c28a8789215e072c3ee96cd285219e460c4789a69e22223c1c4cf24160abc4488c31186a1b143698c190f0602f406f8ae70c011e0e57b948f072619e655987c685e720cc61182af186a0b0c5e48b810efe30c43a886a517361f243eb82f30d6a1b1436987831ae254f4a478bb285e720cc3bf82c305221f241579483186a2f245c08c310ea21a945cd95a1102a0bb417984cf24163f94287934f0cf20b447e887888cf30abc61a82c317922e043bf8c310ea21a945cd883305221f24a41956b2b423f94287934f102a0bb417982f921e600e461184cf03ba23f433c8c190efa1e2233cc8330efe0b0c14887c9055e520c61a8bc9170230c43a886a51736568440a82ed0dae082433c8de291fb4d3c1578c3503b6516c60c806b0d6e1e5c0d88f3d0726387a444c13b273a0a3c3c4413b82762882419c2af186a0b0c5e48b810efe30c43a886a517361b2c40bc2910f92133cad247dd8f16143c9a7878d099e1bf43be81cb0f1301ac06d813529991dfe5c0829105862f241578c350efe1b2c3f6878d0f122e6c55586a50e5a1bf47ea47898efe1b2c14887ed0f1a3ce43e48789051e36f23c4c77f0d961fb43e493fd2a160d723bfcb810f920a441618bc9055e30d461180390e7e1a945cd877f0fba143ca9e87888fbb133c3e0d20b14591e26267920b0e12564cb9b92ef0f1e1b1414f82e71bd62bdc42b847927c11dfe1578c3505862f245c08c230e7e1a945cd82910f920c6433c835c8efb1b146c446a5816e0e6c40d467980d2133c9a7945b0b53037c2df45a786664922250cc0d055e281a1f4d20b02bd0f6e0d586a52e6e51121eac3b92ea10d765f782af1d510a461578c350522596ca414291804e30643ca82c317920a441578c3506ba287c1ea8b9b2eb20ff46dd891915122a0c5c08e352e46308c35b931913a612bc2d4902d17dd0f561ae8a1f004e30641578c3527721e541618bc90bc60f541ed87790a2a0fa49ce8ae71a290fa65f7841f055e30d418983e90bae21dc606839311f23c821f4c31305a62fbc20f8149052222445728b6314e629c451c8d51136e31e42d68895112e56a43118f5b07fe326c48688f9036226344ab8e0d091242441438bb3085a0ca49ee837687b70d741ea82af186a2b9c2ff43d5aa16287a1aec2af2906359415780271122520c1ae93f10fa90d7616183d5055e520c03282cd083a0f6c1ae83e91cc64f821f4c19524e24f821aed53d06ba1df443843db85921074980943903562c0a1eac2af186a009c60c8c310e86520c1618bc9173602dc539928685870a441578c3515ca2d8c1618795004e30641ea886f06760cd4a8e8bb329222e6c28b83db0c1217fc302813707d6287c3c98c3129061f5c3a18c4b266a43dc5398a7905a632e42968a391b1a3abc611879b1ada24b4645882687b70abc61a8c5d1cf64ee461843d585860f5436886d30efa1dfc07491cf0c090f5616182af07aa0a6c22183f52c4e3294ac1948287ab0b0c15783d507b6589c25094650a1e1814a41933501d10f6e1ea82af186a11149ce85150b4e2aec3c983db07d232ec303861da62e2b9a2d3c51505860abc9cf94830c0e52a444480e887ab0abc14e83d5273a23f4a4143d5888a57b2161c2c306821b4ca998d9b2bca111428a939c8587169c5f782af186a0b0c9f943bf8a2a187400a801a858720cc3ee945f2a3a03a41df952f19750a464488fab28264bc43e0829105861f74a8e87891b360efc419945e858722447d594130f824bc440b83d505860abc61a86791e96110c9ce88fd9f825682161c2af186a224497894131f561f041ea82c30cf34ce4573934a858722441578c3525e2504c0138c191f561f041488a1f18621d0c3ca83d510c20b0c47e833b066a52b45398a390cf21b8a47ec8892952) (ReplayFast.packedGroup 6 0x355c59f88d500da01bc029807100a2015412d8fc501322d6c39f8247012e23b48a88a81165e2ccc7f88e8f2706086c19081e912fa16dc6d2478987461e24678467981322d6c2858b5716c601b4037805300e2014402a825b1f8a1cfc33c887707260e6459988e30d8233c45a38789939e06cc9f4467996c602645ad8679165e1e241cc90fb16651e2633c8b2f14f235ac5b1806d00de014c038805100aa096c7e2809916b61cfc04d809704be084410d8b3301070ccc041467994f235ac2858b5716c601b4037805300e2014402a825b1f8a02645ad873f0136025c1cd86a50e06097c59b8b330422115c19d839111c64d5c44e450b81322d6c5b187c7103202645ad824711ca142c1cc82c71665142e04c8b5b00da01bc029807100a2015412d8fc50e7e026c04b8c4f16a629e46a98d6b0cf1026604c94d316bd026604c850b165d19e612f821b1665026633c8b5700da01bc029807100a2015412d8fc50e76026c04e809914be20b461d87d92dd62d8a04cc2471f4619e45ab806d00de014c038805100aa096c7e2873b12fe1c0c59980992c22417c56d8e6b18a215bc0c797630d090266036806f00a601c4028805504b63f1433c8b570e7625fc3818b33076a091c04d8099013a314419f905f15b603f45a485bd0ca615bc5a380610c1228a47ff87952b022d4a33cc50b0cf11c0e036806f00a601c4028805504b63f1404d8097072a55d233cc06d00de014c038805100aa096c7e294871666086c5978321072a23d404d809716761d0412f897b19ca31e41bc80eb0b9e21ec26a87631b563a3a285c891048e2cec7d188168587072492b425b80e201bc036805500a2014c12d90a88523176433c425b848e0a4412d8b5d16b60b0c3e342f3813602743eb87ed105a2d5a161cb5b16763e8c2ec8b3f053f0ee4131c1b31d09096e1618b5f013601c4037806d00aa014404e805305e62d5c1318e8f0f2e1d1c41782c316be2cbc1798b5700a60154036806f00e201441318e8f03d21d1c14886cb0136025c52f8a5d12fe08ac860825b166e0e4c1ca82111666587ca78964684c7142c14886cb053e1e245ad82630dfa1c0c16091150e4a103c5a6478985e62d5c59782910d961e2214fc2f316ae2cbc14886cb053e098c5ad878987361d44588878914f2084475787dd0e49098e1798b570a160b0c5af82910d96026c04e82630dfa1f5c3ca8027168620ac52e8d511eaa353c5a347898136025c1cd908484c7142c14886cb0dfa009c1318792853f0a443658703053e1c92381c50b05221b2c7cb429f8d960a44473850b048e074411e829f052a3fac3c488010ef643cc3818139025e38823c4c6cb0e461e2488a8133025e138400d47898e061e2c251853901d24b7a14fc1d1264e0a7a179c50b05e6408c5a542f385e62cbc14886cb048e3df447381d1047a0b0c5af82911efa08443c4897d0456210459b47c99e8a5162349c39b14f90bce3f68b2f05862d7c14886cb00e201bc036805500a2014c1268e8f0f921a4c41482f30f1120a64be822b166e103c64e47c980a60154036806f00e20144148824d1d1e0b0c5af8a431efa334c25482112a3a1e2459b80b712f91a4e029805500da01bc03880510522093474787ed165e0b0c5af86cb0d2608443c4897d04562cdc1f98cd30f1a287c09b82628f1307a404d809704b61d3459d469385223df2285cb2f0d96091c038806f00da0154028805303ba2aac3c48e8f0416083cb2c81cd03920b34285945516ad142e1618b5f05221b2c04d809d0f2e1d1c2858b5b0e4a587c3eb88031052006c52e86931d062cda126c7ab04991e261238aab165e0a443c487c90f522d5a3e4cb2f048e2aac3c481dd05862d7c14886cb013602742858b5b20ae40a482a81cd0f2a1c94b0f87d70ffe200c157801b105629746a886931ee22cdc1fb8e828f131be41618b5f049a1b2c12387c9003204ec642951f0f111f26365878d0f2220048ff4789806e2cda285c39b0ea21e2458842c385220b0c5a590db1a06077447588ef16b62d5c3a8850b165e0e6c43b87899a1a431a285c035168e10848ae83670bae2cfa161c291058631145ad42c38d960b0c1cc839b16663b1459742c385862d5c3a382910d96026c04b887714f23abc6b590d716b2097a161c29111de0b0a179c2111ef90b0e36587ed0f5a1e2c42a85371a5e3922148c2910f922d6a148c50b0f120e4c14886cb048e0e641cd8b33165e1084a3c92d906660d846398f091bd60b0c179871723b51f2628582910f922cbc12392d918e658ba3e4c789072a3344599450b8f12014c02a806d00de01c402882911d1e1cb4365824701362d7c2858b470f8e2d6c3ae8b5716763e8c3cb8e1114ba21c43e48b2f072a1a4c599833b166d1f1e3608b468a172d7c3c4839300a60154036806f00e201441488e8f048e1f1c5ad839907362ccc59792d906663c240d986cb10661e543cb8b5711f2142c9f48fa327ea006c55482c32bb120ce7b28b63110a0ccc784872d013602744198a8b1d5e20bc5ab9257143e3e8c1618aa890670ccc44b889507ee19d459f86131a0a2d0a3e3cf870f13091c3c48b5b16763e8c3e396f3102f44a43e4cb470baa5b0459f47c7848e1e245ad8b3b0eba2d5c029805500da01bc038805105223a3c39686cb270625fc52f87c716be205c3e4809b013a))) (q (q (ReplayFast.packedGroup 6 0x1c3c37384d7036e07ac80c96fb228e0f4a04bc4231a5e104447787ad0fde1344665935880e3534c5fd406fa5be2c82036c9ef0a01015637f84a319b1014eb8193cc80a3025c5ad809916560f140288edb16c501460d18b5f01322cac04b8b5b078a01445238b5680a3025c5ad806d00de014c038805100aa02747e28099154a2caa0d1c0991656025cb518b5a813b025c5ad80992bce2caa04bc05300aa01b4037807100a208ac74780970e922cea04bc05300aa01b4037807100a2025c854409b91f2122442e81ab12d9025e04d8b5704b6014c02a806d00de01c4028822b1d1e21dc5388c79012e08444198b33013a3f1468d87d703462cdc0318fed16c610b48f941a380a60154036806f00e201441158e8f04b6025c108809d1f8a346c3eb88332796026c5ab887714e231e459980991656068c216960906ea3f2c190840f165e5cc40b0959a8347026c5ab8e3b16c60a445af888503450a462088e488347014c02a806d00de01c4028822b1d1e096c04b8211013a3f1468d87d710663f84122808d01224f2c04d8b5710ee29cc6a881a307ee4ce46aa87af0c121e3c1df91ff168616f48d78b3e8347014c02a806d00de01c4028822b1d1e096c04b8211013a3f1468d87d710661adc9e5809b16ae21dc5398d5114720fc41f68dc910de0c7ca8e87950f5e287c3d88793141a129440792030b5a170c59f409d81362d5c12d887714e231e404b821110662ccc12d809d166e018c7f68b63085a238c6ac409d81322cac3af831b2e3e290c3f686cb012e08b41188a33267201ac5a293812a3a04cc22281a32576577204dc25b00a60154036806f00e201441158e8f10ee29c463c8a79197e3abc04d809d0ff620bc3eb87950f2e2d4c5af8291169e0bcc12d88331666025c1088b6300c62cdc20887d70d961e3414a838312290bce04b8099165608c410888331666096c179842d1fda111c59b42f3812e4c34468429180a60154036806f00e201441158e8f0ff61f5c04b821110661c146d48b6327961e343699609197908ae04b883304b601c4037806d00aa0144029822b16ae0a441798fc50e6e2d4c3628c4f14f23abc86b87d727961e32179c29104562d5c04b821110662ccc12d8099165608c411686c328e22cbc1908b3b0e9e21dc5388c7906f203ac2ed8b4705fe1732148c22b16ae0a443ca822b16ae096c04d809d2b8621da115c7c701322cac3b28097063623e41158b630e52141c92390f308a22332115c7c70e362cfc04c8b2b0eca23e418d8db504562d7c44282f30e531c6c59f812b0f8d1b0641a86b285e723e404c8b2b0636025c10888331666096c92385e510be1f5c87980ed166e0ca42198e4684571ef46978b30812f096c04c8b2b013601c4037806d00aa014404e80530d822d1c47e8729012e1cb43af875b16ae3a3c6258a7916a63abca4e8814812f1ca43608b4711fa026459594d9121629cc04b8b4b0d86424c87a8b5f165e08aca8f8b36812f242c53c89e711fa1b045a38f6109aa53643948b3b012e02743a484fd095e25e4179872492f31b3ca8942f396761d2453c8eaf11fa01c4037806d00aa014402982f32151242e59d825b00e201bc036805500a2014c4858e8f0e9221da485c8fd0d822d1c04c8b2b1ec2139439483c31676096c36188770e9e2d5c67c831b11f237348ba851e91fb23f459d85d9167e01b4037805300e2014402a8fc50d822d1c0d9890b0cde34f44b292c52b1a03ec4b6c58f0035242e04c8b2b078606cc4198b3304b62d8c4858b5706365d4449f8d2f26724d3c5af8ed3166e2cbc95080b7219524fe31e898a91fb2cec036806f00a601c402880551f8a1cf43608b4704b6026c04e893f16ae06cc4b288fd16c525964728dfe927f10b404c8cf91655248e1b385c30992131c88793b08ff7096c3a18c4b1a2e435a24ec8e1093a3c043fd8e7c922b4d7c78788ac9217096c04d809d121523f63ec88fc92171f6439b88fd9a32313a476c13300d523a69b688e781c64dd2444c3c3155920ce3e3809922d62caa414c3ab2745205e07e93110b9e417c3fbc56f29e1096e12d87c68fbb18242a48e9f25291dfe2c888f92e9a11444e7801b0d5e152433f46f18fee1bc2381c88511f20c6c5398a711aa2347c45c842d1ba253bc24281ab07ee5cdc7b881af0b6f1d946da42918e9e2cea12dc39301322cac59d85d9167e45ac5998397165e0a44929932b0c7a595a04cc09916b6096c1cc8b3307362cbc3bf86c115de2d1a285c33b2661096e036806f00a601c4028805504b63f1404d809701322d6c39f850b0b6e2d7c43b8a791ad6097c10d8b3304220eb492b8e2f165e1a9459b450b8a1601b4037805300e2014402a825b1f8a02645ad873f048e2d5c3ec90d714be360472e45b780da01bc029807100a2015412d8fc501322d6c39f89150b6e2cbc210806d00de014c038805100aa096c7e2809b012e02645ad873f04be086c599833328da431a33cc3330842509a2dbc06d00de014c038805100aa096c7e2809916b61cfc12383470b6e29e46b590c727061c0c0ee8b3311de142c04c8b5b048e19e45a392ff166e488c9af46798f7a096c07e926b0e02417c6798c508b6f02645ad806d00de014c038805100aa096c5638fc48a1719e45af850b16ae355c59f85b7168e02648aa45b78cf22d7c2858b5716c6) (ReplayFast.packedGroup 6 0x131c846809516024724165806b0e3603749b6471b83ba07dc0fe8af115ea13460048b1f007e00ec3aa839b04ba343474a42cb91f20c641658a6b15ad0e76163800516261b0c3ab86fb0b76134430484c7211a077404a822b16460e7457e828515ea49943e0439d858e0014589809516024ce438d88f9073913461638009163e0e4c66e8af507361344578471b8c12001458982c7211a07743ab80950d8608ac591871b23924bdc0d5831924ca1234b8d8af507260a1457e471b96020e760048281163d08ae163839d04562c2a353c3ab18990b1e5828009058e2c7a268c00516261b0c3af8009163e0efc57c839715ea080c9be43bf8d861d7c11991d92d124eecb8b43b38012176c58f439d80121eb2163c5d916010a464728789058d00260028b1305222c040048b0f007e00ec01e8cd11b1e2be457a83211abe2bc41ca874d03d23612148c8eb077e0a4457880052bce2c4a148cb2300120014589824716023e8c1ce8b0923ae2c5c148948b1e390e760028b1319a22be40048b0f0e8e1e5c47b8b0b1eaa17545448b0512fe1a9c57a839521b90a460028b1319a22be458088df164e206447b8b0b007e00f41488a891c864ad42ea81771c9e2c12148c00516261b2c591888500122c3c3cb881911ee2c2c44a92930c122c140dbc3430b7900261e380051f1e2c4a002c009000a328400480050e0a00fc02081b70d6a1adc58b8b0f12920a4438987d7073a2c9c3ec8d9916350e7646588c9289a5c0a0dbc00921d2291451c8291073a06dc1ce90e9149626b400484d107260eccb8044d18012001443f439d95ea00146c780088523292c4d689830012001401f803b007a0a4457a87c515e20e7412e81dd1b2a2be41bc83291de605da1cec005073a0022148ca4b135a0024002887f07260ebcb804009963e00141488b2709a20022388ccf10a0f28bcb8144d1962e1fbc283400996022c6c39b8291164e00142ed8b0b278e2be42688c4f007e00f400444d187262c6c39b8291164e001401f8041072e2bd417f8afd065213443898b170fae141e8fd9503119513461488b27000a00fc01e8a4b135a0df421685db1f322c2a17fc40b066a22747db9702852300fc01e829115f20bfc58d88150a0e292c1cb89ad15ea4ad457e8b012b8a176458242ff8e520a4457c82ff09a2001401f803d0e2226ac53c92b515fa21dc1c9839707322bd4578840b13c51c46002803f007601046b58cbf1b561c4c58b8b0f0fae1eac42d885505fa1d94578839904bd0bfe1488af9000a00fc01d80410aee1644580873d0a0635ac4f38cbf05fe13f46d587110bb212bc58b8b0f0d6a2c143d58c4325ee1c0457a95c103ba0e5c12e8af08a072be401f803d135629e495a8afd10ee0e5c1cc81b326722bd46e78af085ff1cf401d804113ce13f42ec84af0b7a2c12148cb010bb62c2c82f87f90cda001400d94f1278a0ba4a104005807e00f41488b1f000a2bd43fd880f161e1f1c47888e516462c9c44287d9102a1c6c5258cbf072626b454c88b9116e10b432982ff15e23b9c57e92b515f234fc9bb85030206521217fc39905fd205e1cc9170901f0a4458f87290ff623c44728b2309222c9a140c5db1615043610183b706361d9491d828104fa01dc78a946b2c12043449d4077876e1d94101923b083e336c363967327b5002653c8a71197e31e498490e8800b0a4458f880f164e001439b8b1b11c21f1a002c80f164e0a4458f800510ee205c1cb839b15f22bc422693c321850016028880f164e006458488d91646221c4728b0b0c1e238c58d80770012001c0398005153e29cc53c8d51141620e465f8f5520b63e44874879d226624344338f8a902f0a4458f8877072e0e6c57c881715e1203e1488b1f101e0e4c1cb8af91c5e2bf44198b23016e29143fd8815807e010440a483385222c7c47887298e522c2a40ac73721a1203e38d87fb963623e43e3cb0b05221eb658f87298bb62c0238dc291163e141e01f80410e6e1f648a78c4e89a31cf4580429185220efe47a8b1a852313445938291161e12441df44d185222c3c01f80410032234c93088db16122c8c5858b1b0e5e5ba45448e3f1b550a4614888df164d0a461488e6d15e21c1401f8041116223ac591888511ea23dcb9e8b1b161605dc3ec873b0e2632fc54c88b70ca6195c58496110b9253b45a48637262e50ec58b429185220efe4758b2285230a445938e6d24c22c2c5808fa325f217545824291852223dc58542ff9c6e2be2148c70505222c24b088b5d02f221e4a67931718b202ea179ce9902ed0a46442865716ba00fc020872d0ec62c6c3ec8e9284b70144443860f1eaa22642f685ef057614a40a787a48457527458b41b78eda2c6c5878af11ada1e5ca698b2283471b243639512813b3d3c4478bfc81330a7414a8139025e143403540978132025c3d688ef114e1fb43d686cb0f1623bc6658d2e81331eb44778ceb29a630544528cf71a0634bc3b2853b207d025ea6987ad11de2f6445394d311de402c5f584b9183e1adc3d68ceb172e10445e28ddb064601c42cc888f0132025c18d89d316fa28dc72c40999a5e23bc2a09002812f0144a698411178a34bc6ed8071111e23bc8058beb0b321eb46758b97064614841fb8c1f0e6612e435b8add163e025ca378c350fae401c4e9886d148a28dc4de8d110e1a)) (q (ReplayFast.packedGroup 6 0x57445e4199833204f40469663213e5b120ccc1991bca145c3688709262e0a54a9282cf22a52ba69968c26959f04242e04acb835e2252563cc351832346c6114199827a06646e0951d1e2643fa0cccacb2a3a066c0cc9443158e1c22565d51d011e4a7c0cd9443027a4b32563c13d07de43fc28794c725b601aa559c4d113a5155e2fa85f1120a184439444999fe22df4af58bae80db282c6a88f85112a22642f785ed0f3e1e740a784990aae01740364aad9bd61e32554cf6f17c92a963b396f09367283c5448a970bde17b474389b2953f203c38d4a6b8f8a1c6a08fcb7709222dd2028c2fd26721212002c00500a2047a533c05118c529960288f188f4b01443d24a5580a23fe2526c0512801292e02891a294770014028919a945f00140288d8a8967014400284b29453001488b4a23800a01446ea4a2180a200146474a1780a249ca509c0512029281e00280511ca1278e00280512d19272e0028051224526ce02896a6935b01448be49ab80a256224c1c05114a925fe0288c8a92f7014480e491d80a22472198c005066104760288005023925b6028917292830014a0b493580a20014511493180a20014997492b80a200149f74929800a014480c4915800a2b2a487c051000a43c2486c0512641242e028931e920f001402892a6920b00146cb4901800a36c247fc00500a2393247ec0512149236e002906891a7001486f48cd800a42c2464c051000a408245ec051142d21b60028fc6907300140289000802300140084833800a241a414c0051201205e0028051208d20560028904901f001447f47fb800a014462f47c7800a014449a47c580a2001449847c1800a014448747ad800a0144495407f800a014403f478980a224323a3c05119350176028805c8e530144494472180a2323238dc0511c011b8600280511395157e0288c648a3b102c7414503a81e418c5ba4081810239eca07959c89a3561c5e243bfaaf2308a1d9cc35178a307c60a8baf0d6e3ff21cecc3d185a307c60a8b7d186a2ebc3ec821b086622f21bdc37b061a562a1bdc7930ad61a14b96808d004608f2173cba1176e051c743409d813a4fda163c8e32e990a7e0d380fb02250a5e22183f08503238c961839c84bb51642e7422bace607c6a46811280eb014400289b7065231ac74384332066005c8c7855f200201fc058898d2db5001e210973f000e5b9a039c2e72e110106210938f22ba4b6201fc287007b0f441eb814f02f900ee44296c68013014400286130b3222143cb9336800f1234164973e800b002458f82c7000a2c4c580804105022bd40248af1000e3a540048b1f000a2c4c02082c705022bd40248af1052e00ec58d400780122c7c0028b1300820b1c1408af500922bc414b8b1b000e00ee1c9839915f20ccc7ee8a1f162d001e0288a7118f229e46b58a731aa228e40048b1f160200145898041058e0a0457a804915e21d5414b879504562c8c03a803f0076001c039803d153e097412f81dd05620c144c78991138e25ac0f8829f15f20dec1bc88690652485c21f8c8d1db205747b8429f858e0a0457d8af485030a5c58d82c7000a2c4c0048b1f160213441d98749161e025414f8af1063608ac59183c3077e5c044d380b715fa4ce4ba8828089a30a5c58d829f15e20c6c0028b130ebe0d1c0208009163e0e5c57c83bf128220a40e6951887670a7c2818af0853f2c040048b1f07363a540048b1f07362c043aa8297163601041158b23058e0014589803f007629cc53c8a71016e35ac63c8afd04be4374b8082fd012a1f3422083ad267206b4241429796020a5c57a83b3053e2bc21d9c009163e0ecc585874f09a2140e0048b1f04562c8c00286e116250a7e0048b1f04562c8c3a7839b0d4a2c4457e8a7118f246fcb80429796020ecc5858041058e001458980491f460a7a020cb0100821ca4593829715ea140c58080410e522c9c28e8393058e0ecc585829715ea4cac31e81b301ca3a14b2b8fa28a3b0b1c0048b1f04562c8c1d98b0b052e2bd49958885000a2c4c281860918ba2c3c58b86c3297d140e92982c6852f08ac591888500122c7c1d98b0b0a060014589874f10320a5c587851d0fae134443b891b14e2194c63c85cd0b925c0427187210ff21c6c07a44d180122c7c1cd84d115e11c6e0028b130d861c6ca2b86fd15fa1d6c01b451d852e2c3c1d98b0b0a0600145898819058e1e24332867100361d1c9f1851d006e478457e4789800a2c4c2e685c909c603ec3a3c297161e001458986c307662c2c281881900364f8c01b951f15f91ca658083b31616140c40c80051626239469e866f2ed24da4a7988ce852f002458f822b16460ecc585874f000a2c4c14b8af109a21b8643b8a7314e202dc63c8afd14ea5c02268c009163e0e5c8b58af88083010458d429783d21342020cb0107662c2c14b8b0107662c2c28180410035140e0028b13059719b4b424041800a2c4c58082cb07662c2c8e4875f15e25c5c3948b27058e23e40048b1f161e1d2401d804129ae15dc2c886e10d3216f4257925b1fbe13f48bc89e70a051b861638009163e2c3c3a4822b164600fc01d80410b92205c7ef8a7d0b7a29cc53c86091aa235ac4f38ed904ba1b8427e4729800a2c4c043c0870cde5a141ced58d00350b2e5808009163e0a040028b130eae0e7416386c30df6) (q (ReplayFast.packedGroup 6 0x5bac6144a498d8e129437d4337866e49f2377c7592be23bcc3778e969403514c36187592e7124ce523824a913f3cac44c47b9930e1fea34ec16328b119f630a871a88df03340678a9e857f402c50082bf113e4a3c02042bf940210844568f0f08de0afc2b6c3b90cf911be5008421115a3c3c66b8d5708de21bc905878d0f2255ac252856d0036568c1af85c088df280420bc421283d0e761ce8bc484d71084805833504d61ee4a058f0f052a24cc20b846f1a521a723dcc33520161ecc63987b91fba039c0af846f236237ac7a4426b8c6a4e3c09b826b220d28066ab8104914340147f78bc88c8f4b7c27385710f1504168058cd7293a4d145978b3f14023c3c323863511422924082957694930a54a92904325be144c5a785c89403402c5978cd7293a22b42df940b07ee11a423c80c9149204147fa824b286d041659f8105115a16f42df8d2f098614e406c8791051f075c438410587862cfc5438cd7293a402c78786471402228418a828f0b7603646328c8b00361a14a2695812b2e4b7c08285d099173a9c225834498cb137c798428f8786170414f828f094631441a2428fa91a410c147801b1f6a173259fc6c50da21b4c06c8b3f2a252a1e31a96332a864e3c2878d2e821f108408788ac94934d1439691950d8a1ecc86d86fb0992131c69793b72086457415f8f0e8c9319246c34a018c8e3c3c31a829329ed06461cd819093371b4ca8941918e9607a450041898312064408b483d8702266c5fd47c9adea2fda39ac45925e10bfe1dd88df05fd0e06632807199462fc40389129171501c639a8bf919462fc465e838102ee21cc39a807117fa0ff46508b7119162fcc6518bf119520abc4d28a488e6b20646518bf122520e041578ca110410f061c18bf687030e041fb8ca116e2322c5f983c1171607a46538bfd19462fc415788f7081a1cd45fc970d0f2e57cc1c983951746142c220935d28411cd61c0840f2672328c5f888f707ee0f045c58bf7194e2ff465482af19422dc46458bf310321cd43e48477107a0c5c7e5875d17ea2694189823f0a162e8a4d2c1e906420e541a98a871b1a1e8c514483d91ee20f444147c98f5e164447b94452e6e06ac1e3848a8e6b4ce43d7844508861194b9b8cd887030f045c58ca317e232845b88c8b17e6332c3e48ba30e6a1e541c0842d134a32f21c0c7c91996328c5f888f317ee1cd450f81b11f121ec4650925509120bf44238381199b3df45fa47358782332c5fb8ca119163334675873508860a6c6e44ceb99462fc466588f317ee5cdc3f6844503562fd424482fd07011cd66458ca117ee0f046658ccd19462fc44798cd905fa32f41c0c3c1171632845b887c917460e541908ca317e2332c39a8c8b17e607a465486b7043609644be8a390702438c5ef84af24d13366a22858f0b224a3400d4ccd80d20c6414a94f728f91f266518bf1199623cc3e44ccb99462fc447b8ccb0f930ebc6b984410f923faa665cca317e2332c21688f703664592665cca717fa0f045c58ca116e2322c5f981e9055e2fe43cb970d17460e54af984030642328c5f88ca9158a2f348658a391aa242d48c6870911290f061e08c8b19462fc45fb8bf3194e2ff4157887f11e62fe424896b517e91cd66508b7119162fcc39a8cbd99de2fd2653cca317e2329c5fb4ca9855e228c9788ca71fdd328e651876d17f1328e1578ca1103232a44108c8b17e60abc6518bfd09222fd45fb86cb1d7a547c1578c8b17e62ff42488bf50d963284343912f196f138c3c185c90e320dea654cca120d6388c5ef4ca58fbe1fea651d06b17be4d145fb4ca19eee23d465096a317f9328665095e717e932865fc8c8b17e6124446f82ae99374bd445c4c998fca22e2647c439219132367b4897e9917322c51e88f720da2fc2631c4a918c5322e51e88f711d6237c15788f5225e1d9c5fb8c8102ee2d4c01b8b8a99031b143ac8aa104ae131c19e816f0b81018636486c300c131c6390890098cb5bac5fb4c6389be503262fc877189b1d3c5e6499b8bb22f32465d6872a39169e19a916c863b309c46c88a9114e1e548058cf713361eec60a816b0b4e2e5c6268c3d063a111c901877b11950c765f58bc5063a47eca81431d80322fec4478599090e122462f921b07560c7262fcc1f0d6e2ebc70a83c316f9313646c82a59d9a477c22391210ad615bc15245a780322fec46c900b17d61664454899b02ca05bc67b8c15114e1e54616921f0b4e35246268da3183d313635b872f156628dc67081dd07720da2214c16f08520d8a622c7c712ea088a5b1d0a70992057a5afcb4d0f1e1c648dd4b5b9a5e5d1a122c08f011a139c011824496af2d4c06c86c719512d4e1e08c38969f454c3424b4b81ca3c3c4508b3680c31b1c07a8060968f01a4b5c4b438d8a009ca184b3fa4b6191c2df4b3b83ea524a33ac3330ce92cde1de93d096671b2c598c8010f252cbe44f95af18e52cae2108efe964f131ca8e4b2389c62d5258fc0e5077a080c2134b1b8d8a1e2a162c0652b560b1466d4b1781ca0e9c66e4b13ad2250a222ec45d2ded2c3e6908c6a9617039c4ad95e100d52c266a397172552006a582c6d30f212c0e19a833327652c063ec8a7914e23abc68f9235104d2bf65c38dbb17692be62e484e526092bd661d8c2695e31b1c364967283cb079420191f48e13) (ReplayFast.packedGroup 6 0x34ac5d88769201e2ecc9158adb201e547c7278cb68ed32bc401d8b8315b628f447a900f176644bc43c8d2b211e00dc0bb8bab0d8a2d3a01dcaf11c462bc45a98ba701ca28f489788790e5a1da45318bad17521adc92985c10c122d2c2578bb100764972578cba1173e2b6c2ea8ba4941f221c5078a892db92a7e41e8bde950f0e046268bfa8e6b22449788fbd11c21fbc39a49f58bb22f7a4d0c94d01dd00a6014802d04c10e9e0d983a70816110424388f92e95266e53986dd121e2e2a4c9caf127b519fe227845100361194913867e92bb0c846b748f380fe2652441c3c3187d212e1d185910b1e53c4a774833a9a23c323b7c31b23811d765388c791a3e29cc031821300e91cbe241884b090d1c9e47c8765063655bc92346eb988e2a8236dc6cf0d9a59ccaaa40a981520dda2a7c16f0d6512fe0d480f9022d124e00d858f0cda4fd2196c0212919090e1ab89991342274c48b86db0b71002656d800884830904121977505ee3f82179c833128d09fe017802b0b71004635b80108377153c2ac92fc8023221c2cc861b2dd21e5c397936115122a2c94e925d037638fc757947f065a12d425d8011105215444f787fb0cb21404aa24009a01e09fca4380088577195c68f89d111765bfc73385ef02fe288a13fc00905e60abc448827f05760ea4a50977287530ea41998dc30dd61dba15dccd1001109fe13f8009237e54fa13fc00905e622441578cd11cda5dca004c5a500120bcc13f906b2c221d6404581771cda2d74125427f80121d74179861b055e1c9c54a8d511db222442d2944f0cae166450585ed0a52226415d85ef029e002436b827f005e124c02e89db097d09fe13f8727152e38fc4ff8a9505e60abc32b85990bc6002444885a5289e186c2dc85d5005639b45cf8bd317ae2db4b1187d900da447a13fc27f00111c9e17982af0cae22442d2944f0e4e00243aec759225d12fe2ea84be8c072aac1f8400985e6180c1c080092cba0bcc15786570b3222442d2944f0c361d7454b8a951aa2282c76c88990bda17bc294814f057659942ea8abd17a61d1c35b89c513ee3ff419084068ebb0abc179865711221694a278727916e1db4b0787d92ccd002617982af0c060e0432b859911221694a27861b0e0a002440c875d1506347c393965c8ebb23d43ae8ed915961e5452387ed1efa2154baa907b047a07443c74727954e241a004c2af0cae599c2ea8abd17a20024af38b6c8c070bcc15785a52c22022c0bb86030e4e5ac43c28c3b18d659723c2d6110f0a48ccb0847278b4a584404581770e4e0abcb7e912e8e4f422417946038e4e1694045817705e60abc30d8a951aa23b643cb88831266180a441d6112d620092393d66505e51c664a987fa88ff0cf434b44758d964b5c3918727068207443eb880121e65adc74142f38eda301c23a838105e6403c6064475980a16940458177003258444ae946885e71c641798a89179e11fc897876708ea2dca23fc71905e62a244ff8e35077622c4309859910322f3c2d288912366300463487450f2e16e437480c92466363c0ee8fa306d211fc08c47199162184c40c8bcf11222e3438c91b318025af4af38b728e3322c42f18819225e1d9c3ac824b02ee301436289491542318cbb042f38c26420c44a87971802301436287952c761e7c44c915f16e60eec5e79083159222047c7907f08ea300c54b8f7b11720bcc20088c88c8f04e41f743b5878e05dc1a3973d2dfa220a038cbdb00e2191a10bc7e1042e391a19ecd9306790dee48a86e6867b1f14a5142ab8b0a01744fa4071867a0dec1238d832bce2f6c3968769076a2ec438c8adb18160aac5cc807112123ea44389219133501c6190833d182e308435b8a87272e30bc570807125e2342c54b8a991c6a38fc4fb8eaf0f363afc7a6890511e646b238cc3b517620cf460b837b2bce308435b8a871b061da49cb8c2f0e5a2f6c1238ae1063e2b6c60590f90e3201c49788d0b152e2a6471f89f71d5e3afc7a68905235a0ad4479c99306051c661bd8d830ed22f6caf3833d0e5a2b6c87c8a871842302c43783b51762305c35b9397185e30dc48491d70e3236b426a85c92a422bccac087951d22384c5e38a5f119638d4701471998421adc617872d148a32fc71f8a391532297c7018c6b1c262f1c3ca90352a3d0ed61bd95e7150e360c3b49397185e308419e8c17186e0ed419d8ed30ddb417c628865309aa4ef445b437b86f633f437688f306761c62479ca87294e23cca1a471986f60ed61da905f18a203f4b28904c8ddb0dec1da833d0666039457d82c315ed0dee5bf833d182e2a1c61b8bb106f6308410d8adb147a302c47a8c2f1b52291465f8a991a164b048328b9886f72ec47118b9906422dfc1ca833d182e15d4897872d150e28f4b9e8bc706f6418435a8c290dda547a1bdce23150e30dc51e973d178e44bc3ae8adb181621cc54a89a91c9e4bc4b5988b70fae2bd4a8f8a9f09c60dec2e446ed8eba36341ab80c90b823c9438c8782867b09fc5ed833d0c8f2fb456d95f6867b2b6c897833d0d8e1b24935954f0dd90cf63ac8a871852252419e84c70992004c3239760867b1d645438c81185225247368c370b7a3d8c38094bf067a4e1ca12953a99032a1c6148b4f90e2547426387591902009c81a4b3f85de562a597c1c9047d2a7e9d3951e950f))))) (q (q (q (ReplayFast.packedGroup 6 0x4ce47b9806a87130e045fd82bd17fa05f41618b8b11ca52f41c48a731ea611645dc438987022fec6548819189e0e245888bf504622dc215ec81902fa23c415e8a81119e0e0c34c869f23da3bfcb278eac857b2ffc40c8577082a0af4478817d03660f0c24583c9090e0c3c18a85430a6e0f0215ec2c317160e045fd8ba3072e23c40be882108222a0415e8f36879323c46979713090a06c41e443c188220f0220ac8f1103205f41618b8b075a06cca1084872e2619cc20884230a8614dc5ff8bb9006e0c3c1e0d35917ed05f61618ca102f90bae478863f0c8a3c343218423268d05f621682c317161a1c1c08bfb07822ffc0be8bfd25e20bac20a8bf90b1e53c422f8ba317723bc405b89a7152a4dc400b8a3a882b0f045ff817d17fa4bc421682c317161a1c562881908290bae37883c102fa4bc45ff82eb17f2114423946f187822ffc0be8bfd25e210b41618b8b0d0e2b1447c8bf9082b1054239cbf908cf0e0462f8bfa88a32ff421682c317161a1c562841594e2266c68f8c7917723cec22087e117460c848c78a3a85d70e045fd83c117fe05f45fe92f105d610b41618b8b0d0e511442e87950e5a21dc5398a711aa2347c63c925f1e7611045d18321231e37f451d417d82fa1054228446598e62fda20ac8f11a5e119c32186b282fb0f045ff842d07022fec1618b8b082a53c45d1832108be2ee4450845107ee34bc2c88bf9179a1d3c54e887714e629c44db8d1f18f238b48c790d51afe38140a6871902f9117e2218e3288a323c43e4441591e2162c69787c8878310b4226844717720f045d1838117f60b0c5c58bfd1ea6269c8cc8e0487130e045fd8bf91622313c43b8b7117ea4e6459642eb87022fec1618b8b08e60bac2328389082a111c2288bb90036163c5fc8bcd0e9e117c5fe86dd1035117e22f88a8882b2ffc38190b717fe0e045fd83890de22fe4381857705d60bf421682c317162b145fe92f11a462fd4361841525322e8c626832110ee29cc53c8a711aa236347578d1f18f23a74496882f250235fc8c7883d8f3a29aa378c2eb05862e2c1c08bfb0636163c429884d16e2006c5e692bd088a1d543784703871215dc23282eb08e60e045fd82c317160af418d858f10a621345b8801b0a064af422286f197fa1a945dc42bd97e60bf41c08bfb17f22cb443b8a791d5e20bc41687950f2e1f645fb8bfd17ea22bc365878d057a3c3222fd74f114d10567a38bf687130e24175933e87ab20ccb5488ae871311c423986b085872fdc1618e7317fd0b0e1618bf9197a1cd4654838117f60f545d1884b071221dc5398d51082a0c6c3819445198a32d40d889a2882b0f5465b8ba287130e045fd845f05862fe41c08bfb06360e243788bf5021a2d3a1eac2c317f232a41c08bfb07aa2a5c6c08877107a2f7c20a8b71076e329a623cbf30e622fd220ac381082a2fea1eac3d50fae31ac5dc840b197a0b0c5fc8735117210b447c898303560ee42434703876e1c0a4c1d73717ed0f561618bf9197a1cd4654838117f6260c43b8a731aa2311c1ea8cc587ee4d3c44b85910f2a5112623cc4705862fe418d8fa306260c6447c858f0b22006c03581ab2299311e1618bf906264cfc9fa4bf18f421c824d1ca1f17ed260e1618bf907022fec1c4831b08bf2dc420ac75517990e2639682c317f223e47c1934f07a90b0e1c08bfb15ee2ffc65e8ca907122fd4543887714e2347c44892f10586105421688bb0ca62ee4221844508bd0b0e1618ba307022fec65e8af717fe32a4543887714e231e468f8a731aa222449788ac508660ca48198d7f231e03ac1dc81b31346260c5ef441597720e245fa8bf70d96102c7a58c4685870b0c5dc838788821052161c38117f632f457b8bff19520e245fa8a8710ee29c468f82c31e761f5c5fb8e370d961124a7893930a5638741c3971485870e8c199838117f632a4562842d086e4e147228d3f16e20b0c5888bdf14e629c46a88d1f13061534aa04389997a224457b92f117fe0e045fd8ca90d0e12446918bf317e22e8c19983a3198a2ee421a8ca907022fec6278a711a3e29e465f8388998b3b9c1d34bf187022fec57b8bff1952313c5388d1f20f22fc45dc480991ca5db490a95d31012006a65ec3c117f90e261e5888519520e045fd8d230fb21cdc2168437247e0e2449a82112dc5105669f841528b231b265bca9f05870e8c61c82c299530e4c65088d5107a2f7c65481b31f463a12654cca111aa20f45ef8b3781ca4db420e8b368b53358c2d44ca7836624fc742934f196a3e8a4c1d0d50f8a260a381c7d70e050b0e0728afb0586523a651c6b71b722882650cb8b11aa0e045fd839717460e6c8b58b70992f1b94645c34d112d320699f905e98d30c6cba84c47866a399259ad19f0f8d0cae59a832b06e930fe59a822497e3571454f4b27964e2ffa34ec69d07d923565f8838122822fea283c7ef17ed117622e88d50a0d11768e38cc508b91cd639a8f4e96a71afc40a4b4f8e622fca593c01915ef39cc5fb4af397e6006460c40438682010a578c7ed10b1063618d84851b9e491c0c6971694c7482c7324a0f964e325a171c6b71b560b8c62248798c2a283a3b4d3ad10e10ed625886e2807728f489788791a56403c47a803b0ece298c847403b80762e0c8078bb30ed22eac1da8a3d11ea2eb4897887915e2) (ReplayFast.packedGroup 6 0x524211806926e9108e981904288334ac400d43d599522fe41c08bfb158a2ee44cd8c5e85d706cc4788389030a0b0c175841910410bae17588f10d590e261c08bfb05862e2c3ca82bd17fa23c41c483d507362dc40d982eb0d590e263ca82bd17fa0e240d8846487ab1e5415e8bfd030a0e045fd8877165a37b46b043898f2a0af45fe88f1030a2fe41c08bfb02fa1f5c53c8eaf07121abc2bb882515022cb21c4c64508c90af60c28bf907022fec0be87d705862e2c3438c4d110a32a41c08bfb1cf621dc5398a7914e235447578d1f1d3a225c2028388830b05f40c2883508462ff41ea8609057a53144d142bd82fa194c15e8bff0ffa273a15ec17d030a108c5fe83d50c121cd465488f90fae0e045fd86c1057a246a211c835106e23e43e18d871a5e19140d884890d5e105617c819b0ae6006a1eac735195205f40c28835106e1e5447c838117f639ec15e86b32c921ac491393aa857b06140be838117f606c40d587cd2e2e311a0c2cbcd07022fec0c282bd17fa11440c2841507aa0e043b882bd17fa23e44578b5b0b22217c23d898a882b33e40c282bd17fa23e422c88af08222d6c18d817d05f2105421183c108c61dfc0cd846088b30e045fd84518c7e27d2211c17d0356260a20ac17d29e21fc45fb43d587aa05f21e0c8f918c22d6a15ec38117f62fcc3a4817d0fae1a1c6548735057a2ffc43b891b14f229c465f8d1f07822fd41eac7ed17ed0f0679d81870e921adc4888db912690af6283817c830b06145fb4273863616da138c321002d061647c817d0fae0e045fd82c3171600d43f787ed2e6e2ff45ff92f117ea06ac654873d10ee246c5398653016e06145dc417d85862e2c1c08bfb02fa09c45fc827317fa0af41e0872716e22fdc3d586c5082a2fd439f83d514e602dc5dc8f4b1b921e2c555809907de547462a8700882b05f41388bf9057a0f043938b7104e62ff447c82c317160e045fd87572392215442b859106322f3403587550d4a2ee4097860321190f065fb82c3171609cc5fe817d04e22fe45f983c107aa29cc05b8bb914f235ac15e8ca911f210546e4842305360a542c7859119b2006c03582fd0636214c0978b711fd607a412c8ba3167e086c66644239b923d2c5f9838110aa216c17e831b16e21dc40f482590d9608443c5809907de5474254872a882b0b0c5c5817d04e22fe41398bfd07822f341ea8a731aa21cd415e8629147223e43438ac50f2a287c44b88950362122418d8b7103d2463485a870887830e045fd874917990af61398bfd04e22fe41618b8b057a164499c8bb9016e29cc1e083d599520e0443b8bfa878309c45fc8bcd02fa0e045fd875507a90af61fb827117f223e415e8795244e0f045f995610f990f061388bf902fa0f041eaccf916e10f061388bf904e62ff439a8ca907022fec1618b8b0e9607a487795b2857b0fdc1388bf904e62ff439a8ca911f20e045fd885510b61cb423d8d550c121aca139c17d04e22fe413988f907820f5415e869f109a12221eac3c104e22fe447c83d4878309c45fc88f91a5e190c2c887c31206216a139c8f904e634bc32185910f861abc23d885a84e723e413982bd1b0e21347b942bd8b2223e495e8b5b10a64872139c8f9106622bca628d8684e32fdc138838317f909c61618b8b158a22445fb8af717fe4bc42288a73133635446c68bb904e63a7413842739952101444b8ec90f2a1e5c5ef8bf3141e374a138cbf711220af40be82c317162b14972845114e629e4538899b1aa23abc68f8c7917723f841e087950f2e2fcc362878b0f1a0a6c20a842311320fdc04c83ef2a3a29242898c5500361c040d5861904e609c4241409985360a5404c801b0a124b744764423958a1e7438d8a1b0e42224497286870c12108c03e86632dfd108e3fd854d236e006a20ac29b052a0e045fd817526e2006c5d1850925ba23b477d43c19aa228e444892e507022fec1618b8b0d0e225c44a860907121f643ef87e117ea1b2c1e086230a5a2f7c75e8ba326e201fc4ca84150606108a20ac38117f61d448c6914517e50f061fb889125ca0e045fd881905862e2c562871b0f8a4dc45d1833b14ea0fb40398f8c87132244972838117f632a456288b71e760f04390838913e601f491a937887830e045fd852d189a20921c4c1870e361c843e289911202154c9a481ca857b2fdc16182bd17fa0e245ff838117f62b14228899b17720f04351846725e229cc6a8881902fa105444b83f708b2313423944598d96121422c808f0b2912162a1971c88e715dc16182bd17fa0e245ff845114f23abc0be8ac513362ee41e086a308ce105441782fd25e229cc6a8889707ee1b2c7f0881900ce11cc04885610ac62c847c693d888e7019c2ca446787022fec5ff8ca90aee2fd424887d90e6e2fcc87b879517ee1b143c585610a6e146412b8a9e88a332a423343c197ee0f045fa838917fe0af45fe82c3158a266c5dc8a731aa24bc40be86cb082a225c1fb8451036206ac22c858b0a8658e222cc06b15760a542b0851902860fc2228c38117f60af45fe838925e229cc6a8889707ee29e4757857702fa122417e8423989a20ba20ac6cb10321e54b00878a87830e245ff838117f60af45fe82c3158a266c5dc8a791d5e15dc0be84910fb21cdc5f98825105a1e5417e8bf70d8a1e2c3c68537052a)) (q (ReplayFast.packedGroup 6 0x5a8c038808b03262b6c03681af187624240be83c51db611b41574193a9a6064c036872687bf523493541938326008c26382571ec62b6c1f583df1ac23c1a1f5c5c100d244445ab43df811601b432683c70175064ea03948d2d36022e0c9879507be1b0c0459029098e547a1efc06d032606bc03887951e0d064e1ef808b0326579c50043df9daa0f7a1f2d515225d0f7e1ef817d1c9e022a1efc06d18762b6caf394d30e6a01c212ec65726de40c20c9d5e71c46022e04581618012534c038408b80da2f9a037c8eb11ee01c4b7c8be080db2b6c037808b02fa59e401d83cb29a601c4004888715822f8413c8b6f032601b45f181610d6e2e243508321072a23fc5f48e3b055e26942028403145235446c69053141a16242d0871b1426203a036c1930e0a534c038800900de09e436286f52dd60abc03687d70fb21e340568be9052a33d4103903a80db534c038800900de09e4b3c819323fa00ec5b78ac1011605f44438147116e2a5c54a8e3f04ba1cb43b187131c962fa4433806c84bb501ca698071001201bc13c81930e0a1bd436286fb0dfa3a646e9825d040d064ea698071001201bc13c8be101163e140be967917ca0f94157814703261d6423a83df0fae16c43ca902909462a821efc7590d963adc7998b3f25be1e4a0c9c06f0116534c038800917ca0f94157814717c205f44438be307be064c056963d0f2a4dbc54a43e58ffe5d4a0c9c06f29a601c40048be517c659e413c8193011a08f4365806f29a601c40048be1011605f4b7582af2a3e4e9c1efc7d70fda16c43cb8be883271b2ca698071001201bc13c808b2cf25baca8f84e32ebe172404892e682c3534c038800900de09e4045833508163bcca9a8deb2e620fb428e81610286064cb394199847a1e0a0c7cb3f26fe0fc2084c5730ace1aaa037c06f07ca461c084818f033204cc1f541999ec6019436884a5094656042e785c92c66038c9b68eab01f615cc342418f8212461c03783e5033201acb6a83df031e0faea8e8e572a3d063e8c38109033201acb6a83df00de3ea436884c30a1a16f44658c652b024bcc97b84e3003603ec2e696d1031e0e045238fa3078e045a1efc0bd1f521b442868b3c84bb21bca8e84a52a4906661f28109081a05c614a83ed07e221bca8e9525190a12a412e410980de0f943bb91110ef6492ca8f83f102e201ac63982c9021206642e08adb168e17e42e68acf2b3106662518adb0b9217e45a341098b7a16fc25185cf021256620b8c06524065bba037c3e51fc201bc14a829b033205c4437951d07be144c888806b1ec6128c2e4933f07d5144e3c58c550a1a5aaa1f5d3450a26130c7928c5507d601ac47a85bf02d621ec4238cc28a2716f47bf85490a761e2a1f5d34509863c9462a806b11ea47dc423887a82e30f947f08fa9258e0f941f583ef00de0a540b8806b0a8a17041f28fe11f5203621f5c06f07ca3f847d48295026602f4035972507ca3f847d480bd0b7d066614d82950332545c98b801b0ad63c5c0ec83eb1f5101be1f28fe100de144c43795072a39144e7d480e907e901be1f28fe10a2601bc7d480bd07e901be037886f2a3a1e4c25285bc80df0f94901871f00d61e441678c73143e44541f683f110de516403785ce8f234ce46e445138b7e144c38fc5490a761e3a289c3e50b7e480c9a2933907da3724a8e8a1f1e4a17021f3c51923fe14ec2e143e587ca0f9c8c388711f52374c05e871e87cb461c1f2446d8b6246ca1f2c7fd088e0abc9a2807108be1fbc0be8fa90da2144c1f287930f222cc43eb84150fe2159c3ca89490b6246cc47b846c8ffb117c550951f0e3e553c2e6856f2aa11fbe22f96530a2a18cc98b860726720a5420a83f310de56f2021c6d300851f6eb1e95fa8f930cec7d4918701e91dfe6a88f5518091cd66028d39163a3d52393c07100122f9a391d70326c91c660bb8bc48e070abc61a46f98b86248c26486f929811bc63909262815b1b4c87040a9815a02a236ecd7f065201d400588388d831d4413046a38d9e46a234fc6c721cd19ceb8188d08c8b0c9c40a46438cba434c45b461983d20b62301c44727bd16de365829b23c2547c65c9511028614f41ec4579a3de00f22b1c6cb046614aca78927f23ce430c0819391274d154e365842d08be2004272852b0e4608443968c7c8a0f1c3c38986bd09b9121646c8ef688e70ad418144678f1641ec42c44658b0215e2231c43924f50a0647182812e061ff4909428191c63bd4140445996c24d94228c29b2e050f5636e8e708713058c00f43818ae655ac342417d82fa2352176c57b0fb62092175d3d50b910af610891d0830b1f0452c417d87022fec0be87d7030a2fe415e865315ee2ffc20a82eb11e24b946548c4d12350bae0d9818507022fec57b8bff057a194c0be87d7267e0bb4175848b09120e4c48d88a108224bc2175ca8717f10af615e8b2685871e7493a42bd858605f40c282eb17fa2fe415e8bf707aa4b943cf879d071211645fa880308a11166654818517f20e045fd817d0fae0b0c5c58ac50e6e348c627891b1aaa061c53c8a71080a3abc65f8d1f0e421c6c4c891bf174610e448087c5105a5b8c10d81ca88a320048924423875a0cec1c5438987120bac5fe82bd058606145fc879717e62fdc36283d50f3a1e7c3438ac50c122a7c2d288bd04ae) (ReplayFast.packedGroup 6 0x7404e92f12a3a4674b814039801202ec00e817d110e01bc01c8c33013a4bc407886d1017a1a04b81866f05361e3c1f3946281e31e3404c878a817700749788ee30139022606a80c680df002400e92f102fa221c0378e41013a202482e8c9080e34e049ec406f8f2a007404e92f100de4d94004801d25e2027419d817d110e30cc430838708b6249cb81406f803a05f4443806f0f2a2ec4044800900e20ce400e817d110e305c619888f013a4bc443288611966006c14d85a70b6e2e6422d8c21072e0c3c62782fb14e2084463c8d1b06f20dd40c186e08113007403892f1012219ca038c01d013a111c978406f801200740be888718660274978849d20b2324201cc01d013a4bc42238fe0804f2384357401d80323b4c00e806f2a3a03a414e86d3004e1e4c794851508bd009e00c8071003a0064769806f01d2547409e8137004e00e472f80888073007401380191da604f4b9b806f01d2547409b80890ef217fc9cd92251e960b3cb77803881131b4c8c291c300d6006c91b8fd080e3221409d406f803201bc09d8c3680df221400e8027004601c201cc009003225a45738e27110a01ba00ec0191da600e428b8d350176181444287030c3a34d428b801c80730064769951d007202241f783f318ae0a5465d8d670336065c303914b018d00e601c8885003204ea01cc0f100323b4c20693390a1e398401c81d881e30064769951d01e214543c383f518ce10542e640f18c0e0064769951d082a0fd414d96628177006476985171a6a181401c801d803a526201cc0091866517c98b9462803b15cc36882952a4a0b3c1f8915305f20072013c0191da604dc2fd802701d21b4405d80391f9232aa01cc00900323b4c01380e90176305c36885fb027a30ccb9b8e190072007440182f92b0230843ca85490faa03c4913943f28c221dc19d910c81e321845398a79147232fc37184af2d3100e600480191da6009c07480bb186604f4b9b8e19185e1f5c60b86d10bf604dc43088010ae2308401c8aed095e1514035952505920b343ca86e3146e327c51c8ce514f229743878877104e08441c9824f04fa2dfa013c0090bf60064769813d026e30dc4308c3306820a743698e61160a1f5cb9b87950a92489c0138c2f00d650fc60b8e19059a396c10880a3146230846d48a451c7e28e452f86e3104a13d45ed40bb827a04dc28b86d11cbe50ecac0806b0a0a006a038c0191da603a400485171866560ca82406f8012006461b8c330bae560c745403b8536114c9b940258012309a009cd3b0f1d002608f800922520eec6c7888101ca4be4b6a8fa304ea4d3c2b64009823e3b3c08f96f3004a01c4037800917c61e5c05d874515b64a945f0811f072a004c0bb900f055e11b4668803b1d2230ec3c290bf01e20b9a037c02515b6047c05d801329a601c40048ac117c228f446f82af16ba39b4396875916de58445f283a902fa051c3ec82e700de2a5c54a879d1c7e08541e7413f849246d208fd00f023e2b6c00981772bce092a08fc01302ee058400c813f148e047c56f824a823f058400c813f2c22291c0098177023e18ac125411f82c2047cb08413f82c2004c136912f2be204fc5a185f702f104fe0b0801300320abcaf8966304ba04fc038839502ee042c70783c50ec22a542e580fd158509b60b0813f00e200641578395002605dc12e95fb17261d8454a425d82c2004c32995f082c30f1c0b08e6d2c6e403c136416188ea1a1c12e83c71a560584009817717ce5bac4998e2684db058412e801329e9097623a868702fa02ec0098177201e0abc32b8481075e5354a43888100e2183c12e8b91183a02dc2c18a270d2e067c07e8c5120be045c2b78fa304da53c49dd868484bb11d4240900f055e535403894870d0e05f41ca80fd18a2417c19f80252d362d241c08f7f0fb2008c255825d07d64522240c4750d0e403c157817d002605dc01d94d300e25dac96592ae88eb21cc56d8475201e1c0a23ac8b1002605dca69912f147a23d41258767236502ee05d8161179511b603880091c4d0f16009973d02ed02ee05d96eb17a902ee55e8395055e2b6c5e783c51d9e0eecb798bd7110201c4396846d17a65bc43ec8e6d16da11d445b8a97152a2a6471f8eaf042a119405d817d079f183c5058d51072a004c0bb8eb11c621ca468989050bde0f3c829892881770eec66e80e711022b4ca5f80ba88eb194c32b86ef02f911b6157942d07890f9632d8a06878b2b6c5c383c511d623d41f28881002605dc0e196fd15490f960098177170e0f144758071016e2a544d383931bd241121e2c01302ee2e1c56d887f078a070a1cac01302ee21cc447888d02fa006438143858d9632c4aa584e30f060e142e7435f803205f217fc35f1681064e2ab860d0be1047e0098480811721bc36d406d8cb62a8a009c76d0326022c00988eb1c1d004e2368193011659e401d83cb00e200240098be91c4e2f945b78be305fe23fc5c44013832601b4038808b00264984157811f10a2306a08fc06d1849004e0458193094a46ccb3c82af00da51443e58071187611b4451803b08ea05f4012912f2b8a0f9408f872d0026042c3049317072a170419093cf1db20a9c064843b15122a2c8cb8e351d5e101406b88cc894b064c04588df1c1d11d60368c3b00e206bc04588a3055e09748d9446d948e))) (q (q (ReplayFast.packedGroup 6 0x9ce47c827285ef0c4c17b885a934b1d5c8e449a388be121a4cdc8f90bca217c22f921c8d5f163c33386ae930704f4335860092f319943564969a69e16449fa4949895236ba499c32103ba06cc2de85c125ee0324af78357085a266463c8c94924f310c263920b1886494c2a285e314c205940fe808892473144a98905e88374b5cb3f8103083524761e18afe9213229c30049038d923c0a363c6c7098e1bea47fc6c30eb63d7a47bc63b11ed23ee0b2801f03f223de31c806a91eb050c00f967291db0ce4475c5d50541229e33d86770035063647784210cf251e4453818d115e05bc30280692512495a453c8a7114a18e469748e1a9e24f9a46fc5ff29ba05f246ad08b150a56d430048cf8d9e547a466c9050e51232e910907516f5231633782cb196629dc00d48c38bb612f2454c5c91542095c254864d25ed228e30985991aa2282c93c48a18da212b243fc87f1109223e67c8474910f11d4472844f061e21ea442cb871f3609b2440c383172521fe7398b9290f70e4c79348738b32446c8d74865878612340b6811281171b0c04548518d9e08e489d484d904e14bc41642f5a4ae0bd471b43078c5617fa002c005105d072e0e583068a271b442894833910a20ca001c325000502d643580b4831b1d7c0c6482189c62082078c0ad01e11dae366897882834f8c0a0468590de1daa326c0652875178e2f1864c8c9f178c342464b8bc6193a302c5e30c95007e2f1801e8287178c0a145198bc614620a2c5e3028905f6302817c8bff17fc0be46018c0205f2074c0e902f904d609a817c8bef17dc0be45118a2205f2319c63302f918de31b817c8c7718ec0be45fb8bf605f2098c13102f904de09b817c827b04f40be46358c6a05f231cc63902f919ee33d817c8cd719ac0be46678cce05f2332c66502f918c6318817c8c5f18bc0be462d8c5a05f2315c62b02f9145628a817c8cef19dc0be45178a2e05f2287c50f02f9210e448801d1f2120de448801d113120d6448801d18b91f76366802309c64b5a002c02d000915062a087dc805300a448e483389222692001c0031425059e4218166816b219405a4271872e09c20c6c3b70319085e21c821690431b4463147fd90c239ba259d20509651fbe44390e4823b162408e45b591f216d23c3c88720b51e160338dbe8b2f44c42cb477d875a3ffa3bdcfe304d91de6365922e88b7116c15747778ace381a3bac7652a591be61b386f885db1ce4176446f805611ba0a0d29902811dce47892be89b31cec26c4771876e59ea3b6c02f13951dae36195548ecf00b44d5441380d2104a3b1d33f29091d862248df0884753c421147598772329a39ac6d118c91c9e36693a68e23238c3884723805a299228ec3350a39115619d845488370e8c20d471fa44e312238ec86f2e8114ae365852a894f14e425346f5876e595a377c44328911b6e365915887631b2c65c438f87620e3a04cc29d013106f615c81bc8db31edc3be41db8d92076a1f5c28107d51b56b8582748d3b1b0ca3846819d1209b2339d4b9067119a6a9c83388c8f2c64150461daa4e08fa306ca6f04e9181e6c880248bf3449c38c45d3a9221c0a2dbd051004915cea3d87188ad7491415745679faa1c0a2abcfdb067d1526620826c8a0b128ca0144d1a01a0cfa255d71709550e3e07e838e882b347c6a1438f84664d4c1c7886f2186138c9d384150ba50e36303817c845f03f482f8c51267e08bc9e0838d05e20be443790c309521e4a255c75f1b4e21bc9d1438d81fa0ec41c644a5859a0ce412791ad0541127639b870e8933223445d4089a91a0222240d0c324160b9c136800f9d0e003c54a400980122ba223ac009093111b60048ac6863b002418e445780122aca152c00905490e76004839c88a3002426843f58012299a1d9c00907650fae004972287cf0024b8743e3801246521e7c00911850f1e0048668878b002466743bb80123b721d7c00922410ea60048968872b0024a554389801254321c3c009296100c600480308703002488e43418012407a19fc00916f90ce60048c0885f7002456e42e780122eba166c00918590b2600488fa855f002461942a180122f6213ac00917d509b60048b9684bb00243b9424f8012307a124c0090ed508fe0048c14847700243ba423580121dc20ecc009187907562de84af26310746a848b9c82f307d4ab9417795861124b6f40b58bda17cc0c080b482c32e643078b8c828f002436c4019803205f4b8180bd053646741fb878f0236226427f8def0be104ee0718fe8823f04a42f840bdae0623147b3409d91c25dba01cc09d08ae0cec00c8039011a03f41c8823505de08ec1f683f50daa058c0a140398676006422b811f017a389401c40bd9a5a02f434e411fae4e0cec22b839110e2075411f871d0e45027622b833b013a0e4408f8f5916c20bbc09d8e29047d04ee04e9726823f0cec22b809d0722047c0e882ef07c634b208fc33b08ae0fd404e811f2e06173208fc09d02c60cec22b839100320244046823b0286553204ec09d01ea1b1c75e40bd9a5a0a84032945880734fec01c409d8676331a01cc3ed07120fd200ec01d26660064a23401d801200740be8887013a00e4978880518662f6cae985db192102eea8e864680df4fec14e92ba80730074978809d017601bc01c86d108a21e3201cc0390176) (ReplayFast.packedGroup 6 0x1ecc00e82af059222cc32986570a2a0e340b285fe9167160c0a4854d11661f8446b8ed915062a3468f8a2b154e26a6436869691af182430785150e7605f4a4b8f44916716c473f88b70a2a182454a80b70e761c62454ca4707a7009c1e98397171a22a473a85e091530f4c441c60d0fa3176432343d387a6178688a800887a70ce41a882cd0f2a019c03283d305fa2a043e8847506722a04157801d004e06cc2e9854d0cda21f412787d9110610e421d87c7140a19f4474860d259e2a2c75788270e721782441c8b9279e2a643048eaf0d5615dc415487d8eb613947b043d388ea0f4c47887c3884a220a1e9c06700ca0d441668795003a1f441578393004e019c0d985d3006a11d433683d3100221ea1e9c1b3049e0a8439c87d9117244dc9e74035885a10cc24193390e31009e01a8bad07a6191c17385db004d0f0628a878a84ef1b0c6a3402785ce09dc5d88475004e00d45d6831b17060e4c5d2887d11f25d44139842d26722e7405b8a951e761f5c67483518f56002213bc8b108ea00d45d6831b0c8e0b9c5c18393150a2e9443e81b307825d4201ac2e70c8e54ac0d98819006a25945d9403584ee00d45d883511e761f5c3ec87c31751221e03581370c0121ee3ad8b45273208b4a4047c3804e11d49f18a6686a300d45d882e70366191c0138b8307262a5405b85d9173a2e8447486ef267e22a40044035806a009a13bc02704ee2a1c01ac035001109de32382e72a562ec400e842d103209dc1a8467d9356199e28a84ef8cce17fa274c1f70e010d4617381b3004e191c5c18475072617645d0896511d2174c034959726720b3c5ce88ff016e2a542e5427785ce06cc5d8801d085a191c40c80270dae2e0c23a82470726194c0c385d9174225942e988e9054e01a4100959707ee4ce416782c125422e7434f84350012570408486090c5616ec66a865f02262a24541807f0f5a52344ce89b512de26344a381b503de3b9468441098d5616542b081090f1d0486206840f26e902e62778712804f11d41c9802704ee13a454381b3017210b4243848311e20c3c533908e81732a1c0d9802708ea02e447891c1062a0c3c7868a3c81730b9c54381b304ee55b427485d3004e191c30e874917060e4c00e8bb1211e1e5c05c88bb2aba2a5c54c834d07fa38d475786e9173a0b2c27a845f098220ba05cc2e704ee55b430e8bb10f2e13a48478a87004e194c05c8a951aa2394c2e482cb00121734271845f1e96523205cc65305ce09dcab6861d17621e5c274908f004e2e0c00480b9030252ec75a8b9d0b921734a4684e508be3d2a05cc2e704ee55b427485d3003a22e43f08d7f1706191c30e8a8717621e5c0908687156a11d412387c5017229746a88a61112a28ec202867c82430b9c3a482a70c52100c0f58a89221238d44ce84af09721b945d0886925ee03ce4b18358817322e43f08d7f0f8e25343e2898f0ff61e5c3a481cb105e15fc3908405112e2a245468e35147603cc27a86e32212219c43488d306a2048405c467f8cba196c45988b5105a0ad491a88f3039513a617386472a5613a45d882e7004e191c46b846889d30b9c13b956d004e18743238b8308ea0e4c44885db174a06cc47288872382121c17e844714620ff45ce43d385022eca13bc64705ce0e4c013847506365d44a9542498a1e17fa013c2e70c3a2e0c23a83f704ee09245d6831b0ebe2ea435b8a49174a21f40d988f9085a009c2e983c1003a2ec427486090a82226494a933915061f949508b9d1a3e26d44e9849907a606042f58a3a89d323e40d98b8309d2194c42744e9885a22ec51e8a950886284a1e0c8f91a5e10942088d8729d61644a4b93a12e520f02013c1b3110e273ca81858f0cfe009a23ec5d50c19092632382e72a56092469794eb11e20b9c0d9864727da16f4234c5d90c19092613b881904921874004881905ce191c3a483f714c206cc2ec8ba112ca174c16589a91506347c5458eaf1762007423a84e908d215dc2ca8ea30a6e150c3eb878a88d30b2c0d98b15236e1acc99f847d08d208c491482370e4e4d6c06c936289d326a423a922725ee0c5416084e90d36172438b878c89d306cc4b285d315f2352c43d42778c8e0b9c537827709d2423c00485db1ce62e92274c64705ce34bc27494eb2a5513a632382e70bb2176c5d08ba50b7a06cc47893ec84ef191c173847504ee1f0c69785912a5509de23a831b05ce2e0c1c9801d176229245d2887d036623e4274842d2a06117c2e98b9d14ca02dc54a8277117529be5378a8794922e92542c5db05cd29be23a839314ce0c3c118827d2626073c53b8a6f10f529de04680912ce929be23a830f011a024423482370011299e99f82cb224929961fb86090ee6489c5d8961710ad298600e8f35176129661c1800894930b9c523c5db0c8d28f699f86ac9463191c1738749003a2ec43cb889715163abc2ed882f174a15dc99f86b082f705ec436418981f6069cacf81890cf60672196cea1065928a6082800894371ecc0044a13816e2e72507c8f11e1a1aca3e1c8ef0636483c3e18d871a5e220a39dc13702f9134639d8737067d0e6e1a3839b09a1281e61283d51781280612b892283b7037c99581db05164dd24fac62f0bfd0c463b2831110ad0cc60748600865f0cbc19849cb8d9a5c824d5c62d0c6201aa42dd4f10911)) (q (ReplayFast.packedGroup 6 0x15c41a8860d06365d4491388f90ae233e40d982a1046e00743ca898b10921acc3e993390336163c422809d08c2028c13e9313039e29dc332824f0b321adc39990bc86a306cc49f8e7500d503ce1c984750262017c18d84af078e03cc47c81b32ea215c449f9227205a01aa167cf61008a173211bc31b1b0e23bc3e140f380be12bc098839308ea0c6c1e380f3055e007419c8795004e002414087af143e174c0d680e3006a17143048637112a195c89c40f38c9216f202fc00908ea1a6c2e9813107c60d44150826d0c3a1e5401382cf095e0f1c1e284f5020a0abc1d482370672017c6a890811db1017e08282af003a09b419082cd0f2a091c52e8a951c2620bc02f8aa70fbe1f443e28a89131e26740e582a7080607ac0794237855e00741f182cd0f2a091c1c986870d920b2c2ee886707a628242a1899714ba2a54417823703960a9cb0142cf8d36174c09883e306a20a84166826d0c3a1e540138475048e1eec43088670d6e093c16783390b06175413a8105055e14f402f8aa7075e297470987d1105e1f7c54487c51c6a263c3e786e8875f28e41d7453d952e2a5471a83af9aa2322c37442cf8d36174c09883e306a20a84166826d0c3a1e540138475072606cc1d782af0d92183416583d3059e14f4b018a950d56354496786648a7b1b24b2a83af055e06cc1f182a1059a0f4c16796030faa1aac29e865313963a1c3dc46c9875e0abc0d983e305421b2416647bb8d36174c09883e306a20a84013826d06420b3430e879508ea091c1c986e3146e327c51c8d1f1516297402f87d1067206cc1d7801d055e0ea485e82cb07a61eea3e8c2cd04da0bec2c185d5105e09d4082801d055e18a42c4884312fd0ebe0d983af084908de16581b3236e1aac2e2801b0ca60c3c11888bb0f0610b411b80d88f77219c43186e324ba327c3048a8b236e559444b801b0e320fdc187845f09051ee678d87188c7718ec00d46c985960b3c364463ba6820ec2167c795054e01a418a82cf090600d422f8719016e0ff4ab294bb24ce2a54aae8a8900be35fc0c08d0f0f720a1a1d7c7bb075d017e02f801d191d017e31d87950fc2323c54c8eaf1c26209c19c82fd11e2470402f80248f9f07ac0e540f3ac0603ca3e5c7e106051a6e09883e306a20a8430e83930d3618343e5848500491f2e3e587bd9ce61c7e2ea83388d371a6c3e5871f0f0b39cc19c471f8d360abc1af82cd04da1e542c196e90c1e5be45448a8b151a1f5c71a8eaf1456384417e871f0ad210b4223844f0e32014ca5d92670246093c0938125055212cc517456991a2120c32985688e3f0b3c364d1110fa91a6e18e8681a22234ba212c1b3084a1f2a31dc88d1116009438c8c7300be17860d6863b02e5150e51c8d51192d109647885710f9e150c5074173826e315c0b980d50a2e05f21a8c027072e191c7cd8351004e0e5c44043af9e1a23c450787850a8601aa1a8c39308ea04c4ab68027072e21fc5cd8b990d02191c00e85db171a06cc1d7842502161f2c1a888b7117231ac329842d170a1aac2a187d52672565a1a8c027072e11d43ca81310c8e2e642ed8b8d152a2a646a88eaf0bb22094306857705960d448db8f1c884b1e5430492272c064f3c2169596875f009c1cb8475026221fc3238b990bb62e340d9810b0f961b2c3eb85d90c1a0b2c1e983511506347c1d7862b2c0618f42b8869b0b92138c28c8b20875f21fc5cd91b70d56006c32982311d0e1c9c78d8b8486a30b2c43f8b9b0f2a3b6430491b7003608c4393828fa40216f20b4c2b312fe072c90b84b713221aeca9186e882c7176c9b68b8c826300240b1860d004e04c41cb91150c8e176c73a8b8c82c71f44098c351026206b42f04131943605a41d782c9055e0074136828f0f2a0e4c0988a951aa202dc44b871907ee268a098ca1b02d20ebc1648339055e007416685d3004e09b4190828f08ea0e4c5538163061e006c212871f090e04c421987bd0e3104c619c88bb004a194c32b911502621802212c795085a117c45d88b91afe1c6401286570fc21eb43fd83fd1b7652ec933911512ae261c544910502922674851835882c70ce400e848d0916489c167842d08be22ec21586530cae058c30043af94360abc0b4801d059a174c136828f0f2a11d41c981b3084a006c18786c9152a20ac241842d075d20ae1c9879504da286c00e8169055e009c0d9828f084a006c23a830f0d922a5416685d30f7a1c6421983ae8f7b103c2f046c99aa202dc44b871907ee110c24143af917622e432987d70fb20eba212c5e107260a3c046933f21660a7a1d7c87b049d05a60b487bd084905a614783af08ea0e4c364831b0f7e238c0b446c9855e0a3c1d7835f0f2a11d41c982cd0d920ce43078f55151a28ac41586532e060c3c15085830baa1a5c0128275033e4454b21848290571e54166839308ea0a3c1d786c906720abc1af8f5515163abc45482fd0542160c7a8882a915311d414783af115222cc00d9239001122ce0d38ea701f60b3caeb819c91531ed4004480b90164f8a364c1b311ca122c38f830f0036273c95843d38a861652147c28f07a515c618a82cf23810a3e013887f072e0244b81968300a617345a4857109be52343648025051e1e4a212cd61084a0c721e9c8a90542009c454826d06a20b341e986870ba61e541c98009222a) (q (ReplayFast.packedGroup 6 0x205428080b10be50f4e96e80a701dd0f4618a840d052a57a20a5c6c50366052c22f83d1081a565a1e8c1b313560f44287933902e601aa1e8d581003619ac2ff414b8a2a193433e4131a5fa1e7c3ce807f0ff626543908303080a227c416411b80fa198a084c5d300260abc00e82a1059a009c1368321006a11d41c983390296042432986570cba196c08d81310ff610e46478a97152a390c71f80b70e3200941e0824f0e7208847b6837c826300d4009826d055e174c19c8475004e00741c9814b0212195c08d8653059a0a842c182fb07a21824310861b0c3e1c8413a84031d3a1e7c5418f2d1a3e1cb41f18c6b02621c621e8c035002609b415785d3067211d4013801d0726052c08486570236194c16682a10b060bec12383d10e72093c7c98719078200221e8d2fd0f3a1e7c390840510864a545458a831d5e347c33f43c1a3c20e5c400845f0036069c07d813d03390e5e8f086cb015a1e2c28a85170a1e117c00d81f3a67202ea08dc65d0cae194c16687d715ea1f6445a8311049e1b2c3c5878d0a2a145c28782830236231c38c80f108be055ea8e95ca82370bec30486210c3e1804390811b01e21e7ca5d871882130b3415083390b060abc00e82fb02ae09a4304861b0c3e183c13a81090e42100c74e879f1506557468f8433116e1c6401287d70fb2093c36591e101e22422084c2cd05420ce42c182af003a0be454a8a99016e3abc38c810903e61f5c57a87d90622093c0ba86cb23c20f0400d41f39d4620b4012823f05fa095c2de85bf0992038c06c806b267207ca188c7e119490be66478aa7194a22da134c1570d2e367c5138a250fc21f7c6a88d1f1d3a3b64553883c82af210c3108aea82970b2419c82af003a0a84166819f04d21014421815702962a0c68f89b513a238b438c869107ce0be445d87d715ea093c21686cb090e1e2c99c84ff0be2143a134c339055e0b3417d82690d1a197432d886d0fc210e49e7879d0f3e2952134c2c906720a84166819f055e007434a802505f2093c134889907ce2a0c3f087df1a3e2a9c436426987ee0ff4243848d0e32117c272852b04d23d8217cc01d0fb20f9c45b83f71532123475782fd235907c6363890301b207c2084c2cd05421cb439c83e3049e1b0c0a386c72a3e38a424087188027009c1cb864700263e6a079c6cb10020f02009c027072e004c5c280f302120fdc23a839303660be4241830f14cd0be6165845e832f4b3c44a86650c1217242ff86ab09ca57fa009c64708d20c440138475072e21fc5cd8433032e2e64079810907ee00d45238b8d05f23cec74387d71726194c165887b0b92173414984e301f6523418781f326824bdc00942f9804e0e5c5238b8d036655b408481971732100423a80f307ee091c1c98a97152a38d46a882cb0c8e0a4c3a7830f0462120c17c93e30e4e187478287970c1216f425784cd0a4202720cbc475006a04241fb8f1102c723c48e088af062a3c32079c883004e0e5c43f831102c603cc0854163804e0e5c0cb83d100d6220c071816287a3220c0138397032e132432385bd0bb64bdc5c6419788ea009c1cb887f062204241fb803507260c54100864705a200240f982950bb21834079869f01b2176c0cb81b31719065e246848305e211840cb936305910c4623a810907ee0e4c18d97511e210b067e581cf0da252020e7c78b1466143c0354109804e0e5c32385db171a220c0848475004e0e5c1888b930636073c3eb8035072606cca229751127e163cb21806b05821e3c64185bd0c5614643688c9c8623073c30e81091106009c1cb8ab110fe2e6c01a956d172643ac3f087df0c8e3e6c343949d003a2e643cb889715122a0c68f89b505960a4c8f092a1170a10cc7168e87030306043fd8a3b024e17ac46989f685274cfc89241cf821211d4013839710fe2e6c0e787650eb643aa0e7c8830212009c1cb847510fe2e6c01a86c7120603640e790eb11fe058e0b18646839f00d423a81090fae0c6c42b88f91e21042643a810882631b1c48183308213009c1cb8131072611d40138397110603cc5cc81b30526073cab6801d02124cfc73a8310852721fc5cd92f7062a0f42084c1b3006a1aac2bb8f2d0f2e2e4c30e88e904ae16fc03480d9052604221e8c60925ee37d494a8b85085a103424143118366009c1cb887f1736220c0798b9907260c4430492f71bea1bbc5c243119106009c1cb887f173603cc5cc81b3039e55b400e8393062201a4474861d0f2e225c1e2cf2d150615dc1a8cd1f1ab61aaa188c2d301222ac40358595054e1bbc35592a1170a194c33284331d0e37d4aae86170c2a2a5438d89b7130a38b41e884fb0bd222fa0e7c88301e611d4013839710fe2e6c5cc801d006a0e4c18d8f11111e23e40d99751085a24fc99c92951e76182454a96430b7a1ab46a8842b267e225c16082f9062206bc641878e8263291c5c640f39aae28a202fc58308e646b201ac02708ea017c01a8647072e03cc5c688f90ae20d4423440f3948e00d204ec6e30dd21aec15b8766806b017c140809d06720a8423e847500be08dc04e85d306720abc136801d072604c418d8795004e00243d78a1f035a038c01a80f32aba22ec1fb83fd152a1c649b7863702e503ce32986570c6e55242ff40a381b20a7a04ec39308ea04c430e805f004e09b419080f311f2) (ReplayFast.packedGroup 6 0xce415787d72e6e1fc416e81a701f61c6422f848307ee08340ce813d0c1e195c1f3420d86720abc329867b0c1e0f9a049c097055e0c6c136907b0126019c034858d06a21c6416e87d704190d4618d845f041a5cdc41f8c7a841b1e3c7e493cb0d8a083413e4093a0f6589441f878f279609f458d8092869f0c6c3af82ed069b290cb8f902715e10bf63678eb885db1d7c18d8cf9259216d4b8b8c671a990b7605b92b685ab27fc4fb95cf0b710aa62cc905324850a7643786d101d20fca097c013003204bc52c8338836b03cc28792ef02fa17fc0ca863a825f0064009812f04ea0414012412f802623aa05cc2952a4a117c2fd83d88097145422f40198096004c15782cd006a02e4223812f0c3a0eec3cb80091ce60d7c157801d05420b3419c860f2df21f5c71c88d10ca65c0c00c886f021104be02580b9006a11d400486c502120f442239703113a234440281a701f62304097806b036a0a7428684e902710a763628cae836b14e42628d9b0271042614d88070f1902e6009804b017208fc08484751016014a084c013017208fc157826d0e3202dc52283fd00960d7c00e82a1059a009c17d8035049e1ce408480250f3a1e7c36281b505521f5c3c68283053a554a154c719016e29141fe83211e9a0aa4aa9942f1a120b741b68431130e31d43fd42a98e320ff41af829d937a2a3c6898784845b3d340dc86bd102906e67a6870f0e1a08844f141b58e72049409181270e421ca45178f4d102a1af426b870c8213004c16682a1049e1ce4157826d0e3202dc52e83fd00960d7c00e802706420bec6dd82ed1512042493394bb036a0b7c16a8f2e836b049c092899d07fa1fec3e38943053a1afc0dc88731dc90426009826d0e320abc6dd8a83136a2a2416680b714ba0a8412782ed0e7202e411f8a4507fa012c1af801d004e0c8417d803508ea091c1b6842f086200943e287c70d8a263c0849553024e08b43eb878b16920a740da86bf10e624dc13a81dd0d3e59c214ec905103e2052116cf4d13c61c4a084c2830f1a1f5c79782a9060502e600982af04da1c6405b8a5d148a012c1af801d05420b3417d80270f2e1d146dd8a89150638d405c824f1d7e154435b8ce11dae115c0f184b10b42205c1fa8431297502e600982af059a1e5c150874500960d7c05c96f9067239cc00440b98026012c01a847507261f5c004826d0e320abc166879705421d1405b8a5d144e0d7c7b285230d961e3419c82830b06183c708926705fa10b42b4902500a64fe4ab184a90a31012e00982af003a0b34013826d06420bec01a84750ba60424343804b0fae2bd43ec87e10fbe093c05c861d0f2e0b2c0988719086602dc1fe956529762a54aae8181151104c68f0829281731b2c3ad878b017252d409888ff25ed02e636586fa809704242e98013055e007415082cd006a009c23a839301721824025873907c6093c098860d0c2608b414e88b8845b11d401a8013055e09b41c98a95016e08b438c429d855e184c219829d0e3104c62df88ff11cd012e05c8609021206cc2e98013055e007415082cd04da04c402584031d3a1e7c1e2404b8c12174c00982af04da00d423a839300962a5405b8719004a1b140a5861304ea095ca8f404b8c1206cc00982af003a00d401384750726323c45b88b918d6194c21d87192172194c1a7868705f6091c1a6804a869f1824311861504ea095ca038330869b185c14ec14b0049012e4bf88fd0e4220b448f87fb14be012c32f89e509fa16cc45e4131817204240d986870ba6004c157801d05420b34013826d06420bec23a82470c3a1e5c0988f2d104a0d3c1a68403080a297c52e8a5b1d5e38d41d785431a3e42d48e584b710ce1aec45b88b90e121ca42f3836f125e2052098c2af0f2e182400e82a105f615dc2bd857f02620a742028721056213d429e42b1991e22dc48088b8853b225c7978a831a3e323c45c81cb087623ca098c2af003a3a741a88a82817304242e98013055e007415082cd004e09b419082fb08ea091c098857b0afe02e430e83bb0f2e22549e78a89151610e421d8e35133a3abc03f87c5104e26541818057054e100c1588a4b06b212bc1e380c9264902e600982af0ba60b3401a847501721cb439c8823049e39fc481829c8173004c16685d308e615fc2bd82af003a009c136832105f600d423a80b9116e0f9c54b8a95004a100c2028e3f14160f4c394805d1e9a414c4f7890525d502e600982cd0ba611cc2bf857b004e09b4157801d05f600d423a866100120f4c24080b9148a32fc6a88a991d3a146c6478c71117112061b68221279e4a543fd879f080a1c821e9c24f0eb60f4a239c013004e09b41578f930e3200d423a8393045b052c00441318026009c13682af0ba6042400e82a1059a00d423a839302621cb439c83e307a600220fbc1f7045a09f21e9c24f055e3e4c38c91e107a611a60fb822d00850f4e10e824e85af002c094421da67e087214ec653043b5364a4041319f261c640d982fb048e4bf40128797047e052c1e8821d02622a5454c8d511d5e2c3444c4131991e22dc330865f0261087697e80250f2e08fc3628f930e321e7c3ce832105f610b422f88b9252a153454b8a95153210147218e3f14163abc390872900ba20b44a589ef12fe0b5c03c837d2e5e0a741e9878b1002093c10e9053120a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18e405c806a8bc310442f04029989629cc6c68743147200bc014460b989629cc6c68743147200bc1e5888b241a175c082802996de00a45c44261989629c468f8a731b1a1d0c1e58891174a2b247458b730b362e3419081e900521f7c6c990f70f3226b2014cc4b14e2347c6478c7914f235ac7578a7314721d0c448832126e207a40c887c523ea05644df84090566285c02d8261105e426c27b80288b8f00242cdc26b054515a62b485d704f209ac0824579914e0f222b4c0070a7a09ac2cd8bce8a7b001c08282a28a6f16643059182895b182430040758c6a01d2212c88d20f2018c8198329086615e21e4c2f10c0204f400d41638a2e208425640f7a7ca030cb4d409f969217fa03ac411115a4e3c39d85170a2a1e04a8e845f22dd001e1c18c2b1502001c824905f075623c499f84490ec22b0c07f83c910de171c7fd4007870601d40ec8eeb2936027c003800910ee29e465f88aa800f001c04fc68100ea3bac0ec809f001221dc539816307ee10445c98569254217ec5f3409f8842058a03ac38300ea34e404f8007184a002443b8a7118f2347c5398d8d0a6e222c9068be70b322b546088b9317562de4971832126e2085c0f48a0d0f8e4c6c32a400791e20ee40d98006813f01d4478863f013e191ca4f407587061a0461280f7001210942b4853717822f9c2ec859917a2312c5398a711a3e31e4ad48075175514de478862f0a7a19942ee86a90a6e2522212c41102c710940b146818c7e23c48398681114903de47880f68cf72eb45ca8c1d06423fda174c2e91061198e0d993eb190119665548ba117ca44d48038d71176e09e45b746558d722052324c8512459191e31f8b2a8c8b20a44a587fb01de257231dc21f26a916a68298b5314190e5632a839489531b143ff85230d3a1e3459f8d07095216a22c3cc770b0d187647582748c1b1fb49684365a41659cc1b2437192160dc2017c02f005600b49288ab08bf73634b348a0c8bd3463c00b893088a70cec98884531901179e1178b6a8bbb19942e445d397862b645d68b290652463c4858a0c8557213415545b58ff61f143908a1709763b5a0e0c1c1044516ce16581308b53482c71445978afe14d4417459583d242822c6c66b003515ee2ec8bd2826b04d430042ab855620b22b4c88d27fd153e5b6822f173d0dce1ba8a0d06e65ccc123823a8a8742645eb453d8cca27d2038c6c502121ffc65980ad006601c2192c3250c8914e6191890512522624afa87288a23176c26e44fb8f323822277cc010e922f3a1daca19076913a62e485cd09c6233ca4644c38da214343c544818a1e05f4010c021027a5cda23ec5c3190605f2217c42f0b7d11ce62986e888af5174599442f91be23542de43f38a7e165a1e9c51109dd0f16adf86f8828b16a403540c780ce0ccc59d85c3098603d407f80c729c205121d7c1b3127d03464458657123502a605480d0872b19643fd436f902654021b6d05f1fea1fdc628434f9a7617fa178c5150bfd0a0e0118fcb1cc2019c28c427da27a1722122c06b0a9e0d8a106c62d13564d3c18c87b107b612320dcd20b2686037a0cac86f0da61b447dd412fac32237c1b44125840643b45b140cb86c221bc38094b511bd024e0be85ff032a3b1a03cd2b901d101b630991e8806b03c46364027881603cc8f0845f003604f47464021826e0d647e580e880273be43c54009825e0a0423a812f0636009c00980350726174c0048097003a0abc1a7824f00da31a467c83f70042187404994450b22163c99c807906b21994a72407985421ccc35b826d0e3202dc5228d11134e10b419082fb019608344dc89bb137a38d44fb89f9151e485c2cc8275024a01e43f281b8824b167c092824502ea198400d82f10f1e13fc64190810be109162af87c713424ad2092c125024617a43fd889b0f461c82106c26d0e3202dc5228d11134e0bec1ca8c93024a0a0c0dc878f0fca14643e3848f129a157c07792b4819716840938dca812733e4634831b2e6e1fc46338671088a0a7c2e893f527f2532c122883b04f9008667c88f903660d3c18d876519d207c4a4485b52e6e319c99f829f0ba2219401084e680db004c1c98475006a04bc004834f049e025c157801d0ba60a8418d826d05f6009c19c820d01261cb43b2861d0d6e01b41b783510196073c1b68aa70ff61c8431487a303d63aea1b6c03506b2004c0978097055e0a841368a95016e1c64056951d291a03a406380d908f90d6628b86d10f150b066d68f4d09aa135c40780a70a2e315445041cf88721f941108c9a8197210c5418d1f019610e464c40cb90862a0c68f8aa706421adc54489f71c7e267471a8621080a052403687fb0f8e1eb40e786530582472c1ac8ce30196168a160c987220a0b0438c8433118d073e35b82fb1d0e22ec38c836d015a073c6d586d109ae13ac053943310290d4600e86b700da0abc19082fb0c1e195cbb5835100ae101428d83e715122a0c3f289f71a3e16842cf8aa707ea1fec2af81e3126e261c14443518cae1adc1b7806d06a22a2454b8787154e5bfc53543518d6e0dbc71a83510f4607ac372435186421adc4fb976b0e8e1ca41a8898d120a1f9414481e3043e24f21b7c58918b6485a1a8c6570b6222dc1a88a9681270c6c049885886a338fc35b87330f4227dc7a688cc83e31d940f8420d812e) (ReplayFast.packedGroup 6 0x36349cb8c2f186e308468d88b925d222dc35b879b064e061c2ad85b506e242b451141979f42001c51a8021032e00642e3c38f0735065e00e802107c621dc5398d51063a150c2ec879717ba06cc0cb45ab83c60fd2010c5ab0042051a119c3ab046516ae01082a2895746fc5dd4233846612ac22593ba8a3b1fb41cb402180420e4c196c009010f23e40d993e919010086010823f010e0f1c00e8275049e1adc13688f90af6147419f8cf90ede10b41fb85fb134e0ddc0648df902da0d54196899913a6166433295bb07190dde9b18aef01d60ddc173457b86460c8438c853da37e0b9a28ec01d0d6e07a48718ab7146e16ac4e940cf803a101431280cf092d117620181eb2be50c9e00e87e529bd0086043832717c62aa422e8be517120084256c009090b45ac1cd4021800e00745f68731158221dc5398a7914e2354405b8cbf1a3e31e43148bb717ce36e40108a2126e246fc5d04021803a052428d8405143e19946aa8021095911761408bee88af00742028d5502b62a72214c87f2d160c8c01c8bbc864f0a041938fa0882f04dc1e2ca1f00410c9e0438a35296e0c742bd832710ee00241cd88f90cc50c9e5398a7914e202dc65f8d1f18f217642fc8bdd003a35447648629296e28e46eb86b71b7228849b891bf173d0c7600394e28487308c35b801d15ca21dc5398a391aa202dc9718dd90c523b245e4871b11b62834190832717661db422991030dcd021e043827504da0f1c1e28009085208fc1e282e706420a8419f81e90486219c2d590772035090e11f8025000e0a84190833f03d2105c3a68fa3055e23e40d982430c12184c4bc4243800e1ae435d82af06420c740f48243213628dc51f8a4118f2245c69885b9219e2c1c06483f70e3204447c480eb01f6385c00d82110a55090e00e87a108de090a214c1a50049105e00e896720350f161c79048863b07a43d184031dd1021e043831c873b02dc5e0431d800e00741ce8ac117122f8c5f78bed063a2f2c3a4887714e629e45388a391aa2363405b8d6b1a3e31e43148be7176e06944208b6f0d423e8c5d08383231a37148fa892d26e203241fb871b0f8a23e40d9854d02223e249da439d800e16dc51a831d0bb206945ed8bd1157a2db41bdc01d0e9607a43498a73147235446c692e30c523b248c6931b0e361db41bd4383803a09c430c8b68868319942e6431d8012059c1cd426b8a2e272a128c40f0b8d08de0038c2882cf23e418d83ab0bc212aa00ec01d000f001c47881670682105c0b3c007070616da04bc45f003606ac2434007812e063418e82511aae001c19c870302ce195c28e86350b7d059e04b818d063a09446ab800704d6059c1e28237073a1046208853c863b355c18e44218e9a0a8220bcd57000d07860f08258831b0a8c0a34105882221c204bc18d04a2025c0824251804a06360038d570545059e12884210666105c8c88251084219e411b82f5074619e41998237031a059c3244421a37e09446ab845d084208dca3b4421890a0946003802504a2115c33c820503fa0e8c19984210d8a45741e288f71d7a10a222bc007004a094411b867908ae0bd2242c09700490c760038421063908de2428d57046e0a8c0128237090a0a8c04b4237890a06cc11b83c30ee6262c5ad45e18356112c24545c788be1222242c5c7251e001c13a848511d9171e12884858706001c0124367826e0f62128c007004a04160828007028d043e77580419f9e2de2003c00711b201046f38007090a5012020c00711b2379c0038cd70c0d00a61dc8f40800f00a40208007283901060878041084200a41b3825088af0e8c1998456839b15b4a0f81cd245914f636591cc821f00a4003941d008200a40878c2a805300a402083c50a79166e58f82a28083001c1518105008110a621087b30d8a457497784290a7618122b4d0fd188902e636280b90a2a19321e2c36708420f14456442f8f8e241449a429d83ba3712014c029085e309414e842f805210ba17ac2f5165e495a22bc45729e20e2a014c421005219d429ec0070545147621080e70c6a4e3a22bc6cb1bd65cbc22b922c885f14f4608851d0a7a00a4003842f111a092c1c7949b0bb61bb45e9442f8a7a10bc5e0451d8a7a001c602442fa37e00a60038029084b47c460340298052001c15fcc010bb62f42014c0410052001c151810f8842507c15f810f082308ec7d3410fa0160afc5a5810e805300a400380092542312c5398a711a3e31e4208851d26763ee432b842f293e091c2128baa885f18d4217451d800e00a400492a1189629cc5388d1f18f210440829157020a001c014851d04963bf228ec0070052002462592a114e629c468f8c790822041428e8247084a223477e4425989629cc5388c791a3e26dc8b38c8f231e1fec3e3895312ea109477e451d94e2347c6a185d723b910465d28e8b1776463c21986dd18d500a60148c25000e166c014829d800e301c082936684c3160c33f4075ab8a0a8a014c0290083001c6c84029800e166c0148007180204148204029800e171c2b48007189629c468f8261008200a400381052ab1010620892d9008241c46398deb0b4e1474b98842d08be23ec6a1829d2e5d00a6003856904c2312c53983cb0c1601d42f0862f0052218c2eb8659171100a66258a711a3e459c2eb80288c5f31cc365940b01e6)) (q (ReplayFast.packedGroup 6 0x2e4c43487ed2e3e005c1cb806b126204dc39d842d0f020f62107c007003a2e6443b8a731aa2225c1fb889514e231e468f8a39172a2e3c55887050032169434388f908521ad44348b93231e005c3f6971f12623b44035842d1ee504c65ca80d30ebe091c03c8b8317362e3c18d8131027a001c00e8ab117321c1443b8e7b14e6058430a86171aa223e444b8169054e571c5c28b930fda5c7c42e806b03cf163c0d8825082d3007443b8a7118f2347c5398a390e4225b44b983290866018c00b832b044904c600380d306361d7c03c8b8317362e3c5588b990f2a06bc3d08af10fda15dc9648b8d02c2195c098813d8e922e1a098c01d10ee35545388a7b1a3e28ac743869702aa2432069c07917062e3c00c85a501a600740038b99106a2d9c53e8a731aa21e5c44b815d15622e6c1808a711a3e4a0463c8a791d5e26dc51c874b00b61a1c30f9167154e092c3e3896d13ae0adc7658f2280b700740ae8797085221a435d918f0bea254c4c389c11422189c02d8287080e10cc01e903281a7001c00e80d3172a2e3c5b38a7d14e2347c53c8d6b14e635443a5807917062e6c5588b990e0a047473d88970c120fdc0ae813104962e345c2861f154e25b415b82d9172624c43f6842d072e287c09b873b0f020fc2098c007003a2e645c78a7d14e6354444b83f70e9639ec3048b9514e231e468f8a3915621c1400c85a50d0e23e421486b510d22e4c8c780170fda24c42198b85072e28cc4c18a1f0cfa006c0d88f88823b001c00e8b9518f2347c5c18b990e0a1e540d787ed072e2e1495084330bd1034e00e8007172a2e3c5b38a7d14f235ac5398d5114721d2c03c8b8317362ac45cc801901a639ec44b86090c2a185c08e82a7056e571c69b820f0dd22e145c98211008612bc3f6872701b2171208ec01d0eba25b2069c007003a2e3c5b38a7d14f628ac5388d1f0e9601e45c18b9b15622e6400c81af0f461e840698d55023a092c5c6890d0cae2a9c0aa96ff0bb611fa08ec0070f2a2ac45cc82cb023a10040988b84823b00743ae890c81a7001c00e879516ce2e0c5588b990b4a224c0b086170e52251416580d30eba04c4a1b4079800e2e6c5c78b99003216941e28835189629cc53c8a71147235447578d1f00f204f4003801d17321e5c44b8743156229d45c290d502d20f948b3811d093105a6003801d14ea2e1486a8b9907fe091c0ae8797156229344178169170d04f60038ab11732243c53a8b8480f3007400380190b4a2e645588b8f17360f145b38301106a1e5c6258a731aa2225c0ae83f71032079c164824b171a4abc30f833b08823fac1f6896d027a04dc03982a7172647e403588e10d960e5c7a580990a8e01e20f3c01d000e00642d28b9915622e3c5b38301106a1e5c6258a731aa2225c0ae8a791d5e28e43a188190d0e10a435a8b870476094c02d903d0fbe079a129c83502ba312c53c89e71d5e1e5c3a18709149a14c42cb8ea308e6094c3eb8f5709f90c0600e88350f2e312c5398d51112e05743a1920d121e5ba430a896d03cf312c53c8d6b1d5e29cc51c8743056e0c04374882f0d8213dc0f343c5972a2e3c1198b670e96001c00e887714e635445ca8b9920922e34957833b088212ec44b8f5507ee0fbc09b83c5172512ee003801d17321e540d786cb0fda0e5c078816122f63faa214c15d0dca4ca415b88bc80430c4c00d4019800e008400c82cd08520ea40ec8007003a0abc13a835f0c2608fc12786b7078e4972214c01904ea23b425d80190b3a006400480210852158c0124429801210a41c344bb803212ec2cecf65004912ee01083e3000e00742da8a9514ba269c00c8703047e0abc01082cd0f2e09d413682fb0b8e2a2471a89ff0c0a17ec1738321231e323c06785f50e4212cc31184bb0b3a03342dc45fb800e006411f8021059a0abc3cb842920960f3a2e3c007003a1c0c15782fb1d92171c2fd82e70c170c848c78c8f0be9181620181eb21dd17ee00e862922be1c822fac01d0ff60c446c98ea28b8f001c157956508521c622dac00700321c0c11f82af00420b343cb827504da354405b92cf0e3216a633284e888532104012437b803a16642d44371a35a141a00cc2a3000e008400c8b8917c62fb45f4879706e22aa47138fcf16de09e45db80b714e6312c8f2800886e300645f18b8900422fa436a83710b8e00221b8c007003a2fb45c4879715821a1c41a8c4b14e629e45388a391aa2282c05b8d6b1a3e18a444b8bb717ce101413c8f6516de1a845f7918d1f9e0b6445e87210e36219c43486b9122a48343fd8dfb032f06442808039815619842fa4019800e0074010801906be239401c8c17101207640cb80091a4e10a4775945100d9065e003801d182e0d7c3098e7b1ce606ba01cc0070032239443f8021032e0dc41c980090736349c01c844d036650849f58487062a273ca5e842b1ad220421b8c021032e076400c88e5048600741af8613106a166443b8a73278e19ea121ce73046d065e40480199f42001c0cb8a350042090c24280188557007403e92350555090e00381d910ee29cc51c8dd706e202dca7491bf211e090c00e832110ee29cc6a88ec90c5229c463c8d1f14f232fc757837b26e2005c2ad8c1d0f2e457c390897f0622209a2adc01d19450dc6003801d03b221dc5398a391bae29c468f8a79197e) (ReplayFast.packedGroup 6 0x169443b8e7b14e628e46a892050c52225c0b484050aae22f439481e90bb6275c79143678a3a15e43d78a1f08860a6c1b343839cd23c8a1adc795035e14742b9434d800e092c00c809b00f215ac5bf8bc710ee29cc51c834d08b6426c4348c29095e064428e80c9143e18dc2e1434d800e2f1c3ca851d18510b7e003828f864208f68df8bb082d300742c4918d16e5047600c809b0c56047447c866515ad0476003801d0032026c315868700f2169469c8c2f15b258345bd887703d229cc51c8d511b1a18a48c68c2501461e5476c80d31179028e1cb91e123f219ac1e4409b823a026c60982bf034a304204dc11d013630c41f58c2a8137026c43b87490e5a05a408e8019047a0f8c18d8bcf04a616c41e182cf1ec21f5c2b784e305fa028c327423d90ee1d241f181a517a9026e0b48079023a026c212809b14e635443af831b047a13bc1298f54847b007418d82330ebe026c5398d510c52146c5388c791a3e363451c802f04a6225444b8f5528e618541fb8ba50e420c841389371180a1fec2a987ed0db63f842a68b450479094e3ca834d035d06de0d7877e813700745398d510c5229c463c8d1f01361cb43a483e3003a146c119831b11f2094444a88970c2a0fdc55e8afd173e1c8413893710ff6153432f845f116e12243eb81b12592287c5ea409b803a001c5398d510c52146c5388c791a3e02dc6c68a39003200bc04d8bc3184a29d43658bad04e24dc41658253112a182430a87210ff6197c48d87d7036d094e00e87950f424784390801b267e1fec2e485cd0cbe138cb1e92ba8137007468f831b11f2094444a88970c2a0fdc39082cb0136194c32f86610b9a1fec69282d30035026e00e831b0ebe246c45d87d7085a4b2417e809b2a3208c448e42518ebe1e540d787ed259105a60038c2f023a08cc5d8801902d2541211ec0bb003505a60038c2f02d208f497b87b1185108f60038c2f0ebe53641474169800e0c6c3af88f92592217c5ed87d72e2e1d240768877161e2f1a08ec079023a30640b48503000e00745ba8c13182e21dc3528e7b14e62ef43078d511802225c1fb82cb11f206cc7c4829282d3140c00c8007003a305c0d786cb0f2a304c3f68b750d4a2ef43c584ff0f1a21dc5398d510a3628cc07891e114e2347c5058acd0e0a05a4600860f0cae03443c38d431aaa17c4b7f87a507ee05fc0c285211fd6153428c8b3f0f0505a660992f711f20b2c99f8418823b001c00e80790032047461b8b810ace07a40b48fcf1cf611cc4348609044f12bc4b1819082d3001c61b8b8118561b2c61887ed0f2a1e2c27f8ae50b4a2f7400e8a7d14e628e46a8918d0c52146c3c489570e52282c6c686a503d2472c192800303220d4c48288932315047603c8019023a05a4281801d0e0a169443b8e7b14e618243078d51016e225c1fb813d16e62dac5bd8b790fda23e41658283041e17242e686a909c6553c2c884cd0b89083e47c92ab267d04f600e8e7b0c2e21dc5398a39240a18546a886290e8e26544bb871b0e4229c463c8d1f14f235ac5058d8d03d23f3c09e82d910ce24549b88dc50ff602ac32f9193123505a6003811d00f215ac5bf857508b621dc239886710d230a435d86b914e612bc0c88e77044e001c064856b10ee29c468f8a73136e2dfc1078168844f001c25b8bda841f001c00e856b10ee29c463c8d1f0e0a006415383f9178e4c94605865710822ec49b88e0b120d05a6003801d02b22b843a3871b131a27144078409015640241eb88b905be0a1a098c01d00b214cc29a85290dce494443386bb0d72462c2f989550156205208ec01d0f2a01e438280190b4a140c43b811d14e629e45388a7b147235446c68d6b1a3e31e4515802f026206bc3d187a1016e146c1c186cb0e42056c5bd8b6916d61fb49b891e1015a03c449887fb047a10b42a68d930cbe006c0b48b730c1e295434b41698e4e4cfc0d592bb0339056e00e87a310ee29cc6a8851b0f421d1c4ca83050e5225dc3908a7118f2347c53c8d6b1b1a07a409e825923ea4dc410988930ff6241432f890682630074003887714e628e46c6802f14e231e468f87050aea2ec419093710262092c60589ad0cae14cc29a8fd9120d04c600e8007176221dc5388d1f18f24dc413887950e0a30a449885b32765047600e836b0f2a01e438280190b4a21dc5398a7914e228e46a88d8d1ad6347c017811d0a3606bc3d187a1016e1d1c4bb8995139a295c09e813116e6195c6a186431af104c60988b7a827b07a416c830504b2000c113413191f21fb43658b6b0676110407891e10f163fac77d8cd90a1211dc1c5411d800e412412591bf178d034e0ad815d06b501e60038705003216945cc8ab1171e2e6c03c8b8301a6091c08e801d026220d43cb8c4b14e6354444b815d14e2347c9408c7914f23abc4db8a390e86016c2ed861f154e05a42fa82b713aa3c8a098c01d106a1e5c6258a731aa2225c0ae8743241a18540b4801d106a18546258a711a3e4a0463c8a791d5e29cc50587970e860adc1598e1f104e219c43486b9231e17d43e389eb11a625d4280973306ea0de445a9010823b034c03c8b9b02622e543af8247171e0c6c09e8007003a2e545c18b8f15622e64382887714e629c451c8d511a3e31e408e8895112e18240ae820f171a187c5538169054e0adcae386e5170a))) (q (q (ReplayFast.packedGroup 6 0x46349948ea3105e1ba45c0886905b604fc53a83031766263c1ba8e17138e03ce0c1843e814700740038c37189629cc05b8bc91aa23a745388c7914f23abc51c8ae50e8620d430487970e0a028c5c08a751766029619080a5191a209a052c74714ae37f44bf85550fd5028e84d82271f9d00e604d8079003200e41cb80a3048e0d340528169077600746008acd10ee29cc53c8a711aa202dc7578d1f1d3a210c5de916717a2160c17c80f31cf6384430f897e85f3007459c4169803a006403c809b00720e5c051834d048e16943a18797106a312c5398a7914e228e46a880b71d5e347c63c80d71d3a225c20281690b12176c3a38721176a265453a81cb173e20bc34582f882d3007474e87970e86091ca398a4d14ea3a8c4178ba50fc21f7c0e5937111e502962d28c11000e007440c9451048e1d0c41a8c4b02d2187c5398a7914e2188451c8d51016e3abc68f80d71d3a1d1c3908995039620bc34582f9014905a6003801d103251441238743106a312c5398a7914e228e46a880b71d5e347c63c80d71d3a519c214870910d214b4751882f014a1f843ef81cb231e23ca051c0a302d20afa079c7950f3a3a3c0ba80f282d30074051807901360e5c6ee887714e6354474e8a39007200642d28797106a05a490288970e12101439489d70bb60e0a051c007072e006401c809b103201e42d286870c560f1436580a30a2e0f4c2ff817d0cd647e400d878b0f26544414d8e628147007400386cb0d0e377443b8a731aa23a7440c803701462b345de89832a3a47e407987951cf6225c384852107c9028e00e80070d961a1c6ee887714e6354474e8a39103200dc3cb8835240a225c38485210a5a463487b8b6b0fae028ca8e83e596421f5428a845f21390f16003801d1bba21dc5398d511d3a28e440c80190b4a5144a338acb01ae1c24298880c872f001ca82834d80720d321adc00717b500e604d80790032169401c835b072e0afc00e87430f2e20d462583090c1e185c5398a7914e22b246a88eaf1a3e31e474e94730e4229d43058ba4872f00746ee8877241a0c245398a391aa2146c74e83c50f2e4814b7483970e36065c5b943c5803a21dc53d8a2b14e2347c5398309159a3004390860f0cae03449b78311103a54da1cbd6e902390d6e01c8139800e541201cc01d0136206403c83e310ee29cc53c8a711aa23abc68f8139016e146c74e830900720e5c5668bbd0e42304400e8991048e20641f18a7506b6072c5d387d7056220b21cbc01d0072091c04d881907c604e4184807910ee29cc6a88e9d0a3602dc5388c791a3e29e47578a390f2e481439089910396209c3eb831126e202942b1835b173902965e08a75175500e609c809b10320f8c03c8019047600e400e809b103208ec1f18139061201e443b8a731aa23a7428d8a7118f2347c9068acd16ea3044365871b059650540528ba72d16085c8c787c4861300743ce86151cf500e600e887714e6354474e851b14e231e468f8a791d5e28e490686870b4a1e5c41a811d240a1854390871b132200e436581970396209c1659415062202949b88b68832f00746fd887714e628e49028a711a3e29e46b58a0b03d23f3c16c91cb10ce21a448a81970f8900e600e887714e6354428d8a39240a1c6c6fd8a711a3e29e46b58a0b16f20c240f48fcf09620b644338869122a14048548039032104e6003809b10320f8c43b8237027229c41658563176245dc5e3836780de0d6c4018717267e17221adc00700321b2c1a185b32a22444427493bf0ae201aa037d4d90db6547499f801b00de173209cc007182e026c40c83e300f208ec2ba94a51852001c36582cb29b2505422f951d014a2ec48fa83f707de0fb47a5813905364e02052c6cb0ff247e4052411d8e8604721a7c9051419047600e887714e6354474e851b14f23abc51c920d0f2e20d490286150e8e1c84394899513e6275c2c28f231d4620bc0f487ca8137047404d825481e703ccb1c409b81360d3600c83318cca18ac1a7422790d2089a08ec09b023a0cc4609834d057d0cc608e809b00f20cc41ad8367180e0e5c1e283e310ed0f1600e870514e629c46a880b71a3e31e476c8bc30c1229d45d68aa704e224c4612842d0af2200c14d9162872f00746038ad90f2a06bc3d187a10ac60f8c5d68877064229cc5388457016e347c63c871b17862a9c13883970f8a1f5c32d891a86cf0cc43af831b0466094c1b385db173e0b3c7b08653114e138c00782311f3e37cc2b9891d10de03a49898a6886cf007427788771cf629cc3048d5128e60d9c602435b800e01e404d811d06625412195c01d0866018c6bf832b16690cc600c862b06b60d3433282cb0bba0f8c271887714e602dc5e18c2508be0cc48ea857886b7001c617834d8ebe1994167411d8032026c03c811d18260d341258bbd0a06001c00e8c1718260d6c73d860906ce30421adc7950a3a06ba1a6c007003a2dd460b862b11f22f442818e950d4a29cc5de8d51069a225c1fb81b315ae1abc7c4858c869b1e5405181ae823b001c00e809b00f21c1400c85a5023a0d3469c8c2f15b258345bd8c0710ee07a45398a7914e228e46a88d6b1a3e18a40b4884305b2309438d87470e5229444ca89d70c8641bc3e2865b116e1f5c1cb8795213613e4791434d823a092c00c809b00f20d341ad8503003a) (ReplayFast.packedGroup 6 0x1eb45398227048e20642d2836b014243f449282e28143167c0504227803a001c610873110ee29cc51c86b7200e28345e3832117620eac22080ff2482142c6b982110206346c00d87d71852034e39a84af25da3152052c007005e3084398807910ee1adc5398a0b1b1a28e45cc8ae1003215d422d824b286a4c3c3ca8533135a0c845d88237014a105c77d8633090101e61138019005e01e443f80d30e621a1c2d288e5051e19bc44e881b0e6228e405b8dd717861cc416c42c7803a19ec3cb8ede851f090c03c4227850201e2098c1b3078633e41639503139e163c96240d39ce6306a03cc0070d0e00bc00c85a500f2034c09881d9021621dc5398a391bae0a3c16c822718610b6600e86b710ee29cc6a8862914721e5c41a8edf1af6225c99481e302ba23343844227800e0a3c0ec887714e602dca748a7118f2347c53c8cbf09223094113862b0cca15e42ff829b0886145c28782b7aa3a4f4a113c01d000e076405b94e91aa218a451c8dd70a36089c2ad428f803a001c2d2868703b221dc5398a391bae02dca748d510c5229c468f8a791d5e091c60e8c2318361e5c41a889702ba0a3c45e8429149a148435a8ea3105e1f5c0e58b21131e145c28a891508be3f84053428f803a001c60e883503b221dc5398d510f2e225c0ae8c23016e53a43148a391bae29c463c8d1f14f23abc12383090e8e1c844ca81cb104e0c44113c1750cc24dc43ed908f0a961d8a0cbca73027904c60178019013e00740cb8b9b15ca04c435b873100f20c6c47c80d30032089c4d38bdd22d61dbc0d983af19f2043c5d992a107ee10b45e48e0506ea03ac10f936310ca03240358355054e267c4cc8c9f136a274c90b859f0a71089e05b810f1791065e098873100f2034c017801910ee29cc51c8dd7013e007439886b710ee29cc51c8d5102d229c468f8a79197e36e40cb851b144219842d788ba8417511466c859105361e420cbc15b021e2e120b4c01d0f46225c15b86e482b70074398887714e2347c53c8cbf14e604fc200951a827f00746a895c70e621adc6dc924f144223248e94131827e04c4539413f805e04f6a5b88768263034c0178b9100f2006405b810f177d047650f86410362103c1078848821f23e43b783af2671027e3158665013e1772050c007003a363451c86b70e622b843e087c7149e0c94506931d120a078c0508ce081a7001c0178b9900f20064003801d18421cc443b8c3714f232fc11b80d3185e4e5c53f8f431235034e0038bdb06620074003881918421adc398887714e2347c53c8cbf1b720c9c63c8a731b1a28e40878ce10dce472c299811d000e2b843e087c7149e0c94069410f800e007440c8a0b1472308435b873115c2078c08e87ad0f8e043c4ab890500b212dc9948a0d200e02d429486e2823b00740039371045e2ec2087c007003a07ac0f18a3918421adc57087c10f8e293c48287a7141a0ed419240d3a63a1e9a03cc131021e01e4017801901a60074a048a731472308c5c081e91af630c46b6879521c64c8c6a8918d016e2f243148dd714f232fc6b5811d0a361c844c8906f046a2f7401084ed0ff21dda08ec62b130608d401040d3803216940178687264601e40878131281229cc51c8d511b1a375c09e80d309222dec0f490e3095e29c463c8d1f14f232fc08e862b0b79047600e8007003212445bd8a3903d2438c25786b71f9e1e5405b94e91aa218a49918dd70a36156c0ba93710cc2423c3ed820b0ec638ac93440d3803a18a460e8b770f2e20d40f4918d01a622f438d920d032e047209ec02f00320074a048a731aa218a49918a391bae29c468f8a79197e1a1c2d288f9027a1adc6dc924f027e08d40108795143e39ec6708f71029222f40f18349069e1ca209fc01d1aa218a40ba81ab0ce22884356851b0c55008647c973710aa215c2c78020827b2064991940914e628e46eb8a711a3e29e46b585a516ee07a416c833102b604f2098c007021e00bc991810b10ee04c45c28a79197e00bc5c895d5264623e482482350ef656e426a87d7062e4ce410785c882632e6c0179323172221dc5388b6718f25b948248b82821f01e40178b93035e043a03cc007003a00bc61086b7186e2dfc5cc93232812116c5398a7914e228e46c68cbf1a3e0c9c6dc8079185e013c9cb8d231ae2246c0c38a2280f3001c5cc8b7f184215d48718533103201e45e38ae1051e26b203cc00715c201e483e897a814b001c5e38ae105be04c44d640a38422247201cc3211b8a05641a9402f805e0afc017803901460a0460980a5077621da052c007182e1ffc43f8a73016e23145de40a3982200be00e803910fe0d7c4588705014620643a18c4b14e629e45388a391aa236347578c79005e04fc3cb83091d3a5ba428d88970e360fdc4049473180a111c3ff8f4b02d2091c53a80a5174905a65b98fcf122a029c11d8b44827f001ca8280391eca08da051c13f01461cb41f1803900321fd43518b4500a603647cf876b29b616fa09fc503014704fc051803910fe0d7c43b8a731aa202dc1408bc3180e3d54612879523c25c0c301413f80720a047b28c248147001c01c8281185d026e3fa88e31f2901e61fd89188073001c00e8705003201e404d8039186e30643a18797106a312c5398a7914e228e46a880b71d5e31e474e889717921014051852d0a62)) (q (ReplayFast.packedGroup 6 0x24140f1821f1e9a0dd40e382e50511017e19d84590fae201415e929080830a0401fc007003a01e4017803f094207648d9810b10ee29cc5388d511a3e31e40208c21183a065c05b862910861e5c41a96e922ce53a444b860907ee306c2bc801d01220b4c14d8fc508aa4dc45d44041800e007403c803f094200bc0ec887714e2347c53c8cbf064e1adc6dc8eaf14e6042c8d980412c0e30bc48d88b925d219743e287c1131e278405283cb14460c846b88a0d00be35d2052c01d000e01e4017803f03b221dc53c8cbf14e2347c25086b71b720c9c8d980190b4a042c0209607123619743d680d1185e127445c943529d2091c11384330ad1010600e80070942076443b8a711a3e29e465f8a731472375c63c8d51236602dc314884329d2156c9b891bf211d00fe03c802f003200fc052811f00823034398819710ee29cc6a88843016e2f2435b8a3902d2375c5388c7914f232fc6b580ff015e040c5c081571766034c61541579bfa088423641038d6e07a48f540af8d6e1cc443b8a73147235440b48843032e1d1c52b89cd0e521c6c05b8c2b003a1adc398887714e628344a28bc914e231e453c8cbf147220642d280af1702034c5d98103085a117c1ba8e050a9a087c05987e91eea2052081c731020610fc1ba8e05043e02cc4828815082e08f424781568207277c35b881902ea01ecb9b87e91fc21c347a6849b09ba241440782c1014e287c28b86370e75034e220972702065cdc0694197803a1e8430f8e7a81ff0c845d98441063e1cc443b8a731472375c53c8cbf1ad61adc39487470e420c9452b848f02022e0461581e923d6123c398887714f232fc07f87fb09b63c2c6d682110fae0e447f080f481ff20640ba807b2e6e1fa47f0846d01ea46e2020c01d0e6221dc53986b7147235440b4802f1bae29c468f8a79197e282c03c80190b4a493c6dc891101fe210c2ad872900ba1e2432e8aa7128a25d44ef89ef117605fc02080af032e43f41118f0b093614420cbc01d0b3e183c28085f08083007400c80790e6221dc0178a731472375c35b8d5102d202dc9278a711a3e29e465f8db9122203fc421855b0cba2a9c45d842d0e52277c4ba8a0d063e0c9424781ed0082091c0e08f0b09aa135c72a9319035e0aec81792a08083007418f8019117610b40cb80410577105cae5823d8c661ebc2404041835e01020f6c01d0c1e0aea0cbc31f209e4a8207fc01d0e6221dc53c8cbf14e2347c53980b70d6e28e46a8816918f230140cb84570ab64dc42558ba481a70eac01d80ff01a6006a0cbc01d0e6221dc53980b717761adc51c8d5102d229c468f8a79197e35ac1908ba5032e101428d8d55082e182474d8578832f0c845d280b71776110418f8911249e1cc440c855b0e521d1c0ba8325132a5cdc24783051fc203d4b9383910b2a2dca08fc01d007e029439886b700f221dc5398a391aa205a40178dd714f628ac5388c791a3e29e465f8a0b103200642d28b9b171a493c6dc8911032e21ac08f8e310c422e14565889907ee053c0aa8225082e3fac5c1918f0ff61eb411e896b13aa43f412381ed0dce125446142718a2e194c1c6423d970621ac5b3877b04360de424d80b30b45089600e86210cae167c2f886970a02176c2c34197803a01e45c68b9b014a1cc4017887714e628e46eb8a711aa21adc01f8a0d063e047c7188621170a2b2c44c83f72306064620b83ef14d2117c45381618a2a0e3208fcb8d17361cc435b887714e628e46a8816914e2347c53c8cbf0ab62a445c28b93003a001c9278b8d0e62156c4b68aa71aaa2e0c30481610af2105c74d40a5807e00bc6118197014a00642d2802f00f22e4460194b7003a02dc5df881910ee29c468f8c79023e09c48df8ba8823f00746a8862915a21624421872114a621dc5388d1f0c8600746a8862915a216244218789141602dc3908a530e36254408f90fd12e61ca44a280af044a21dc5388c791a3e27244a5886b126210f41bc80b301dd047e00e887714e2347c32b80d10b42183cb7f87e70ab2434c08f40af90d63eb40c840a5805e01e45c88c03296e0074568881910ee29cc5388d51016e347c63c8589108618a45df87210e361ca452980a516ee02bc11e8a0d0d6a3bac48a84170c860a3c329865b071a3f1428782711df62ea2147c01d123658f43eb80a70a2e1e4c1c6829b114d08f65688321064a2ea424783ab088203fa057c01d1a3e195c3078643120d029600e887714e635442c4862910861c844c8891f14f235ac0f4906f0143176c026403f800e007440c8079005e00642d28b99184230dc39886b710ee29cc53c8a71147232fc68f8c791b720c9c052822710d600fc1e580a1047a2ec48c787ad046e105c1479319092a168c05780b3153a38141fb842d18ae0fc4053829b0a2e229c1c6428f803a1cc443b8a711a3e1adc53c8cbf1b720c9c63c886b231e1f0452787ad1386251c5398a391b1a4c743d3805908123eb41aa423d800e0eac6b987c91851028600e80070e6221dc5398a79197e29c468f83270d6e36e460580a1154e08f201fc007003a3084398887714e628e46c6822710d64c7453c8cbf14e2347c19386b71b7231e44db8c0b178e2a443d6807f12ae26341478bb12766018c8198d43043e00fa147c007003a3084398887714e2347c35b8a79197e36e41938c0b1522) (q (ReplayFast.packedGroup 6 0x11fe00e86dc867b007419e41bb803a06ea10bc01d042d11e600e875c88ef00746a24473803a2c02236c0071605116e00e89b288b300745654441803a56a2215c01d1cf5072e00e81ca885300746914005803a001201ec01d0079020600e8080802f007400b4419803a4dc220bc01d1475102600e8db8880f007473343fb800e4e5a1fcc01d12590fae00e8db68687001c1a143e7803a38521f2c01d20a50f6600383e687af001cb7843d3803a5b8a1e7c01d1aa90f2600e915e878b007424b43bb803a172a1dac01d22150ea600e8e46872f001c8474395800e389a1c8c00723650e0e00e963c86e3007497e4353800e539a1a8c01d1d910d3e0039296869b001ca1a434b800e0ea21a4c01d12350c5e00393b2860f00746844305803a519a172c007294d0b8e00393f885c3007449842df803a462a16cc01d22cd0b2600e929c858f001c90342c1803a497215fc01d231d0af600e8e9c8577007429341c5803a071215cc01d1afd0ade00e90ca855f00744fb4295803a2832147c01d154d09c60038ae0847b007445b4227803a22e2111c01d0bdd088600e85ec841700742f941ed803a22ea0e3c007059107060038bb0837b001c15741b7800e2e620c9c00717d905f60038c2e82f7001c6104161800e302a0a9c007186d05360038650823f00742f8410b800e10aa081c01d07ad03fe0038c1681a7007444a40b5803a225a057c01d113502ae0038b7e814b001c5e3405f804a00740038703067209b415785a500be0f2c0208657014a4dbc2d88a950fc61f9405540a5803a001c19c87030cae0f2c35b80a515122a0c71f8d1f1b720c9c055c8bb01561f145118a0306a2177a055c01d154e14f2052c01d000e0abc3d087a30672183c1e5870310320bec4218899007e02941a8853c814b00743c489570e52195c35b80a5144e291454a8db9064e22ec378957b0ff5029600e89d70d6e28e40529053141a12f4a198904814b282c6c68a39016a0d2c1a48cad24a10106020841708be19dc0b0405f800e007435b826d055e0bec38c8323016e0ff45228a951b720c9c54887c700fe1fec4a2898d00be225c1e795f315122a0c88289f7136a554c0a68fac80bf00741fe83230f4600fc42186211506125c6db89b5029a34ca01fc7a317e100e6003805f0072305c5c7802f181e00fc6098c4f14e602dc5de84471fe600e415f405f80722e3c017803f003200740038c0f1826076460c960500be30046918c17189e29c468f88b7030e194c608842d14e602dc5de8d511d3a29e465f80790612146c9068e8f05c233b203cc62b060e0f2428b850f05360ada02fc007003a348c60b8c4f14e2347c45b818714e6354474e8a79197e3abc5668e67108611947478729246a0b844ef837080b3001c60b8f55180100fe1408039182200bc01c8c0f164a001c00e8059007e00e460b8c19005e303c5c78acd003221dc5398a7914e236046a88d8d016e32fc68f8c790a362ef47bd8bd100be198401d8ba72d16118c82987fb0f8e25ac03c85a1141a1ff4747861510f23b6405580b106ae1c2c98581bc80f3157c11688b506e900ee08e87f92e6e02b401d405f803a23e408e887714e2347c48d88bb0fae10b402f831306324cfc28f405f91f2082a01dc11d0ff21d8c010803b0469016601f8039005e303c5c78019164a001c3158c1710ee29cc05b8bbd1822105c020804b02f9010611e841726720f641f782952a3a01ac28b863702f900fe01c8c01005e303c5928007003a00e460b8c19103200bc6078b8f159a21dc5398a7114f6354468f8a2b1086399c01f80d10cae183c7aa87870fca1e94297817b0d2d00fe003801d0072306460b802f181e21dc5388d1f1cce2e3c53980b7177a31e400c8acd182208f420b80412672315c5d3968b007e118c8c786b50d7a1afc3fd8829014e09c41474041847a105c77d403f800e00e460b887714e635440178c0f171e00642d28ba72d1600fc2018f71057247d201fc01d000e305c43b8a73141a29c468f8e6708c631e48c787ad21fa1f144ac87fb12d6250c6a8884314f628ac53c8cbf1b1a3a3c30f8ed90a5e00fc0f78fad1b8900feb7090168073001c0178079007e0d7c01c8c211806183c41a8281183900e60038041014a01e4605802f007e21fc00c8007003a16941af82370e6221dc5398a39185e1e6c6eb89b71b1a1adc057805900722f1c1918a0d20a6000c29c4039800e00741af861100b21cc443b8a7314721e6c53d8a2b14f232fc5058d8d0d6e017c5d883211d7e00e4506905303c61684482882913da0e540698a9d029e05540c98d9d0d2d034e00e861100b2054c0a686970afa064a057c007003a1cc443b8a73147230bc3cd8dd714f232fc75786b706be169411b80af064628342d080ff0b021e64a3f80d281ff0074398887714e60c8c82986b7141a28e43cd89b70e5214e44eb81e311861b9a057c007003a2f1c51c879b0d6e1cc41af805f17620c8475f8a0d0b4202bc2c0879901a73f3c2598c87105d02be19086b70e521d1c482898d03c618ea02fcef70e62017c23c87c91ae50296398802f00f2010443b8a731472375c01f887f06be00642d281b7014a0b6460340a5803a21fc1af873110ee29cc6a8851b0d6e28e40b480b714e231e453c8cbf0c1e065cb74956911321ca43a383f7131a017c1638bad10d6) (ReplayFast.packedGroup 6 0x1b146a1823d03cf0e0c21687d7146603c4103869f1fa6547420783ee817b44fc05e813883431eac23340bd807602f40d081e70992131c99c83c30446038c0d681eb0b7e07c46118bdd0c121e5439e842a84471d943e6877512060f7a0f5c3c301c606b42df81f10e5e182431b8795085a034c2158a83082a19ca0f3c03b0eca04ca0d1c6370c6601aa099c1a31ec659aa044c7650d8a1eac3d489030d8e1324a8e8775026602220d0c1e303422f020f1c0b714e621dc33985db17ba2f4c0ddc18f173d06863b286c50f561ea437e89030d8e13240ee877501ba15cc895828482470e7453940bd807646fc091811d0179048e19183fd140203f449186091fd203241e2411d977e1cf45da40bd90ee29cc05b857280770a0408e800300721c0c03d8039047e048c05e803a8247108419f411d8072000c111823e821f20fc355403b8e3200ec01240bd807206f413680b7134e01ec3af823305ce40cc03180eb0422173448e933f2a1e37cca8c403b8fda23e418d875f1f2a21740f38a1e800700e4012801900f600e4381826d047e06f417d800308ba00ec166834b05960cc405e83cb08be043c19f81e92be60fdc7a5884105ce0c8410b811d080a034c5448a8b150638d44ce8e431d5e347c4e886e521360d5c15f88670bea254c390852505bd04761e583310c2a185c3a3871b0e522634144811d122a029c11d94d8823b0c840f486e507ce290448282131271043e1658366817b0b34381826d037a1c641c395650ac62a0c8bb82e68077000c00c807b007209b411f88f9017a043c38c811d00760b2c0d286cb0fda048a01dc23f021e1c640de824f00761adc1738321039e068406982c915122a0c2d0859f1c6a390c71f8d1f0dca0afc20485aa83431c6430481a0821f06f417d83fd021e57cc12781e9034a0cfa0d0c8f9075e2b5c99c820e821f1adc19180b707fa36ec5228a952be62a245418409064e07ac0f18e35055e26d418393290341000e00c807b007209b411f81bd05f61e543cb82cd11f202f400182cb034a1b2c3f6833f021e1c64091d1e1050603c4519933f19b202ec97b847b0d59043e0f480b7050a00c44be8a950c2e126411382b9007e198485d87fa8007006403d8039037a08fc3cb82cd017a1e843d1879504da169412786b7024606ec01d82e70642073c0878a89150626747218e3f055e347c20485a10b3e0afc00183f4821f23e40de883707ee083c0878ad70a3e08d418c899a837709b40de82fb0e320e24191828515122a0c0f182af136a06862cf84aa824708fc12781bd0f2e0b343d087a305f6224c30b803f02461c6401d82e71066043c19f41238d6e02dc5228a9508120c9c46487fb023f198424c40bd91f218ac33280410d5a180493685cc800b1e5cb748a891c6a1b9454189d115163abc30782c11c26384416d800480f7094c1f18039004a00e411f826d00be094c16683250672093c15281bd047e0b343cb835f2dd22a2430288b100660b9c19082a100f6091c777968f04761f7438c83f70c06547405e407badd22a2c75787971c22384c16d8583151a28ac54189d11512390c71a860f0606263c4ca8971138e29444af8c3f0fd60dd403d9275037610fc08f869702460682192c33906be06f430787972dd22a2471a8a8b1d5e2a0c4e886b728fe35ec76b8d6d1c7e154415080058b0613ec2588004860f0c8c1648905102e262418342538502017a111c223049d028e381826d037a003c125823305cd017e02f83e3007208fc02f834b04da0c9401281bd0e060b343cb833f03d257cc20284030672028c38c82fb04a62a245458a831c6a3abc68f909b237e0b9c259828f0bea1c8425b82a084a71b2c7aa825305360ec428b951e864b08fc19c834b01461c64166802514ea0b9c1908247037a1e5c3818339054207cc1298a8915162a0c72186051d5e347c15f8e131c2212cc3ef88f30395094e76c8f550c1215e20f9c2311006110c14d9160814706f416687972aca02dc7778a89134e297454a833f1c6a028c2b18af51c260a82051c703037a12443cb82e715224354195405f8072006411f805f0446093c381825301461c64012872d0d961fb452180411a8e10845a2845f05060cfc18d86db2e3e07cc9c040a3807209b411f81bd016e269c6dd8a89133a339c58381dd067e08cc17380a300c5094e11f81bd0842094c19f42238e660a820c7c0b7134e0b74383806282ff06f405b8a950932003c216810105cd017e01c80250072006411f805f049e1c0c19c826d037a12ec020860f0cae063c7aa936f15122a0c54a86051c6a0a8412787ed103206f417d81ed02fe219c372832503d2052419f8fb3143e3be20bfc9d1120e05fc11143259c6a485c37286e30e52078c2588905064a0aba0c7c339037a183c3f686cb047e1e5412980ad23c203c43c5833f09fe07a405d83f707d620dc4358a8313a2088205dc6cb1fd6063c395852b0e4e4e0422f80ba897700e400c823f00be093c381826d037a1c6405b89a704961d7c1198f7d05ce0844031425386361d7c129401d803a174a154c01d05510b5600e82d48563007415841cf803a073a259c01d191d01b600e806c8957007429c432f803a0cba1b9c01d06e5060600e818084d300741344007800e249a24ec01d0a35125e00e88a2892b001c2f1448f800e192a240c00729d1))))) (q (q (q (ReplayFast.packedGroup 6 0x48c42c7823909c2215407a87cd01aa044a00ac03b002a0104018809f0ce202343ab86c3035203ec10e85d127ae01547d181c902224b44750816f021e1ab204fc03b0eae09dc3619717003659fc2fe8b451f3e29b401d87570d86027c3df84cb20ad027e01d875710b214144f440318eae1b0ca6c80310ce217340c592bb2b621d5c361908d046a2122018ce290eae09dc2fe971729b21b0c05f80c326da16fc2e6869905890086a0d823c802b0104010824f04da0474018803b01ba09d42cc857b013e0a5401286b50f5600542498445031d027e4d3857b237e027c173833f192a10b4012818f0d8a1eac00a849281bb00ec020811d004205fc01287ab2e6e0674056936d26ea144c06e419d8d8a5cdc5194021823a00c40208021088a05fc0c7c671035623e407d93f50d5a06742c88165091d05fe33881ab11f224fc35694ff2e35008608e8041007605fc1ad82070242008411b417f823a010401d88f90366124c1898f8910620fdc6da898b0e5a18241e7402191f21b143d5820f004207c4b9b80150d52214c66c411d823a1c64136817f0062010401d81ab11f206f405b89a70646093c3818671031e4fd407d82530d5a164418d8865091d063e33881ab11f2093c381808d0ff224fc35682e70c824bdc81c831903ce0cfa095c0b714e606ec43b411d82fe023c020803b11f204746118b9b17ba17645f783af0ce203ec3fc88e9025649ac2e88bb300ca139c6e387750d3e24cc5c0411d82fe010408e8b852b4e2e440d588f900762e1c39e887714e219c43fc8c79127e1ab45c98b830c821b14b72877516cd04760bf8041006200ec08e81d1031e07aa0e8c1ab11f2023404785a503a205ec338893f0d5a190497b87cd0632079c0ef83f7046e349436285d11692139cb0c869e83cf1f343b287750d8a15920efcfa303be02aa0e8c0b714e621dc39683fd064606ac47c86710d5a18241e280c9044504762fc80a5177e06ac47c811d10ee19c453986ad1aa2182497b81d1106d05fe0bf87190076010413681bd016e269c191824f0e06094c3b281e684a70cfc7d190391afa0b9a0f8c6410f9a4bdc47c86c52e6e0f342c795670035079e010802482ff010401d817f03ce054a0efc32304e235f40e096e5134e36344db83e51dc20d5471681df024e0bcc71e41e782f60d6c39e887714e231e405281e70eca3e8c05596e51afa07020bfc17f0c12010401d81f117362e445c28b870e7a10ac43b879514e22e4c63c88f92e6e17646748b8916ce4bdcb7283cd17061a6482f41f182fe18240f88c2317922f741fe873d079d07c60bf81f1008108d63208cda83e3182401d81f106460ff41e283cf01921cb411183e115de06ee39e81ba844723e432092f70b821f3418c885f0bca1a64b4e41f18c122efc5da85f90e7a4bdc1e781d186320fdc47c81b323825d442448b6b075a10b495081d083cf008411b418f816e29cc43b83e10e7a2f5405b8a7310ee1cf439f818f0a9d05fe0188041007623e40bf8b87299216f412b8981099214640f38b9282ff00c4020803b02fe0d6c0f882078bb2064a0f8c8f90b7a095c4c084c90a32079c11b417f808200c401d817f0bf202dc53988770e5a0084828417f91f200ec2de82571302132400d851902fd079e00d86c50f5656020bfc8f9025606cc47491450d662d94145883b0e5a1e3c0918876813f23e413993390edd00c6020803100761b0c3ab8045a83201141a040318062010433288f903664fd435685910b1e26ac99c845f157d00c604f835d013e01040bf8719004a00ec3d586c504da23e40de80b7152a00c411387d719d21e343c58aab296a1c02018c8f9086600c4173833f0eca0c6c1d585e10041068605b8a95134e0c8c21982dd057e37f420b417f82fe027c2db417f8082027c01d81e7036e2e445c28b870e7a21dc5398a711aa231e40f88b672dca2e0c0bf87ab0d8a23e40d088710c1226ac861957f06320d641fb83db0fe2216a0f8c76502fd079e04f81e703d70c740c941e7807605fc396887714e602dc2fc41a18eca1eac36286650cce17fc30094b50e022aac3c687f310760f720bfc7ab0d8a58a43d4409f813e010209ac73f0e7a2db2099c62b2289029e99c806b051a1152010c7ab00410106053803b008204cc0bf802482670c6c09a8024814f0a8c053824b007604cc020417f849a2aac81141338eae15cca208132814f0a8c01d80410eae1b0c04a80a70ee904d63ab86c30fda0682053c27d078606b4071804502250106020814700820a8a044c33b1ba60092020c0a7007609b4044824b0e061c641278339004a0cfc01d82a10e8209b417d81bd0dae206436280411d7a195c30782e7064204d454b8a951536390c71f8d5114164dbc5158c9510861e1c12d843b08721e94433852f1a2226a209ac7ab0d8a08f40f381ec81131c0c09a8089004904d619c8719004a1d9436287ab0f52240c36384c902fe1dd432986570c6e04d205ec63700d5029e05e824b014e2e6c5c68b8503d62e4a053c255017a092c053834d02c208dc0f5c1eb0081029e2b986070076206436287ab00823af412081eb180619cc5d28b73260e21dc19081e514f229c4a848d6b197e347c63c843908760f4c1bc89410f5a09644a781dd01de010c34f80a683d700ec0f58a971b0221dc2ed85570e7e2f4a0f5c6570f56) (ReplayFast.packedGroup 6 0x10f205fc039017e010c5c8803110fe2e6c5c986c5002a1524875834910ee29e47578ab1170a243c2148435086e035434389350a9a49d43ca940d0a2e552a05fc043006203bc07c8a7314f229c46a88d8d016e3abc6b58cbf1a3e31e415e8d01177e2dac39b80bf093a0c24390810925422e745e0821b2a1239cc70b8bc903063dec10b87fa82131cdc184872113921a1c00a836b0212044639b87d908520d24330843d05f20864155891309e21c4a05fc0f914e602dc5df873716d629c468f8a79197e00e4343801506be2f243ec84290692061c05f92a1173a086c10b810f87a624d205fc665017d03e65888c4f16ed02fe1af81230d8a21c405f90c281df010c018824701de03e408792a1002a1cdc627830908ae29cc53c8a711aa2363405b8eaf1a3e0af46808b9d02162f247398a0682171cdc3ec9281021503e6021803101f2043e5df80b714e6031443b41099792354c50340f9989e29cc05b8247002a179c50340ef848e010c018868706be03bc07c8c23175206845df40f9a5420d7c00a8737189e115c5398a7914e235446c680b71d5e347c63c82bd1a022e745e49281077610643ec89350586042a077c0310187199482f40bf8a2e17fc1c689ab0c62398cab58aba8163260c333801a814301943db817080bb0f0c0d9814b0f6e44544d5840f02e5010e00a8b9500ba02fc01880431862013647284471f31010e00a8c1d172a01741cd8e5d14e231e468f8a79197e35ac5398a0b1b1a02fc5bd873f00722b640188c25237e2eb4120832104360794a8483f908c6106470b83d30f5a1f1c3fd8941129e2484390825f04b2013427981dd25c21c4c021854301de219c45a813301620aea02ec03100ba45ac004405d806200540d9805d12ca30c202ec015006200e48b583c303662e5460e805d11d231bc095806900ca0c5443b8bc32672120c538842d1a3e0ed488a83d080bb00542a140518cca06cc31588e913061aac2ff86ef0ac2006a018c13900a200540188475014222c41af887f01862b246018c070cd22e945b993071cba0c240f283212a121a945398a7914e2115c1f28eaf1ad632fc63c874700ba0de44e689e103061b8421f871300fa3da448984dd01bb13c441640c380a200c4050887f06be11d401c860f018603745bb87510d4a10ac5df8795183603ce3628109088e5c0c468924d1009037600a8051006211d472e8a7118f229e46b58a731b1a028443f835f0c1e030c26883cf07fa1014215879f061222c42ed8b9f064233fc3a38729139a24840268b6d0436542448980f306f1030e00a91f0814311d400a824b094202845c68ac92026300c6038669174a2dcc98383491cba10a419081e5030e29e4538843908ae32fc68f871307a623f41848934814311d400a80a121d615245c88b950692508c2148a79018629c2050c475014203745d48b7706422c443a8821708ae29c40f28d1f051e0b647e2879d0c3e10aa06ec475002a134472e87d9085229e4538834901873abc65f8d1f0cb619743ec85db0d1e0be433f87c71446086c4ef8506814311d400a8c1d175a2dec72e873f0642086ca848a7914e2079421d84391ad632fc68f83d30f8e250449080a104bd00c60288015006221fc8df80c3177619a43528b7281870144018801510fe0d7c307839b018502fe60e8bc316f61cfc35240518272014443f80bf001200e400a80dd01f2300c6038669174a0c8422b835f06122b246278a731aa20af402e89db0e5236344fe86d701c609e42ec8613055203341bd40e3a80e4514304842b0f2a038c60240f981ba014405f835f0c1e21fc0048039002a175c2ed827918de2e7c43b842b14e61e546c6860701c71bac55080c9053a1a7a06ec05110fe02fc004801501ba300c5dd83d5180d0376004835f0c1e21fc00a80c38bb631bc5718bb480a302fc0048247002a128402883fb02c205ec0be87370852037443b4051817e1284004805101c62e32028c0bf018600540e384a100120f0c12380f91592404c6018c070cd22e942148877064210e42168a7314f229c422b8d511d5e347c15e810b0a420144426410b8e4225fc158882c81f302fc250800901c7091c00a85db18de2f4c5eb88770fb210a406eca7914e20d247578d1f0d1e19fa061c0150942002406a80c3062e05ec214817c81ab002400a8b9117062e545c284330851030e00a84a10186404c5dd82dd1749030e00485db03c62ed205fc031014711349e181008077176c0b040318062181c00a80fd05463144491813b222a2082018c015003312841c885db07ad005600a80090076028c0b388f9072600c40d9801927d20ebc7d18119097e038cb8b801b00d6163c18c83cd0d66489cba840a3850202fc00a803b00120dac1c080a3237e1c6205fc03b002a0024119839b110900ee01d80150e22002204fc4010c2e55fa01dc01507260cb401d824f0e0609b400a8009013e0ce40de836b237e1c640e1902b016e091c21a8437152a0e7c20387c5135d027e82f88a701fa46fc0bb8718807700ec15140419aa238c4548855a80770054004839301fa417c8df836d18a215bca78904d218604ec01d88a70efa006c24a831b05c63a9a01dc009158605dc1cd8b84802b0a0400a403191f206cc1d693e90062023c22580f90bc2121c089831902da108c08540318eae1b0cb8b801b0e4a)) (q (ReplayFast.packedGroup 6 0x142007c75b10fa53649a8800f018a117c13c80d50e9e03745418d1f01c64f8c06087d7291a350411e40e38eb64f5c10e40dda35e0fdc5ea8f4b03e6087206ac6130b3221dc9068a7314e227f46a88d1f18f209fc07780d4818b0c840628bb50c26033c3a780dc801f0b7400787d70ca621ea06ec877061248341e78a7107fa100c68f8c7915721c8406ac4b308321fea062cac1176e2f2c4878e78806f00c4016802f002a0b2c4748293054e0b4c062801f119600dc5ce92a1157221dc22b8a7100a2347c63c82be818b0c2c1e1875b046245d205fc031017200b401780150bba0d0427184e5291a0a4c06088cb10ee02fc5cd8b67170611e4a038b84817f0054018802d005e17742718341291a139414980c1119621dc53980bf016e16a45e440bf802a00c4016802f0bba138c1a0948d09ca0a4c0608037036602fc2d485f881830f0c3ad830f03ed02fe332862b0b7a0fcc355408d802a02e45d68c31017e00b40178031018a58342a1801f83660b2c47481211f46117c1498065051a02341f8801f0286030466440c5806200545d68b95005a00bc1e1887d0a8606cc474809905261bbc5e140bf802a2e5401680310d0e06842d48bc2817300b4017803101531a9c82440a79bfa45a2026c6c322ee0294a03951f09d245142fb8b22806304e4016804d001200bc018887f002a0d7c15180531016232c2ab86a50ae646f459184c704ae3d8c29d8494809b00b40198031809a092c0188009073653e2018c031227d00e65508517164500c6026824b002a128401888cb10ed00c6016802f002a29cc5388d511b1a347c63c80a90056232c01882bd00724a0420c83f9014e2eec5b9805101c62f840778311056208f49a486530f2a0f0460240a9a37e15ca026c02d009a0e3c004404d809a44fa053c2bd10860b643fd90ab0e410136016802f0d4e1d6c36180150942013443b8f6109c610943a78b9f0132547c2b94099864202dc21982b6809b00b40178a73016e0132028d20d061229aa026c75b0d8615cc7408f6080732e945428b9e80630054212402d806201440268051002a00b40be81b700720e6c07c8a7118f229e465f80ab02f61cdc1fd81530692194c8df81c104363db470b4051802a00b401c803104860b9201cc03100a201340168153002a00e4028817d02f600c48b58009085210b41ad820700fb048403c4039805a06dc01884ad0071014601680a5006206cc00a802d02fa05ec8b580090382313c5388d1f20f225940a9402d80a200c45c9802d001208bc8244051805a0024242803080870ad40e5882c805b010c0188687002a02fc0288ab110fe15245c88b9b10ee43ac2148a7314f229c41a48d5114163abc65f8d1f030e00b4184920d00fa2e0c2318f4d0ff61f1c48289eb0132029c3908e4b0c2e1af41e78501029e082a053c87714e2347c23187c513e2263c3fd89eb0f8e29e465f8f4d120a0c247578a731416042c0e58617105a0f3c2c2814f045a082c006850081331e7c41382b3016901f65c98c7f007100b60288b91008600c443f8b9b002a152487580bf08520d240c3887714e2347c53c8cbf085a2e4c01c8687005a2d9c03e8b8308c6086c087407d8676029c4d5862d2c4e02e2016cb9300ba00e2015c02b005a371455a40518062010c028807d02122ea405f804d1846031419088770612483422b8a7314e2354468f8c79057a4a0420c8fc480fb00c405f804d00a204241e580430d0e1cdc627830914e629e45388d511d5e35ac65f8c79057a127404c80a917025a4c5728bb304361c841908375139227740c1843f0dc201f47b489130e26037428340a9989e29cc6a8849d057a29c468f8d8d0e6e0c243ec920d047a1984054832108c633fc53540a9989e29c468f8a79197e35ac7578ab516d21c844e481108133313c5398d51093a0af45388c791b1a1cdc184804d0072005404c8de30242169412386d7036601e44b2842d15ca2ecc3a38789064225bc4a383750152087c0f78dc48133091c6278a731aa2127415e8a711a3e29e4757873706120f2c34387d90852483411e86530cc2026455a8bab144611cc17c82ab03661e542bb85d90d560f4497b82788133313c5398d51057a29c468f8a791d5e3634089407983660f0cacb88e880a3042405f8039008600c4343801506be19940288ad11752308c19080d501f22ddc5398a710ea2079410b8d511b1a347c63c83f90832105c2168c1b0d8a01e45f283c901de3f1418882b10a9a4d243ca940d0a1e145ca8e933907da02641f740d580a202fc01c803100ba306a028c0310cca02fc1af8109079600e40218737189e29e45388cbf18f2014406a8b8117665a4c10d83212a1203ac0c186e11ed503566278a711a3e29e465f873707961a1c3ec8429069210b406a811b0239035621487370fb20d240c38c4f14e6354415e8a711a3e29e465f8eaf1b1a0f241a880d5064210e467f89350216086c1e9411d830e47f45d083d3087224d208dc66500f218ac47488ab228a07ec35a937a80a3010c01880bf021200e4028805d2d7501466278a731aa229c468f8a791d5e36340284113864233fc08540d5956a03bc06a4051848e0af439b83c300ba01445d58ad517ce0fe41e4810a821346fc05f40a78cca180409b85790492199c05340ef857a0f241a8872081ab061c4e48a1d0236) (ReplayFast.packedGroup 6 0x3c19c800b001e09b411f8015059a0d7c0de824f26c207a419f800301460022005c00f049e00541a58015001e0b3438187d90672000c004826d037a00b438c80b7009e297454a82a1047a089c39c82608007003c001800b0b3a003c012800f028e000c005807b003e01c488a963f2379007e007833900f6002c001835f037a183c1368719005e032401983450d8621c41af85c10b7e014c264880b089e4b4c24a8f811f4606b4b25400d86be003c0de83390c1e113405193c5209e40dc17781d329fa201c8d08653003e1e4a005c003001a003c005400d801e003413a800f11d9007e27f87950fdd0036006801f001e00940018aa1098e3d8c88a80f2803f003c0de801500060d7c19c860f04da1c6401780c9050a077405b8a5d134e003412782cd05421ce40128dd3003e0b9c2e085bf0042132424a833f1f46564410d80eb010900861a28dd30d8a0f0c2e0829f01ee132440281d71f022d243c9401f8d8a113486184c70d3e43642e186ff0f2a445412e8e1102d60eac260400d80f6003c001800b9ce60092001c00f009a012c0218003007200ac00a82cd04da002c00f8275004a06f438182a1067e1d4c309802107961b0c36b82fb01520b9c1908217019e003432f86610ff603bc3908a8b1d5e40f2010c79d0afe0dc2006c6130b321c14010823d0f3a1e7c54b8a950e8e1e241578a0b092e255c0e2822123f2127c0ba82d712c1002e0078703002a00ac01c80030086012c026833f07961b0c36b8705059a09b417d81bd15ea1f843ef801f04ea166405482e70642002c45a8661062201fc0778a891c860abc1ba821312c2003441c400b8642033c30985990fbe1f843eb8497134e2a5415f831100fe254c0778a8915060abc4e881c5044204a424f800b12c1013600780390096000c01580250eb607cc234821c8097000c01c8015001e1c0c13683870e3206f405b89a70eb61b0c35382e705ba2d640314043801e0094001803900561a1c00a800f0e0609b40de804b070e1c6435381a105cd000e00a83e3000500e6007804d04ea0054166824f069600ac136803900860cfc26882a100ba14f40de86130b321c0c3ec82fb0642086c10b80cf08ee0ea435e86bf0876017c32f87fb07ea03bc0668a8913fe38fc2dc84eb0e25017e0de86130e061f6417d823d07b2008454b84030f3a38fc38d84d90f89017600780250097017402f804b0c99017e02e840d0141017633289ab0492221a021c2470072003c0268275002a0b34127834b005609b48b5857b05ce0a84021805d0049010e39c81bd019e1c0c3ec82fb0b32184c02f865f0cc2010c54b8a95133a390c71f82af1aa20f947a683c9259e1914391931a80871ce43ec84b300fe1f1c3fd899501de2a2454589ff1c7e3abc1168043019a13d42dc405f837a184c2cc80cf0e061f6417d823d07b2008454b8a9508061e744ce82af0e521c8c98d837a8073003c3818015059a093c3ec80390055013600a800f059a093c02f833f00560d2c02681210e061f64136857b237e23a4173821b075210b4050802480bf00ac026800f002a0d2c38182cd049e1f64136845305ce0c8422982e7024206cc1e188e900f20c5410086ef085a117c99f822707522a5c1088e4304f60ddc083926b0ba2396c26f80d8809b003c00a8703059a093c3ec803984da06f41c3871905ba45ac173402b801e0ce40158275001e23aa018c0bb05360a5a015c015001e017c0158031070e0ce40e380890072005416682a1067e1d4c2c181bd009a0dc43ca802523c2461c0cc8aa0809b18248a28257119d00e600780150e06022417382cd0542160c13682fb037a1f5c57a8039230e2a84307865709c61c9c5aa850d04d24f640cf82e88063003c02f802b04da1a9c173875b0e0606f47b0809909c61c645508024805b003c044402b802a003c0158387059a093c268833f0e061f6402f86d7067209b417d81bd0af646fc173821b042e0ea421d804d04ea033c2ea821b0fb200b454b8a951c7e354410a8e4b057a0f2435e846f006100b63ec8407005a1f1c07789df151238fc283404d802a003c12e973b004900c630d87d900621e742c0837080631f6438d87210e5200b44eb8a971c7e0b547a688da805f0c8c1fe83c4805b0a3c25984070ff500ae0078703002a0b3412787d904da06f40158719016e0b7454a8381047900ae007826d0af606f400a82cd0672093c02f82a1004a091c38187d905f631fc173802b049e0b3415087390672160c17d81bd152e2a5454c8e431aa23abc0538843057a1294232897e80571ce42c187d9051e12cc203823d044e1f14344867f06e229743ce879f1aa2210c38d400f805a003c4048030801f003c0db802f001200ac1cd402f801e07ac00a800f02fa01bc0558b1114e2054c05c81c105ca00b40178031003e0132037c015001e05f40168031005e0d6c3a7887714e2054c35381c10eb60b2c8bb80a500de08da028c437023d00de143803c801f0054018802d001e0024015839b173646fc05488dd170900ae8b58030801f0234016802f006202fc0078ab117362e1c3a78877121e2e1401594c8801f00b4018802f017e023405c800f17ba1d3c43b8a73016e2f24660802b8596007c22f807c801f00540168031005e00dc00788cb10ee29cc5388d511b1a347c63c82bd093a00ac9a884b30832))) (q (q (ReplayFast.packedGroup 6 0x482c06f94ae8043133c0014015800615cc9959375040a10742b6400f8c4a100441b400b801e00bc005817b014a054c07f80210326070435b87310d0e0ca443b8a7314e20a542cc801c801f00bc0078687002a303c60c8bbd159a2e9c09e8a7314e2347c63c8041003b10cc1948d1f18f200747434015801e1a1c017800b002a308c5f78ae517922ecc35b873100720ca443b81af0f2e29cc61882950b32013200ac00b002a0f8200ec0170572010a00ac00f0d0e00bc00586b70e62124443b8a7314f229c451c8cbf1a3e31e46eb89110812013c0ad8053002a00742198396802b1a1c398887714e628e46eb924f02b6005402681ae80a72e848ee8329057e105a027c00b0bf10136001866511f206cc1dc820d0d59010e15f8934805f00bc007800301fe05ec398887714e2347c0a9804b07f6346c1138211085a54a2017c003001e1a1ca5b802f181e30645de8acd10ee29e45388cbf1a3e3efc0258c132c0a243c214823d085a10dc02195288097000c1d18086808724d410883d2805f002c1f080030746003c343800b0e6221dc5398a391bae00bc5f78bc900721e5c0438c3080731adc398887714e628e46ec842b0c260052017c73110ee29cc51c8dd7001e00bc0ad80c2805f000c1d1808709010056398887714e628e435b8d5102d229c421580b52632100438484b50e3616b4197400f8546002e007800b02f602940a980ab002a070418b8d5c805723e4001932b0ff200aca7884490cda2604a428c890c7a07e4a14402b8006212c1d1932b2a5253bc034911119120bdc99f400b801e4c8c43b8a7314f229c451c8d6b197e31e46eb802f0016308c5d98bc918322e043bb803906521adc10d8a93192a055c1bc8e4b052a10c42ae849b016625043e381e11029002e017800f264621dc5398a391bae29c463c8d1f00160cc4015890f00a201045d483bf065231ac32f8017030900be00a800f8016003c0bd815301fe1adc39880a504e21a1c43b8a7314f229c465f8d1f18f23efc204802f03820ca47438063057e0a5410f842e805f000c199932b00861d840179429003e08da021c00303fe07d497b8144801f52dc005887714e628e40078c23183200e401b8c30807320d43cb860903a900de3ac8002801f21dc5398a391bae29c463c8d1f006e002c015800f00720106028815b174e2abc219847e807345dc5d440378016003c017c003074a1fe4199876102be4cfc00d863d018e17242c584df162a06e2015c0030eb21202007c331001700240058021001e50249918a7314f229c453d8d81147235445058cbf1a3e28ac6eb8037005e12045df8b9d17922dac5dd8bbd10323dec9278a93051e344c3078657144205540a7802a806f4c8ca048a731472375c5388c7914f232fc6a880370072308c5d98c0d15e62e043bb86b70652065c7188a931c963254390855d125500e6991940914e628e46eb8a7118f2347c53c8cbf0072303c5ba96e5174d00e66a895c70072300c5d483bf032e38c45488329002e196c53540399aa2571c0208b732dca2e9201bc003264650245398a391bae29c468f8a79197e12045df8b9d17922dac5dd8bbd1782086c549828f080e346c51087d70292188450f83cf06b20fdc905941e804305ec052815301fe05840e083170e6221dc5398a711a3e31e41138a9108fd003e0058021001e52dc017c87714e2347c0178c19180209945d3402f90ee29cc51c8dd714e2347c250815b1806195c1df400fa96e002c43b8a7314f229c465f802f1472375c7758c111a3e003a017c003076e128443b8a731472375c5388c791a3e26dc6a8802f181e30045d38fbf080e2a441948063206610cc3fd821f20ce254c4c38036805f000c43b8a7118f2347c5398d510b4a571c01783f708020654438831f0072300c1df8ba9032e2a4432d80171f8900e643b8a731aa2571c5388c791a3e29e465f80410ab60afc5d2402f90ee29cc6a895c714e231e468f8a79197e26dc1e780b50a6a1e5c0178e3100821d1c1df8ba914ae196c19480170fce31aa017cba5117a0544716402d8006039492986370c661bd2010c00909022efc55c8b9d17922eec5de88190d6e1cc443b819714e629e45388a7b1b0228e46a88a0b197e347c515816908120a3c51081490c420f3c22c83f702aa053c50f80210cae00ae112845a8043000c1db819510e2482c28b96190ad9002e005817b01fe05843988015046e000c1d2887714e2347c0a9833302be3f743b0801f01a2350c3eb83fb085a287c2618100803f18cc45382488017002c00ac00305ea2bea006c003066646247d480df291d002e00194b710ee29cc51c8dd714e2347c53c8cbf1aa20e94199800d0ae6002c1fb946b06c600540d78eeb001e016200ac00303ea0bfa006c00d000628e46eb833302be1d8431988a704923bac608800f9aa228e460d8c2b180a05a4020400d80060ccc0af87610c66229c1248bc0801721dc1e78a7314f229c43078617197e347c6018ac9181a04fc6004009868e000e00580030012003c00f80150016000c004800f22d6003200fcd530049002e005801f000600cc004401f801600540018009001e0e3c006d1bf070d002e00f80030012002c1af8393001e008413a85990146018400680248043000c004801f0016003c01286c51ba6460486184c70146005412e9056803f) (ReplayFast.packedGroup 6 0x9c400580ff10ee29cc53889b71a3e31e486a802b03820c5c1948e8718d6018c81982bf05721f5c3d6807f0f8e255c4bb898d007a0dcc2f58905037e040a01ec329007a06fc14382ad00ae574202ec003066601742b1823a8057002c0008385046d005e000800b0056005c11b402b800207ac00080ff02a60294005835b0e9221dc53880710056028411b402b9a3e350c0b0802b22ee0702038c003085a0c5c236927f2a5201c469f40618eae000c3618da104f90006044807b001600047b285b68003002c000807700f6022c5398d51010e1e540698061011d022e00186c310ee1cb446580559ec2080c02a40478006445420f8046810f000c03d80770002002c34e88cb10ee022c04780870bf2000c000800b0d3a232c43b8a730c2627f42cc827f14e231e468f80a9121e33ea047c00100160224046c0031b421772045c079011301ec15140858952000a03dc021000100be001911501ce170c2638a62803b000c04c801d00f63ebc017407b8006316458580bd0b85007600186c30dfa1b1c9e481fd01be007203bc001001601dc7d1807b008a1f3203dc003001600043ab80852c3a01ec151808580160004040c0950eae021403580771f46011203dc9a5011e000c03b87570d86368420d407780061a741018077250a1f32022c0290005007631b85be802f1d5c042824d169a1832000c001002e007403d835f07c6011203dc281002d01160d796ad0855007600b800b101200741f1801706be00040d78683085500760058017003a140c1af8001035e10ac30796311809007600180490135005e00081af002e0f8c2158877008a0074030c613010d007600b8001008a0f8c43b8a731aa229c403d8bc10d0e30ac00e807917550116000801707c606bc044842a802f00040468bc10016005c00180810a063e8c1dc808b008a0a8c3098d7d00c22fba022c60906a60114332928a811b005c15180030636002c3af83b718d2000c9a782a311f206cc2c896150d65005e0468503103200040d7800b0e0a21dc5398a711aa2347c63c8bc1016a0fdc0538017185502260448002811b002c04680030ebe01241db8c4324a60bb40728545059e0a7c92d8f9d0c9d029e33a8002811b02345448d8110ee00b4281408d8006000422c80898c12494a00bc0171755021e560808c80df347406b405d80061b2c1d18851255a34fc1c5805d01e90006001800b0002021c208405d90022d12000c00b010e0f8c43b8a731aa228e4123856300ba02ac0008f65054500061f1887714e231e468f80a7015200040378c18800329c463c800080bb000c1db808707c621dc5398d5100ba021c1f1887714e231e468f800b0ac6029c054804f0c1220d42158acd011102a60058705186202a45e1408780160a0440c80a70172021c3ca80b7017e140c43b842b14e2184c68f8c79017502fe00187b1143e1fb4365875f1f3e351c17e8b45058e006c06d812c816f000c04387af269e287c05c800b0d960e8c15188f9036253bc706844b108e2c22043c0a71032002c14080b9016e140c043887714e2347c63c80bb0bf2018467d40bb80161c145f78bb7002e2e82043c00301720e8c04382a28173000c00580b9143e012496c40b9801602dc3f680030d96555c959878d14c62cfc39340b78d961d7c18d81a51a8e2bc4b8f8592815749bc00480d3016a05741f18bc3176a2edc5de83c909720272054c0171759010e001920b0a2e010c20f8092814f000c05383e310ee29cc6a8800b0d9602ac3ca80d30c12013c05440ab8006002c05386cb020a000c00580a70d9600b405595a48167000c36595a481570d7c0b184a709a502a6b2a826b2b49029e050800a8027000c3f686cb0092004a051d2d90005005e1948433002e0afc17040a180061fb436583851f62298c3938b450a2e1d7c59f8cd280b74a0402d408d97de02345db407ba5aa1162037c06f17dd000603d890f000240ca04cc6cb00d218cc0da408d921e2fa2044d26f0f2e243c60c408580061b0c932408383662592037c6131069013e92980028017002cb1881390016013c1518003000e0d7a027c2a30006002c027806f281229cc6a883b900b901f60418db300e3000c0728df7291d01be001859b0006013c637887714e635441de800b0546017600180e524a6310c14f86090a8a116492d88050685013e140800a802b000c3d586c506b25692005c01502a605ec005817d085210b4038831680170054005804f03d500e63628038809f0d6c027803a802b005400580211bc5014e90880028087000c28b812e805f000c26484c70dee00ba00ac01518de000c00a800b021a04d45e9875516ed005600a887714e2347c0298051008601bc02e807b956a243c5d6406f802a21dc5388d1f00a6010c0378079a2d64122037c06f085a01c421983bb0cae2e92038ce37000501be79d8d432025010e0298043002a0a8c025806190ee29c468f805100ba4d42029c87714e200540298687003a010c061935080bf145c977405d94e231e468f8a73086611fc635405980064d3c035814d040a000c065836880a7010c151404f80064cac9ba80691626107410288f90f9a0c6434f82d124164f2ca5781db12b62c2c99f8cdb0b7626044ec884e80870084005404180060edc101842701ce44540924015802a17e201ccec50005005600a800a805f)) (q (ReplayFast.packedGroup 6 0x134012400d801a002c016c001004900360008339001a000430e400d800200341738703049e00b419f821b003f00040218077002e1c6401e8fa3022a2a240758e4325690036000800d004a02d43f8803a801b007c000800d0049007e000807301361d8400f8024812b000417d4043800206f2013c6cb017601ac01380b12c4e26ac021845e80631b2c03380f1015a00c2001c06b0166000c06186cd01d2025205dc44305360302054c661087607b204ac095034611f2043c0a90176021c1c782390411000e3b48002819b091400140cb9e7e000a013c027000500d601a8002800f001c00140c794c6000a062d6b50005030eaab80028183169c00140bf866e000a05ec56d000502ee58b80028173043400140b78456000a05ad395000502ce74b800281573e9c00140a995f6000a052d20b0005027e38e8002813b1a74001409b82be000a04cc685000502562098002801300244b64091ab8a000a047d36b000502369a780028117310c0014087a4ae000a041cee7000501fe752800280fb36cc001407b81ce000a03bc0e5000501d6070800280e70ccc001406f86c2000a036c009074101ae19a800280cf102c001405b883a000a014c1fd0005006e1db8002802f0ee4001400180060004205833500522d4400b801b1f4606cc1dc95c5022e16dc00180fb08160cd45a88fa3077248f40338055222a1de412e402980060004ae2801700de016c01481ea80b7000c1dc840b06be352422385a71bd601cc1b4848301c2069c47a40298006005c03780012b8a006c1d380290a86016c30985d900da20d45e8405b80122b045b78bef17c601ac1804029800601bc000801b074e1a1c00b95c500b6000400b802880b734e45608b6f17de2f8c0358be917422c4441a879714e629e45388a391aa226dc7578d1f18f23dc4004805a80df000c00095c5081601bc22382a311ca2222037c0030002571413c801b0bb22f5400180012b8a09e400b85d900f607cc53340298bb21994274807a8037000c03a8000802f005c7d180030002571420582a3036623e40298f8901f6124a00bc003000257141dc840b18d20a8a005c00308160cd40c8400180360004005801700dd002e001800b00020e4c61c400b8006006c0058001005201dc148806e80ef0a8c014c00b2c62006c00580291bbe0002014c07d0005006e014801b0016020c15140298036002c09882a28037000c072800b00020e4c9298c4300561514905934f0dea128c2b681ad00523aac137844f0905005e00190fb0017005c0058001003601be03585d900db2db41cc8b9e80d70dfc5b7406380064d3c035820506c23e9c17587150cda4cfc186830b09060b4488a836e80ab000c0d986d924761b14014822b222a3e9200dc0790035010e40085151575006e151801780020e4c0058fa30036008400b401b84c6000a00bc0030016494c6218c830a8a4d3c92d81cd0ada5864303400b80ee07ac0018077010e002c361875b00a9002e03b8de30006002c1f18017010e01dc1238001072617e42a18043152e2a5454c8e351aa23abc03186650bba0d04028924d09c61394182801b291a0fdc0fa8229020e566a031c063259e17643cb8bd080c70024758806f17962f8c3cb8ed9016a100430a809d09ea209441787e112fd01463328062808701dc2db800b010e01dc2a180430bf2435400b807f0bb22af45e88b9f0f2e0ca42198c6b1d0e194c031805100da4b3c18886bb11a62a0c4c38127136a5a5c081407f810e005c00580770a86010c2fc90d507c61c141238ac123ba2e845f18499044e0ae419487970ca6018c028831100fe25dc0458a891c6a390c61f8ec306f9022eae38ed9013e1854390406380c618b412440878016000400b804300ee021c1c990510113000c10189930366022403487b50e0214fc2a284c50e3a1aac1b2933f053205e2044c00304064d3c5a892852416445403587711042568c50a8460810f01dc00583950bb201ee1eb8bdc80ef005c024cb370005010e03c80168033000c072800300921b2c04c815f0dea18dc0214017802e00041c980190545018e269826b0165006600180e524a6310c015829f0a8a21bc90582eb269e1bd42719119035a525200bc0030b360064005c06306b6002c00b40638006005c47c8001072601dc031961303663e8c08b80fb09260c4c246848b07ee4d3c2168541131501de00b80010726018c038c003036633e46348071033611849a7859128ea262a038c00312d231a2031c079002d015e0018a2d00ca016201ec0031f4600849298c4325b2062430486331906496c03584592e6e2aea01dc0910cee14541c682f1069e059450f93588057000c0af92530a8a310a00bc001002e377c00182a300020e4c016925301ca310c14f8545269e0fa424a84a3262a172449d94970c9d005e00180fd272a417c2b785ce8017000c2ec87590325000601580170002002c1ad80030d8617642ed819302c2310c69e82cb0cde0a4c47484c7291a0bac102828b254500ae0058001002e000c1ad85d90bb6064c0b08c4301ca494c3378c8326da0bac11b92fb0a45005e00080a50016054c00b817d06b600f401581c1062e00ec1ad874f02a63acc1ad874f10ee089c3eb8d4314e231e4031903304224e647d180eb00a6058201dc08d007500f6000801702fa0d6c3a78153014a) (q (ReplayFast.packedGroup 5 0x3473983390c3a0084000824f001e0014006823f0002010c00580950d6e0b9c268835f1ce60ce43078011058209d4257808a800b00340028001054201043de8274800b0024000824f047e0764123800d0086002c00086b70f2e0d7c73983392dd22a245458e3f1d5e154400282a0801f003407e807c801b0004012800900020d2c150800d001e09747d1802104ea175419c8013802e0152007c0090002020c00d804104ea17540448338801b00040128009000200e41a5400b801200041664009801201840008043002a004c0058275001a184c2cc8017001e23e414081b3078e007c06485b913fe2a2405783f72ea2121c63483131f46567c249401f8366005c08c829f1f46124c67c844300e100560218001004a002400782510fda1e5401887191f460a0438186cb00260b9c006800b04ea014c00a80fb042214acaa393ae8027000400582a104ea012c38f400f8002051c005c0090102002a006c00100120284012400b85020004021800b05ce024438c80370672005c03b80090e06003404c800f0c1e195c7438a951aa24dbcabf84590f2a0fdc3f68aad0179003e000800d00160b9c38180770012005c048829f003e3e8c08a80c32e2e08449d7400d80020024009802480170024053805b010d00261408001004a002c033800d00d600240c688f9001e5cdc0d580ed19be1ac2007c8f901761eac362806700d61e2c519803519b2117c238846b0b1e1424066400b8002002405c833f0016003413a87190e06093c007804b05ce3e8c10d8015808623e400b81b300a603ac07d92b50926269c1898d512d9e1232007c001001a051a005c0010016000401280010086025438c800d04ea002405c833f0dae1c0c12788190d8a1eac01c82e708a2086c219801518d60ea454a83931aa226dc0079067009a0ce494987a50a420164015806500ea0294047805e802b00243eb80148057005c02b400d80420022005c00b004900260008009001a0094033820f017623e400b93f50b1e025a006c00100760cfc006802b04ea166438c8009049e08fc35b870300f20b9c228821b052a269c95a80eb1f46014a01dc009003601e4038402b806e002602180950002003411f8703049e206419c860f0cae00ac1e5806b00ce024413a85990baa14dc4fd8a83144a4a4c2c491af0f4600240aa8159029e1a5c2dc81c5237e1b7c50582e7039e2a54147833c80570634006802b0116013c0518545092900ae021809500021c6411f800d06721c0c32b824f048e00ac17383b308663a1c2d0859f152e2a547218d5126de162471895c7007e1c6c4d8880f043e01b47f6402b80e600aa006c00d0002) (ReplayFast.packedGroup 4 0x5a00140628005001600040018fa30066001c0229114800f001400580850003000c7d1800b008a445400280090002001c00680031f46002c36581b3002e014c02280fb23f2018c00780230052032c052806f1bc252d429f8b150f1e0a6499f400f800a01a407d91f9000602dc9d7850d16bd00360018fa30026002a003c02100150006000800b0672003415085d5000e09d2006c00d000a002c0018e29014a02ac13585170de6027c032834f01250036002800b0d9600743da9115011a01ec31b80bf005d002e00480030476001400180ab1961000e00286cb00061ffc005875b00fe050417e84a3018d002e00080050006002c13a82a10baa3d9419c400b800a002400187ff0d960d0c04540038012001400180470139000e00280c50002002c04a8043000608fc381800d0e32003c13a8599259e2a245418d1f136a00541738451086600442598c6b1d0e110405482b9062206044c38e2d02060ffc1434015871e0012007c0010e32000c11f8703001e0b9c008804906710046005804304ce5ba2007c00500120172001c00500020a84007800304ea1754013833880070014001800f801e001400082a104ea17540288338801f001400d8018801b002c021800500021e543cb809d047d001600080250002))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H4 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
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
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h44 h53 h58 h59 h64 h76 h96 h100 h105 h107 h122 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u32 := (R u96 Z1587 96)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2844,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z884,Z3713,Z884,Z884⟩,⟨Z1491,Z4140,Z1491,Z1491⟩,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u71 Z301 71),(R (R (R Z3102 u108 108) u122 122) u123 123),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1003,Z3868,Z1003,Z1003⟩,(R u96 Z1633 96),(R u107 Z2425 107)⟩,⟨⟨(R u107 Z516 107),Z3319,(R u107 Z516 107),(R u107 Z516 107)⟩,⟨Z1176,(R Z3955 u100 100),Z1176,Z1176⟩,(R (R Z1875 u5 5) u53 53),(R Z2592 u122 122)⟩,⟨⟨(R u7 Z701 7),Z3512,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1351,Z4047,Z1351,Z1351⟩,Z2025,Z2736⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2865,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z916,Z3756,Z916,Z916⟩,⟨(R u96 Z1520 96),Z4156,(R u96 Z1520 96),(R u96 Z1520 96)⟩,Z2345⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3200,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1053 u69 69),Z3896,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1661,Z2471⟩,⟨⟨Z587,Z3353,Z587,Z587⟩,⟨(R u57 Z1220 57),Z3974,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1905,Z2639⟩,⟨⟨(R (R Z760 u12 12) u32 32),Z3569,(R (R Z760 u12 12) u32 32),(R (R Z760 u12 12) u32 32)⟩,⟨(R (R Z1401 u12 12) u32 32),Z4066,(R (R Z1401 u12 12) u32 32),(R (R Z1401 u12 12) u32 32)⟩,(R u57 Z2083 57),Z2770⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2895,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z948,Z3783,Z948,Z948⟩,(R u96 Z1561 96),Z2368⟩,⟨⟨(R u65 Z405 65),Z3245,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1091 70),Z3917,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1718,(R Z2511 u53 53)⟩,⟨⟨(R Z627 u69 69),Z3412,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u121 Z1260 121),Z3994,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1946 70),Z2657⟩,⟨⟨(R u1 Z806 1),Z3599,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨(R u76 Z1417 76),(R Z4085 u53 53),(R u76 Z1417 76),(R u76 Z1417 76)⟩,(R (R (R Z2167 u105 105) u108 108) u122 122),Z2792⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u57 Z2923 57),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z977,Z3829,Z977,Z977⟩,Z1586,Z2398⟩,⟨⟨(R u76 Z459 76),Z3298,(R u76 Z459 76),(R u76 Z459 76)⟩,⟨(R u7 Z1127 7),Z3935,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1784,Z2560⟩,⟨⟨(R u70 Z664 70),Z3477,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1317 u122 122),Z4012,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u71 Z1988 71),Z2682⟩,⟨⟨Z849,Z3651,Z849,Z849⟩,⟨Z1460,Z4115,Z1460,Z1460⟩,(R u44 (R (R Z2248 u12 12) u43 43) 44),Z2815⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2849,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z894,Z3732,Z894,Z894⟩,⟨(R Z1505 u32 32),Z4144,(R Z1505 u32 32),(R Z1505 u32 32)⟩,Z2329⟩,⟨⟨(R u71 Z309 71),(R u57 Z3112 57),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R (R Z1028 u5 5) u53 53),Z3876,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,(R u96 Z1637 96),(R u44 Z2436 44)⟩,⟨⟨(R u76 Z556 76),Z3324,(R u76 Z556 76),(R u76 Z556 76)⟩,⟨Z1190,Z3961,Z1190,Z1190⟩,Z1881,Z2607⟩,⟨⟨(R u71 Z714 71),Z3521,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1370 u123 123),Z4052,(R Z1370 u123 123),(R Z1370 u123 123)⟩,Z2035,Z2745⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2882,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z925,Z3761,Z925,Z925⟩,⟨Z1526,(R Z4160 u53 53),Z1526,Z1526⟩,Z2354⟩,⟨⟨(R u1 Z370 1),(R (R Z3207 u122 122) u125 125),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1060 6),Z3901,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1679 65),(R Z2482 u108 108)⟩,⟨⟨(R Z601 u5 5),Z3375,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1229 57),Z3978,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u6 Z1915 6),(R Z2645 u123 123)⟩,⟨⟨(R u76 Z772 76),Z3575,(R u76 Z772 76),(R u76 Z772 76)⟩,⟨Z1405,Z4071,Z1405,Z1405⟩,(R u44 Z2119 44),(R Z2778 u53 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2899,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z952,Z3789,Z952,Z952⟩,(R u96 Z1565 96),Z2374⟩,⟨⟨Z421,(R (R Z3258 u123 123) u125 125),Z421,Z421⟩,⟨(R u70 Z1099 70),Z3923,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1736,(R u121 Z2523 121)⟩,⟨⟨Z633,Z3422,Z633,Z633⟩,⟨Z1274,Z4000,Z1274,Z1274⟩,(R u70 Z1951 70),Z2661⟩,⟨⟨(R u65 Z821 65),Z3608,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R u76 Z1421 76),Z4089,(R u76 Z1421 76),(R u76 Z1421 76)⟩,(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),Z2797⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u57 Z2927 57),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z984,Z3837,Z984,Z984⟩,(R u96 Z1617 96),Z2411⟩,⟨⟨Z472,Z3302,Z472,Z472⟩,⟨(R u71 Z1142 71),Z3939,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1800,(R Z2567 u58 58)⟩,⟨⟨(R u70 Z673 70),Z3488,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1321 u122 122),Z4033,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z1997 71),Z2691⟩,⟨⟨Z860,Z3661,Z860,Z860⟩,⟨Z1468,Z4119,Z1468,Z1468⟩,Z2283,(R Z2830 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2855,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z898,Z3739,Z898,Z898⟩,⟨(R u96 Z1511 96),(R Z4148 u53 53),(R u96 Z1511 96),(R u96 Z1511 96)⟩,Z2333⟩,⟨⟨(R u71 Z313 71),Z3158,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1035,Z3880,Z1035,Z1035⟩,(R u1 Z1644 1),(R u44 Z2442 44)⟩,⟨⟨(R (R u76 Z575 76) u108 108),Z3331,(R (R u76 Z575 76) u108 108),(R (R u76 Z575 76) u108 108)⟩,⟨Z1196,Z3966,Z1196,Z1196⟩,Z1889,(R Z2618 u59 59)⟩,⟨⟨(R u71 Z723 71),Z3546,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R Z1374 u123 123),Z4057,(R Z1374 u123 123),(R Z1374 u123 123)⟩,Z2051,(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2886,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z931,Z3771,Z931,Z931⟩,⟨Z1546,Z4164,Z1546,Z1546⟩,Z2359⟩,⟨⟨(R u1 Z379 1),Z3211,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1069 6),Z3907,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1696,(R Z2486 u108 108)⟩,⟨⟨Z610,Z3382,Z610,Z610⟩,⟨(R u57 Z1235 57),Z3984,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1923 6),Z2649⟩,⟨⟨(R u96 Z781 96),Z3582,(R u96 Z781 96),(R u96 Z781 96)⟩,⟨(R u76 Z1409 76),Z4075,(R u76 Z1409 76),(R u76 Z1409 76)⟩,Z2126,Z2783⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2903,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z962,Z3818,Z962,Z962⟩,(R u96 Z1570 96),Z2381⟩,⟨⟨(R Z443 u12 12),(R (R Z3263 u123 123) u125 125),(R Z443 u12 12),(R Z443 u12 12)⟩,⟨Z1105,Z3927,Z1105,Z1105⟩,Z1744,(R u121 Z2531 121)⟩,⟨⟨(R u6 Z642 6),Z3441,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1283,Z4004,Z1283,Z1283⟩,(R u7 Z1965 7),Z2665⟩,⟨⟨(R u65 Z830 65),Z3620,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1450,(R Z4106 u100 100),Z1450,Z1450⟩,(R (R (R u107 Z2221 107) u108 108) u123 123),Z2803⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z990,Z3858,Z990,Z990⟩,(R u96 Z1621 96),(R u107 Z2415 107)⟩,⟨⟨(R (R Z498 u12 12) u43 43),(R u96 Z3306 96),(R (R Z498 u12 12) u43 43),(R (R Z498 u12 12) u43 43)⟩,⟨(R u71 Z1150 71),Z3945,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1806,Z2573⟩,⟨⟨(R u70 Z679 70),Z3498,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1333,Z4039,Z1333,Z1333⟩,(R u71 Z2003 71),(R Z2697 u100 100)⟩,⟨⟨Z870,Z3689,Z870,Z870⟩,⟨(R Z1478 u125 125),Z4132,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2300,Z2835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2859,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z905,Z3749,Z905,Z905⟩,⟨Z1516,Z4152,Z1516,Z1516⟩,Z2340⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z3181 u58 58) u64 64),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1043,Z3884,Z1043,Z1043⟩,(R u1 Z1653 1),Z2463⟩,⟨⟨(R (R u76 Z579 76) u108 108),Z3339,(R (R u76 Z579 76) u108 108),(R (R u76 Z579 76) u108 108)⟩,⟨(R u96 Z1204 96),(R Z3970 u53 53),(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R Z1900 u69 69),Z2627⟩,⟨⟨(R u71 Z730 71),Z3563,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1384,Z4061,Z1384,Z1384⟩,(R u57 Z2070 57),Z2765⟩⟩,⟨⟨⟨Z88,Z2890,Z88,Z88⟩,⟨Z939,Z3776,Z939,Z939⟩,Z1552,Z2363⟩,⟨⟨Z391,(R (R Z3233 u59 59) u64 64),Z391,Z391⟩,⟨(R u6 Z1076 6),Z3911,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1707,(R u57 Z2496 57)⟩,⟨⟨Z618,Z3388,Z618,Z618⟩,⟨(R u121 Z1252 121),Z3988,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1938 70),Z2653⟩,⟨⟨(R u1 Z798 1),Z3593,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R u96 (R u76 Z1413 76) 96),Z4081,(R u96 (R u76 Z1413 76) 96),(R u96 (R u76 Z1413 76) 96)⟩,(R Z2142 u58 58),Z2787⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2908,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z973,Z3825,Z973,Z973⟩,Z1575,Z2386⟩,⟨⟨(R u76 Z451 76),(R u96 Z3294 96),(R u76 Z451 76),(R u76 Z451 76)⟩,⟨(R u7 Z1118 7),Z3931,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1752,Z2542⟩,⟨⟨(R u6 Z650 6),Z3469,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1294 u58 58),Z4008,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1974 7),Z2675⟩,⟨⟨(R u65 Z837 65),Z3639,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1455,(R Z4110 u100 100),Z1455,Z1455⟩,(R u44 Z2237 44),Z2811⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3096,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z996,Z3862,Z996,Z996⟩,(R u96 Z1626 96),(R u107 Z2420 107)⟩,⟨⟨(R u76 Z506 76),(R u96 Z3310 96),(R u76 Z506 76),(R u76 Z506 76)⟩,⟨(R u71 Z1156 71),Z3949,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u44 Z1814 44),Z2586⟩,⟨⟨(R u7 Z694 7),Z3506,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1346 u59 59),(R Z4043 u53 53),(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z2013,Z2729⟩,⟨⟨Z876,Z3703,Z876,Z876⟩,⟨Z1486,Z4136,Z1486,Z1486⟩,Z2306,Z2839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2845,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z886,Z3725,Z886,Z886⟩,⟨Z1499,Z4141,Z1499,Z1499⟩,(R Z2326 u125 125)⟩,⟨⟨(R u71 Z302 71),(R (R Z3104 u108 108) u122 122),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1004,Z3873,Z1004,Z1004⟩,(R u96 Z1634 96),(R u107 Z2427 107)⟩,⟨⟨(R u107 Z519 107),Z3320,(R u107 Z519 107),(R u107 Z519 107)⟩,⟨(R Z1184 u32 32),(R Z3956 u100 100),(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R (R Z1876 u5 5) u53 53),(R Z2593 u122 122)⟩,⟨⟨(R u7 Z703 7),Z3515,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1356,Z4048,Z1356,Z1356⟩,Z2028,Z2738⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2871,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z919,Z3757,Z919,Z919⟩,⟨(R u96 Z1522 96),Z4157,(R u96 Z1522 96),(R u96 Z1522 96)⟩,Z2346⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3204,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1055 u69 69),Z3897,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u65 Z1670 65),Z2475⟩,⟨⟨Z590,Z3357,Z590,Z590⟩,⟨(R u57 Z1223 57),Z3975,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1909 6),(R Z2641 u123 123)⟩,⟨⟨(R u96 Z768 96),Z3570,(R u96 Z768 96),(R u96 Z768 96)⟩,⟨(R u96 Z1402 96),Z4068,(R u96 Z1402 96),(R u96 Z1402 96)⟩,(R Z2086 u43 43),Z2771⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2896,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z949,Z3784,Z949,Z949⟩,(R u96 Z1562 96),Z2369⟩,⟨⟨(R u65 Z408 65),Z3246,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1093 70),Z3918,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1724,(R u121 Z2516 121)⟩,⟨⟨(R Z628 u69 69),Z3413,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u121 Z1261 121),Z3997,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1947 70),Z2658⟩,⟨⟨(R u1 Z808 1),Z3602,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨(R u96 (R u76 Z1418 76) 96),Z4086,(R u96 (R u76 Z1418 76) 96),(R u96 (R u76 Z1418 76) 96)⟩,(R (R Z2168 u105 105) u122 122),Z2793⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u57 Z2924 57),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z978,Z3830,Z978,Z978⟩,(R u96 Z1614 96),(R Z2404 u43 43)⟩,⟨⟨(R u76 Z460 76),(R u96 Z3299 96),(R u76 Z460 76),(R u76 Z460 76)⟩,⟨(R u7 Z1129 7),Z3936,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u107 Z1786 107),(R Z2562 u58 58)⟩,⟨⟨(R u70 Z667 70),Z3479,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1318 u122 122),Z4013,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u71 Z1991 71),Z2684⟩,⟨⟨Z854,Z3653,Z854,Z854⟩,⟨Z1462,Z4116,Z1462,Z1462⟩,Z2276,Z2823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2850,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z895,Z3733,Z895,Z895⟩,⟨(R u96 Z1508 96),Z4145,(R u96 Z1508 96),(R u96 Z1508 96)⟩,Z2330⟩,⟨⟨(R u71 Z310 71),(R u57 Z3117 57),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1031,Z3877,Z1031,Z1031⟩,(R u96 Z1638 96),Z2437⟩,⟨⟨(R u76 Z558 76),Z3325,(R u76 Z558 76),(R u76 Z558 76)⟩,⟨(R u96 Z1191 96),Z3963,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1883,Z2610⟩,⟨⟨(R u71 Z717 71),Z3522,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1371 u123 123),Z4054,(R Z1371 u123 123),(R Z1371 u123 123)⟩,Z2039,(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z2883 u64 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z926,Z3762,Z926,Z926⟩,⟨Z1532,(R Z4161 u53 53),Z1532,Z1532⟩,Z2356⟩,⟨⟨(R u1 Z373 1),(R Z3208 u125 125),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1063 6),Z3902,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1682 65),(R Z2483 u108 108)⟩,⟨⟨(R Z602 u5 5),Z3376,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 Z1231 57),Z3981,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u6 Z1918 6),(R Z2646 u123 123)⟩,⟨⟨(R u96 Z775 96),Z3577,(R u96 Z775 96),(R u96 Z775 96)⟩,⟨(R u96 Z1406 96),(R Z4072 u53 53),(R u96 Z1406 96),(R u96 Z1406 96)⟩,(R u44 Z2121 44),Z2780⟩⟩,⟨⟨⟨(R Z162 u12 12),Z2900,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z954,Z3792,Z954,Z954⟩,(R u96 Z1566 96),Z2377⟩,⟨⟨Z427,(R (R Z3259 u123 123) u125 125),Z427,Z427⟩,⟨(R u70 Z1100 70),Z3924,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1741 u100 100),(R u121 Z2525 121)⟩,⟨⟨(R u6 Z635 6),Z3424,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1275,Z4001,Z1275,Z1275⟩,Z1952,Z2662⟩,⟨⟨(R u65 Z824 65),Z3610,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1428,(R Z4102 u100 100),Z1428,Z1428⟩,(R (R u107 (R Z2218 u105 105) 107) u108 108),Z2800⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u57 Z2928 57),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z986,Z3839,Z986,Z986⟩,(R u96 Z1618 96),Z2412⟩,⟨⟨Z474,(R u96 Z3303 96),Z474,Z474⟩,⟨(R u71 Z1144 71),Z3940,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u44 Z1801 44),Z2568⟩,⟨⟨(R u70 Z674 70),Z3489,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1322,Z4034,Z1322,Z1322⟩,(R u71 Z1999 71),(R Z2694 u100 100)⟩,⟨⟨Z863,Z3663,Z863,Z863⟩,⟨Z1471,Z4120,Z1471,Z1471⟩,Z2289,(R Z2832 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2856,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z900,Z3742,Z900,Z900⟩,⟨Z1512,Z4149,Z1512,Z1512⟩,Z2335⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3178,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1037,Z3881,Z1037,Z1037⟩,(R u1 Z1647 1),(R u44 Z2446 44)⟩,⟨⟨(R (R u76 Z576 76) u108 108),Z3333,(R (R u76 Z576 76) u108 108),(R (R u76 Z576 76) u108 108)⟩,⟨(R u96 Z1198 96),Z3967,(R u96 Z1198 96),(R u96 Z1198 96)⟩,Z1890,(R Z2619 u59 59)⟩,⟨⟨(R u71 Z726 71),Z3547,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1375,(R Z4058 u53 53),Z1375,Z1375⟩,(R Z2059 u100 100),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2887,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z933,Z3773,Z933,Z933⟩,⟨Z1547,Z4165,Z1547,Z1547⟩,Z2360⟩,⟨⟨(R u1 Z383 1),Z3227,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1071 6),Z3908,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1699,(R Z2487 u108 108)⟩,⟨⟨Z612,Z3384,Z612,Z612⟩,⟨(R u121 Z1246 121),Z3985,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u6 Z1924 6),Z2650⟩,⟨⟨(R u96 (R u76 Z784 76) 96),Z3585,(R u96 (R u76 Z784 76) 96),(R u96 (R u76 Z784 76) 96)⟩,⟨Z1410,Z4076,Z1410,Z1410⟩,(R u44 Z2128 44),Z2784⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2904,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z963,Z3820,Z963,Z963⟩,Z1571,Z2382⟩,⟨⟨(R Z447 u12 12),Z3291,(R Z447 u12 12),(R Z447 u12 12)⟩,⟨Z1110,Z3928,Z1110,Z1110⟩,(R Z1745 u100 100),(R u121 Z2532 121)⟩,⟨⟨(R u6 Z644 6),Z3443,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1291 u58 58),(R Z4005 u53 53),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1967 7),Z2666⟩,⟨⟨(R u65 Z832 65),Z3623,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1451,(R Z4107 u100 100),Z1451,Z1451⟩,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z2804⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3052,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z992,Z3859,Z992,Z992⟩,(R u96 Z1622 96),Z2416⟩,⟨⟨(R (R Z499 u12 12) u43 43),Z3307,(R (R Z499 u12 12) u43 43),(R (R Z499 u12 12) u43 43)⟩,⟨(R u71 Z1152 71),Z3946,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u44 Z1808 44),Z2579⟩,⟨⟨Z682,Z3500,Z682,Z682⟩,⟨Z1339,Z4040,Z1339,Z1339⟩,(R u71 Z2004 71),(R Z2698 u100 100)⟩,⟨⟨Z872,Z3690,Z872,Z872⟩,⟨(R Z1479 u125 125),Z4133,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2301,Z2836⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2860,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z907,Z3750,Z907,Z907⟩,⟨Z1517,(R Z4153 u53 53),Z1517,Z1517⟩,Z2341⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3183 u58 58),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1045,Z3885,Z1045,Z1045⟩,(R u1 Z1655 1),Z2464⟩,⟨⟨Z580,Z3341,Z580,Z580⟩,⟨(R u96 Z1207 96),Z3971,(R u96 Z1207 96),(R u96 Z1207 96)⟩,(R Z1901 u69 69),Z2630⟩,⟨⟨(R u71 Z732 71),Z3564,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1390,Z4062,Z1390,Z1390⟩,(R u57 Z2072 57),Z2766⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2891,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z942,Z3778,Z942,Z942⟩,Z1553,Z2365⟩,⟨⟨(R u65 Z396 65),(R (R Z3234 u59 59) u64 64),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1077 6),Z3912,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1710,(R u57 Z2497 57)⟩,⟨⟨Z619,Z3390,Z619,Z619⟩,⟨(R u121 Z1255 121),(R Z3991 u100 100),(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u70 Z1940 70),Z2654⟩,⟨⟨(R u1 Z800 1),Z3595,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨(R u96 Z1414 96),Z4082,(R u96 Z1414 96),(R u96 Z1414 96)⟩,Z2161,Z2788⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2909,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z974,Z3826,Z974,Z974⟩,Z1576,Z2390⟩,⟨⟨Z453,Z3295,Z453,Z453⟩,⟨(R u7 Z1120 7),Z3932,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1758,Z2547⟩,⟨⟨(R u6 Z651 6),Z3470,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1295 u58 58),Z4009,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1976 7),Z2677⟩,⟨⟨Z840,Z3641,Z840,Z840⟩,⟨Z1456,(R Z4111 u100 100),Z1456,Z1456⟩,(R u44 Z2240 44),Z2812⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R (R Z3099 u108 108) u122 122) u123 123),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z998,Z3863,Z998,Z998⟩,(R u96 Z1627 96),(R u107 Z2421 107)⟩,⟨⟨(R u107 (R u76 Z507 76) 107),Z3311,(R u107 (R u76 Z507 76) 107),(R u107 (R u76 Z507 76) 107)⟩,⟨Z1158,Z3950,Z1158,Z1158⟩,(R u44 Z1819 44),(R Z2588 u122 122)⟩,⟨⟨(R u7 Z695 7),Z3508,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1347 u59 59),Z4044,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2017,Z2730⟩,⟨⟨Z878,Z3707,Z878,Z878⟩,⟨Z1487,Z4137,Z1487,Z1487⟩,Z2311,Z2840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2846,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z889,Z3727,Z889,Z889⟩,⟨Z1500,(R Z4142 u53 53),Z1500,Z1500⟩,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u71 Z303 71),(R u57 Z3106 57),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1009,Z3874,Z1009,Z1009⟩,(R u96 Z1635 96),Z2432⟩,⟨⟨(R u76 Z554 76),Z3321,(R u76 Z554 76),(R u76 Z554 76)⟩,⟨(R Z1187 u32 32),Z3957,(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1879,Z2594⟩,⟨⟨(R u7 Z704 7),Z3517,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1362,Z4049,Z1362,Z1362⟩,Z2033,Z2739⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z2880 u64 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z921,Z3758,Z921,Z921⟩,⟨(R u96 Z1523 96),(R Z4158 u53 53),(R u96 Z1523 96),(R u96 Z1523 96)⟩,Z2348⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R Z3205 u122 122) u125 125),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1056 u69 69),Z3899,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1673 65),Z2476⟩,⟨⟨Z596,Z3372,Z596,Z596⟩,⟨(R u57 Z1225 57),Z3976,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1912 6),(R Z2642 u123 123)⟩,⟨⟨Z769,Z3572,Z769,Z769⟩,⟨Z1403,Z4069,Z1403,Z1403⟩,Z2117,(R Z2776 u53 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2897,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z950,Z3786,Z950,Z950⟩,(R u96 Z1563 96),Z2371⟩,⟨⟨(R u65 Z411 65),Z3247,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1095 70),Z3921,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1725,(R u121 Z2519 121)⟩,⟨⟨(R Z630 u69 69),Z3415,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1263,Z3998,Z1263,Z1263⟩,(R u70 Z1949 70),Z2659⟩,⟨⟨(R u1 Z811 1),Z3603,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R u96 Z1419 96),Z4087,(R u96 Z1419 96),(R u96 Z1419 96)⟩,(R (R Z2169 u108 108) u122 122),Z2794⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u57 Z2925 57),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z980,Z3833,Z980,Z980⟩,(R u96 Z1615 96),(R u107 Z2409 107)⟩,⟨⟨(R u76 Z463 76),(R u96 Z3300 96),(R u76 Z463 76),(R u76 Z463 76)⟩,⟨(R u7 Z1130 7),Z3937,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u107 Z1789 107),(R Z2563 u58 58)⟩,⟨⟨(R u70 Z668 70),Z3481,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1319 u122 122),Z4014,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u71 Z1993 71),Z2686⟩,⟨⟨Z856,Z3654,Z856,Z856⟩,⟨Z1465,Z4117,Z1465,Z1465⟩,Z2277,Z2824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2853,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z896,Z3735,Z896,Z896⟩,⟨(R u96 Z1509 96),Z4146,(R u96 Z1509 96),(R u96 Z1509 96)⟩,Z2331⟩,⟨⟨(R u71 Z311 71),(R u57 Z3118 57),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1032,Z3878,Z1032,Z1032⟩,(R u96 Z1639 96),Z2439⟩,⟨⟨(R u76 Z564 76),Z3327,(R u76 Z564 76),(R u76 Z564 76)⟩,⟨Z1193,Z3964,Z1193,Z1193⟩,Z1884,(R Z2615 u59 59)⟩,⟨⟨(R u71 Z720 71),Z3524,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R Z1372 u123 123),Z4055,(R Z1372 u123 123),(R Z1372 u123 123)⟩,Z2040,(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z2884 u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z928,Z3763,Z928,Z928⟩,⟨Z1534,Z4162,Z1534,Z1534⟩,Z2357⟩,⟨⟨(R u1 Z376 1),(R (R Z3209 u122 122) u125 125),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1065 6),Z3905,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1687 u105 105),(R Z2484 u108 108)⟩,⟨⟨Z607,Z3378,Z607,Z607⟩,⟨(R u57 Z1232 57),Z3982,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u6 Z1920 6),Z2647⟩,⟨⟨(R u96 (R u76 Z777 76) 96),Z3579,(R u96 (R u76 Z777 76) 96),(R u96 (R u76 Z777 76) 96)⟩,⟨(R u96 (R u76 Z1407 76) 96),Z4073,(R u96 (R u76 Z1407 76) 96),(R u96 (R u76 Z1407 76) 96)⟩,Z2122,Z2781⟩⟩,⟨⟨⟨(R Z163 u12 12),Z2901,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z955,Z3816,Z955,Z955⟩,(R u96 Z1567 96),Z2379⟩,⟨⟨Z431,(R (R Z3260 u123 123) u125 125),Z431,Z431⟩,⟨(R u70 Z1102 70),Z3925,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1742 u100 100),(R u121 Z2528 121)⟩,⟨⟨(R u6 Z638 6),Z3425,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1280,Z4002,Z1280,Z1280⟩,Z1958,Z2663⟩,⟨⟨(R u65 Z826 65),Z3611,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1431,(R Z4104 u100 100),Z1431,Z1431⟩,(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),Z2801⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z987,Z3841,Z987,Z987⟩,(R u96 Z1619 96),(R u107 Z2413 107)⟩,⟨⟨Z486,Z3304,Z486,Z486⟩,⟨(R u71 Z1146 71),Z3941,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1803,Z2570⟩,⟨⟨(R u70 Z676 70),Z3491,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1327,(R Z4036 u100 100),Z1327,Z1327⟩,(R u71 Z2000 71),Z2695⟩,⟨⟨Z866,Z3665,Z866,Z866⟩,⟨(R Z1476 u125 125),Z4121,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2297,Z2833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2857,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z902,Z3743,Z902,Z902⟩,⟨Z1513,Z4150,Z1513,Z1513⟩,Z2337⟩,⟨⟨Z315,(R (R Z3179 u58 58) u64 64),Z315,Z315⟩,⟨Z1039,Z3882,Z1039,Z1039⟩,(R u1 Z1649 1),(R u44 Z2448 44)⟩,⟨⟨(R (R u76 Z577 76) u108 108),Z3335,(R (R u76 Z577 76) u108 108),(R (R u76 Z577 76) u108 108)⟩,⟨(R u96 Z1200 96),Z3968,(R u96 Z1200 96),(R u96 Z1200 96)⟩,Z1892,Z2623⟩,⟨⟨(R u71 Z727 71),Z3550,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1377,Z4059,Z1377,Z1377⟩,(R Z2060 u100 100),Z2753⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2888,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z935,Z3774,Z935,Z935⟩,⟨Z1549,Z4166,Z1549,Z1549⟩,Z2361⟩,⟨⟨(R u1 Z385 1),Z3231,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1073 6),Z3909,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1701,Z2488⟩,⟨⟨Z613,Z3385,Z613,Z613⟩,⟨(R u121 Z1249 121),Z3986,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u6 Z1925 6),Z2651⟩,⟨⟨Z792,Z3589,Z792,Z792⟩,⟨(R u76 Z1411 76),(R Z4078 u100 100),(R u76 Z1411 76),(R u76 Z1411 76)⟩,(R u44 Z2130 44),Z2785⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2906,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z966,Z3823,Z966,Z966⟩,Z1572,Z2384⟩,⟨⟨(R u76 Z448 76),Z3292,(R u76 Z448 76),(R u76 Z448 76)⟩,⟨(R u7 Z1113 7),(R Z3929 u53 53),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1746,Z2537⟩,⟨⟨(R u6 Z647 6),Z3445,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1292 u58 58),(R Z4006 u53 53),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1968 7),Z2667⟩,⟨⟨(R u65 Z834 65),Z3633,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1453,(R (R Z4108 u53 53) u100 100),Z1453,Z1453⟩,(R u44 Z2234 44),Z2805⟩⟩,⟨⟨⟨(R u7 Z293 7),(R u44 Z3072 44),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z993,Z3860,Z993,Z993⟩,(R u96 Z1623 96),Z2418⟩,⟨⟨(R u76 Z503 76),(R u96 Z3308 96),(R u76 Z503 76),(R u76 Z503 76)⟩,⟨(R u71 Z1153 71),Z3947,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u44 Z1810 44),Z2580⟩,⟨⟨Z686,Z3501,Z686,Z686⟩,⟨(R Z1344 u59 59),Z4041,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z2005,(R Z2699 u100 100)⟩,⟨⟨Z873,Z3696,Z873,Z873⟩,⟨(R Z1480 u125 125),Z4134,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2302,Z2837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2862,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z911,Z3752,Z911,Z911⟩,⟨(R u96 Z1518 96),Z4154,(R u96 Z1518 96),(R u96 Z1518 96)⟩,Z2342⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z3184 u58 58) u64 64),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1048,Z3886,Z1048,Z1048⟩,(R u1 Z1658 1),Z2465⟩,⟨⟨Z583,Z3351,Z583,Z583⟩,⟨Z1212,Z3972,Z1212,Z1212⟩,(R Z1902 u69 69),Z2633⟩,⟨⟨Z735,Z3566,Z735,Z735⟩,⟨(R (R Z1398 u12 12) u32 32),Z4063,(R (R Z1398 u12 12) u32 32),(R (R Z1398 u12 12) u32 32)⟩,(R u57 Z2074 57),Z2767⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2892,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z945,Z3780,Z945,Z945⟩,(R Z1555 u32 32),Z2366⟩,⟨⟨(R u65 Z399 65),(R (R Z3236 u59 59) u64 64),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1086 70),(R Z3915 u100 100),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1715,(R u57 Z2502 57)⟩,⟨⟨Z622,Z3407,Z622,Z622⟩,⟨(R u121 Z1257 121),(R Z3992 u100 100),(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u70 Z1941 70),Z2655⟩,⟨⟨(R u1 Z802 1),Z3596,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨(R u76 Z1415 76),Z4083,(R u76 Z1415 76),(R u76 Z1415 76)⟩,(R (R (R Z2164 u105 105) u108 108) u122 122),Z2790⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2910,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z975,Z3827,Z975,Z975⟩,Z1578,Z2392⟩,⟨⟨Z454,Z3296,Z454,Z454⟩,⟨(R u7 Z1124 7),Z3933,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1768 u43 43),Z2548⟩,⟨⟨(R u6 Z653 6),Z3472,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1298,Z4010,Z1298,Z1298⟩,(R u7 Z1977 7),Z2678⟩,⟨⟨Z845,Z3644,Z845,Z845⟩,⟨Z1457,(R Z4112 u100 100),Z1457,Z1457⟩,(R u44 (R (R Z2246 u12 12) u43 43) 44),Z2813⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R Z3100 u122 122) u123 123),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z999,Z3864,Z999,Z999⟩,(R u96 Z1628 96),Z2422⟩,⟨⟨(R u107 (R u76 Z510 76) 107),Z3317,(R u107 (R u76 Z510 76) 107),(R u107 (R u76 Z510 76) 107)⟩,⟨Z1163,Z3951,Z1163,Z1163⟩,Z1822,(R Z2589 u122 122)⟩,⟨⟨(R u7 Z697 7),Z3509,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R Z1348 u59 59),Z4045,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z2019,Z2732⟩,⟨⟨Z880,Z3708,Z880,Z880⟩,⟨Z1488,Z4138,Z1488,Z1488⟩,Z2317,Z2841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2847,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z892,Z3729,Z892,Z892⟩,⟨(R Z1502 u32 32),Z4143,(R Z1502 u32 32),(R Z1502 u32 32)⟩,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u71 Z308 71),(R u57 Z3111 57),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3875,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u96 Z1636 96),Z2435⟩,⟨⟨(R u76 Z555 76),Z3323,(R u76 Z555 76),(R u76 Z555 76)⟩,⟨(R Z1189 u32 32),Z3958,(R Z1189 u32 32),(R Z1189 u32 32)⟩,Z1880,Z2601⟩,⟨⟨(R u7 Z706 7),Z3519,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1365,(R Z4051 u100 100),Z1365,Z1365⟩,Z2034,Z2742⟩⟩,⟨⟨⟨Z35,(R Z2881 u64 64),Z35,Z35⟩,⟨Z924,Z3759,Z924,Z924⟩,⟨Z1525,(R Z4159 u53 53),Z1525,Z1525⟩,Z2351⟩,⟨⟨Z368,(R (R Z3206 u122 122) u125 125),Z368,Z368⟩,⟨Z1057,Z3900,Z1057,Z1057⟩,(R u65 Z1676 65),Z2477⟩,⟨⟨Z599,Z3373,Z599,Z599⟩,⟨(R u57 Z1226 57),Z3977,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1914 6),(R Z2644 u123 123)⟩,⟨⟨(R u96 (R u76 Z771 76) 96),Z3574,(R u96 (R u76 Z771 76) 96),(R u96 (R u76 Z771 76) 96)⟩,⟨(R u76 Z1404 76),Z4070,(R u76 Z1404 76),(R u76 Z1404 76)⟩,(R u44 Z2118 44),(R Z2777 u53 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2898,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z951,Z3787,Z951,Z951⟩,(R u96 Z1564 96),Z2372⟩,⟨⟨(R Z417 u105 105),Z3257,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u70 Z1097 70),Z3922,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1727,(R u121 Z2522 121)⟩,⟨⟨(R Z632 u69 69),Z3417,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1269,Z3999,Z1269,Z1269⟩,(R u70 Z1950 70),Z2660⟩,⟨⟨Z814,Z3606,Z814,Z814⟩,⟨(R u96 (R u76 Z1420 76) 96),Z4088,(R u96 (R u76 Z1420 76) 96),(R u96 (R u76 Z1420 76) 96)⟩,(R u107 Z2214 107),Z2796⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u57 Z2926 57),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z981,Z3835,Z981,Z981⟩,(R u96 Z1616 96),Z2410⟩,⟨⟨Z466,Z3301,Z466,Z466⟩,⟨(R u71 Z1139 71),Z3938,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1795 u100 100),(R Z2565 u58 58)⟩,⟨⟨(R u70 Z670 70),Z3486,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1320 u122 122),Z4032,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u71 Z1994 71),Z2688⟩,⟨⟨Z858,Z3656,Z858,Z858⟩,⟨Z1466,(R Z4118 u53 53),Z1466,Z1466⟩,Z2280,(R Z2829 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2854,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z897,Z3737,Z897,Z897⟩,⟨(R u96 Z1510 96),Z4147,(R u96 Z1510 96),(R u96 Z1510 96)⟩,Z2332⟩,⟨⟨(R u71 Z312 71),(R u57 Z3124 57),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1034,Z3879,Z1034,Z1034⟩,Z1640,(R u44 Z2440 44)⟩,⟨⟨(R u76 Z574 76),Z3328,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u96 Z1194 96),Z3965,(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1886,(R Z2616 u59 59)⟩,⟨⟨(R u71 Z721 71),Z3545,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R Z1373 u123 123),Z4056,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2045,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z2885 u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z929,Z3769,Z929,Z929⟩,⟨Z1545,Z4163,Z1545,Z1545⟩,Z2358⟩,⟨⟨(R u1 Z377 1),(R Z3210 u122 122),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1067 6),Z3906,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1693,Z2485⟩,⟨⟨Z609,Z3380,Z609,Z609⟩,⟨(R u57 Z1234 57),Z3983,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1921 6),Z2648⟩,⟨⟨(R u76 Z778 76),Z3581,(R u76 Z778 76),(R u76 Z778 76)⟩,⟨(R u96 Z1408 96),Z4074,(R u96 Z1408 96),(R u96 Z1408 96)⟩,Z2124,Z2782⟩⟩,⟨⟨⟨(R Z190 u100 100),Z2902,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z956,Z3817,Z956,Z956⟩,(R u96 Z1569 96),Z2380⟩,⟨⟨Z440,(R Z3261 u125 125),Z440,Z440⟩,⟨(R u70 Z1103 70),Z3926,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1743 u100 100),(R u121 Z2529 121)⟩,⟨⟨(R u6 Z641 6),Z3427,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1281,Z4003,Z1281,Z1281⟩,(R u7 Z1962 7),Z2664⟩,⟨⟨(R u65 Z828 65),Z3613,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1434,(R Z4105 u100 100),Z1434,Z1434⟩,(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),Z2802⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u121 Z2943 121),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z989,Z3854,Z989,Z989⟩,(R u96 Z1620 96),(R u107 Z2414 107)⟩,⟨⟨(R (R Z496 u12 12) u43 43),(R u96 Z3305 96),(R (R Z496 u12 12) u43 43),(R (R Z496 u12 12) u43 43)⟩,⟨(R u71 Z1148 71),Z3942,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u44 Z1804 44),Z2571⟩,⟨⟨(R u70 Z677 70),Z3495,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1328,Z4037,Z1328,Z1328⟩,(R u71 Z2002 71),(R Z2696 u100 100)⟩,⟨⟨Z868,Z3670,Z868,Z868⟩,⟨(R Z1477 u125 125),Z4122,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2299,Z2834⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2858,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z903,Z3746,Z903,Z903⟩,⟨Z1514,Z4151,Z1514,Z1514⟩,Z2339⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z3180 u58 58) u64 64),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1041,Z3883,Z1041,Z1041⟩,(R u1 Z1650 1),(R Z2459 u64 64)⟩,⟨⟨(R (R u76 Z578 76) u108 108),Z3337,(R (R u76 Z578 76) u108 108),(R (R u76 Z578 76) u108 108)⟩,⟨Z1202,(R Z3969 u53 53),Z1202,Z1202⟩,Z1895,Z2626⟩,⟨⟨(R u71 Z729 71),Z3551,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1379,Z4060,Z1379,Z1379⟩,(R Z2063 u100 100),Z2764⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2889,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z937,Z3775,Z937,Z937⟩,⟨Z1550,Z4167,Z1550,Z1550⟩,Z2362⟩,⟨⟨(R u1 Z386 1),(R (R Z3232 u59 59) u64 64),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1074 6),Z3910,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1705,(R u57 Z2490 57)⟩,⟨⟨Z616,Z3386,Z616,Z616⟩,⟨(R u121 Z1251 121),Z3987,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u70 Z1935 70),Z2652⟩,⟨⟨(R u1 Z795 1),Z3591,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R u96 Z1412 96),Z4079,(R u96 Z1412 96),(R u96 Z1412 96)⟩,(R u44 Z2132 44),Z2786⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2907,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z972,Z3824,Z972,Z972⟩,Z1573,Z2385⟩,⟨⟨(R u76 Z450 76),Z3293,(R u76 Z450 76),(R u76 Z450 76)⟩,⟨(R u7 Z1116 7),(R Z3930 u53 53),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1749,Z2541⟩,⟨⟨(R u6 Z648 6),Z3446,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1293 u58 58),Z4007,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1971 7),Z2674⟩,⟨⟨(R u65 Z835 65),Z3635,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1454,(R Z4109 u100 100),Z1454,Z1454⟩,(R u44 Z2235 44),Z2806⟩⟩,⟨⟨⟨(R u7 Z294 7),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z995,Z3861,Z995,Z995⟩,(R u96 Z1624 96),(R u107 Z2419 107)⟩,⟨⟨(R u107 (R u76 Z504 76) 107),(R u96 Z3309 96),(R u107 (R u76 Z504 76) 107),(R u107 (R u76 Z504 76) 107)⟩,⟨(R u71 Z1155 71),Z3948,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1812,Z2583⟩,⟨⟨(R u7 Z691 7),Z3505,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1345 u59 59),Z4042,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z2011,Z2727⟩,⟨⟨Z875,Z3701,Z875,Z875⟩,⟨Z1481,(R Z4135 u53 53),Z1481,Z1481⟩,Z2304,Z2838⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2863,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z913,Z3754,Z913,Z913⟩,⟨(R u96 Z1519 96),Z4155,(R u96 Z1519 96),(R u96 Z1519 96)⟩,Z2343⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3198,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1051 u69 69),Z3895,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1659 1),Z2470⟩,⟨⟨Z584,Z3352,Z584,Z584⟩,⟨Z1216,Z3973,Z1216,Z1216⟩,(R Z1903 u69 69),Z2636⟩,⟨⟨Z739,Z3568,Z739,Z739⟩,⟨(R (R Z1400 u12 12) u32 32),(R Z4065 u100 100),(R (R Z1400 u12 12) u32 32),(R (R Z1400 u12 12) u32 32)⟩,(R u57 Z2081 57),Z2768⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2893,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z947,Z3782,Z947,Z947⟩,(R Z1558 u32 32),Z2367⟩,⟨⟨(R u65 Z402 65),(R Z3237 u59 59),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1089 70),(R Z3916 u100 100),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1716,(R u57 Z2503 57)⟩,⟨⟨Z625,Z3408,Z625,Z625⟩,⟨(R u121 Z1258 121),Z3993,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u70 Z1944 70),Z2656⟩,⟨⟨(R u1 Z804 1),Z3598,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1416,Z4084,Z1416,Z1416⟩,(R (R (R Z2166 u105 105) u108 108) u122 122),Z2791⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2911,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z976,Z3828,Z976,Z976⟩,Z1579,Z2396⟩,⟨⟨Z457,(R u96 Z3297 96),Z457,Z457⟩,⟨(R u7 Z1126 7),Z3934,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u107 Z1783 107),Z2553⟩,⟨⟨(R u70 Z661 70),Z3473,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1303,Z4011,Z1303,Z1303⟩,(R u7 Z1978 7),Z2680⟩,⟨⟨Z847,Z3645,Z847,Z847⟩,⟨Z1459,Z4114,Z1459,Z1459⟩,(R u44 (R (R Z2247 u12 12) u43 43) 44),Z2814⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R Z3101 u108 108) u122 122) u123 123),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1002,Z3866,Z1002,Z1002⟩,(R u96 Z1629 96),Z2424⟩,⟨⟨(R u107 Z513 107),Z3318,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨Z1170,Z3952,Z1170,Z1170⟩,Z1852,(R Z2591 u122 122)⟩,⟨⟨(R u7 Z700 7),Z3510,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1350,Z4046,Z1350,Z1350⟩,Z2023,Z2733⟩,⟨⟨Z882,Z3710,Z882,Z882⟩,⟨Z1490,Z4139,Z1490,Z1490⟩,(R (R Z2323 u105 105) u125 125),Z2843⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
