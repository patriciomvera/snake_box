import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2464015 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9298240007368016167084) (lf 155653) (lf 155653)) (node (lf 7084274890716363292816) (lf 13422362631) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 103916399583387) (lf 8265082710607389065360)) (node (node (lf 1679533) (lf 679987) (lf 1679533) (lf 1679533)) (node (lf 26940786647049) (lf 119858042454056) (lf 26940786647049) (lf 26940786647049)) (lf 1581121) (lf 14698496154)) (node (node (lf 117108525703317) (lf 3227927) (lf 117108525703317) (lf 117108525703317)) (node (lf 1433647) (lf 131956697071716) (lf 1433647) (lf 1433647)) (lf 125907840344261) (lf 1153045214564843680)) (node (node (lf 981886983952629915) (lf 3244381) (lf 981886983952629915) (lf 981886983952629915)) (lf 33538661720085) (lf 981897982156300482) (lf 132506789388457))) (node (node (node (lf 1597587) (lf 7449960527) (lf 1597587) (lf 1597587)) (node (lf 11208532131) (lf 16912449543) (lf 11208532131) (lf 11208532131)) (lf 68723570860061) (lf 46734814781461)) (node (node (lf 1695879) (lf 7449862207) (lf 1695879) (lf 1695879)) (node (lf 8560081976655523119240) (lf 12080578612) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197744801) (lf 68725718556749)) (node (node (lf 1253401) (lf 3162407) (lf 1253401) (lf 1253401)) (lf 12819226795) (lf 113812943986883) (lf 59930430971973)) (node (node (lf 12684861595) (lf 1089543) (lf 12684861595) (lf 12684861595)) (lf 1515687) (lf 14027432139) (lf 495454789460115498))) (node (node (node (lf 581639) (lf 62129722499121) (lf 581639) (lf 581639)) (node (lf 95119098552483) (lf 14630469649) (lf 95119098552483) (lf 95119098552483)) (lf 103916399665309) (lf 5570617367)) (node (node (lf 1812111379) (lf 3187075) (lf 1812111379) (lf 1812111379)) (node (lf 129205167038635) (lf 125357211287616) (lf 129205167038635) (lf 129205167038635)) (lf 5033730115) (lf 6376087631)) (node (node (lf 119307280507017) (lf 3178809) (lf 119307280507017) (lf 119307280507017)) (lf 91882494649641645491191824) (lf 119310502125705) (lf 129757741613220)) (node (node (lf 10805829787) (lf 13422362629) (lf 10805829787) (lf 10805829787)) (lf 66524816023577) (lf 7449862223) (lf 59930565189709))) (node (node (node (lf 630801) (lf 132507057856689) (lf 630801) (lf 630801)) (node (lf 2751782947) (lf 102264782405656) (lf 2751782947) (lf 2751782947)) (lf 9298023808193998979228) (lf 52233044189259)) (node (node (lf 46731190509587) (lf 3244301) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094042157) (lf 128657088397396) (lf 4094042157) (lf 4094042157)) (lf 55531042021443) (lf 53332622934048)) (node (node (lf 10404224882845128286226) (lf 3227973) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 8855301943827363070096) (lf 58829979639883) (lf 7584161833)) (node (node (lf 53328528777241) (lf 16912449541) (lf 53328528777241) (lf 53328528777241)) (lf 1531963) (lf 53331750395977) (lf 139104396091627)))) (node (node (node (node (lf 286727) (lf 9298240007367613317292) (lf 286727) (lf 286727)) (node (lf 8265006124671490523280) (lf 14630469639) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 855787295844155546) (lf 6107603027)) (node (node (lf 647185) (lf 8389492828) (lf 647185) (lf 647185)) (node (lf 3837174995301750325256) (lf 131952670539816) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 35738356162593) (lf 68725987057755)) (node (node (lf 7822122132367603810436) (lf 3244315) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449485359) (lf 15704457322) (lf 7449485359) (lf 7449485359)) (lf 8412634141899923931268) (lf 7181475939)) (node (node (lf 1946378261) (lf 3260777) (lf 1946378261) (lf 1946378261)) (lf 270245118056103956) (lf 1679437) (lf 131957033566376))) (node (node (node (lf 73733) (lf 909391) (lf 73733) (lf 73733)) (node (lf 1351717) (lf 11274616849) (lf 1351717) (lf 1351717)) (lf 68723839311917) (lf 46734747664404)) (node (node (lf 927837191354318982) (lf 7382745150) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1400875) (lf 116560715481146) (lf 1400875) (lf 1400875)) (lf 141300197728417) (lf 105181121531399715726917660)) (node (node (lf 18143619768329) (lf 3162411) (lf 18143619768329) (lf 18143619768329)) (lf 16040583343) (lf 1646665) (lf 486445941139456036)) (node (node (lf 846764701413228692) (lf 1089553) (lf 846764701413228692) (lf 846764701413228692)) (lf 1564823) (lf 15906513101) (lf 131407411765419))) (node (node (node (lf 1630343) (lf 508967238012370992) (lf 1630343) (lf 1630343)) (node (lf 125905692565667) (lf 15301640209) (lf 125905692565667) (lf 125905692565667)) (lf 106115557138605) (lf 5503500310)) (node (node (lf 3422740499) (lf 3252619) (lf 3422740499) (lf 3422740499)) (node (lf 129205167022243) (lf 138551351017536) (lf 129205167022243) (lf 129205167022243)) (lf 6644359235) (lf 123710025195727)) (node (node (lf 119307280490633) (lf 3309881) (lf 119307280490633) (lf 119307280490633)) (lf 132503030849709) (lf 128107668906181) (lf 60480119652422)) (node (node (lf 10671579287) (lf 14630469637) (lf 10671579287) (lf 10671579287)) (lf 11511308769138242289688) (lf 14966989007) (lf 68727060930661))) (node (node (node (lf 368669) (lf 141303419314385) (lf 368669) (lf 368669)) (node (lf 96218610196643) (lf 119856968712216) (lf 96218610196643) (lf 96218610196643)) (lf 4362592287) (lf 52232909905995)) (node (node (lf 46732801155093) (lf 3162383) (lf 46732801155093) (lf 46732801155093)) (node (lf 7315365933) (lf 123159932829786) (lf 7315365933) (lf 7315365933)) (lf 55531042086981) (lf 123710025179345)) (node (node (lf 87421711769747) (lf 3162443) (lf 87421711769747) (lf 87421711769747)) (lf 3959840803) (lf 12175328519692063703115) (lf 66528037642341)) (node (node (lf 87046200935750735069642768) (lf 1105937) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 33539064487979) (lf 101553310987325458780586000) (lf 130307900350669)))) (node (node (node (node (lf 9518817198302440767492) (lf 62129856929871) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3422855203) (lf 15301640199) (lf 3422855203) (lf 3422855203)) (lf 35738222026805) (lf 745555)) (node (node (lf 647199) (lf 68726725247036) (lf 647199) (lf 647199)) (node (lf 128104447402149) (lf 105565196386356) (lf 128104447402149) (lf 128104447402149)) (lf 292768064666468384) (lf 51133398294557)) (node (node (lf 2080579607) (lf 3244321) (lf 2080579607) (lf 2080579607)) (node (lf 4228243495) (lf 16912449656) (lf 4228243495) (lf 4228243495)) (lf 1630279) (lf 811075)) (node (node (lf 4093911069) (lf 3309933) (lf 4093911069) (lf 4093911069)) (lf 103915996881045) (lf 7315497035) (lf 61030211084363))) (node (node (node (lf 1122437) (lf 131957436268750) (lf 1122437) (lf 1122437)) (node (lf 29140078370853) (lf 12482723857) (lf 29140078370853) (lf 29140078370853)) (lf 95507501207548606221221916) (lf 14497259716)) (node (node (lf 401425) (lf 141304224686273) (lf 401425) (lf 401425)) (node (lf 58827831861283) (lf 128655343566906) (lf 58827831861283) (lf 58827831861283)) (lf 7121298999747529801888) (lf 6510338139)) (node (node (lf 252219172996694036) (lf 3178801) (lf 252219172996694036) (lf 252219172996694036)) (lf 62125695688745) (lf 44535120437257) (lf 130307766132933)) (node (node (lf 6375612447) (lf 11274616837) (lf 6375612447) (lf 6375612447)) (lf 35737953542185) (lf 5436465223) (lf 129758144315562))) (node (node (node (lf 79791760533807327459983364) (lf 132507192107185) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 125906229469349) (lf 16107044881) (lf 125906229469349) (lf 125906229469349)) (lf 139101174472861) (lf 123709622493337)) (node (node (lf 3025491222364862709779) (lf 3326211) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 1053944578930204834) (lf 125357748158536) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 13624713411) (lf 123160269275294)) (node (node (lf 7969822190145161576596) (lf 3162431) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106114751766697) (lf 8560262142083443769540) (lf 60479716769830)) (node (node (lf 14966579351) (lf 15301640197) (lf 14966579351) (lf 14966579351)) (lf 12953526441) (lf 16040714443) (lf 68727060930605))) (node (node (node (lf 1286289) (lf 9445818464107210014928) (lf 1286289) (lf 1286289)) (node (lf 783718705347707014) (lf 131951596797976) (lf 783718705347707014) (lf 783718705347707014)) (lf 12953575611) (lf 423388948615217178)) (node (node (lf 83418980840616371454885892) (lf 3293455) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 15906218155) (lf 14630715482) (lf 15906218155) (lf 15906218155)) (lf 97926681115943859833552900) (lf 123710025113761)) (node (node (lf 120407060603027) (lf 3342667) (lf 120407060603027) (lf 120407060603027)) (lf 33538930286643) (lf 129206509478091) (lf 66527500738601)) (node (node (lf 123705863954589) (lf 11274616839) (lf 123705863954589) (lf 123705863954589)) (lf 34638576050203) (lf 123709085573325) (lf 139104396091621)))) (node (node (node (node (lf 1204359) (lf 7584210991) (lf 1204359) (lf 1204359)) (node (lf 6644097059) (lf 16107044871) (lf 6644097059) (lf 6644097059)) (lf 33539064504365) (lf 6107586579)) (node (node (lf 1433745) (lf 17181941948) (lf 1433745) (lf 1433745)) (node (lf 128105521160357) (lf 123157382692916) (lf 128105521160357) (lf 128105521160357)) (lf 141300197744829) (lf 68725987057749)) (node (node (lf 10268893331) (lf 3178789) (lf 10268893331) (lf 10268893331)) (lf 11879702695) (lf 5302198343) (lf 1876069)) (node (node (lf 6241624093) (lf 3187075) (lf 6241624093) (lf 6241624093)) (lf 101167217803412) (lf 6241755205) (lf 495455339820105802))) (node (node (node (lf 1105927) (lf 1974385) (lf 1105927) (lf 1105927)) (node (lf 88253503491431971867082756) (lf 13422362641) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115557187757) (lf 14295793812)) (node (node (lf 1450129) (lf 141304157569216) (lf 1450129) (lf 1450129)) (node (lf 102816082665643) (lf 109964048269376) (lf 102816082665643) (lf 102816082665643)) (lf 9445602264933327044768) (lf 6510338127)) (node (node (lf 88520954929301) (lf 3195187) (lf 88520954929301) (lf 88520954929301)) (lf 62126769446957) (lf 468418346611146760) (lf 129757943210180)) (node (node (lf 4228112407) (lf 12482723845) (lf 4228112407) (lf 4228112407)) (lf 66524279119913) (lf 6375989323) (lf 68727060930667))) (node (node (node (lf 7379382255801213173892) (lf 141303419363537) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8412526037914533249156) (lf 16912449553) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 9298023808194401697964) (lf 123159866671256)) (node (node (lf 84672462880915) (lf 3227913) (lf 84672462880915) (lf 84672462880915)) (node (lf 3020251173) (lf 138551887888456) (lf 3020251173) (lf 3020251173)) (lf 46734143692867) (lf 53332690051105)) (node (node (lf 1269787) (lf 3309887) (lf 1269787) (lf 1269787)) (lf 7084346957107568115856) (lf 8560262142083443769480) (lf 7047258185)) (node (node (lf 35736342749209) (lf 16107044869) (lf 35736342749209) (lf 35736342749209)) (lf 106115288703129) (lf 8781650092566125297862) (lf 110016382146554406048989228))) (node (node (node (lf 1417349) (lf 9445818464106941382832) (lf 1417349) (lf 1417349)) (node (lf 22542605918217) (lf 102265856147496) (lf 22542605918217) (lf 22542605918217)) (lf 12953575583) (lf 14899962058)) (node (node (lf 99516339626131) (lf 3227925) (lf 99516339626131) (lf 99516339626131)) (node (lf 12684992677) (lf 131956428636256) (lf 12684992677) (lf 12684992677)) (lf 117111747289283) (lf 141302345441441)) (node (node (lf 120409073901723) (lf 3293521) (lf 120409073901723) (lf 120409073901723)) (lf 33538661834773) (lf 120410416439491) (lf 62129453998121)) (node (node (lf 106113677893785) (lf 12482723847) (lf 106113677893785) (lf 106113677893785)) (lf 270248416591036442) (lf 123709085556937) (lf 139104396091565))))) (node (node (node (node (node (lf 286725) (lf 8855504637150434525356) (lf 286725) (lf 286725)) (node (lf 8264866511433774596240) (lf 13422878792) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 105015911211163) (lf 8855378520966094717072)) (node (node (lf 918828892453732484) (lf 6577340466) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 2066251531580122365960) (lf 123156577386536) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 35738356260913) (lf 122060489179290)) (node (node (lf 117110136316053) (lf 3277079) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288719403) (lf 15301804132) (lf 3288719403) (lf 3288719403)) (lf 125908377215173) (lf 9445746397715736690848)) (node (node (lf 981886983818403986) (lf 3277149) (lf 981886983818403986) (lf 981886983818403986)) (lf 270246767524986916) (lf 1053955576194228418) (lf 128108474212521))) (node (node (node (lf 1597603) (lf 7449960495) (lf 1597603) (lf 1597603)) (node (lf 11476967587) (lf 16912539772) (lf 11476967587) (lf 11476967587)) (lf 35738221977645) (lf 51132995510293)) (node (node (lf 1433759) (lf 901214) (lf 1433759) (lf 1433759)) (node (lf 8560118005452542083208) (lf 138550545711156) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197728441) (lf 68725718556701)) (node (node (lf 18143619768341) (lf 3211559) (lf 18143619768341) (lf 18143619768341)) (lf 16040452267) (lf 109964519030918) (lf 59930430971941)) (node (node (lf 10805813397) (lf 1106053) (lf 10805813397) (lf 10805813397)) (lf 1515671) (lf 13758980293) (lf 131407546245323))) (node (node (node (lf 1122439) (lf 508967238281003088) (lf 1122439) (lf 1122439)) (node (lf 99517145063587) (lf 14630920282) (lf 99517145063587) (lf 99517145063587)) (lf 139100906021045) (lf 6375923735)) (node (node (lf 3422724115) (lf 3195139) (lf 3422724115) (lf 3422724115)) (node (lf 102816082649251) (lf 128655746220096) (lf 102816082649251) (lf 102816082649251)) (lf 5570601027) (lf 6376087583)) (node (node (lf 88520954912905) (lf 3211577) (lf 88520954912905) (lf 88520954912905)) (lf 91882494649641645356941328) (lf 119311039013061) (lf 7449944135)) (node (node (lf 10805829783) (lf 13422862408) (lf 10805829783) (lf 10805829783)) (lf 66524279021593) (lf 4058707078566841499718) (lf 59930565189677))) (node (node (node (lf 237573) (lf 141303419347153) (lf 237573) (lf 237573)) (node (lf 3154452519) (lf 105563317338136) (lf 3154452519) (lf 3154452519)) (lf 1564735) (lf 52233044189211)) (node (node (lf 46732801122323) (lf 3260685) (lf 46732801122323) (lf 46732801122323)) (node (lf 7315267629) (lf 131955623329876) (lf 7315267629) (lf 7315267629)) (lf 46734412161093) (lf 436900847076114464)) (node (node (lf 10404368998033204142098) (lf 3260741) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3959857203) (lf 58829979607107) (lf 8121032777)) (node (node (lf 53330676293661) (lf 16912523388) (lf 53330676293661) (lf 53330676293661)) (lf 34638710399027) (lf 62127843418185) (lf 132507057873101)))) (node (node (node (node (lf 286739) (lf 1957999) (lf 286739) (lf 286739)) (node (lf 1335331) (lf 14630838362) (lf 1335331) (lf 1335331)) (lf 103366643761306) (lf 5704933443)) (node (node (lf 253959) (lf 8389492796) (lf 253959) (lf 253959)) (node (lf 3837174995301750308872) (lf 11275272232) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 35738221944865) (lf 53332555816989)) (node (node (lf 7822230220957683957892) (lf 3277083) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3154468903) (lf 138554169589866) (lf 3154468903) (lf 3154468903)) (lf 8412670170696942895236) (lf 6778806339)) (node (node (lf 4093878299) (lf 3178861) (lf 4093878299) (lf 4093878299)) (lf 270246767524872212) (lf 5436448843) (lf 128108407095464))) (node (node (node (lf 172037) (lf 909359) (lf 172037) (lf 172037)) (node (lf 29139809902627) (lf 11275477032) (lf 29139809902627) (lf 29139809902627)) (lf 68723839311901) (lf 414377900465750036)) (node (node (lf 1187857) (lf 7382745150) (lf 1187857) (lf 1187857)) (node (lf 58827026571307) (lf 119859250413626) (lf 58827026571307) (lf 58827026571307)) (lf 106115288670369) (lf 105181121517887267174711324)) (node (node (lf 31337759301641) (lf 3195179) (lf 31337759301641) (lf 31337759301641)) (lf 8781505959783715651750) (lf 44535120453701) (lf 468429893160960036)) (node (node (lf 1302559) (lf 1187973) (lf 1302559) (lf 1302559)) (lf 1368215) (lf 15906480325) (lf 130857723322570))) (node (node (node (lf 1122313) (lf 508966138500743216) (lf 1122313) (lf 1122313)) (node (lf 125906229436579) (lf 15302008932) (lf 125906229436579) (lf 125906229436579)) (lf 106115557138589) (lf 6308806678)) (node (node (lf 5570224147) (lf 3260675) (lf 5570224147) (lf 5570224147)) (node (lf 837765199746654370) (lf 116561655005256) (lf 837765199746654370) (lf 837765199746654370)) (lf 5570650179) (lf 123710025195679)) (node (node (lf 119309428007061) (lf 3178813) (lf 119309428007061) (lf 119309428007061)) (lf 106114751783081) (lf 128106595131529) (lf 60480119652390)) (node (node (lf 12819095707) (lf 14630821978) (lf 12819095707) (lf 12819095707)) (lf 12953526453) (lf 16040730831) (lf 62129722662989))) (node (node (node (lf 630813) (lf 141303419314353) (lf 630813) (lf 630813)) (node (lf 11342766243) (lf 123155503644696) (lf 11342766243) (lf 11342766243)) (lf 4228341807) (lf 52232909905947)) (node (node (lf 46732801187861) (lf 3211535) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879686315) (lf 125358956118106) (lf 11879686315) (lf 11879686315)) (lf 97926090784102505085681668) (lf 141302345490649)) (node (node (lf 102815008792731) (lf 3195211) (lf 102815008792731) (lf 102815008792731)) (lf 3959840787) (lf 12175328519692063694914) (lf 62129454227529)) (node (node (lf 87046201075363972919820304) (lf 1187975) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 33539064487963) (lf 101553901283135817486237712) (lf 130307900350637)))) (node (node (node (node (lf 1204357) (lf 62129856929839) (lf 1204357) (lf 1204357)) (node (lf 6644080675) (lf 15301927012) (lf 6644080675) (lf 6644080675)) (lf 35738222026797) (lf 680003)) (node (node (lf 647215) (lf 141304224653501) (lf 647215) (lf 647215)) (node (lf 128104984289447) (lf 109963242962996) (lf 128104984289447) (lf 128104984289447)) (lf 292768064398032928) (lf 68725718605901)) (node (node (lf 2080563219) (lf 3277089) (lf 2080563219) (lf 2080563219)) (lf 7449468967) (lf 4899528771) (lf 811043)) (node (node (lf 6241394717) (lf 3342701) (lf 6241394717) (lf 6241394717)) (lf 846777897163456660) (lf 5436448837) (lf 61030211084331))) (node (node (node (lf 1220741) (lf 131957436268718) (lf 1220741) (lf 1220741)) (node (lf 55528357437477) (lf 12483436602) (lf 55528357437477) (lf 55528357437477)) (lf 95509714830349899919622172) (lf 118761551593620)) (node (node (lf 663569) (lf 141304224555201) (lf 663569) (lf 663569)) (node (lf 10994520702001000833058) (lf 131953878499386) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9445602264933595545776) (lf 6510338127)) (node (node (lf 252215324504653832) (lf 3211569) (lf 252215324504653832) (lf 252215324504653832)) (lf 62126769446959) (lf 468418346611163204) (lf 130307766132901)) (node (node (lf 2080595991) (lf 11275378728) (lf 2080595991) (lf 2080595991)) (lf 35737953542169) (lf 6376005711) (lf 130857655943338))) (node (node (node (lf 79791760605864921497911300) (lf 141303419363561) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 125906229502117) (lf 16107315312) (lf 125906229502117) (lf 125906229502117)) (lf 139100905971885) (lf 119311307448473)) (node (node (lf 10134659219) (lf 3350935) (lf 10134659219) (lf 10134659219)) (node (lf 1053944579064422562) (lf 128656283091016) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 13624729795) (lf 122610177917086)) (node (node (lf 7969822186296669536392) (lf 3211583) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 132503030833321) (lf 7969930299079227113608) (lf 1908841)) (node (node (lf 14966841503) (lf 15301910628) (lf 14966841503) (lf 14966841503)) (lf 12953526425) (lf 14966972615) (lf 68726792429645))) (node (node (node (lf 1417361) (lf 9445818464107210014896) (lf 1417361) (lf 1417361)) (node (lf 1384489) (lf 10201530392) (lf 1384489) (lf 1384489)) (lf 106115691405487) (lf 414381199000682522)) (node (node (lf 86321931657363) (lf 3326223) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879686309) (lf 138553095848026) (lf 11879686309) (lf 11879686309)) (lf 112713432342723) (lf 141302345490593)) (node (node (lf 120409073885339) (lf 3178833) (lf 120409073885339) (lf 120409073885339)) (lf 31339638579237) (lf 120410282221763) (lf 57731139051561)) (node (node (lf 106113677910169) (lf 11275395112) (lf 106113677910169) (lf 106113677910169)) (lf 279256166205636650) (lf 123709085573321) (lf 132507057823949)))) (node (node (node (node (lf 1335431) (lf 7584211023) (lf 1335431) (lf 1335431)) (node (lf 3422904355) (lf 16107233392) (lf 3422904355) (lf 3422904355)) (lf 33539064504349) (lf 1744981)) (node (node (lf 1695889) (lf 140754468831420) (lf 1695889) (lf 1695889)) (node (lf 128105521225897) (lf 125356405981236) (lf 128105521225897) (lf 128105521225897)) (lf 141300197744825) (lf 53332555767837)) (node (node (lf 10671562903) (lf 3195173) (lf 10671562903) (lf 10671562903)) (lf 12819243183) (lf 598087) (lf 59930162520133)) (node (node (lf 3394471143134332141588) (lf 3219847) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 103366241058964) (lf 7315497029) (lf 495455339820105770))) (node (node (node (lf 73735) (lf 62129856946257) (lf 73735) (lf 73735)) (node (lf 88255274378863047984037892) (lf 13422960712) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115557187741) (lf 118761551593620)) (node (node (lf 1712273) (lf 141304157438144) (lf 1712273) (lf 1712273)) (node (lf 129204361732267) (lf 116561118134336) (lf 129204361732267) (lf 129204361732267)) (lf 9445602263833815416992) (lf 6510338079)) (node (node (lf 119307280507029) (lf 3227955) (lf 119307280507029) (lf 119307280507029)) (lf 62126769446953) (lf 119310502125765) (lf 129757943210148)) (node (node (lf 6375596055) (lf 12483338298) (lf 6375596055) (lf 6375596055)) (lf 66524279119897) (lf 7449731147) (lf 62129722712141))) (node (node (node (lf 7379454313395251101828) (lf 132507191877809) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8412526040113556504708) (lf 16912621692) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9298023808194401697948) (lf 119311240331416)) (node (node (lf 1220629) (lf 3326217) (lf 1220629) (lf 1220629)) (node (lf 4094009387) (lf 119860995244116) (lf 4094009387) (lf 4094009387)) (lf 55530236715075) (lf 53332689952801)) (node (node (lf 50031738724379) (lf 3350935) (lf 50031738724379) (lf 50031738724379)) (lf 8855234388183685070992) (lf 8560262142083443753096) (lf 7047258153)) (node (node (lf 53328528793625) (lf 16107217008) (lf 53328528793625) (lf 53328528793625)) (lf 101716973658265) (lf 1712209) (lf 110016824881924623630434348))) (node (node (node (lf 1679493) (lf 9445818463007429755056) (lf 1679493) (lf 1679493)) (node (lf 26940786663433) (lf 105564391079976) (lf 26940786663433) (lf 26940786663433)) (lf 12819325103) (lf 122060489179290)) (node (node (lf 117108525670547) (lf 3277077) (lf 117108525670547) (lf 117108525670547)) (node (lf 15906218149) (lf 15033368672) (lf 15906218149) (lf 15906218149)) (lf 125907840311491) (lf 1153045214564909264)) (node (node (lf 120409073868947) (lf 3342673) (lf 120409073868947) (lf 120409073868947)) (lf 29140480991253) (lf 129206509461699) (lf 66527500509225)) (node (node (lf 123705863938201) (lf 12483354682) (lf 123705863938201) (lf 123705863938201)) (lf 279255615845777434) (lf 132505178579145) (lf 139104127590605))))) (node (node (node (node (node (lf 548869) (lf 9298240007368015970476) (lf 548869) (lf 548869)) (node (lf 8265006124671624773776) (lf 14227767303) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 104466222637226) (lf 8855446076609906966672)) (node (node (lf 253969) (lf 2072701) (lf 253969) (lf 253969)) (node (lf 3837174995301750325284) (lf 125355600674856) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 35738356260897) (lf 53332555817045)) (node (node (lf 117110136348821) (lf 3162395) (lf 117110136348821) (lf 117110136348821)) (node (lf 3288719399) (lf 138553766936676) (lf 3288719399) (lf 3288719399)) (lf 125908377247941) (lf 1153045214162190496)) (node (node (lf 1286173) (lf 3342685) (lf 1286173) (lf 1286173)) (lf 270246767524986900) (lf 1053962173398221003) (lf 132506789159081))) (node (node (node (lf 873787397950718084) (lf 7449960527) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11476983971) (lf 10200743953) (lf 11476983971) (lf 11476983971)) (lf 35738221977629) (lf 50583239802948)) (node (node (lf 1695903) (lf 901182) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034123400) (lf 105565599039546) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115557105825) (lf 105180088500219139439820828)) (node (node (lf 13745439023113) (lf 3227943) (lf 13745439023113) (lf 13745439023113)) (lf 12819226791) (lf 113263121064070) (lf 59930162274341)) (node (node (lf 12684894365) (lf 139269) (lf 12684894365) (lf 12684894365)) (lf 12819161239) (lf 15906480331) (lf 131407546245291))) (node (node (node (lf 1237127) (lf 508967238281003056) (lf 1237127) (lf 1237127)) (node (lf 125905424130211) (lf 15033171985) (lf 125905424130211) (lf 125905424130211)) (lf 139100906021037) (lf 6308905030)) (node (node (lf 5570207763) (lf 3219847) (lf 5570207763) (lf 5570207763)) (node (lf 129204361715875) (lf 131954281152576) (lf 129204361715875) (lf 129204361715875)) (lf 6644342851) (lf 778319)) (node (node (lf 101715631349909) (lf 3227961) (lf 101715631349909) (lf 101715631349909)) (lf 97318524526761) (lf 128107132035269) (lf 7449894983)) (node (node (lf 12819112095) (lf 14227767301) (lf 12819112095) (lf 12819112095)) (lf 11511056563710483300376) (lf 14027448523) (lf 68726792478797))) (node (node (node (lf 368645) (lf 141303419347121) (lf 368645) (lf 368645)) (node (lf 3154436131) (lf 109961363914776) (lf 3154436131) (lf 3154436131)) (lf 4362592315) (lf 51133398278219)) (node (node (lf 29139004497941) (lf 3293453) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094009381) (lf 14228062292) (lf 4094009381) (lf 4094009381)) (lf 55530505183301) (lf 53332622835744)) (node (node (lf 10404369013426501156891) (lf 3293509) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 3557187619) (lf 12175256455500821782594) (lf 8121032745)) (node (node (lf 53330676293657) (lf 139271) (lf 53330676293657) (lf 53330676293657)) (lf 34638710399019) (lf 62128917192781) (lf 132507057873069)))) (node (node (node (node (lf 548883) (lf 7584211051) (lf 548883) (lf 548883)) (node (lf 2617548835) (lf 15033171975) (lf 2617548835) (lf 2617548835)) (lf 104466155389082) (lf 5704933395)) (node (node (lf 647175) (lf 8389361724) (lf 647175) (lf 647175)) (node (lf 97318121824421) (lf 138549740404776) (lf 97318121824421) (lf 97318121824421)) (lf 292768064666533936) (lf 51133398294605)) (node (node (lf 1237015) (lf 3178785) (lf 1237015) (lf 1237015)) (node (lf 4228243499) (lf 16107110512) (lf 4228243499) (lf 4228243499)) (lf 8412670172895966150788) (lf 6778806307)) (node (node (lf 6241361947) (lf 3195245) (lf 6241361947) (lf 6241361947)) (lf 103916265447589) (lf 5167996997) (lf 131957033337000))) (node (node (node (lf 303109) (lf 132507192090831) (lf 303109) (lf 303109)) (node (lf 55528088969251) (lf 12080021521) (lf 55528088969251) (lf 55528088969251)) (lf 68723570810925) (lf 50583239688212)) (node (node (lf 139273) (lf 7382745150) (lf 139273) (lf 139273)) (node (lf 58827831877675) (lf 123157785346106) (lf 58827831877675) (lf 58827831877675)) (lf 141300197695649) (lf 1826911)) (node (node (lf 18143619751945) (lf 3244331) (lf 18143619751945) (lf 18143619751945)) (lf 1450033) (lf 40136939708425) (lf 486444291670442020)) (node (node (lf 2214846487) (lf 10200743941) (lf 2214846487) (lf 2214846487)) (lf 104465954029718) (lf 1062963875027697860) (lf 130857723322538))) (node (node (node (lf 40134926082057) (lf 141303419363565) (lf 40134926082057) (lf 40134926082057)) (node (lf 99517413531813) (lf 15704342545) (lf 99517413531813) (lf 99517413531813)) (lf 139101174472885) (lf 51682550005782)) (node (node (lf 3422773267) (lf 3285391) (lf 3422773267) (lf 3422773267)) (node (lf 1053937981860438178) (lf 119860189937736) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 3615931174303144902723) (lf 123160269373646)) (node (node (lf 6789122479188201341064) (lf 3277117) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 132503030849705) (lf 128107668971721) (lf 57181181886502)) (node (node (lf 14966579355) (lf 15033171973) (lf 14966579355) (lf 14966579355)) (lf 12416622761) (lf 13893198023) (lf 62129722662957))) (node (node (node (lf 630829) (lf 132506789224625) (lf 630829) (lf 630829)) (node (lf 11745435815) (lf 125354526933016) (lf 11745435815) (lf 11745435815)) (lf 4228341791) (lf 423388948615282762)) (node (node (lf 83417800140907063963435012) (lf 3244303) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11611234469) (lf 128657491050586) (lf 11611234469) (lf 11611234469)) (lf 97926681079912863791333380) (lf 123710025179297)) (node (node (lf 120407194837147) (lf 3244363) (lf 120407194837147) (lf 120407194837147)) (lf 11289668610479358230546) (lf 113813212455107) (lf 62129454227497)) (node (node (lf 88521357631641) (lf 10200743943) (lf 88521357631641) (lf 88521357631641)) (lf 34638576115755) (lf 101553901350691461298487312) (lf 139104127639757)))) (node (node (node (node (lf 1335429) (lf 925807) (lf 1335429) (lf 1335429)) (node (lf 2886000675) (lf 15704342535) (lf 2886000675) (lf 2886000675)) (lf 35738222026781) (lf 679955)) (node (node (lf 9961593105864873607174) (lf 17181941996) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128105521160359) (lf 116560312827956) (lf 128105521160359) (lf 128105521160359)) (lf 292766964886405152) (lf 68725718605853)) (node (node (lf 10256524826167014998022) (lf 3293473) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 7449600047) (lf 4899528771) (lf 7181459523)) (node (node (lf 4093878293) (lf 3285391) (lf 4093878293) (lf 4093878293)) (lf 103366442524836) (lf 6241787981) (lf 59930565173323))) (node (node (node (lf 1351813) (lf 131957436039342) (lf 1351813) (lf 1351813)) (node (lf 55528894308389) (lf 12885426193) (lf 55528894308389) (lf 55528894308389)) (lf 95509714816837451367415836) (lf 14497259668)) (node (node (lf 1187977) (lf 141303419248833) (lf 1187977) (lf 1187977)) (node (lf 10994736874783114616866) (lf 12483231802) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9445602264933595545760) (lf 794719)) (node (node (lf 252219172996694024) (lf 3309873) (lf 252219172996694024) (lf 252219172996694024)) (lf 35737416605737) (lf 468414498119122952) (lf 128108474179749)) (node (node (lf 4228112411) (lf 12080021509) (lf 4228112411) (lf 4228112411)) (lf 66524816023605) (lf 7449747535) (lf 1941613))) (node (node (node (lf 110512261243017) (lf 132507192074449) (lf 110512261243017) (lf 110512261243017)) (node (lf 6641602578041397330052) (lf 983057) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139100905971869) (lf 123709622395033)) (node (node (lf 10403094675) (lf 3178761) (lf 10403094675) (lf 10403094675)) (node (lf 1417261) (lf 131954818023496) (lf 1417261) (lf 1417261)) (lf 111063963566275) (lf 1843297)) (node (node (lf 7969822190145161576584) (lf 3244351) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 132504104607917) (lf 8560226109437932765320) (lf 7584161893)) (node (node (lf 8191210140627843104918) (lf 15704342533) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12416524441) (lf 16040714439) (lf 68726792429613))) (node (node (node (lf 1679505) (lf 8892402629997261095088) (lf 1679505) (lf 1679505)) (node (lf 26940786663461) (lf 138548666662936) (lf 26940786663461) (lf 26940786663461)) (lf 106115691405471) (lf 423388398255423514)) (node (node (lf 99516071190675) (lf 3178773) (lf 99516071190675) (lf 99516071190675)) (node (lf 12685025453) (lf 125359358771296) (lf 12685025453) (lf 12685025453)) (lf 117111478853827) (lf 141302345441489)) (node (node (lf 102815008776339) (lf 3211601) (lf 102815008776339) (lf 102815008776339)) (lf 31339638579221) (lf 129206375243971) (lf 66528037642313)) (node (node (lf 123705863954585) (lf 12080021511) (lf 123705863954585) (lf 123705863954585)) (lf 279256166205636634) (lf 132505178595529) (lf 132507057823917)))) (node (node (node (node (lf 1597575) (lf 7584210991) (lf 1597575) (lf 1597575)) (node (lf 6644129827) (lf 983047) (lf 6644129827) (lf 6644129827)) (lf 68723570860085) (lf 51132995625029)) (node (node (lf 1302663) (lf 16980476092) (lf 1302663) (lf 1302663)) (node (lf 6789194545579406164104) (lf 128654940913716) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691323553) (lf 68725987057741)) (node (node (lf 10671546515) (lf 3227941) (lf 10671546515) (lf 10671546515)) (lf 16040468655) (lf 581699) (lf 59930162520101)) (node (node (lf 10805813403) (lf 57349) (lf 10805813403) (lf 10805813403)) (lf 846777897163456660) (lf 7315628109) (lf 495455339819909162))) (node (node (node (lf 188423) (lf 62129856946225) (lf 188423) (lf 188423)) (node (lf 88255274414894044026257412) (lf 14227767313) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 139101174472891) (lf 6376022087)) (node (node (lf 1204243) (lf 141303352131776) (lf 1204243) (lf 1204243)) (node (lf 102815948431523) (lf 119859653066816) (lf 102815948431523) (lf 102815948431523)) (lf 1597507) (lf 778331)) (node (node (lf 88520954929289) (lf 3277107) (lf 88520954929289) (lf 88520954929289)) (lf 91880723694654925561987088) (lf 128106595147973) (lf 1062977070777794724)) (node (node (lf 6375858207) (lf 12885426181) (lf 6375858207) (lf 6375858207)) (lf 35737953443865) (lf 6375989319) (lf 62129722712109))) (node (node (node (lf 237585) (lf 141303419347177) (lf 237585) (lf 237585)) (node (lf 8412526040113757855876) (lf 92369177608216) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 9298023808194401632412) (lf 123159866572952)) (node (node (lf 29138736029715) (lf 3178765) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315234859) (lf 123159530176596) (lf 7315234859) (lf 7315234859)) (lf 46734412128323) (lf 53332555735073)) (node (node (lf 50031738740763) (lf 3178821) (lf 50031738740763) (lf 50031738740763)) (lf 8855301943827497320592) (lf 1663051) (lf 8121098345)) (node (node (lf 53330676293663) (lf 983045) (lf 53330676293663) (lf 53330676293663)) (lf 106115288604825) (lf 53331750412361) (lf 110016824868412175078228012))) (node (node (node (lf 1417373) (lf 811091) (lf 1417373) (lf 1417373)) (node (lf 57727649128487) (lf 109962437656616) (lf 57727649128487) (lf 57727649128487)) (lf 12819325087) (lf 14899962010)) (node (node (lf 117110136283283) (lf 3162391) (lf 117110136283283) (lf 117110136283283)) (node (lf 15906349229) (lf 138553498501216) (lf 15906349229) (lf 15906349229)) (lf 125908377182403) (lf 1013431976446263456)) (node (node (lf 837756402579759250) (lf 3178845) (lf 837756402579759250) (lf 837756402579759250)) (lf 33538930286629) (lf 129207314800843) (lf 108807751488355205353373736)) (node (node (lf 123708011454621) (lf 12885426183) (lf 123708011454621) (lf 123708011454621)) (lf 105016045559979) (lf 132506252353741) (lf 139104127590573))))) (node (node (node (node (node (lf 155655) (lf 9298226494919463764140) (lf 155655) (lf 155655)) (node (lf 8265006124671624741008) (lf 14228185172) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 104466222637210) (lf 696403)) (node (node (lf 385041) (lf 68726792364093) (lf 385041) (lf 385041)) (node (lf 3837174991453258285064) (lf 128654135607336) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 35738356228129) (lf 53332555817037)) (node (node (lf 6641530511650192507012) (lf 3195163) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4228259887) (lf 131957099724906) (lf 4228259887) (lf 4228259887)) (lf 7822338331541218279556) (lf 827491)) (node (node (lf 2214830107) (lf 3318163) (lf 2214830107) (lf 2214830107)) (lf 252230719546621972) (lf 1053962173398212802) (lf 131957033566408))) (node (node (node (lf 1089541) (lf 7449960495) (lf 1089541) (lf 1089541)) (node (lf 93469629776035) (lf 10201735192) (lf 93469629776035) (lf 93469629776035)) (lf 68723839311925) (lf 50583239802900)) (node (node (lf 1695919) (lf 770110) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034107016) (lf 109963645616186) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197728433) (lf 105181121531399715726983196)) (node (node (lf 31337759301653) (lf 3309863) (lf 31337759301653) (lf 31337759301653)) (lf 16040452263) (lf 113263053914246) (lf 486445941139456068)) (node (node (lf 12684861589) (lf 1187845) (lf 12684861589) (lf 12684861589)) (lf 1564839) (lf 14027432133) (lf 130307900137643))) (node (node (node (lf 1368199) (lf 508967238280806448) (lf 1368199) (lf 1368199)) (node (lf 99517413499043) (lf 15033573472) (lf 99517413499043) (lf 99517413499043)) (lf 139100906021021) (lf 6308904982)) (node (node (lf 1812127763) (lf 3227907) (lf 1812127763) (lf 1812127763)) (node (lf 129205167055019) (lf 12885884992) (lf 129205167055019) (lf 129205167055019)) (lf 5033746499) (lf 778271)) (node (node (lf 119307817394325) (lf 3277113) (lf 119307817394325) (lf 119307817394325)) (lf 106114751783085) (lf 114912455598217) (lf 7449665575)) (node (node (lf 14966595743) (lf 14228168788) (lf 14966595743) (lf 14966595743)) (lf 11511308765289616048152) (lf 14027448519) (lf 68726792478765))) (node (node (node (lf 630789) (lf 132507057660081) (lf 630789) (lf 630789)) (node (lf 10846892702916925472774) (lf 116558433779736) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 4362592303) (lf 51133398278171)) (node (node (lf 46731190542357) (lf 3326221) (lf 46731190542357) (lf 46731190542357)) (node (lf 7315234853) (lf 138552693194836) (lf 7315234853) (lf 7315234853)) (lf 55531042054213) (lf 53332488618016)) (node (node (lf 10404369013426366930962) (lf 3342661) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 3557187603) (lf 12175328513094859710530) (lf 7047028777)) (node (node (lf 87045020344130017658339344) (lf 1187847) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 34638710399003) (lf 62128917192777) (lf 139104127639781)))) (node (node (node (node (lf 548899) (lf 7584211051) (lf 548899) (lf 548899)) (node (lf 2885984291) (lf 15033491552) (lf 2885984291) (lf 2885984291)) (lf 1548349) (lf 6107586627)) (node (node (lf 385055) (lf 68726725247036) (lf 385055) (lf 385055)) (node (lf 92919941079177) (lf 102266661453876) (lf 92919941079177) (lf 92919941079177)) (lf 292768064666533920) (lf 68725718605909)) (node (node (lf 1677910035) (lf 3211553) (lf 1677910035) (lf 1677910035)) (node (lf 7449468971) (lf 138554572243056) (lf 7449468971) (lf 7449468971)) (lf 8412670172896167501956) (lf 876643)) (node (node (lf 2214830101) (lf 3244397) (lf 2214830101) (lf 2214830101)) (lf 103916265447573) (lf 6241755211) (lf 1925227))) (node (node (node (lf 565253) (lf 132507192090799) (lf 565253) (lf 565253)) (node (lf 55528894275619) (lf 12080783412) (lf 55528894275619) (lf 55528894275619)) (lf 68723570810909) (lf 119311307415701)) (node (node (lf 270353) (lf 141304224686305) (lf 270353) (lf 270353)) (node (lf 58827831894059) (lf 125356808634426) (lf 58827831894059) (lf 58827831894059)) (lf 141300197630113) (lf 6510338139)) (node (node (lf 31338296188949) (lf 3309867) (lf 31338296188949) (lf 31338296188949)) (lf 35737416622121) (lf 44535120453641) (lf 486445941139210276)) (node (node (lf 4228128799) (lf 10201636888) (lf 4228128799) (lf 4228128799)) (lf 1515577) (lf 1695823) (lf 1071986469458493610))) (node (node (node (lf 79790579942186610048679940) (lf 132507192107217) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 125905692598437) (lf 15704662122) (lf 125905692598437) (lf 125905692598437)) (lf 139101174472877) (lf 123709622493385)) (node (node (lf 5570256915) (lf 3293443) (lf 5570256915) (lf 5570256915)) (node (lf 1053944579064430763) (lf 123158724870216) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 13356277955) (lf 123160269373598)) (node (node (lf 7969714099905612644488) (lf 3309885) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 132504104607919) (lf 128107668906121) (lf 60480119423014)) (node (node (lf 12819095703) (lf 15033475168) (lf 12819095703) (lf 12819095703)) (lf 12416622745) (lf 14966972619) (lf 68727060930637))) (node (node (node (lf 9887797121271134814212) (lf 141303419117745) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 11745419427) (lf 128653061865496) (lf 11745419427) (lf 11745419427)) (lf 11732417495893935505438) (lf 423388948615282714)) (node (node (lf 83418980732527781374738436) (lf 3260687) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12684992683) (lf 131956025983066) (lf 12684992683) (lf 12684992683)) (lf 97926681115941660810297348) (lf 141302345490641)) (node (node (lf 102814874558611) (lf 3293515) (lf 102814874558611) (lf 102814874558611)) (lf 1482805) (lf 120410416455883) (lf 66527500738633)) (node (node (lf 106113677910173) (lf 10201653272) (lf 106113677910173) (lf 106113677910173)) (lf 34638576115739) (lf 114912858317001) (lf 139104127639725)))) (node (node (node (node (lf 1597573) (lf 7584211023) (lf 1597573) (lf 1597573)) (node (lf 3422871587) (lf 15704580202) (lf 3422871587) (lf 3422871587)) (lf 68723839311931) (lf 6107586627)) (node (node (lf 1302673) (lf 140754468831420) (lf 1302673) (lf 1302673)) (node (lf 128104984289445) (lf 119858847760436) (lf 128104984289445) (lf 128104984289445)) (lf 106115691421857) (lf 53332555767885)) (node (node (lf 87421443301523) (lf 3326241) (lf 87421443301523) (lf 87421443301523)) (lf 11879702699) (lf 5302198343) (lf 7181459491)) (node (node (lf 6241361941) (lf 3252619) (lf 6241361941) (lf 6241361941)) (lf 103366442524820) (lf 7315529805) (lf 59930565173291))) (node (node (node (lf 1613957) (lf 131407344681134) (lf 1613957) (lf 1613957)) (node (lf 55528894341157) (lf 12886089792) (lf 55528894341157) (lf 55528894341157)) (lf 106115557187765) (lf 118761551593620)) (node (node (lf 1319057) (lf 141304157569248) (lf 1319057) (lf 1319057)) (node (lf 10994736881380318609451) (lf 138550948364346) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 9445602264933595480224) (lf 6510338079)) (node (node (lf 252219172996677640) (lf 3162419) (lf 252219172996677640) (lf 252219172996677640)) (lf 62125695672361) (lf 468418346611163144) (lf 130307497435301)) (node (node (lf 6375596059) (lf 12080685108) (lf 6375596059) (lf 6375596059)) (lf 31339638497305) (lf 5302214727) (lf 62129722712165))) (node (node (node (lf 6198790635083801870468) (lf 132507192074417) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8412490009117514285188) (lf 1187960) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 7084401006900703232156) (lf 123159866671304)) (node (node (lf 10403111059) (lf 3211529) (lf 10403111059) (lf 10403111059)) (node (lf 3288703019) (lf 13422755912) (lf 3288703019) (lf 3288703019)) (lf 1613893) (lf 53332690051153)) (node (node (lf 7969822190145161560200) (lf 3277119) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 132504104607913) (lf 8560262138234951729288) (lf 8121032805)) (node (node (lf 1318945) (lf 15704563818) (lf 1318945) (lf 1318945)) (lf 106115288703145) (lf 16040845519) (lf 110016824881924623630630956))) (node (node (node (lf 1286277) (lf 9445818464107209818288) (lf 1286277) (lf 1286277)) (node (lf 31338833174565) (lf 98967321215016) (lf 31338833174565) (lf 31338833174565)) (lf 12953575599) (lf 122610245001371)) (node (node (lf 117108257235091) (lf 3195157) (lf 117108257235091) (lf 117108257235091)) (node (lf 15906250925) (lf 128657893703776) (lf 15906250925) (lf 15906250925)) (lf 125907571876035) (lf 123709622460577)) (node (node (lf 120407194820755) (lf 3244369) (lf 120407194820755) (lf 120407194820755)) (lf 33538661834789) (lf 129207314784459) (lf 66528037642281)) (node (node (lf 123708011454623) (lf 12080701492) (lf 123708011454623) (lf 123708011454623)) (lf 279256166205571098) (lf 132506252353743) (lf 139104396091597)))) (node (node (node (node (lf 1335443) (lf 909419) (lf 1335443) (lf 1335443)) (node (lf 3615787041520735256611) (lf 1106040) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 68723570860077) (lf 51132995624981)) (node (node (lf 1433735) (lf 140754468831420) (lf 1433735) (lf 1433735)) (node (lf 8560118009301034123428) (lf 131953475846196) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197744817) (lf 68725987057693)) (node (node (lf 711652314142883974) (lf 3309861) (lf 711652314142883974) (lf 711652314142883974)) (lf 11745452199) (lf 647239) (lf 55531981545509)) (node (node (lf 10537361557) (lf 1105925) (lf 10537361557) (lf 10537361557)) (lf 1564857) (lf 3984911095072614334532) (lf 486447590205374506))) (node (node (node (lf 319495) (lf 62129856716849) (lf 319495) (lf 319495)) (node (lf 88255274414894044227608580) (lf 14228267092) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 103916399665325) (lf 6376022039)) (node (node (lf 1543675923) (lf 3162371) (lf 1543675923) (lf 1543675923)) (node (lf 129204227498147) (lf 123158187999296) (lf 129204227498147) (lf 129204227498147)) (lf 4765294659) (lf 6376087583)) (node (node (lf 119307817394327) (lf 3309875) (lf 119307817394327) (lf 119307817394327)) (lf 91882494582086001678942224) (lf 128107668906183) (lf 127558718357668)) (node (node (lf 3468267126628559306774) (lf 12885991488) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 66524816023593) (lf 7449731143) (lf 68726792478821))) (node (node (node (lf 368657) (lf 132507057856721) (lf 368657) (lf 368657)) (node (lf 1368103) (lf 98966247473176) (lf 1368103) (lf 1368103)) (lf 9298010295745849426076) (lf 1794139)) (node (node (lf 46730922074131) (lf 3195149) (lf 46730922074131) (lf 46730922074131)) (node (lf 3288703013) (lf 125358553464916) (lf 3288703013) (lf 3288703013)) (lf 55530505150531) (lf 53332622934096)) (node (node (lf 50031738707987) (lf 3195205) (lf 50031738707987) (lf 50031738707987)) (lf 8855301943827497287824) (lf 58829979623499) (lf 7584161865)) (node (node (lf 35736342732825) (lf 1089656) (lf 35736342732825) (lf 35736342732825)) (lf 864792845361676440) (lf 62128917192783) (lf 132507057873125))) (node (node (node (lf 1679517) (lf 811059) (lf 1679517) (lf 1679517)) (node (lf 31338833174537) (lf 116559507521576) (lf 31338833174537) (lf 31338833174537)) (lf 864796144299262110) (lf 122060489179290)) (node (node (lf 99516339658901) (lf 3211543) (lf 99516339658901) (lf 99516339658901)) (node (lf 8707709976289488486564) (lf 128658162139236) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 117111747322053) (lf 1153045214564909216)) (node (node (lf 981871590655615122) (lf 3195229) (lf 981871590655615122) (lf 981871590655615122)) (lf 33538930286613) (lf 129207314768067) (lf 132506789388489)) (node (node (lf 123708011454617) (lf 12886007872) (lf 123708011454617) (lf 123708011454617)) (lf 105016045559963) (lf 132506252353737) (lf 9298240007368016167116))))))
set_option maxRecDepth 524288 in
private def p2464015 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ba638c6ad0e0131be3dc888898db181c635c0e90c4d31a63b7855e98cf0d9c5a14c6588c610125a1c8c11685318e231840f096d318628d864498bf109c4464c5d81d20e122afc4e70e4d0ab615682b10cde19b40ad815f0ac6157c59e48a988ca22a24b4c99912d1116e26885a30a19116622d807d08b1314e4588c5298b71fdc44a4c0d8bfa30325d6c451175931662d485a70e7131466288c578ff62252628cbc711291ff644a87fb0ffa314262ac73f13a5314e44a87f90fee31460418c4f88a22262626c3b71897013409b4c4187ba07fc0aa4c3d8caa1c0a613c44d072d304635688a6980f0d5c2594bb18f6a1ce25d2c6af0dc12c76281863a91e727543df89d091a7075c0aa475193ba1d441e183bb078226c44da89bd075e2c742078ba48ea323cc4da811111a6018c4d2802d005600a41c38bc5026e21fc60381eb121a23044748951176211bc18883150ea2190c4514c07934a267435a8be91146308c4158bbf812a11bc477899512ad23ce08888d3137a0f2c4ee810d005600a45e98137138a301c5d089d1184e27645df88b1116a23ca5dfc1d7137a0f2c03189a5177e07ac48688c111d22ec42318c1109720d5c4d84bbf87962fa423183ad04be2efa613c10d102a2e9c45184630c860eb45dcc25f0e9d23ce4ee89cd116e1ad45f488a308c6207c60889d5187e26c2469c02d005600a446989b5071604dc2078485084e079445289e1139a205444c88af13b1234e4ee89a7005600a40138bd3026e27140f289cd180e2e844e88c2711a62ee44f048d391e6075c44588d313b220545d388a309121ab442485db0e01309e4ee8ba113a200a4015813703ca273461389e1115e30f44ec89b1174e0f341288465072a110c4dc4c2791e61204442888b11a622e2479c02d005212142458c41184d234e41c8ba113a2019c032802d00521ed462489b1051612244528bb1103e23cc3ec88d31325312612887810e752d3e5a7897e987b22bc61e877713b1311e387875d188b146c3a44c438fc2226a620c8a51742205440f89d113b2275461fc2510f021f7c39d4c3d878200b40158029051604dc19d81e513b222bc4e64bf78b662fda61dc3d717b52ef61eb8bbc98730d2c2584c21805e00a43ba8c20984b00bc0158c24986f10dc1ca4ba5872a2e941288c3597422742619c3d706ae12c2618c09511a623ca617c41d07e930b62f386e4985705ec3414c29910218a2613c28b1361309634c862c984720a44514c218bce14e260fc443113930760bd840c983710f444c4c178fe6020a58ec3af163a305a60cc44d0729305e4d3802717a627145d089d104a20e54224844b0106113428289e1182b1d04609c7b511152c763b18bd313822c744e24c11805a00a41e583ad04be1d941434c0f8a061ce2606c7f310f5302e3f88896981311c42034bf58fee2fd2603c763163a2702602c81518071c1c3a44c018a362ffe383874c97fb2f4c4e24bc5805a00ac5e24ba58eae2e92192c32501512fee288874897f31ae43728bf78b6a228a5fac7f901052c763a987570eca274458e89b097e7103c2034bf1903e1d425f7c4ff0c6124164cc890497db229c2e088a497d702540b188eb120f266c4834be98d6a229a5f3c4fd178715b426a4bbf879612e45df86b51362228c1ab8bc297cb1ad45f1c81511452f86226889897bf19142df88a297bb206c4514bdb86ae12e25ecc443080d2f5e282863917ab0e443a04bd3805e00ac5e74bd18e1e1d2a5e7c6070c512f3620b888c9773226444a845308aa2ee25e5c43d080d2f2627c8630978f1ff40414ba5974a27425c4c02f00562e225e2c363070d2f0e40a89d897831ac44534bbf8eca00b40148286976326944ce88a7114a17045d84bbd86ae12ea5ddc3d707292ee63fd8082976f10441f94bb5879a0eb25d9c8eb176320ac04a4baf888e22725d6c44f01052eae016802b070d2ea62818630974f20544524ba18e0e2e825d2c25107292e8e27b8024974300bc016872a973f1a244464b9d8a321d225cdc7070e552e664cb8924972f1dfc281855a972b1f9c44b4b93805a00a41454b918a3e19142e08748971f207c4524b8d8fe22e2e4578894970f0f2c5c34b898c1218a25c3c44d09752e161b1841d07052e0e273872a97031c1c3944b7f8892020a5bec30305652dee260858d0aca13b44b4899912b92de639f873b0b561fd40414b778e7e1cec2d5850696db17545b64b7585921eca5b9c7090f6e1e6a5b8c6290e56036c114839a96df1c243df879896db0ca40544b6b8afe0b240124b698e121e825b3c5a505e2020a5b2c5a511292ca6594801096c7100c3414b6181b6189a5afc2290e812d7620381d30cf92d6e0bd867c96b313843934b5789ce18925aac011046e2cea5a9c44716652d463d687b305fa16940414b4f9336243a5a6c8eb169701bc5a4c8c511bd2d1e406874a968b23040718b43917e00425a0c57f0f612cfe0758b3d80222cee03788bf1673266446e4b378ed21ca259ac8e9133225ca599c7ef0fda020a598c437080d2cbe3e48b2d884e222a595c5210af21352594c0951186266c4754b2791d60252592c4d10f552c8e1ea81549643040c31b4b1f82060e6258ec5031637094439f4b198eba2a7a58bc75d15c52c5658a8b030eaa2c3258ac7570eba2c02589c03301aa067c0be80970105) (ReplayFast.packedGroup 6 0x34ce3088c609a63184435786449a5f20546934d2d8d7a32fa695ccbf14a534a63bf8c0e9a4f1ac44514d2588ca2292691c463174d34863bf887a993f293c3db8c9e9a3f1c2439448ed91da025268ec51b0c91346e3b18c44970f0f041dd8a37170e28ba68cc10d0299345e30886af18c134563c08a2a9a2718443234d118c221abc3234d0f8aa628ea686c10d0c95342e3da873a9a1310744464d078efe1c1c5254d0597c6294a681c7c91111340641a87aa99ff103c2584cfd8206055a67dc7b5111133e64068cf78e1e1d2267ac7b5112d33062888cc099e712143704cf189ae18da677c235170133b6673887699d708d43954ce999c621da673c80b114533963568be299c71ed43934ce181d20e1a66fc5e70dbd337611a838299b7118c4534cd9901e1eac5274b87817202dc5c34cd7880e28ca66ac41107e9334e3038c6099a3036c6564ccf83ca1b82666c40f1119332e11a838a9993181c3234cc786762112662c80b10e9330e30386249983202c3a44cbf901e228a65ec7090f6e1ca265dc4e70c5132e63b78b82996f135c3144cb58d6a3242658c40f113932b63038626993f1c243078728993b076c3724c9b8c0e220a64bc6b11923207c4514c8d903e1d22644c6b511452dc630386990c4d2c7e2f3884a91bb146c3a648c5887a28ca460c3cb0975183e5278709118a28ac11a8a2f14ae1dc45b88b1f0c1e0e3c4608a37089a296c3df8ca30e4d230652788c51456295c5b88b1f0c1e23745138235145e103c3b883af045a08cc3848c8b14b6110c5198c8d19121c244f389a7015607940ef8a470c9e28ec02688c09913119424748dd846a0f3c517460f918a28ac5b88235145e08a43078a2702060e6a307c8c5145608d451782290736295c4628a2b0ee22c7c1d78b71046a28bc1168233149e1c244f389a70156036c644810f079628dc307813703ca077c523864f147623066488011117e230446e806f0f82325627287269923136c49ec5130a69183e4628a2b046a28bc58f8a4f14ae2dc43b883af01b632241e58a37021e03f411682330e12279c4d380ab009a0a040948a3b0c9e291c64b8493127a183c52d8c9111062374466c6131685183e30d8a4f13ce269c05588850d6a1b8437281990b2a01bc46e88e31182233445f894d1306004421a86ab0c1e0f9c2b18674927b118c52789e7134e02ac04d809700ea01c41f18a3306da24dc49e88c1119a23744a588cb002212f42c18c91086a066420386e102fe324e356867899231c243df842b0e4e22242cc806e99130ebc0998131009a28ec3278c9f148d2c7e4628a2b046a28bc114839516e2295c4628a2b149e103c6448b1f14b62cee3df888e963f08a411a8a2f163e289c3848443146632346488a470c9e28ec1cc80db0a3601343b885350a6e164c59d4c9184523272644c40f045223145158235145e2dc458f8a2714ae1dc452787091912110c5198c8d192232143938a530f6a2e2c64e8a46992308d451782290b320e6406d81031676289a646c615195532266468a4e96770f0c11a8a2f045a08cc4f389a70156113464d8a37148e193c51d804d09b604dc00881df16752dc652b88c514561dc411a8a2f045a08cc1148a4f00e226ac51f8607193232b45238b7119220e641ca84e701b6103c51d86270caa289c08483c3017a32c452d844d192a28da5b8ca4f118a28ac119822d046a28bc52b8771147e326438486070452279c4d380ab013601d403889ab079e289c6448cb507362dc408484e1004202f406a80110b0622fc46088dd00de1a443408a4299133264649862709c2322265aca4f045223145158233045a08d45178a570ee21c2451f8607193232b41d78cb114b6110c519888306d6113451b840f079e289c5238c95190a1c9c5298cb38f6a2e2a64ac22d0466279c4d380ab09c2188c00888bf1182237403781df192932c65238a3f1932181c38489e7134e02ac03889ab0f7e1c9c63484e1147619545138c890c4e1a8c03788dd118222fc00880bd02120e6c2078c8a995b28fc30382290daa1964656862701b632be1e78398995b1c2430389e7134e02ac34c869b14b601bc46e88c1117e0f3c648839509c2110c0088a3319570dac4414ca9948e329e34c8888994b22bc44f4ca389ae18e2650c7b51139327e0f283cb146d32766478c9b881e113464b8a3699331c243e084e90e4d325e1e181e5192b1254140813699271c24393862d0c4a1f043058c889923181c3148c8f81b60e62646ca5b19171efc4454c8993ce269c05580df01ce2cf2643c8930809321638487b70ed21c9a641c1df01ca04c2461c99b118531fe0f18b4d969a025259cc88b14b524960378b39124123165278709124a294c3db880d0eaa08a405c80b50e4e1d2c422825f041a0b7c14e88c5079a28ba63dc5e71085231613989e7134e02e405a80ab0e961d24421884504be12fc2c9852b053a0ebc63d88c51186237c4af801100de13ac1b380e10c1a0e140cc862698f70c144f3892304cd24961148a4f0e1231ec63f8a2f045e207c13989e7017202d4055874b0e92097c15087851476146445188a5062206f4464c09511da2324492826699031e843cd85910ac931fe52783cd0e1202e405a829d04be31da63ec0e5070931ee3ab8a5698f303a45e74c77903e1d2a63ac3b506c610441c14c7391ba)) (q (ReplayFast.packedGroup 6 0x116e01b845a917f1c1c3888713002208ec45f8999123138e6175835c9c6f07941d9848e91bb11c446e4e3580aa0552719c80f114938c62318be89c5f15f433c4dcb9b961c02716c1fd097538ae2be87aa9c53175c2e488789c4f21cc2e5887a9c4b01542ac4e238d5a1bf2710c1730cf9387e02a81569c3b093c1534e1b99122b726fec7a70d0123ae0ce84b491bf3804412809511d6266c46f8dfd0f8e1f140374e198fd21eac2d187389c2f07342034e158fc61f940414e139666225a708c2c10809383e0cb888c91d323a404a4e0d8ae21eaa705c2f1059938265708cf78a3633da703c7e30aee1eaa702c2e70705380e29b8539097e13c2700c69f1bff10bc4464dfd91162224217842d0d3a01ba6fdc6bb114d37e6072842f070937de217888d1beb065c1c248e580de261c4724df38d7a18443224df190fa1c9a6f7c7b50e8137b63dc888a9bd71a2456d4de990e616a443c4de789ae14ca6f2c1fd096d378e3838ade9187230c0084965930e25925a4c33d00de2d244994961932e25826f0c2c70809377e06d838492bf266c4af4ddd887a225a6edc7b715c1376606a819f0215375e111825a9bab01540a64dd38f9237026e8c2250809373e16684049b8b1a244444dbf80aa156a6dec2ed080936c6280873c966b17ac59a80949b5f0b242024dab8d5a228a6d3c4f70e71369626b872a9b3b20543838729108a1d2c1148c2b865a301612f829c96d714446e248dd947e271c1e88ae511ba1d4c58b87570ec6369c1ab8adf159636ac5b58db103ae28fc4e38add0dca176c5d18407087612a46d74ba3838206741014b6b86ae01540fc82a71002093c6d248dd87a22dac1d6825f11ba2b7c5d18acb0a361d343a7887d0e1e202c40a864515c22b8c35a87df06ae1e0456e88b510e52e8e46e8adf07a22dac1d6826b04da28fc4e387831746202c40a881f15c62b841ab8dab1b6a1f7c6cd8add10ea0b042ed8d9d03ae1b925d1c3ad04be281c51f874b11461d3c35686b50d7a144456e8adb174602a40fb817903a92e8e3878ae1140e271c6de857d1856009246ec3d116d60eb412f8707174623745654ba38e0e0f445b583ad04be28fc4e38d970e962b8c405881f06ae1e146da8ae115ba366c35a82c11b3a075c37285db10f221d425487e3080e06740414b6b87a22b9408683ab16d61d4c58b87570ec6369c1ab8adf1596075c1528dad00aa012c54a8a67077604d25b5c3ab07a228fc4e38ba316d6301457183570f0212e425982a50386069421c813d010630341014c05821a20546df8c051596373628d8db69b7f205445186ad0d7a373456d4b6b97460eac08683d1140e28fc4e38adf16d62b8c1ab84b90966070c0d284370872020c6df8acb1b1a1ab435a8add0bfa372e0ff865b0df536fe3c282a5053e015412d801f023d2dae383881516d630146228aca96d7205450389c711461ab435e8adb1b9607245b5840d15c236ce1548b72980b2e8c1e889c70232015445186b515ba07fc32a84b51b7e055a5d1c3ab021a0f4451f8ba315c60d5c45a8add0d6a228c6c6880b15961e141528db300aa070c2548203033a101a5d1c3ab021a0f4450389c7102a301456f88a30d5a1ad435e8add15b636dc288851b15962e8c6e6cdcb039219f26e5ca07023e372606b867c974719543c1811900aa0a8c2ab8245174536de6db8748980b20541e8870711461ad456e88b3180a2b9c31e87c911061ca4445822906ee30dc54a4dc789ae37162ed85529b872114114832d05393706207888a9b7f10dc21d810a9b7b1c1c3878adf15c213dc6ddc57b09a936e63088ada9b6f21f43244db5916a17fc43c4db3947e271c25c84b11162103c21d843915ce222c04187b50bf621d26d5ca3f138e1ad46d58add1b6307f445a85ff1b5f200443d4dad87a236b25b5c179023a10345b586829b5b094461b4dab947e271c35686b515ba22d425a843b0872020c6d4c5fd0e01369e51f89c70ea62c5c3ab87650ec62b7c53f8acb06ae12c421d8439100236960418da38a021ce26d0c25f1b3f04341d64d9d947e271c25c84b11162103c21d8ae701061f8c44687ab0d1215dc56d4d9b881a10140d08b50982f10dc25848018fea305a3ffc7ff010220026ccc7290e5e1c2c2754d978e0e20543a54d958eda331a6c9c07f00fa200a6c8c8991b1f19f433c82fd03422d940414d8d8a36192a6c5c69f111a06443704d898d8e229a6c3ca8315f22ab419d846509192db623e8b6c9b0b1ac46674d838b6219126c0c07f0102115a6bfc1d308fd35f62f3880d0ebe35ee3dc88429af31d5c3a64d7787320e540d381089aeb1c3c4414d739562105c5614b7796ee35c601b873e9adf1c1c2af4d6d848a1cea192c047064935ae01980370c6d35a617a845691d326644744d6789a2160a6b2c033034e2fd26b1c033006e18e26b0c095022a23bc4ca89029abf0d8c1c14d5d89ce14ca6adcc89148d35664058c889aaf1efc4444d5584be1d326a9c33b1095343e05d80b50a22146c6874d518eaa1c9a6a7c6430a6d33ae383875b19d535361cd8a2e9a97318c4524d4987a212ea6a3c3dd0961351623188a49a8720345274d41817602d44f5809b0ab2156c27a85269a7f207c5274d3d8e0e220a66cc80b19b134ee3aa8c049a7320543a44d37809a0a1a69ac80b1149335e231846519ad) (ReplayFast.packedGroup 6 0x3b8630c861702ba2ca276fcb070bce2b4a76ecc9115393b6e3038d749d8b181c7624ed98e8a228a76bcae1197e2b8a76ac6111ae93b4e3f388949da311944534ecd86760ec42464eb19cfa3ac45798aa31d9318441b18ec59d92220a758cec515322a5c7588a2f136e3a6454e8ecd153e3b3e4078d269d9b26dc5178c529d8b39f47648ec49d97040431d4ec9914621f4763c7450c893b161b188830c22272c52188a71146119455e8e99103e2bb2761c81f1d693b0619888489d7f1ca459387c116953af645388a3104a1f043e18ebb88363ae62368eb788d62d3275ac9df14ae3a645844eb381de232c47d4eb195223abe2328be89d5b057c59e4eab997e2a22754c8f911c13a9e05980af0dc93a9638488829d47290c00e80190036261a750c4ed0022259a74fc36311050ab6156879a9d073a0c0b04e9d835a031c0c381609d371f0c5054e99912a22642288b329d2f24044764e9583ce23444894e9386c6220c1c38d5f0e161c3407580e308322d0c6398e918d2e3a3e27486249d1b18441b18d3c9d171abc56d4e898c0e34f2743c68519593a1648681e69d07241c5934e818dc22fe434b8b4c9cff39fc1df83b514ed39fe53d83b91521287e2088a1e9cfb1ad435e8ae89cf72bec3448af09cf317242e985589cef29ec3b68ac49ceb0b246cd4e7393ba2bec50e8a55161a29cc37086df03c2076c738c5e50bbe2d322a1c5430a9221d2737c10508960e5a736c3c3009a0a2a735c801010639a628287409ccf0c8c19382269ccb38543d54a1b814e173c3d98a1b0595398e2e985cf09a939862e9852698ef1c3c63b4e5f901a1e6272ec1cd02f9396e38387bf0e4d396638487269c87390c58387bf160135c601a8d709caf175c41a8e5581461b42367c03500660e62366c6cf014a1b32729c0a1013a1b42728c85310ba1eaa727c1d1023d393627f85529c9713d42a94e49901a2bda723c76d0eee2c0a722c0b500b5390e3dc87c915fd390608086349c7f13f42bf86390f56286c34087e91625283e50788891116107454c8689152d38f617587ac9c77261c34489ea9013134427c880898a3007c6284e3980fe05f2404c7ab143620226ebc7ad19bb1d04509c2231425327e11a8b8498a303f45e5c399072e0be412b4a23835a23a2507ca0f1111287e1b183b119b9286e3d582f10f65285e0f283bd0929284e1768254941f2ab43448aaa941708cc5c04a0791663142501c769193d27fe3ab8ba0804b276c01249f7938e27da4f9c9bf13e527be4f189ee93d7273c4f549e993be27a24cfc9d7133d266e4e1899a933326dc4cc4997935e265a4cac9d3132926364d9898c931326ec4c449879396261a4d5c471179502a64d580a892ff26ac4bf4979935225e2021c031008500e64d0803892b7009c4ad49fb806a375a4d1c3171c71016e018805a80af00c402b405980620162028c0ad00a1013e056804e80a702b4029405180760142027c03b009d014e01d80528153268c054401d803a02a200dc01b0151006600c80a8804b286c01249f7940e00924f9c9ff004927be511802493d7283c01249e9943e00924cfca170049266e5018024933327dc012499793de00924caca13004926364f98024931327ec0124987941600924bfc9eb004925e64f48024813f027c012409d813a0092024c0490049011e02380248087010c0124039807200924adc99f004902860508024808b0114012406f92b601ba008c95b0021245e4ad891691b7256c46d4095930e0252467c987119d25be4c3897892d7261c4b74915930e2452471c99511c523464ca88d0919726544654963932a26224a8c99512c523be4cb88ee918f265c4634945932e251248ec997123924064cb890091f3265c47c48d9932e23621b6c99b06d924fe4cd898c9277266c4bf4939933625aa495c99b1255246e4cd891a91ef266c47b48f1933223c249bc99912a124a64cc89289243266449048fd933223f21b6c93906d923c649b836c91df24ec1b648e7927e0db204ac8f10129238e477809480df239c03748e191c201ba468c8e300dd00464688010919f233c00848cb91960042463c8c7002135be3ac8d6e917f00b445f4d798e0e35e2641c3b31905311e4068c4697e31c3c5f84d978eaa365a5b6c04916d933be3ad8cee868302c41a0433f81620cfa1a1c0b10685079e05781e683d702bc0f541e9815e07a2077c02b01dd03c601580f0867b02c419e423d805a08f211cc02d047108fe016823e847700b411d4115807a0452133c03f04cd13b601784ec96f700bc5bd44eb805e13aa278c02f09e113be01784ee8bd302cc2f4405180520142027c029009d17b605985ec8bd702cc2f540538052014a076c02b01d9375e1768dd69c7302e471c45278092149a291c0490a45149602485248a1700dc285405b8086016a300c0bb0c01181605d86048c0702ec30141078066041a084c0330211042e019810a86b702e41ad435981720d621afc0b906bd0d8605c8360840302dc1004207816e081a02bc04300ad082605b820880b3010c02c4b7d85ae2df2101c0b70405047e022811e8a0f00dc283435d81720d7212ec03504b9081605b820484e3011c138450d806e1432284c0370a11143e01b850e84b700d412d4257806a095a12cc03504b1095601a8254974702dc5d14dd9806637626b3c5a31acd))) (q (q (ReplayFast.packedGroup 6 0x1c343858f6a8337392457c41879d62061c0cd8a8d05062ecc53a4e938c1618344614c4f89ae1cfa5d9c0e9076e278452c8a2106c6197c7a18ee5070e08ac7bc4621844a0b2a141ca8d05060ee458842838cbe2a345888a5914420a0c5648465176631d2141c12113c2296451084810c42357c4f08a591dca120451081210c423e14235846d1e863a0435c8b271e4623a463988d51ebe0f4c2318363081e181c44184b304320cb4141862509c60142310cee51e8608ac5d98f6708da11ac4508e808337061c0cd8eb087e303ac0718c7311c22d0c46c826100a20a1a0cdce931d862a2c73f8be908d611b451589b30ffa2a144f889b114520d8c6278f4518a6225454487b516661da45438709110632143948b731086228c30e862106fa3d1c1f886db033639c2761ce9307720ec456386b51d86228a749c3630cbe3d642408e931ef63c9c5d58f431dca0e1c0748f651eee3dd47c2846d08d61ad4740cf5d03ce3a027c2c363070e03a40718ee51e862eac45288a70d761ae47c28f5f11d22c9c46a890d126231cc4838f2303ce058c37383fb0bc2179410a805106820a0a7c2c309061e0c4c14183fb050a058c3bd89091f0723640284f6586c62eac3b88f811eca00ec01f82869f0302b4058828a9eff20545864f279ef63c9a3b9c4e70ee6189443e8b829e4f0d8c79383869ee30c2418982849e4f3db452a8a1d13ba3dc47934f7d861e2d327bdc65f005a08d411582311e863ddc7ba8f799ece2ecc450846d08d6308c7af4f759342279c3fe8a109767229c35c86bb114a3d0c115802d06c63dd4118802d1e462eca7bbc9a901561ff45244f759ec63dac30586251ee713144414f6b9196231c48588ed02c63daa7b6c9df14ae1ff45814e9386c628a451589b1136627c43fe8a851eda0e1c7498f7190fa18843968f6f8f6a22527b6ca2b13661ff454289f1136228a47a3822f1e8a3d9a7b5c30f07f53d5e7ab889a9ed323a45938c731e4613a43164f679e86228c45286bb0d7211ac7afc8e911da2c9c6398f2309ba3d8c4634f599eb21ad47af4f6586c608d43b88f1f1d253d8e30680e30c4d137630584dd0c493d8626b87409ebf0d8c453846d08d6119451a89fd137a3d0c7728e811eba079c0748f0107093d76486890f11d23c8c7adcbf70dbd3d661b1865f145227c453d84650822229445386bb0d723d0c1c283f507e6038c5f54f57881e0fd47aac1590cf93d4e273872e9ea320545624f4f9602203c57f4f4d9586203c5624f4b89ce18b27a4c2bf0f593d164d98a2b18a62a244078f449e8f10644d98a2b06c608dc16c8a8507e61ff42328a7a9e8b3a645434f4386c6106c6c8c0eb0709061e7588d91030d3d0600e8019008d061e35a81869e7701341444e778f3616443d04187951a2c4473b8b050eca2b9c54683b9114e11ac23688a31e42197c0c38a5914420d8c79f8f3b07060e141158f41103e3d0c6118b269e87241c49582b507f203040b14f41914e11ac23688a314b228840cb8189031e207c1fc86e3056a2fdc4958b269e77229c235846d081e106c79d4f3f901608a41c380db103e2c2c50987ad0e6e18e279dc8a708c6228c6118ac913c22964510865f164e23a45a5890d103e2c2c77f87410f6a1f7c71b8b0f03ae179425b832d10953bfe77f8ae69e371fac3a04eff89ae140c71b8ad903ce178475ec04d0a7139de58883b911463c844f08a5914421dc479c8ebd08363bfa0c3c3b914b2288423288a5114e170435d81869b23364473b4f058f9617944214ebf8e121f043cd4eb5846a1c1c677882b1e093aae38488271d7d39de53f89c7147e3c6c3568d8e830f0d8c2328411030d36466b18eab1b220ee41d88a57158e3ad43fe8c5316062c3411a8e47197936467558899112a0bf42078d6307c239dc3568d910cfa19e403a809b16263ce431c8a4b0fce359a73bceab1132103c44a8d6307c2229c2328e771e723cec3fe8f3d8fce1fc4695cd2b149d3cee6b18a4b1d32314c57f8cbf16013ce611a8d5e9cef226444a82fd0f6a358c51b84571b1e06840d386810c72173c26b8d670fce1f845608e771e6f08d43974f2f88a22eb45b285ab0d023cbc31c4eab9ac628ac6c786ad114e119453d8e9918a63aac5434f35902a2c3a71bc9e114b21b84372859500de26143554beb861e2faa0c3c38507ea123471b848f0182061c19780ef11f223b26c7c8991b1e225278dc9c7147e3c6c56f87fd1e673b4455d4f1b938e28fc11a8a1f1576314c571876d197a3c6a798c5cf1acd3cbe06a8e5c9e5b202c6d54eb78c121894337866d114e228c0ae858d0b763ada795c82711493ca640a8af89e4f08d47494f25865a2122791c69b0d2e2d2a790c3b91dcb0d8c7724f1f870e3c7643e86210e553c6e74c8ae09e3321f43944f178d0a3c563048c6a9e27182c3068b429e231a5c7754f0f9aea2a1a786ced115213c2e77b88831e1318644634f07846a1c1c6778c231e0b1cac593859b16953c0e1c380db0c693c0620788989dff08d43838cef102a1cac2cd8ea71dfb1f6c03789929d7b08d438483b90e523af46af4efb8ef62b4277cccf50e513bde38a861711053bd60f386e69de7098c1308b289de3078c3704eef99222bda776c6871dd7178436f4ee989ae1cfc39c82fb04a93b365458ecd16193b9e19d848c9dcb1064771c2310705) (ReplayFast.packedGroup 6 0x2f1474086e10dbe28844fe81e71162243c50c85e51695402e05980af0dcd40261dc8f42a00f107c44582dd07e53b0640e8ec0a00311b42358b269ffb177428b85369fe32fdc2df85369f171f545054ef588ca3ff20c3cf8b1542061c7f88a95145a27d44da8a9914ee3bd435a88a71146362c236846b1016401434e8c23164e2d2c20f888b0f6a1f543e387d105c60b9c8008a9b153a2a7c73687ad1526284c3bf873aa00b229c235846d111a222436f8f59083e165c5a6500387e60fdc1b581629f33194c5d44ef594be3fc454a8a2d13ea28bc4da89b715323bd434e869f0d6a229c451846d08d611944058a9107a63e645a582d5083e222c3da87d50f8e1f4454d8a9d153e1eb450987411cd6140c0fc81011c8a3f145494ef5945a27d44da8a99111a22245e6841f08421ad4453846d08d63bd2800c7530ee21dec54d8c0f15253ffe2d086009ffb105c0f2848e9fe329dc7f88aa09ff328bc00c801d003626627f8ca990d3222247ac888d083e10847f88be89deb3d644748e95121a165c77a4ff18d3228b44fa89b508da11ac5938b4b09ba165c2cd86df0c4a228443e860d0eca3bcc3a54f8b9f16061c7fc8ff10772061c7c58ffa9bd71a646f54ffb9cf634227f8cf8b030e3fc47fcca831fef3fa45404ff19f16061c7f88a0f941e2ba47fac41d06c634247ddc3f50cc6229a507c41d1abe08ac1b183851dca3ce4574846b08da29144e68a0d07c2283c684859d0d2a2d2c4728b27125e26443608fbb1f523bdc5ee87d89fe71a3c6844ff19f16061c7f78fe91f9327245208fc89d0b3a9c7ac86e111d2063c7424fef9fd23ebe5208a0913923eba7f6c81515c53fae7ad8adb1fd31a2468441b38366031c0b14fe78ea61cfa7f2c1b9035e04d27f1c1bd0d662c9a7f0c7070eb61caa7ecc1b51f3d3eee06080c507f2220c1868fb89f173e2c32f81871f763f645414fdf920e058a7eec363083a3f6e684888b0b3a3b947ea818d07e93f667e983b915f53f5e1b1841d1a12222c2ce8ee51bf23f5635288d113053f4e20e8a45139a0d8c684888b1bea3f462ce86a5130a3b940374fbb9f762fa27e7c01b13193df620e8d0911161a741b18d5f07e622941738f7c9f9b006c4f44ea99d5203ba7e5ca3d138a197c57283b91f930d8c20e8d091c020fd4453869d0d763e7a7ddcf8b030e3eec7e48a8a9dd71a747754fc98cbe3efc1d783bb08ca11ac2368a7f1f8f1ad420e8d0911161a7445187b51c02297435a8a7b13e226cc4d88a2b1452202c46f8a871f322d2c16a87d10faa2a2454287ab0f5a15dc50980830e7607e4080877f1c8a29f47e2cd191b193f0e2df8fc18c96191406581149f7f27c44d88a2908ca11ac2368363083a3efc6848e011116357c1c2869d05ce037435a8b4b11a231cc47288a3164e242c494899111be206c0b187d907f208bc15a4fbf93e226c4514841d1a1238044458d5f0d3a0b9c74a4fbd817e18543234e9596963a545934fbb830e3e2c7d58e3f875e0ee41db8e3f15c93e6e2ee86e49c7f29cc35a8a55143a295c4ee846508d611b4231865f06c610741f08d8b1f32342444588a31f361a743da880b11be2d2c58482dd0faa0fe4581815902c638fc33e8681017a1eb42e789e9044a0b141d6811b00353a5635c8f5917ee1a7474a86e49f731e5c15a4fb7805600a43a881329f67140c39e4fab9f663eaa7dac63515c93ece1b1841d14aa28f479c8a491f6302b4059838501b618e426b850314721dec29c4fab86c62eac7d58d090d3a10744458e0108d611b432f83631f6200f4004803b1dca3e7c09a88e507f21b6449788a30f260ad27d8c65f1f5f342434e8e0108d611b41b1841d1abe3b947cf822b169623941fc8b27125e1ae415a88df11453eae1b186b51f5a2eac7d54fad808200f43254fab9a121a747008fa49f53357c7728fa784562cf27d2c6b508ca11ac2368f991f473b945a54fa189fa18c27cfc3631dca0e1446880c11f3b242c0b14ddf9bbe18d27ccc90f1f322c9a7cdc90b120a238c48686b91f332fdc0f386e49f2f06bc3704f8b830e3e2c7ad8f929f2b23a468486a10d463b946394f9386c6107444583f3114a1ed43c982a910161eb457b4f9181d60e227c5cf8b030d2f7e3628bde9f1f16fc3224f8d8d8a308a7c5cf8b1eb62a0a7c5c46b08da197c7ad8a0d139a291457d8f8987720d8c20e8d0911163c846af8f43070a167411580e30c3e31cc47088c711062414494871502c63d7615a83f89eb71a646844f598d723d6a758c8e91eba2c9a0c3c3e11d62061c4db8a2f15463d6454a8d8f0d5a3c34797c89511323cbc6c74f599eb22a827c3ce710dbd3e162748b4c9ef7205454f4f79953a203c54f4f59953229dc7ac8be881c323a45938f231d26189c31284e909c231cc07088c29ed73a4c3124f59954628bc4db846d08d6119454887fd15361dc47ac4f6791d22c9c7918f651d26189a7b2c0e701be3d7663984dd11853d6651789b70ffa2a6c51689f50cbe22546298e990f6a2a7c54e8709101e321464c8799197e13842dc85651e8f24e45934f458e1a1c2c4614bb38d6a33220c3c18717662bf2793c81f15ed3b0e6568d878b3218a25d9ca8317662afc1d884111e722bd41f088950fe2361a5d9ca47139e1ff457a823518a6225474c8af90f6a2bdc3b68d1e8507170430386c71106)) (q (ReplayFast.packedGroup 6 0x3f2e0a98155034608127e4c10d19913f1e30386449f872f8c58748d38dca04344694fa3876e31f47d14e859942211271fc5cd0b0536de7428678941f36dc5078e3f15ca3d6c57d4e3f941e36dc71f8ffa9f7f140c7d7c77f1f571f7c39c4f9385de1eb271fca0f1b6e2a2c7c98afb0d6a229c30d8e3e9f272bec7c98f5b15c93e4e57d8a8b1fde3fa45784f7d91864002507cdb71efa28344e68a4515060ee4507865f1f562b747c9846d08d63e227d5c61b0772197c7e94f7d9b6e3df41dc8fab1eb629fa7d5cf7d0772061c6db8885117612047fb83b90d6a0eec1d788a708d611b47e34f7d9b6e3eac7fb89f1136228a432f8fbf114e2fb435d8e011ef93eae6db8f5b1f5e3eac7f48fcb15b53eae7f58f5b1f553ebe6db8fc30d623fbc7d78fc89fdf186c7d58be89f87186c4538fab1fdd3cfe3a08e8194261ec2739ca130e7538de34d80eb1959337e2f38cdf03261b926dbc1871ce638dc57e8a8315f63a0479f8e7d150629ac1f083630d5a2bf41dc90290ca62b3c33e81590eca146c6db83f5174e104457c88b1157d36de231846511422afc6db874f07a636827d2c5e30f76210a79fc6ad1cfa048457d867d206218d431c84d71d922bd4770c5030cb93b261dc8f390ee23cdc2078ca09d0340940c34e718cde163c33a4e37830e1ad445388a308ca404435a8e730c3639c45108a5913c22a347648fa50772296451088a708ca11ac23688a31e423a0471b81e7121a23f47e188e89d9339c40c388b70d6a39cc7708ec915e53b8654683b918fa186c790865f13c2296451088a708ca11ac2368ee111453bfe02685349dc30d8c3b28c23103e3c1c80088e316162c145a589130fbe3bfc79f87409ce31ad445188a708ca061c73890149d0b07343404e719ce61ad40c38e851ce2061c73986b51d0a3b827d2c3b9114e1194235846d1d023e9434386e11eb240de0f3902d91c6244a770c8a708ca40b41dc846b08da2f147408ea71f4a3b84471891303ce40ce37285950dc13b8645185bf17f2079c48688fd1f813a161dc88a708ca11ac7908bc518fa3a9c5f1902d1d0a40cc611900116961a1c36f858b0cda19c41f38ee10456357a755c77b009a3fc2742c3b9114e119445183631d0a16fc4128bf90c96048c1c28387081e08d444e8eab11621f845614eab960e405c5804e8588ca3a9c1dc8c7d178a3c84090900116963a14815865d0ef6178431884d71d793a1680083b918fa2f14790812108ca11b41b18e850a0618e406d9031070a0e1c340840f07ca08ac2ae889d202e3eb43da8eab0c8e2c1c43e879e9f5b043c4618613110613243224e7187723eb47908ea7178a39c281ac55d0f5540ce55e88b115dd3a1674290331d6a2c02819c3b911623aac560889d081e3ce2742c7711d0a2c02818c19f01aa041a742c7710ea622c47558c0f158139c6451881b114e1194235846d1ce13a06453846508d611b41b1841b1bea3a141c24e719d02238c6fa89131ce140be40a8aeea05b286445889fca0572ae44588ad4a053358c31886350cfa19e406d819f01aa05f426885a3070a029404b840f0b062ccc44e5013845603bc1c34df586c637d2755c8b10fe21f845608ac3046a1dc47554e73830e39cc57e8afb2026409645388a308ca2afc4588f28a027061c73e8a8307722b7452289cd141a0d8c32f90091e42404c81288a517da2fac2078411157e22c457c8777101e2bdc80b8af5046a0e1c071861f0c46220c39790278e1a1c2c2ce8b3c97d70d8c1c283f507e6038c0db8beaa04b2a0c52289cd141a119455f88b115f21ddc3629021a00240842ca8b4aa027197c5418add148a2734506836320123c847b19013157e22c457c9025114a2fb440e86c71d622c9c483816307f6181c10e8882a04b29144e68a0d0d8a408e235846d1d62181c80dc7131105404e7b18f2120120d8c232841118ea22945f683f307ea08ac18781b71d613a06453846b08da228c40d88e3122611941b18e711d0a106c1c24e73830e39cc35a88a708ca3a045468a7b11623b5e5f18a889d03229c232846b08da228c74083b720262b9c51f89c7138a28f45028ae515763c844588ae31dae1ddc40d8c7d164e2d2c2c4859d0b322eb480b8f3715bd405e3f3889ca0270edc453846508d611b445190131622277450e8a55158e22c4586881b2035404e453846b08da3a9c61190169d03229c23288a31d02404a6fac41b1be939c60f38e710dc93a0645188a708ca1a6c80888a708ca11ac23688a307723c845e28ea71d0228844fe88b1102a2862810c8a12002210c80fc59d1695406e5938ee51e454036593892b05693e1e15a83fa9ce70d8c0c3900d0d6a229c236846b08ca39cc5468a29136227c45458a7f14f60eec07488b115123d0c1c286df083239c2739c8a708ca11ac23683b71ce62b9c4e28a3d140a2b9455d8f2111622b8c63e8f869ce70edc453846508d611b480d8b11158e22c477281211ce540761158386a037402c7ac9016a0331f9c3a04c7d86c6106c63e500fa01e0fca80bc0e9076e0d8c7908bc5070e08ac7b3803d007604ca806c187201a2a3435a88a71146119480aca7b11622054544500d830e1ad445388a308ca4034809cae7157622c47f6500d9d4e228c4538465201a40465888ac711623dfa807c2a90f594036453846508d611b41dc8f212012) (q (ReplayFast.packedGroup 6 0x1ab484e8e98a1530d8c5d58a112045420e1dc88a508c61ddc56f8f392106103c853ca671eef07fc1e984b499eb3ce4273840f19ea3cda7bacf2f1d322bb210cc6bd07720d8c1f08a0114722b345688f2f046a2b2c1c380e90431353e356909d07720d8c5d5877709021b5438c8f77212a203c7ba87fd112a270c3da88431a9e176c4d781ff0e01427e0ff86510dfd427605b80bb0e0142565ca89d70ff9424e0d681eaa123068c382508f89c614ca5cacb9520531f9c01a80370e813b0e05b80bb0e09226e5868b0f11362b541f0902918c125460c3895121123b0c7c1cb0f21262b22761cf83213125467c38363030e0f8484890a712a22c4452b89df0d5a1af45788f2f1eda2b9411a908f0caa3b0a847c2350dfe07fc761ca73076e33824a8c1871d8625440c349cb8e1e2bfa4a8c3b906c62eac3bb86ad0a521b5435e89cb0c0e220c4a88235213a1c2c3868f81213e3c06020803d0c9125461dc83630c0e220c7a186bd12a23ddc7ba821987723c841b18bab0eee408c71986bd0d8a1b1c1dc8f2106c62eac3bb9023114a207410c49518c0e03a46368629098a166427686a912a2260a4e5c3b906c60f8485489cb1e022b7a521c5931d71272e327908f0df6272c52185f9212942a68438a3f138e1ff2853cb0d11362c3a852c28b050e0c141a0489b8772276c5298a5113b228641b183e10d7a40a45778f2f0ffa2b8c58082350ee23ce4207889b11061ed4385870d1e6e13a484f50919f0e2f8c84850a38bd24286037897a9f230d8c20d8f90a13f0d8c7728f43070e2d165a28c72a13b13a43e58f36972b2e54503c451140d426e3db8726a12b2eb444c5083876e31f41b18bab1dca08d47c0838701d2281480090831d713c067808f38a1232c3c1b183e1114640a43228745110540a64ed8a530c0e18445718f2f15dd3e1e0c38f87212a22e4766d0892132426c8488ecd0eee3b945d3846514c627f451a836317561ab41f086bd20462af455d86512051424684d908921223b3656384651d9942461b18ee5175631f45d3877708ca28d44fe8ab9009a3e8c848509ba1120d8c5868a1913b22944562846508223b9463a838507ea0fcc5f688a5045606dc0608189061e02544718b27118624bc48582b51dee058a84ccbe32131424e2329092a1333b4456250959c8a22cc5888b0f21172b647e1909507723b94587877721162e9a84bc6510cf21bf42be85770c05422e53a81ff0d5a278452c8a2106c6118c450902315ce0f4c32881570dfa036c2ed908b070942561dc8ee50eee278452c8a21009a31f47d19091174d3e8e5fb85bd0a6d353e63e804d1dca1b1c3629091114a20744718b2712263e8c0f585e31a9e04d2848c8a11d72178c42190858b363af27c3c187210a3e1c7c188b8a1130ee41d88ac69f07422484888a5102a422210cc8ed1f060862848c465158e0ee43bb8f2108ca27f451a89bd0d5a0d8c1f086bd2046424455e509388223b9a848cabb211f193c814508986c61b545868a1914a22b141dc8465082242241c283f507e62fb4452848f031e06dc1879024a1132c341dc8ac508223ce45808363070a3fac06d8ae3163b193c58e4f8791662c445878ec3a1122e9a10ccb271256241c79083b906c6181c7a18beb11062d2c76183630702038c143816304323e1a846c0e90c5142268448a7507a619540ff88a108c63c843bb83b913c2296451086ad20462b9c5d486fd160a176c79c908b9092103c19684b0a0471b141b18f4320423d8c81150899e421ddc1dc89e114b228841b18c7d0d8a40048108eb921062c146368ae7210f193c5d45085a10a229a766cac708223b32842c46511463d4445188b31e69420e11a87cb070e1ca406e8f44a103146c83fc74910fa191283ec81d114941ee832907718e641e634e87cf111141de34f907588422232839c96111c141c66c58eeb18e5419620f8fc58fa2222a0c3d065110a283c54c8187117622dc35a8fc4a0df136c4614fc5914e2a6435a8fc4a0db0b9c4454fc588d611b42408aa1145a27d451789b5136e2a6453b906d0a5239146c5900511463bac34c880b152a41bc52f8e9507a60b5420f888b0f6a1f1c3ea8a9d15361eb45098e6b020207e47e2506f936a28b43bd89f51b16401434c8eeb1146013475590011d72257c20f851b1116191429a87d50c2613c2836c8a315262a6451689f5136a362c802869d0d322a544148eb9083e222c3da87d51a522a6a835c7c7111541a608a8646a0cf07942495065941e2a64551818717d2119454888b117ca2a7a831c7cd1089418638982610e9539ce73987aca0bf18c482ec4d10b46142282dc67d20b340c431c5057883a377a82ac51b0a65414e46c88e0a0a317942cd8842a09f0e1c3168f6184523d82826c7171105412e3048624a0931c5444150479dc218e26efc3631bbd41162899010a087078c0cb86e0a08323f45a185131f813ace7de8eb2a07f036c31c4ec999463b2281ec6530c6d40ee1888307051140e630b8711110540b60dc80d0a04b40b40f44fb9883a0d8c7f5421d843a3ee280ac66307e93f66472892f083a0d8c7ec4feb876e31727eccb851fb23faa808c6130c893fee19b87d110893fde015802d07113fbe154880b103a0ad449788e50f5a29327f5c3f904560ad27f4c41d1a123804445869d0faa31ca7e9c7d51695) (ReplayFast.packedGroup 6 0x22d402dc1ff07a612e417a845f034e1c140ab85ff00b5404e1b183b9081e317479c8465171a22bc7618ac114da404c0ff904f8bfa1c12809cbad006200cc4d78f0383fe0f4c0ab44ef87721194231836309de3ce462e90b3115e2e5c6c3cac11eee29b2277c3b908361064781900f09de2c124f1ceb920021664749862889df118c23290b301d20d8c1c3822b159222d452d89e309de361c45186ad0df61bfc2ff81d7189a2b626c3c9e114b228841b188291d7240047498d87209d13be45a880103fa13ba781c3b906c608d43b883871e3a34f2605c355096d2e5e4578c0a940f182433743e788ca08641f389df14ae2c446298ac68faf034c08343e78432061c1f387d715ce119485747d7a0260ee4232846b08da118c20d84190fae08d41b18f028faf103c3eb83b910721b548078a5914b62c14859812100ae2e5c56c877b009a3e8c4718095122624d40f58341026e0e0473643e788ca08641f389a9015629646298a3487cf0ee42328219030e0f9c79c901315ce28fc4e38abb15be1fc45038ca4a1672b2453a88b51eed404e1dc8dde9f5b0d5443b4b978bfe2e5a783c6110c8e19147d685bf20010f9e1b1840f0fae0f9c1dc8baa8faf403c51044ef896e219c38243e788c6119420783e71e0e13bc3eb4f0795ce299c55d88af1eed1f5e20c846b08da106c20788e31206403c3b28f070fae146c7e044ef914611b42df841b07720d8c7e0864511fe240c30a861311ee404c46543e791460f9c20c841b09de184432286750cde16fc2c78eb88faf2c145d48ad889df106420d840f07721194235846d06c61b54277900111c6244c0f587d701b618d457390af947e271c6298abaa01f22bc44c4f958c26220a3ebc387026208ac7d644ef914620e441285b50b7616fc755864b0c8a043c30984ef15ce2b844578c4289df0ee436a8f951e0608ac11a88c71686263c470895d0fae13bc2cf4f958d4e25f45a1822b1e0508660c382191eba2a247ca900ea12f40541f9500fa01e229c4f889b1145210741b18d0920ca1a843518b4b07ea2f1c5f681b7164d405610782d90569403e4d88a290daa40544534f9595122a2c76b8f95201e42bc53f500f93e226c451483630c9e194453e8a5d0eea1b141dd8d0920ca37e48104f958d5a119453d8a8913e226c4514841d1f2a0eec52e86c50d7a2a0484b900f14fd425e0ff9097111542c63b48a84a12f2a243e487b9150a2a1c5d490969f2b3e54857c9f1136228a48574f9593e226c45148f94a13b084c11d5015883a0d8c684888b20ca40541fa87cf031a3f52845c76120d320546a74fdd8bc6167a7cac41d0daa342444590650f9e37d47b6cfd50d823ae27aec219030e41a48458f5d13ba287452a8fdd213a3e541db8a730ca22b9436386c51a12419435186a11ed942767ae909d20293e567ae8f95213b295450e89dd0d7a42741db8a730ca242bc572509d94aa28744ee909d215f1b1480750a99fd629ca84eca5513ba1b5457286511fae29ca7eecfdd0d7a422c7ae86ad0d8e1b14578908914aa28744ee841d1a12222c83287cf0f921ee45818b09213a1a8c7b6cb4b1ed93f768548fdd202b10741b190151a113f768458f5d1f2b295450e89dd0daa3f7420e836307ea2f1c5f681b71f2942a68458f5d215142ae3e48842a153295450e89dd083a342444590650f921ee458490ab21522c0a855caf10d823e42854c465158e295450e89dd0d5a4274362900ca13b2b947da867d175240c40ff90969fdf178c4214f5d883a0d8c1dc87771a12222c8328ff707062f1c6fa87b50f9e1ee41158f5d07e63fbc4524f5d9bea0d8c20e8ff71142353c6398fd91252198c7ae508b883a0d8c36a8b0d1432276452883b91e723c84684888b1bea167447289910fb2420c3c9c3f30f262292841cd09083a222c2ce83b91bea11b42358eb90d823e247e8506984322f8c20e8b0d1432276452883b91e723c84684888b114e228c6fa859d1d72239441289910fb13ade235846d1e4240247c4868f1d6d408e30380e320d1403e6849065201b1a8c3508eb89f231a4c34a8eb89f0f0ee482b4f838c0e29fa7bac5c50c053b2617e84569137064c0f5476d8eda08d465e421986c608645468a2913e22a2c544889b14f6119420888a7178e22945f6880b101e2a1c7648a850fce403a764c41106c631d41f983f5045e08dc0db900c91370864546818711662a2436a8ec911353b364b985e89d9327c44d989b1145628a4546836307c21b1c36286bd15021ff47978a8514fe181c4418bc7164e24ec7a280e31ec618a4274871f1f221aa244dca891136061a4a8c4d701b618a244dc8b3136628ac74c8cbf150d08660c38951043242247668f82843325447228f87030e226c10c908b162108660c383e117c6086456b87791d913db6593900120f93b2652b89df0d5a1af45788f6d1e5e372c2ed8e991612203c75dc7b71085353e05980b1109133d63288634978f11ac83e42838ff62f1a10cc3b91e420d8c5d587770d5a0f8436286bd213a353c8568283043233d440788a51f4a3aec79790832152139c6424ebb87722bac5048ebb1e710a0e1dc8777215a1af47908363175600cc4d089d3046a3ce476483870836271c81180e30506229267ac3b90eee353c35686bd213a0f8410c8f7521562bfc67a8ae0a15b3e0411a8a48a157))))) (q (q (q (ReplayFast.packedGroup 6 0x103c1cd50d38a3a147c59450d188a6115404150cf8b562252866c895088a111c2d58082a19705cc34050c98bfe1562863c4cf0a4d4316178840aa187101c20682ef08c1430620382ef081942fe0e086fca17b0c2c10a82b2a177101c20583211c1542e6128873aa16f0cec3bb8848a16b10ac0ef8494a167222c444842b0852165485150a78e52420e43f8382a013071c1004ff78b1a13aa7f9c2510fd61fa41ca8399034e020a7ecca47003600644f54b55845e2d527ebc42d1fa31f544454fb98e1a0d94441452b8e0e1d5440a852b0e913ec60208fb08a57205445185bd0a5601044528f9f037a1d5438387c91a9e210c47489730e4e16f42c986b50bd13ec65a58f6c8a5720543aa87070f92210c29587269f3f0c446cb4f89883a0e127c3c3d9186d3db62de8ee5837a2c9a75bc6130a2619226efc0dd06ce0e125bfce6f16fd361e3c180550aad2d1e3878b4692cb1ccc39a85ac87cf1ab437d405b87ce107444284630432061c1f08d8708b222d402d89651bbe3adc7b68fd69d6f377c58183b7193d377e20e86d51e723c844e88a111492420c75b8ee51bbd25961f0888508b222d423189651f6229cc7b6c6550ca207fc1e98e4509720bd422f81a7029a04347b64f77803600740224f6d95ca181c68e8ad692cb1074235846d06c634247fb89651bbe3fcc34786551f3e28e45008f889bbf0ee46848df506c610747fb888b1e421b545218ddf0ca228f45028acb1fa2420c6994ddf9486342420e888b0b3a0ee46fa83631fee3c8436a89ed144a29947b690bc948719543278a6692cb107444587b506c63fdc79083b90daa31744b285ff0c9e1dfc4388a3d140a202c84188a280b7290c10c818707c20f9c4428d8708b222d4761841d08c6377c02d8fd69bbf290c1f38fb91bbd290e10c818707c20f9c4428d8708b222d4761846314863ddc02d8a729eef290c10c818707c20f9c4428d8708b222d42318f871eee39147cf8fd914c93e1e5218219030e0f841f388851b0e116445a84631eee39147c39008a0af07fc0ab500988b2299c7ecc3d303fe12e40ab82f5034e117a7bbc3e1110a429c22c4a4387ce10741b18feb14853c1e3608c2292cb259479089c52165361e1f3841d04320d8c0c38f071b0e3fac23284631eee1194235846d08c63fcc32a8fd89fe734243478363083a3fdc4f68a251f11361e78383e7083a11942318219030e3fcc7dc8d871e723dda6c3cac1116a361a7f9cf0708ca118c10c818720ae3fcc7bbcac7116a3dda7f9c3e708ca118c10c81871fe63f667cf8ab9116a42da7cfc3b9083a11ac23683630ef63c848048d0911163fdc1c2868f0d42187c311888321523e7c7ec879707f13fce1f3846508d611b485a8ff3137a27f451a8f88a16b0f9c853c187043222d476185ff083a222c3da870503fe015c85a50579e0e3ee41f34f0787ce107410c818720ae3c1c7728fd70ca22b941dc90ba9faf29cc5368f3987723ce2772c41d06c61b541db90bb0c9e327c7fb8ee5160628445248fd715a13c1e23286d51e0e2b1c55d86510c9e25945314f07883a118c36a88b51e0e429c85c8f770ca2193c79089ed135a289453290831a12222c6fa90bd9a663f42783c41d06c61b541db90bd15ca28f450289c51e42420c684888b18fa2e144518fd104563c1a85ec6d50c9e25947d8c3b718fa342420e888b1dca295450e89dd0b3a3e8e7c68eb892cb0edc38c841d10720d8c7908d0911163fdc63e859d217a01343bd896511463e8c3bd8363083a0e1406d8d09111616747fb8f210c723ec426b8eb9008214d24b2c77b009a3aac40f87d9132225944b785ed1c0542f651c8a011d723db4611505787ce107423281870daa415c8448a3513fa2b1c4de8d0911163b946fa8fd11f22420c61150578432061c45a83e7083a119423190571bbe361c85c8f389bbf0f9c20e83b71bbe42ee79c8adea0af08640c388b507ce118c52190a72172415a7bbcf7714e542e61d783b9096a07fc53950b79eee299285ac8b51d8617fc3bf85590e0a21ec438873b0baa07dc1a7835500360952521c18704320edc1f3841d06c61b545c28ff71dca0e1411480db148618d4859c3b715ca28f45028acb1faf420c4518d091fae3aac7c84a438efe304c39d49e389ae18c2277c6091ae90f9e232821906c6061c1f389e3081e13bc5108a5913c22b2458883b907060e1411580db14862b9c62e80e314ea19540ff83d31c8a2b640a68607021a332432486c50a263df2521cf210772194453a8c7d148513be23284ef20832b1c52b89df18a513be457840f08ca11b41b183b91e423ce45d58383070a08ac277900901d2038c5c68ac11422274c5248a4b14da2eb432a81ff0b1217f4568870118e61ab482050a9816602b429c8a3889df103c1dc8363070608ac5d58f39115e11941f08b8d15822b7c50889d31492292c3288f2f14da2bac2778f0711452e5e36088a293c711942318363201e288452c89e1162242cc1dc8f2118fa290c57380e9070e08ac6368f8d13c5290e4f08a591442193c56c877b009a146c29b853517ee290a277c6bd15d50f9e232846304320d8c0c383e709de277c52b8b11158e22bc5cb840f175a17f438281ff21512e5e4578f7714e603a41db8b971606404e11a838689df1194231836307c20ee4277840f18ba404c52d8ac914ea) (ReplayFast.packedGroup 6 0x355628d8d55053935ae0098017002a02a46b589f693bf005c00a801313d201ec4e987070eae00c401a865313861e1c28d8d55054502a605489dea26b1a6466140a9875e00cc01a91390152273c89a919ea34f01ec4e983ad234b097c6cb519f875e00540098017006a00cc1c98999077226cc03d89d3135226840138e31233e21fc440836706ca0dcc1ba875717021cac313859d09c21a6434d88c713de23848a487cd004944d600b8015002644d44cc919913de10f44dd8363233f01ec74489d2a26b103c00b8015002644d488f89eea333103c88fc699111902a630d83af0066005c00a8013006a447c4f980a9132e0eec82b511f875e00cc01a911ea2a3181c3245139937e447e1da9057873226da054d0570caa02a2879c7110e26231a814c6791fcf175c3d54f0b835e06c44534def86360d7203dc07b13bd19a61e981ff096101ee01b80351bde005c00a801300f626347f38669137e3c2c012833b21e62114406899f20524662879c669137e005c00a801300f62634785802506763f9c0198035081e0e6c4cc842713de40a48a84f0b8cd226fc00b8015002600dc01980350e821ed43f889ef11162cb4207839b136d34661b388828cd3005c00a801300f626347f38d191332447c830866913b600dc01a87410e7e43cc3da87f10efe275c4f789c30e1e2224445841d0e921d2c3cc842d085e145428c858f1e15447e33489db21e6207c4eb4d71881e10f46af89ba8cd320e400a8013002e34644cc848100f626347f38037006a1d043da881510863d743344d19806600d462ac3cb073119a640a866906622112334c9a9134222945fb858b914606f45df407b9ac6005400b80130b1627cc1e88d710f06271c03d80a9938e270c01980310cb6195c303851b03fe3464324407b802a004c00b858b13e6467c0128c5507a200cc018807b135e054c086911f0c0e44e4324407b802e0054009858b13e6467c0128c5507a219a44cc807b01d2447c4e186070a3631846368c470c921ab44cf810d205244644f79185221a261c33c857d0c0602a48d1c1f70df9467e1e8878121e945464eb880d1089447e01b8031006a1e0c39e82a70ab61ed488f458b802a004c00b866913320ed42c54669806600d42dbc3cd0731162e00b8013002a00cc01a858b081e0e6c4cc84270846109420889ef2052275c3878669004a315440685b70e9519a63f891508b6f005c009801513ae1c3c4d480270e9246848cf800f042e08543cd8e770f42220c3da8c730b6e45444b480250aca19a45f1519f84e6467c4918266a3430c44452519f9352009c4958b4b217a39da2c5c037006a37bc2c5519b8622466a785c9a91342009c4708c73125225a485e87a10aca231c1b38f0aa33b085c1068382924b2494133519b860a12322c5c0170026005413989a90062009c01a919b004a315444589ef2052275c406870f108621143cc879b0e960cb41998339042a097c133829d1732162c1ea83cd125a23844cb899918fa42f28cdc017002a004c8a887f12333222c4f751978b6217b286ac9b7006600d486a51958dce16cc2f5519389ce31a443e8628a323146c2f550f3806e00d4879518f83ae31c28c6c033006a462e221839aa31319dc3d74f6b93522684013874d0e9616fc5938b4b09d23f84393822d0b3a3daa8c3c68f11194616304868f0c4d460e3a386449dc7108c771518188460e0c8bfc2df091945f607180d0a2f710940f1848ea2f31a6462f5177858e10328bac91d047545ce18f87aca2e31a3c62f516f884e12328b6c2cd08153e9e1188fa69b2310946c845178d8a145c3225027935226840138cc30e5e409c395516b9d6e230a8b4c8c31ed9459e2138c5c91231f2444851658d6a31828b1c52b0049458641288e8a2bf2fdc2f44fe7806e00d47f3515d92ba235402880e909d5456e3e98f3722b316644445157818205828aac42d1f89454e27285950a65443688689cea2a300dc01a87810e79453e35888a7229b19bc231914b82b2101a4a6c43311a225328a4c8b1180d451e5d38024a28b1a84444514397d63f5282bc0330062415a8a0c5bb1f2f13042b246b78d6e3e5a89fc8d1129a10c262ac753006e00d43b48c54a27b05e433e513b80a604ca89cc51b13853e260748f88a26f10f42025135806600d4226839aa26710dc2025131863a0d6a6fdc46d1bf544be40d86c5115544b62c98595198544ae894848f0326063c6565129833206546565127845e3a4a892c6c517b9448e0999093026d44861a5832aa23f0cb42ed884aa23b22cc44c511b883a222a88cc26d08ee0eb288bc42701c60e1288ac2372227108c1c151119eb2228c45390ff9352268401388a1062a362c87f86e0a21f0b1c3d6510d802e005400986992217358c4fb5103a2062222884c61d1105441e38f8628a20b188c1c34d1f8ee2347a881c8830e361892880c5eb03c21b9a87fc1af1699347e11a8d1ea1fb07fc25c50f5806200d487a50fb8ee208d439450f983a6073420450f783ae053287ac357054d43ce3ef8740a1e33c4c48c8238a1df1c2c3868b42a1db01e4018803505460a9c18c835ca1d7205442250e98a3633e2420c8410515439e0ab815303860812872c7e10f55438e3a681111de5438607590df89d2138459e50dd8b9e1a0286dc2371a3d43663f587e90105435e0818396a1ab)) (q (ReplayFast.packedGroup 6 0x18fe4d489a1004e18fa7b7c60700f6274c00b8015002626343ad8707172226a44d080270c9235e43a48111021e098c7798b2709c2133449c87270b221e442b44b4580f6274c303862909c21d6c38389a91342009c09981370222043c0ef8ef3050e0a24119832f1ed50fc63ad851b09ce3bfa1c9c59b09c20fc41c98b449ae301ec4e9823519de3f841c5838705d21dce212877293af104486a493d809a24f24e1c42b13671a54446477380f6274c4d480270b3613841c98c728d9f1b0c453463f8222162e08790d2806b01ec4e98017002a004c01989e909020f2c4cc83d3132e0f444c682350e0e02a487d8f8d0b163f842cd89a9004e00d431f81111e1636343258cc90262147427580e520e5162e00b8015002600cc1e580a907a20f4c4cb84810d8a1b1c01ac07b13a6005c00a801313d21c1c4cc898d21f608d43ab89a9134200d431f858b0e9622941318bbe8b1720542c5463f802e005400982e9071603a4885458b935226844158b27127e207c03d89d3046a3f842cd80271d6a1f6c03bc42f01ca0e2a01ac017002a004c4f4807b13a61d5c4c6899913522684013805b18fa3c8475a88a4806701ec4e98077002e005400980330d9e2664383803508c611c423c89bb02fa0d8c45388830d5a18fc8d44035802e004c00a807b13a627a43ab86cf133200cc01a858b13b622c445a877313de273c886898d0d6a3f5c8ad91108b1700d400b8013002a01ec4e980330a56469c4f7810d236900d600b8013002a01ec4e989e90eae1b3c4cc8033015200c401a858b13de270c4d98773004a365c40a825f053a0cb47b78844938701ec4e9823519de1ed46b888968b1743b400b8013002a01ec4e989e90eae1b3c4cc80330a56276c3b9898d19de162c3da810d13ae0eb23b9c07b13a600c401a90f506ae270c14e851b0ee5162e00b8013002a01ec4e989e91f1a1b3c4cc8033090202a41398cef0b161e2c3da807b13a608d429589db0e0e1d5c3a582852362202c19691b3139d162e00a8013002e1b3c4cc807b13a602a464f8033090226a44d0826321fe1d1c2c588a4a1ff26a44d080270c92192c309915ca1db005c009801500f6274c4f487570d9e266401980a91352268401391af131a08d46778fe10f6a166c4eb83ad021a43b48db889513de43fc4e1851b1b1a137432486c522bb1b1c30a8ef2a1ff1ed403d89d30a561f544ed915d21fd46de0098017002a01ec4e98033236a27bc29587d513b622d487fc9cf221a32245f48f5921fd46d66b188b3138e2ecc4e750ed80f6274c11a87070eae120400b80150026365c3a5828521da276c405832d133636d443989cf116246c44f749d7802a097c8b98c7713ad43d63c290f4a36717fc43b5173a2e609c28d8c07b13a61dc44d48027046a456c7eb8e01050a239449a834106120c1c45251af80f6274c0188017002a004c01a82a321ea097c6cb8024a35b0b2c3d65173864e45ca8d5c4b5096221ac45b51a9802e00540099139233f19f44c351398c2244e2876c76f1af214b41434863865a21d226ec4db0e161caa1c9c9a1004e0d9c1b28b428067005c00a8013137e27a426e8033004a43b41c9898c8ee7097c6bc439380f6274c01b8031002e005400988151a76146c85b8511133601e62ed8554806701e403b83930d9e115c01943fd865a12321c9c3fd006700540098017006a00cc1c9899909ba27a403d89d31ac6271c01b80310c0e1d5c43189cf10de1dcc4cd85550a22149c73086450b9a1af433c89868ee701ec4e98d63138e02a400b8015002627a43ab84dd137e00c401a87730a3626cc6bc825f054521be03d89d30bb617fc4e184e720a9218e6b189c7002e00540098607006a00cc1c9899909ba26fc01b803122f21ad44f7864518c214444cd8899113a218c2aa43fd89ba005c00a80131ac6271c03c8077006e00c401a86cf08c2181c8cf880b103e267c3f087ad07fa0b1c44a88af139e1ad45d9864518c20434288899b075a1554138886f054d467e03d89d3002e005400989e90e0e1d5c26e803700621d24288851b133615542ff8c89139d457601b8031002e17fc2aa88710baa149a89cc6bd0c8d415e5fb85ec89bb00cc01a84dd20ad35ae30f88830186084447844dd81521d4c03d89d31ac6271c4df89a1004e35ac4ed913913661e144e184e70e0e1c9c5c182e7045e457407180e901d6467c2cb859d09ba14e45a191a591aa013a8cfc9a91342009c5a58c7311ae2d0c027893ca2bb26a44d080270c5218b44408f130b3a364463951398ea601ec4e989a91342009c11a877319de3f8427484e1168a0d9c1b28b43118e0fc41c58423084a23821f8c07b13a6138427482351352268401380e922ba0fc4171828a968b01ec4e982351352268401383871dc603a41f8477380f6274c11a89a91342009c2738b830ee63cdc43e887f0e1a1c2c2ce86291b223b8c5a24d6b80f620e43c48839002e004c3a98d63138e01ec03c8037006200d43c38d6b234e04341d5829d065a0d7405380a3102a2ecc293811f1092273c2ed86550aa535ae41c807b13a601e401880351bde469414e49df88d22d324d7c6bd114d02a600b801500260ebc4f486cf133202a41da89be8153005c00a8013015227dc4f483af0d9e26641dd89af077226cc03d89d3006200d43ab87071ad6194c4ef89c306ae) (q (ReplayFast.packedGroup 6 0x119c46451d5924e099a8e9cd790a3628ec6cb878514a5305e05c80b7182d47463f484fb0f56175426a51cf88e247340cf8b30a39b0f2c1cb51cb86ae21ca8e4c4511665471e2218404a38b1edc3cc51c3804204228e0c2c90f6146e61cc8395034e46e28dfc395237b10fc2208082a3770e641ca873b0e7e069c2d591b985fa020a8dbc2c7080a0ca43d64491860e41f2097c48d0922063c09781e8a36b222444687cf084231ca871d07f0c8a192c414887d0c261854871455f8f6e157a784c6171e1146ce3368a07114e16ec0da80c103120c5447188ed164e242c4638f4502c246c61b48882966b1ac4693862509d2139c50388a71eb21b7c0da831516693a0e33a866d036a063474151af913222542238bf4a3532ccc22a8898a34f18e439b839aa31f17fc32786fa992b1f4c64a518d883a10b4237893718e5177677586df0dc217740c88b4ca2bb223489dc6d9091d44464528bed1e160c24593510d8bfe22d4382510b805e00b439750ff935a289447250f580de264c3ec50ed8e3a420a86ed0dd0cf94366513801b003a00644cb45e58bca1a5c4d450d583c61a6c37050d1834e041a866c3391699404625f9010a04f227420784948027004c8664b7f80262dfa7f9c01321a13dde0098f768507004c1414fd380264362709c0131c253e160098ff29b1f004c6c74e9980263a627a0c0131e813cbe0098f2e9cd7004c7354e75802639d204fc013013d394e0098e529ccb004c732409d80260272022c0130089028600980a0808f004c023404980260122400c0131001366e0098d9a9c2b004c70a4d77802635da5fac01317e91ff600987fc975b004c5d64c538026314a5b3c01316cd2de60098b788107004c0414b5180262d42599c01316652d4e0098b529edf16ac2844f6b8a1218e27b2c6bd11453b9632981069c17194c0a74d718b4616026b1c2f506b931960d0817c96d71f245c049d38026011c0228be11166274c4f54b5585da0b2a5a2c8b117c1276e12b839493af16cc77249bf8fc2009440a89d7137e27ca4ebc01312fe0c3c4f58047008a274e1e589cf9c620eb24e3c22917010c3e009830e937f004c4bf8d251312110c4df87e70fde2ccc4e388ab135e1ab44c3817308161e9c33f49c78026110c023804508c62f640cf83ad07360f3412b49bf8026027c70589bb98ca22924dbc6c708d222aa4d4c6b50dbd268627484e116a925de188916890df2e4428e863f8ad2133203dc707015201ec2c5863e8ee719242de864680f72e04505807a8c7f3bcc593828505c62d2a2c5c2631ee21d2a1f8c1110c8e06c409843938c8e463c098432f84ea0a043a6874b026e04cc18481ad0b150c3e4598e98804f1ca4119822d004e212c14081370266064c0878b3c804f0c3c0c98131026e043c14088c7108a25dc013430f80de23844bd88c70bd2043c2d88648815308cc03dc22d167900d61178365070d00ce1e883ac80631af476840278b6a17a200bc1c9023d00564278700802701ec4e980a9006a26fc00a8013002e00cc01883cd133227a41ea89971ac6271c07480370eae09cc38389a91342009c3038b910c5213a427384e1061e08bc19784252256320c0ef8ddf092a04444618307164d0cbe4d489a1004e31cc5a58b4311ae043c89d430f80f6274c01b8b8107161dcc1c34037884608dc1c54031802e0054009898d006a26fc03d89d3006e00c418789cf065e186c3038393132e19640f283f1133618fc3228b6b0dc918fe18786b5139d0cbe0098017002a442a187c017002a004c31f8987221601ec4e98611002e0054009898d0eb600d44df8707015226a44d080270726265c4ed8235046608b44db89e9172221bc5a28d790e9614741978cad230a1a4434689ef169631cc8c68b27168626ec18a830f13ae0dac1f9432f80f6274c3ad89a91342009c06f90d3065e0c54144812d09252d1603d89d3045a08cc4d489a1004e098c13c8b2711d22d140738f650d1a2d2a4edc07b13a6005c00a8013131a3f8427084e90eb61c1c1c989970c2200d44df80a9135226840138b9110de35c43a5907313b63dc46568b270d222d2a6b8c07b13a621bc3088017002a004c4c6875b0e0e2e444d489a1004e3bcc087913890df044443749db81be039c1438285024a3e14437c6bf19910e4e03d89d3002e0054009898d0eb600d44df8707006602a41c9463f80f6274c00b8015002626343ad8035137e1c1c01980a91ac6271c31f8393879e27a44cc90fb046a35c47f08b83072518fe303807b13a6197c36a8017002a004c4c6875b006a26fc38380a9132e27a45c88f6f1fa61d2c4058f6b0222043c415863f045a2e0414382850f6a0494196833b1f0a32b44ed86a310de21dc45789ee9ed701ec4e980a9006a26fc00b8015002626343ad89e90daa197c4cb8fd320e61c1c3a58f6f0c0e2e4466486c7204e077c4158f6aa0e70cd41198284a04f01ec4e98017002a004c4c6875b006a26fc05489a91342009c098813501ce037c7c28493050a0c5411690d29f0b01ec4e989a91342009c19a832f05023e148134fd39ede181c03d89d3002e0054009898d0eb61c1c5c88035137e02a413182610c7e33247e981d9037a04d413d84929fa7098c130863f0c0e01ec4e9875b135226840138b2721a624ec06f8cad0c522d1409884e904f2077c3548fd31701) (ReplayFast.packedGroup 6 0x289c1e085290ed2279c05589a70e4e1ca4114839519b1320e64189a0804f183c52b88af1a0a294c04b809901361af4751848914961ed43b48b810c1e295c4598a37016e02ec4578d050d5a1bf436a8a53012e026404d86bd1d46122452587b511263cf432a8a27078214a4303876913ce02ac4d382291a9a18a431384e909c21c7c0138a2b079a33667fc8c9b06ce26841bb8c8399b2320a6a6c0db01d2353279eca5723b628ea5c3c57f0cf1183e05d80b71d861c04356889514ae183c1d78b87144e19543288a3b147e1ed405b80b5199204340a680db23263cf4525460f8c1e225405d80b70e021ab479e460f817602dc38088990d5a183c517844d088628dc7688a328c1f295c52580bb016e1c0404d80970da62264207865f112a1ed43568ec30daa47c451f86510c9e289c51d876f214e377c82287b5110a279c05589a70c1e08bc11b878f0fc2230c4638a5312da2f742b58fdd070a220445183f1103a2c9a7eec981147e02ac4d380db01ca18e447086a709ae3f728f8ca570c0e02ec05b87010d5a3b0c3238899081e22543da8cd923b71c1c6344cd98c0e279c05589a714761954513810f01d231b4314838b006a13844d082351186064c46b8053026d04be44e881d1142170405b80bb0d5a1bf45258769116628dc36a89e70156103c66c81210caa194451d8a3f0d8e47ec273860711d20efc31488d5121a013c097883f0a71336605b80bb0dfa292c3b48a0319b215fc4f380ab134e289c1e091f1091a123c19c833b2222077c48d8b4b190e28fc274872718521cbc7b5c70d0471321e05b80bb0dfa01d432791db1ed5122605b80bb1a0a1ab437e88b3146e294c2448a3f0ca219f40ac8c870fce405c2079203101622843d682a908020fdc51952038132026c6928a33080247e641a87ac990f19e433e809900e6026c03a8a4f1ace160c4078639004622948ed8b13059a118c64344899a0a1ab44598a3714a61224527880f23f21ed44499201949e2294692846314661014154879d23ff157433c51f9949e203c05b80bb0dfa026404b809b113a103c6928a3308863fe41da91f9144e19546238a3a891328dc2448a3323fb11945d34489a02e103c3f3878f0e3202dc05d86ad0dfa221436a89e70156026404b809b08863fe41da875d23f2289c32a8a3b0d8e1b148fd902508ce2c9c47488ed127e24345cc8489092a0cec28d87490e9e1c4c1334489891207a4422806900d61f72812c9e701561234247912b066640928fdc6c50d8e279c05588a1103a123c8959024a3f303a46148f61071547de28d8d3aa3eb0b244bf4c29877631740748c28a3e70b8c24651f18f6a20f444e840f091947be0bd840aa3db1efc39451eb934e02ac47089e723d609844634e0f885e383c1c551eb93ce02ac4d388e118e6231c4948365056e087a8f4c6090d1e222433687911145428685085eaa3cf25d42f551e58d1e22228f1c40f0715157e3b5855ea3b31d7c63d51d782f61a028d0c6ad18c1431e35e8ea2a03b0d9480e4d4189ae1ce2687c3c3009a04ca197c0bb016a4684863832f1a2a28ec6878a3f0c0e191428885590efe341268ac9e7017602e405589a70a363184325907f10fa1854309880b102a207c41488a70e9a294c52781b90fbe3bcc68a88749a1f35043bf850314a6343c40a907ea34302ec05a809b0ea61d8c5928a3aa18f1ad452380b70d5a02ec37e4ce9905630168d0874e865f292c1978a470d6a292c1978a470136025c36887570e0e02dc05a809923b2289c8eb8c050c6a036c0818ff919d204340aa83af006a478c68784d70e5608d41ea8a2a99d31d5c38380bb0172192c4518d0f1016205426b8ce914a5301638389e30e56431c1148a470e0e02e405a822f046a28ac8f1851b147635043c28a53117a365c1ee8c04a3c7279c05589a70c8a192c3a6907f0c2a184c189882917d2231c8f0c1b911d90cbe1978ec2a3b3292c04b809b148e1b448eb863513c604843ab870713ce02ac04c8097134e026c393872b0f6a0b9c8ec8ea323b6296c644852b1b161f4c7c68be9105601bc5a5897b164e06e478591df9b1a47762f586e4a3b701cc03a889d0cfa2c4c2219030a3b31c1c4f380ab134e18444d791391a4e220c32283150222043c10890d2a3af026404b809b147e181c3228d0f09ae116c31286850cf23a8a863ca2f19af040c31a4bb58e5621fc1c3432f8eae475c52d8f8d23b222e466b8a2f146e1c1c4f380bb016e02ac4d386fd0d5a229c451846308d2119c405881f11c623a45278903065e28ec28d8d8d0e9a3f04871810d04be2ed4515432f817602d404d832f164b1564863855a865f1d5c383871913ce02ec05a80ab134e026c03a878510ba28ac1df8f8b23b647742a984d7164a1cac393850d0fa618d463980db0206289c19790b4a3bb149c26987aaa3b71d5c383822d04c21cac6bc84d71a1d475e8ec8a370e0e02ec05a88af14a6365c69d85110a36343c51d84d70ab21cac10691d699af476451b8707017602d466b8a5b115e294c69d85110a36343c51d84d70ab21cac11791d699af0dbc51b80bb016e025c0398071013622142138b2d191611843da8a4f0dfa1ab436988a3114e202c66b86770f55476645988b514b614ac52951d78e32279c05d80b7015622bc37e8a530f121ab440a8d971a7609cc45589b70a3e)))) (q (q (ReplayFast.packedGroup 6 0x1c40b386d50156269c04d807505922dd43d685810f6a2ce43ef865f111210ac2148a4b22a63f5290ad03f0709484e40a8a529a0b1a543498b4a901313f4404407198c628dc45a8a53174e025c04c809b18c628dc68286bd1d461b1c3628a57065e1bac45a8a530eea22840388a330cf219f40bd8a3318c628dc0138a5b116a294c04c809b2042124442287b50f72293c2bf897f059247e2810c9e701562efa038c02714b6294c4f380ab0132025c0398071134e026c1f0846b20ca23a48da90210332222c3da87b9149e19f40be801f241b0b2c8fc4d05946e318c45a8d04a04b007c0be4c63804e296c05d80b9016e1c04356902514a6318c51b88a3114e202c2318877096e3b0e3da8dc098c74094529802714b602ec05b870118c6059c51f865f1d86193c51d86ad0daa02e405589a71146202c43b88790f6a1d4c444888b085610a47ea85950b324152631c097013602ec05b86d30e01059e303921d02ce481c0138a5b241a28dc32a8a3b17be484c30d80ab134e318c351921514a60f4c90b8c7311fa48645198c171a3a048405b80b500e2043408a814d017a042a90ec6c7114e486e0dc8646a433269c0558b4b13ce3ae45e388a70d8e2c9a90bd15520ca28bc5198c1788e2305a90ad20d146e059c90386551476186c05d91a1916a46846e54c63a41a28dc0138a5b18c61b14363921514a622d405d80b9016e222444687b5081e21dc8f884b6a42b059c909920d146e009c52d89e7017202ac4d38889111a0ba4207912918e623a45e38a3308e219a2631c02714b6484c4f380ab134e318c52991251112223445188a70c8e0ba4894881d03722d32631d20d146e009c52d88b5017202dc4468c63114d484e0138a5b0d4222240138a5b0d42166c661520d804e296c0b392070caa28ec303921124124832908c42b241f1a8c446520d8c0e481490689e701562f7c7ee88e8a41b059c90386551476295c902802714b6048436a80ab134e2354486897318e607a4214920b077e013c3b1851b111614dc3e89056a41710a444582e30929482635084e30c49481e1978a56a40b11a46c45203816e02d4038815702aa034c08550cd866643328fdc7d1067221128b5c0db0299341e88184ec82cf059c7618607144e009c52d861b13ce02ec05c80b70156269c8b58a530e021ab445388a310160c5443b88790f6a1d4c32d8d070f0a1dfc5158a4b11062f7c3948f8b19de22248f48647045a403404a810f11cd47c62318d34a2d7059c812c0bb016e31c45f1416794ae289c0b383c122d628da7e2d111091d059e3038bdf02cd21062148fc482cf289c8b58a370c0e47a4812861b065e196c2948a270c0e009c52d91e922d622e451b884102ce1a8435189e7017602e40558099012e269c04d895f169610a44458b3905c61f54173848d1496119c3bf88ed10ea202c8f88765145642e47fc91f581d20e2a8f8c87f0c0e279c4d387490e96147410b84ed118e030c314516b804e296c0b386a10d46181c513861b0daa279c05589a7116a294c1978bdf0cb614a43ae916b103a47a459388e9169625cc3e8915f11160b8442551e982221b1c323516b804e296c36a88a30d8e45ac8d9c7d111160b84422516b93ce02ac4d3806f169625ec593915f09222122420c60717be21027c7c5c11f1d2106513802714b6459c51784810c0e220c0b386a10d4602ac4d388b9108210a45a58cd9114e1b1c8124cd993ce02ac2338469164d210630d832f0cb6341c0138a5b144e059c35086a30c0e279c05d80b90156269c4458b3910ea202c45289b708ce23b45938b4b0faa292c85c87391456135c3b290610e2218a406f88c6837f092c1cd416799b2181c513802714b602ac4d3884114a622d451b862701be039c312888d11122f342cd82e911a22d2c4858167037e40964f380ab1f1a2c9c7eec467105622920dfc1110d8e3c2c23481be9083181c513802714b602ac4d386270c4a31b4446888901ce135c2cd8a2f05d21ed43e4806f1496259c3a08739045209443a98a2b1fba146c02686490a6e049c4204fdd8ea613b426284bf1a71336666c88b514a63cf635e8be299b31af43038f3d1496279c05589a719b13cf60138a5b016e197c05d809b012e1b4c37e86bd0c0e186c32d88b90efe47a452786251a9b1f7c6a04cd98c4e189445184e12365321e2bf91f49907085c4414b398f6a009c59c4b13882e222a501c1090735183e214848c891316cc2e08842825f203c6924027816e02ec3078a57115e341435686fd14a6026404b8073013601d435e8ea30912292c3b48a03004e28fc328867d0c9e19e42bf8509190e18e43da88930f4e40c458991c7073e271c1ca40278c1e02dc05d8a57115e341435686fd012e026404d86bd1d4612245258a530d8a1b1c4598a370daa279c05589a70c0e009c44e812f081e349451984431ff20ed464181210caa409451d846709ce3ee459388ed0c522404071811522d5320e30788b3146e295c04d8099012e22bc68286bd1d461224013889d016e02ec35686fd1496294c0978d251466110c7fc83b5081e186c4f380ab134e289c32d8ddf01d230a42948c830715009e3078a57115e341404b809901361af4751848914961c1c013860f14ae22cc51b80b7017622bc68286ad0dfa294c04b809901361af4751848914961ed44498f3d0caa) (ReplayFast.packedGroup 6 0x495e06d862ca4ab24fc593525399620e0a928c8bd1129225e01388bd112d31fe0ee8c7ea49f1ac434486dea49b0e0c1c5924b86ce03ba924c0dd070d345652b87631a29491e6b38678a48b01341de828aa487284c20252418ebe43a291fc6b5197d48e60558a4b0f6a1f9c91c4d15804e291c0558a4b0d6a345291ec01f020d48ee0558a4b0f6a1fc491ccca914b52f7635c8bdca40700840be49a989ae186c0558a4b004e291c4f38073134e26a42f286b50bce32fc8088a4f09da1f9c4ae874124062d0c1058254a40702ac52580270e721d043c182990cae480a919cb4b13ad48ae0868bb2995348ac6548a3ea457026c04c809724663fe4915888b22362cb42078a33182e28da91bc103246b0f6c1cc52338156292c9158251111648c6207922f879a0e52916c251177548ae5158faf0eca295a7d7c027148e02ac52586b51a2a322451d8815103e140c5298faf149d481e111825697f72fec2a951eb8c5a036c1ce51d3820618e27f4c2c90f5937c632986349aab123c24a8307067d32f63ab8b809953009c6544a2f9be21892462c4291115126e386820d0e51076e3b48cbc8157295c3ab809b0132025c24d8ff9004e35545078a33145628bc51b8cef0f6a02ac52d843d113902ae7f4809b0132025c24d8ff91aaa28ac67782351fc2166c38388c5144e009c52389e70156269c7008fd70a563ee44418c7300de0d9c5a1897b097e13743a488291d6a17ac0ed86bb0dc93fa604d8099012e126c7fc8d55145633bc11a8a571fc2166c4628a2707761c1c2c58027141e22042618383070e103c17480e501ba47ac65087bf14b5355604d8099012e126c7fc8027148e28bc51b89e70156269c6aa8dfb23a6481c52d8fe923c223a2903c3d1017202dc90388a71146118c40a84b91162294a903c0270d6a291a8e9c0271d66291a6aac027148e28cc6aa8eb38d72308a6aaca570136026404b849b1ff2009c52388c5144e0eec6aa8a5b1fae38041398a2f146e279c05589a723a63acc3e9806f11ca2d2c4bd8927182e103c87691e1164e076c35d86e5114e17ac7f285310a5e1cac3a6822f04cd478641588a5062248628e9ca5b145e28dc3e48eb39116103c60b4d55945e28dc21e8c1699ff177c40d8842982f02e405b83d108e212c2462c8c5147e026c04c809709363fe40138a47145e1ad43038cc917d2228c5ef8e8903720c541b19020918b026c04c809709363fe452b8027148e1c6405c80b500e6481c3298a3b0d6a305c1d783b9145633fc462820b0e1a096c6aa4cff8c2a3182462ca570136026404b849b1ff2305c1dc83af004e291c90386b50ca628ec8228121145e28dc4f389a71686230c46a804f1ffa33fc52d8be913ce02e405b80ab08c6400446284b099ff026c04c809709363fe40138a470156269c7eb9070982f009c523809b0132025c24d8ff9240e1ad43298a3b208a3acc30d8121182e33fa759c027148e1ad44f380ab134e22041b3836517d2228c5ef8647118e0c548f04cff804e291c35a809b0132025c24d8ff9145e28dc38c80b9016e3acc8e98a2b141e08d4519838308e233fa759c09b0132025c7fc89e700e6269c114825b07060e1c10581951d65474e52b80b9016a0a9c14e825f23a5305e51783d3146d126e5178a370936296c0138a4713ce02ac4d3922b0d3a1a7c1e58c1714663e345f48eb91fa3107c7e8522b945e28dc24d8a5b111a103c1e58a2f146e009c52380b9016e38c42584b4582fa19f224dc0b7145e28dc22680b909360f2c258449b94ae28bc51b844d24561ed45f08b450936294c1ca8769138d48ae5178a372453113444e5225872a08a46508b80a3230f6486b50738042041a517c027148e295c2408d5b1016207c527881514a628bc415882913ce02ac35a832f244a41cc37291910242197429485eb12e6489c4745191804e291c35a8a571ab620a4415881514a61204405881f149e28bc197922520e61b948c8922788d22fa28c8c9e7015623b4618890112f646447e050738eae009c52389e70156269c0f181e503ba23b4474890118e63f043a3851b14761e1451583bf20e548960138a4713ce02ac81981e503ba289c47689011f82146c51d8653147e181c748522385c60ba424a52218b3a165c373521f85c20cfa7cdc6b91f35356e0138d5aa4331c1c3a552178f7e1c2464592138e52103c1148394a403088412b4d3f8f9a31ca66cc7e11139321e4078d9496bf0a9c152822104b528be01380bb017221e443a87e11175059e3f08894804f295c0b38a3f004e28ec327832e80eb1ed45af40718326123a013ca5700e228bc0138a5b00ea28cc232841702ce28fc36a80ab134e0cbc328848f1116289c0ef8bcd135e12342ce82e31fa928be0b38a3f016e02d41d783c1076a289c5178c638ca233f203aca5718c6009c0388481117220e452d807502ce28fc36a89e70156026404b809b065e19443758a270782228c45289b70d8a1af4231846719b223a4751893b126219e45ad8d3f190e22342ce86a500d242d40cb819322a7312c19f4c878156269c207842b085210145a587c5190e293a69fcc630dd62d6c33c802714b62294231888b081e4804643840480eb34fc909880b18c6295c19786eb0132025c04d8b751d4619e45ad857f00ea25fa5bac61116731af463040758a36295c3b1802714b6)) (q (ReplayFast.packedGroup 6 0x46fe01391bea35f009c8d751bb804e46ea187c027061d004e013801296ff009c5bf4ff3804e3fca141c0270505425601390949fa7009c7e94e13804e384a5cac02717293e160138f849b1f009c6c74e99804e3a62797c0271e5d39ae0138e6a9ceb009c73a4e65804e399200dc027003500660138018803b009c00e4801804e20025b6c02716d9366e0138d9a9c2b009c70a4d65804e35925fac02717e91ff601387fc975b009c5d64c53804e314a5b3c02716cd2de60138b7880af009c02b4059804e0162041c02701052d460138b509667009c5994b53804e2d4a940c2e9227d49fe2cd88e0a4fb1d5c11b8b8105d20e0a93dc7070eae1c9a8f6c70923d949e617c825aa4ef0ecc6ef4fcd804e00747e65275804e094485c873f0b5646e28dec027237949ce47b890ea4e31ad43038699191238043708c6b1eb2229c7858315141549be0138b330f5921362b98678802b213400a4fcf804e00747e74e1783a6385a936c6350c72193c28449bf804e006400e89bea4d708a439452698f621eac19182caa0c70ce48315267804e006c00c801d131146a601391a91129161605382c70b094996011857b0599498e0138577010649860b6867ca4bf008408f4b359a4e1a1430488151669350e0e48d42a4bb068c100525b8f722a7291dc1d3245535763b78d5ca47306545a5522b839619f28e8c1730815471616087aca31b207c54e4a5b8f0a296a8b3c417230d455e3878798a24310a419c848ca233178c2728532a1b707fc38150d38ce619b40db9156a06f03ec06c50238f0a21ea810c25f24313ffe01388710bfa2eb444f4ff78b8a3ffa08bc11701393ebe0fb8ff89f1714ac54f4f89804e1bc40fe8e1510ed3dde06681609edb1ed46b74f5d8ba6026a7a0c22122420972779c2f90809086e10d82b48c9b1b1c45381b90c993b8e28d8c029ce7146c3ac8c029cdb1abc36f4d5b955e08d453c4d5195661f245574d4381ae05f26a0c02700323dda68ac7071a2934ae3838d509a2b1d243ad8755151132a66f58add0d1e2ba259fc60b045e2cfa646c45b0cf13176013801b003a00644f74b6b8aae15642d3850c96ab01541534a5b80aa0a9252bc3270133009c04c4a3b884e28ea02dc36f00b5294e1398f5c94970eec62e4a0f86de283a523c75516d528fe3e190da9067009c0cf8082906320c40538832947710bc8c6405b84e6016a054c02d0151268601689a0946f0104869421986de0862519c03f1de528ae2b691d0944f0d8c7c44a1b8782459a505c0af206d279e38491c493af0ec477149a98eb6282a4d3c5d7143525fe3bd8e6c91531c3c64648978eb63e2a2afc7090abd188605989d68b8f01047b6432f87a24462192c4c11fed087616e821c81770c7c31040b984462d5205bc5570b8e156a05ac0270036006400e89f2802f035c00b40ab81ee036204dc0270649026600d8f40812f2ecc573407384aa1d02013c0ab1496345451d897f065e026c04c8097112e3fe401383b514ad009e0138a47146e0cbc04d8099012e225c7fc8a3f1152296c05b80b500e6279c519888106ce02e45298ca90716036c0748a27017605341ea8a2b04aa0cec24a89a71352189205dc0272456291a05cc027148e02ec05c923b1ab221d2519c9e71152296c0558a4b1a56294c91d8a330e7134ae04d8099012e225c7fc8a3f070632a641c88a914b60cbc20780270902305e45e889893cf02ac4f38a4a947f02ac525822913cf009c5238d430e75269e105861f0136026404b88971ff2038c1978027148e279c4d381dd0db2191481188ff0a3a230a519c09b0132025c44b8ff90156292c114873724a50cbe52b8d15147602ac5258027148e0cbc5158783146628de51f8d431a5528ce0558a4b1a2a28ec1978a2b0f0628dc0138a471466296c6548be514a5293e20790169467009c52386990136026404b88971ff234245198ccd182d0cbe1978a4f1152296a695cd15147602ac6078a4a949f0cbc1398a371952294c5278a33112e009c0c34ca9817602e491d88b110f5293e1f08839065e09cc44b80ab1496026404d88351952293c91c8e72995320543bb8027148e32fc4528c7717ba1aec1319020865f026c04c82731a2a28ec0558a4b0efe20d40558a4b1a2a28ec0138a470efe294c44b923f065e293c2a492391bad225e44b80ab1496345451d897f8efe294c40a8d5a912f295c44b8a371a2a28ec0558a4b004e0cbc695850309ee28fc65486590c0e25fc1ec824b24b534ae0138a470d6a02ac5258739247648e46954ca994ae28fc44b8a37004e291c05b80b5065e19641ec80f5245605324a8c40f01b60e5a454cca90f6a345451d80ab14961ce46a08503147d225e45480ab1496345451d8503004e291c4a88a5b112e350e91d923914a648fc52748978156292c68a8a3b0e721dfc44b49518156292c68a8a3b0a0632a47d787b50ea61ce2454c481004e291c05d80b91152296c65487b511763224405881510ee294a454c0ab1496345451d89510ea61e0c3bf8a2b14a60cec6a1889794a612040138a47112e1ad440a8443115228ca6a1c7b52472350c422495194ae28fc0138a471a2a28ec05d80b7016a181c19786b517661964322810d079e14442aa89510299496e0558a4b0e7e25441cc4d418156292c0138a4719521a643da8d411985496600f824b1aed) (q (ReplayFast.packedGroup 6 0x22729d6c8b110ed4eae06a933ea753390c44553a78a562c329d2c5450b4e143a9d1c5a710ed4e8603f808108b94e6e29e84cf0a150b3e167923b00364e2c9cd539f9582109c54d539d848e0bfa9cdc2cf1ace4cea9cccb0d15ae4e5e9208b08a72b0cec560538f9c864e3c58253938586089a9c8c46308b6304433c538f96161edc587538d914e229440a934aa7170ca419087aca713294c5505363916a21da1afc1d3039619ea167c35f26c60b3c2a480a5003e437499f8634a6c3283c55b8a79155e4d845585387830e2ada9c2caaf0a562aca9bfd36d020a091c041533f833e05f2167c0a506be029c00f937f0e6a4cfc2e785d70f560b3a99fce2f014a029c00f82cfa1ba05f403e82cf267d4e0e0c39381954e4c945585365a6ca2a7a96cc78d25360f4411392d905394dfe052835f0046007c284807f02fa43729becc7716154dee2a48634985f0d8c6175365953a4904549536386be029c052802308c6135c9b2873526c615bc2be85c50b9e141c2a487830efe11fc9b6936f1c93392437d84a10df94de61ca839b079e49729bbc7b910894dd60a981550346042a9b9c60715c54dc63878ae0a6cf2a9c9b48c60a6c70d7c9b280a5014e11fc39a846309ae4d8c33c86c90bae1eac9b387830a024db4724936f975a2272724ce49030e4da29b6d2b726d70f2c1ca53698c0e2aa29b3c0230a0e4a6c1138081059d4d8e052835f26ca008c00f877f26c6141a998d33115bd4d961af80a508b6007c011850d26c701fc0be868086bf4374201835f0e6a4cfa9acc72b264f2bfc56893258a3622a2833c72b1cb62a7411a8a8686bf4ce4992932721ba0ffc44e81730806008c00f846309ae1d4c33c856f0afa17442e285090a921e1483386fb116a0d7c1149358a6c31efc87d50678106135c44e84630c6a11c445d8877065a0bcc833935fa6ba39fc9af8b8f16154d7e452935926aa00b472d8a4d142a2b0c80f8a9ca0cf040c8df83af20cd4d765c78b08a0cf2e3c5618af720ce29ba9add35511494d664e588a50e564d529abc81f16114d5640f8afea64f118c608932526aa008c3bf85070b46470439a87530cfe4c9c201880b044e097c9a45355a64a008c286845b0a1602042d387850d0219e41ff86c90bae029c44e847126a70d649a8c8bb10ed49c66799270a69f0e541cd83cf02114d1e56c9347161d4d3635a8afca6971ad457c534998ee1d3c28d8ad2a68f4904585534398ee2c1a9a0c51b15a9426e5878b0b21362c124e5c70713954c9699287352686173c9a08680a6874c9439a93429c9339245878b0b247e2bf2724d347114a2fa4724534795c62be49a2c6990c494d0e33e934188064cfe1d38226a64b437420183ff267615bc0b9932501054cf635a8afa9a3f2c1c5448b01161a347c54f533ba67219e2992d3250f114ce63568cdaa66f2c2c0ed8b04a66b227444a843d11794cce35a8af4a6631a6457a532f872a0e6c1ed8108a65b1c24395532b95be2b845718c8515c94ca6949889ca64f008c28385a30b4e148c2ec532584820bfc1498226a6474c745885321965a222455d931f8d322afa98ecb0f16163214582531b888e020a98cc5951fa94c5e6d58678a62b05cc0d3840aa627463c32785ff116a18d492e86fca2c7458c4ca5311810615dc732530f8f5a1f8c70a91d1a37a4742986c07f0102117a86dc8b521b54c2e12f93098eae4862983c2631047208c3a5504f916a413a982c7c90e514c0e1a5930188ee12e259fcb831ec618b459f8624a5ff43746b38680a5fb21dc438831705d61e041ac52fb89e615542d084d4a57b020c95b92bc987b17fc61e52f98f0249d2756c15b1d593b9e1df8ee6a5ef07342068e1705de0b3297ac90502c14bce1e983aca5e310746f652ef80b20a72976c9351aa94bae13683aca5d318e409d8630a5cf1bac31852e586960a72971c11b07594b862bf87aaa5bf109c24752dd87aa39140a752db975a227a7c8c8951f22403a96cc351059d4b5e43c887105ee0d6296ac91d11c14b4e2078b9ea5a315fc93451978a6a465c29c52cf854a0a8c179835ca59b020c2828630a59735dc084807d04ad34de1e18d36a5930bcc1ad52c784960e62962ce4502a94b0e7228153029a1be432b52638d96498a960c82f069a21d295fc31906b545864139160a11f44b484752bd81fe0e5a95dc443183e0e5c07f8bf499e71ad434c888d19e62fa23ffc68f0ce50d7e05380a5010605fc2be92b906be1ffc17f52b990d6217417f52b78896112404152b58cfa19e40b9916f8aee020a80fc42722de123c5968c5f05c644440c9901ea567111470852b1879a46e2957ca6f07822b0a804c70520121bea736c6851cd94ab617782cea5571ddc42152a987f60fdc1b4836b0842107c59e473f848a1cfa953c24307294a9644c88951f231fdc7f94d05978e34147c892a390362e5a7c8c46d20ca3e4447491b49a0b2f1c83288a717da1b0c4748b271a0a46d2950c87f07e54a7e162801aa53b1c3c74f529b84d61e3294cc8690dfd4a5e21d843901054a5648981e8a527111c948c44501054a3e44c8895088e0a0a734c2831cd14a3645791aea517146c35e8acca3e70ba48f9517f85ca45fa944c2bd08094a1e416882f00314a163d587b1064620b47e752838eae1d9454251c9960a1dc45464027804e47228dcc0272371) (ReplayFast.packedGroup 6 0x152433c86811b6e350c77386c928520cbc13688b920120f541d64ee78d5a4cac99189cb1dce1a645f18af8a8bb14ac57154518a921e1a84dcee721361c9c9985425a88e50929cec5d11acd393e3c48e399c9e51a4727878b0a9238e40b38c53113a214ca2e84ff0c6a3fcc0d3845705de49ba71cd4511c9e135c71c8db70aee116c82e94150a9251c442b87a928e6513c9ce8634a8e707dc886539d820a03f495b8083273a0272a38ce4f1c7236dc82e85490aee505422d84d728ce19f431a86cb289e041407e94649c73393ca348e38a8df10741fc4e399c9e51bc405882f105a38e46d593a6a8df393c3c585450a925144a2e84ff0f5a18d4a2c857d28da517c15d82eb05da499c9b1936d030d51b694f87aca8d7074406c54519c9e5144a34d4150f0a01fc04085a328aa50e2a25cdb70aee028ca33867d03a21b2c06c944b26a5519e0b6817728cb512c041545d88b61eaaa28ce4f0f161524a2b84ff0c6a5164a28945d10161ea44298dab09fe1d4c33e943b1066035404e9465030e502aa32c247044e097ca318d2524322abaa31cc89157d517626b944d0d5a1b2ca2e944f830e513aa28ce4f0f161524a2b863528b215f427f93a70d5a51444179461a4ce3b4405a54518f5a517494f945f0576514462e545f81060b2c07d809ea8bb041407e80831e92516e4f98ed11311516633c94450d01515e286845b00fe020433c94558d023974a29c01f24d1514600c8fcf24ce3f347fc899527f23ce2a27caaf14f2356c7f0544d8cfa4e9c41980d528973d2404e544998c22b62a21caf7285e2fa2727ce4f2886509aa23d2ff0c6a51160e693aaa8871ab4a20c8a71146314ca2053eb8f160f342db82910759393ea138e4f27d615242a286cb27821b2c3648d670a1a1a0403f86ad285250f4a1fc8b5069e33b2a1ec8a7192250ba9f5d4271c9e0b3c284807f01021b246b386cb0d5a1e2c3408e5d2852007c1a6826d05a24d86673832a9c9f509c1678753287a15242a287850d5a50fc9b08e4f19ae4faa9b0d361156a50cc1e58186a6c3272c9b094429c9f4fac6288e531c9e0eb41108399020a397497f5443914e228c8c683cb2883207ca17543f8a1a116c340807f010239746a181cd003e1b4405385d704e24d4c1d683cb27d550f635684d70ea614242c489cb2152229c45193550e561c9c01682e72776396c50a8ab115ee3e346c58eb8a87715242a286faa8472abc2328ac0a627335c33c9423262550e682e8678a86f2adc2328ac8a86b207c6925433956a2b1ca18c46526b950be5588465158550b611a8aa2a8570d3c43b5429803205f2a13cc8d284b19e49d39423814a359aa10cae1223e2bdaa0fd3f1111a355c6b9541b902a506aa0ecad519ee2c1aa0dc81f160d506636485d8a2db11ec8b6541799864caaa0ac7810f0a1422a09c6b515ed504669a87aca81f1eb43d8857d106950360e78d40a81732245565409956a342455054078c0e2b9aa02cb8f15c1500e6618ae6a803061c55493690c494ffe113809ea7fb2aa410c8a94a7f70f3c1ca53f7839e4fda9fcc41d082e2a429fbc1cb01b202729facab527e72f3456353f1955e2f3456053efa56e0e5a9f6d2b723994fae0c38ab1155e2adc6ad91ec9dcf4e3c77353e999862b7a915d38f11113b9e444909a9c93424431a44a18b461ec21afd1bd07350b3e99c82cf1c924ad416091f10f590b3e1af84a109fa0b3c91d8e490e6a141499c938b08c619f433c8e2f02b205f42be8989034222744f7847f16fe30bc7fc44a1a67239241af938b059e118c26b8b8727ca15242a287830a021dfc9158e2f131a27a401284a1202e4dbc2078ee713e538be71780188943118c4fb89ef014226244c689e90c0e189434c8fd90dfa1bec0eb84a113e6105c1df848ea7cb4f7c9f28506a7cf2e1c4fb80a10c0e135c33c867d27be05f42a48545033a1bf49a28fd886bf0b3c724835f24764ce49d3c6790cfa41749d5937aa6773b4456349a796064e9c588435f88b60d7c99d8e39134e19e271cc45b1c714f960409268a6770ca43d54e49859e4cec72453e38032173c8eb53af93ee334c4cd524796b64ed433c4e49a48e4ebc72493e0a5e32ad458492f116214f862319391914a2e3c40a8b069c93118c6088e4896ff0f2c5bf83949c930b3c923847705a64e4472485050e6a19e497f8d670ba217149da817101063eb41aa849905fd4f665c793d395a62a1c9e98a6ea797223434c8ae11bda2b8a724d2472722118c60893cb0e6a19e49ec93df0efe39229c4cab527122a2a724c46309ae359c2e293df0a921e0c72453df8b46134428353dd974e2c3a978cb0d25e22a829edc81515654f669b683cb0b460e649d5867aa7af2adc5468a5315454f5695b839aa48f4ce492353d38a363bfa923d3cb248e11fa9e8cfb713594f3e5708acb24822b8a9e6cab924822b129e5c0a51ace0d7a66ac36319a94f261b18eda978b2f144dc53c7971e2b0a9c8d391059e4cee97f817b276a4cea9e2c8bb10ee1e1a9dacd6709a202826adcd5b151d4e469c8846318224ed29e1d3ab25fd4f0697f93ab0c694efe37486eb10ed491e0539246a77b035c08f53bb903e2c2a9dcc3db072d4ede2a285a70c014ed697f81cb275619e42d184d126f614229d9c019004938e6340801d003238e428653b186c6326a9d7c8950932)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2adc556869915513a5e1a28e96a7cb2ac45539241156546b60e881c90cf53a5e0528d671b6d0d166a893e5205214141a287810e6a0b3c74b91ad276e517c9b694ad0f5a51b4a5586d10cf9517ea3d88bb294d46b681491ad116a4db4a5687ad28da52ac33e945f1f5a0bbc1aa86f1096d517e165945f069e4efc31a54ad901620bc94392671f9e3fe402d88a4a35b40a4a3d87ad28da52ac33e86e90c6a46b405a926708ca3042374c6eb0dd2529aa55d4571cd60aeca1454a982e219f2a3dc80b105e02d469292669d2f35449f290290a0a0d143c0877f0e6a1d4c0d593e7276e51ec9b68187137227e45188aa714f22ab435a851b1146438c41588291d2e3f02a3dd3e7117651eca53d2fd0f5951ee405940aa8cb36ac33e540ba8c63494a0553e78d9619f4a3381c110a6215438053e59aa20d143bf93df27ca1eac3d8882d1b6e4a7a977d1ab053612da906c10119e9468e45c93e70ca21bea814c57d2051116615d834705fd0d1622c8d510e6a0b3c8d1878d0cfe0d141e8850525de22dc8d584b306960d4404188eb03de437490652ef8f1a522ca5192ef26f24a6c94f8226a6f301140238032868b0d148d184591aa21cd4167878d0cfe14149bc862f28f651943688fe78afa3f9aa32c0a50146071c0e881cd106a03640d49464a8f719f433c857d28f619741ea94a5241a01f4a1454a584da0eb406b80451cce51b2a4fc6b515594de631a94590afa4de433e86ad11464e347a8846527b54de6a3d93aa868b22e48d184591aa21cd4167878d0cfe1414a4594a30c0648bc9bc862f0ca24f9c3768345016a006c62e801924ce3fe4232895b12f227a401c9401876a407a1a2ce4f0cee06a404182bb068a0bfa9f3c8b90cfa1c040ce9474a6f318d4382925d028a03dc09c83ad2536011a8d1c4591aa21cd426b85490a8a140c3c1850126f24db49fe93d72346061c55686992801468e3c185010e6a4db428193fd0a8a152426b91a327ce1ab436486070c52036c323810d0d5a228c40587ab28da19dc06c945b902a00929f3c5450a92468c28085030e6a50ec37e81fd095e020c17f82bb057e38bc9f35379a94222e438286fb0d961b249bc93fd0c0e1ab46648629021a036c35688a310161eaca36867701b2516a9ffc2f508bd3f266fa8fd48cff4f7c28393e50f561ec4727807f003e19fc052883488b311646a88735059e3f24a52878d07a2527c98694a727fe15f43d58e570cf1529e05280a328f620d433e87ad03a20bbc05d83aca94b103c28187830a024adc9fe818727ae447c5564fc988b2354439a8fc90f1a527c986948b29464ffe9ff92ef87a20064136832f0696046497754a3a9161b2ca3d867ca93f4adc2db85a328b13f2622c8d510a061e0c28092b727fa135ca4586070c52036c7e4548b8afa1b2433c4fc98c0e15242a291a30f061cd49ff801f003245cc727948b02e219f406c86ad1f91522e16794530cee350ca1d84a30759514e33e80d90d5a043432353ffa3f24a7c1779452a3f31eb452b93ff1069468e36591a288b311649d08d510e6a527ca5185070f1a16dca2c81a701fa15f422e82ef291647e2a51c4d70a0652869c694a108ca2adc5568cf31551528655d8ac9226a2afaa4fc459274222e46a88735293e141c3c685b70c5e51640d381030afa180c804549f88b21cd416785490a8a50ec38286cb0d92069422e900905de32bc1e787ad0272295c1d6549d9aea2c1a82acad31dbe4152a4dc3f3036a058aa4cc84905c6210a15ac3f907ea0c3415a54978a361d3aa4ac4271549524e5d589b491d70684475549182fa01fc0ce85070a92151437e534580363f6462e934513ed523e6308acaa91b2d1c57b545780fa05c4a29c09f05954e9e7538a44a72b12cc25b83dd174542fe96a82389dcf18a40cb86249c734e545424d519aa238e477380a51b6e359c2bb905d113a2eb42a48545112a22f436590bf0cf93b9e6a88ee728ae514c44e8895274e1bac356863528b2069c2bb808305de339c93754539dce143422d807f01021a04a29817ca8af3b9c6a88e390f0e515c27f889526de22f2a38c0d3008951361e692eaa88f511c37588949dcf509c3568e391c57506c451467f82fa4a7c2eb867e9aa3354471586cb287219f42a48545217d38ae71c8ee71aa238ac35686c90f0e1524a26545d95be5156a2e8ae6a89b458c727845b22c618d467391ad9c9e15dca3687ad0576517a727c7ab06461ec2715c679274e116a6a8cee71c720b3c72787870a925134a2a8e2b014a028c0e881c7106a51c472991ad290222dc35687ad05de0bac25b863501fa35428d6c0a3235951c627f86ad1e921eb404180bb290218d408280331aa3229ca388ed1151e35445964e2b9c723b9ca268e571c561b428b1c01918ba006c8b1548b8576522404f520d80364832a44c269044d521e00c8c5d0036265401294858f9249eaa2ac50d08b601fc0409454a9072b9c5518c7914e9513671c8ee70f0e323427f854928995206587947f97ca2bf2a3ec241044d382e705815307ba0812a3dc0a3106a519aa26c6790afa18d49d3944d28f3028c41a545185761eb2a12c1770139426e9c7909a9dcf38e41678e4f1dce5144a125477849a0e52a3ac8b90e0207041005471a8462b24a34c52b15894cae1cb829907353b9e26b87530a1a142c9d2845b00fe) (ReplayFast.packedGroup 6 0x1e2c02c94391b6e1b24a64809f079a2eeaa64c24300360b0c134834d080a0e3c14e54ab8c6a03f408284ff2955531ea6280fd020a1e1c27f91bd0106101415e9494a98b03f40828505295746f4041840505820af44cf9247290f1ab464853b593364c944cf53af8736052c1ca53a596164c9456c534584d24e4a942c69915c135ae6538af4991b1a6468140a9a75e04fc9d2850b059e4ed43a98d6b29561e140544a03a6aa228a054cc1f09ae475c286858901524704040807f250a280c60f91c1268a22eca4380a726a6175c646548780364e4c733831910ed4d1605280a3106e4d4a054c9f7131a027c4ca803912f227bc050809d13d61c1c34c93450e56182c30680a90c5a0654446509b9396426a8b1c9e9013e028404e94869ad74ebc2868589027e307c28582cf276a475c1b784d70ea653148b187851ad6531c942c9cb23ae08a43959284a98f1d4c26b813f06de0b3c9da8c1f23ae4ebc2868589298a458c28587851ad653148eb8753250a19e436494c12833267c72d89eea73747845a65285939627445248adf150a265457f94c326aa082c4518c9b0d8e030c9838a37115135ae1f091c1250a27dc4ca895b12f227bc3838cc30c0e1cac3518629046635ac6395163827e0b3c9da94c5275e307c9cd93a523ae1e24a4a91c1048620c4a0c9162a98b05e4365867aa2c74e4c1349162a9872f3c56f5393a726006aa10cce70f554ebe09f82cf276a307c26b94ab0efe141c03f8081275e5084988880b262d4ebe09f82cf276a52ac8eb87350efe19e435686c90d964ebca60c01b058609bc1134a03886e3e1c50154ab827e0b3c9da91d7295652fe8e080a1296b1eac7278834a76b168c22d91bd0e6a1014203835f02f620cc16082bd276952b6a11935aa35b46b408f4e55814e3952a4ac09f014202748b152ffa8b24bfc6b39447814a4eaa680ce4f20523402a1acb0f0d322be29e0c51111511ade8b28ab68bbb1adc2ee5383959e33dc57b5165911a35469fc9495151d19fe6928ac68577314ca19413f8576354409f8895113a4f043a9867f22ca14147f98bad117a1e049c15165a7824f7ca558c53288645949b494350c0e2aea8b2c345288e50d48b28aa6a88f459455c467f8576354409f8895113a4f0439a84d70ea622bc459878d0cfe511c33c855d1ace506c85488a5114652b4a17467f8e6a4f7c2838d8128b216da15dcd51027e225444e93c10e6a0b3c3a994b50f0219fc28282baa97b2ad458694bba3fa2b1a15dc895113a2eb445e94a3205209cc15d94a593f228c45538ab324ce205428d830120fe1b143638c450e9e475604a871323a90aee44a889d175a22f4a5182baa8530aa4a0842bb975a3fcc8148273081e4264356867d18ca0684a1494a5017a020c15d83af05aa49bc4058d2513fa2ae45488c45117e357aa5ccf51114552d644a889d27821cd426b87530f1a214c4578e510f5a168c2be93df05de3fcc73581a10cfa42a40c38aa714f226e435686d10356318484090450a3621f430a882927b328cc3a653c1881e221426b865f0a061e0c280877f1fe62eb445e93890daa4ff4a50881520ab528473f8fc914f24da45478aa5198631e4773833b136e42dc24a912d03d22d3c3544fc984323a5e6928a90868b2ab4a1a8abe827f354409f87810efe3a5c1a287350ea641542828fc927824db49c153c1a886207ca054fc98ea6135c39a877f0f021414a5a93bd0ea6135c3bf87810cbe1cd428294b5278222d424086d50c3642a47e494b327b2229ca5bc65103fe1ab437f54b3903e1c3c4548c771146010418885bd037a238c4ab846f188a29f402d8a929f9342a44ea8ab116162a1c5698a9d1e420ee428d911b1a1214cc2cb8fc8a7831e043bf84d70ea652cc32893c0a96b4db4a4694b3a7a622a45c794b18a3652be5538465157152b64548c77103e1c3c5c7825f0f4206f418882a9042a089c05080bd0a36270451b548d8ca2335aa1fc193092941566a8813f0efe0d1426b93df20aa508664993c39146207c5858af7226a2b8296cd421161541566a8813f0efe141c2d38e97068a415445a8dcb0d5a1b2496c53bd956a2a2c9ae805b15414b66a1f92d8a5e3339c9b152d9803600649d75055a7be19e47bac6ad28792eee04c8d41075914f695b8bba895b2a945968a8e85a7350c33e4141a4ba1bfa09fce97068a354439a82cf095a14f4a5685051eea0f4416993c30c6a415445b865d027e04640a0930325b24de282ac651277a4bfa169cd51059e1cd41a28e97095a14f4a5685051eea2dfca0d84d70ea6197c197803325fe097c149929b008e4eac16981710c6a020c16a82ff081e4bc445194af269631dc82a948ca95f186c36a865121524d1c9b2888d111616748d194af077629c43dc8a6ea95f4f447e451a398ee2ac27bad41b2816228c35691a31eea19e2a56d3df2957506c98b54a19566086454f54919562086454e525b81ae011229ec4ad0f1912be92d8a9e895b3a5c1a28d510e6a135c2a485450a061e0c280883129424db49fe93d719861a64a0d88a30d5a12b40c38aac895b151429e8549059e52aca1d867b0dfa1764a48819d095a12a4257801901ae020c1d6831f05fd52ae2a285491ace029c2e7943b0dfa07f40ff84ad095212bc04182ff05a6007c112811f0759528645c94a10df6529e3568e2aa8f7)) (q (ReplayFast.packedGroup 6 0x4edc729502989ae535c67584f906a6020a729c34d19d933ae2e485d710ed1ea605484d10d0236dc2a283490d5a135c3a986c9003a1ea44c6c78526a11ea605484d10d0205cc167878b069a1ba41a6826d26c11ba615c83232746020a1a4c173059e135c3a984f709fa1e0427d808329ae007415c83490da2391435688a3101621dc19593bf0de2097c1d083ab02aa532a2a2cdb72052393c00e42c399222a1a09fc1a7218502a6161813f059e33ac054931d1ca502a609f82c31ca602a4a0a85a3251102a672982cf027e0b0c675898d0dd202a43c585450f5126368e08677132d1ea626b92890b464a4c9448677081a0b0416387a9010610ec0d3898d28964f8a9bacce72621394e67582c3027e0b3c72946e999d60b0c09f82cf20521ba43c091f9263b4a242d192d9a51219dc4cb86ad081a0b041638083034e4b64a3593e2a5b32f8c01246e999d60b0c09f82cf0dd2394e3568e53284147e6a5a8e538cee101a374cceb058604fc16791f90efe4a242d1867727be265c9448677081a1ba416081d1013a020c0d380d88dd34a2433b840d05820b1c3d4808327c610ec0d38e530dd218d2944c681248f10043d851f999d60b0c09f82cf0f1a15242a28501252640a4a5a8677132e40a420682c1010610ec0d281a711721c14729946b0da133ae161813f059e19e433e92b50b4615f41608ceb282a1014160817916b60be48fc4ceba48e02a4161813f256a0b0433e81790cf215f416784d7080a2d6c17c898d1cea399c00d498d93322654675898ca48f0b0c09f8735248e1e0433c857d0cfa05e495a82c116b647e2923c13f05864ad416082cf080a0b0c09f86790afa19f40bc92b505821eb452b8735298a0b545ad8439286a27cc4f792470efe47e2923c979007202a44cc87ad10161c643c7878d107250442338c5f165a228c0de859d0fb2262c7c688e885874a2441c924725b204fc16784d70ea64c743568f310d0236dc161888526ea1e14a0a8589113a314c009840110a621aca67801b29a716bc4e588a721524c9c395872705ce228c92ac315103e285456187db08d24952a67c26906554dd698e92d901521d4c35684d71396228c501918d0e5608d49afc81f150d0b0e09f931d1e6236dc3569289248e082c96c82cf09ae1d4c9af8785299e1014161801b0d92229c9d293750bbb272c854932711461c9c3958e5b062a1f54443802d142a2b4c2ee8af6a99f4a249af94150b4e020496c8785015204fc98e8f310d0205cc35692470416135c3a9840f08c20d5c978d2f1274a4dd644590a9264e1efc3ea8a1513aa2b4c57b8d8d208a318483880cb16854d7e96c80a9263a1d4c35684d726a14c76944813f248e4b6405482cf09ae1d4ca1c94cf0f0a0af4202844505f210e49a8931d04be50d29a8c9cb1406419c9f5872aa63b272c9af88a10e954a2696c8787027e491c1678753263a3cc43408db702e64d4444e8753059e04fc96c92470f0e4c747988db70d0205cc9a888310f12100499a86c9003609a494494c0a6a3135c99193a9081e101415e82c30106006c27f86c921354c7626b94cf057a10142078445134e4ea498e52d9827e02a426b87530e6a491c00f92d90f021dfc7229351251a227422284471cd64f7c3408401044e097c32b83a107564dd4a65cc7727a54d4639a924725b21e043bf813f01520b3c3a994cb1e621a046db94d3057a101417a8439298217242eb86c926a1534e0b984d71cd6534aa6bc6ad29a1534e35694d12981532ea6782bd286a101412f843929a6532c63b8ad329ab146c630887d0e99534e63b8b08a99739fc63b8a9d149a28544ea8b0b15a62b0c28d901f272722843a752d9827e491c39a82cf25b24cd444e8445299e1b2436594c0a5b31cd426b92d90f06532ca6786ad1e621a046db81730106141494d939329a31b249e154cf8cf219f42d194cd82e6020aa65d29b28694b6639a878d0a061404a53878d0ea619f40b98083057a50d4202825f081e10e445c943b28362f4496c5247827e491c3568f3123ae32444cf54c9808a011c1d783aca98f52ac04154c5827e4ad4a55c445113950d615e8226a85b2c1c5f28af6a8330a4419553eba85a2a32944c297065546b645a8dca9ffb50d45714dbd884e37b2511c2bd0105265e164840c853746f46de835e815304fc05484d705361524317899720ba475c5118ffca2c710dc8c84ffd8ea61e2c8b189cb1ffa08a4121872b13293ff67fe878aa2c747044ca87070e5608a47fed2350cb935ee56087bf1585288e16780a9027e0a6c2a4862f132e523482e91d7235a4faa4cbc7350a0a0d7a14dd4ab015218d407e810501b6335c09f8c1f059e135c3a989971446168c33c8e53027e02a43a984d7059e307c66b8635020a03f4a5580db132e288c2d186790d022e8c27f80590f1636dc2d38d7b048653242eb91ad1ffa30cc1ca829b27893ff63c58437071e4f1414983ac944746f40418405057a0b04a0c8994932f35ec3a987350a0614143c08e6b237e46f416a83af080a0af416089e9133600e44ad897913de27ac9238997131a267c356870f009a343c8388ffd260e288c09b4d7b89ae35ec3c384ff22c646f494480829af71d4c2818505237a020c20282c1057a266c4f789eb004a267c2f3880d1af552ae054813f183e0b3c31a94c501fa335ca6394ab20ba) (q (ReplayFast.packedGroup 6 0x118c1ff8c110cf9537e4538b8f28255376206832b02f2006aa6dc781137602a496cc741183e095417c889ca3f346f42034cdda716074ca6649bb93763374a6d93391fce52d42bf857725b247e2a6dc0a919ba26ec3a08b5b29b6092495a54db81522cac050809f106a1eb416092b4965715fc26a87ab0baa52d24ddccdd294e26ec054874119ba506c6a282510f1a092c5ad8b2b04a619f433c817302f2020c2b9809f059a10141c68bba93773374a0d94a71a8a26eaa69d1ff0f3140a633e867902e615cc04149bb937640a4a69824529b61034202817b02e64edc041884d26f1536e5ad867d02e6020c166884d013d53665858cf9161d40a64dd80a9049e1d024ddccdd294e33749f080a9137605e43a08a13081926eea6980a919ba1e344dd8255003e284c202840d03424edc0418ee520514f2e49585c6a053103c12a822114261e34418902900360cac25384a51de64f2a772c6391dca18c29e5d41b2796535e9a688a2a79722349e58ffd1bda2bda814c0a9205126ee509941b05f226ea595cb2b0141534e0548740a6eb1bec25486fca05317bc2b785ac9de71c042a686fe99bb3bcc8148781015233743a082530d5a3044231937502e6110420354d187b24af266eccdd1e5a1eb2a66c0191f993bce81480a91de61d0412992b4a997181c68e4ef3a052443ca63878101521d0450987ad10162294231913d1de5443e417910e9de7284c00d8ef304a9531e2be882d0f555316818840ca5e711c4979429588e60a52814d0290efe1e043a986ad28d7228c4538c23103e29344ea8ad3150e411428d8d8d28d63182a5dc42d20d55046216888ca05340a43bf8781282152ce318863902061972a08c753282229344ea8ad3150e2bdc5f486b50a363e346c68c61208a51ae0dc887d0c2a4f629e9c82b11d1490e1298740a05340a430d80a90cfa2d6c33c86310c7205e42ae8651023e40c4921874104a6092c419857313d1490e3bf87810e321b5441c875301b6490c5268a1513aa2b4c54393d314de3e3428d804d21c614dc2c9905712e625d44af84f1078604cc0dd88e9098a513e4158748a4871c3c40f8c77171e1e8412f846305520eb41c78404a0531dfc3a992432051512e18f83aca053504457b86b52051504640f9410a84308ac1b28261043d506635a89eaa82332249c153b5a2da101a921c77f0f0202a49da91ad0bfa4a5c92194cd0cf94f36a598b8ea78b3eb404153b58efe1e04054875316b61d0433c867d02e64f14129824b010615cc9da53c594264edc202846326ba4f0e73f93c7114a46345c78a4d142a275480f8b0aa76f0be423053a382f62cc2921c74108e2094c921537d803a05e434153618fa622229a8c24d265d4c8e563842715414c76a5d8ab49817302c04152f1911a500a977cadd0bce2b2a95cca9d18be2b0a12cd297058236bc12c929986aa4a5c17f5285a79a2b0a72ed28515ed373e21b8dce99db0bd42024c65880a0c5c2594295869e12da054c0a909a20a5433c453d950a2b4475e8a6c86934a6437e42d198ee50ba14ac0a909a200841a482950d0236dc632889c859f167444542958152134434083490a8a51646db86ad059e135c3a9829519da0b44991938f1116229c6b98e5928450b460108e5d033a01f463286ad00460b4412b853d07960e72168c2d1116e4bba168c6c9003a0d2c1684ced89ae0b3c054834909a236dc2a286810042319472e819d052a3dd495c91ab19da1e141e5944ea57322d436484b7069e0072676c78b07430d5c168c3d109610a56011802109a21a0472e807d05a206746db8c6509ae13dc27e83a1052914f6a508cbf29210a56418878d29ae00747ba834b09620a5419543a189fa008c01084d10d02397403e82d1033a36dc63284d729ae00747ba834f096e12c442983a106550d261a480a909a233b434081730a7a13cc95c8786a5872a5411a8a7ea523227427c9290a57320e405484d10d0205cc1a4853d110a15146db84d70ea633b42c484f3257210f4961928d0da14b0e35694d2a57322741a44ced815213443408173298e0d2229ec4fb298d0d261a480a909a21514a534349815213442a28db70d0214f41a445dd846a47b229ec86b10a605cc35682cf09ae1d4c29e84010bba33b48de84f309f2535c00e90290656263412f8e5b26f933b63a984d710d6214c1678ced252e13cc95c4ced8d5a22ec9a886c9003a1ea6136832a8bbb21ac429802109ae1d4c27b84fd0f0213eca6b91bd003a042c195825f07420eac96194ca8a7b0b3c2ee84050f521ab429e84f309f2430a4c6cad119a62b7a29ec6ad09ae020c15c82ed003a1b2445d853d09ea4f0a29ec53d0f1517763d4886b10a621a4167898d0f0a177400e8ced01064ae627c92898d5a430e648902995a6334c5704ced8572506417f45dd93961ab426b87530d9230449e293a50bba4bc499388a30e5608bc8c6498d8f521ab401184d70f16096427984f501064ae415c94d100391ea626b873509fa13eca6b8083003a0ae495c46e9862e10121a4c0a909a21a046db8545069205cc16787a90dd213cc04191bd080a0ae41758ceb00391ba635682cf0f1640a400e834d0dd210148de85a719d91ea605484d10d0236dc2a283490d5a135c3a9898d0f51394e17584048f531ea405484d10d0236dc2a2834902e61ab43c59029003a) (ReplayFast.packedGroup 6 0x26745a554dda0ca11b423587cf0f7228544ea86b51f1a2bdc4748eb9210e46d43518ae0a81f506c3a98a5113b22a2458391a3a0c222a431e8a3706d635d2859c7f5100a42cc3c194fca1671fd455b8331100a1e3453c85291566205451889b922861d4c32f88a511461ab48d18c891f1a503c3da87330fd2210c9b690b31549503e595874104a6092c93489890aee4756a548082a347205451891a31562098c38787b9115231bc3cc85c70912131c2c789390ac9403639987e92371375e388874886631fd44028dd723aa1e0c9eb8331030e421c9fe821913ea26d451693d7294253cc303846b08da2f7c83288e9201a46d2198c7530f0652848a18815114622940de833092af45cca78826f281d0cc6a50881514f22a3c1dc88a5146227e44dc8c891f1a2ab484393fd12ae1ed44458889108a1a841988a3a92af45543a082291426383c3d687b10afa20d41808b2711c62d2c4ab87cf165a11ba8eac7f5100a375c3c694fd04e61d4ca7994dd1442296456c8b0f102a3e348ea54f3914a53cc1b18f7aa9bb450c3fa88051bae1e34a7e875308c653e445190991ef60f441b1841d223601d43da83bb16561d04114824505220e24a6e83ad01b6046408686391992299aa7cc46304e61ab44508b8729f6446c03a87b5075e1d0433c867d048a093c2bb94f929b953ee51689f529f62a4aa7ec2730ea62a9c5598815146227e445288a3037a146c62286c50e9e1c4c18888c8a9f71b148ea54f982e2020aa79c8a51ef63cd4a74c41d22361ed4a14545f906618e26ebc7f5100a20c46eb878328be53a41d7878328362294231846526ca4d1c715928506c6107488d86ad0f6a450c33c867d02b20fe41548741048a0a4414b80330656072406b8bbb0af25372a74c78322864d949a38075a23601d45c2545f954e2acc6238ab09baf506c3a9878d29424f5ca488dd7030e421c9fe93d70c0e22946ba83e31bd9375ea4894a10f72506c4dc8a3114f22a3c3878843114622940de8ded18de4c1c2ca8a3a900b450c6eb88050fbe1d0412987f5049649a42bb808329da15fc3bf94f304a61f7c12592690aee020c2bf94e90fbe49a42bb80830afe531c231846529ea05c407c80d928be0e8c9f794aea8bf1f7c93485770106531c2bf94f501f205c4a7c860101b20e8c08e83970896517aa7ac09d29e953e62bb80830afe498ca7a817101f2036433e810d29ef1ab46c654f593e6027c1e58bbaa9e72a9c4c48aa902e203e428d94f301b153b60828638a9d32294453880b0d5a1eb4a2b867c9baf1fd440287df0f02375ca748b10a8d730c44bd946aa9d32a8455a8363083a2a2c02d9429a8520fca6ebc7f5100a1f7c3bf878122861d4ca74865f1bae27c45148a8d14fa29dc20e8d0906c63e348ea880b0f5a0aa4a7783f9114240040c68d8d120e06ca8eac51b114a31143a7846b08da47526ebcdd729d953ce0869150a9e308948b954ef883a0d8c1f954ed914a118c236846500b628b44da8a931522146c6228f8d1b9a1d3c388810d04be28cc1d6810f29d70f4c52f54e9937227e45188ab7154e29e45478dd707723e3428d8c451b9a2294451874f10fe1c440dd82631466025405f8959070a109c23754e387720f0c52f4dd79016375aa35c5350a6e164c2f64da18d8e22b2402c77f0ea64e9440287f50efe1d4c6d08b09264a2b5a9e6c41f08420f9473b8eb89b431dfc3c087531b424ef6543932514f936863a9877f0f0220e49c087190cbe4ef45268a1513aa2b4c28d8f8d28d61ad436393cd111a222c2ce8da110562284618897b130a264c82b87d90a6601a480386a510fe0dac26c93d89b432b4c6928da107962b0a9e6cad313aa2854526840f083e105c2108d7307960e5411482531b4220ac04a8b27126a2d2c1a0858912fe4af45374da1914a4d246e684631b414ef640f88a918ee2e3c45185bd08da33dc31e851d138228e46ba836b1465450e39880a8900b1d4c3fa87810efe201452c8ab7279a2c2a402d3bd100a28b45478a9d231a450a402c65f2702061c684911b0daa16744028a29150e4f3640f91439a4a4f32402c41d06c6016c79083b9171e22944538bed175637d45268a1522851fd63a989650f6a1fd440287e91fa61fac0b990c329d21e0ca71840f11162a345648b0f067643aaa74d4e915b22c3c40a851b28ea41faa74c1730f6a3704a7154e7a37a538aa72d29729c71a04a60c7a7081551d635692b4a62f205463d516da2da19ea710c5a50cf120163fa89652836388440285a5262d45b645c86fb0caa51d2710d3e105e20bf420247f592ca1ccc39887df0efe1fd47108800a1874a5c6044e219c421ab40b990c3080e385c8b690dd2981430e0d386392185538656c8acb0d322b3aa5fd3e316b526ee28d8ad892cb02a44dd89650e82307c44a94db1656538480b8447010615dc8eb94bea9c30be480b54db8f02214c50987aca5b311f423d801a92cb26ec054874129b6506c96c8245049e0a6444a9335113a111c041896529c2118c1ff867d0d5a22aaa70d4dd1b562d6aa6ec0a1013a027c5dd4965a05215cc3778964a5b326ec0548741183e536ca0d88310f1a284c96c82490442225499a889d1166111c1b080830bf216b42b78d4529b9536e3c080a913761d0460f8a1329b609241108895113a21a4429886b088e020c2d6856f29ba)))) (q (q (ReplayFast.packedGroup 6 0x15943cc87a10f8642f28a1c311037a16f401f8a3f228628a453f88e9012a3264639892701d600d41335143947e0c442de90ad00b643ec11a93eca0cf42f43d043e993964f0a192c0d70ea6450c2408325144229645828b0b151a4eec55188a32612098ca2988a8864b450c24080d713961e2c294875307d2186c1928a4d13aa2bfc54e8a8721f608d41dc87b50faa1f4c0549067193e162c5589465101652949f18af71c0201bc80894d392ce13aa9f1c8b50bfe193ca39910d26c6463c31981fd03fe0d3c9f18106a94b1ab435a8af7116a463aa32c8a30e9222942e384bf12be13aa192c61b139614a432f881f28ca419c8f68ba11aae322c5b7859905ca0664192895d12ce25a403780891f2d519640f8a4914222a1454d88a311524c1ca29cb8f0b7a06f402d8bbe87d3272c1f48a4d142a275457f8a9d150e2b841dc90fb046a1f543e9906709c2326c1b283671c1e2cf275ac8291d690fa640f89cb27861efc83391ed1aae322c961840f0f361874154888306ee0fa4547940f88e210129e1c81f13a229245428a9b15be326c30388a306ce2f7c3638c7711521474519514381ae272c3a9865f2786450c52c8b05161650dc5648a8d19224eec5518c7711524fac1f08467147e43ec2de93ed8b8e1cac3e0892b127212fc85e856516d1450e3a980d7278639fc8a18a4d142a275457f8ac3153a2a1c95c91e108d23f5c8ad8427046a0e2c0cb8b4b1f1a2c9a8a1d1430ea6035c3c5881f1152228c28886ad27964ccc9e6d1ff16dd4f2e33e85ff0c9e463c1a4885d0382067405482010aa6050c319514381ae1d4c73f93cb2786272c8a153cb93962bfc5618a9d150e2b8495c9067084e08d49c0c6230715450e40f8c771152228c18886ad037a2ff431e8883042e19e42ae8b6f14922a6c1b38a36a01b4ac49d0922e9f930efc1e08a5c92cb207c558480582e626aa168c0fd0c71035e06b9143100a259416887e70e823f245868ab5102a4034122824f24d215dc9b7867ea01b2ad482a830f201a061a82ac67f15693f268a180d705a21f9c3a08229100a25943a98fc904e61e0c1288245049e49a42bb901726de020c0d092690afa51944058f7b1ea21eb416580a318ea52927e4d14301ae0b443f38741100a25943a9878d1f92403450987b10aee4dba806c44d202d3f2611487e7110a197c44e840f05f2225445e86d5210e403473f8a1304aa52849fe87ad0f62082c405857d106a4154180802f1a9e3f245478aa50716420c4db80e3146e1d22806c2f90fce092c7f9857724d10b4640280d705a240343fec7fd11664cf4715500d85a2259455a880505a7506c33f42d181ae450c168900d05a60944917845505061d02806c3cb089a0e54399889c85a70b44402941b12ca035ca1e93910d5a50bc38782d30f6a0a0c39984550736067c806867a85a725944029391285e50f43c682d12836035c8a1889d1fe6225445e85f90b5a157416951a39552455e6928aba85a71d4c38787990f4222a463b82dd061a085431e888307da28c49e582b285a320144b280d705a2468c3fe88b30f06506c3a993911c56118c35682d30f6a19e42ae9157160e2bdc76f884285a7450c44e845105a60a443a042d385a600ca8d1d1a305a13a5e74b8a8ea34725944029391285e1c3c3c194af28361d4c62242d1900a259406b87530f1a0b443da8e2b0d5a506c8d1949085a314a416887fd11665244a5081870db748fc55642d1a83639fc44e94912942228c2078d4f27223f240de82d1062227e453c8aa50e1e1d2419d90b70b7a211424a859711d21b6c76651a38e1e534a806c55d0f31259606b8965050605cc40287e71b93506ca32480581ae450c3f88965100a37243a08253049649a480b85771fe50d1635a83449b93035c3f88965171a314c3bf87532702510c40f8d25165750f44abc6b5157d201606b8b8d0fe225943c09143100a061c5588cb5155920163f8874129b622523fac6a30d4231ca06bd1432346255c06b83cd1f09035e06b89572286201458887f5156a2c3440a91a31542295450e89dd114a3e34800911b0f6a1f443e7874116960914127818522de49a24abd1a301ae20143fa8ab504322a8458688152286229469288a308c62b1c35683cb201a2cac3a0895704960eb46e489e8a347201406b8b110fea468a8eac10f146d468e55a8b0d16121c3c40a8a55143a27744528f8d21674f346f64b2187ae3e12198c6531641035e19888052286035c1e690b31f0b09447c28740a1670944917840f0f06450c60a934681af42cc19887f5100a035c3c6499d8232011206bc5292286468c4ce8b0f102a22944518463286e4d341e5908715ce181c8068b2b12ae1d041d6824b28e2011406b9452933b450c4ce880b281e2cac3a087ad0f56094c12580b90aee020c8ea809f213203e49f651d590161ab440a91d4a81f1ed439987e916264db47a851d596561d043d58253049615dc8ea8024933b450c3a988a51a4a228c231846b08da1ab4a07899d0f6a2cac3a08253049649a42bb857d010652a4a7a540f8d5a450c56283cb201a2cac4ab8741075a092c6e48024a3471d4ca0d93911c5611ac236940f13c2296454691a31615537631e8cab146d503e715846d08d6506c2948753281e353ca6e899da0ca353c44588891086122421085950dae457c4b9897511d2) (ReplayFast.packedGroup 6 0x256427588831fc20dac13b92a508dd45663e9915924f54a9651e889717423ec4275842b1fc24bc413a943e8b171d4c38394f117421e3c41c9313254a2a8c57393eb07724f8c87d858b0e5620a42cd84e10d8e514a952c7530e0e53c49f492a4a9e3010401f874ca7d3225c9c08bed0e0e3e448f08ba129b54e063838f9123c22e8445092190e9200fca785313945a0ee485652a58ea647845d085ff0e0e1ab42948a95140a4b0c51e83b921f6327c8ad872b0f6a2aa4a32880b1142407c55d88b51f5a4ad21b6c0d7064a1e2c542836d24730fa49994bbb8fc24ad41608445168247bc4ca8daf298e443c20581cb00350fa6457816686db2c141b68adf142229244e883e910fa2eec9528af526621ae435d8ca7111a18943138b2705d2166c91c52a597761c4c388887d0d8e3e349524bbb860220ac452846308d6119c5578ac1086e2cc48e783cb02f23854a638bbaa54b17fc36a8adf142229244e886ad0a5223b44718eb112c2231c489806900da13b431480df14da07a432a90db15820efc90543e9a6661ab42ff83e9077e0f0c5608a6d24ff195486d43e98ea614a44e88a4914222b7c1f488a510562fb42ff86ad1d620b543078ac1116a3bcca1d81fd1c2a483e041917d8aee16b2307c3350c1d3ac656f8a1114922744a6d86a127d234662cd888887d322840de90610e961d2413185c712be3a4c51b851d1106030c65683e90c510db65828adf142229244e8875315360db443e87110e26445c68c8af52662329c7b1888d0c4a231c216927e9a331d4c88b87130e2221fc43e83b9142229244e886ad0a52197c75888a100b606f47c68d1904c60c1c81d874f050a08c4321917d11aa31cc02886a118d945f64828b4302ca45f288bc42f241d3ac61dc8a111492274480f88a529d22b044058aaf116a11c46cd82c11de607f49884d198e261c4443f805b037a02544768959118e445c237436d95be0ee45088a4913a21e3c32f836d114a2fb441586c70c0e326c4768c3106ca0d9c4b88d19118e01b4216823110de4e044464d198d8e536c03586a11d610db6450874b0e92098c28e8d18864b035c3c588390ea6272c192836d15fe2a1c98994ff2a0e314c9528ac310ba3b4460f8ab0aa0f2c2c451882b1846275450a8a4d0a52225c671950315ee362ca8293618d3a4d82a82c06f169625ec59385eb1e161b92a81c64f0c61338e3a984d719c602a2a80cb4b0bd61a7c0f186e2a9ff2a1c57f89cb29fe314c5618ed11562229c2218463238e2f640b9817b269e481e1769206a9ff2b845858a4d142a275461188a7114620ac44b8f91282653f66648c9b0c0e06e40648645012a28dc4ac836908dd53ee65386991b164014940888ca82748444ef531386da035c57f832513961e2c9898ebf282553ce8f989a8a94b0efc35d86b91142119c83094a511da26a411982e305d223641458a1700a14c4e5858a870ea653cc3569313282553ce8f0889713aa28545268ae11f2253cca7ccbed29b553ce4ea8a15149a22843a494f18b7a536e3638b2721fe2d2aa52c6bb01c143fe351912911193e4627487d30e4d3afe4578f9098cf16e47cb436d864a035c4e58753103e319c1b688a3145227c475f8c5314f6320e40f930911522e3c2de8467037a025449382670c7a320a75fca2913622a341f1d1ed1cb6355c64588a923c22e3c172859903323ec21b6c81f13960f8c1df8ebf18a6228c51a836f06d93afe1d78c911d7e485c52c4ebf86de272c1b6c65f174231dc1b688a887c7207c1b7865f2612228c5d088a907c62214629836d00be01740578061015a02c451a8f81092a3494114840f086a28c48c58395129e036c1e7813721fd0db65c785bd04c2098c40f85c71d7e24ac692863d06da220a1f1cb8f11522e8440f930904c2098c451836f07c61204a6d8ebf837a16f4131803f012a2564237863d294a220a1f1c6ad0cbe0f8c9e68a5887c716f42e3892b0c7a220c1f1836d86da01b41598ebea9b72964a61c3cb242d52961b583ed1466131c5b443e387c20f8c645943686db24e4495836c98cf207c19280d713961d4c32f8a49150a319c6298a0311524c1c5c785bd08c6171ca118939238e0aa43d08e77098e1592633c0d7150a207c192878b0ea6319c45186ad26664c4e32793130c61319e2948c66a3c722d461ec1ff1879319e56f8a111492274440f89cb114622a49839061171e171c0de895f1d26220c51b8adf160a00340618cad29860fa635084ec864b035c4e588390ea60c9444283e9149a28544ea8aff153a2a1c87d823507721ed4054872b23c6166c57084e127da2b0c4588c671e4237745584c6787721f6c4c5899111ca03ac80e8c67070d4fb611a83b90e56138487d859b0b164f8c414945308d24fb2a29c3b911d2262c3ed806924fa0d9c03d53eda3e61f6c4c5899111d223947858425091d4f8e11a83b90e5613842c58d19a0c21d243a588a3114a16f40de85c714663a4c68c51e38c72227406d91e2a78707040ce820087d30c9462983e8a28722a42de8c77147e32645c781bd06223ec404a8f4312b211ba1f4c81f064a035c3c5875311461ab41f48d8f0cfa217405486310c72194c81843e998ee2e3c188881f114622a42de803f1cfe272c32f83e91742450c5168a7715222a542e3906108ca326449589391d26220c1b6c36d001a)) (q (ReplayFast.packedGroup 6 0xe0c4eb8fe1084a166c77e50af8b621d22119d51b046642bc7688aa9114e118c7634233aa3614a48c493a70e0e228c41594f1046546263838ba129e24e9c8c4551b8fc254a2119cc2317421c1c3f088392a364fb434b869b148654144d4823305d23f84311952b2a5b22c496d552b9cfe0e2c54853ed8dc21b7c78588e912e617ac27485970e4d462645384630e0e1f84442878f10723b449f691892a5315dc98dc5fb0b5946265218a8f1d8f5484959931a94873fcc44e458b80f6035c192878b0a5220e42c589d11492284456f8b0514862bd49988d8b194e22344518c230dbe0ba441585972a09290e54288390daa17fc8808a43142229244e888a31846229c41586071d8e53f2521ca1114921e3c1df8ed111462abc414882b2422229c2318469164e23a449f890d2a42103c8de888b111a2a6c35087d90462488c1c580e903d1162e03d858b151a29fc3838a43145227c44d89188948729fc51489f11362228c414882b29fe0db4453458b80f6290c9d38a4300f6035c3c5852910721d4c2c58a0515ce271456e91591b16225ca868c232a09549e6118eb9114d549683b8eb8a41f25cc2f54de1a52e37822c5c75300f6162c907551f955a49fe75c90758d4641d2907c707174253c48c4c8a3105620a4a92458b94861c1c03d80d7064a1e2c29488390ea62e84a78950d274e162c5738add29fe456461188a708d22c9c47489732a01162e24088bb1072228c2c5880b01021f8c2bb85fb23074d4c43b83170f5d290e383807b01ae0c943c585ff2202460c1d783bf07720f0c521920f0d961b248c4951f1469483e2ff9101241e49fc5164a439576299c52181ff221946268c4951f916a17fc45188a71016118ca8e81fd221a12e432a834f21b146264fe80b50c0e2f7c1808cc91106229c0dc9188a41f17fc88087070ea653c4a8688a3241e202ca298abaa41f308c4538cc90c0e06e4441918991da03244808114a3070c9406b878b0bfe4404383807b0ea62e84a78920f230646244518c23114e549c4058ae71576456444b88b52a3a061475c8aa902e6430aa8ece15278953ce95b951f1661460e05680b1147a0a24303918311454626768950d0e0e53c45d088390b162b9c5549159112e3e3445188a71016118c2348b271696061470a808305824624860458b89021c1ca788ba10f1e229ca8e88970b15483e06b83250f1617fc880807b241e53cca948abb19ce514aa94c7532a4f543438394f11742308ca92d4fd114d548e8de9521880e547e202817327c5483e2ff91010ea6483c98954f38ea63b44a86870729e22e842ff910129e62b9c5549159112e228c61188a71016118c2348b271696061470a80831e924304160817b168227daa79c4810ea61c1ca788ba10bfe44043c788392a3e225c2c594f2aa3f1d4c2ff910110725476240950d0e0e53c45d0878f1846229c1b6858baa164fb4551436da2b2504a03dc0d7064a1e2c1b6858b07d201eca84c6b5150501ee1f4807b077e314c4ab407b87d201eca8b54f985aa1f6aa52c46308ca2aa495992b4a04f079491086e70b2649ea03dc7e100f602bc0588c53204e28d203dc7532a1a1c1ca788ba107d21f84294883929f201a403689a904660b8c7f0828b09c25294a8d86b90d7601ec474860d11aa014406f86270db2220c0648130a94b26a438394f1174222143c793ed23e65294a848a98a9f30fa43f088390d6a53e4a8dcc53157d53e63a986b50e0e53c45d088850f1e4fb454c94f909d21c9ca88c59d198553e635a950917da53e2a84c465183e2ab2a7cc7532a1a1c1ca788ba12a113dc67b888a5060e0c4414251018fc602a4952458b86da035c192878b0a5220e43a9858b136227c45148a7f151a53e454186b90d761a648ac8ca723c21f5459388e9280654445a58973220153e653f85ff14521c1c356875319c64a94a8d875323c2456451489f1136253fca7c551b94f622d4a2993e910160b549c088a4aa3347848ac921129fe4e044728b4b17da24d4593833f0362124aa7fc7d51189162e2c5836d01ae53fc3c555178d6a2b72a88c6b90d761a644748e95111a25cc0c885eb0dcd53fe41c934d2a22225c8ac87532a1a1c1ca788ba10a5253fc56e95158d721aec59388e9169625cc34f85eb111a544e0c886e6aa2302cc0578a3d148a1a6437354038d721aec5938b4b21b71a7c42bc42b1119162e06b878b0bfe0db438386ad064a1d4c671858b254a49fc86d950d10ae2b24a8583bf2805215e45a92b728a6215c416882f18ba543e0fb88c0aa1b098c4159218aa17118ca1b91bd080a36bc20382c104ae20cc1cd54038e0e53c45d094f30d8a2b9ca0195098d8e44ac5a6540395ce13a4a0195078b3a1c9a86dc75329fe436a93fc5ff241e0efc1e18a3524fe2892907c7531f0208a4907936d1469483e05880af241e124aa7fd1590ea6478444b870729e22e84a7cd38129f1514e2ff88b527d21f947d653e9810607f477953e38582020a952c7e322f9483e05880af08c6119424a8a31081e36bc203817b170e25e286dd15923c2225c5d085ff0e0e1ab429492a5241e0efc1e18abb14ce290c86d520f914a202c5f68a3d29e217fc3638b271696061470a92f1157622d47d6920ea5e310ac038888ca54b28f438394f1174222840de921920c21d242de85c7012a257c28e8a370c7a) (q (ReplayFast.packedGroup 6 0x407c12cc4672825034e03d80d701521e2c06995090662540c12c8ab5064a162a5d7c06f169625ec5d74c9d9052147c3a44baf964e17ac64e458b9da22b1c95b88a708c60f2c73791ab072e080c0e1937f01463ad2192d50326790966a84952308c6229ca8495232a06162c416882f08fa5332069c07b1622035c5818a8b0f161d4c57280d304b20c9455a8baf1846225c3838afb1f22295450e89dd2a4a229a5d7c07b01ae2c0c5458b1115ca1e2c38380d304b22bec44b8325156a1d4c7c88a55143a277435c86bb2a1a2dfe593907716950c9621b8b7f2a462cc42028577064a05e416394c700392dfea63847308ea533212cc5ff116a096436586c9299a20bca1542598bfe440495b88b527d2514c1aa882d105e543ca6640d395162b1c12c80d3142f3b4455a40d381a6336ca9180810aee17ec67388bb230527c623e847b2999034e2ff91012a46034c3648cdc84b302a4a948258864b47040bd89e884b32c4457286ad01a62ad412c86a30d42105c232878f14aa28744ee8bed114a20ac44b88e5169624bc59381b707ee086c1fa4259979a2ad2069d1bd16b62e1c33c89e90afa0b24887840b02f23f3203dc0d70f160c9403d950901a609643da87e11c2a2c149bd8a9b165a446c56094e5155d096606980d70f160c9403d950904b20fa4521952f2a55096606b80d3150a2844524807b0c360c943c7878b10722c14a8a8af513e22a6c0c383b9155e380412c88a329f2308c453882b158211a45938b2d084e317c47b893f0d3a1f64118833513ae0e2c50b924a84b3035c06989f1064a01eca8a8187155e1e2ca8486ad16fe162c40588a508c6096495a4b7f81ae034c54289f115360ee403d9515030e2abc57a8b05142229244e88ac1175e2cb462f84670db21a74911940293e3034c06b832500f6545457a8b050152284452489d10f1654244f893331b16308c45384632a462abc802869d0c7254945bf937f05aa095a4f8c0d701a60c9403d951501521e2c1988a8514da0f0c57a8b052a122b0477a8aaf2a46118c5d788a681a7035c3c5832500f654244f88c530fc2059c054889d148618c431c88af0ca640c41ef90d10cfa437400f80d30da2395491d8eb584e20eb24f8c0d70f160c9403d950910723ad44f8885d10be385481f80d70f164dec0c387b50ea61c1ca8594e519c64622a85ca8f21f629e2a72c17329c94deea76810526f540fe3278e4898a340fc1c549f18ea6035c41c878b064a01eca848eb5015254548c48c51151a2a0c4f8818714f253e645384632a6d27c651489f1136214a46c5915923c2308ca8282d5262753b40414c518ea6035c41c878b064a01eca848eb5015254546288187107254248c485292626229c23194f92a6e4e1ca86870729e22e84a855537aa1253caa7ccaad29e74a5ca904c518ea602a48c48529256e1c1c3c78753174253c4a868c23114e118ca798c5114b22bf455b900107962dfc49f91ab1cde08a40eb8083170240cca7c4c51914e308c8ac889718a24e9ca85c89722b2308c6c5950498a3118ca798a45155a3ae40c283cb16fe020c62882ed048e2d044f551898a5246244d889f114522a345418a7b2a6229741988e7f114629dc414882b203e456423494ff2a0338045a651898e0e186c294950b030e39fc451882910562e8498994f123122afc5488ac91c02456c7eb9504a313229c23187070f1e11a459388e911ee24fc4b9950115fa2adc55193eb21f63f848c4859b06ce54843ed840f00d20cd401b9533942e03baa80d159112e2d2ca80842b1532223411a81970715542e29483310e0e2e84a788c23114e118ca85952322b2225ca998abf146a549455255339da22ab45188a612a63333c451869f0d3a20a441594ff2a09545605480d72a061e2a75ac0d70f160c9403d8eb52a131f8c2bb94dd8bf613fc2d64eb5864a01ec3568eb50fca19f4419870719c618e275ac0d70f160c9403d86ad04663ad4a8453cba2b253fc8f094029d6b02a438380d70f160c9403d86ad04661d4c5d094f12a1a4f2c24095151d6a2284830874929ba1ad452254dd8b7a06f404a895929ba11ba75ac70729e22e844529531030e4e1c9898a8f155a225c70086bb1d6954c6452880b2a61545694b858b1016506445253cb8ea6543438394f11742035c3c5832500f61ab4119852910724f2c5648abf146a225c8ac9514a79702a406b878b064a01ec35682330ea64f2ca9995359142502aa99c3bf0e0e53c45d088a510165194a988187270e407c54755318d5a4cfaa32c0af0162124a99fc67d170e0b4431c9467267d4f2e1df832501ae1d4c9e580af01624c4c24991bd2833118ca9053cb8ea6543438394f11742035c3c5832500f61ab4119861b0a522ebc23188a12a4246f49a6889722b25194a018fe1046a2a625d7c0d70f160c9403d86ad04662294405858b8d5a2e1c5ad92b51e925062119c64f0cfa463c1a4948b170e217442988b5033a070405493cb040251b431980f7009101ee03d80d7064a1e2c2c587e10152546c1198baeaa5f4a4c66c4baf914e314c5d7552b830e2aba5d7c4631d8e508a119c7e10152546c29488390ea60fa41198baf14fd3f3e00c8fce975f2a0c51489f113621c1c4518c2310564fb434b869b148654140c382d514f22ebc041423387d21f8405487530465462638390fb077e) (ReplayFast.packedGroup 6 0x5c49f3899483e305dc05481070f1e1ab403d878504e620e43a989eb03e227845108ad915ce2adc3838cb9143e0b9c1fd836f1c5f0d8c117898f11063c4c2ce898b0fb50fee5738ad90e0e32e450f82e709ce2adc52c8a2113c21e3c41c865f1c5e2bf435c86bb07f63a447738efc87f7220430690f1041a083c90c88a110560fec1f988e303163e72717cae715b21c1c65c82e714b227843c7883910c24624041859d030a3bf24f5c67d0cf215dca2f41f1820e05dc96886ad00f61e14139875303e24b84717947b22de47449f381ab13d61ae483b86990d3a281451e89c5152a478447493539fae31ca4f5cadd148a27ac1b18fd7270253a2717c88d11120ba471752e1a5a202a43568861010652a435692610ea64b820f8c177020e1ab403d81f126a645be33e867902e245ba9a9c7530f0a0dbc98592d10d5a09cc4f586b90d764d4c34c91d1140a28f44e293e7279619f433c8abb039607042bb92b718654d4e3a982730f0a4b441b789eb20ee2234444840f05d21f4c9a9935d24c349849f3d4c7250f4a1c00d49eb959e273456e8a45141a27ac383915909ce082c6348b830faa08e4878891f26f73b9c472530b954e2aa4a3d8d6f26162232968c02325a14d76121932ea6a700e44bc895b27354c2e3e98aa715522ab44dc89f91462139c9e5862d032a4a020f8c0a90d5a218404194a90d5a2e1c054886101061e143a992e103e2214c42a86fb0e0207ec32d41f1a98e090c3c2946d03e20d2432d80ff24694b864fb8039133625e44ad84e70e0e45648f086c50e5649ec17394daa50f20bca365183916a2ef2660c57f09aa33047324e2f911a22243e98e2f0d721aec14c8d09084228b44da89f527350a664dc82989c5f2ab46848a9885332a3c4fc8a3105312d16040867d170e4f9c9d5926c82ef041c356807b170e01f48c18b450cfa05dc94394511c5d460e15f826b28f92d1604e8b448483090415f82fe88b309341a9807d01020f5c45a92b723064a6422c839d1c5e042277ac67d291605dc00c928728a1263e4f08a2115b22b9c551870709ce32e4312822f0c1a182c4638f13145e263c46a862d0fb603a477a52a5809e14e294cc3dd03fe12ea8c4cad915ce139c6615183916a07dc5de41078d5a041c3f292b4943f2b648ed8ae6820f1ab406b91ab020e2d6c33e8679230626524f9c57723811b8e3568a1e820f035c03d87530dc6041c4f9518382f215f48c149f38d5a4ad416091890d5a4ad411982d523562d6c4f589990072256c4bc89ef0d721aec8ac82999c024e6a083c61b0d5a46ac3c287530cbe1b5433e948b16b64ad40b9817905aa08cc8c1895b1332266c4bc89ef020e492c4f9410784660d4c16080a910c222d421c9299053212ec0ff810724d9492e3838b2d076a317c3e98fd525e2228462251d193ee1a644f54b4188c61032371c75300f61e1435686e316824ad28d5c57f298e443c9be513d80fe4c42810d1d101052d061a98233170e2d6c16080810e0e44f45a08f4928fa202c8104b4193d626644f789f722f227ca371c0a90d5a01ec3c28753143e4ad438388610d5a09cc41c82c106a62d0489e8b5b0dc646261208f49044e202c9855183a21e006a89ed29716c6237277ac04f0b2e14e25b1c2ff23de08a41208cb91335287e11992b490c317f49524233887e0d4c11946e3933200e44ad897913de27cc4fb83b52a3108ce160824d05fd034e7f9889880f708cc06987e110ba01ec8d782ba846701ec119807b143e2ad458880d701a6218442e87b516061e2c70a86e315f6061c653937b15c91b8e55a8b13158e2a2c0fe86e30896230250fc07b046601ec06987b51516035c581878b0fca38543f18a1f26f61b8a50fc0d716062a2ca3a81730ea6539ca728aa11dea2c42069c07b01a6287c5b182baa07f4cf44514b6380f6287c584881f114601ec069928d2679287e0698c5300f6034c50f8ac7142e035c3c5807b01a602a4a8d8b631d8e074c23d94c729992d8e03d80d301ae1e2c054951b16c63b1a50fc3e92679034e03d80d3046708cc2c5cc91161108ce06b8b0316222c243df8a8b0ea608cc563858b0dc733bc550458ba9862c22119cb09103e349455a80d70ea60f845818b09103e2c4444b870714aa287436286c726ba119c593892b0466418415942338f7e1e6a069c07b01ae2a2c3c580d31542162c11986e3143e2ad481f8186943f1b8c06b878b00f6162c11994f88dc7035c3c5807b01a62a2c5818aa10b1602a45638a1f156a1b8c8688e55227a1b440e981791c2e430423081a70c7144f645d857d105a17d467587af05d64d4a868cb6316b63f34416882f227a53327e6ce7525c227a25b1c47d08f653342be882d16c61eba371c0a92a0508ce35682332679162e03d80d315422c4406b8b030e0e2a2c52a8a1d13ba1e2c29488390ea62b942c58fcd15f61a647c888971c02308c451806f169620ac4bd8b270bd63c2c3714fcd81a6035c3c5807b0b163f345508a8b207f229c81f805b156940fe2ff9101252e50644534fcd81ae01ec5458b0315422c443a98ef5958e422444b8ae516221c1c52a8a1d13ba3e4461183248b17162c99e4cdda38236bc2bb92968b171ab45458b030bfe44042c588b528a620b441794cd03ee3bca2c5cae515422c443838a55143a27743a98ac721121b147c88897064b))))) (q (q (q (ReplayFast.packedGroup 6 0x2e1c33c8577010605b40b889e927ce2cfe3da911a93d7035c35682d50fca2d1457d8ab514aa28744ee94090d3a2dfa430c6ad256a1f9486846e383e21ab403d878501ae1b8c33c94390aee4c4a371c10700f61ab40f88459156a2c4406b8b0305aa1f945a28afb26c2295450e89dd16fd116611992b483e3041c58880d7160601ec3c28ad70ea62b9437181f115423f5c55a841d09ce1c1c44686a10e56295488b89dd18e624a41b1841d0f1e1ab41178f55056907c608386e3156a2b94588807b0f0a2b5c06b8b0314aa28744ee86ad0ea627ac57d81f1020e1d4c03d80d713ba287452a8b030f0a2b5c5888ae50dc62ad44f58afb0d5a1164968886093d71c1c7c88d6f0faa2dfa430c0a910c1116608386e3267a01ec3568ab5170e11645638ef513d23d2442fc80b1a491b8e0838ae5162201ec3c28ad701ae2c0c52a8a1d13ba1ab43a986e315422cfc57d89eb03e3217442f81f11c2927ae4f592b4967f1c1c7c886990e0e3f5c2738b3e93d746ac550807b06a627ac21c8ac718be46ac34c8b5b15f627a47a493e710a621540bc8701038a4302371c10715ca01ec3c28ad701ae2c0c7b686e300f508ce3f2823296ff1ae435d90772a4a31cc9e988a493d70b048f7824113d12186430808324c252a44f4417782120e72083c0d700f61e1413987530cbe041c4e58177149228449aa8ad1100e2bfa0bbc10701ae272c03d878504e61d4c32f8177144229645858ad92776201e63b88a9171e0c442de85c70a2a06f4476893917323204168c21504cd05de0bb810701ae0b4403d43e3887e51da168c9cb0d5a1e143a982d107c6388440343e38f6a222c394822907c647448788a9d083a2ac21f1c08125610b4667187850ea6197c6b58b7f05a227ac3df910b1916207c1f18b8f0f360f9451849eb8c361e143a98a4d142a27545698ab1153a3f4487e835715864f2c92542d1a9da020c8e8863902062ac47e882d1065a0d5c561942f255e35cc246484d883e222a168c2d10d5a1e143a989eb048621344cf4b7f8ea61e146718d6b0cbe0b541a98b7f21fa1efc8f68c8b0452103c17f82a90f3622845c750fd8ea6293450a89d515a62ac454e915923c245bc6848363083a45644ea8a4d0c361d4c36a930b24963f544348ac31bea06341d783bb07ea29bc23190fc96ff0b5412691d113d7293450a89d5156245648f091db13d61ae435d8b7ea3b72b4ca4680590a362ffc12f91da9ad71ab432f91d1149a28544ea8ad322b247846b5867d16b619e4814817302f2267c04185a10ade006c1a6826923d62a747eb916f26172754526861b0daa492c561936325c3202c62251eb848618e4081805923b70f3414e4d6ba3a235ac87851d18d5a207c9e650f185aa293450a89d515a62a748ac91e121e245be4f586b90d765402878ca9d13aa2854526835305aa186c139865f0daa492c5618439116a4a6453783bb0d8a1b1c28d88ed11d22ffc5cc8c73085e46741334d6b887e0fee126922e82ef041c06b807b0f0a1d4c99380d7020e272c03d87850ea60fec0bb8d6b13c2288452c8b0b15b22b9c55b8a1f18ee22a45c78cb909ce32643e190f09ad7272c139883926ba35ac1b7935d139609cc8b791ed1916355c17291eaa2df4d744e58ad3197231a411482e723b505de08380d7139601ec3c2827310721d4c0bb89e1144229645858ad915ce287c63b88a9171e32e42738c990f864c2a0bbd35d02ee35ae6b5916f0d322b4c54e8c691fae47420bbc17726b927ae57b89cd148a0f8a0bbc36f07c205dc35189eb22df1efc8858c6914720f8a4f5cf910d5a2d6c52689d515a632e463482e711c2247411c820b2052267a0bbcd57111a2b4c2078cb9045205da1fdc9cb10720b541fd89eb13c2288452c8b0b15b22b9c55b8cb909ce326463b88a9171e43c6188820d0b7a3ec4970900093d70b544e5916f273627ac57b8add148a43c28b7c2d5139609cc41c86d5273645bc6b591d1165a1ca4885911b11160df45588aa913f228c48a1539b85aa09348edc36f139609cc8ed91eb26bb2b8451e89c507c547ae8f5910b18d228e41f18ad2a3d71a8c7c887bf110e29344ea8ad3156231cc470938123c22e0c494891d202a08e41b483f2a3b7355c666941f15a62b841eb84e723d50fee16a89cb0d5a0fec8ed89eb13c2288452c8b0b15b22b9c63b88a9171e32645c184e726170c441068fb10b8e4b867498ee693d735ac34c869f138a27aa8edcb5b00fa10fc9a843fba74a0b544e582730cbe0fec6b5916f23a2222c394910b0e4e06641bb85991106187451e8fd4a3a31efc3e98887149a27545698ae109ce1a8c6148b4b2313235c4ba804f232d45be54e8a95145a43c69c08b8e9ad7355c4468ad315c22a745c184e7070218b21fdc07d0d5a10fc1268b5b265d05de1b78d57111222345268a1513aa2b4c57087d309ce18b406d8195073a4a041d79518820f1ab403d878501ae05dc3da885d10be385408390f1160a2b7c0f88d6a820f05dc3f18e150fca217c42e87b5020e1ab406b807b0f0a09cc3a983fb21e319f433c8f9d833e143e82e863887f70614356850f03e20fec50f8889223651ea1fdd10b07f64c2c4458889083e53844f591db15b927ae35c86bb0d321a745028a3d273507c6380819d0cf905de0f8810702ee4b4435680d70cfa19e42bb808302da) (ReplayFast.packedGroup 6 0x1b5428d8d8d021a41fc4538c2318c241144158463037251ac43e88810c2a238c476874d118e240c12f820d1f82049409583ad070e0f3454d40cb81961b8c0f8878f020e01ec3c28cc1274e229c23187530e0e338ca598299206e50da14ccc230e0e53c45d088a722b235cc6b78a8f1fae36340dc8298a06f146c6c68bff1e67043412f80329ae72ab46b98a989983032c08388a708c6228c40586e303e201ec6608a1f286d33065bf86d5114e118c451880b0c361e3c13988390ea6197c3838ba129e23bd46718cc1143e456461188a3114e0c547868d731fae3ccc5524f0d9e1a2a3a660c6310c72041470a8083267e26661a993be8197032c4fc81f1020e01ec3a989990e0e338c66088a3114e202c2318e7513de05ec5ad90c1080e3954a5f8e2f03a240dc2304999819627e437181f1020e035c03d878504e61d4c45188a71016118c4c68e2f1146202c4538463274e39d418a861b1072197c3838ba129e2308c8ac89991fae3db2717c78506ae38bc318865d07ba4a5c25881470c713db67b6907111d23ebe0dc8d8c9edb3ccc55f499988c626640bd91d71b1a43042bb810d206e020a717c7e30aee1a042d687af080221a49ca4999933233062bf90cb198127e60f8807b0f0a035c4c694b281971b8c0f8810701ae01ec5bf84030f0a26345bf875313f22a8c52c8a2113c21b5441c88a3114e308c405882b08c618c432886f714ea2b2428d8d8d077611a4322946b019623b48228125006a231a4fcc785131a18c432888a3114e0c544058b7f0daa20e43a98c2322b22e8477a89f91fae38ba77ac0b3015a146c29b4e2f88c62dfc36a861b0cbe5484207888b111a1ed47ea8185238a020a4fcc70729e2118c1398a2d14be146c6c68bff021a06e412f809528d600cc49a812b02522a44a9094ff081e35524c6c0a920ba432c70a44038466100a371c10700f61e1456c86e3131a2a4c5538a39140227043c78c231ae526363c28aa7147228044e08fd11846229c23194af13f22b3c83b95250d3a4012371c07b0f0a2b640f8810710721b8c549898d159e45647eb8e01138228e45678a011846228c4159504931b1e145498ad90e0e2dfc8ac8ce31fae26326b5c47129e5263636a8a9315b228e450089c10c3609cc41c865f1846228c453880b1056118c318865114ca0eec4c68ab90def0d5c45a9297096e1bdc0fe951c931b109c77a46e38f0a08cc20187e316fe02a4a594403aa464084041840329da539c05441f18f1e041c06b807b0f0a1d4c32f81f113ba287452a8b0315ae2c445728c230dc626345504a1f87a20d5c3c28b7f116a12e425981fd03ee07fc041951d00b20be42fb89eb853a09b404c498d89ce1c1c5c18f911fae445c1178c7311c225a4789856911060d9c463851509991b8e5888ae50dc62b943838ab50ea6308c7c88fd114aa28744ee88a71da2118ca928ac713f22bea371cb110ea61e1456b87071846139c5c18f910e4e0b9c3da8a55143a277445188a7101620ac23194131f9a4e8c56341f1820e035c03d878504e620e43a986e303e226343c7870713d627845108ad915ce287c55b8aa319720b9c71749eb8f1e27ac6118d6b140a28f44e28aa9152a35ce1b1841d22b234247e888a720023ae44958197031a0e2411782b49ad71c1c61184e7197200b48ac8c69215253c445387d51ad649fc54749eb9382280451c8aa715962a4c8ac8fd1222e549a4c7cc9510fa48220f8c785131a1e3c3c2827310721d4c38381f113c2288452c8ad915ce287c55184e7197208dc117898f0b3a1f6c4c589911e264dea0f8c7070f0a20e43a989eb22b22e848f094f11846229c9d381f11ae6237456e8a951576362c7eb89de9ae7229c61191590e0e139c65c8c6905ce0db46b594fb153107c60f88aca93d71c1c3c2827310721d4c32f86d516fe45648f08c231146229c4f58ba129e2202c6b98a3d11ba2a5455d8fd71e67109c1da8ef598be11a47ea8e21812a064c9764d7388c62e848ac870709ce32e463490a905ce1ed41b68d6b15220d5c94b88b526c6101425b85f7058e3eba6b5d117045e31cc7898883168b0dec31449eb95962a4c2318a39140227047eb836d29e62ae2371c78f020e035c03d878510721b8c4f58a2114b22c1456c8ae7143e2adc3838c2319720b9c4538463286e40044fc893f15fa3c443ed49eb8dc6041c06b807b13d60dbc3c289d1149228445688adf155e229c7688463284627e457a8f1129f527e65bf8d6a93d71b8c1b781070ea61c1c5a28c2313d645645d091e129e2229c9d389f915ba2aa46b7cfd12a4927e645391590e0e31a43ea836d29f6547a4f5cb450dc6041c03d87850ea62dfc4f58083030a308c45188a71056118c6b589f91e662aa24fcc70709ce32e4016915918d242a4a7887d51d7227e24f5c2d51846228c453882b08c627ac4fc8ed1157627f451a89bd22b249fa4fccaa9137227e4518836d154927ae1a989ea968b1c1c371836f020e01ec3c28753154e2d145bf8ed1114e2ae42318d6b86ae0f5c45a92b709652dfe2fe9100968b2b2c51c8a01138253845678bcd1f2253ea4f5c3d7089222d425946e380f608cc08388a3114e202c231913d2a4507c6a7093ed159d041e06b810716062c440f886e290c3446c55a46e3a3a22c220f8c10716221ab40f886e31542218455a89eb0cfa)) (q (ReplayFast.packedGroup 6 0x34ec7dc8367114a228c28e88c308ce171a7ecc70729e22e84295915923c207c45288ac5153e504c1da92de93d70ed452f420180f6035c3a98fe700f61c1c7ec88b901ae1e1c3c48753079a3bcc6bb8201274217e41ca916d045215dc9c78728840335dc4f58201010535de0d181a5072d080603e824d040246e46bb80a50382008433d94a30b0527ae32a805503f607d437d80830be609341ca82f513d540a65308a6323fa29c27ecc07b01ae1d4c7ec8fe796022c14560881515be181c5ef91fb114622942338eb09fb31c1c06b875300f61e243c38fd9081e46f422085f922da15742bb938f28364ea43cc8b0a9fb32d6c7ec938f27221ca42318229080e05cc9974fd996b62e1ca4a824305924cbc98a839a9f9b0934121902916b652527c9c5f90df53db64408c609eaf359444a4f2387a211c41d64f1f870a3c4606280ee9dd71ed45964e2f8c1a03b2703cce32a0538163298cd699573c4c6558b4293e71f8c4f94d8fa4d60e52660c321080d2eee27f950296c70d3c4178f88943f00747ec42bba52e11cc25b42999e3e220a083c01f021102ae1eb824d053901ee055810700f60aec083807b16120a64403d33d19210a6694680aa80f7035c08380ab00f6201c3568a030d5a510435689cb110a1e1441c87532512314c8d7928d10ba02a460f889d0c72103c94980db0b120a649d38c91174253c45618a9d076a485401a803706ce229c4518c2308d2119c92a8b2720de49ea403c10700f61e1406b8753264e041c5b1875301ae01ec3c280ab139609cc32f8bbb1982207c50f8c530cfa509c6c7863910ba067c9d5889d1a8648ec20794f118ee324412f8807075a02bc0588a35075e125250fc65f103e53c450f8c909983041c5b180ab18a6363c4579442977701ec3c2810715a62d8c0558c53295e2e3a5b1c0ab00f6041c5ad8b630cfa19e46c7817910ba214c435889d088a4a4c20083ff205215bc648899f299e006a5b1c0ab0ea601ec3c28107251a1bdca6f88a11dc5287e4038a3d1333139c8544869925624e42f0d0bd1901090646b92a4820f02ac2f0810710d22ad47689040820f1784055807b01ae041c120899910d31f84054952f00fe02048be8855262109063f080a90482227444a863910d2214c0d3917d1f26020a120c78516c61d4c1f488a31016381c3f0824115523b44a968aba84831f84521878f1fce228c415880b274e308c453870729e22e844428839048218040d58b2711ee24fc7028a1f295e0d5c9d64b639146229c40584631d8e4acc89e41078bc202ac03d80d7020e2eec4cccaaf1da23302083c7530f0a2d8c1f488a31016229c2318107170e1f843c7867d0cf215dc2be8a4328ce2664120c601114e118c451882b1016308c9d3870729e22e8444288391c5e3b4480088f7127e381450f8241157138165678a9913f2139c7024e2f954e499c6348cb9069a0b9c9d68e2e820f1c1c0834e2fa74e2ab45548aa51e2243544ef45e18bc202ac35687e1170e19f433c85770afa059c429946727ce53344f4817128a2020a702c883224e1caa2f0c0d7015601ec2f092389ae7056466a4cc198a62b025bfc411076a12322f0c6ad0bc22d8e3f080a90cfa19e444e8b87112a18e42bb88531066519c22293aa8bc30fa43a987850bc127e6556836315311bde35a8ace8bc3178477186f68bc31ab433c85770afa18043f08a430cfa05645c386f70e0e041ca788ba10f1e221441c880b11421704415946713f21aec5b184e7197231a485482e711c630c45938f2311f6264c2f04b638cfa05645548a9506c633547ab88b11575287e5d08707197231a41738f230bc127e65568a991fb233541a693ad157d2666a5282411575178638394f11742139c65c8c690c4a18b43ed860d1d2601ac2f09221045e14e409680ec8def1ab438381070fc220e455386790aee290c549836311061bdc450863d0e911bde1b1867d02b23d5c66a902a84832eb41e89148820f1f848d592b5088a0d4c160824116c647bc4fb40ab820e02ac2c5875301ae20e403d8785020e02ac9d286f7264d263630a88828def272c13982991846146c6c6810d007a456483f8ba103e23bd48f088a917fe229c12f846303720eb40198095164e0ebc1e68ac3126a2d2c8c692b9084e100e0c98d548533324456941f18faa1ca4065c2e5111502ae08380d700f61e143a980cb16062b5c588829915f602ac55a87071846295450e89dd114e32546b740ab8532032c0f8810700f61e1406b88a3114e202c231840302f62d6c72a94bf131a0744055865d0c61100e73a8fcd13d238542bf90ca853301ec06581070532100c55a46e388c60eb2201c8a3114e3b444058463143e2b1a14cc07b0f0a032c56b80d703e22dfc3a98107160626342018aa10e0e308c52a8a1d1146229c405882b08c618c437b8ac708d2238c4c186d51622186c32f8c9518be2cb435287b5030a43444cc8082819707c408380d700f61e1441c87530cbe032c4e88a4914222b44582829915ea362c4538c231dd61b8c55790011d72241c20f888b0f6a0b7405494b318c2363454d8881036651ba371c0d701962c14083875300f61e14568883903e20a6457a88a708c6228c415880b142229244e88eeb1846186c139865f131a27e454d8e2f18c22b047b68881084e0ed47028b2c85332b445088a4913a2) (q (ReplayFast.packedGroup 6 0x210c01f919b016634ec1b685b115ee2b844db80e0a1e301ec81090f0a293194c318502181ae01ec3c3865522021d4c3c482731856272c641941b00aa02ac81087b715862fec69285f925262ac2880c07b0156440460b513d953248fc54e51019b1e1ed406b807b0ea61e241398c2b139640846414f5584d60a72615c0ab01ae01ec3c4878718562c345638f55220222f48938b531129449e40a89bea203015432a912722022cca893c81501523f9c94989be9eab01ec6158ac70156305c03d8b0d102a02ac6c78b330fde26fc0b992b50d921b2ca6682c70815363e44e80aa9857363c7aa87b501ae01ec3c387890ea6271c40a80550ea621146cb83d518553d5603d8f5521e322f444a80aaa0570be417a829c9eab363c81580d700f61e1c32a8d8f1eaa1e2402a8321015602a47f3929321e2115c880c1fb034e0f540ab50fd914e2fae5f68beaa1e30bd417c8d9704be0f5414e4d8f9eaa0c8405580d700f61e1c3a98a9f0e0e338c87888bd112a2ccc5a981a70c72363a878c65521a2224c5998b5303f62acc37f86ad213143465628fe725260d145594f55815601ec7aa8c169b1f2b1454f8d8f08222aca7aac321015601ec7aa889d20571ed4810c0d700f61e1c32a878900aa3f1640a87531086176c5fdc7530e0e20546718bfa9eab22143a98ac5153e1c1c6fe889d0f6a1ca493d82371f8a2acc232841106c642641fa86ad1ea93f160fd818513b2294436a865f02e606a406d810115c613a47ec8cac9bfb2ccc44e4d8f94a2276450c8ac5153e2b8c5598707076a11941b18299110608bc7498fc516fd0d16232841106c650a2190c0ab01ae01ec3c48753064211341eb9224864301ec1a28b0d064202ac56388151b1e035c03d8789245e01ec5868b090f6e1d4c4e34321868a2b1c03d8b0d102a02ac06b8787235222f48158321137d363e22189bf9a4a2ad21a2c0ab01ae01ec3c48753068a11341eb89bf1396363a4dfc0ab068a035c03d878907ae30641eb8243184e113444e87ed16661fbc4df80f928b215fc4e949bf82e637f481043458156035c03d878904e61d4c4df88bd2352272c64188990886510c1a28be2937f02ac06b807b0f1209cc3a989bf1396506c64190d108862294a1e942f0d5a47fc4f350d1939622743da90cb8e5241be114922e937f035c3a9807b0f121e1c055902b00fe290c3da89c708aa48ba190c07f148601f47639021256a0c8416486c90d9626fa820c56f0ae6149a6c7c89d0f6a363a815cb33015240ac44e50378caa0f6c07f81fb1c3d40ae8d48ff311263f9e2fc917c9f9b22749dc80ff1665320ea0d8a5114322b145838c8311450db66418c90815701ec06b80ab06da3cce5808eb1902a4ccc451436d81ae01ec3a987870a52269c055836d0a5651fa703cf3311550db652889d914322c3c57c934b0e0e45646c581f1193a4784a82429386f61caa100d477010505de2958af8815701ec06b836d16022054451836d01ae01ec3c4878704022c145808815142229244e886d50a521d4c35680ab153605dc53682930c9e19f4818863301521ed44448e0711150a4e8aa86c51492274456f8eb1222e31b424886a110922d2c4ba915e82ef2c1440a8753114a118c1ee865500aa07fc0ab81550d5a05dc5dd810101060d44258867d252e07249d541779536455436286ad1d62124437e85db109102ae1b680d700f61e243c382011602205405581770c9e2eeca81863526fe13d407e899482ef2c0458286c50d5a05dc5578bc720ca3ac20bbc3d7086e473c7e68b5b02ed02ae1eb8753291a07fc32a805515be055c0aa860701b60434314915109ae144445285530156118c2fc8293256e12c2703c199108a210c45282e109221654919436d80f60db47038fc29e67118c7994e0780f6035c3c38e071fcd09a613492e49fcf01eca2a836d161e205452c8a210e0e035c3c482731a76365c2de86070d8e23227ecc06f13bf261435440ab8caa02aa464c8a511060c4410b88c881570f5c0ff805502ae154c07f85db0bf22124041832d01550db603d80d70f0e381c100807b06da12043a991e1114e308ca2a852b14322764528870729f90db603d94550a56294406b89a70ea645648f0836d0e0e22940f8938086db14ac50c89d914a21c1c41481f129b50cc61648226840301ec06b89a70f0e1d4c100836d06622c0456088151146205457a8b05142229244e891fb114a119c83c94028dc71a744444331a9021d4c2958a5113b228645628af906622a7c1da93cb22b2407c61194ff1c0247844ef43318a5628644ec8a510e0e14a43a993cb2a62338c1988a7086db080403d80d7134e1e24371836d160a2bd45608adf22f22a6a1b6c0d700f6269c100875328aa0db4a4046e38ea61b8c4e88a4914222c045828af515824cc440a888923f6229445187cf08ce500a371c75328aa0db45878afd102a365c12f8097269a043445583cd0dc50db62958a5113b228645628af92796308c1b6420180f622e406b878704023f643568e0717c62c02703c7071c0d3f66a1d9502840301ec06b89a70ea608043568fe70e0e5154a788c9d06db2e8438388a3114e3d4440a882b14a22c3c0f8836c840301ec06b82010ea63f9a100c20100f622e406b89a70f0e1d4ca2a8ef303ae1c1c64e94f11742181c4418fd9161e29645648aa3102a) (ReplayFast.packedGroup 6 0x1512464c81924320c14422430b81c62682070cc1b1e5d035ea2c86388157106416f8d5e80f7038406b807b0f121e1c0558f33160220545088a4904e61d4c18589cb15fe228c4548b47171e16f40de863d11910c2e58088150ea60c2c56088b311a61ed45998027108a07f41968d4891a722cc0548fe725b50c2e58088151a4a2abc18587ef0a9736ac95a430b81523f9c994411392d624d2070c30b00f62c340708112886722046c840e1861601ec586881501c240fa190c70706410db65a9889886432e044d0872681c30c2c03d8b0d102a0c8455080e10156035c3c3836d166610cc32786352a060c3c81880fb09ea2b1c33e89e90d5a34944558ab508c6265a219cb33030a1ed436a8a7314aa277444287530cbe2b94219830f158d10ce383872709d20ecc0748c6d006e3f621b6c0ab061601ec58680d70f0e02a47f3889d061e4a4c98e430b8ea6035c03d87890f0e14a419080e106da1ed4139865f0866506c820854b1b660c2c30d8925129e234c0358a6f24f634ec1dd81e101ca12fc09b84eb00a6236e46d89668617506c3838273124a253c034884306161a6c36b89df99222b822a5c75300f6035c3c380ab064203843c4852906da10cca0d90410f6a09cc36a854b129f28bc0358b81108a210c69d8d97045e0c142d885e912e62484133454b8e0e320c87888b30c9e18d4a818c1b25fd10ce3a980d700f61e243c3852901560c841b687b504e62ccc0c2854b0866249640a8a2f17422e0493d8d4f108a41446cb822f046e0c14492443393be01ec06b87870f1209cc055832101c20db43da8b33030a152c383875314a2276450c8729045e338c93d84330c7240c40d3934b0cfa43743409011193a1b443d390f915663a7c9c686151ef910ce3da8a710e5208dc1dd8a1913b229445998185110a2b8c6e184e913420f845a988e51bbe22644a788bd090210ca4efc07b01ae1e1c3c4827301560c841b687b5166606142a585290ea61b544ef8a2f902a2e845c0927b1a9e210c69d82370b2628ba4efc6d50e0e22143a9865f14a2276450c8ce3170249eca81823715c613a44d0806f13be3d8a2a5c7070ea62a7c7bd8a2d136a152c54c8729108a3c146cb82df093642fa2a5c9b5145a14a43a986d519fe2a5432795030a963f1267fc7070e5249ec42288431a7613a416f8a2f8b62428a185d41b04e628bc87890d106162b745338a05147a271457088dd07762aa46428cff174e40048288c7d169528bea0d8a9f145a2a6454e8a95145e32644f388451a7638ac5c78bdd1f2e124449c85c686db038419080ab01ae01ec3c482730f0e1d4c0548d9d1396506c1b690411b663bcc31c90311ecf339433e4ef3a836234c6cb94f128362e845378af715c20eec18580e9006a506c6a78be327222f7436b86bb062252647b34db3a83636ca1b6d41b2a06410444e840f06da25de459889486db43c4a0d8ba11a9e53c469d8d971de60eec8ce8ddf06da30a42708be312ee4e42878d41b19062b8c24090f0a0832a7c4698a9c86172e846a794f11a76365c8208a6f0f6e32145b98c91171e3d8c24d84e1061645a2878ca5113b228645388b070776450c45150d1a836320c6a794f11a763bcc820836d95760db4570504198d640a631e8be29de7298c1b68a6e9b3b02a406b807b0f0e3bcc3a980d700f61e1c3c4827301560c8407080a926de3674779c5771de645f26ced2510e0e540ca78889d081e4a4c8149041102a365c6a78e971b3a2a949b489b7193a23226cec3631b3941068688a9e9c3715dc6804dc394a2276450c8a9f14e22be45718ab3077603a41b1888305320e14305860d045e08dc20d88c71342238434b862c9b3b292c8ab4c2b951e0eec53041139612205446940e181c202ac08980d700f61e243c38c2b1b1f4cf45fdcbe31619234e4f38cbf0aba324a089c0d700f61e2407083dd0f0e01543a9811311a61ed46ce48d39b1e044c40a80d700f61e243c380ab01c230ac1ee80550ea6234c3298d971c36097c6e187b715ee1ad45d988ab021a118c01948d380f6035c3c48787015603840898d8f015230ac1ee80550c6240847e287b717f62bdc2ed86b511a62eca810cae11f27545c6484d8f8226035c03d87890f0e02ac07083dd00aa1d4c6c7854d0a92365c12f8dc30f6a22748be8bac9b8720546e18b809b1f035c03d8787015603847c9811301ae01ec3c4878700aa363c3da8fc4822701ec06b87890f0e02ac19080e102262c1c615934b1921044e0898f93975a009c2bb80a90b5a3bce2f794b4822730ac0898db3a696228a089cc2b15f22a7c50c89d914a21c1c3a98829105636cc3298ae326e63a445d9889d0f6a2ccc394927b030a08dc4d08b4b02262c9a6d9c82b105230ac57c8a9f14322764528870707ba01542948753113a1ed4599818503f2055c06d810115c61ca411b8f6924f61aec274950498570f7402a88b303fe19546208ef30d921b2c9818d4081c336cc0708c2b1dcb201c5844db380f603845868c2b16122b1ca0d80d70f0e1e2402a80ab0caa34946488b8f156a1ab42318db3080a4a4c2fc8f93112602a42d690410aa5038603d9021117a4404207875301ae1e241398787064230ac4e58c83283602ac87887b505fa364c22b808316ca16ac8eb913d17023b94016822f046e038455f923f158503863a983b52612)))) (q (q (ReplayFast.packedGroup 6 0x4adc8c855058506020c44e82f90e7554062008b67113953f63da8b12a9f70d4c15382fb10e953e61ed9274a9eb12d49ff84b89d93364c76454f380262262a76d297080d53a65828aa321f62a32a73c77515a11dae3b58b02a9cb2c3c5468cc715914cde99b8b0ea9c32adc66a8ac8868f10e41a384b09a8f07cc6a354db96122c0c3df8b10a99f1dbc3b88a7ca987109c1c254bf83ca29b23d9d05d0f654b2e9658bcaa9531ed439c938ea94b22343e4939ea75b4eb4206546fa8de2b8aa51c2c10fca1eb2a3ad1ed28e9527656a880f15a551fe15e840aa8f3203c4f35477959e2b5491f8ad2a8eb3d4c569546f901e2b82a36cadf26663f1aa34c5012525519e94b84b4a8bf020495a5459a85629d2a2bcb0728ab1c3c3cd545382120e5aa28c761198d37966f28800a8830b1c6cd4ced86b20bac676543b8a361d9c4545439955e2acc2958ab6a85729c42958a6ca8533c2c247537da6fa05e45ad899701394df605180a526f93e2e5518f8b1535509e0748388a843275450a8a4d1699507e4e88a1114922d32a0cc34d282709b415253ed960a1c1c9f64cc19982102aa04c87b10e20c741ac53f98f7e2a729f7c88d111627a43df9330a7db1d645c146058ab2155c2d38604a7d331dc5614d958f6e36529f3c89d0b5a4a4a8d5d1ab153d0db61b68894a7a713ec39c53cda2de3222987c57d0d0122ae23188aa93e70b249e6930f105a006c0bc840b13e646f29e6c82f058e4c3a9e5c7f31b454ece03e825316f14ec68de91bf072e094c07f808281531d04054873aa75b43041664dd78a3a375a46dc05311b613b29d2c1e10dc14e8e3aa935ca7370ccc422537d8afe4df2831c51d09d5179630387550c8a147c2f292a5136e23a48318c72a72b229c451938b88c6202c73a533b86160e0a98fd469158149561eb9274a3731e0c93a4e81910633348dc4bfb96264c7c4444345868a1ab45728ab524aa1b2c36494cd00f63a049d887070e1e2c0c5848bfb25d722d41a787df105e21ca740c345156a1ab499d4c6787aa4baa4cdc019003a006c4cd4b3f9ec60c822a3c5a90c090d1603d9255068a4e2c2a38b0d156a1c1c581870f18ce2c445848ae5167e107452a89dd06c6287489294291116445c8aa87cf1d71151e383870f16122c0c3ef88b5156a319c588841d06c62b941b78e8114e603a47f5838507122a2c1d7822906ae1cf4153887b0a8e0162851c351049e2d52740cc3d1d010d1603d836f068a4e2c383870f16062c2496f90171b02428a1d8c65503ea1bfa1a2d38b16222b1c3878b090e0e2ad45728a1d14aa27741a28b0d24221c4c388870720ca0ec2944c5c10b66211a1d8c41106c6317c35083b0868b2c0c55a87df0689389632a85ff1c490ec663988e116862474071838507120ec411d525595ca2ad403d938b0e0e1c3c5818b091efa495444287e725121ce4280936ea4ab495457d538b95ca4ec455a538181d61a6c313537b81d6189a9aec7cd046e2e02944cb1124a22c0a7bed2891569237e43e8f7c904f209c46f51b5a0ca46d2705c0551c15321e3db8c869e833d0412d52f78daa283a7c4c1d31f111ffe30487fea39f11048e74c579166447462b8baca00b3a9c8024baf9d4e2eba771c76b1dc5382e3298e0aa22302c48884d99a21636627a0c9fb1e8123263aa88c898cb11cc6324f8981464bda379c6f31f114cfe3ab91e0927b1d9c49e4a5386de294a5b1c6f316c54c563ad950ca6270284a7a429b81020a6a983c70f260d4b7696e8150a60b1da498251198ed644627ffc8b51ffd4c2e3899420a60705cca2b52ff86c651ba84ac3d1260540761dc901c98cf22cc84a458d8b1a319a976c3cb184d499605392649f2f16347cb4b9591662e526b8c4d11ae12d561ee8b54a5cb02bc0588494a5bf1f9c39d52db9032466c3a552d1902e2c9a95cc73b0452494a952c467105622aa944cac724ff4cf4768526b8fbe531a930c0c1056949567ad8b10a4a31f9c39c91eba3d61cea925d373293901e62888078a47716944015233a4662aca91cc2530e7548ce6928ac4a3f7094491748cd8c2a23328ddc24b23753a068fd8e80a44b14745f84e818fbe1ce439d93df1d0147fe114839ca3f71f7c39c873b27be093c1229268a3df094491a4b7784962dda8f5d3df23b7393c05c87b0840f1a648b241c58352071410351d7a84622928e8c87b10f21f9441b417795fa05dc57a410981aa067c08451b991022d865b08396a3572a6c3db8a9ca2fb2b845d98af6a2df2054580516d814a51e272dce5b14e945a600d93b2a2bf17142d08602a2af15dc33c4c838032320a8a1c221008d450640f8ad2a27b207c57042ff849e0bfa185c0eb061544062e8858297ab2f5444e50f995ee079453750f184a216da868cc9b1575428e80b867d05f241060d080829fcf1664a834fe38e0e2a6a7e2c1fb0df93df63888713118628dc7f186449cbf1c3c72f4d9d9fa63672797c7c91625073e0e281cf02a9044e089833c9e0b0f5c9f74ef386a212c272dcae718da2a8a6e1cff9083a499a6ced38b0f5a02e43a04cff8ade19e2671cef51471320e00d801d13292e863e189a8945f355c72d8c8b0f7e47b40178599081e0664172840518e60aa44b4879b22821e7a4f4ce5d1615253e0fe8700895b12b49fc888a924b107479c48d38cfa4eac31c45458afe) (ReplayFast.packedGroup 6 0xf741ab878514b6011c5aa802322850ea61d282690ca619541ee854704be0ea41ab8a5a875351740bb86070c4e1b647e343a584d2194c32a83dd074a14441d490f10a760d5c52d825f0a8f151c5728b1116e22bea2a3c5470eae51b229dd45d02ee181c3138fc70d324d321d4c269074a14ec29f85110caa0f7402a80f5028e0ea458d8d4704860e440248521003a155c1528357116e11e425a4557851a155a6a3c6530caa0f7402a82a316aa097c1ab8b150a8f2ffca3643a5aace09a46a3814701ea33fc329865507ba01541d28547054a2d541108391008e22dc4604d4784d2194c32a90f1074a12a267fc13907ba03fc0fc8dd48aaf11e46a34547874a0cb41ab8b1528ba05dc303862909ae189c2aa8ffd0d32176c79a8848874b1e1403d83a4875304e402a83dd029a0d2c04d839116a9011e1ee80552a1e011c04143a5a65e504c84d8e8a808f0f7402a83570bf6296c2aa84f3008d09a609c83dd00aa054c62083a51c6a036c08181d7075233fc134855700f6151a2abd5730a8f2c942ab86050b4e543c0414269827238d402a83dd02a603d467f81f304d2151c0244cffa26a0e946e392fb06a233fc04152fb827201541ee815300f603d41d282a516aa0884023824d0a424bec0414dc7875204e471a81d700aa0f740a980f50206036c62095732aea53e46e3557587ba01541ab85f5054a2d542ac82210a42011aab9c7830f0a371e6e3932f2826426c56d86431a6144d61d4813900aa0f740a9810301b644d473c85d30b921e0c3c295750aa5504e84d86e119522b9a9a8caeb0a562bba89ac1391c6a07cc02a8c410da109a6121826900350ea61d4813900aa0f740a980f502060e9470589d31c6a07cc2908547865e00721d4c05507ba04e40a980f502060e9470589d3089a31041d4935101050ea627985570aa61e142f7854711390e961ee80ff027707e470f4139874a1e143c183dd02360464702913501b603fc09c83a9282655cc09d957589ae2f3ca2e55738be617e46a084772ae504ee02a83dd02760e9408c8e05226a03fc09c83a90f0a1e0c08685530a2251c21d4c44d269e0a5c1d484b0a82738141d2807b0f0a1e0c0869574a26b38141d2807b0f0a1e0c09d810d07ba015470f92ed03ae07fc6e3d32f28264cbc8a88d110a222bcc65491351b8e1b9aabad45d1cfa3322a38d15128b9504e6888adaa137181c84d8626a65f2be457e8af51952340a705c243089a4cba1d2c11b095204ec1ee805501ea03fc09c8e0b28e20e942ab85211a820d2ca094e0b8046382a1d2d47109e64adc0418351074955ce95b8ef3010555c62f78554aadb2bbc6888af882770f7409d90f10ca6195408695712ada0e74207844d28ba05dc88f8096aae30d5c3c2956d16a955be1ee8c26aadb0944329813b0caa04341ee8c272ada1e14254556da8ba2ecc0bb509b99521a1457943a5854a0e94258409b814e028c1a582a5013612c2705c0451bd3090c13582a289530f7402a839707323c1412184a9054a0d2c252814d0236350408c80450a424bea254c4a900aa0f741d5814c89530f741cc828d048608a41cb844b089210dc7828c2724ea01540ff81f309520eac705826d017602642f7909b0aaa17545a88de9134e05dca2e93370d3248aa84dc4d708b616ac934887b162a426a924c3bb06ce49226abd1ed045e28fc3848d5719163f9c1bb842f110623847848fd480f3330c69886df09ae01e2381c5cb0bae1c0a59ec0c3032a2cf24d0c9a10c5155ae555911b152d55a6457918e81c322cc070556787b646e2aa8d55115c938f63f28e3d10e536fe2f98dbea2d300748b4556582c60ad2ab1d12d108654462cd9510aac31a845a5555f8f8a1f1c470499f803a006400d899eaabb29ec1e18a629b0712246c18842a28b1f3c8a246018efe180299dd33b0c4946d60b1820f07f11fd683287f52369556e5858b0f0eba2f42aacc16307f1555e1e6927485db0bb4166555584a20f6c1ca46b38a3e1acaaa9c3390f7a2112aa1cd4f17a62114421912d219954de11480a88d671acc7e354e7808200f48a852678032007400d926719063fe43039543133d42c63ba877714f9391e7238b0d2a6e2c02723ce4721622a2a3b5c76b161a2c043b78ad48ed7539c3b58ad6aaa32b5c2738b02a9cf1da4a73554f8eba2be25bccb79049e020aaa6d465219a2d2c209848caa9700f46b055478d32181c6c58cad1f8e332478086df0dc216c4aa35549896612e494b92b705fa069422f5547835a048c50555458ec62b3aaa1c7091d3d550656a8c6916014bbe9778ae29d9322647648894aa7f2b746698aceaa332194a8c553d900234a2517c757145d54ee1ea8055283142b651690ad14511ea61a687a8aa73015459255378ee22a22a55c083295605f28a4cc0316091cfe3c1873e9c6b0f7471a505ba292416aa98c24b0e8154be5878a9f083a2aca09fc13f080d54b61d98384aa5716642c986deaa532c2c3848b04aa4f015c2aa40b9862e02e2600cad918022c12a92d4a325693c6e1298f1aaa3f39cc57a48cd919a220aa55c7ef295541ee474907aaa3b1c447ca551b820a4f52a8cc3170f5942e6a8587630eca1f7c85c8a7caa2f1d743b18ad49a37346c56855158e0219449e14e1d86a23872a87c353049a0a9a662c5db19895436124873aaa171d5c3b18ad0aa0f)) (q (ReplayFast.packedGroup 6 0x3fd47ed48d39b7a1c44006801d0032006c0708fcf299a1d940248979008600e45c8851d1bae22a4324864d0c8a202c40a882b133e358435686bd0d6a45a44c38a1f00f6549479f88d31336135c49e4dbd8c2a184c8648be31846229c8b48463299a03847e78dbd133e21f4240801d003600644bc895b26263fe43088e3b00b6261c4cd89892a1235aa864d4cd01c23f3c3b2801d003600644bc895b0d8e21f47c6863d27b13cfe32790c89c771d9428d8d8d0e9a06e45194dbd81c23f3ca668765192218f445444598fce3cfa1fec6930ce6164444440e181c202d4139801d003600644bc895b0072350404c8e3b07fa31746de899f08b2118c232846908ce26241d683af07aa0f3486c8ff918be109c5968f8d1bbe16744748b27126224e4863883926f2516c0349146a8b725f42ce8c730d4a0b9c8fa53798c221af47418645098e159a863c01d00360064012883517c620542a590c688b3006c00e8019114a516c00e801b003200e44ad8979299a038405a83fd18ba500445386ad26f211fcabc8dbd133e11647fc537987fa317407080b5003a006c00c897912b600e46a08099075a0ebc1e6901f1ff136f65c783fd18ba038405a8273003a006c00c897912b600e46a0809908c611a423383ad075e0f541e690d91ff2109c5968dbd1f1a1f143e388e918e624c48a3c1df1aa90ff607080b5003a006c00c83fd004a451c2328989106a205445186bd130e51b42a5899ea28f006c00c801d228e0ff671d8a1f01c202d400e801b0032504c1fe880b26f1504e232950e87fb38ec50f94cd01c202d45c7899f0fc23afc7fc83b52af222bc03d889f10e6103c1fe5379816a007400d80191a4a543a71dc0e1016a1ad4a308c891c761b5400e801b003225e401c8d410132229c231846908ce0eb41ea86d121b232d47c6881503ca267c47490330dca4acc4b985eb256a345c7514e3b98ba38ec4508be89c77202c36a80b5003a006c00c897912b600e4a3088a708d2504c7fc86d118be209c40a8e3a81c3038450f801d003600647189378a8233d6450586e0a4cf1a24a08425b8bfe1e142ac40e1803a006c00c957704b627bc187883723a200945f186bd01c2261a8e8c3570f0a36d212dd5770036007400c8099110a499c021949506ae22d42ff8785054a0a848e883d704b5499eabb957d1f1a499aabec783299a006c00e8019133e55f41968357004a203c3ae9376a4cf55dc3c194cd0a521b5400e801b003225e44ad908713ee55f4196835706a2009441a875d102a45144248e19108a17a404187d112ea06145a540e1803a006c00c89d311660c3c0708c1b18ae499c4fb5577933655dc00e801b0032010c04c807b2afe45a41ab957aaaff2054452846326f155f600e801b0032010c04c957b87a20a92abcc9af1d4555de5ba8ea2aaeb04040fd814eaae717e472655718bfe154aab7c0a1013a027cab78025102a0274050809f1912421c50f556f8a061dfc5d48fab0c9e267c65a8a1e871b007400c801b1d46350404c89af1146118c40583ad238a20548b487df0f5635c42c08fab0e8201fc3c0817f04aa0e342034e9d9d46184435886d507c21e3c00c801b003a25e401c8d271d3a1a1c5ef89af227234c418a81b9164e24e4383851d1106159c0648e829d3b287c7518d2717820c543588019003600744bc80391eb21b840d78b27120e44e43088e9d0cdd49be03e82c124dd310e4588c42a38b1fac8e2550fa51a2622824c613209151b600c801b003a25e401c846908ce53343ae870f11461b14aa9874b1bae21a4593454b88c6366c160854aa8271b546a0801d0036026400c93af17d2118c23283ad13120f3c86c86d10d6a322440a881f199e202c71dd169133e549471d53af803a006c00c8e31262527ee3288fa0934727ec4d1829ca74b039c3134d0791020eec1c247ff820a469a3cac77123d915261eb83e2875318248c388890c4a0ba40ca859b18e6234403788fb12ce264c3ca87ff01da0de41d4854911051ffe00680c31a0d1e5630486250b36139c26c87d9075203b406180c111061e543ff43a98c4a166c7b183a916854d3e00680c10ffe281c997c5b90acd43e687c8ac2a5f7181c56e514395d62bcc3df8aeca26b46143148e8b95b2139c5824db98c0e36e2705cac90d1e2aea703c1a5038208126e3d293080d34fe3e58d3e9a8f094c0414cff84520e2a5e1c5150a322ca25d2c68b27492dc65c0884509360b7c13a90be8c772c045288a1915de2cd457c455799522bcc57e868515cd152687787150fb10ea67dc8365209a1f62134c4ff0c75051e0e886d08273020c1418da2808f33fc13486530272011c22683a90a9214fc0a3853b87f6020a0a3c3dd184e0cbc07a8e0b13a6051c22683dd0a75151e2ba87aa8a774d3c14b84b108f22f0c00e43a9808e113467f82690ca604e41ee805507520d441a580832ade03d470589d3074a4ebc14684a988f20eb21d4c04707ba309c67f8b55049a020c1ee8055054a011c226826901ea051c8a1809b0aae0e92023c2690ca6195409c83dd008e036c8788dd503ae12a43c2807b265e0ea45738af30d0a2e921d4cca91cfa1b821d2c4f3003a1484ab8404787ba46e409c805507ba0e940eb814d01ea09a4329865507521444023945d02ee181c3138ffd0d321b645828f35012e381c6cb404799fe) (q (ReplayFast.packedGroup 6 0x3a7623a80189c7744e45784e358ed22bba6edc80f1619027e5758aed03b62bba04ec09d013d02861eb8e6f256e080204fc0a1013e00626e1c5ab0c7136f62d087aa9b4305b43404c83a52e11d425b4bdb83fe195471a4b3995ca1a3c5784a1f8e021bfc2ff865a93ef40046d08b2693df22cc5d684b4933f2c9c8ac8b4a933716546a948eb896a12e447593fe932b2b7c3b48ae285d70bac1ad4989804602042d59268930f041404149798eca29ea12dc65500aa096a4add09120112536117800b006a0e0c0ca8ea88a97230c74984bf0c510f7e4518315114d0e361ee8bda82fb1e0c607414f8c122ce2070c5ab0c6102d631886350b5620ca024c1050c69010e3588ed080732b443db8ad2804b376c56f401d8d421f14444401b870e0e0c0ca82e9129900660708fcf299a007400d801912f200e43b2817d016a0124232846908ce26240218f65130e053c35a86c5143e30c44bd838d13de504c0128835216e51442a58597133e33dc2f4438d82fa02d4024846708d2007400d801912f200e4232814f0d8a2c9c49c892b299a03847e7876500863d946eb9061071a267c3878c8105660b74462438da99a007400c801b0092118c0be80b508ca26244ad803901c23f3c3b2804320c2375c233846912f2053c3628b271186185449f86ad1eca261c3c790c7256a517c41c82d52a463fe462f8b2d127a167469e87d8829f228c021c01d0032006c024817d016a11944c4846708d253344bc80391052207c40a88a1164e267c8b4893900863a8c1c691390c2226543838e9d1106287c064941326f2456462e40438132007400c801b0092118c6a0817d016a11944c4881f133e202c40a91692946366c0708ced075a010c988807f2606548c7639521027e19f434083df034a1b443d393bf029d0fc6a9586248093007400c801b0092010c5d388a517d245a450f83f1135e261c03d8c830e8a146c64d899b1e7e27da641c019003600745d388a7114a2fb45f483f1135e261c03d882b12f200e43638b27143e45a4024804312b6320c4cd85ff1e7e2c944fb86551936454486c87130e22043c4614c83a99a03847e7817d016a0efc3b288a510562fb400e801b003200e44bc88a7174e2fa436388e312262e3c4cf89af130e23a450f86ad0086256c6a089d321b2320c4fb867d291a194433c8ff92aea15dc80f94ab13dd320e1df912b211e07a4639833509250fc600d801d0032320c4fb94cd01c23f3c0be8765114a0fc43a3888110fe2fa450f882b10162e9c8b48bed114e2e3c02489790086256c01c89af0d8e45444c38b2711c6032403d8939120628cc08a89d3133617fc2aa92d709ae22bc66184cd18ba1a842b44c83a99a03847e78765114a0fc43a38881003a006400d8be9143e20ac4538ba722d22fb40248979008600e44d786c70c92261c47180c900f6240c08a8f3f1336274e026946a87e321fca66801d0032006c0708fcf0eca2fa450f8ba722d20124021874d07e227dc4d7851b130e266c03d8f3e87e3533443f80e11f9e1d940be80b5077e1d3400e801900362fa450f88a510562e9c8b48bed114e01244bc804312b600e489589af0a3614743638987133624f4593807b0bfe3fe42aa8ebf09ae3174661860f2ac105f64e9801b003a00640be89ef07e2262421e8c83174e310c8b44c8393a6006c00e801902fa27bc1f88989087a0c3c50f8c43004a20d440a854b1a4e3a8a4e9c01d0032006c1f88989299a03847e78765133e207c98388a31b7a2e3a1f8c0e11f9e006400e801b02fa27bc4e98ff925ee287c187899f00b62e3a0bec48101c2007400d801902fa27dc1f88dc326264ebc1e58463143e22944538b8f10162054356899f135e45a44c388b500f6455c71e94d105964b2c3ef87ac87e30fc44528b8f101620544cf9169114e1ab4a5192b52af10fc600d801d003205f44fb94cd01c23f3c240897912b6350404c84631906228c415931325e63fe486c94e301d24074664860707e247547e34c839142320c6dec1bd07c2120400e801b003225e401c846f12b21b1404a4c83a99a03847e7876520c2118c64189610036007400c817d13ee12044ad80391a82026498a82630e9621f4388931325e6231c7fc90d929c6038c7b1903b0c521a8402684ec9907006c00e801902fa27dca6680e11f9e1d94240897912b6350404c8dbd1ff20ee488b8dc307c2320c71d88a3037a3ba413183070e960a1443e92f30462436447086a118d53ba64aa846e9c77006c00e801902fa27dc6de8dc3190625e401c88291056228447681b91991370ea668ff9222e03847e783b9003a006c00c8979007226246e1805b1fea43f44524dbd8902006c00e801912f200e46de88a5114e2fb441586c711d936f600e801b0032118c9894c83803a006c00c8979007222944538b8f17da202c40a882b0d5a267c8b488ed0d8654944c348d3984620a42de874e82fb36f4a6680e11f9e1d94240801d003600644bc895b0072350404c88d31f1a05f423892f3262643647fc91e9127a220c3838c832ade266c5ba851b009a261c29a807b1dd124f643f836506ce231c51988ed10561d2a0bec01d0032006c30d898902fa3fe41b1893c82fb120400e801b00320f2c9898e6f08c605f445389af0d5a467a49ec01d0032006c4c494cd01c23f3c4bc895b1ff2370c1dc92f700b6) (ReplayFast.packedGroup 6 0x228c4459145108a1d3c45282e109223ec2256c815114a1ed43ef87e70daa12b47e9818514423e8aa2bd1bb26df03e41cb4fa394aa277450e8185228a41947d14a2188d620543ae88a3108602cc8a290650e9e2f4c7d844ad944229645888f350eba210c45184890e9e22945e3846d11d244b428d8ecc858b0b143f387df1cda1ed4137822704964f5c9c484ad0f4619e467294a0895b4dbc23b84aca6df0cac196888b2a5e45ae3ae90eaa1ef0914a4440d78afe13f406b4ed99f8e2b9a738ccc1003139b67e98173261e05cc8bb801908fa10343d38da09bb3181c5ef4dc98d42109c19288e924462434a2d81e899bb1954abe8af8984f07fc32a86fc8c7718ec54f844d223a18ec54f844d072a08a461380db10fe2be466e8ae318321a14577889d0f6a37643948b01202e0a0c0cf8dc89bb32c5458682511ac31d945444cdd8c762a7c2268c27020a358466e4d6b8d6238aa6b0c89d05062c5266ec63b153e11346138105072a08a443f889d0f6a0a0c3948b0098332204313463b86c62acc60d88b315f226ac0ac8471226e10f41b38365110228644ec889d0c761e3c3f68b331ad636bc163816b02de2bbc04e80190d6212f42d788c712da201633a8e710acd18ee3da82a92836515a30ec87d1112187439345b18daa4d2a2a7d03323b901e6abb865315c62ecc086957d26e61b541e98079008e2a7c9a58fc719222c1c2a78ab3087a26ac6ec8dd503f237f22a7ced91d3d01e61e995770ca62b8c5d9810d2afa01e42a785b10daa4d2c6488e31160e0eb459991728b632b8c36a934b192218ec5838b331c620eb466e8221183252822a7c07907a655f4abb936f0ca62b8c36a807b0a9e2bbcab686af0d0a043465686e101b643da03cc3d32afa55dc3298ae30daa07e42d8880500f22bbcab6854f0d0a04348b58cac8b6303fc9764079830a55fc544957d2aee194c5718b0d0daa04845288a1913b22a7c40283b915de55b435786851cda01e46988cc31ec61b84896804b0b6240447d381ad05160a1c1828d60aaff2a243b28b0c900b2014a50536f850604e4040936eaafb1b54abb8653161e2b8c240934b2a8f0f7caa3557983220664370557795aa4d0436a812114a228649a586d518c2192c30a8c23271a0f7c0dc8d60aadf1a2462f5561820632baa95c15d1699548622584b0aa1f3c5c571550983c61b92a66c07f1b26290aa64c1a705f20e4422b54ab8d6a1b929e5d31f15914b163e890ea9eaf2bd457b87b715f1307654f8c1d15353c3e5f48ae89ca7318453e4db791323d5c31a4d01814a028c41b411d957a119455540d981b20272022c11d0089316e8ed839886330c9c18c8872983b2a4c2af8a9492d716e4159892f12d60254361858c863f07fc45a84ba844b1dfc9e5411998b604640c38a78823304645408c5b150639fc23886af0c22089489b8a8d0d122234337840f02b21022112c3af1cfe11c408c8a81063e34041128c1c9a0339fc2388119075e340218fc31f183934065408271183b0eb4517c10d2271046662d8a770776297473f83af030e29e42388a2f003e046460e83ad063e09c2517cc5b150639fc0c38a7908e21ad432f8d011b6e30240b98a2f1ca60b0a517c47114522fd470a8801151a2a1c5428709145d36de62d8a831cfe061c53c840f252e10f45468f0f11161ed46db85770b462a1c3df8a8500f61ce26dbc7b50cf21a046db86d10b92175c20085ad0f5e1414898ca870f7e2a12787d11f14fd3b5e27e87409ca736bc2a294c89a03316c54186b51dad316e53b83bb14ba39fc1d781ff18b622cc45a8a8d15123c3c10c8a790dd2103c21d92971a023cf45404d01951214ac5428ded150e15dc7e98d008dd312c472986e906b5316e52e81ff14ee316c78784b9096a0cb417a835b22623c3c544821914f210f454694410eba20549bb8a869e1f11c410c8a7898b729740ff930114ee316c787801908f2046c25a83ad258a19543288e45029a042e0d3810b003e09c2962c1ff221a4b12787ca8d03fe26c451485f70e0a1c0432886ad0d923e0c53f8a810d1e19bc336888d111226bc1ef8591036a28ea62dc1ff2602316c00c85f70e0a1c0432885cf0bae3e0c99c84b513de10f43fb8a790f560d8c7874c5b83fe11e462d89eea6030d3c980545f97ea517aa4ac1ff0caa1c12a36c7131106085c3a65461951229e40978a86a8bf1134a09c8b3113d2dde0118b76a7ff0d6443a53f581fe0f3c1cb40f981f202729ecc5d70da14efe6a38394a75f12d425d831b06b54b8e1ea92e2a6bb23a4989c9311aa935c66b885d10f5903c609a8137017e03c205cc87110e617dc6b880b90f5d215642a88530e0a071c37d5311905a20bc00c5263a4c636da857c037070e00d41c58367084a437a3aac755102e42bc42144df9186137c5a553038f5a17443d851f5884e47d296bd031080d45de23d9176a5970294053847e9bcf146c6f34b718eaa4d743e68b70a3ab2b5456c852b15a1467e7bd8f64a2d3334c54940fb81f6027283dc6bb20f52d6e5c38b5b0139455e6ec813e840735dc10151478592102a87ec82b08d6229286cd191020609a495b494f916a253a864c5030e7d431e9fa8b10a123070c37e4fdb8e761ce41298fcf8a0a020a79fc2fb04ad38d671a8aea9dd31ac45674ec795ea1ac45754ea9a2162742751c88b15e5))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x202c03d8f652285539e7218357116a539cabac3d10971539e2318e4306ae1ed4452880b26c617dc455514b9c8622d48a594d7213e1ed472188b503fe1ab48a594d70ca2539c451880b0e0a194445a85fd0bfe17dc3c58e4510e60d541a7808300320744aba54e79c8622d40ff86ad19b60e328a5d14b0d5a2214a7391430997182434795a51146229c1ef8a070cda06d42dd84cb1d01539e3568e43116a1ed403d86cb0d9200641a78ce710e5452e0ff81211c8622d43da8c3d229601eca7383552b3e21cc1949584a9cf542c4798e430e0217f404194e7264e06143038dd9243a566a8a5d3ed110a272c4799143230e1a3c3049185110618940ca80c306f2139c0768aff149223e4aaf4f47867e124a50ac40f2295216e0fb88b510b617f464144cb80ba1a54446818b0ce219bc26585bb0f22159c50a8f46ab532ac43df8aae81cb10bc072888d03263132ad3c193026d56963e987c515fd568e2e995a18b9a19e2acfc8731c4e20daacbd59f15e93a067408aff0faa5082740c7c70f7e507a62ec6b52b3e4cca13bcc5d04ee536cacb9595075e4a0c740559f8f7e2bda740ce812ac208a408189cb1c0a18e46d293269d03272c9c794d729ce2ff43038e81110e1a8c6ec93ef03fe4874acd93272b3b1954886559b8f7e1f545268b4c98bb09dc8988c5d27f1535e57087bf15bd4fb656987bf15a109de5468277154631761dc94da84ef2c2cacb938f04ee22d4acd4277a71e0ebcaca959729b62c2c13b93ed0236317498093bb03fe535a9f6c8ab23920eb412f8c76915711dc23c801884ef09dcaca959729b647249f6938f1616567445553eda71e09dc2fa95952b2e1ed408693ed10e201ec89c9142ab3b175c61e959b996a2bf2455d38f0bea0ebc58587b510e24eec03d91430d7a31dc12f88ab07594fb640585d7187a535a13bd595160a536c8e48a8d04ee2b9cab081030452328c7f0427795b2300413b93ecab2f566c54695971591566e898959b2b2e2b02acdd1310f7e2b0cacbc3bf29b54fe69fc8a9aab2b565c89895952b3329bc3df8a6cab2f2a3453a95958786536aac9c8b5256e12d425981fd06aa020a92dd25b0392007a92dd25b039205fa63fc6df0dc2165c63f502d914e0f7c47481b52059388699f8e20848301b42ce859509be3cdc120453989ce1dbc43e872b18d208d411b822f1e262354639859d0b2e18b429c80e9009d564678581eaab1f20a45ce558d8d8611a4453510583fe22d41c6471f8e3e4412870ccad0c4a3d8c870558b8372229a0ecc1d9092556263bc8d52ab0f53fc35a9071240a23a22e4c603014a17240a04299845e0a647dc558583fe0f4c25c55839fce3a3aac0c5c1061223a29a7c6090cde19b49a781610122159aabfc6a32749211e42288470eea17a2abec6a11a333464661556da4220074639825922c22292710ce2116994c4e0c99312969b456499f8b4caac71f34211823721062cdaa97c81d08ce2292a8cc1e517f1522e35d8f0b0dc10ea61d49184a9130ee43b88f370e564cb477e82e921d94f6e1b380e3070d0a6643e88810531137e7a287290e4e08bc26f529f901a51528fad01109d94766966950d01ed05a6022816901b143de32886351f4203da5f5cf4317d52dc60368b70a167203c85944ad910a12b284dc61b21351d563838754967b00ac59e4ebb8ed23aea85cc3b323e9060e18e951881fb42e4a8b409d81fa02720b7c16f013905a60b4809c82eb05d404e40f381e6027207bc0f7013903d607a809c82f705ec04e40d581aa027205ec0bd01390086010818282ff00840bf401f803e05fa08fc01f023d41ee5338a69230e29d27b3ca810d1e29fa736c245053a0a7c3c180589b131f9c06b8af30fbe3cf45874b2380aa2c8a6a7caef15d22b3440a91d898d7228c84c93da97f706940ce914694433d4445249f581b604340a948eb95fa2b240f28a748fff092c11346d795061ac454040d781ae1f9c3ef948101ae05c43f38e6d1fa61ed44458889081e1b5c3ff84ad895a51ea36bc7df1fa6035c0b887b50fce222c20788b7079635dc9c68463096912b65898bfb15750b1634c8c6a82e31f9c3ef80d71cda3f4c3da8171116e12b436b93d717c64f743568463058a50da36bc8eb155a20543ae884311461b5c44448eba2362a644fa89b5145a21865f186b9178e41ea256cb0f14422aca0b8c7e71cda1ed40b842c58cfa0f440ce88ea82e32a844308b1081af12b43f387df1fa639b406b8d4f058a02740b88f66858b3f4c3f5948b1b12498c00c90f7058936263d38da1253d353e3da8b0f1566446c4458a9f081e1ffa510d11b153d12b63f387df0daa39b432f8fd3030a1ed4256803f1b1228843da87df0fce3f4c0c28e6d095a00fc6c486d50fd2353c5888ab5068a20545508d25158e52244518a5513ba1b1c36288e90fe952261318a8b04a24db26a7c60717be2f4c01f875d102a2e9c5f18d4f2ac6210c42281bd062223a4476897318e62e642f483370a3651b41334d8993b23622256c7e70fbe39b47e981850f6a12b44ec8a191b1329445878ae31566222c444841f0d4231cc87e8dd91d7236244744fa382e20272256c7e70fbe1b54736865f1fa606143da84ad14432b945548ae7138a28f458b8815108622248329318895b1f9c7368fd3030a1ed425689b914622ad455b875d102a) (ReplayFast.packedGroup 6 0x1c348d845df8bbe204475d559b91020d9486f8624ab332344470890b118e13048694da1834e36842bf80d8ab2f06440ca8136ab0f2a0454b8a53155555ee3e2957aaaf30be40d38082aaef39f45f154e795de1ac457c54d78bf25196280855a9ae34b7c3f38a130e7235c43d846378206435c31b84ff237950a631a863102022ccc948540d83ee320a9fcc7ad0f6217442c04e679cce20d29f6c40508fa11ec00c535d814e028c36953458222043c594531392be13b297acaef101e2bb2970cabd0d122b22968d37f01394986270872aa34f03e406c4b5d96ba330433e86810b9e00625aec17916b9452e0539344a0db10b48369082988331047f8d57715f131068a58ad514a2286436a8651234e0434620804b24c2228c1ef88a71fe206e49a0946aa4c3545c58651a79b1a2b528a5cb0d07a62a24722957715f207fc328948d02aa055ca508a9f021a036c23886e90772191c20788810709450e45580191de609b48154f2b88ce3caa5cbd58d11d245845cb5131a06204fa850c0ef00164982833c5670cd9402e3af90809e8f146c55c49f3aa4627cc2bb87e30d0215140bd4bd597aa3c06141810508aa469a5eacf471e022f527a3c6391e031414521407381021fec0394ea78d2a2382740c81925a13166194940c8c0731643014e4394d203a456d4d7b84322a4262ec9e30e4d23ce5968863910a1704a6d46bf8c221afc088864687531a3c1d445c181ca35ec2e093ed1396390c44288630ea601ec3c28c9d228644c4ac689c329cd218e2e093ed1c863174acb85ff01ca35ec4e587b5110a23cc898827725063a0464e94e708d23c2c45284931016218a740c8f32506221413b85c127da390c62e95970bfe03946bd89cb0f6a10ac908888d29ae1a540c9864f2286125419688751016228c3a486ad0a2219e49ce855091e73174acb80e51af623cc1e08ea72b3131760728d7b1fba5694759922721b63a02479c0e51af63f744e588f32b4a3c043ab8aff14924d543e38b8f192234942348c5d18e63a047d889290b72419c5f84c5d8b824fb472180e51af656944798f010eae2bfc3e38a1114923f7464894032b2e17fc35688850856484444694d70d2a193c37e91430cfa31749e14f0184e603946bd8fdd13965694721883929e232747a384691e023a04acc806900ba10ac0ef935c9e8f03946bd8fdd11e65694721883928ca4bc48f98b4b1d0224cc7858f469e030f541398f0127f203946bd89cb193a3f742e093ed2b4a390c2348e211d02436cacb4faf8d3e2232780c0e51af6272c64e94f11fba23ccad28e431072109c62f92e5280211a474088e900d24c4a753c5c127da03946bd8e43075e0ed49fc8e2180aa37a42ff86551c4a156c26780f5133a054a62ec5c127da390c2ff80550ab613d427f83d518ba040407b808304d60d4c52d4c5d9c8617049f68e2500aa17fc70f81fb010653eca9d85d5106d170644285c10a52536ca8580e51af6272c47995a50a363c044418f8d1dea51b4a2793271152481468e8df3164e032449c88c30ad2136c266486988d250a22e0c529110a536ca8580e51af6272c4798e431072146c30986151dea53c4622874d06264d54ac792050faa561c5198b4d11da51ac21588d9111a013c1e08e2089970f3c86b40e5910a536c4348ea70b823174acc84cb01ca565c9f695a526aa4cfc35d8e810d3e380483b888d27f256a40ca91631e96535a753c9cb0996542c62293ec90d3132ca8593ed1396563c265950b01ca565c9f68d8b10d2272ca7888f32b36132c9f68e4d9f5e229a62ec9cb0996542c072959727da53c44798c5d1c9a3a9c6c588a71f5e566a753c4cb2a162214072959727da317499f87bf1c9a29344e594f1090223cc72187b50d621aec8a1959b00f61a7c0f09077111a1b9c0ca85db1d4e202c43a8357226209dc6254ea7a9e22efc4524e4d9396563a62ec0e52b2e132c9f6950b10d32bfc3e38a49139623ccad2958f26aa31dc4548c91171e349c18885151f62171c83b88688de303dc0a944cb8a520394acb89cb11e65694721883918ba132c6c58c9d07be32247538e8126aa3c2c3ea90a10dc9132e0728c5d0eae280a18cc6af0d12223417486110c8e55e4370900b110619bc0d680c918e60fac97a40e58f6a390c45a80e50bfe2214811914b00ae0c6435688a310164d8c4388fad069e01ec8a184cb29ae193c382947303fa006404185d31c99039672193ed01ca0d5c18c86ad27da229c23188a31016039472188b50f6a4d8c3789574a04722d41ab90228633390c18c80e527da17fc941888513963274898914b2b3222d43da918f29ae4b84a7395ad1146132cad555ad8f6a06f436188a52b57450c405807b10e155ee3e38c91171e3ec445454e7939653c447995a51d02566c9838afea5c3390c8c794d70c0e55fa072d283110a09dc4e58c9d2262452cacc8e43116a56943da8529009a1e2c072832d06aa0d3c4bf828904c6539c9708870a9cf0b9c2ed85fd0bee3af404180190e4a06140d5941e81cb452cacc89cb193a390c45a95a50f6a21ec439959f0bfa202c1808329114622940de8e8101ca4fe41e59592a04717fc8114319a9ce07dc721914b116a56ac2ff85f727da016400c88851c860c6403d8b7522850c661ab87b5063255ea6ffc6951bfd56ae7218357110a22d43da936310f6)) (q (ReplayFast.packedGroup 6 0x10741c4911b05ba0fe40609007111a065c6af8ae508ca049c07788f71286337602d83c8824f324c88d87b501ba34a41b1900708ca2b1c235841d07120b741fc80c102b206d406280db1abe0ebc03a8121076e016454595b70f02091439c941909fa220c3898711165203642d780450031031606e8363083a0e244468197223616743da8c9301b6357c29a80750c3e031409382dd200e0fe40da866702c6242448288f912fa03bc352812107761b545728af100f63ed4607865c824f031430f8719032e16743da80db00560ebc46890f511f61e3c077812107760ecc1db8ae5158e2a2c1ab87810c7218d428180592832567c45a865c81bb0d8c20e8389111a065c88d859d0056357c03a80dd0c3e031466e80ef0776049c50e8b031fae3bdc1fa8eb91ee6197c71d4f739d663f5277bc8d1121605643338fd502c62bc436a81ab0cfa43743684cdd883a223488d859d00ea0d8c47a88fb120a234416e900707f211b4333816281bb0d8c20e8389111a065c88d859d0056357c03a888319ba0eec06e8a1d160643bc9a94cdd86c6220c88d88630f1e10741c4888d032e1674015853500ea337450890f505ba401c1fc80c10e261c4446588cf121623ec4979559230e03ba66ec41d111a065c88d859d005601d41b18fd71f722344472890b11f624bc85082b50d1e42a2649c363083a0e240158d5f0a6a01d45868a19223622341dd859d032e324c4318b0123b21e3c46888e518e623ec49790a10c3e038c96a4c938a6a10746af8b0d077629c463a8ac506c60e24442888d07c20dbca5080db075e3dcc7fe8ae303fe187c6498cdd1c3d324e20e85351dee446c3da807b0e722b549ef8c9318c13dce31a86530ca2327e9a58c408a6b01d420e8363223622346f691550b3a526c30d85350d2a327c6af838900562d2c46888e511f624bc85083bb143a449480089ae993f14d420e88391bda4554446911b0b3a01d434a802d11ca24bc64f8667123e0d8c4418a531ee514d6a4d861b083a223488d859d22aa01d41b785352b7600b48ba82730772061c6fa93898daa3f528bac5352b76446c3e4841d111a45546f691748a6b0f841b7883922361ed43e4841d111a526c30d859d22aa37b403a836313ba2bc4581938902fa01ec39d853504523ed41c4819711a223947ea88fb125e1b54ad290a0a93701d4ade89dd10722b943fa8929120a445ca9b841d111a446c1b18a53293656d41c455bdaa6e20e488d87c922aa10746f6888d2b76294c8bad49b031a4bfc64f820f22ea24b2a4dc02d22361f2420e888d0b3a45546f6807506c6234447290f31216247c49788830476327c067820f293542a688b841d111a446c1b1861f01c6220c0b181b5215156ee20e888d223616748aa8ded00ea0d8c6af8389077600ac0cb88d111ca242c47d892f214256d630f80e3110642a4aacc46b08da0874aac50a9a9de30bc854821caa6f107441c888d223616748aa8ded00ea0d8c32f91870d2a2ce44e28a0511a2239447088fb125e294c5d58d5f07120eec8504bab883a223434a911b0b3a01d41b195b51755405680a94ee9def2bbc8c38ae2993f10741b183f525fe0c3480a4baba1e6220a5c2c075083a446c44686952a6e557a01dd11b0c361f1c20e8c8b111a167436a807506c62eac5c283851bea48547ea80db2abe135c77b8635123a1944a9b8009007627b464f823aaa6f167403a841d06c654dcada8882aa6f1c5c3e39536ab7312cc98695489dab3b5458488830fbe1c1c5814b29943a27745944ed59daa2bc2a95c7812395056e4ee8a1d00ea53bc61782af02b654aaadbc78106ae0f4415355379dee1e5ca9b55b58cce3c2410792feaa6f3ab41fc52d5a1de220a8eccfd70fa22c02879c2e725aa3dca854c08f02c53ea662f8465185e0634596859d06c6283c44186d50cce1a926f8c5350c69233611d8f730f922864466407594aa10741b18df101b60e141dd8a25076a28d4030805d010e022402f808500ea507c1c4822f04520ebc4928a291f5228f44f289a52236223464587b50b821f2438e8a5111060d5c8548a410cce3c2449682b4a153151403d80f704d60a7a77ac7c9109537c6030805d010e022402f808500ea507c7d48a3d223618d431c84d71be22e146848723148a193c8544df1877628946f88a390eae3bd203ac075213b2914684c0af016652aa29ac0db2a6e0e2203ac53522361ed47d48a3d148201d41dd8a2500f619444fd920d23b218d203ad11b0f6a01d229ad11b1f5228f43da8d090d12291429a909d00eb3ea451e8b8500ea08a426b85030e761d4c854509d94a202c405983b9145205f451c8775102a212229ac53507720ed41dd8a29146a28943c08357116a561471388aa8a6b3ea451e8d29147202b45c280750452135c28284fd0e765054514851b0a693ea6684860706c61074347911b0f6a29044418fa901c60e24114871d149201ec65b873c9f530d8c441911b010e021402e8fa9121224b40b1821d25fd3ea61b1888313ca26948794f738e3a427264fc3b7083a0d8c1c280db1fd6377c64f8c7d04e60dbc7d48a0514223dcc50680410a6a2c745004f738daa061a29ac77b0a69130e2618f728c57434c3155231911a094491855b385760062ad8c0591c3956be1bc8c18ab5b08bc39555ab889a4daaad4c07b181d5696090865c9023) (q (ReplayFast.packedGroup 6 0x446c20e888d0b3a02e4173802d00ea0d8c46888e111ca242c48e892f0076283c13990f31106001c11580090016083c1f983f908da058a004c0b922360b9c20e888d0b3a01d401688e5125e238448e88d112160d8c11d8c8b056a033c0b1808f036a4052003c00701160024506823b173e322cab2403b817200b488d841d111a1674173807511a2242c63980a9011a0d8c1b786d5116a07fc06e90f30076220c08c838d08c653bc617820f019e199c7ea816301163c4a054d11b083a22342ce808d017200b429a807506c62864529822b0152049c30d911721e6056e9b98882824f14d457c8aef1432446c20e888d0b3a02e417387b5005a01d41b18ae31faa19440c692ff041e03146f88b00818b0b9c0168c8b0e3a0ad4441892f0c2a184c46740a98a6a294c50c822b22361074446859d01720b9c016807506c638044708c73123a02a411788cc81532bbc3da822901522c02046c0b9005a14d403a841d06c602345868a1914e2294c88d888d04560eec5258df91bbe0b9c2ce88d111c2049c7ea408d883a02340628a0f04e6056c1818b9f141a08aa181c41d110a22342ab861b141e09cc88d859d01720b9c016807506c629a457483bb1bf2377c46888e1024f049c485891d19160c0a0add11b0f6a02e4114807b0e76056a181c23b1bf646d20adc65f018a1074046888d223602e4431878f02b64cc439283030d3230a45354303883a299c1dd8ddf024d056e30d808d22361ed420e888d10c615143c780c5141e01ec32f83570b3a02e4173802d045201d41b183d1053e09ac05e812713da29ac5368e01045e1c744708f95118d049e88d841d111a167405c82e7005a14d403a8363077637e446888e51faa43d4485892f045e0ad46fd8162818b2214046911b083a22342ce80b905ce1ed4016822900ea0d8c73d8afb00f63d6c7008ae511ca24bc0628a8b21e60d5c44183d1054e0a7c02c826b1f662c0ca6d822f1916151415a80bd1ded03161b78273030d023605c853500ea10741b1808d024e03145398229046a2c0c7f58ae5076e0e1406d8b1d15ae377c6fc815b1a16223c3498af1060650ec58443038fbe02a20adc2350462287436a802d1f4e40e47ea888f209243d2062c127011a056c442836f07c22a2c45a83d10189049e046815b0daa107444283e1111a0374093815d9bea00ea093c8b506de0ebc062811880770d8c03a80b9005a1074446911b0b3a43cc44182e711ca24bc36a83850c3e3f5411586670012281401d82b481bb02e488d82e7083a22342ce802d0a6a01d41b1892500b60ee461783851bea43d4093861f01b9023636a80b9005a14d403a841d06c6057488d888d0b3a0b9c046892500b60ee46fa879321e9023604689ed045601ec534422b8172446c173841d111a1674016807517563a9a046c0b922360b9c20e888d0b3a00b403a83630776292c6fc89451faa23840468baa82bb1d4c05c802d00ea10741b18a1d14e601ec578815d15161e043c28b0315ae08dc11790390e0e220c64a8f091d5a24b447082b50d2a2cea0aec0b900f62bc403a841d06c608d41db8b031bf2377c3bf834515ae1a4c44785970b22057428c86c11052170a0aec0b900f60d8c20e823516062bc403a83b71bf2377c1a28693111e1f14118802d143a08ac81c88c7125a0ad40ae88c30efe2b5c0268753200228cc59494ef06060a221a2ca1d005a40e47d3415b916a17dc1a286d5120a28742d780a5017200b429a8075083a446c44687b50b3a0b9c03d8af10d2a3ae40ad8b0921ea4c4411a887706ae2a2a482c5af017200b429a8075083a446c446859d05ce01ec482861b128a27b45348b850d2a43d447082351755251605c911b05ce1074446859d0ea600b403a8363077637e47ea8fbb00b63ae487994f0920b02e488d82e7083a22342ce802d00ea22141b1907b0776292c6fc8a0515b63ae47dd43458bee22d436a80b904520d1488d87b51c4e21c41ab882d0bae218c4a280a90172446c173841d111a16740168075110a0d8c83d8f670776292c02d8df91fea3f521a2c5f7116a10741b183e114e624145728feb15160d5c43d87b5111e0d1459c490581720d8c1f085f7116a08a41b78905151608d458189450d92175c57888710c223b524a2c5f7116a0e24713873d06aa14144a78082920b17dc45a888506ae0f4443d829f074e56e21c4c94f100105460a681510caa39120acc1ff002903763338fd4818b0d5c45584b92b7207dc811801900b2506200ac5f71c4e21e47148014817301d429a841d111a446c2ce8363071200ac06e8719032e02e487a80c51ae9049e88d83631106016c3cb94ee81730d8c20e8389111a065c88d8d5f05ba401c1fc81b5018202e4347942702c624244a2812708ca3372093c363083a0e24446819722360b741fc80c1200e06d405c868f02c6241ca1386990c361f1c16a80dd1926357c03a888506de0ee463a81190f02049c5358a6f20f6298c93592eb24c60062093c46302b244144fe812682b31a6450681279f1a400205cc363083a0e2488d82dd07f203040ac9007036a118c3e380dd111a065c3da8c9301b6357c442836f024e0ee463a83bb023203bc47a890502c6197c5cf80b914ce2aec88285569c7722d4ac240b98f020f8439d8739048a13f406c899d008a29ac5378a63262222d405c412786c6) (ReplayFast.packedGroup 6 0x1e0038a54818b352c44540b18bee38a437d40af8bee0062056c6390a0a3fcc1cd408f86ae023a04dc78124a9023e1ee8a5a8113101c043c16f010502163288cf502024b32030c8b31835001e0588135145a001c51a909d25ca1e4c2088a5914624a34144405f85e202d2003d09d000e04d451680b1015a02bc02f8a2509e604dc06d80e9163a28f202fc007011e28a4279805d83fe0f4432a878317b6015470f90a30236535c04181a7013600642f98e79184d001e02f8061010a021c044805d283e34245228007026a28b42388a31001229644598463011e28a41e88757174e29441ab80c50fee2fd45d68e2c818b023c514902319c5001e02f8061010a021c044805d283e023c51483d1026a28b40628a5902b2001c45a8a50818b314c144400780be0184042808701120174a0f808f145205640038a5114620d5c25984b9081e4a5c0fb888b0bfa1ed406285c0826b023c51483cd060604d484e4303a13a023c51483cd09e60fcc512808f14520f3405880ad015e04dc06d839701621d5c0478a29079a103c1818a51070210722a2c3cd237113ce51c876319c50fce8dc8a48871b0944ad541598ed20e32058c0b1148a1ad405893a68167304438040b1875e02c40598159144a0eec1e08a2d146a0fcc1c08a510eba21221c0c3f3011e28a41c08a5909e6039645a8357114a118c61d9593096607dc20793111116039428cc781181913ce45a808f14520e0452c835707e622942319593096617f42078c1310ed0fce0478a291016205452891d114721d8c0478a29102a294440591d119c50e0645a8357089a23040fe945e82b30564144ca510eba41a20acc3af026a28b41da8a35011e28a40448087010a018402e805f06ae22d4882831f08c611c4455840f146205641b1878100f6507c52087071d3e0fd433588a6826b023c514948d026a0a2452492750ea6338a09ac08f1452523409a80db147a181c1c0862909ae0fcc3c2906914a10fce02f8061010a021c044805d011e28a432a805507e6507c05880b31c42156c52885f910960e343da8a4314b10fce3c194d704a24ac439e4381811e28a43a98e210eba294209aca3d011e28a40448087010a018402e805f21e2507c1448135195d0a2651e8a390ede266209ac24d0486195402a903702a6020c086899d0bf213cc2a9851122a1023e05780b3011e52ac522408f94aa023c1e18a250eca0efc51a8ce30caa07fc845910d14a1023e0478a35119a0fcc52c8a550eca4b9420b8a310f2628b409a80af0162124c231881f149a02b414487471be627cc520408f8702289452a87651f0208a42a280db18aa29543b280b1015a0a2409a8747070228946f98a410a8a338c40f8a4d04e628b485680e9011e28f21c0ca55119a1d941c088a70d5a02bc0588493146a1ad428c8a44870302c40568a550eca23341f98a59051204d43a3825f1f0208a423188a1070228d41e98d0d075904d652a8765119a0fcc52c8f810452228c3568c89148a04d45128381146a146645a8c3d19c50e069728793081e4fec516413580be018452a8765119a0fcc52c8dd7114602c4056828904c23e0441c89e5015e26942a28135017e190c5a18749115224644c587070fb208f41c0888a87e7233c5168519015a29543b28f81045202bc1ca839b079e036c1f948cf94aa1d94139836f215a1fc446788b1146a32c497248cf84e62e3452292f7251e28c2466d08b14a11e5e0748c4c8f27109c97245c389ea18c22a2c0ad015e0f0c09b4519881e113420ed2e514690fce09b8a24871b02c40598ef4868b4b7c3f3873923b6168c5214303881e02c405992e5146a113477a8a588457229445181bd0d8a08ac5938f65148108ae7b28a0882c7124419e415da7764522093c88b17021874210841f102242fa06ec99d01b1035e3839304819f465437040c5a6224d8a05cc133035a04da054c3d7186d023e06b95a8811b0d44041408b97de020a03ac17316b9016e90688008077193c8864009807609cc03a9117001100ee02d841d007622341b792f71cfe283c06e815c80eb016c20e803b111a446c3da80b906c60f8413980090d3e06346fa869507ea4bfc1dd83b5157a083c5318abb13fa2afc32880c51be2508a004c03b22361074446859d01720b9c016807506c62344879890b1106022c236846513fa08ac004800b2369022e20e888d017253bc617820f0cce002202dc03b22361074446859d01720b9c016853500ea0d8c50e8ac708ca53bc617820f031a23944688c731322260c02d88830cce3c4c00482731f51016e173871d0f2e1f6201dc535000e287404680b9005a01d420e911b111a0b9c2ce803b00b653bc107808b04e608d487a8797017200b488d841d111a1674173807518e60d8c1b78b851106061c78993888117446c20e888d0b3a02e4173802d00ea238450e836321e62eac004888280b702e4016911b083a22342ce82e700ea0234003803b11a2251c47d812109020d8c02d90f307920e14441861f1e2100ee29a8b0d083a22141b1836f07c2061434f818d1bea2bec1fa83af116a07fc23194f4800f023405c82290a6a10741b1836f223622343da82e70b3a02a4003869f0d2a06346fa80dd07ea4bfc1d7811908c6083c1ab8e3b141a2ba403d82a716aa012c5679545018a2bd411d873d123e135c4b79196800f)))) (q (q (ReplayFast.packedGroup 6 0x2dc27a90e304d6267437850e385460bcc15245ef89fe17bc2ad41c79cf2051c36881c702a9387e1ea8e1e9b93484462f8dc91659438690292110c0e2f7c62f8d4b165a119c6e4413d827a2b6c2ff865507aa01543c281530ab6036c26b87739b7218a209ecadb1b7204342ff86550ee62bac66486490efe1ab42888559027a1bf23b9cdb9021a2bc456d89c90ee6191c35691e3157a43844578af329fe48149088b4ca1c317fc32a86fa9c431e147104dcb957a0f6455e81ff15b64c048708acd09ce36e431480db02a2043408d864700321ab42fb8dcaa1c3233455e50dfa6c617dc2fe940d003143761cb8395240e102c1818109033e007c0bf80f4a1b323b45cc8266a19b2eb480b50bf8ca24b32859cb210a0a0282857c1972b4d42b65d69412a153497c04e50a18d5a19ec73e509d80de259a7aec1d31eb940b68168566a11725a4506447fa2da11fa83dc8e513221f72838c7b7158141a65fa889c8b6f090c2db5067813a18d2829ccaf143939067208b32a0931fdca6e503795f61ab4358867915e140b649c8a1ca03f040c8f74fb38a0a3eca80dc7812aad351e6a3936ca02b043c504500784d640aa802c5fd0b59400604092cc9feb041492180829d9b23a47664feba9921d027ecc5050b592f864598be09fab16ac39b936c9f772a5c8e38aaa800b1d740028e5f902a12244514005997e1d747dd8ba7037a28644b88a1d102a397ca2a888b1112066416d858f0cc2284400285649f772054422830518ed3ed640a8491108930e605383d1115630e27c0cf810031010612883cd008246fa7d9c7f30e793ec640f89d49f53090c0544fa78b323e1a7cac2e51f0f06645184f8188fa4eb26d0c1790146430420393ad1b4211826edcddb16113dce6458b029ed305e420390c10aee265c6d080829ecf20649cd4f5f82f61a024a2c2f9048e0f3c4a247c58f8e1f145064f458cea19c458e868b11c13c4e1258f869e2353fc9088a0c9e13406c4634efda40e1eb277dc8c711d93bde6308acc871f0e441c782a69197232c4854ef5944a2832771c4e717061c9c1738cdc9dab3b8c5754eb991d22832756c0e10105049e94b84b2800f001c0934ea7800e43ca750c00721e900f6003803d2b353a5601e80072b3114e601e80070a71090601e800704813a4e0039318875300f400383a89d1f001c01e902c9d0700f400393449d03001cabd4c7f807a001c63f4b97807a001c5cb4e7b800e00f48704e3b807a001c7404dc9800e00f46e44861807a001c4304e2d800e522226fc007007a137a6fac007007a56025dfc03d000e2efa5a6c007007a2d326f8c03d000e55b24b5c03d000e25aa5b8c00716e1152e01e854a9a7f001c69f4b3f807a001c59f494d800e25324fbc007007a27da6b7c007007a3e9a5e1c03d000e2f0a6abc007007a42ba4cfc03d000e267a59ec03d000e2cf249ec007007a24f26a5c007007a5002685c007007a4de2684c03d000e437a4d0c007007a2682682c00728b5338e003803d1aad006e003801a93a700f400389d299bb001c85f4caf807a5532655c007007a4cea649c03d2a851fd600387f498f7001caaf4c73800e552a62ac03d1d412d260038b48987b001c77e45e5807a001c2f24c3b807a001c8664c31807a32aa617c007007a35ba185c007007a0c2a614c0071fb10c86003803d0641304e003913e91bf001c01e88de864b00f40038324975f00f45d74259807a001c12c4beb800e00f4a014bab800e00f4a354b85800e00f48594b5d800e00f49544b4b800e00f480f4b43807a001c8b04b3b800e00f46824b39800e4a0259ac03d24e12ca6003803d16692c9e01e80071d050ab601e800705592c7601e8f089477001c51d4a5b800e00f48714a59807a4442310c03d0c41171e00385c694ab001c8384a37800e28da528c0071f61293601e8e92949300f47894a45807a3d12520c007007a2faa51ec03d000e3d7a51cc007007a3da251ac03d000e4002519c007007a3ae2518c0071fa928b601e80071d29282e01e8a0a945300f48024011807a0042465c03d1195230e01e88c2918f00f44634a25807a2d0a50ec03d000e2c9a476c03d000e23b2474c007007a23a250cc03d000e30c2471c03d000e238a04ac03d000e0252468c00711a1239600388e480df001c03748e1800e2382508c007169528360038c729413001c51948bf807a22fa413c007007a209a502ca850a562a22500c863111127f623194de93e720047ed4743800e00f47c686bd1eca32441ef958d186225c47e387070d7a1a3c3a1851d1f22419a4f6c767188927962eb86d2895b12b444449a5a99e3bec54249998caa549a4c3c98724d925be7e38aa8928b03d41cb42eb862e0baa496d23f15c5249601e83df1b165042467c00717a6233a482ccad15cd23ee18b84b0919f44a494044bb89760bdc9d748cd83fe5672460c65321b11e4e3ba8c7a8cd7110c265418b844a4ada020c7f31b6100fe00386891b8a2234336866f05d216440c590f4807b00f4020803f141a1ad4325403f943a00f4020803f140219ac8a88a04807f00fc01e80410ec61d3443e8d1c8cd7287401f8041210e35e450844f39f46036220ec6b515310fce3a9873916290e0616482c102ea05ac2ba8082860702949f64289a94a22220acc7c915e904d63508e8e8053001c014905300a5) (ReplayFast.packedGroup 6 0x2496a458924989b02b43178740972704ac5d54a298ec633da50dc741045231424adc70717fe513c86c491d8c6a18c408085052a09243e6c586df11122234514859716711dce28291d28c3f3f24aae4001801a00044ad44c5898a1a4c34789c5142113164e48adb0d422842162c88b047f2bc41898a8115b61a8c35089c90f6a221c3e887c9047e28445758923058a131454b82510e82135c2ddd0f101b61dca262c75d0706420c1b292db04ce1d2a11fcadb0d46272435087d111c224743e48af1062608fc753823b06ca530c30f8882858b20f471d81af891a06bc24a421395b61a8c35089c911063a9c445402995e22b6c07486290776189c35186a1058a27248aa8a11121e084c67090b90c1a21fc26c84bf098a00a489144c58b762bc2109caf115b603a431386a313921a848aa88e1123a18a4109800f09c212fc262823b0b771ddc69c421381d2189c35186a1077645544708961123a28444878a0d04260e146ef82111449084e07483bb0c4e1a8c35082c50c52109c1bb88830e3e084c2dd84ec8c1b0eec0748ce124920e2c1b28a25085a2832296cadb01d22bc41dd80b90c4e18a426c86a3058a48244e48b930a5a21fc1098a1b070a10b450888e1121e24742ddc23b189a424c687452d95b61a8c1628af107762724441821106ee0d9c5128d05111502e64e48adb15e203a45c98aeb077621f4440860b0c1a341c6fc8387085a02e45778deb09c614b46b78781150114b611489c909ae138c39e88e100de1ed43ef88c712e22bb4107879b0f3e16ec7cb40b995b603a457883bb11020e1c683842d1bf21834305887d13921dd48a28deb14222384463820d0e9a1d2c29680b91c7537ae56d80e90ee52e4e27386291e961a8c29c499b9c2a4c444388fad0a7e020c2b885d88b6b183c19a842908ce2e9424a4313877e37ac3bb833b1726266c92a8ffb091a448424988871422331c6a9890f12ea16d42f48f0b06253fee1df833b24aa1ddc4cd8b931bd6490c7fd90b7198e2844443890f092a06bc0f4925712ea18842d983111e7617a292bc3bf0676495492188a2a4ab10aca1f52438eee0efc4cd833b172611a4921499b8f9e266a921c315102e23a44208a0c86270cec3bb81e924860c4c79d5243907616d444588e90852283279dc3c31e7548a60ff83cf086e11c425a88b50dd1483e7e888a3105228cc45345358a6a2cec54b520d90b61c028f7c095126947662f7953b003146e69499016a36b0f2c2fe85f71156564a8bac357253121962588865096945863ab91f322fe2e026f2c8b50f020d5c6f291ca82c30d9c0b0513fab1a3c1c474509d89ba24f27f8ca9d01d229ba77ac8c712d93bb635e870714b64c5464e91e90cda14748164ee986724b125a0c2c716813b1e0fa811b02a9307660e8a9c9d331af45ef8e1b0cde241c0b0495ba13a13b2361c6b1114e0f7c759866f036a2efa2e4c4d724ad0626060818902c1158e2108a328347068c104456192b6169c2e442af8f321e6c2b08563055e0ac4441836b07da230c45686c314393a3e0ba84068d1b13a43468cc29c3756341ef8a1c9a9f09ac1984ba5974a07a2697cbf711d2483a5d2c8e312252d7e2f48b4980de25ea58ec0bf18e509c6110827089a3134439c47afa6ee3e946378ded05c23e1a36bc92b1439136e0d0925a8947038c0758ef489333fdc3d7407580ea12643f38b330fda0414a8d86390a12008c0508f3e893348a403a40abaa3e2b3a03ac30f18a602ac21e80751692314c1879175015610f424c8075266a37f480b87b5030a353c75486d715aa2be4a738b011dda308c93d8b8109ae136c11782370c72283447080db144a2c741b38e8e80eb01d46fe4499953e22743da8ee881570c3c62980ab09322a647bd8d27152d1266629830f1fe202ac5a484a313b22b5457c8a7129ce2acc5778bc11d660eec5d28eed06c628cc93e84991601128e2518719227d128e1878e9922ea314c7f880ab1692120470d9161030e01643c386d70f6a128c44e4b4995f62c346978af081573fc48ba830f18a612045af90171bfa22740c287b501562bec586931715ad02ae5a480ab1dd22a7a5a4caa715662d2455640ab9d520d8c0558ad515f229c45808dfb1d660eec87e927b24fa23a42728a0c815702ac1dd8a6b14ca2d2640a879281572f1c5298ea901563ca45678af5108621149d185e3169102ae5e38dfb17ba23a449890eb0156058a70dcae9159a2a5c55585e7102a294c4518ba70d761ae423588e929322124498816296bf009c5d68c531c351b5e629830f1d3245d477487871fe2016436b84a31d8e06146fe44a3889e129c2518b5e9dd32a645498f7b0f253b1e32f8ea9254620547da8be310861b0c7638ee90bc623a49d18a0c8daf197c5f18ec719de1b5a7f8c30f18a63fc48da913f97c60c3c73e933300f644fa8dac30f23ee465e37b8be2a32b06e45df44999d32314c3f3913f202e1e34228849909462eb4282901923b6091414885750c7203dc3eb83aca2eb314c3a9913f0ed545866978aac8277040409d513f8fce1ce4888c5052199443643f836506ce1cac00894d2a0270ee4809413b87ba04ea1a0c34121eb239449a50f3920223b20e4c1c103920552678c4270716420c06d8cf10e5543be02a83d50bde006413690e301151bc608d8b228bdf01541ea85ef0106)) (q (ReplayFast.packedGroup 6 0x39490b88770fc62bb2448c0a1236a1fd445a904f0df607dc4488497164209ac08f83ac96432f24833489181420d5c25988ab01c233aa3fac1ff0ca2413ca8345bb95e20f0419ed48d14d1001e30d822b075e2bc4448800715d60cf41e18a8104a20e5404d840f15de37b42dd8aed09ae2c8219eca690c3636e43fa8acd1122035c0ff822b067a2aac4e48dd9243a131457788b5236a1c0458fc6ad19a51fd606b8891067a2aac30d89c91b72376490e88cd15de13165e388e90fe9001e448833d1556035c1158af1098a0f0c58f8aef236a1d5c540835701ae22d419e8aab04560dbc1d789c901ca474443b8acd0f6a263c00340e59016039258fc36f15e227243b487c91a061a8400344c591220cf4555861b01ae08ac57889c914d213145408771163e2bbc3e48bc70fea18746ec921d11d12c7e24088b51b951316534889109020cf4555861b04560dbc1398047078a36e4566894309ce330c7738fd109892246442833d1556186c06b822b06de0ebc57889c9157a0efc1e08a8114d236e458f8aeb11222bbc7108acd09ce1dbc6618ee70d4220443838ee2963f0944878900d01b618de65b8740867b186c06b822b075e2bc419e863715d609441cc80db0a8a36e456692750f0218a457784d7188e3e1457646378456035c19e83e106de0ebc57889c90c6e29a41e08abd086e11c458f8aef116a301a58fc7070eae3e443e48d03148e222c35182e5182518de090822b01ae0cf4139861b0daa0ebc57889c91b7218dc55e889115de388456684e70ede330c77386a129fe28448c4463795e208ac06b833d008e07fc21b8acd2306139ca428aee867b2bc454083c3077e29a49148abc81af08ac5788ae901ae2a041e183bf067a0e8456d8e7d2a8d0e865758abd14d22ba44e4916323222aac95b85891cfa362c7e88dfb07be28b219ecaf101ae2a041df8abd078629a4574822b067a103c95b911f0ee62b6a19ec22b15e2035c54083c314d22ba41d78885072e132c06d909b15b5035e115833d15d6094406b88850aae3334917433d95e21d5c06b88850aae22243e487d30faa2ba406b8adb15e222142ab822b075e2724446840f067a1c6c273933f193a522c697951316990cf6312862d01b647fc78e41c18206222c20793b881af18dc566822b04e62ba457889c903822bbc3ba83a114d20f0406b8abd1556028483b90650b12239449a833d15d642cc6be8aec867b179c3e490ab163e0c2419e43a184560ebc80f90d71ba62baa0e0c22b15e218dc566901b15d61dbc38381c1157a0f045348103246e08a4651872a83830704240822b20362bac31b8acd15e22ba43b783af0e0e3254139836f139204848b190d7078a2aac207894720ee222c3ea88d083830ebc1158637159a2bc480d8aeb0ede424c555843708e20e8459881c1040518de1158af11c0a29a41e08abd0a8a2bac31b8aef0eae424c555843708e2101c877cba30741424e5748af113923f7e83b8fd11b3337ec437c707193a2d3231bcaf10456381453483c1157a02842c4854515d62ba4294861b139220e431b8aab1c6a1f24681869f20ca222c470840f12c248bc1148d988c6f08ac1d780d714d2194c31b40d784560ebc57883c1157a36b461b8aeb0452035a115caf1152e0ed41dc83bb150229a4115886f157a2a5c7ef865302761bc48498aef21d61e0c2958aeaa1d7194c09d86f121dd424e329878523b11bc60f986f09fbf2ba456680091cfa2fa47598d8d07be4652437caf1077629a41dc8a81076a2af40048aab08e24414577875d10de2b3428d8c05a24a20545f188a5188a1d3c363871306224362437caf1076a2af41dc8a81077629a41158009155611c48828aef0eba194402e886f15d61f241bec72906fa222a334c6ad1146229c2319105205d08ae56d8fdf15e20ed455e83b915020eec534909315de272400490ff22aa45141bf8aab142211c43ae866911161f245758be3102a08ac02e928b180919a6578875d081e221c334832d21d5424e8828471209b0024555431f86ae0c7a7efcadb110a155c1bfc88d06fe32b26efd3b3281126867f38f8691ff2bc43ae89c9102a222442185951f0d22fe0ca8c1290df1c1c391cba915d51c7656d80e3102a22fc3a58c9d041a436238bc3e10a5b0304296418f92620cfa060caf1076a2aac1b18411070a120408e86c7091a123c66a818f14b203047ef452d9da22aaa255c4a509560e7211ec88b05ce272450689690c0e08f429687bf0e461c7431488830422030c4378a24847b0b9c472891f1d4208f41088717193514b64e4888b05ce1c944728ea1123e08f4264c2112099084e56d86a30452084c7218a69005218a46ef8aef09ae26842968aeb11162b343da877f0e79084e0908adb0d461a844e4888b22460b9c31484c506f6038c47f8213193635bc26490931f8d448e35186a10c36188c1c2836506ce222c17384c5141a23fc51284bf2022424e32481bb02290de688b89c90c0e330cabe8cad11c20de444184c30e26231a848c75715d522464488607026a2724a7f8a0d2a5e48146ec88e891231a8c89488909b073e3c6c1505b837a33227fdc6291dce03b27e4cbdf2afa3ae27a5c3dd01e605326f5cae718be2aea69cc6ad20b639f2687c7b10f5a45b42e88a5683a307448484ce18c6218d427f80fb01053146a458f59177d) (q (ReplayFast.packedGroup 6 0x21a109c9c90f9e283449b88fd1422001c06b8a970daa221c518861b0b8a0f7c35686070052084c534838327b6309c1b28a25022a3adc56645c5890228742378bec8b1f0b1c16081ab003215c493280872185161624086d51116222440a83a195e2272445188a50b0a28441d089750126124442345858d4223fa1d0c1bd141a284447489330c424a24955816286971e6c3ce87150b1e16e4845856483d72bb43dc80b301ae37b4ab5840f080a0aa494f418b81ae062c57989c90a6a07ac55542f38b5236f205cc0b9005107ae57885db102a1d7442187b50f722bb43d587ad0b8a16841608585252e020c00c816b1811062e45985db107202cc06b8a9703162a04ac3843d18ae1e5457582f30eda12dc57681fd2566020a0c5c18b0166035c1e8808d0bf201640f583d1011a02041a5826d18ae3d0414e408d91662eb44f784b303fa02320f5caf11166176c41c80b30be217e42d485a100322b340fb87750f5612e497a8f24831702cc57883d303fe27bc2fc85a90b422b343d58c4715d904960ff86690e0102ce06b8a9701662bcc0928d2315de17dc2bd904c824b02cc0c58aef15e6035c4e485350249062e0598af30316035c9b187b503d502ce1d080b3223921b603f889f166638cc57640b39166118c24b80b287430e8445547958b52227a2bdc4731d39127e62b8aea874322cc2f88bad1131062e0c583a11a462bba1d0c31b01ae2a5c2fb886d10ce00647ff8475209a2bca179caeb065a2bc45778e3510961ed43e4889f15e507ae238956a8387315c579418ba672127424f8700824b11c455540e58e122bc45758c9513922bb44318a0119160e848f640d781ae2bbc45a82f3236a04941ab80e526c61e543d7918308c607f45c78e1515d9049617980070af6035c57791b50daa2a0409981c315b629a402b8b4f15d636e48f48dd921fe301c566877f0316049431484d70aaa3eac9e08aec824b036c09291cd22a24adc28894d70a0226620c5c481179223a448681eb026e036c0c591cc980f013428d8be793a62f26415903b11492d3e1798133038629a45408897262a2b6c4e48db923d243fc7e4457b95e215ec06b8aef15e2026c8484b1f8eca2bc23d7c35707ae12ca072c3d701c91e5620792b7111617f43da93628dbb1f4c508457b8eca2a02250cb8f15d90e866348f9481af0bcc57886d5139214ac5d388150eba2bac45181bd07422aac36284c515b6035c2a290b3159a1ebc57643a185e610dc6d691cd245204cc1a0c10918110c1675f8aee85e72f84579422b910a27245748557121d070e0998db902662b6c179822b05e6070c0998adb079622144e4855703fe48a45558dd9243a131457788b5236a46b499c84b485e704cc56d81c3159a272421b919915562ba46ec921d098a2bbc8da8b1f2359070e0998db9038633340998adb038608ae31380db2399070e0998adb110a27242ab9229119a2aac5778dd9243a1312099c3cb090239bc06b813314d20e8466b8d470ca60d02099c0d715d20f2c7378a8103862b34115822905e64adc6a38083239a2bac90382fb048e036c099809c85e72bc400380d715d22a040e18acd0ef601341158229050e0bcc4bf8481060a0d0628294b2860b1624182822913922bac5c082e30f920d02179d5971f5d08ae0268af10ef6001c1e589c9072a30dc1cc936d081e2aac06d85891116223409b87b50dba1b6475e84d7114e228c7558c2f0e822baa0e1c0d70796070c1ca936d081e13fc44587b515d20f2c61b8aab20ee4db42c489c91cfa1d049078aea8387070c8e692b709fe18e20e1c22915e2035c5748a810722070c9bf824b0b122bac3ca8aed1c622ba44e48daf155641dc73e920e83870e4409080d7079639bc04e81c31a8e094c112822b1156044496492bf0146497c1d6422b8a422f9a0e1c4f50452035c578812115022bac12b879505e62bb408885211b7504461e588ab0962080c0e180a304e20eb206bc3cb1cde2a0406b90d7239a0e5453480db045204449bf8d47013a3cfc5759207045604cc2e18acc82672bc43b883cb000e013469b879504be04cc576422b95e21dc41e580070c9e1e545668aed009a34dc12f8133826604341d688ab0af61ec2088c22914d21b54240800715e227242c4822b0c9e0444566804d12fe04ccacb813705c206b40f588d1122508ae1e58e6f15e22c84111824b15d61dc490b8aed01023ab4250863081af0f2c540840f256e10dc2c48aab01ae29a411580db022218c427f8acd0b12044436a861b000e2724026813703ae413c5779065111a064c51841118daa186c24080070c9e2b3402681370266044444681930d4a2d3c0f5422b94d2162436a861b0796001c57889c9073208a431a864f159a01344bf888b111a0b8c8578a3081af4adc0ff81030ca233f431984ff1c89001e578822b01ae001c56d8bc915020f0c19e4bc9980e08ac06b800715b616ec55e83af291a02845908fa9048609ac1ca8bc9216639b43ff834b25592f265e49350980f2f24577822b01ae001c56d85bb157a1b541d78af11392193c56687750142162460388891116103c7c382e5072a09445c08aea980f2f24577822b01ae001c56d85bb157a1f243dc8aeb21662bb25e4c22b01ae001c56d85bb157a0ebc57888b50fea29a41e18a81236a0d5c80d80a115d622443278acd0ede) (ReplayFast.packedGroup 6 0x1f7c072409f95e21ab404f8029157a308c90283df06f21d947688aab1e5a4ce46488aed1cea23a41098007139245647888adb0c9e0e0454b823519e10e062e1906686f328644c28095126a0de454b821302262a043c2809f000e00a455e8af110721ab44e483cd1c4229a47688aab00822baca7f833f216a2d321bcc2130226027c0038029157a2bc441c86d51392109c8708adb0c9e1c8c1bbc88d22b253fc352833f24a9084e04f800715e200a455e86ad13922b3490283df208a084c54b84271dee1d8c28d8c2310fa18543a68a09063b467486c42138d5a00a455e92052672074e5668af1208a272477b8d8d0ec6146c611887d0c2a04343a6825f14120eb41e68a80813f2bcc0148abd02261ab4768809e838716ec54b411399ca2bba072c8730dde21d206bd3ed09b6103204fd28d155502360148abd15e20ebc00383bf076a0f045798a81152e29a42218395045209447e6809e80c314b454b402980c23cb40144089a7461d743b687b7190a1e6442287551192044c7cb402981ae02340e98af315de03943e48aeb06ee348c0e180290f9e02241099297011a2bbc030880b174e228c446808d15de2bc406b8a97037a1d740ff8061101627241e986e914760174188928b0e9d084e04481c303a62bcc0728029011a2bbc3e48aeb0fa2084c56d80d7152e22347b183788427020403f90be8113070c0e98af301ca00a406b808d15de1f2457587b915da0ddc3e787d10daa2724044861b0ca228c47d08185200202e69f193f88113070c0e98af301ca00a40ff80d700c20234577880b06ee348c1f087d115b61a8c45288a3037a02e4044929709620c7410985cb106902e60e98af301ca070c1e9802881132b6c35180611016229445181bd00c2023457787d101ae1ee4576837707c2084c2e585a1296900a657880d7152e023457780070f922bac1bb87cf0fa21b544e48a690112103c94b888d01722b6c5258881005102e630d850514621d04114807681132bc406b8a97011a2bbc3dc8aed0f922bac1bb8d230f9e1f444e48a6901122b6c72180290172445c3058d0700de221c4b384ed0c59022606b8daf07420e0427e93f9058202221d0c50507034b5c31c4377a09a2a5a0e9c97703871ed40728af3011a2bbc57880611016035c54b8481038607f4599828315da2bac71a876d197e38cc51f8845091206f418391ef02c5070e3da80e515e622cc0468aef15e2018440587010bb6070c42140e5811a2bbc030880b01ae2a5c24086d511124554445842f074102360308af101ae2a5c36a89c9116a02343da884f03a62bcc1c084190e02253c0728e1510022bb457589cb11161ca48ac8a3f24f63e1c1bb910888331ab4673806083a7213c42888b50fee2fd45d681fd096e1c0419481d30bae00621c0ccfb011903960468af103fa2004848408d81ca023456685ff116a52546298af320462a0403083810076463c0fb89e4870329a406b8a971c862bc456d80d7152e0ee4030880b139236e46eb8cad07261a84351810f1ade1832072c08d159a408c58f8a80811b02340724125916a36a485640e595d601844058e72811b2bc43b1808c81670d5c28c408d811a2bb4030880b19ed023645a80611016035c54b8b9526222bcc0fb88a30d5a00249068aaa80c3035c54b80b300c22bbc0468af3024a039420c8aed0fbe00241c08aaa893f17fc3bf8870883302cc0308aef024a03946f28a81011a2bcc06b8a9709022bc4004834b8eca4c1c3878c9d171e32440de8bbe83172294186834a81cb023457986d515d6062c20c8acd093e0394576449f81ae2a5c0468af301662bac0048aab024a127c1c0c4051b5e0e043d5449f81ae2a5c059806115de0234579818b08322b340928fd7116a1b544e487b51c2a222c44481fd096e0d5c540823522b63d4c7c34419831604940308aef011a2bcc00380b301ae2a5c36a89c923a22a0411a80090bba2aac576915b1fae10643da90a70e523cdc444887f0e3e3e1a20ccdaf080a30240f5c0870f55062e0308aef15e21dbc3b88acd23a22a02092c08d15e6018457780d7152e04942fe92972099049620781250f6a02347514125881e0184577808d15e6001c45a80d7152e1b544e4887110ee1d4c1ab84a5150222340048aab0e024a5c44586ad0b12049457582351fae43b41c58e0f0e56188c5184125914e1d4c4e4877f159a3bdc6c690451846146c43e8615037228243a6408d893e02340308aef116a02cc57880d7152e227c3da87e117ea2bb40fe8709096e0d5c87d8a80811b018457788b515e2035c54b840f087a2eb455585fd0fee21dc1ab8f39150101860f58af300c202340f58af31166062c06b8a9715e20ee41dd8a81024a29a2046c53515da07ac57980d7152e02345408c570eda2baa046c3d10119070e62b8e34811b035c54b8aab06c614d457681eb15e622cc41c80b315e22724046858925ea070c57585851d76228c2078419083616cc519886c838707ac0e1458595da2bc457587090f6e32141c28b3709ae0c2c90a8ada8a6b07ac1878af283d7035c54b89c903d614d4555858f22aa16122c7c007030a10bc446888b222e065c3da87c915b60e2c57582290e8247147e7458583d6062c05980d7139214d45558e750b0a1ed43d587ad0b1e084c446840f0703101c043c2c705820e0400c857124ca))))) (q (q (q (ReplayFast.packedGroup 6 0x2bb4036802900c22af44e48dd9240a37c4214906a827b00a4577827515d61f7c3c7806d000e018430d8abd0daa2bc44e49211047a312454b842718be2cb43508ea105ce0a4c3b18acd027a390c1c54293965a0b8c213906d1fba06bc64e8dc8847b2bbc0368029157a0184908827515d61f7c0038af10daa272454087651fba181c870957d1bb248147e485b508520cd49058c07047a2b34145877f025a32dc39c427580da00a45788061157a272490894ff1bb248145a64213852618a2036c06d15e5076631180371851070e312872b046e30a2036caef005201b4946811c818332b401b86290b32138450688c706ce3642036c02915de2af44538305152e4a34060406195b601b403040b997ae46f2036c029157a2bc41da81c280c302e440a88a3114a02e440a81d915e20184566877520c200a455e8467107209cc3c68adb00da2bac4e490b7198e178c31087b512be27b428d8dd710fa21fc46184f10e76347405f8eff045229a41c3948d152d076605c8029157a2e9c2348af100522af4a978061159a1dd406bc815224a146c622874f0e26436205ccaef00da2bac0148abd15e2035c540901b152e1c5c555928d15e6018456686d5139202e49028b4b08ce1d8c0d8cf8d0227146c078c8e9234a2eaa05cc029157a2bbc0368aeb01ae2a0480d8a9715e21c5c555928d15e6109c0308acd0daa272462f888b01721674233846901e2341451886a511d2488c173898117ee0e2c4b0812d0ec6380a078c42700d2077c03b8df91aaa0d94499891b0475035e5778029157a01845668adb01ae2a5ca468a6903622bcc078842b022622320d8c029251a0fa408e84a08227077c0cb8c4a81e32bc40308acd0ef62bbc06b8a9700da00a455e8adb0daa2724078888d1112103c21484cb14d2013408988e100de25844bd90571c05044e3bd8597210903c65788061159a1dec0148abd15b61b544e480f11116103c2148f8709963a4c2cc8ebd14d103c6443859d017228c4352846924460cd417380f081af2bc40308acd00522af436a89c90e2e2aac9468af318be2cb45a5859d08ce11a406b8a310d4a08c4911833501e326144bf891703d1035e2138af10ef6272492a819729860e2c80e887f06ce09d45e1874c80db035c0148abd15e2001c0308acd0ede53fc0368aab0daa272438391592b1e4cfc29580f1081e223405c8a3108d2065c50e88e9127624c41bb8ccb152e10fc56d8af10daa00a455e80d70a56001c0308acd0ede4cfc383958f139203c4207888d017211a44748931143a24ec1bb94ff22b228c40c2888508c252346038a6881e3035c2958aef15e2001c0308acd0ede4cfc383958f22b200a455e94ff00da2aac38c811315b61b544e480f1111a222c05c8a310f6a118c234818524aa36bc2038405143a23a419682c1010e24ec498808306ee17f413985ad0f1613e443a8175262103c62958af1000e1dbc99f87072b1e4564a7f8adb139210ac2138b4d11c2239454b84691e1623e449a84cb092629a419f804d01e1035e579806d15562bc40308acd0ede4a345778707102a3112036c061159a2bc43b78029157a2b6c36a89c90e2e2a5c2dd80d700da103c20b841315e607640d88919141a13941098aef1a7e178c393872f2b123daa109cca507d21ed472c8aec83b300a49028abc836300a455e846517da34944748b43178e2bb41f48aee80db11943b78bed1da23494247848d0362296418488e9127224ec486893103d207640368a0d22fe47cc16b92a10e5101b6184806d09ca0cfc6428f2f107e20f488c86a70b3e144c2b541d98ede2fb419d8c0681af00a455e8717152e2b6c2dd8465082a123c0ef833c817302e48f9888a81734bc41678a3080c32b6c0148abd0daa2bc405c8aef0eba07645758707060e018406b837915e22bac57687b70eba397c4068aab183e227454b8d95081e0ed42c288a326123ed41b286c721b1035e1098af280c32bac57784190c9e2bbc575830700c20e8444e83791556307c94984470592470427f8b511a1e1744319822725b220d491e825d01ae319a1bcc02923fa2af2030c029157a020403e852b15e637f4521844500c10c1e5758aef060e0de43f7841886f30c1c5758aef06f210662958af286f300a455e864f0fda2ccc1d083790c690e862e18ce086f320cc0d38105228e0182183caef0c9e364c756802905fa0bc4183811d174d0c1e691840483b3421c56d40b995b6193c391809f15b655a4579800715e200a441c864f0a522af436a89c90eae1c1c10980b9111622343ea87d314624bc40c99255060e3274234811d08ca23b404a8961126a35540ec823504ea2a5c90c938b07010766678872b09d6003400788e7098502e636a8029013e2b6cab48af315e21d5c38382130a522af44e4840f082e10ac214842715562a5c4d088890f6a1f4c506806f12ce02e439584eb001a003c47884c28173132c5348af1013e55a45798029000e1d5c383864f157a2724114922f07362a0402b8105017255c4288874d289e327413a899f08d2076205cc4f509fe02e2109c71913922bb450091ed19163f9c7ca411395d600a455e86d529fe2bc457589c915da17045008c8b1f4e3962072c9c90c0e48447e4409f8426044c0148abd26ba4ce479686ad1da248146488c2315560f7c576837904e633b404f8aeb0efe) (ReplayFast.packedGroup 6 0x122c4838a1105ae400a209c3cf1fe64fd49df4379811a2af40038eaf15d10dde232913b1da10cf63bb828a86274c4c50e430790fa441a182c8e11a1223e47fd42cf83ba047424740ed8242001c56d808d157a27246548429085622243e988e111f203b43128e2f0c5903b6090800715d2023455e88890852272421587d311c223e4506888509c20b3c00580ed21350b3e44487d31492440c59e8626858b2274207921484eb0b9c6c88a0d20f61c1c1178a49110509061b388c6847f2214003808d157a155c62f422b84061ae450e4203904e228a0b2caed0e1e001c57486b915da207c4528e770f4222a45e88311098e159449c85c6813f021c872408d811a2bcc0038e7d17c6314c577408d813e2a5c826800715e2027c54b8ae9139205947008eb3011a2bac9b08fd7169a284435d8f0b12ea229c0dc91de83870c445df41338f563fdc43a408d800e0594577813315b6070c5668ae91d660f84240808d1cfa32246c681d9862a46520e1c0070efe140c7d58aed1cfa32420c8c3df18a104ce0e1800715d2027c54b86990266186c4e4888d085a36e40c841c3800e2ba434c8d188323220c31387130e22128a099d5af1119033e174894b12e6262c218806b032a064406787d881cb10dc1cd839707ae095a067c62d09ce033a04fc3cb013e2bcc1b78481000e2ba44e48e7d011a3e341158be3121e0f7c231813315de1a7404d8aeb185e2aac5df843701ca06ac1018c32813f04f4576809f15de05960039576817f02fc461413d800e32d457440e5886e221400383d922c60e5c56d855719a103463e3884c813f1134621408d800e3c3a036cfd1169901861da8069084a3644075838b11020d941b386290c4e139c26c8193144a125448c833b047500f640a887f06ca0d9ca978bc30e9100a61da956309ce14e484686290c4a038c1208c28800f04f454b800715e600a4575808d0b123fcc01e80e500d900a609e8a97000e2bcc04685891fe62bc40308029157a01b43b487cb09d2330c2ca8d530e5e41bc540408d827a2a5c0038af315e200a455e81c315d6023406883bf07822a04534809f0e122bb43f68ff31f99027e5788061000e2bcc09e8a9700522af40368839038638d406883bf15020f04534808d0f6a2bac04f872918d208a4566922f2562195444985a90df5034604687b515e201840148abd00da20e40e18e3515d6001c09e8a97007a1b544e4912b02ca2a040ec80d10e5208a48bf8c29191e32b2068caf100c200a455e806d1072070c71a8607011a1ed46c1803d22562bac36a89c910fe1c34385952f240a238c4768a1d1876242c48988c7195e0344249416595e201840148abd00da20e40e18e350c0e02343da8d83007a44ac57586d513920cec6638d53092608fc43f870d0e16207490288e311da28744858913118e32bc068c1e901be043c0b280d0847f1ca4634917f16bd076609e83cd152d023604681d8847b0dac46341d980522af4030806d007a44ac0038af3027a2a5c4e48c1f155644bc5e3920520a502360148abd00da20e404691fd1555070e0038af3027a2a5c57880610c0e00a455e81c3077e0f045408a6921e2094406d80ff050618da0e1c00715e600f40308029157a01b44e4912f1c6644ac57692051876293c246413d800e2bcc01e8af100c2181c0148abd00da27241da912b03860764575813d0ff62274207912f091e123461d86c7035a191a0ecc1c300522af457883b500c200f4036912b000e181c36a89c92ac630a47dc8e7a83872bc4030806d0b1204f457587cb09d249ea09ec029157a01b438b8aab000e2bcc949803d01cb38cc80b8aec800f01b401e800700522af40309121240a54bc072411d8372416a01ec03d00da04f441c8029117100f611e8a97005204f408e8abd08d2119c442806115e201b40e186070daa27240ec840f1126111494984470b1209d4575823f2ac60a14614803c84eb01b413a87190b122a5c5788029157a01b441c809f102a375c16282730676418485b84950bb6075c37e82cf0a5233dc3c68d7115d90b3e0308029157a2724566865514d231e493b8c54858b01b454080d7159a1404149c7830e7109d657887530eea04e456641d980522af4234846703b108fe11e8a9700522af4234846700c22bc403681c30c0e20e44e48aeb1c6a558c6c18275143a44a42418a11225a212a11ec029023a2af423484670886076644e87b500c22bc40148abd00da181c36a875d102a360c42188e9192644b44b981850bd20a0c76a41c3805201b441c81c2827b00a40368839027a070e046811c827b08f411f813d15e601845788029157a01b430388390daa27242338469023a4a3c221929315d638d454b85892ac609d487682850386076401eccad1ec600f465542859dce03ac3928d5684eb2bc40308029157a01b4ab186070c3627246c190a711d223b411782350e3a030211fc40f047b04f444c8af2827b01845788029157a01b430d89c9027a103c2158429082e109c2418aab152e08f4189823f0d422a0413a881704b109d6578806d107221148fd8e34847b01840368463198631bc6568aed01b636bc2038405010e222426b806d13921ed43e487cf15d6284447089610e721d043d58753265608a44058a81050a212414583110c4214c48fa413d911a01b40308029157a186c162406d827a)) (q (ReplayFast.packedGroup 6 0x71e1da83bb14c6046c4ab8abf0356028c73f83af03da2ae40e386531576181c0e48ac10e0e2ca40038e9f154a32d436b8ac283db1d8c28d907f1f8220a441590f28393186c0e441cf84d60eb20e4c781157e32d456192df1f5609140e48e1909f614042d1880b24a23d7c35341c98f024b7c1228fab0fe2046c5bc81ed03924ca492841c989ee03cc6ea41c78f0a54ec02a8673157e071c4ab86ab0bb617d4372801903ae046c0e781c903a91aae02a87850b82156405285111a1a3f2a339c7852a76015476385ff1c4a22bc371801882e339fc3c2953b00aa0ebc0b886730d563b1c2ff8e25115e3fe4371c5d30df51aae1d78e7f02e219cc02a878515321ad40e384af0d562a6c65a8a9d0fc21b8c54a86e70b82156c052882d09ea3f2c7f4899c8dcf17ec99446e38c362ca47e380070a222e1c5b546ab8d563b72339c655083a3b743298a950caa2a6420e8e7f0f0a54ec33986ab15362ca40038cc9021a1b5e3f094c7003211f40bc8f690d011aae3f08225265119ce32a84af883a3c320b8ca910cd205c432a8653095e2a620b8ca9102e22a3c35584650b9726bc00344af99e62a520b8c4af152239fc02a8785075e05c454c81c70d6a32245f4880b090e1b842e59525000d05c62578e7f0f0a54ec02a83af1d8e17fc71281711ff253ec29085d30ce6118c4d792b5000d1aae73f87852a7601541d78f0d0d5a10747638e252b423fe2339c3af1cea26740a980f722ad05c64058a91095e22944518d251eca118c3568a8f000e4df47fc93110afa3e2c0b891c116b512be257918d0d4d12be54e86690ce612ba353cf65000d19ee6948a92895f2a7c25780048ce72a7454886690782297c73f83af231a19cc33d8a29152519ee03d80551c4a17fc32a8b250ab61b242e685d509ae53ec33d86fd033a020c280886324f62a6a339ccb5153119a65518b11076a2b22323c75d0e9518de04180f927aa3c1412b460d9af22aba305cafb16222b9434c89dd267a3bc45e68ab50c16001c88f84290c1a16245068f8d0c33489c1ef88e88c1b12049918cdb2a45182e34c8bcd156a229c2318f6510164e54303874316061f7c44681eb17e517ae0178cc3138917763368673036e3dda2e5caa30d122a622e1c9bb0b85171626b8b9a8a1318e470285088b8734c457e45c18f0a54e22ddc78500aa195459245b58bee1bec4a7899a8b43272c3cd8a8715fe43ec54e459f96223dcc58445958bf215520f5c1eb0f59163e9a686448b0b0b1c23d87a88a9f2bf4475854e807300e456a456ba97e2b02176cf450d0e19c2111c22305d9155e36b82b28a732aec3428abe8663175c2e586fc84bb09741984535a72a38aa298c5d9003114b605280a31f011466706808289e33c1c70d41dd83ba11a424744e5805600b41c54419805a08bc69e86170c32230c3588bc1114620a470d8a3515490de63c08738847f1ec43d685d127d9087e1da9114827b30f43ed917b03c6264423484671f360252056c8132735027e11a90fb20260e0c0ca8d3e811b18e405685050e6e290a043ca1123cd001e0468abd013e2a5c0438af318be2bc40468abd013e2a5c1da808715e604f4576821f15d6001c57489c90d3e1a745a594ff244e119c5068beb184623a2115c427076a317c445869f0d3a1f1c5a58a11244e119c115421f800e2ba4644809f152e021c579823f000e023445d880b205e05963ef87ad1a521eac7fb92fc810f2bc40468abd013e2a5c1da8379000e2ba49138eb31fba287449580870e0e05943c7841909ca0d94117821f24fa0ada272caf1011a2af404f8a97083227240038ae9244e3f7404387071af2128651b8367131910660b2878f15e2021c3ab800715d2023455e809f152e489c7ee8eb311da240444289c90832228c5f187470942436426dca5b1f8112863ab8707076a0d9401a822f093649f4821872b0917166c61e44618eae1c1c1da927d22c208dc1b388a10e56230c25f8c0282cb2bc40438757000e2ba40468abd013e2a5c9138fdd1d662874495837915da324451f8c77217a059221ac267042a003c6404087800e2bac73e809f06f22aac45388a319222f8c231880b15da2bbc9ca87e10f5a439404384072526168c039ce190f0201ca0e9c0e9022903b62f586df2a121aaa04fc08d157a001c57480ed14d2079457883c11392489c0e98467013e2bcc5fc920b05c323a417084319b1640cc506409f83a6118c1b7837915563eec5ec84191146202c648881515da2bbc9ca809e8833001c73e41d3800e2ba40468abd244e03b45348379114e22945f6841903a62bca20cc08d157a001c57481e515e20f044e4915d0852124c18482e197d6488437141d3811a2af40038ae903ca2bc41e0836f110a124c24783091bea0b84498894b12e610d4035819503321b9c41f91530bd503b61bc8aab079e03b49d8877308622bcc0468abd000e2ba46798ada81db074c1e78379155603b422184cb21b903b60e98a8115e2001c5748aeb0ee20f3c1bc8aab06de2bcc07681030d6a485c5e5939515d9074e1b7800715d2023455e841904a22bac218922701da381435a88a708c6074a076caf3000e03b2218c007011a0f3c1bc8aab0886226495d88bc88330f3c91b8419072903b62ab80ed111910661bc8aab000e103c2218af30aae2232100cff327ea080216bc46514b2) (q (ReplayFast.packedGroup 6 0x2bae27e873895d3291c33e4adb98be2b1a566c259171d2af60bd800695571dcc2094a978d62243a540c107037d29a65ba8ad6949f17eca324a4b8d5a162a523d031147718e47708634942b15740e34a0b8816330411149ffa44e2fb450e49f58146088c18149ef904a1ae445149e58886471c5ec8109072e0e6c1e69206939f287449c870916d2320400784c711522fc43ad90d893932d0c45248b1916237724d1c69b274926860e39445000d267e7988d67288e19f24cdcac7113a18e431a8543156a11944cd45439e62168c82e939d0cfa290c2a181a11ad1266e81b88a6933332d458449958ca62fba4c6d3ad1caa19f24c5c51d1f8d262608385b693032b148388ac28ef742c4544877b15a925de5848b0d0f6e2c0a4bac02515c5257e58487b91619208e387919b104520863878821173925362148a108b971ce43a087831425045e08b801883770dbc1dd85cb001229d203dc8450b2e2122008c0991cfe2a441dd8a6300220ebc0dd8ab90f0a015412d86550bfe2c942ea85211cc253ec531825b0b9a17542ff865500aa1e142ad894d15763f14303808300f614043ab8ac0929b19547e285ee80f7298c32a807b11521924561810d164607ec73241bb81322a441dd8a630022422473f807b0375211e328884683771d8c41c86d5037621f464e944f01e2252e3638e4c83771d8c6308d1d0a2e06ec67480f080171d34a2790d9001631ca03dc51104b63d1a008c0111572146c548908900222ae4562875d1809004654883bb14c639fc04c83af002201ec32a80551d8e00644a684d712be252c2818abb22a227d4314495f958a1d7443e888121a2140c5608f51180525362f9855b0f06252e5608d3b1589004604c8a910776298c32a8ac5002240a431880110a062b0426b8ac50e0e1d74548872b06e6220a008ce7f01322a441dd8a630a22147432a8055158a1d7455d860700221c1c3a2871315821e0c6c3855909ae176c3128629108652642ce84a280232b148688e7f01322a441dd8a630a222aec303851d0caa0ebc02a8ec70a5226f41b3836306ca0dcc1ba8011154a189c314896709ae16642768553148e076c2fc85f30cd22b0c94980190bcb0b1c9f6403d8ebe00f21a1c6b50bc9058e0b18342919301a4464400386ca000a2eec8810bb924de34f8ef08dd31ad4aa346d388e21ba2366c609226907ae7f481ea800b1ee4002465f8cbe1b4a010c65f0041007e32f801e82ff197c0bf45818cbe16022c3c65f0b0d060632f81808d03197c36640078d02001a33ec67d000d2466a12800682f705ec00348ff9f46001a2bcc579000d19de33b800682db05b4003417382e6001a0bcc179000d15ce2b980068d971b2c00346c98d92001a2bec57d000d15be2b780068aff15fc00345778aee001a47cc839162923c60158e9491d71a3c9a745e5902a1792464c06516e1000e001894c91232214915486d8c964e0a26fd10b09bd1ba61e986e88c1b22149f745638c1a2ad2031c41f0ac50186031806090a30f5c44845ef8ca617ba23fc32908fd213e1e89142909b0ed4ab14847915e36da41fd55b162120f6aa08b0c90334cdc5884817a9d22c42409cd1b1605022e327808a901b1e045bc47a98ef63cea3cac3c31895128e01584a280831dfc020476d8ef63af22a8c9990aa11d463a88e828e8f20548054743879e388239bc02f1a111c8e0168cdc8e3f19546df471d805e3152100c3cf040104ee329813a8e2f00b475347158146452a373c3cd1bd11b8e2d189888daf1e0c85146ab8c9e55ca353c7852a750d1e239834681fb1d4c07e46838fd648e233cc5292a1519ce4ca8ae48c97551457d4605aa9e2bea2e5cc2b156913ce9578b0887574724588431b98422772122c9ff13b9081658b8ae482e32c64550411982322a2a03dce7f15220eec531809904da195402a83af00f60eb4086915115762ea44d1863525d2040427a808b28fa267203dc46306360a9403d85ca813308140b883b501322ae43b19081105208140b883b501322ae43b183bb0a363634630887d0c2a513cac58c72840b05c41da8956838f19e400341ad957e1d8c4ab8d8d2102337c6168819102e06b4505409982e20ed473f895701321e14a5c4099848a0eac0b883b512ae52e404c81711cfe17d41da83bb14c601544ab83af014a3f2c3298abb0c0e3f1c288855509ae330c314853901b60dd4003814d110608140ce870f261e2b0a04cc2451cfe09b404c8171076a255ca5c8e7f048a09ac0b883b512ae2afc0e38669001213cc23e8aa489e719a40048aa51b42001c9708611111a2854337424582e20ed473f83bb14c60ebc302953b0c960eb41228019038e11f43348009154909161d78e7f02e20ed41dd8a630c96181402a90e30546255c05285f51f96194c33982451576181c32285110aaa135c27b8501198618a4041853901b613cc003467382e20ed41dd8a63075e39fc3258055014a3f2c3298abb0c0a17d41518229157e2b043ab870716521cac00384d72b461552325c6052a76043408d8d410bea255c66486ab0ca62aea302c05521c60a944ab92cf1bde029c633810d1992192c55d85110ca618120b8ca910782297c20e867302e22a4a339c67315320ebc20e8d8d021a273a339c41d04be19cc549876329a919ce54883c114be10740b8c17117c62a7a0e4c683000d) (ReplayFast.packedGroup 6 0x307c44c8cdd0106169427c92e7038d346e081865d296641744d0800707c602d460f499b875e0e5c31a863908863fcc82e85ab000e071c44a81cd0dd622f49ec87ab1335034ea468e05117a52cc44a85ab01a534669ab8e729a1b07fc328904e9a1311c40ff95850ca23c0c82783551066430a683c1bd2435341667f9031000e19f42d192e699ff18d431c86eb0b46071a09ecad31586275457b88bd107204f267eccff0e8133ee5388c8514dd33c656089810e4d200e40180830c6a069c44e4ce98d7a22b2672cdfd202e3e72670c89511320bf40e3867d16ca410266fc023014e28ac16648259d0e2bf23cfd4d10cb61c123cdc79f0f3620942b2429f853a0a7c3c2805899bb4a9c04e4cd7a3b626841ce4ccd8aee1ec2665c1eb1661331645a930d172a15ea657c57f0f5532ae2bb94b486a31a5c828862c85ff0d4421c82c105fd32a60ff8c0d0af6329421c8ef2994b07fc6518577252e03cc0414ca39c9e325600c86cb038d323e7008a109907320c3d540cf8842033a645c7ab2946320e2bb808298df2bac6b6887a98cf05e498881ea8dbf228c66286de98ab1c9c397870d05ca1c8a625c68f1729310e77a8f9681e705cc8a381a901e615fc0034c338d8e1312432c80103f210ec4324c31834219f20b6c16d0cf930be02a87830be61954616ce790df930ae2be81c6984305cc33e4c0d8afa302e36481c6979310e421d92cc972f1aec35c88a11092526424891ef02c52d3e358868912492d1e2bb81c69497114409c4a2782e6001a3b0c7610eba2a2a33fc36f0902134433f9087030e50b4a0d88a51c564d2c0de870f0eba2d1c64e81c292ef0dbc1dc811889a3140c3c18b1b210e1342458ca9f083a2f8a39fc3bb14e22f94535467fa10e3b92268cd391c550d8628e8a24825f3b94268897712be2c445848b0d0cfe0d844f88ab518ae04bc56343618f6a3b94268897712be2c445848b0d0cfe315c5638831116222740978ab52526307c222826f24822b5a137c5010bf216b42b985cb081a05e40bd80190e7e09bc1b0832a916313445848d2d161919fe2688ddb116225dc4af8b111dca289c62b867e944f17cc55a87b5113a4a4c28093e71eca15ba458c4d12731174630481c684fb024c38785bd0b7222a45f887a1217a085420b846504ce0ef413e848c869b1e041a6887289a3292c58487b51dca04942e88b8b158e4d5c2688a8b144e22c45724a27a10e2fba458cb8f08d2119c58889dd11621f147c688e89163484458844d18f6a2b1c6928ab50f0235b445884d11eca071a458cf6510f705ec33e45d7989217fc3bf8dde8ba33b9465994da893b0f3c9d84497a36230c21d1c3df172d04965138ae50bae3b943da88b1024a21ec23b88ab092e12742fb8ca526c6536c2e88fd9074521ee77287b517162f24772812503ee22d44588ab510f600641a784b3169e0f2c550487b97923b94a6d812503ee289c57285d7116a427c4588ab5014e2d3c55083cb26d61ebc8e68271049642a41d641258bae3b944588b090f6a0494a6d887b116a1c042fb88ab0bfa12dc1a783a2944f175c77288b50f6a2f2444f8b1118161c048da85f7154222ac25a83af07a629cc4588a271569302e5e487b51dca22d444f94db0bae22c455a81fd0c36302c55091b51a8e08948d64c0b916a227c5a74b258ab217545924c0780b238740414c05a0460164a0c959e97e7334c56b4bd993da2b5a5e4cb0910f71c3c5e4860710f52f262eb8ee5116a2b944588bc9089a46d495b94db210e141456b870103ee18e45ba93ab0cf92f2655088b1156a1ed47728bc9215a2d3a5e4cb8b261921ee30d85d71dca1ed443d8aa1089a46d4a6d8af1916a1c048d684a51a4121ee74f88b11569175e77288b50f6a175c44a94da8baf3b9462b85d70efe1e04545935715ae2f6458445d78f6a3b9445a85d716222bc400c834f10f646d455088b1170f002455a45d78bee175c4384af1916a1b2c680849f14d10e8e45a889f16222ad41d18af111550e8e55a8b8707452f0e45a85f70ba2253c9e243a3916a227c58883a300322bc62fb894f1a8e2bc21d1c8b503ee12d41d181d4970f2ad45c38bc3003206042fb894e978722d444f8b1103ee12d41e58af0970f22d45c381f702da302a5c3c8b5003217dc4a7808324063eb488081c691633b9445a87b508e222c4a6d9357179230145c38c09080a05cc5f9808306aa0ae486f80190bae2f0a5f9cbf316113016584929717e702cc545822517df2b5c5ecc70f13d902ce45a80b297931ed445894db17924a5c1128a68864f0d3c193887686470d3c191887697933b943da88b129b62f24238840517de0d5c5ec4bef88e222d425983d117b3284c39d877f14d12f5e6308ad6979311c445a83cb086e30dc259825304960d3c6e74bc38ba2071a5cec109020e4ed25cdc1790d9619f25cac5f70d921c025c3c179080d2de636486fc96e30a5400c4b6b8bfe34825adc781116a0d5c0fb8c0d1905134e2698e3e969f00245884b4396862c42150c8b522ea1e041ab952b00b2567c19382a096872bc455a4b3d844a4ecc95e4b2389ee04e458fc1f91e952c663c08d6c86531e04acf887306520c8c2024b1782f622749e9929295e71e046b6867d02f613440e34af180122a82132c70f18ee3274132843495df1ab433e4557861a155a576cc9715f5)))) (q (q (ReplayFast.packedGroup 6 0x1dca069c08d04ae110c06989af16ce0fbe2328aac81a700841e7956104ae02347f985c502060f8c22a844301a60a8c31c87f70a8634f40e38e071a8639546bf814d075a0a3c7224257a91a008604683e30886095c0108453137a2b045318abf154a255c4d7846d08d618444088bdf143a34c4688810f0ea2291426383ef1105114e0108257011a3fcc2c48443135e00c4690878f08a50fbe1f786748043095c0468ff30b7e13fc221840f004218e44d085770d5e358e5618d57996a2afa357c6af1a831194616d49f28791abe2478b8f21f116fe12b808d1fe61624221865d1642082c1518d210f1e16fc55c8a63157e2a944ab89af08d618446888bdf208a1d422dfc9af0062114e7b28c2d0b7e37ca151c2bd054618d212bc08d08aa114c0458ebf011a3fcc1f1858908861abc12b85830f1e35045608ab914c62b145529125178e184489c8df31022144c3a84d4196f200c49518c2d88d2119c2328a1d127244e40878d0a96f311945594257811a110c12b899fa50a1de623293e48d5f02344d7939104af3fcc22185771342095a15ec99f0c69095e31c8cff219d023612b808c852f2fec9f685f3185902360468e05052d023614b8b79057a3504046835d113a1ed41cd839704520f3431c84d713964a0c3bc87290d5e280a6a0c29716f20af4046835d113a305c31c87b509ea0e6c1148d3d02e623fc12189cb25061ca4a564d3d800e3cc433e42bd8c9e18d200fc2bd28fe0c0c00f4d378c2226bc35e914c96f304145bc8c17a0d2305a690d43d2a6a26ba5bcc2970c9e2de44cf8ebf0b05267e4d0899f0c612de614b864f0702041404582bd28fe0c0c9f693c3003e17cc5bc4d1b96ea2b3a689cf270155336668b8ad0852f095c14b4b678d6250f2555caad03363492335ced11e9a228a2c1cb6715550a5e44e88990996160c335829711792aae5618d2d1589160e555858296cf1af44d78ed1285e34b45594aab9d7e266ea0d8f648b0722747808ebf299a1ed444c899b15563dbc31c92e71342027433e85a5204a02942c14aab9556071c00381cd24052aae2ae89cb28364e443cc942e933722747808ebf299a22644cd8f6f25ce071c5b393e1238d266e44e8f011d7e533444c8023217621ac9f6950105e2071c37580b490d715e46054779a4f62bd2046c899011a22f21dec6ad14290d76563835d077a110c3bc8ff28b8b040c2e24779a3521de41f48b0d1e7a15dc4d08cfe8ef349fc55a47738c7241748ed43bd86ba095e66c83bd113a37f480b87ef0fda04141cd8397079a095c011926c877b22f48d4435d958e3b941ae83bd08860b4e1698ab487c73fcc22187fb0a0a3fac31c43bd877a376c4df8b031bb62c2458694cd07c6365454543e3879a34849178243072e33749da89f502fe0f8a29fcb2101050ef66ed8b0d025e47ec8438a8b15ae1de4663435d9d7e3b92151c577134104562bb8006811b1fc4521808d113a01fc04083911cd5008608a8020830329941e08ab8822b0ef4151807f088635bc60f4021875e04540c0861f05460ef43b9886b09fe18c403f820901022aac231899b075a5134135809d0042412426a88bd06ba14fc2a0838f1131008603f85730ada008434081d50031266e03f810d1a86266c4d0856f028e19f2555caab078231364ab88a695572fa4535499b93360f04018c03114c1266e4ab8d1290d7016432e94b316420384282826b04861b9c14e878710d622523b9cd370cd7197431a4181877a0a8c03f83af2ac2040c33584cb0ee6090c31c85a309f2267406c8e07029a0a3c1d693f72596060436881c68ee70ef408185c5022a0a8cab082290ee619ac4d280d30fee18e426b85a311fa2b0499691db158523f61df8a831d5e29e22e2c4ff20790a8ea4688fd08863afc1de81150c3e0a8c11494c904a2171431c83c10b4616ac1e391db09e50a8e1de807f01020ebc08a861f011623f475f82a30ff6313496642a380b21e1c6ab82a304da358a2e2c1151d7e29c41de807f0102187c0458a650eea23f422182292992094431c85c514d923f675f83bd00fe04541d784cb072a37f411484f30c3e09441e383c114e2076c53643c7958a076c56043bd822a0ebc7f984cb072e0e540828083049a187a14bc10517e909a64388877052e1e2a08acac715560ebc134810d077a558426582f9022a48041d68463291a34f208ac3bd0206132cab084551fe619ac0908ac7155609a4086836f04e6381412183c70c72250427c88fd017a036408a81ab0302266a1decac7075e29cc1de8a8b1a42346c7f98083020a0e5a68dc3af1a820e5c69b84431a35350603f8ac714e60ef45458d211a82359c045889d00fe35be5fa8c169acf2b1c53983bd15160ebc56b889d17ea346c44c88bd16ea0f8a68dcd1b1569355e02c8787054d35062218ab500fe2b1c53983bd1516348468d8465011634f65f48afa9a372b1c2328ac7155626bc4cd4aab955629cc1de8a8b21e209448fd81051cd23fca134cac71a3634f454583bd14e6040c265865304d23fca69ecd1b075e348469b81050116020c89c8d3d117a1fdc8248c1f0aee50ca69ec89916ca110c4d04d37872e18e427f8ff29a4715cc04e4d2188a60fea68dd13913372c0c56383af133604140818a73077a2a2c68d8ebf161a0f8c4d0855d28f22c246fe85771fe50f8e082844307c6) (ReplayFast.packedGroup 6 0x305c94984ff1a71045e82e89a0803f045c0098f7d003e05243f0813d022e004c0108099028a3d944d794af284622840a58f6d0832494a0a5c3ef157d052608b82bf027b04f408b801f002600840b387e1113a103c22a84571ad20bbc17c87b10c7218c406d865d0292052c5a88853054e061c6ad8ab5151e02641c5413d822e004c7be8013022e0af432e801f027a18e482e8f75038d04f6010801301320af4317810117ea50f420e949f06c60b1208bc01f0026008409e87e1113a4a4c22382270d02089c4d78f6508c6202c73a8547034618d431c865d20ba169c3d982c70802148c06c85d9022d068e73a80f70cba068c81890730fae18c40ea905d0b4e1ecc16385230a61089e2bb8c67000d04f60098ee50042004c00f91af110a089c7b289af114204f431c84d705f62274949858909a50bee26b87b51a2633644e591410cf21c9a09ec0130042089c4d78f651142007c8d78885027a040460b92930b120bec26b84d285f704844d784631eca228431892e902960eb412f852c827b036c00980210132089c4d784631eca228418a880b003e46bc1f088850cba40c431884d7080e10342079293088e224c2c484f90b4e48f49d680bd062e21d43a98d1319b2272c0a18eb30e561c9c11b813d070a1e444408b26844f004c00f80b517ea305c94982fb0c72135c82e8d3d2522169c0e383ff080205e40bd8e5527b2150c11382292a16272c9ac454399da1e2c43a422784d6089a17dc013016a305c9498589003e46bc010888505f6135c82e81c70d5a134ea8589cb01324c9c39588a30e4e0b9c8c68c9102790bee17d81210c624ba40a594df08c60eb412f84d30a5b542c9f488a3240a07b48a044d38dee4ccc450867924310bee32e90311a7a18c205ac1731a7a18e431881010cb9007e00f8013117a02d444c88951666069c0d0863920ba428463542f7942e2b1a05ac0211d91007e00988bd06da266c00988bd06da529c67040138026211c00980b5171a007a15fc6bd2879050e5ba8a92816b22bc3278772803f0084009928d016a2b1c5508ab506c61044232801f135e18e482e8142816b004c05a84d720ba050c009928d07d21af445394af284650bc3b78cb31cb1051635e8f0c82874a340108007201e2e2c0d087f908ad02d60098639201e35945c5405f80220f044f540318062298a00fcaa101b654b453940138042004c00f864f0c6213d431a805f020203dc04580b51bfa2ccc15f94c91a1e089a05ac0130c9e008400f8cfe80bf095c31a8021206219f43568c6a803f193c31884f509fe18d48439293113a02d4688810101ee1abc401805f003e0bec17b85f30d92071c37e84d3028a050c2ac8f550f1102d631884ff0b7e40c43574013804202d45638013156a47f45864013961a144c2968f3d0025144e5868ad723ee2c0a05ac0b50a2619444fd8cf5123a18c407b81010e621cd494d92cd044e0bbc44e45138a26095c05a85430a263b4c198857d0042341480b87e718d61ab433e81a12a0a020c3a9878d05de09cc3d6880b106a229418094af037a161c06b8ac48b0f035c5bc45438a26267c9c84513816a144c296c6510fed144e05a80210026266c3f39017088a4a4c2238505259a144c31c4013a51e004c80b889d06ba114e0b98282816b02d4328802119ea18c4080905d08a626842c18b331bfa115c17787b088a702d4328863120ba33d4229899b1c8250a45224453816a194431894f320ba2d9c00386ad0d92017c949889309f22d94715405f913a017c9f6430390163d9212bc6bd18d502d605a830304ae26bca588df284af0084229845508ae2ccc17788950f6218e4973825688ab069c0d0863920ba001a229c899066241746728452866326840e386eb0c6902d60108303016a115481891770a2618c482e852d24ba006419887aa8a5b0294a5a451386da1be437a86eb0a1d1156010830308aa02d444e84470c724a4482e91c10a2628bc06c4513a0ba491a287c89d088e4a4c818862f0fae45dc9f38571003211f40ea40b58606008422a836d0fde2ccc5a987ed0a1e40c40b5863924da41742678513016a1e9416386f50dd614c2289c7b323e21012287cd43080d11561b6801308aa37f2181c0210606150c29689e30a250c0e181858300423b24375850f06b90c0e0108303112a227437a80130a5a144c26b85870c7116a61da80108a271af47b291391be618441ef8f4f293a3e3c2898fb90ea233ea2c3c89d088e0084818862f20e648f49f38d670b0d14b654e8d2d153d0c0e6c980210606004c449929329e616a431c9031247a14b492e87010cbe359e05393ad1a87118c4d74303860602042d58639206248f49da430381060bc420593ed060640c4936817f10d534464ca8e41265133fe2c182bc8f6341743d84b67a0be071a5b2c57719fe29168e080f68fef18c448e85050e624ca23b9c5ff1c924022357d2931006431444e46758c6a16fe81885bf034e111491e83a08b7f37f48a3807d0741150e3188635206234f2287c1c72062143a22aca2702e64174229d2e70cf90f8e0d381a11a7a18e21aec67d1a7a4b9a009d2931a0a2d940099059000d095e818867c81a7155c5b9408d86d6230a010c08d1fe60d7401085c50242110c0698aa51572095c55f89571bf607b2069c08d1fe600842e2810307c6110cab080d30fda)) (q (ReplayFast.packedGroup 6 0x139c3ba8607224a330c7b289f71dce23a449d86a91a7e3fba05fc607208a332465d8811017d0fbe5608a2100262aec56283e11ea2228c20681bd1f3e2efa0eac02109a60fbc233846508d20754009852324a22a9c3a9858704e61e32291cf3d05f5134e1f781d509a6008228ac1730105134e3b5846708ca11a4231881509a6148c55789b90a2a2a9a291c0130a46270456886070e0e2e446eb88ed0a622a4c2a1c241193514c622189e50a5b4fd46fe45238f1e22142919125012a264440980d70a3621fc663908f0f6a1f7460f89d71535148e61a851589ce181c8928ee711d2143e69f8c9289a7004c5658e7315bd12be365801887df0fbc452445796be2122229c01902f219f2212c5e91876212a1f7c81503a90db65998c8283bb071c2bb857f2526020c43d8173228d0756010801303aa2acc0ee87e724a2349440587ab27be40641148c75153e0806128878c83bb07545bc8ab30042349440581dd077e0f041da8a8914e22a7c10089af0fda15dc3d541dd802600840ea8b7903b90756009802106da118c234846725660fbc0ea8f6505f5075656a8ae30daa2c0427381d4881b228c5fb85bd1ab90756571888526e6145c6618f651dce238c4c186a90b124a4c0ea808287df2b8c4508cd315a90db6009802106da26bc17d436d86da07760ee8ae286db0efc1e083b5151229c454f84431f99077656a8b0109ce1e3c44281dc85f71f9c606889d194615dc94941dda256330c3838b010ed62b544ec8cb9107a3f9c8bf8c3c804300840ee942f27210a9e34893a483bb00840ee92850ef238ca0eecac500c32de49c8403d8bd242da012c02515be2a543848b37046e08bc069402985525152010c021161a2b5c3af8021161a2b5c8748b088043545c009802900424a3c4cd9365250a16a49e78bfd283626dca0e93912a5e449423181a3113a4a4c2c482a715a6018401e81dd01ad0a9e89289b72a5e23b450e9553142236446eb824083bb275ca1041a38506224c0ea40298042506c221939108c6101c7b28453183d00861f086d5002622143b581a30042110c4e593cf264e00a411483952316307ca668039879e007a014c76b0e5232e401c4021834630742d482fb005200845c4860903ba21fc384868d0d7a37645618e1b043e364450841dd83ba220c01c8cb906f632ea014c76b183a16a4153887f0e12524c5618ad3160e2b84030802885f7068c3b58c1d13a22b0457f8ad116022b7c7a78fa5240a3764a9780612aa63ae2153c1dd130200e44ba8cb909ce00b417394170c0e16741428c2883bb1dac3948237045e07740698ad318d22b82069ccbf1c66203c24481bd01a5077641e8ae283472c0c5848ad7161a157c572402195c234b4571401f820e042485d4013803e004c01081dd0fce3b4c69488bc8043008456382a70026008457d81dd0346345c56b41dd8026008477240738fce0fba010c0210026026400f81dd152201cc552836305f62ae4281921512ae103c80b943c85f707740098abf1a2e07740398aa5002600845488099141e0d8c00f82fb0fe21e0495c42fb803e004c45e8ed319c21ab433540738026077400f928f117a1fc40398d29157101ce0ee8013003e4a3c45e87f1157e008417d8d271782325c4058463158639d444e92930a0a01ca17dc1dd0026007c94788bd157e1d8c3f88021152226f404c81a3113a2b0c9e392931d6631dc64888a9062206f428288ed0a2a10920eec01f05f61fc4694840d06da0bec0ee80210026007c22b80431a2e2a9a22bc09913f22ab42088a0f0f020e0c690820984524b7a0eec02100260db4206801f05f61fc444e840f08ae026410481dd1da22a9c95287631b1a146c6309081208a21f430a88290e9a31cc8ce875088af0084206801f05f61fc444e8d8106da004c04c89f9155a0b1450784fd282a3b44a8286ad1861109612082c4883334cc569424186ca090219fd181067d10361b6801f05f61fc4010801301320fbe44e840f2526141450d436d86da004c01084ae86db004c00f82fb00421fc454c836d1a2e19ea1b6c013003e0bec01087f10346463454e8a290cf50bee009801f117a3b4c94782fb08ca4e3217dcaad15622acc4078d2711460bbe3568ce0827b109469f401f803e2b1c09e82a7956a004c93f40ed8a22256a00fc0210026026409e801f028a26bc7b28bc52846052c0768e8d154903b618a958d1a621844153401f8042004c04c813d04123c345e2801f05de221445388a32846052c4058c6b0eae1c1c3f08caf113a103c0768c23154a0d8c51a8e9f1abe547430a822f118503b64518815114e0f7c294861b08d2327407688ed0242194c4808fc10c6a128410580f685df004c0108209287903b6768861914c225cc4be81e5206603b2104c6ad083a255ca4f867d08ca35ca09ec13d0042004c00f8681135e3d9417d83ef06da22f417786750fc22274949844709fe17ec104850f0c710fbe1f783150c2237cc683874526aa3ec4200cfb909410ffe00684c7164d0fbe65a8a9c85f73d9418a89cd157e2bd454c958d0c2237cc153cfb90e0e128209ec013003e04f466d82a685df194c4ca86352526040460b42a7834600841539293088e13fc4ca8639206248f44c642a7982e07560b9840683470db445e81678fc222741139292829305ec72a93ac827b0084356867d02e6) (q (ReplayFast.packedGroup 6 0x7c0d180610412095c2d48f7b1d2d095e3f383af0a8a187c209807f0bf21404a9885ad22e615d44ce83ad08fe3672104c2d3041216a4a0d8e968413004c2a2861f08261fec28083f317fa506c919820915762b0c5528a7b0c0e1c3c7c68be311061d24363836b0a3a08e6504864684130efca3041a380c2007c010826f0fce082460f81191cfe4224550406180c22b1c586912700c22c3400f852300c2007c0108ddb10623d940d142098fce1e0c6d191b880c308e412b8239003e01843f3878f0042004c442889d0672103c7f982fb0746205474b8445154a35ec6af87830411111669289b904eb1d7413a43a380260e8a17dcac515c62acc5bc8a9f03ab07544534239803e01843f3802105f6307c181823880c3004c137842500c23d345618ac5154a181c6ec8d2d1c6628d449c870f0eba35d46eb844387da3202030c26f0b0609bc009842500c2181c6ec92052a5e2874495893928364e44692942f0e1e1d746ba8dd70c8e554c64082170565109657183a3957647f455441a383464a3a137c99b003e4a3c010883103474e4423181a3183e227422292930bf21404137856f0b590ce62fc8501074508e63f387ad0b9651a480b41dd91da09046ba40eb837a070a060c1e9244500f6249921f091d007e060801f158e2ad46928f7f003f030400f80210026077401e89bd15762b145608aa50c0e1da44088bc7243a1c1c6018a3706d6434201ed1d70f1e2c54919852900262ff436a91a3240a3d94a9791250c0e287404a88e90e0e0ce448d892712e6191c44180eb066601ac01e41dda2de3d44060801f00263fb45fe878f240a31ac35e86c5102a181c559881110561c1c50e888312720dac51b88c309c2133411c927a81d723a44b98d3f01d5074e599836d0102290a075c42509d244b439787270e1a03aa060c0c103a60774550801315ca2c0c5868ac7003e2c5422144578d5a30aa221c78f13ba100203dc07b08ad103650e88e9142234fc2748d2a880326dc7b2952f224a0ce650e893911da1c1c3038fb91106128412084e1099a1c9c11cc5910ad1033651b8a1d019a24e440241d39efe03061f0801301822aec5628ac10ed23d443839309193a04f630388a5243a070a060c01f0f1e22140608239027a074c19c89d1153616a458a82759bae26dc3038dd92a5e28744768241110636443898c9311864f6c7b1859d04e90ce609e82390182008429486d500262ff419c43a38aee16b219cc9b70c0e1da46ec952f012a23a449389730a1e01ac77385e9108642dc38d88831b2e0cce10b826683a708e400f801303a6229209ec2390182004c4e2867315be077454a89b71bc60ccc3a4409f91d2027c86c849b027a4672199c8a32a5e0a1631e84008473205406041dd803e077400989af03a7118c29840c1802627645718b0126e608e454f85a9018226dc58a87070e923f7420040c196023e3c4ec8fb9240a20ac38384a111d2238c476888322a2240c060836703a508e600f82391eca077211cc01326e62c04571801f162a08e20eec443183e37f43f7817303ba330470b86c9003108e67c7844313b248144158707143a307c3da8b330e4e432c0c284e9151226a450841d594823492075c84b1aa60ce411c401f803e0084a0d90552836004c91981d501d60a120ead41b162a272c4de81d521a22a943a4846d06d20dac2358a3681d7506c0758d25156103ae58a941b246614a436a87b701d50a161428afe85e3138477d4285a84638ca075c80f1146321442185b30b2617a44b994790b0625a42c640d386ca4362012c29901a5007e00f888500261b540108025025e46ac2d48975130214a41788285025e2bfc7a787bd0f7626dc6ec952f283e287447491291b2203ac48d897307160d942f490b704750a165e986070f6e1f343e582851bb254bc902942085e32f4c3038b0716021f0c3e08fb91cf60a14056ca0d1852022635e83a2804b0f8429489cb162a00945638ae516062a845848607161a376c72f89dd136e54bc47688831cb213841204025a8362c544e58bfd05e221140128ac115fe2a6c05689b71c661d243a585a90942120c8ce4025a8363d944e580251586022454842f1a836272c5838ae316022a7c7c68c9b197a228c1b282370d8e51542ab8b8e85bf3ee451f80d2807313841b382410e6e23b408e912a804b1da401c80250c0e211442189b7066644b42ac40e38ed2076c752821101a500960128ae080732ff4a378f790b521da44268607103a206c14c92051c7623b447480c101d6038c26f401f802600e4563812f16122c345818c871516307c6c98b15138e110c00f40398072307a00fd18b072a0f6c00f40398f6a2c544e583e10042004c01c8ac3158a2b0486883c722d6084416f80d2807314a401c941b1b261ed458a86d5081a118c2348467238e0aa417880830b12144c30388430ab3360c766451395c22dcc56f440da8362c5436a9405108621144db912f225a0ccc76640399b261ed42218b01197a08a48c58039072907567a688a4804307540108ac7081a2c3440a8f3d05f626fa269c883168a2e0a206c1d50a250fbe2bb8a4283ab00840ea8ab9158a1dd41f78a21081a2a942368ac5178e004c9288ab90f1a09cc06b440d8042075455c83ef05f63d447b243ef80262aec56289bd0daa22145608a2107de2a942368f51178e) (ReplayFast.packedGroup 6 0xe04c878f046e000c1678aba80071ac45e0958d0086156454a8adf00063d6466786e11c36078c242890711ee1c1c0b088811e3d058633781611105000e021855915be2a544e286b10d161a1c15f88810cce199410f82ed1422000ca8c8e1a857f1a1c34580430ab22b7c54a89c52b1a1ac41ef8bc11bc63c1c278888311ee28441b3803708460afc19a9532846f273455f8add15322bd4ac686091f7208dc7b186270c4a0c2c2708c75118e24241f78188846f2a6455f823708ca33543318ed0846f2b7404c868d153211143048abf2b1a273441c83ef07be229c78384f114220afc11b80370c4638b21f7cadd0d1a2a6422286091f722afcac689cd0d823f7489f8a1d08c228321a2c0431569059e03082170f1e007c009816715762afc167c53903a71ac4304948b07e2189433683df1e0e1304816416780c2038c10b87e1003e004c0e98167003e0184167814b135d0b3e10b847f01c5074e56e8043183e2aa20b3c0430ab1018610b80e3003e004c030816703a60d140c382cf15690d160b387e10f0235b492892df0e7208948ed84f7101a15f447f889d0cfa55e417bc1690da10b3e00980e3042e01840b381d3003e02643f08aa515522ab4547949f059e4a94554843313724da44b7936707e21acc28e877f143a23b412092df142208a488941d38fc246a41a283ef1ca10186030801f267a0184071821702ce0bda030c0611582038c00f8abf00261c1c3ab8c9d157626f441c81d312ae02fa0e9c01f18990186071821702ce007c009806108ca052ca11846708d226e455481d301322a3c122c4330e0e1d5c64e82990b0623b42b48a3c83a711940b3949f0fc2228c4058a4300fe074a030c0e3042e059c3c78839003e161c030855f013216cc0c38ed11bf643f420a8bed04e627fc474892b1262120c01e8a9b0db2458412245b3955e2a3c4dc916122f61d5c14c8bed244e3f7451e455f81c6085c00f81670fc216cc2af8ed0848b23a447a82450eae1c1c51c8a0d2b06409c71745b3a93e229a0eac41103a901862c3801f01c6085c0b38aad0fc2229c69285b30132018454c45b38abe229a2c3c01f00262fa456e441583c6105424745838e0e1d5c75982991106293450e4569846e4984120455f8d5a2d1c521447f8fc2307a1f8c69707e1085e10b8b09003e201a10bc01f08fe348410b454b95ba2aec0218aa888ff0f8410b847f0a96325c56185598d0a1ac4278958d120e062630481888a97085c00f8f271ec911fe10b801f00262b7489e8d26856f1d9453f4217803e11fca2183e1003e11fc57b801315c22b0c4ea80e3042e1fc435a8c1f01322a747e390d50a3e147428d8ad3254a0b3c2a58a1d11da2a1c495824113ae0adc9858a3c88ff1c3c23f42cf99620b3a2a5c77f0fe235b42a58f89162e1b442e7800688ff11fc10b80e3003e15646ab855f19222f4c356841d0a962e3c7ee81bd0d6a326c54183650eca12844544559803e15645958559003e157e6a08b8e8ab3038c10b87f1183d152e3f88af288ff004c00f8f92842f007c10b8ee486f711fc51f87090532292444183670e6e18a41bd932c8313189c0c48a06842f085c2a58c911585152e10b8a03003e085c00980e31072272c4ef8eef19224a948be86070d66334c7488123a44e220c69780c90dca079463940bf87be181c90e8bb31f8e220c7488a1d177e0dac1b480bf18e6152c69781230dc9144e69786e4842f1af410b447f993211fa10bc6b5042d0ac62e38095139e24ac49c8927217a2e8421a4217803e2bdc57a870900262afc97d86c50d8e3c9c3ab874911062f445c78d251fba085c2e389cf21b224ac5d082b281c7144c45182b10a26007c57d8ac701c61ab43588d25156a2d1c610929301c6007c45e8e128a6311a4233840c8a273dfc158c0e3003e22f476980e3003e22f400982b115762afc5628ac11ea246a454888a31b2e1c1c249c6bb0d72229464d831106c62efa219c43327010ac64428013003e038c3c784930132144c64488150926007c7bd80131fda202c44280e30f1e02642898b15186a22f45808b290a6242641588ab28a6320ac41486bb11420a648bd91611479144e58a8c3515ba2be479482751531124e00f88bd2352038a223c7e70f5a1eac50993df20310ac693782b0878f206c30c4343805e00ac0168bb513690ac61b6844702e6289ca60889e81c7007c772801f099a038c00f88bd251e144a071c9cb162a007ca0d801301c62aec5618ac51582260467882b11c562dcc4f383c71f6a191c1f0821505b225aa071c013003e36cc58a8c352836124c071923f15fe1ad486a834281c7349457b8af525f63d5caa980e28a4732d458342b1937a2afc7a68ac3158a2b0455285df16e637ec5e388a507da0ac450e8a4d1d49144e5559443247e4d2c3358ab28a1f1da4426952f244e2f7414c8a1d147a29349c044cd9e9a518a249c01f00260fa6570892d15b900863ab8a6c803f007c1f4802089070d8c208909718e90bbe0648d0a857f23b450e8fb90eae087c230895b07fe0902010c021057e0bba23fca3f14191116304869126f50fce8c68f6487472dd456542ef80420bba17dc75711510bbe00f88af05de50f2169d18d188a2a4a137c5730b59095e405849f228108263ab8a9a83472b843848ade80c310445204021a51a007e0d194bd0042)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f64615407582ce00a403c802700ea2bdc0ad82c480eb059c03c8073004e1f9c10b8147155a09cc09c8bc70c0a3ca456788a508da035a014c073004e059c0018f99193e01cc01380791f32059c01480b500ea061c36d949080eb009c03c802902ce000c240827309a201d4a0d886d271a228c17e9476816b4cd405a82828053000c0149017175a14142bb845880f301cc00180791e7a2b8c304816b160e0f4c31d8d7482d7059c79e8af900f22b8c342878f03a5051e0b3818707da2ab209cc0030dae1e0c02a8d6d0e722c8c27b899c80f3266c03c802700061f9c7b2880b0f5a284c1514079804e00a44cd407580521344a8b4073804e000c0398075089a0f2c31d8bd5202e492a03ac073004e059c03c807502b6528203ac07300f2059c01380751b6501e60b3807315f229c454f83bb004e1ac478b88a315c6075ca0d4073804e059c001807300f20e3497695ab079604241258f3d000e19f42e781471caa22ac75a407982ce01cc01380030902078409c818700f2056ca488a8f155a203c1a2415b8006056c4d5407982ce04e40c381e100f252447678aac80f301cc0f08003087a10cc15480791a4e0bb4a37407982ce01cc09c818703c22bdc0cd82bd00f232fc33087b50f3904e60f0816700e6009c0b5813917ca0c1a1a2cab115521d74387841517a10c1e57b82c595ba27e476d416b83c2506c139816700e6000c2409517060e0d149c88be3172e179c76f92ef15264f2455341398f06000c1e8843d08e226ac2198ba318723bcc166813904d605ac08f803283c3059c03980270fce3cf410b80750426061c9fe8a8f155a298407481e1202e000c2078bad0a0233f20f0ca790eee2a3c07489b90f1e1c644428447154e202c3cb85e70f260d440f0949920f501d610b800307a20b143c192df049e01d2162c7e7112a016480b8003175a113c2538ccd0aee02ec8ed829c857b29ac54c8f1515b901ce0138bd500e6009c0b382c506f60af4a0d8dab0cfa40c4823437b8006291c4d5430795ee311c56742c5858a1ac40398e2a858b01cc0b3819b1ec901ce01380030fce00a45ea82c5142601cc66690cc80e7009c3f3802917aa0b1450987ad1016349c03942c580060a8e888901880e7009c5ea80290426059c54c821900e62ab20ebc02917aa2a7c03994a082b705cc141933480f3059c99a8aac80eb292c80b40298fce000c0be8074804f000c0148b01004e0f4c31d8079089a11142658b070e12056a03cc0030052009c1e9863b1602059c57c89d90902221454f80791c8e2a24a50818712ee08d421e86d30b62075c1ef88a720662fe45df801b1e32487203cc02902ce2be413982c50052000c01383d30c762c040b38af900f21c1c44193730c2201d409d82170545009e014816715f2148c014802700060f2c31d92ed16021c1c44183ef26e5009e0b3802914e22c0457c89d9000612044428a9f0776009c7238a892942061c11a89ab20620c1c5838d1f265a1f0426b801b11020dec31c8ae286f70eec4d1837a860f085c183950e804f059c0148af904e6009c162cb0716022c54a0d93431ad64e447158eb3062206f44e7821521b1009e001802907a218ec5388a9f16021c1c4419373162a00a40b38b010e0e32741dd927d000601d49c68461175a009c27f82c488c3185430882171566227463e8a350f6a137a229c573134100a60b380291d611116001844d0a590fbe001844d020a37f2014c00307de00a2219c00308e244da1f7d5ab045211346508cbc83b71ad4715402987de506c64483ef02ce2bd457b819b1eae2a640148aad13f227340ed8ea5045e184c30a88c3224a28d44524029800611c4014913687df059c7588be507dd105640a849311450a8e1518bad1bf90fbe0b38a9907da2ab43838d3b17c618f474f43ed9e7a085a1dec3bb14dd0d1600183d1087a11c44d58ba309620cb4742430f94ce0eec54a430b934218e2183c003135611c421e8daf1bfa18e403a84f502dd0bf62f38b9685db1824342914e85bf1afc5df40258f6e28fc01242d99856114a10bc003087a22746fe8a270afa1e9c2bd9136822f045c31a4213a9c604620b3c00318ae059a0c4c3110f51059e001830f02ce506c0b0821303122a6c54e91ab059e076c7528e3316e61d5410b418993962c5400188b305b22b7c3038e9f03122aba16cd41b000622cc16f8f650c0e0b6457042df80063a7c11b8c1b1561084e5809373153e084c58342d9997e0ef4a3c42cf8c0e2a5211bc7b705bd085e90e820f07da0b642ab4213800622cc3848ea50c760d8c1e88ab31c8e2a2421e82351df1078e18780028313306c001416781c6000c187899a82c32f8400140e3800622cc60d830f112a315c44c82fd24762eb44d08dc280c3220c021c3670e6e084a00fd0391e11004e2518307070d000e009801f01c6085c030816700062b1c57d8ae502c22c0c3588043156a1f8445188a71016118c0f1823682c32a8457d89dd068a0f8434286b12b1a3d8c304862509c23ee446581888007004c0b3801f00c2038c10b87e10f1e221400181610d622f0445184631016078c11b854b057f1a140e9423783d6371a0f1c2251c321e042234161842e2214009801f01c601840b38003042e059c07187e1003e004c80b81611146229c405814b21ca1eb494985a30b9654fa0b0c6bd00c1) (ReplayFast.packedGroup 6 0x1447598b4d0d762eba021c003000220e4067804313a22c149988af51eb62abc62f9117158222345008889081e10b43c787b51d42165c9278c671811010e0008135019e010c00189e115fa2b247ee9227048904d600080cf107204d4021cfd70086524c00987570335010e43f88810eae010a09ac00313c22bf43ab87070532478409a8583110649f435d8f0b29162924819869b141904d63ab848102a5004e43e870d0e1604d4009415380062f4c440887f00864d3457e88a71bb202fa067c003154626d454c8a9b194e1a64a4587d5111a3d64048842b169902460018aa30d323d644468a9b0faa1efca4589b5107208248f08b4d11d2033a000c00116061c1c5728aa101222b5caa881531935075e1b9872a82a71d643838ae51102134a048c00115ca2a8458181531d12000c2ff870715ca2c444ee888106c60d941b3837306ea0dc40eb87530eb62a2c10b87d50e5a1384120895512da461426b8091158e0ecc53986550e3e1702048c00315162ad458891d117364c44584880b09021f545b794551f2e1634155809108de22b210bc0030e0e2c4410b87210c51085e44786a30e6e1cb20ebc00306e60d9c1b2870715ca2c4439581d70e6e1f5419041d7800622041ba8b110d46189a0a9c15300022c0c7448ae482a7000c0008b0315422c447eb800115422c0c57281d70eb6000c5888ae5222e0d9c1b2888115162c0c57287370c52220457280db01d229cc32a805504b60f540a98511021a19220ebcb031542000c303870700862c420e9c8a918ee2e3c1888a3680870a644418fd7222e010a000c00115be378c0e981d683f323744bb41d7800620e436a89c5152a2b9c565804f8eae4cfc64e8fd70a3601dc309861517fe22044a58b4d11d22eac5048df711aa0eec02741d380022a546f181d303ae2b7a0f7ca3712b5078e7dc933f1fae456400486bd1bfe26bc5068b4d164e2894263864c83af000c57385290eae27148ac8fd703ae22046fb80ed8c26185407641d780062b9c4e2807683a72a540e9830e81db01bc5068967144a13acad640778eae4cfc64e8fd711063ee490e8367146e2d34324895b18e608d41dc807681971a3c2f583a88003032c076800103ad07860b98e1518cd075e001950b160a2b444e893270c0e146c7c6921d0f1e4824a36803902ce075c56085a920da0c920ebc00313a22c143038f8d0a3651b401c8a6d029e002455788b503fe075c8829175198a4a5a0ebc00313a22c143038f8d0a3651b401c8a6d03fe22d490e8167241200245579117107225dc8368ea102c22224445830107a6312c207802682cf513c0b540398c0e4824a65851b222e0eec846810f09b228943a88a0d20da513a000c003019603b40b392830ea617fc2948b0513a21b5441c80010242195402a825b0b822c942ad85cd1cf214848e8850d00120ea40ad81c90b56319c55740018006181c5828a6d077655fcabe8c7900721c4438980008073000c5828009155e29b463c860701d2189c347957d11060d941b3871d097a12fc80886490d5a043443d826b1e4600e45608d4f045242e20b3c0030a522c144e88607222e059c388871303ae29b40e9957d20da01bc251896709da18a20ebd1170c0e0eec846957d000341b400041678006181c582921d00123e344e8816702d63f74415813d0e9505ae303888306ce0d942508c7322a1059e0018607160a220c1b38365243a002455791171f1a03a4846957d230a1c7425e84bf2022375ca27874d0d5a4d54a0f825f21b221ec16a827304b903b606580ed00c3542c0b387072a1630d403086071f71059e001940715b23a2c38384d281db032c0b381d301da1d5c0b541d38b5225dc8f1825b011e3d74882419b85320182076c00302ce03b4466866881db000c3838757280e059c06582991106327490e819b04e603b412d419b80061c1c4f08a8d27d6498449e41678a52032c36a816682d730d40b5416782ce1d5c88b8c351fae181c7c6921d169905ae14c870700c33f5c88b8f91141a292403041678006278453a9407077603a43ab8707110632b41b28367290632748f484e1127a0904461891111da235c7ee8053113604da057c8b506ae0f4405a829f262209b405793628197032c54d40c5916a408c1ab91d10f6a3854405931103de0312065c003154626d41678f8d21fe48745a687d5019632f20b0d21d1f91051e0e3857f10f501e621d80788073056c01c8fd710c62cb45318ac318f2181c38481468073000c02f815b27a22c2ca948a75280e2b2472d94831bb2220c0748fb9006e13a401c80ad08ce44aa0adc003158223cc5824147910655fc1b283670e6d038e2fe865b15e2413c0fb84a519d6197a013c57b003207dc25a4003828e038c013800302ce1ff2071c02702ce2c240b5800316061c1c071861102c22bb458440e3804e2c34071815a82d7009c0b38b09100e009c5728b030c0e000c38381619166306c55a81611d3e2a820b3c027161a20540f1903e82b748fc57d414798a6000a09cc3bd153902d60fb8479097101e62bd84b68003000438e407387b207e407f8156805313f447f40278006009c0398029089a104c3fd889c80eb2b743048b60805301cc0138167000601e401483d300ea18ec05a924a80eb059c013807900ea076c05ac0030fce405c5d6844f08a215dc1b694b522da)) (q (ReplayFast.packedGroup 6 0x63c2958a89046a45642958fd7186a1b5430d8342831f4a0c61a800104f245643838c9d23c220e47eb86d50c36063c11a83439c1e013e383804f01da01da0c7cfd714f6481462f8b4d11d2063c92a433f916a4c4443888730bee004a13cc839250630d400486d50e0e327419f8a7903c609e40278a7c867f4a0c3838c9d046a3f8426b8cef0f6a22d441c9283186a002436a81e32a061e2c16f8b9b18ce4c4433e88730d92004a16fc707009e2a9a0f1c7070c22220c1b381e280e3000c01b801b250600047c58fe300e20b7a18bd13f1386283216fca8f193a4cfc53b8897136a0b7c5489205169a061421592f11c2a2234231869518ce089c860808285bf2a3c64e883914ee1b5445a82df1c8a2a4c28d894b1a12274c52f42df951e09e44d78481119a2efc35f8a5e84f322d45cd918f00761b245b18018828b0b7c4d7407180060f8400d8a772506225c8ac8fe3136a3e2c01b878f0daa000430d8279152245946a8814508ca01c4518427994ee327499f88390daa09e47f084d7062e3914549851b16ea0c864a589d3026a297a18bc8b514ee26d432788cd14be015cab8851114b60c1e356918e84f3327499f889710721b5411683071526146c6bc894b04f22eaa183c8b5267e45644da83071106233452f91e901de2d34392842111150c1e30986151186463c51a8c1081df22041b5921d146e286450e8df312e218fc461403780361b54000861b006e218c4e5928321f626c46718a86806f218c54e8a77231a4c2445185a104c6098493d89a911162dbc45283e512d5006e001870727d62a3455189e12506000440b8fe123c2327418b801b161e294c79a8d15174e365c45184bf037a24f404f8bbe8037000c3c78a8d27d63f842cd8707193a478455186d50c3620e400d8ac9240a28644c987db08460cd4911803701de04b4145401b80062a8c54693eb1fc2166c3c78839060e2784240801b000622043838c9d151a3f844f0832113762b64326909c8643000c26b89e10c3614a432788cd221a015c25e84bf2ae237cc2938e6118550c1e00189e1060e3c8461e431780061c1c8f089e12776057445188a520c206f4250430986c62eda183c41b1e710bf63e782ed8d262222155c2ab10e10b16431888a857b000c5648ab7286e0d8c2088d251da22dfc43483091bea24c419f42038f5a38f4439831706b1062e0018b05111610b4444869f0d3a27444f78203104e062ca0f42ab9fee1eaa151cdc50d121ed436f42999d1e0062077c06904620cd44eb838b092a0d9c0f4927301dd0a0e6e28af484bb065c0cc838a82db1b2c0b641d783fa01e209ac8b507a607fc3289301172a3b1c00c404383321ca47f382e51461004e1a780188003000c0008013134d009650e8e3b17ee42aa009c00300025174000802500263cca00fc609003d004e0008025008604d40098003076a1ba40bb401380862c540094135800600040128043162a2bf45878707274604d4a038e371f72220c1b3873703ad04d60018afd161e27842878134833703a41d4404380062a8c54c8c8d153d00960018001004a2a5456f8ae715c62cbc3e48abb1bc643ec53f88dd22362aa2012c0030002010c01289d1160a2a6c5808ac1273e16a458a888d0d421a8c5a5916f1fba3ba4030c259142232745fb88d312461c4c85b8266804b00040218003162a3e2c2d48c35004a018459793ca80c33f5c56291590e0e3274192402580062c547c585a9186a3cd458781351a4a00942004043800612040008043162a066c03089d1160a2b44580916f17c6445c0049155228a229447281bd12b211bc122c8a503f30c44a4b406183360184021419b8006000458a804309021b5429481f9033627445828b010012445c8aa914522de2e9c50888a3037a254c23780938126124403d41f98006000402189770776516432a81ff0de22f6c02a8e1f021a036c30394710c52144426b85530be617e400c884f0106069c61c419b962a1204009813580062c5461a8f35161e22948a488a3274647840de85bd081a3d0c5df404380063e2c000c135008600042408ae51542000c5888afb267a181c7c68f5b114e0f7c06741358006010c563800115f62c44550917915c90246572800315f6447c5884043800600040488a9515ce0024554804303f20262021c00301222a545738adf00022b740218acb1c023f5c4e2883926c2284409a8abb244e352c2338eb3143904d60018ae7152a3f5c70089c526c2284449988e100122aa43b7848111ba29fc96190a51ee213740268a2d0482522c1c1888719dd024600081350002010c030809080273f5c00983430335004e43f80128123000c55189b515322a4c34c8ca709ce522c3ea888d0c5a3d640ca8b4c8087000c00080430132024454a8ae712ee23740a9c009155102460008091026b2a6c0018af5166a2c12048c0010086026404881350086000404881530d3217ac3ab911729162cfc3ea8eb31699085e34c83751831054e4e6870725f601da09ac00309021d5c383934d280e37644538e9f23c2033e90e8bbe8123000c04c848115462a6434c80911111010e001804315ce000456e8adf152a271429488391fae4d847008a11019e2aec9138d4b08ce2fac6118a1c819f000c5738a951c024d844e28fd7142224cc47088d900122aa424088dd14fe4b0c3b88f71214a) (q (ReplayFast.packedGroup 6 0x11c4076c7bf07c2120407683708b0f2e1c1b940ed8d623acc1ef80ec8007000c412458380063b620ddc003037515ae00186688ad3000c7e1455f800650e22acc0030c15155e00185c28aa7000c2cf454f8006153a2a5c0030d6d14e600194808a5b000c6f54523800644c2287c00313750576001815c8a1b000c4824277800609da274c0032b29137e001945889a7000c9ee44bf80064f2a253c003218d126e00191d48927000c705448b80061b3209fc003027d12160018e8a8907000ca03447f8006536223cc003107d1186001954888bf000ca94445d8006452222cc0031031114600194e0889f000ca72444d80063e2a223c003295111160018f34887b000ca2e4177800605da219c00313d110be00193b6885b000c806442380064d3220ec0031ff9106e0019386882b000c9dd44138006269a208c0032891103600193468807000ca3d440180064e3a1f7c00329050fb60019436877b000c9d043b980064f5a1d5c0030755025e0018096876b000c404438d800627821c5c00311710e0e0018b0a86f7000c45b4375800622ea1b9c00316210d460018ac8868b000c5514343800629d2183c00315cd0a260018b0e8507000c57e426580062b6212ec00308bd06e6001845c836b000c582418b80062a320adc003156d03b635888a70fa61f54344806f006a25c450e81b506e61b0a067c003168500d63ea86dc8037000c00d8b05153600d45808009155e45544e880010c3645bc00288a315fe1ab464480cf15820a24a978b2d0f9e0c5c0e38a3105b219f42bf925504ba05ec71c82290e29033e0018b0122de2c1445186ad000a2bfc5d3846300122abc79e809f838e0b642bb8de0809f000c1418b04806b006c54d804f02b6000c3c7801b009e2b0401a86d5160a20e454d89d10002186c034cc5f165a16740048d4b1f1a48147ee8a1d11d224e449d893f121a1f64034922305ce1a940f492491a15013e001801b160a2a6c004804f0c221af44518829105626bc24080ce810f228c44486610f3101de45a8264809f00d445a801b1536000402792832a1601c48c7948715fd013e00188b5160a002455781e326aa4c9c01bc307114500d6001801b160a2a6c57a8037158255bc001801b160a00dc9cf8ac115ea20e454d89d1266608ac62f888b126e322401a869d06ee1ed475082e710162abc911838b1fd232bc0f0856b01b6037201bc01b15ea000c00d8b0510722a6c4e88e01006e37149338c971d42165c92740378006006c5828a9b00122abc0f1803580062c149aa8aff10c6228c35d818a8037000c00d80350002186c7c5948100062c543838c3502ee45647eb8e0110de01dc4a580ec806b027c00d80010eae30d400187570e0e00d45518a99152207c491390db10dd00d6001875723c21c1c64e8839009e2bf45649227143a00dc65a86130c2a00d4461404f8eae1c1c64e88390c3607c48ac81b910de3c2c02786bb0dca252c04341b99c0210bc55f888d007a08d412e409f813e0d0c3ab870703e230d40009159193a0d14700886f0d763c2c45381b906a10dce30b86890ace19c21b8c1e129da0db63f1822686a320e43728d8d010d0d1630d804f8e0e1d5c0274343813e1d5c00d8c3510720a8a16fc6ad03910a8e3ab8707193a456454c81f1083a362c437828580de3c2c4a5897b23b909e62be81c8845f1ac4151409f8006006c55180030eae478457e8839196a2fa458580370c22184c30a809f156e078e0f0818f822a430a04fc0030eae47843838c9d13c237ec51a88c3045e32f4395859b031d00de38388831f720d9c00189e10b1e487451b401b8006000401b801b1f16186c58a86d5186a1c1c027c04f1bee220403b404f8a5645647eb804e80972c543838c9d186a078a00dc037003600040258757186a027a10fd3110b09027e3ab883904e61b5430d809f007a2a440048ce3154a2b0c069cb9b03c219f435686c9114e2d0400c403d8eae47848ac870703e20314785846925e243d401e40c58eae1c1c64e91e110de025421589350806223204fc7570e0e32748f0915903e20c5c0f18a9080971d5c04f801b06ae22d441c80370daa031461a821f0096002406982de80971d5c38381f1193a47840628357116a20e436a8a930a3639cc6bc894b1016097c4378bab030a012c70a93630bfa17dc04183d1115640ac259421f8eae1c1c64e81e3043d09969b190df0bfa378210fc0c5028506560ca8421136506567e887570e0e32748ac8b4d14661b3a069cb9b03c24c4433e80070de61b242bb95b2813f00dc43189cb0daa000430d8757111230d45c08fe711160b947c38757193a078c1f9403780061c1c3ab8aa313c2006c139800123c2327401b8265159206545878f35174e365c45181bd01a6027a0cac00315921e3c55189e1107200d43838757193a47849028278806b000c383875713c20d941178035043e0e0c5c0872b032a122a13cc7570e0e12844ad418f8006278450c88ed132609040c74265800609cc3ab870723c200dc4f08265161e3cd469d8ba7114606f4142426580061e3c3838757193a4784139883900e2300456c894b143223b44c98b9921b20ccc117849b0e56166c0c7d27d0fb501c632791d128e64c4201bc00313c24eec585815d114622940de85c7127232744768b991eca0994250401b80024a0c00d803700e2) (ReplayFast.packedGroup 6 0x41b417382d925f6326c9ed86ad0c8a0d9451b43f1907207340a483a10e320886103822106a208ae7ee81239d66108c24180971f8e334c45183f10e8a048a110c1cd0e3220e434c8ca7184a522c4468f5905d22cd454892111fba37c44748ea111ea166c91086250c5a07947174207952a0c1c4e28abb0a5a4c847008eb3084e08ac7ee92270d3a23a475088f524160b9c0f2924c82fb05f4139822102a6081c15e415382a60c1a1d0c149039a20e424083a107c223745e9855315320a0c97d91172afa37642c082df1e4e2bdca5d8d75027a2384912824085bf1f7c16f45818d1e31b41d442df88e20b7a2a9c1490742237424081cd0a321ba41bb451988e21e3c3ef82bf05bf0a640f0880b2186228c2bb82de853307844cb87ad0f56322c65782c70afa10ec14c43a1890205240be821f0742136e54a86e906890e861b1800908463b14183421f95521ba40ad417d95320a0c0048aac829307340a48aa115f605f40c38ab5043e0dd44cc8afb0fbe34a40b28ad7105a20bc28d89f11a6207844cb82f6843f05240e68aa102fa061c55a8afb267a26640fac7df114607d4453417d95f6087c1ba80fb93321f7c0be80fa843f2bec2c382351331052610f83750292061c30d81cd0e3220e41d084db15320a0c4e68abf15063f7490280690eca1c3c40f88a920c2128226dc5191ac60ddc91384f11d663f743b288e31206154c65a89d515a6146c35a84da8aa7140c3bf8cb5153a2ec4596451986ea0594405882f11461ab435882d887430e840e643719a2e078a10fc4810292061c0e6840906e20a0c10f837686e307340a48187090210241b88519159e0aac5ba81e28a3307342408409043e13c43b2834b13aa2b4c28d894b0d6a296c0f644f1996a2a1a10fc21f03c50dc60e68149030e1204281877f1f560aac0e68149030e1204204877f090206441b84409a93e228c45383df184625943ef8d29154e252c5df431d81d60e0a155caf706962a0a0c8c6b10d1206445e0421f8d621f7c5e088a303eb4e54231880b294607ac12a8e6b0876101a0a4c1cd03ea0dd40a48a991912202c0b2918c829307d41ba81cd063a052407d837682930c740fa8375039a00241d083750f0209cc07d94df1ac6087c2318c5f165a1a243da8c6f1ada2bac0a440fb8f021f7c7d5873b055635b45758505049e4c4404180fb02d10e86a058c2d1016059218ec1f5039a1e042818fab063a0dde2118c9107050c763c085031f56358c59687b51a5108865488a99068a2a3c6a8837722c9087e7938eef0c962bdc5678abf114a2f440de8821084e208c18e41f5839a1e041ab81f515323224405918d0fbe34a409941f586ae07343c081f508463244451838310161f7c7d588751a52135c2ed82650a1e1d8c29941f586ae07343c081f508e208d406c82210a06432469c821e86e3303c112880102e6430a110c0d9046a11c41e883570f02016432e82a5283256dc11082230c62141427e9297101a05bc20440d988e20f443c088651ada2bac4ce80f701b21ce40b78505101908d63c087df1f5635b45758505101a05bc861421f9dde08bc523898c83eb00240fa8781155a1d8c55385031f56259464441f586ae12043c08009155a3acc0758ab10fbe3eac6b68aeb0a0a303c40680fb02d24c4409940eb971e32440758c7683a3295c08f41cd86e2000400d81d116061d6456b875b15162a841b9858f156a07d4991855306e62b1c5508a8b0c9e163c55a81a5039a2cb20fac8b520460d5c1e88471177611820e8c01b15422c0c1b98235158e16c400d823513ba0dcc5818aa1158e4c8c00485bf156a0dc406986bd165a223434a803509e107362ff80d30f6a0734052847d03a2148c31984f509fe16048e0817582ea03620e6c7850bfe1ed49888fe910ea0d4c1d0413f8002087c23e811b03ea4b7409f81cd03d6216437e421fa622087c00c87ab0a3241747654519a94614620d2c5ff0f0a01542e085ef1cf23f120cec0d30c221af40ce864f17ad067606986110d7a170c5eb85ff20121c140ce81a519b6101a2e1c5c30bb2087c2e545d988fa046c0fa92dd0dfe073409f45cba62200642fb87050df607ec2e78e648b8717fc12d918f0ba617022dfc01b06e64c8c2d9c12f1115168e23881ff1a1a0f4ca33403b8c9e17fc01d9473119a463c0fe80570cbe174c70a8e4b0b851376053882d21bd047e1ab83d11156561414f83ad096602d408f9278846b006c1b886d515422c0c1b989dd0002186c2d1801b0826006c5818aa1046a13746778a8a89bb006c1b88aa1116a163c55a81e30d7a0d5c2df8e1503fa10ec6a4423580362c0c383837115420dcc00087b50faa1f4c2d986bd0c2216fc4418a8b046a0dcc4ee84dd048237fc47045bf803618442df837089bb12f42e184dd15ad170e45a864f231e17fc01d9473119a39840fe931100ae1aac9e245bfa0462f5a2d9c01b06e62a840f18b868b47338c584437180362c0c1b885a3158e0dcc55085b1965e2c3217bc36d03c204fc860808305b2001c2bf857d05ed168e00d8afb06e2006c1b98ac715422c0c06785a30b5704bc59645a395422b1c1b989dd0b421ab435881e10cf916869138eb3254a28742cfcfd726c2323a1b8c01b0826006c57d83711605163e004837286e32a841b980cf06e226646e281e286e30dcc09789dd1c02)))) (q (q (ReplayFast.packedGroup 6 0xfc409e842717a6445c5968c5f1fba21a42ce8361103e52ec6488e8118f61f1456688e511a21d945cc8929126a244c13e81e91aa90d8675083d31bb2482c0908ba4827b26f4561957d0e1e207c7c68c9b06ca0d9c88b94bb027a28341b08bf087e31b5441c89c515762b841c2c427165a317ca5d8f8d1fba48142ce8095146224d40cb8193070a35541b283670eca074a1e9ca6f1d420b9c85c42bd95720af456143d1829207341c9808c807351b401c43938fbe443c1c4cc0d00321b2c16c434d9a9a31e2186c5ff0b750b0e0e68149011a0a6403c805b05860924085ce4507c2120416e8bd305da1d941a58ad30c0e146ca658dd928da0434085803914dd042e23888b503fe0f4c9799301029a042c25a42ed85da4ef2161c05b011a0f8424081cd02920a6403c82dd0e3214a446682c30686120c0c58415070603a43b2870f0a1a220c1f7901d06ce375c2cc871c858707340a4808d053201e4466805700b61dfc2ff852907c2120416e88b50e3216c41618765203a0d2c53786072afa31e426b83930aaa043c288871d1f8e375c356838904ad0b0e16e82c326be3e0c54386c70d8a2294314870f177e2dec18687a085bb29fc1a58ae085331f7c606857b05322e6c98842bd8ec60756387816d993a03aa046c08d019d059e45a878106ae02d4155408d80b6052436a883903aa023409a82bd068904d66a8888b07a226d454a8a91151e0b3c87f8fdd08ca1282046c1cd011a0d1418382650906056c2878763211e3d0c1248cd30a2e1b1c0ad838d21fa05b450e818b1e422842046c6d5039a20e409a89b5152a2a3c1678a9321fe43f4abe851b1f1a487468e876311c6287450c816128da242c4bd841f036617b4445853305ba136404683f8826b1b5441c831d0012054c5e287df26d24d9c55381350a2e347436387630a361e04086946d07e20f4c01c81ff02a2059c06d887f070e3d8431441d580b605241a6841b068a0d44183815b07da075220dcd51083626d454a8a91151e0b3c23292f1111643f4250d1f302c1106e36a83d180120e9e6a88aa513722aa4abe854b1f1a06be44586a3064a0b9c171920b217206bc7ee8ba4869b07341a683450906056c1f1929d07050d3645a81cd0efe17fc1a689b5152a2a3c16790ff243a43f47e480d1074e2a721a6c009116a12041f18965069a2294059835720460f44231846087c722d43bf85ff074f0aac0fb86cb0e010d768f98b8f1d410d360048a7906962ac216bc781026905b63ef88b50f020d5c8e582ab101607dc45284632ae904d63ef91eb1f55016e0a4813500b60dcc99180cf01a616ca02dc13502920734843816d01a6092402d8a93231a28a454e424984ca1054514838280b7034c84382d707c2186c36a87191072016c9e8824906431d94176c76314f909269de832104c60984176870f103e0d2c45489b70941016e30d86d50e3220e402d90f7010a54341248753286a097c1d38dd1081e1394190cc7705db01a456142d79736034c16b880102e60f8c33e86c91ce10b5e3c08b9b18de2c6457586ad0d9205ec451801906ba202c1a6416d826a05240e690870c361b5438c883902da26d41a28a91151e35448b2888b240a1194247859d25e20b5c246416d857a0c743c7816c857b0d44132815b07da0af428790fd240a2dfc3b18f8d18ea0a045d5416d978a00240348aa4826b05240e68321019e07340a48321210e1b5441c82ed071a0d14132815b0a1e1d8c454838302da062c7228f21026a0d0c0268a5b18fa3bfc29b86c50b262d242f6432183c601e428c42ed8292073484386d510720bb4722851908362a3c5498a7721fa3e3428d87630641106e843841b063914668438e45116a14645cd8019069e075c09a8471116a200415c85fd0a0a0c8ca62863885734a5c04182b927d914662fb86c9129e071c400856f1785106e45a90870daa20e40f187df181a0fc4328909f13f618d4365928701ed0fc60048aa714f229843b18f8d0a36252c194c04d17cd0bb60a482ed039901e61ab80b3116a4a5c194880103fa2e5403c431d80122a9c4b28a29156105b63c080b3055605b440642ed86ae1e04059908707a20b7c0ff81fd180d0b7e45a8b95115612e2155c7df067d08c662f86e90a5905f63e282ed141905ae3748ae0829307340a4817d030e05ac1b98aa115f62b9434c8adb15ca2bec1b983f1156a2bec1b982218d32081e24082df0c121b0a0b5c2ab02fa05240e687191072081c1108a990506273455f8a83084e1d9444686a10d464c847ee88691d023a84118906d217232740b542219072073438c814905560882103c20715b90aae240817d030e05240e688390aa60c7454c8283139a2ab4155858105bd0c760a4817d030e154c24081cd0b72106c0c58eb30eca146418e45b9829205f40c3855309021ba22d8c0e91fe20d2c52e4553890207341838add155229fc1a58ae10902064416f417d829205f42a98ac70b0f1564772455395ca2bec1b981cd05a20fc60928ca687431a6436f42d18fbe0d5c57d83730d321e0499e86de82fb09cc0a48839074205f41f88a9915ba0a0c4e68abf084e317c44586a10d46352c7ee88690aa63c9c57b8eef0e1e52ec3e28df114a224842dc8bf105a21e822a9c28315ba2a6455f8c5f0d1e1a8c3508427111627340e6871910721e3c0f08ea122ee) (ReplayFast.packedGroup 6 0x363412f88a7021e1d341ef88de8267016c04680ed1072036454d82130f022a640aa85031f5604ca0aaca99068a026424086e9061d03b654c86b5024203b40f68a9281db20e406c8a9b1532016c04c84811f32136a06cc345136a0a8a046c05b01320eec076808d14d61ad406c81ed14c9036602d80d9026732d409c40d98d6a016c1dd834312ee1e041ab87df1a520e84187408d81da016c4bb83bb01320364046813312ee0eec15088dd03360554103c42304ca120c630419b8c962b3c57b8f2719ed055634c837e8267016c1d7809912ee03b404683bb01b2195c0cd87df0f020d5c23881332622046c0f992e302aa0a3c39d419b81da023402d8099077625dc06c82d6811b016c04c80ed040e0ddc02d89770d4e0264047826b01da1b5c10382cd00aa0eec06c87811072023423888dd033610149d6929702f20e940bd408d80b602340048aad15624da410b8d74840f1f7c4bb878106ae2d5402a808f0dae0eec06c830d05060c1c18483e106261a141034309860e1e3c13580bb057e0c22186c3bb12ee03644bb878110720c3446e819b06270d847d5430d89020b2a184cccd23b6020c2bf899d163d0b2e00482bb843e2ab206cc0d91f32093c150c31d0555093e7cc80d90f020d5c3ef8fab15d61cec58c8505133a03dc127880d065e0b2c0b493110932075a076c05b12ee0eec04c8001054208d45358343135a29b435a87070eae229c1be84630376362c07688628543542c1dd82ab05424c9c43189cb06f90aae21181ed04c90a86004848104ae078c0c88d1a84af527c55381ed929607b211ac78521d5075e3ef931110e9073683b8d9882a71a2456e4149a30e2e7c56e4125900236c4041408d82a62a5202dc05b0292073404683731542049456380c122e22b920a1c5ab06e50496046805b02921af40928ae517e60dcc572868f154223346368a72824b016c0468149039a03068438a68811b016c0a486d5039a1c6441c808d046a0fcc0a181d7024a317c34780c083af095430d86d50e3220e4060c0c11f6e075a060c4271bfe317c59684e52b1a3f7489f8693121a0304506425596ea2ae211ac08d00b605240e687190a52421c11a834515222a5434786bd2afa26bc6618fc708ce11a41894235a10e08d41c68351060e1af44d78f8d0b06228c23384690a3a1d142a188ec846b20e4843812522e2421c36a8719107227140ebcf65103e01a20d5c77f0bfe1954186825b00aa0f542ea94d729f6020c0fd8c2e824b26f42c08aba823b166c2148ea082171a3c304888d111210a42158fdd1e0e563418b8a1d0b361644483862a811b023402d8149039a042c1a28b75024a2a4a085c08d00b6052441c811d07e6042c0d58b751382160456541ab839a2d6c24083e105422d6c0fb88b50fbe07d412b8c708217016c08e808d0292075c1f981cd0356095408541d780b604740468149039a08d40e6848107c2075c150c2ed06961af420c41d78fbe4c440fa81d70f561ab42b88bc2846b22d4059823506ae4a5c15081fd05760aaa150c0b31002020c12782a085570d5c3c080b3116a006440685f71c52253a12bc5fd10b607ac8614255a622075c3ef87ab03d615c486141d7a62222d400c857b069e075c4008076835720e446e819b8d1e1824313802b033504760a488b5011a016c0e685ff0efe421c0d586bd023a1f7c811849f0316202c3b2907f0a22154426b88cd07dd04760e686bd210e0c1c304838d082a0e0c12a818b0eca35d46f9851f0a3a24f408e88ac84ab22d4059902306ae4a5c40081fd1a9106ae0a481cd011a016c092c125029211d40e68b5b03ee1dfc45a83e10356461c8f2840f0f6a12dc24f83551a0236bc747825509ee1cf20d5d087116a120416e86bd0fbe339c24f41258efe0aac8438529116a04948f287b504ae3d92092c48107c2237416e408d819e023409281ab00b60d341ae838d068a0d441f68363207231d4184845121fa3c1c107815f1df50d761a6808d00b6073438c8839074e26d41ae43a780120d36046805b02920f4c547815b0daa073484383a6811b016c0a4808d136a0d14547834d152a018e347957d135e3e34031888c869b07348438142811b052402d81cd07a200241f984a100121dfc18388cd011a0d341a144a1a10e00241f943d19072056c1e881cd210e0f4a20dc763154d0c4e7c6851d06250fc6444888d084243f4740412580b604940a183f107e72dd413243f180120f4e5ba8aa686bb2a442328bcd25e21a4c1ae8b1287a326e42c08aa8826b1c3c7408086824b04940a481cd210e016c36a8135027b0fb44d7412582920734843877f00b60aac1f9808d811a0d8c00483071db60e0a046c9651ec901e645a843b172a2dc202dc149039a023409e83731542016c56383930b55016e02d813d154202340a481cd05322c249ab80790e1e2a2c5ec8ae505322c2409287190a522334161c2c314e50d8628084f7252e430ca078173144605ea161c6070e1e35d463c8c6d0f320d941b3859909821c7213eca150f3104f6046805b0292073409e89b5152a0d1416790ff243a07a45488fdd1f9210a444587c701a62a720f4c3e109020a6454e8079069629da09ec08d07c2016c0a481cd05860f4409e838d06a20c1c1c18f8d0e1e326c1b283671fba48140e98a37012a1d945f88927066504f636a87191072)) (q (ReplayFast.packedGroup 6 0x2cc378809f0d5a02c201cc273002a276454f80770daa120400d871900122acc06c8a7101ee23740748581222e4dcc7c6957d18f203ec08087630a3600e2080c4ed11b6259c09b89172b2103ee25e851d20221924356810d10f609ac79140f7802a03645388a9f0012006c2408f8d01e203ce0a2882b1ec903c600a8ab300ee12048438b9b2a2e2b549a0894b11522c1c606857b0032027c18086ad177e229a076c3dd03fe32a47e9843b01e5036606c8121002a2a7c0048ab3003609cc03b86d500ba4dcca8b8ad51f1a4d044a5864901e204344158bb91e45036600a8a9f0012006c03b86511752545c059cad5156612042388c410d5a1b145ba80eb013e2c1a058ce2b1146303400c880b2881023e363846d114d01de02d80151162005404784810162084c0c3807722aa4e349e88be51e5218145418a6b11461b146eb86c7127a2efc6fb849106221ea40494077811e084c0c3801509022be4a50819100ee1ba457140b1802a023c39f8273002a023c24080b1001245549c693d117ca3ca430288a3011a1b143638529177e0c44049874b10fe37da058c01b011e00542408af900120644559934b1c56228c374818f148e3fb2047c015011e14e2057c0091565023e0478015015e25dc45840af802a023c0c38481015e2a644e68f2915f2181454188a3174e1b1c3628bbf1d82098c81d91551bae1d3c297893d1bee024a057c0af024212040588be5002a10749a58924816304842408b4f17ca01de00a801b269638ac451880b00ed02be00a808f17ca5282047c0151162016c00a82730902023c05783e1016227347948af90c0a2f8c04686c70d8a14a47cc9155271a23745df9117012502c602d80af07c2023c00a8273024212040589517169e0234405941b271a01dc18a88dd0d323142058c4811f321ba446e40af811e048424080af1f320b2a057c00904ad023e00a8481000205dc02d80090322157c35a8c891c5614d4405818f02f205ec2bf83b509aa071c2e986d0811b4e3445181bd26961bdc0fc80d680ef11c46cd82c100e21fa4282857705e616b2038c5152185017e00a8bd3222e3ca457c860525f64554049816080b714e400ac05b075e023402f8aa100e229cc1db83b315162b1c1ab88b500ee059c0598781180a22d4400846103fa00544554077811a017c550805b00e229cc1d98ac7076e2a2c581808f15ae346402d83af116a0d5c05a8aa106e64c440048ab508e203b43f18076811f0004550805b14e60ecc56388b5076e2a2c1ab91d10c9e1e14058805b075e22d41ab80b503a101c602f8aa106e6023402d807121122b1c545808f015e16ac57289dd06e620e4004858107262ad2057c1430f021f7c5758b1901ee33d2047c05f1542016c0389089151602340008b03024e2b5c68c805f00b60234550807121122a2c00081270ca20dcc5638009156a0674775813e80e3017c02d83af011a01c404780af1c8a036408c8ad70ece146c07d88a9161103ee5728aa113ba0dcc41c80090b020a6455a40d9916a07fc98086511a1a3b1c0ab8019020217dc3818801278902be466808c80e3023445a805f15420dcc00085a3170d017e046805b075e03ec109805f06ae22d4038816701661e0409c80ed171e118c25c84b308c207f412e90232b6101c602d83af011a03ec02f88b504260d5c05a80d914be0d144da800115363f8c10481f1267e327403886ad0d7a1b1c5a6918f030a0b4c70a8c0d067e02bc148811e80e31b5402d883919222a740388a930a36252c5c98d8c81f7036404686d500b620e409080fb002239fc1df813303562a4c28d8763129607b43628fdd01e104ce02d80fb00220efc73f812101b2023436a883900022a6c10481271526146c4a581ed0d8a4cfc07841278ca2069207dc12101b20d144da808d0daa016c41c808f02321d9407d8127059e2a541d48f8d21fe07a490e8a8f21fa287448381330d5a478c549851b2412532c5d58a1118e606cc13f841f06d64e4c1fa413381b20234451916907c64632093c8b50242421c54994b703d903ee04688b5000252dc06c808d024207b44668a9281b3023402d89770b52023c45a8357075e036405981bb01db11c409340d980b60eec4bb85a9011e0004536861b0e0e1d5c1dd89ad06860ebc45a897706ae02d436a81bb19c60df42388a6f0f6a4c4403b408f916a0d5c88281ff115600542fb878100021944382408d811a2bec0478a731542016c1d98ac706e6002455a80d91331023e0468afb15420dcc02d80ed011e42249918375151603ec048408f81da023499e8afb011e2b5c099818713322ad40fa8cd315c904ce57d8999049e0b44572408f81da023499e8afb06e6016c1d7808f030e2ad423888651a522b94110858a811f14a42408719024220e41398f99011e0f24572825f128e258c3be8c7705a22c22076c121011a4cf457d8aa113ba0dcc02d8b030e0e03b456b87590a362664622880b026605548448a8b1a62002455a8585114e4e5423182f682ab2bec02d8481079209cc0c38371156904ce2cf894281db2c0c99e8afb154227741b980ed0b422b1a076cb030e0e000457d8aa106e6016c11a8119030e1d6c55a80d904ee0df206cc4810322078a046c05b075e20e404c808d136a2a6435a80d9153603b41098a5f06ae1e04099805915260a9428d87631296) (q (ReplayFast.packedGroup 6 0x54bc40a875d062e02cc518833b24a9017e00085a900361c6400a89d900d2207c45186bd0709017600a800100be08642d4801b00b6421c02e405f800216a400d87190c36016c36a801504e6421ca8b800900ba109c62f8b2d10d213942ce8b4b08ce017c8aa881501670c5c5188df710fe0d943238c9d21b1017e21384e500d22b5440f8a2880bb0054000805b158a2a9412a8ab9057a2e9c892894b08c6036202dc11900b6017c02e8133023d026619d807b816642d403d405f802a22c202ec0150002026402e801b00be2be479e8be30d5a2ba202fc0010132006c00a938d08c61ad463585231475017600a812100b603ac02f852900ba22c4099c015000202649909155026644945fe87cf157e0c9456e40eb802a22c430d800101320054090813900ba03ac8cb91550276273455f8f2916ea0cec85b8c5f24aa3a4a09dc0150002322435a831b1ea20f1c52a4139800202647cc801a80bf00544588001002a017c1188c890d323fb202fc05f15b904ce6448b351fd9047e000801515f22b148bc8ae281d7017400a9517232e00044a581ad2a5e035a02ec015269607b456a4001802a00045868f3d00022a8400a8b0d0b1e2ad4209811f00ba2b5c9cb8071010b1fa42bb8c0d194501760008aa1002a2c34042858f0826047c2408133161201743b0912501d501760008b09002a0dcc4af852915ca2c3440a871915420174161413380022a8400a858f156a104c08f812700e34a5c03882c1281d049e3f48338813f10e470840858002005458688150826047c55080851516027c584867f17dd033e356827c813f00040678015161a205479e88a30d5a11c404f40858002033c00a8413161a20548438ad7010a3cf445186ad0cfa05cc81892410c722c242828127010502169cb8085024f1fac17f411f8002046600a8d8e8203205481f40f788da1b3a059c0f7009a02ccacb888d0326065c3ca40ed94e226bc30886bd0d7e2f7c08040b3a24a013407680b3142238ec50e88a509220622059c6c7016504061ef8bbe81f743fc0b040f78fa20cdc44582e512fd03b63e785e3111216643b640e9a65e23aa059cfe5114d02be61289c480ef2f7450e9079142100e695182fd1d7100060598039000200541dc40018072000400a828900ee111426988a31e7a44940de83e105121d7424080ae800300e41a2800106860eec00a828902b609cc00d875d00ee1b5424084451146229487e81bd224a03cc4748265126225cc84380ed060e44b42f44001800202ce1f0801500720a243ae80770902111445188a5037a1af489280af81d602ca000c01500720ee401c8001015e0054144875d00ee01741328c4712963cf42699125016702cc1c14001802a00e40da8445000239cc132400180720054144800100ee0d140578445009606d43ae813b07c208dc1c18f3d01d102be01c815b015e0054144807704e601740798264815f00e40da8707068a0d8c00a8289088a220c025c75d08ba18f44514039815e01dc01c875d002a001454e804b1ef62f8c79e86c70d8a02cc452404b80ee02bc00a844d0072001454e804b151e03ec10981ff01ee3cf43288015089a3e646068a930f1a180c711874681ef26d407b8a9481f726d413980f315260174843830f01ef3e346198be281e71d744a590fd01ad02be01c8f3d015d03b6a4c8163109103a61c48c0d17760ae2057c04b015e0eec4bb8039075e01dc002852b01da01dc238800114da2bfc04f81ff07121ab41a3874700e22eec56840af809600e43ae8077002a20540578be30d8e1b144bb8481001206ec02e88a5154e07e45df40af80124e12025c0150096467c025803900ee2e9c00a81711ef6228c0de8005153a02bc36280b388c60f8424080b3177e3ed43da8c0d296a00642bb81792185012e01c8f3d01e600e4057801b00ee00545d38815000a1d741f087190daa120402580e917fa205445181bd0eba03c46fb887f06ce3e346eb823881e3205445181bd22aa024c50887cf1f1a3ed45df4093902a228c0de895308de0c44a4b809281d345543ae8a7f1362445c8a28dd701e1012e40a88a3037a1ab4231804b01d2027c84389d515a629bc9a48f8d1bae40546e640f380ee00e400d80ed015d03c647288e1123e090464d8713094608ec1c340ed974e205445181bd000a09cc8aa875d07c21b5424080e911ba2f4c058893312a6058c23786c5048a43fc03d40e9902a228c0de86ad08c6027c8438ad326920c4406b40b1a2aa451488b8a10815f006c01c8077002a02bc4da8171151e3dec5d388a308c611b423586c51bae131454a90871526146c6228dcd0e9e1c4c086875104be53ac1d640af807201dc36a84810eba00248aa8bc5224a20545d388a30d8e2efc24883110c8e1d3c43f851b1bee01ea01cc481002a2a7c01c8977151202bc00d83e1016229c41a58f8d160e03cc00a80771f1a11c41f0848101e24dcc8f480d9871202ce1f0830128822efc69a40b1802a2a7c01c8977015e0f8400d8a8913b201dc24081ff01622b8c2c0834b160e1b4c21d84391fa6303465240b1802a2a7c4bb801b00ee012e32881ff17921b4a01cc015153e01dc2408039077629c4025805d2a2e2b540048ab31f1a2dd407580ed160d012e00a8a9f00720eec53889d900ee1b540008b151602186c3288ce300122c1c55984710096) (ReplayFast.packedGroup 6 0x4dc55490ff2afa120410f89b902722acc5d3804b1422024a09cc0010902087c556809b14f20d2c55883e326ce1ab48da91ac826f3e3409b80010daa014c2409087154e523428d894b14c204e45598815174e070c3a74139800220e404d832914f104de240949f17c61024559405380021d943ae8a7901362aca025c815236500de01b8053071a056c0da835107da1c1c5d382891da2349409e86ad0846202c20a804b01df00040e3857f0aee261c93687e51e920272029c03700a6508c5d3942313a22abc56080d101de4fc208ccba7179a0344077cb13171e016e8f9859d1d41014e01b87070eae30d40f8933f00a6016c047886f20ea034455d405b954a4da45549211240a3f22029c001006e1d5c3838c9d267e07c461a915900a606540e681190f7e023c50e886f125610844468197031a064c02d948d01a2298c098810f01de220432082b507f208545ff40ef8e0e220c408821b146e0fdc3a488a10c89034623292f080b72afc0a592f080a7000430d80370eae1c1c64e933f03e230d48ac8aa500b64814476886f12c210ac446869f032e49540c98aad291a298409b8795050209ec39590630ac500de02981b50e0e056c1c6803700970c1c241803b910620443ab8707193a0dac90e958321fa074c17880ee806f000402981b50eae1c1c64e80cd006e0fcc7b2864f082a1114428803a806f014c0da87570e0e3274066815b21fa023c476838d006e11141448dd70096220c408823c806f22d40868415006e0922066c00102b6023c87e83cb1cde06d4383838d0506108c1bb8cb50ad2228c70a880b01a218446f988831022147406640d180020f2c07d80a11dfa4db2034c0010c9e0e02029c00109020f2c0298aaf13a201a456f86e900c6181c57a8f8d20ea43f40478161098a0b5420f80d11602222c57f91b50f6a04e4ac9808311561b244a74139916a15dc3d585ad26221b8c28586cb03ee0ec450f406980a62abc09c8b7515a2120409d864f0d7a2744451806926aa45bc01dc8b5007504ee00a86bd13a22bd4344890e827300041e58e6f00a62abc240813921fa3e340478a19130a04fc0aa813b1601055e327885082ab00040028be315fe1ab40e3857f0aee4b44936413f88c605549ad413b80021b5430d83cb02ae564c444888b0b1210843524139802a27445578af526663224405882910564d548b78e151b16243c047869d283e0b54641410d8002303445583cb1cde385409f40fb82760002029c7570e0e07c461a81390a564cfc02980fb087a4dcc83a816081f700043ab870703e24cfc0e680fb22b2065408c8863023e46d41ab8355021a050e83a808f10dd04360ca875722b21c1c0f881cd02321efc3da8c9d267e29fc0478b4d143a0614210892b010622342bb818d0b5a1eac26b880b20c203bc15a40fb95ba4bec07d405380021d5c61a819522b21c1c0f881cd0232218c3da8c9d267e0f2c029948d181a05540ab84df011e2d34210888d032e064c098810d021e0eb40a194b50aee02820abc00110c630341e5811f2b260d3c2bb8c9480a700040ca87070eae327499f91590a560f2c0478b4d11da286421088d912f622342f68197032605540298acf1bce52ca029c0010a5238145358131026e04340878053075a09cc0a1415588c622ac22b88a68287097c8b98d79041628da09cc001079612042af89b910721c1c3ab9159242e07c4558933f193a04e40a1936901f62aa20a1c001079612047378e150fea29840a28c0d115604feac9813b8aee268462d413993722ab4a4f8be91b160a145df4133802a461c45f9184823f00048da88b5079602d43da8863262221da08cc7570e0e07c4444888b24f610847c384e1141a187424b40f1895a2ab42018aa517d631fa075d33127e102ce000824d048614fa058c195158101a659d8069082e2f345898465091a123c34a869323e6284452c40698002065456088511601018661a8aad155e29848f0915929fe3acc91381e517d623a4218405f8d122a5a02ec001242e2bdc0f881cc80b7157c4dc8aaf107200f200dc9bd15822a9455f87571fbd00561b780008013484442081608003002400d8ae500120dcc0008ac7002a2c3440a8aa113ba02c4a9789b7224a287200dc009002a2c3440a841300b600041c580150002228c7b286ad210e071c33e915f2a2a1bea004c0150002006c004838d0ad60d141a88289088a0c1c3ae8ba7114606f423384831f1a09d46eb81dc802306f41c6806f142229444c98a1d19f21f7424440098036005400080090b5200444da8171153e3dec54a8ee91f1a451412c88a48013006c02f806100b61b548aa88150eba2e9c4518009084e317c5968fdd09ca1674034921101620c94310805c80132e9c3ae8009000226f455d90ff01e1018602d86d5002a00044ec8ac515c6109c7c6957d035e317a02fc015000226d40b88a91153e3dec54a8ee9174e119c8a2921100c1017664e90b70e2e420a00dc05b002a000402e856b0512111400d8ba711460fb435686bd210e10340e3867d1b1230341c4857f02e607ac8db887b085e399a02ec01500ba2a7c0028a9d1ef60004548805b174e228c23184650d5a2a3c8cf81c7181a0e2433e857f28820b1c0b9887b0f46399c217823e80bb186c02d86d5000216a402e842700be455462f8b2d09ca1674034c42710d2))))) (q (q (q (ReplayFast.packedGroup 6 0x26e40858aa8803f2a944de8abb092618244468889083e108475083fd1e0e03dc87e815f07d6007c476401d806e1f7c3c7883900121c646948f07003a56347ee8a19132603f40dd8b1300ca019c3ec40fd8fbe34a41e9401d801200a412a4009803a00a401b871901fa2ff42128009037607420f4c0010ea61d943ae95571511074683a8ac5174e451483281afa24a28ca004caa526d22acc7ee800881fb000401b8029003a0e2c63586ad01fa421ca4681c70cfa457c0c1d3c30e0103f69a58815281500760008029003a1d8c0c1841b01fa07a20c1c01d0eca1d4c0e88029006e05a40638a7b14f24d7c69240c7aaae000200ec00103a2018c41c8029006e1c645fe801d187e05a40d78121030606ec87e8ab915763e34047851b2996423c87f8c73012a23a450680c9018e24bc20f90d103af0fe410e888a83071b540148aa526ce4da455492051fba48443628fc90233238c94a920a803b018c01480370e320464a1e8f8d103e1c3c63b8b8f0d8e468c6eb83111432007487f89711d0215943cc4169800217fc3bf87df024e3eac34185d70e7613dc041824b01f230340b480190306075a0f4d1411a4a2ae208cd42f15622b0c4ea811883a300a401b806306ea07420eecc490001074600084ad28161ed4405881f288630fc3d687ab04064bf43bf8ff68387151400040638002018ca468037210e20e480d8029006e1c6419081afa7a21b540d790fd037629ec5318ab91f1a023c28d89d28377119408c41af8daa2a9453c8a61154e48147ee804d0a36028e7c68baa80c700dc01483752816202c40f8165288500a601480630146067e2228f64831f349c14140a38052018c01b80a3031e05c41f9418f860e0a0c64b82be814700dc009802900c60a0c3588037031e18442084063800200a40ad803701461114144875d00c6228c5d386ad08c611ac1e5842309062f7c4fb8dd71272067c1c1814b02f24adc6a3936d04ca07f49fa9521045203cc1a1832d12fd067e38784431ae905e60008127256e351c8e6819f0cf9018e01480a3006e05e48438063049105e601485390147000401b802900a6028c8da817104ca120c8d040a38002026c049820680ef1a3c66891cc80c700041e58e6f0352351a029c17902c500a601480770146014c01b81af17fa2cec0318ae2835f00041e58e6f1a8e266c0d4c50501021fa4045819c829701fc0d44029800201dc0518053006e0f2c014814b00fe01f422593f5239a49640d6c83301f206b42bf89a0835b2bbc71541ab800215fc66b414b800200dc02980a300ee00a46a3858902962ff40d281a9827615dc0d48fd3296906a605286c9204a07220d2d517283650749e7939120ca41d46ec8a32829700a409385f92836052c3da85a51b5600040e48c27021237048e6414b800217e42808127005254c42d6856f0ae6149c14985510ea6000405e941b1c564e44356846d184e2ff40a591cd081e1b140d28a89160e41840e941a59bda1314570402980021b5430d9087291a00a46a385890a0a4f440ce87b51112222c20f8f86833b00047ed82010e8101de051848100ee3d947948b4f1f6e017a03bc00101460dec0298037079604fc6a3807717fa038c7e9813b0aee1eac963916d1cae4eac0e440e39c564d2c002886115ed01de0008589271a11ac236861b0a0a52cc7cc93d1016e1ed47e9888b1c56108420f934b00ee28c444440b78002141431c8631181e54c42a6826f0139028e01b80b7033a0694000819d116a46d40b880a3000201fc03e81fd0f3d028e000819d02e246d41e588b51002351c05191ad0d5a228c40588710e6a0e641ca80db01c6461409081ed1595028e0008d47100206740b891b5013654c40518611235a16b4356855d114619b4347913c814700048da83cb235a16b42ba85cf1156197c05180451d6905c600091b50796026c3bf816700ae05c403f844b28ae564c27b88ab0a4215520d2c0370027000445a83cb236a39bc4008d470a0a54c431c85ad013a15b43a088ab072212d425981f7002506764d78f651142058c000809b0902024c308953f291e309402f418f80020f2c737953c816f000401b809b016e0c840c78191830e05c20c7c001006e026c190818d82c6024a014c00103fa112c08281a90c7206fc014418993e6000205bc001006e02dc45a91b502f2061c4008171235a1ab436486cb114622ac00c880b069e0c9c191832a830f000445a83cb00fe07f4ac98b95115505c6000809b02ce015c0b8877f236a22d44008d4716d6127c280834f0b2a16b42e6883682f300048da83cb1cde20046a385052a6216b46918638816f00041e580370136014c24081630126391432b80b70fbe01cc92c816b00fa112c93491cd0afe03e20b5c0010276351a039c00100e605aa05bd02117a602da0b5c0011a8e0f2c09d857713424b1a05bc19b0d320fc40b540938efe059c32c8057149e00040b380570efe0f2c95b8d4726da515c27b855b016e024c39c417180020f2c3bf91bb0d063eac112808309ee4adc9b7416780020f2c3bf8b3c82c700041e58e6f1002351c2828d29296505562bf88fe8297042433e413f80020f2c03e844b1aee47ec9d7413b81023f4c2bb9268827301f4a684137872a0002049c8670221017e00a805e80a700542408037026e2aa4abe805323ca233c8c3405380a6) (ReplayFast.packedGroup 6 0xd0c1e1818b013606d4383875706ae056c1c683af017e22d405a902323a21ed44059311070603341838483055e1c1c0abc1ef0d8a2d640ab41ef8e0e191428f851d02af220c393879906d60da462140cd82ae000205fc00100ba00240ca83430786062c04d81b50e0e0e34240883905063acc06680bf060d0336000805d050600240ca83430786062c04d8eb30199065602e8009075e065413281ef16ea08ba0f7c05d032a06ae09082aa832b20e40b388cd036a1c1c1c684810506057c1838eb3017f108c05f8be882bf2304000405d82be07bc41c8009032a0174308823907861af4729405d835607bc0ca800902be01740098215046d065600481ef0356015c0af805d107205c4941823b186a00dc1e18a85032a29e211dc001116a463c03480231cc21aac95b937f239906ae000805d02be20e409087f5035608e65fe83a9074506ae466805c82bf00040f7805d00120ebc8da818702be0c8411c8235035620049b1880b1b5646b20d5c001236a22d43c5811f035508e600483af045e004c11b8013186a186c1d7822f0daa043427489cb1402010c445415f801207bc1d7805d045e05c4118823502be08de54283c314d908d6000822f030e22d41a78355043e020c50f81bb094a00642b794530391057e00a9283046230d445a86d500120ebc08f80b51112222c0cc840f020e12cc30e86a108c611dc45588a5043e16d44e5815f26be07c4441881107860dac18242318002193c03486310c6a13fc9bf422f800246d445a81ff26021c0410fc6c9095d08563ab83d3186a06520f7c05d03de000404d8357023e22d4445840f1a861eba0f7c05d0002026c1ab811f236a22d40f7821f1116103c8d682150f5d087e0009023116a01cc2d28dc10f5e302c45541ab9116103c0d54073830e01ca10ac6c9115507be0008009075e07bc04d8357023e1b5430d82210142542c2c48c351112222c7c3841f05ca32f455741ef86ae07fc16f41ab90f247c42594107986a378c021407380024adc29d405d8902002402e8073020e063468d8163969e017c1e189b0820f4a0c61a805f01772bd40ca8aac80e7000402e809b06ae09cc240807315ea2ab44e687070eae184435e8883114e3e34408836b08da11ac0f74073845e017c3a98c3480bb0004083848100120ebc02e816300e6086492c809301760f0c278409380021f7c0b5844b072e06ac07c4073820e01740b180930cae3914240812100e6066c05dc6b5124a228c34c913c80bb041c2408009250630d405d821900ba087c03683c31fbe2a1202ec0010012041c05d8219250630d41d78e6f042a03ec4e5815f00da01741e18a84842b000473792b726da020c1cb8355048e044404e8579134102ee0839283186a087405d92fb15ba2bd4556921d20ea046e7e8886e8177041c10e848100120ebc10f8215046201fc04087e30aee399466693110176046c254423180024adc118857f072a2514a68421d800200242659561081e4adc903888b0f6a333413b4107800200241d7809b020e2bd455689cd0eae3f44047886f20ea2b7410e8116820f000404d8357090200241d781e7022e087c10a810700fe02043f18577131249a2083c001256e08c42bf857d11560e5c25883fb1aee041c31b42159d660852118c001256e26841cb41178002088432e81172965088600080a106ae1e1427f86390c6208841c8838f053e1504135809d0ae61352110c001014213fc31c845319b9079e00a82730902002409083c51282252448a821d043e37ec83b81e717f243f4474421d8002011c2659561081e1124121888b29661ed4431905d24d101b66fd9077135a29b4759806c81f7385407d421b8efe369a10cca83078629aa10bc5f5105a21d210ac86320ee280444586991cba1a7420f8dfb138a283451989c8842743fc0f54039ab1a00e20f5c60702c101de00081eb230e103c03b41f583d62e240fa420b83ea2d3c4e6420980023fd431c41f9802a1dac4318f4f28de52744c781f8840f02840004201a32200020f5c9c503d5054e347815283f3139c62a41f7950200020f5c1eb155107d602f8aad16762be20f5cb3b15c5074604188ff15dd06ee45a81f70d96287a0afc001156229e45578771242d05660008aa90d1e461c4a88cac827b1a3c3e88888821700048fd936b239a1e341258aeb013903f64ec83a915c503de0ac8af881a313bc183406780021e04a7c40658c7213f44ce4063a5f2000201bc3a914cd00a6a468000803b07c46094009805200241f684d3003a0024014813c803b002401483ed02b600dc00e8001060e20e41a8805b03161d945c790fd1da234945f683831016362465787ab084615dc35a808f02d2099428785072996274ca9880bd18e5016e3c080c6803b002401483ed06a2056c01b80011072406c0c58765171e43f47688bed07063624694842304ca143c35a808f291a274c1a14009803a002401480370e32016c0318465174e27640dd406393722acc3ae8ba705fa3ba4233831680b72a944de8b3b1589007e19a82e7051500760048029006e0074031805b003e00dc0148009003a018c032805b80022a944de8ac309260fc43b2923114f5007e23280d116262f347838b8f01ee43f48f9859d2841007641c8009005200dc38c878f003a007c0328465082e03448c38b13179a271402d40658012)) (q (ReplayFast.packedGroup 6 0x2fa01dc00100ee023c004808d025602bc05383af016e496400d80f300762ff48329075228a2cec03e814b035e4e42095ca7f0786299a03ec0011a8e4adc03e81ad239902be0048a61078629e2053c0090036023403b80f30076023c2408219057602bc4304077803601dc05b80e30a7215a435e814b0236092203bc0b701c6029c0478077003600241d7812b17fa046c59d8158823717e408d412b816e038c053808f00ee17e4090801b13b22b8c1d4811b8296506c6d58c2681c7000409c8d46814f000405b808f0902006c1bd813f1a8e02042c4811b17fa029c15d80e31fa62cec65540a7811a006c05385af06b6006c1bd808f00120ebc5fe938d08c612cc207888b111a1f44201846d1466131483b8adc82372b8c3748af881e729c41e18a88816f023c018c01b0abe10f45fe8030814305dc21e86b50dd215a2047c001011a00241d7808f00ae00ec73780a11a8e02dc070801b0ef614142c4878d03524f94a0d93911c565074236846b20ca111c445848908420f94a2a942081c3000432785f90d5601a47d08e6104964dd49b540b78002028400483af1cde351c28294b300020284004801b011a023c10c83af1cde351c01d848102c602dc7e981da81430234004808f003600eca1583c31409023e046801b00120ebc0af8e45014214e4000801b011a00241d7815f1c8a0284047837b0f1a132c09f8ec31fb5028600081ff18c5023e00d85390242006c240808d04160872046c00104e6006c047808d02b60a24079854504c9023600080a1011e47ec95b808d0a8a01de2c4801b00ee052c5fe81a527c90286000808f23f64adc225840f011a09cc00d90870a0a06743da888b02b609940798288811f006c2af8b15014210f461a80318c0e023c01881b4811f43fc58a8c351bb2023c262811b1601028600080090036023458a83af1cde0284040808b0256000400d8b150142023400483af1cde020404587870abe038402c86e7164230d430d86d5093604eca0d89cb08024c9c44893a91eca010a09dcb75000202842bb81c70662087c376909481c3000400a827309020484a4683c5087a03844a4412b888a143c22e40e19bb2023c87e8094811b0004095801b06f609cc2408009075e050ca8b814d23f604fc95b865d01c249640468445283607d409d40e18a0a03840ce414d800204ac0a1801b2a2e0164139848102ee1e1c373808d0cba1114374843d164202820a1c0010a8a000400d8481162a05dc61a81430d6a38ac2b486e9087a028427f85770615050e358805f0ad104ae000801b008e545c0908273025647ec80f840f05560234794911f1fd904ae000801b008e04840bb81e70555044e00085a7296503fe8d3800080bb0ea402f8adc8077062c1e1834280631c1c01d401b80ba002400d80310c3e00a405d80010012187c1d7812b02261d4c190876523764ecc1128a7b14f2020c07f81fb02a22674a7e821a8227002430f812b024220e45fe8f8d029a0efc7ee8a7f02260ea40a18a7c829b00247c68bfd0c3e04ac09086d510722a9455d8a7b21fa023c1d4860721fe02544718a1d125e242c0a18ab90a36532c9048bab18e606cc508827f06d6107c0eb874c828700043bf85ff0caa08940b493b3287a020c3568fc482572ff40048f8d02560efc9028fdd14f229fc5428a1d162643fc01a412b9f1a2a945608abb1fa243f4047915921fe3ae2075c3bf14fd00c6000801b00ba00241d7827300620d441e08343291a1d0c031830704ca143c0da950b1f1a252c8a88707001500c602e8009075e00c4075812b0eae018c024412b80120ebc0318bfd001204ac1e08aa515822aec7e8814282572ff45308a6314da299c7e8812a81d7000401882730036017441c8009075e04843a180632a162ff40758fdd029a2b7c5688dd9022505367ee8707193a0534089c6d5240a044a0a6d4ff17fa2b2c095d0ff01e3481443740eb957200545528ac115761c1c5c1898f1fa241d4ac7886f1dc628cc007820f114e06dc5ae40318002006c02e8009291a406c01880b18eae012653683c1158100c6000800900ba006ca46901b009230d401883c101622a92024c00100120ebc80d948d04e6008c0c086d51072002402483c11fba298404781b08093000436a883900120ebc5528ac114c643f404792171f1a146c7398bab09e6202c09594f701dd008e000948d0c9e0e04024826b0486022c1a9829e80370174004801b004602ee1a883bf0315008e02e801b0042008a036ca7b150633cc53f40658f561eb410185770afa180497e4023801223f455f86e91575008600080090c3e0ebc08184cb2ac20be40dc8d7700423e649638e4500ca0532010c0010012187c26583bd02060ebc5e580230a11006e02e801b05060fb45f4401b80ba00241d7806d000203ac02e800920360184a858e0500360f040104061800230d403080bb25a6132a075c05d00120ebc0ca806d80da018c3ab80ea80db000402e940b00da207c0758c3f288501b62568bfd0e0e1f543e991e1193a03c40e68add25f600ea030c00900360f04030806d14d50656000805d0012406c05f801b078229847578a6a817f000470284cb2ac20ef412684550105017600483af00ba06541a183c3031607bc13280bf16ea00041ab88b5016a46d40c38249042b4c4470a887683df000402e8009032a) (q (ReplayFast.packedGroup 6 0x840788003036a007405d818b0756030c03a40ad8daa0e3400480d30706326474d80ac818714a4183800306a2048400483e109063f743838bdf243a23a447695831106235402880c301e644e40648c7281870054183838d0a1a330c06184e1141223bc108828681e73f7450e893b12561b5400483e10d52034c0cc81930706105424a906116fa273a03ac02101e20c1c141800300e903c6014802100aa06aa010c021003a20e40788029027503c600083cf003a044c4d28021000603cc5fe86d5001203c406988631116066408386a10256000400a840f00120f8430e947504520b941ce8c1301b6464c5698dd9243a37c2078c0f10011044e0a1801d10720024089813ba506000c090814d0bd60ea444689af15762b7c21484690275053634784930d26271453f8adf112e4c5418b4113822600020a1c0550042007400180bf801202fc078c88d1402103c0f0917700ed02fe9418c350daa002406988631116066408386a1017e032e4e58ac115fe10a403e40bf802a4a0c431888b139630d400483e103e203c46094021800620e40908021019602fc00e8021027b000408195610996481c207888b0f6a218c3d886388197000400e8021134a04f41e780ca827b0074079c001020600241e784cb1796103c04782c48043007401080f2827710ac4374021907204ec0a9800302424a0c01080ae827700040048113899617148de40f3803a4a0c00083cf00aa032e02e80f2816f1ba455f40af986a2aec53f8adf15ba489c98a889726c202dc43740559c0a000200ec055003a02bc0658001291a0c1c30486bd0821032e0008743015f007409082ab015e007602a801d01960004a468839024208e2065c01d01571d0c000401d803a000c1ba80551072048405580bf82a6008405f40ab80020024ab084cb081e46f44458113111a1ed43448269101602aa010c60900410076000805500063814294827310720484065801c80ab002402a81b50272034c1c1813b0012034c124413b84b6144417d4139835602be000828300063814183807586a220e4115405580ea0154a8580ae82572b0457f8ad1240a10a430385171be1041e7548adf0346010a057c0010012034ca4686d504e602ba02ac00100ea523402a87850caa17fc12d855b099e116c73081c6815f0054431888b140206644e59327020e3e4439481f118d2187439184c915a5023e00081e1011d01d6000807507b60024057950b00ba0004079ca012662485c21940eb8002090c6a7405d801207848bb805d00ed02fea858c3515762b7c5658add1bc653fc9b0958f244e47845a680b797d624da057c0010206132c2db91bd06da18e469e84f902f5029e04f8a00811f0b248a391bd0fc6333203ac001000638143c2852904e620e4353801d011e027c1ba80751401027e3ab933080eb00240f08075000200248de85fb001207843f1857710e23cb40e4408f800630d402e80771ac628044e5843326621a840f8807d993a2b3203bc00903c201d6203846308fa229c00c86ad04f101760008009081e46f41b6860c803b2aec4e28adf15ba1ad401e88a722b2121c23484670a25000e00083d9001210dc00e839701b655548b1805d060e01d403e9229000501d602e801d02ce0fcc03b405d8002002421b801d2aaa48a4000805d00fa002421b916307b212040908153169e01d203ec00107b2002421b801d072e3c4c07a807d03fe2e6c435857b003223ec899407d80020f640048437003a0e5c78980f527625554040839506f64ebc63281f3259200642598a2b13f90176000801d07b200249d88437072e3c4c07a84fb01b6458c240812110721fcc03b805d03fe22d42fe8295004e15b42d6405d80ba46144e24077803a00240b380011e260f6421b83972762020407a84fb0ae61354a078cdf0a4900760008009003a48a403b401d80fa0074000804704ca06d42228e7280fb000400e80470012458c46e8481024201f407e868f0c1200241f08d030c4a274456884e3027a04ca03ec001002a0074023876b0012458c46e827309020f8403e886314024ea475486a30d42304c0fc82e5236651d4580407d801201dc0ff8001086e30e41c440778002002424091630142007603b801d00f902360008009086e0784604407d800200248b1830709020f8491484231f1a332445181d9114d0076000800900ee0f648b18437090211c49149283003a027c6d789da803b005461a800907c2218c50089cb11164cc47f38199003901de000800922c6011c21b83d9063e237441c81210356032c60481e110c6329c0cd403ba4620002018c75715bd0086312802f0751006e000921311150026004803b006201dc010808d003601f405d81e9102a2f8c5fe86c70d8a13148a2804b114a096455240778012006c01d803100ed02360758aba80fb2b141df8a8880ef02ec25f83bf1409008601d80210063000401d801b00120ebc018807d00ee094487891fb077a069c0dc91c305ea023402c95170a0e0a747c2825f18ee13ca046c0010a8a01da03ec001001200ec01883af00ee0944878854523f610b476b810500b2027480381b880ef002401d80310036018625f83c109bd00c6000803b00360184018825121e2559c21680db0e82135c9ef842518d618a435685d0806300c4030c001024200ec00d901f291a38143b582ab00c2) (ReplayFast.packedGroup 6 0x1d41e089ad0d7a07b40c08023063229aa01fc03b00a201d461a88630f1e03c4139803d0c221af45ba803f15a2008c57a4075800600241f08a6315823c1c030d1e102890146431800903de1ed4001815302320d5c129820701ca0a0427c85750a8e13545b68c09023e43ba01dc8630f6a09cc0018009003a2c0401d806113b200f4562403b82a60464129820703fe03941408cab236e0b6427c8e62803b002400180d303de0db40f081af040e020c20381050389000e03f803b0006007402880bb00a200ec03a801d0512000c1a8826f04ca3d9c139894b01ad01d601d81b500a20074144800306a201d42418bdf2a5e48144768b99015a02ee222844e815b09cc028803b003a111490c8cbd041a099a028c03b003a067c01d87b500a202b4183800904fe0074144800306a202ec0c5952f1bb2481450c897b0076162400e828900060d442228569216e108c35a80850bd214a420640bb80761ed402880ad060e04e40fc874101b6120c65b40ad81e60022028c03b003a01d418381b50512000c1a8838d024202b405d818b067654bc2418dd9240a23b447488d91a7e3b9c273872500a20cf2056c03b003a01d418381b50512000c1a8838d04e6120c6ec92052a5e23b44748b991a7e3b9c38d8883088a0ccc90c4075807604840148055055500ee08180dd007501b60028ae0807700ec004807504fe0214001801d071601b403f80ad2836228c32a85f907cd01d6081801d087a2ff407b807f00ea000c00e8103087a222c894860717fa2b145808dd9243a10a45a6406d81ea01fc03a806c81eb03d401d8029003a10f45fe80f780fe01d4001801d111644a4303931f243a54bc2148fc881eb01fc03a8003003a2b144ec888b081e10a42158279240a21bc580407f803a01fc58a4075820601d406ecf3d003a048407e4075801203dc13f80750f6a00ec00e8003071602b432a85010bf200042d686fb0ae619dc07a80dc80eb03dc3da801d001201d4128813904de08e40eb874101b6135c27d93df01ea47045e793ce820700a401d40f78076000c00e8029087a2ff4303931f1bb2484490280b90fa254bc7e440b996021f545a6407faa2e09bc033406d9b8209e2033c75d1ac100ee0338003003a048407b803b00da07a408180b900fe03f47b2883b249d040e00e800300ce03dc0f4938d17fa2afc57c8f2915ba119c8d9821280ff000c00e80f7007607a4033806d00fe02e6001801d027901fe001801d00ce02e400480f704fe00ec081807f09f6140472286570f1a439c10580f4827b329c55d8ae31fda331a081c01d000600249c6846301ee00ec13f80670f6a000408183e919e61332081c0b922e632ac1d68a2b133900ee033801d00120a140fc827f027200ec207841d11161ed43dc87411cba13ec07580f481ef00740018067087a05dc679931e80cf019c004822b035e040c02a86390a0a04f2033c009045606bc20782190206007409c8067048e100407b888d0d1218e42bb84f91579005600a8c54800354c4000428799960002142d1fb00010a0666e800084ff1274000427b987e000213cd555000109de255800084eb1ebc000426faace0002135c38100010396072800084d30054487411182220002131cb1b000109768da800084b748a400042578fea0002129cfa90001094680f8000849f3c6c000424d9faa0002125cd470001091e2db8000848b44cc000424387f60002120d1cd000106fe0df8000847f48b400040418082000211ec015119d08e69d880008137026c00040a98152000211bd36b000108ce34180008457132c00040f981f2000204ec09d000108763ff80008433558400040f581ea0002105cb77000107fe2a48000808f011c00041fb802a1c8a0fcd0f1000107d600a8c1283e7485c00041ef846600020f3d4b30001076e7c2800083b30a6c00041d7a46a00020e6d16300010726917800083830d7c00041b9a6da00020dbd2b7000106ce92c80008363005459c41afa37a00020d6d1cf000106ae8df8000835346ec00041a7802a239a0d2ce6f0001068e6d68000833b30dc000419b977a00020cac3cb0001041608280008207040c0004193966200020b3c39b0001058e1ce800082bf0e5c000415b887e00020acc4410001054e21b800082a30e44000414384a6000209dc24b000104e612880008257090c000411987ae0002078c3cd000102e61e7800080eb0f6c00040678382000200ec01d00ce01d41f9401d800202e40338009003a00841248085093902e609c806780ea0074033832101e201d400e8001001220e4090849d0fe602e411c40f180ea007403380f1015b0004014800317fa1b540908009093a021408380ad114a50149af9211077e183c41581ea815b0bb41df846908ce2ff408992110159044e565913d1c11041e00483e1057903c600080750012007424e87f301e203cc1b6902119e6066a079c001017302e426540f1800604844ab81ed157101963ef8064819347e400040c380021f7c887868327fd02b66ec811903d5025e3b28a8280eb007400480218002089424e401d803a00840c581b5075603c403a8097060e099424281b500060d4409080ad2b1a122c6ec89af0d7a44e42338fbd18e502b6183800306a2120c5ab8ee70159025e00183510506489c18382650242120c211809719762f7c1ef8b1c80eb)))) (q (q (ReplayFast.packedGroup 6 0x220c4b8800907c226bc1779138807b20e4006800f060e00941a88283036a478409140258902003401e8025070600340da870700120f840b6403d801a06d4383800907c215a422284d30e9206f42de91e1177d0096007803d116a0092013c8b5009e054c08c8026804b00240a9802508e209d201ec78f001a003c1838283057e0232007c00d036a003c01e8289088a0e2c69d88a30d5a108c287864f0d7a000c0048b9b028218d201ec00d007a003c0cf403d801a003c004803d006e054c0178b9b04a602a40bd822910d611640278018807b00240a9800306f6134c231824503262e8c25b84b502320baa007c00f007a003420a8f64807b0034007845f070606d400483e1082a228c98491e102ba32745c781bd056100ee0a9802f04a609d40bd886b0af5003e007800d036a1c1c019835123c2327489f8973001e20e4004803b07e61af49ca80688077000c14186b10a9e14a42ab4033806600ea017ccc1043e19f2016c38b0305009600180091812503c0ca8109240e058a00ecc0d0bca0e22007c009003a0122006c00907c200bc43189cb001a01449d48889033230d40f887271fce28440fa8a0d12d2506c715939101661634234846716de0094583400d801a00bc4e58863001e00fc030888911161ca434a8429005a02ca007c00d090200bc4e5886300120f844458c3514021a4c34a8086801b00f4007800d017e00bc431888908664cc40218c992041010e0078c3510c6222c03084291112272c219807d015d00f6007802f001a1204052801580120f8416e400d801200bc4e5886307c2186c01e88891116066461a8061085201bc39387291fce010c26b88e111ca1b540f38961002a14a411684eb001a069c261406f9396218c57f9355019e3242030cac1186a272c431800907c2222444581f11fce06640fa402f80c2000c01784df0f1e00f425f806b8d7e184400483e1135e44e435e8df317be119c0878e1b07fe2c9c49c856700d61a4c74c4061800600bc0078c3500de10f403d861f097e018436a800309be003c61a90ff1fba01d4a7f81ea80f700bc037848101420024027838880df00bc007800309be002401b84bf240a30d430f806107120b1c18086d51f1a23a403a915929fe01bc42b8a0c80eb3e345428b0122de0cec774807a80df1b5430d800309be00248ac94ff0a5628c4062818503be4bc40cb84630f2a101424d815b0115018625f800309be05dc02ec1e5244e482c5fc8fdd05c100be3c7800f000601bc02e8611005e01844e28a6715be29fc2409159029a3bb2030c00300120f840178a6715be378c64e806080bb0024069805d00df002401e800f0092000c0378075186a015c0658889111a1ed4174842b015a000c05d80b30b36165c29e40cb801200f40078049000601bc03a8c3500ae1a4c05d864f0bfe09ac05682c90fc638540d78bfb052e217438240bb9fba0c5ca7f8b7515a102e617182e7248902ceac6886e815b193c2ff826b1fd24c4442a8b2480df01d40078c35001201bc446840f1a6d01be344869515ea2a0c902889710dd01261b681e1035e102c2039207073e04da01ec00f0077002401bc153281e481c11b402f8c121a3c00483e100762234312842b085200bc8c288890b3601bc46889711216434c26080e8803704240af400f803609cc056800f10c6272c01b883900da014425f93a911122cdc21584290d4207ec108861d110500de00789cb10c602b400d82730006222c61a8a0100920664052868f0d4210a40378971019600dc39384e10e5213cc3cd820f03f500de056800f10c6006c4458273186a01240528a010d4200f4065400f8036003c21e80b30d1e00da059c43d21fe181c61a800907c22224446951103620ba49028bdf04b207ac83e80b8806f002407580f10d32051c0bb86ad0712332423d826d1b3d003e056801b186a1e3c1398839009202ec0018c3500120f8403a86110d1e46148c38037242210a4312888901be166c4788ea100de2344007946d220625c448588eb0b7a02ca05dc01b0012034c02e40498006299c55d804915bd02ce2b385dc815b006c004848111ba0294004804f00362374240803b011a0e24050403b8d1e00ec44440a59396218c00483e111121a8c3508c351116021e0fa81f105b62bfc9aa9454804f066c1ab802703fa385426e404f88e60b1c122403b8c121a3c00483e1111a1894174802f0b3604ca00dc03b009e272c07880870036014200ac8891116066430d800303e200543948c5d11c207ec32e8961001e14a42754087809e272c01d80f1010e008c00d9326810f272c00d8aff26663242027c0330076013c1c588891116103c043868902ee000c00480f101d6090c0af8069020a0a0404184f90aea135429280a51cc617c492e8700810f002403fc0f101d6090c0af8147020a0a0470b808309f215d473184d50da201a4292404f803a00240f7803b01e2013c445840f02be04141408e15010613e42ba9004809f013c4458229081e04da027cb81009d00ce0048119034a02a40a9800308e2302400b8033051a12cc2588ba30df202ca028cb01000a2bfa01fc9cb15fe4d54043403b80761f2441c886300124f3479e8be302ee1ab41c4814702561c5201dc273000600241f0803b007e29c44ec8b0101da01261e0803c807f00ec001803f075e014402487d30e0e) (ReplayFast.packedGroup 6 0x7e0028013001a029a00ac481000a004c006803125062c5400483e1004e027c661888d1112166c11e4013800a1d5c0da400d800a002494180f1001a218c445840f02be04140e4812b013a282c4fa817f0eae01ba008c005000602c2006c005162a4a0ca858033001207bc07880eb00460dd4006815f020a027470a808309ea15d498d400d800a1d4c00481af09fe1f8c2fd88712622003404e804502e9003600481af0aea16b2002c00500060d0c0098307001a1c6400483e100860d447ee8015051211142b484d308c6007c1c1847f08f21c3caa985bd0b8e24ac49c90bd1cee1e8400884c7001e320200fc00908463cf401e4015800a00340098015082a3d94002800d0026010c1a8830700060d0c00a8383171e11a47ee870f193a02544938c911152171c49c851118ee10541c68435090609241bb827320c21dfc2ff81d30aa2037c65b40159072010c1a88fdd001209ec00a80d31eca0fcc405877f0bfe030a00ac30702460a0a009c01500260014006801f210e103200fc00506ee00560028013088a00340048f651146007421140138026001400680150706007c84383f2803f001464b8282802b004c0028009001a01ec0c5800306860e346c48d290a1e1af452d401380120034009800500a209248438376802700340028013088a000c00481a3002a063c02b81ad049603841f940158026001400680090346054c29c8195035a08c4025807d259a042c37686eb0975004e00a8005001a002423881ad002620040c7880b050e105200ac053001900160128015075e003400180430c3e007c01c838b000a0034142840f03f2000c0ed81c30cb615840a44039801a0ebc00180630c3d007e00180430c3e07e40048109075e04e40d58039022a0016279801f000a0f045384039850a0564400827b00c1009600a800d004a0ebc00680030012187c09c82850356103c2828c14804b00241d7800302a6068c0ce84711812503c01280172896088a016c039005a2b8201cc08902fa1f14462402d8d1e461c8f2811d2095005600a802d00722f4c30d93911bb255f4021801f00d209644208b06805b005401c803f001a000c0048e2b28361ab47b2804b00ca421c33e81c722be00b2025c153035a090411b824b181204ec06a8573038d00f604281af080e10140b993e280730054006803d009a1e3c00180091fba4f4402e801d138601ac025803880d7000c0358a7080bb000c9e88fdd001a4e34234806d009620545f1807700ba449404080991505020613981c301ae1bda03bc003191229aa036c00314e2017457c401d810a06bc00e404d80122b147a88ba71e7a44944518463037a03644ab403f80da2b8a00fcac3000a2b1200ac03f009a005400f4075881e0a1200fcbd300120f8403a801f00d33cac908870f171e32742348068803f48440018bd3001a1c645378fdd1f1a181cabe921d02c223a4214920b12ba222c3da81dd150e02e400f812d025218a48a8851d09d901d60ea8ac2809f1a3c3bf8d4d209500fe0268bd3007e4844027868f230e4794783958d20960ba47ee88e90b362832027c00d0fbe00248878077044e06ba01fc04d17a6005441c800d009e00fc0b480b680d323a450e87c51112222c350894c80c334f41bc404d802a0034001800900c201344e28abb227a4dc457081131fba31dc4548f8d204248147b28dd70efe010412f85110bfe286402b8a7f0aaa25c450484f7190202f4154821c80cb358c0328080809b0024006807b00c2005441c8003010e019436a9087020e022c9e889c31fba4ef4026881f00e901960018d631eca01940348f26810f0024006807b00c2005441c8003010e1b548438107011600241f08fdd277a0134648870f18ee22a45c7881f0d5a327413085c704fa24ac49c87c70a3a0acc640404d95a6013428d894b0145022e537932514c9021e6b180818102000c9e8800907c23f7402e8eef15ee3c9c9028f8d0d5a1c3c63b8dd704fa025450c87c7125e25c42f04081800629bc65a8a6a80fb02040a181aa80f704e43c081dd1f66200408281c080eb3f7409a40698d123612032ca6f192e29aa030c015001a01843ef827b000600245338abb1fba3e3403480d306ea2b746ac806480c300343ef80150006002469493d1009e01447838fdd00c201a600483e11eca26bc89c86110d7a202c0879035164d01860018b7514c901460f080d306da0dd40b280c908fa4c42027c00d04f6000c0048a7b14c62ae412a851b01a6255c52d4015802a186c021c00902a6000c1a08240807f000c9e8800907c21a3c304918707522224825957f0b3606c200ac009001a12040d1803f002a014c009818d1a36000c9e8805e807f003401ec00903460096004804f02a6000c11b819508e2302413880170759003e30482a6801b00340128351001e0c1c0018343007a0e0c79581b51932117c1c6800907c2057420a8c77193a32445c785c7037a24ac01f8e9b20c2294485e8a4d01ce273c5b486610c4d00fe006800f004a0d4401e845f193a0e0c7958c91171e06f404a892702ba171c49c8c77082a0ccc0688434807b00340018343036a003c183802506a20f0401e828906a20e342b484450e0e34ec6cb8c9d09a6232429881df01ce190c098403d801a003c183802506a206d401e800901a61a34304958d0f1e1c1c8f08c9d1432)) (q (ReplayFast.packedGroup 6 0x20a000c5ff0efe1fcc280821b00021544730887a801f000c0078afa8023000c006800b000e026c545801100262c2409780030e1e003c57d8bd902a623345cd801f192220040fb86ad043621ea009c1e300150046001800b000e202c9ab87df035a322a006c0030016001c03d8a8b001a004c584870f17b21dfc0084013800e002c0298050801b000c003800b00a6202c9ab80d30025002e0018ab500162b1c42f800500062ad40058ac7002e003400387df082e02443d58caf0aee05a49ef8ed1049e00040e8401780062ad40058ac71a4a000c005800710164d5c3ef827b0f5634a4545857715ae08243b3851b09ae004c0148eff14e5004e1ba81648017000c0058013025e003c57d800315ca181c003819104ba468456b4013802e202c0058013000640fa00bc00b000e1f7c3d58577032a024c07181b2801f000c0028ca715c9002e02980078016001c7b2800316062b1c00294ff105220ac0078889111a10ac00b400f800a002434a86931422003a00bc005001200d4007d2051439002e0018007001e2b1c0058015161248147c680171e56287200bc003000a2b9400b8a01000a002435086a31421005e0028003158e53fc58140158006034c2ac400f8006002c581800f00922c24a43800326ae04bc584870704f9003e001800b1606003c0699357000603c40118e7315ad003e001800b15f6000c4cc836d035e01fa005c003000e2b1c55a8465135e000c0058a8b001e001c5638ab5001a2c0c00b801515c9005e0018ac7156a129c00280090eb61c1c7c89315112e1a8c5088ed10d8e1b1450e400b8006001c00d800b004a003c5638ab5001a3b44356802b00b2196c0788c0d038e19f42bf93c3002e0d240139419003100ae3c285ff01e230340e3867d0afe042400b802700324b0470a81a102bd009e07881cb039e2462012c00500062b9456391671569002e001801b15ca003c0038ac7156a000c303812104e62c0c0558ad70eb2146c7c68ed10d8e000c58187070016192200dc003000e2b1c55a8465135e000c0038ac7156a003400780159da21ab442f80ee801f000c0038f7c801b000ca184007800e003445a80150036003c0a9819508e2096ca078c09096612d4903810904ed006e0018153116a009c13a935708c633a200ac003001a001c55a800f15ca005454586bd19a62b5c46680030d7a2c0c3ad8ae50c1229cc4c5801b0c8a147c98a913920c21d4200dc0030d7a2c0c4c586090e0e20a4415888306d21d4489c4015800600240028007001e2b94304868f156a003445a8b030e0e04641ab86bd19a62b5c08f80b523a2202c98882ad1611003e00680070c221af4007800304ae015c11d8bd6801f001c0068003019a29a2006c0070902000c002800900be2bea003c00d001e001c0a98195181208bc00d40078012000c55a800f15ca0034581870700262c240979357000e2a2c3ad860702ad001e0018195045e2c0c7398ad7204601cc2d28015065e005c0034015843e071a009c195045e09740c388b5037608d410a400f801a22d4007803b006d003e0068003160608c456b810d1a310036001800515f600340078ae50d32004c0f08e310325004e5008004801f00340e6815308e230248778036801b00340018009000a2bec572869909024cf4134400d8006002457d8b03001a2a2c3ad800f15ae004c539933d0a36296a009c003032a069410081b701f62662007c00316062a2c3ad8195034a01540078b091c2a03ec0db81b90106481c1aa93030221003e0f98004801b0654006811700062c0c56b87590e0e08640f382291b4900360ca80470441002600189dc800b0dcc001c00d000a0024001875d0eca1d8c144818b00820992001c00d000a003c0098067040a000c03a91868007003c009800d000a019ca8b8015001204e40018025035e00cc0e04025800a1d4c2808262802b0034002801300ce04e400782052a2e181434c888d194e103c3da81670b920a4a009c015001e003438c80051072009419082b712f2004c304868f005e189c446802b085600b2017c0050ea6002411987df044a086c887873b06b206bc041813b042e05bc00c847d080d004e00a8005004a003c190800d005e00c40048005056e0c84006888d1112103c3da821b002600143a980030012036c084862d1416313a018c009000a1d4c11987df03c2023c06982250436443c1ba80c901060d6410180ff1c4e3162017c009000a0adc190800d0d32025c069802f0062059c0df8a0b02e605ec400821a806317fc0018057000a1d4c00481af02b600c43f994d70276086ca0486eb10f500be0018009021200bc0a88030804b00940064033821200ba018c0050ea600240ad8159024900960028753018d007e0fe8078802b003c0214013837e059c0bd81432769003e0068005001e004ca8b84d100cd004e00680050ea6002403d83210023140c31c81050311003e00680050ea6031c0338fbf0641003600a8011000a004c006803111f22c5400193d1003e003c431888b0c0e376490e875715fe2b042148df0801f000c9e8800500121e3c069868f0752412c8c391e5001e166c39082e91d41007e00180150022004c9e88005001a00c447c809f14022234444878f05d255f466190ff0e423a8200ac00525062c541ab800902a6542c3a98015003e22d46da91f104e9) (q (ReplayFast.packedGroup 4 0x3cf400e400f97ca001a006c0070006002498e400b8002000c2094009800e3cf4001800915ae002c0019397000d002e0008003000e104c004800b0f1a06540d48be30d5a051c33e81c702aa05aa005c001000e000c2098139034606e40a581008013001c79e800300020034209800b210e0654008800902a606b403e8b9d048100260018001000a00240038413001e003458481c30ec2397c3878ab5170a4e42008c0030002104c00581c304b6046c071400d8002000c209800b0002049c0db823f210e05e412580e30372003409f80570e66093437586ef0ab5003e00080050006104c00590870f6a257c093800d836e0654120824b01c606e403881b323b615fc07c400b800e000c08040078002000c58640018006001c0008011001a2b9400580130d7a162c001800f04f61dfc2ff83030185004e001800b158e00342c34011800600140008ab5001a2b9434793f3001700140018001000e002c0978dc515f605c4534400f829e2b5a005c007000200340058003000a013c572400d800a000c0008007001a04bc6e280c115f5003600387df1a520004005c00314d100060018007001600340088ac7002a2c249ab870f00022b5c02d89ed151500060018007001600340088ac7002a04bc9ab800f008200840008d45035e101c0b9810903b2) (ReplayFast.packedGroup 1 0x40018005001600344af8007151637041424007800a00040018007001a257c40a800928a22b1a006c003000e003c57d800d0016))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464015 : (runProg 6 (evenMask 217) (s2464015,get4 s2464015 0) p2464015).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2075 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h43 h44 h51 h58 h61 h63 h64 h91 h110 h123 h188
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u107 := (R u43 Z2170 43)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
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
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2464015 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2801,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z786,Z3955,Z786,Z786⟩,Z1462,Z2059⟩,⟨⟨(R u70 Z279 70),(R u57 Z2928 57),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z963,Z4039,Z963,Z963⟩,Z1587,(R (R (R Z2327 u105 105) u110 110) u125 125)⟩,⟨⟨Z460,Z3425,Z460,Z460⟩,⟨Z1110,Z4149,Z1110,Z1110⟩,Z1731,(R Z2485 u110 110)⟩,⟨⟨(R Z630 u69 69),Z3745,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1286,(R Z1900 u69 69),Z2686⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u51 Z2818 51),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z821 65),Z3975,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1491,Z2126⟩,⟨⟨(R u71 Z310 71),(R u63 Z3231 63),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1000,(R Z4060 u124 124),Z1000,Z1000⟩,Z1623,Z2346⟩,⟨⟨Z527,Z3498,Z527,Z527⟩,(R u71 Z1150 71),Z1773,Z2553⟩,⟨⟨(R u70 Z667 70),Z3897,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u123 (R u91 Z1357 91) 123),(R u70 Z1935 70),(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2875,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z872,Z3997,Z872,Z872⟩,Z1513,(R u43 Z2185 43)⟩,⟨⟨(R u1 Z373 1),Z3318,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1039,Z4095,Z1039,Z1039⟩,(R u1 Z1647 1),(R u63 Z2396 63)⟩,⟨⟨Z562,Z3581,Z562,Z562⟩,Z1187,Z1834,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u71 Z714 71),Z3915,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1394,(R u7 Z1978 7),Z2759⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2898,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u51 Z902 51),Z4018,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1533,Z2278⟩,⟨⟨Z428,Z3375,Z428,Z428⟩,⟨(R u6 Z1071 6),Z4118,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1701,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z601 u5 5),Z3635,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1215,Z1866,(R u51 Z2654 51)⟩,⟨⟨Z752,Z3935,Z752,Z752⟩,Z1428,Z2022,Z2781⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z2805,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z791,Z3961,Z791,Z791⟩,(R Z1478 u125 125),(R u57 Z2070 57)⟩,⟨⟨(R u7 Z287 7),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z976 u148 148),Z4044,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1595,Z2332⟩,⟨⟨Z469,Z3445,Z469,Z469⟩,⟨(R u7 Z1120 7),(R Z4159 u124 124),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1742,(R u57 Z2493 57)⟩,⟨⟨(R u6 Z638 6),Z3797,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1294 u58 58) u154 154),Z1905,(R (R Z2695 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u63 (R u51 Z2823 51) 63),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z845,Z3981,Z845,Z845⟩,Z1496,(R (R (R Z2141 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1004,Z4079,Z1004,Z1004⟩,Z1629,Z2353⟩,⟨⟨Z532,Z3517,Z532,Z532⟩,(R u71 Z1156 71),Z1799,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R Z682 u110 110),Z3901,(R Z682 u110 110),(R Z682 u110 110)⟩,(R u123 (R u91 Z1367 91) 123),(R u70 Z1947 70),Z2742⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z2884 u64 64) u184 184),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z878,Z4001,Z878,Z878⟩,Z1518,(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171)⟩,⟨⟨(R u1 Z382 1),Z3322,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1048,Z4100,Z1048,Z1048⟩,(R u1 Z1656 1),Z2410⟩,⟨⟨Z568,Z3586,Z568,Z568⟩,Z1193,Z1839,(R (R (R u51 Z2615 51) u59 59) u179 179)⟩,⟨⟨(R u71 Z723 71),Z3921,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1400 u27 27),(R u71 Z1993 71),Z2764⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2902,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z925,Z4023,Z925,Z925⟩,(R u63 Z1544 63),Z2287⟩,⟨⟨Z437,Z3382,Z437,Z437⟩,⟨(R u6 Z1077 6),Z4132,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1710,Z2466⟩,⟨⟨Z607,Z3661,Z607,Z607⟩,(R u57 Z1234 57),(R Z1876 u5 5),Z2658⟩,⟨⟨Z761,Z3941,Z761,Z761⟩,Z1433,Z2033,Z2785⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2809,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z800 1),Z3965,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1482,(R u57 (R u43 Z2076 43) 57)⟩,⟨⟨(R u7 Z296 7),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z981,Z4050,Z981,Z981⟩,(R (R Z1611 u64 64) u160 160),Z2336⟩,⟨⟨(R u43 Z481 43),Z3471,(R u43 Z481 43),(R u43 Z481 43)⟩,⟨(R u7 Z1127 7),(R Z4165 u124 124),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1746,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R u6 Z647 6),Z3816,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1312,(R u6 Z1915 6),Z2703⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z2853 u115 115) u127 127),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z856,Z3987,Z856,Z856⟩,Z1502,(R (R (R Z2164 u105 105) u110 110) u122 122)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3305,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1022,Z4085,Z1022,Z1022⟩,Z1634,(R u63 Z2385 63)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3545,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1170,Z1812,Z2579⟩,⟨⟨(R u7 Z695 7),Z3905,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1386,(R u7 Z1965 7),(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨Z163,Z2889,Z163,Z163⟩,⟨Z886,Z4007,Z886,Z886⟩,Z1523,Z2262⟩,⟨⟨(R Z391 u137 137),Z3327,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R Z1055 u69 69),Z4106,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u65 Z1673 65),(R (R Z2433 u107 107) u127 127)⟩,⟨⟨Z576,Z3606,Z576,Z576⟩,Z1200,Z1846,(R (R (R u51 Z2620 51) u59 59) u179 179)⟩,⟨⟨(R u71 Z730 71),Z3925,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u91 Z1406 91),(R u71 Z2000 71),Z2768⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2906,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z947 u115 115),Z4028,(R Z947 u115 115),(R Z947 u115 115)⟩,(R u91 Z1561 91),(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z446,Z3388,Z446,Z446⟩,⟨(R u70 Z1093 70),(R Z4137 u124 124),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1718,Z2470⟩,⟨⟨Z613,Z3670,Z613,Z613⟩,Z1270,Z1881,Z2662⟩,⟨⟨Z769,Z3945,Z769,Z769⟩,Z1442,Z2039,Z2790⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u51 Z2813 51),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z808 1),Z3971,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1486,(R u57 Z2083 57)⟩,⟨⟨(R u71 Z302 71),(R (R (R Z3207 u110 110) u122 122) u125 125),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z992,Z4055,Z992,Z992⟩,Z1617,Z2341⟩,⟨⟨(R u91 Z503 91),Z3488,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u71 Z1142 71),(R u51 Z1752 51),Z2541⟩,⟨⟨(R u6 Z653 6),Z3866,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1319 u89 89) u122 122),(R u6 Z1923 6),(R (R Z2721 u61 61) u181 181)⟩⟩,⟨⟨⟨Z88,Z2859,Z88,Z88⟩,⟨Z866,Z3991,Z866,Z866⟩,Z1509,(R (R (R Z2168 u105 105) u110 110) u122 122)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z3312 u124 124) u127 127),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1032,Z4090,Z1032,Z1032⟩,Z1638,(R u63 Z2390 63)⟩,⟨⟨Z554,Z3555,Z554,Z554⟩,Z1178,(R (R Z1825 u44 44) u164 164),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u7 Z703 7),Z3911,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1390,(R u7 Z1973 7),Z2755⟩⟩,⟨⟨⟨Z189,Z2893,Z189,Z189⟩,⟨Z895,Z4011,Z895,Z895⟩,Z1529,(R (R Z2272 u107 107) u124 124)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3353,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1063 6),Z4111,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1695,Z2439⟩,⟨⟨Z580,Z3611,Z580,Z580⟩,Z1210,Z1850,(R u51 Z2650 51)⟩,⟨⟨Z745,Z3931,Z745,Z745⟩,Z1413,Z2005,Z2776⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2910,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z954,Z4034,Z954,Z954⟩,(R u91 Z1566 91),(R (R (R Z2323 u105 105) u110 110) u125 125)⟩,⟨⟨Z453,Z3415,Z453,Z453⟩,⟨(R u70 Z1100 70),Z4143,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1724,Z2480⟩,⟨⟨Z622,Z3694,Z622,Z622⟩,Z1275,Z1889,Z2666⟩,⟨⟨Z777,Z3951,Z777,Z777⟩,(R (R Z1453 u61 61) u157 157),Z2048,Z2794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2802,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z787,Z3956,Z787,Z787⟩,Z1468,Z2060⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z972 u148 148),Z4040,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1589,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z463,Z3427,Z463,Z463⟩,⟨(R u7 Z1113 7),(R Z4150 u124 124),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1733,Z2486⟩,⟨⟨(R Z631 u69 69),Z3746,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R Z1291 u58 58) u154 154),(R Z1901 u69 69),Z2689⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u51 Z2819 51),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z824 65),Z3976,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1492,Z2135⟩,⟨⟨(R u71 Z311 71),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1001,Z4061,Z1001,Z1001⟩,Z1626,Z2348⟩,⟨⟨Z528,Z3500,Z528,Z528⟩,(R u71 Z1152 71),(R (R Z1796 u107 107) u115 115),Z2554⟩,⟨⟨(R u70 Z670 70),Z3898,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u123 (R u91 Z1358 91) 123),(R u70 Z1938 70),Z2729⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z2880 u64 64) u184 184),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z873,Z3998,Z873,Z873⟩,Z1514,(R u43 Z2188 43)⟩,⟨⟨(R u1 Z376 1),Z3319,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1041,Z4097,Z1041,Z1041⟩,(R u1 Z1649 1),(R u63 Z2398 63)⟩,⟨⟨Z564,Z3582,Z564,Z564⟩,Z1189,Z1836,(R u51 Z2600 51)⟩,⟨⟨(R u71 Z717 71),Z3916,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1395,(R Z1979 u167 167),Z2760⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2899,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u51 Z905 51),Z4019,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1534,Z2280⟩,⟨⟨Z431,Z3376,Z431,Z431⟩,⟨(R u6 Z1073 6),Z4119,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1704,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R Z602 u5 5),Z3637,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u57 Z1223 57),Z1869,(R u51 Z2655 51)⟩,⟨⟨Z755,Z3936,Z755,Z755⟩,Z1429,Z2023,Z2782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2806,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z792,Z3962,Z792,Z792⟩,(R (R Z1479 u89 89) u125 125),(R u57 Z2072 57)⟩,⟨⟨(R u7 Z292 7),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z977 u148 148),(R Z4045 u124 124),(R Z977 u148 148),(R Z977 u148 148)⟩,Z1601,Z2333⟩,⟨⟨Z472,Z3446,Z472,Z472⟩,⟨(R u7 Z1122 7),Z4160,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1743,(R u57 Z2496 57)⟩,⟨⟨(R u6 Z641 6),Z3810,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1295 u58 58) u154 154),(R u6 Z1909 6),(R (R Z2697 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u63 (R u51 Z2824 51) 63),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z847,Z3982,Z847,Z847⟩,Z1497,(R (R Z2142 u58 58) u170 170)⟩,⟨⟨Z315,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),Z315,Z315⟩,⟨Z1008,Z4081,Z1008,Z1008⟩,Z1630,Z2354⟩,⟨⟨Z535,Z3519,Z535,Z535⟩,Z1158,Z1800,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z686,Z3902,Z686,Z686⟩,(R u123 (R u91 Z1368 91) 123),(R u70 Z1950 70),(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨Z141,(R (R Z2885 u64 64) u184 184),Z141,Z141⟩,⟨Z880,Z4002,Z880,Z880⟩,Z1519,(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171)⟩,⟨⟨(R u1 Z383 1),Z3323,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1051 u69 69),Z4102,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1658 1),Z2412⟩,⟨⟨Z569,Z3598,Z569,Z569⟩,Z1194,Z1841,(R (R (R u51 Z2616 51) u59 59) u179 179)⟩,⟨⟨(R u71 Z726 71),Z3922,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u91 Z1402 91),(R u71 Z1994 71),Z2765⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2903,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u91 Z926 91),Z4024,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u63 Z1549 63),Z2289⟩,⟨⟨Z440,Z3384,Z440,Z440⟩,⟨(R u70 Z1086 70),Z4133,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1715,Z2467⟩,⟨⟨Z609,Z3663,Z609,Z609⟩,(R u57 Z1235 57),(R Z1878 u5 5),Z2659⟩,⟨⟨Z763,Z3942,Z763,Z763⟩,Z1434,Z2034,Z2786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2810,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z802 1),Z3966,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1483,(R u57 (R u43 Z2078 43) 57)⟩,⟨⟨(R u7 Z297 7),Z3199,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z984,Z4051,Z984,Z984⟩,(R (R Z1612 u64 64) u160 160),Z2337⟩,⟨⟨(R u43 Z487 43),Z3472,(R u43 Z487 43),(R u43 Z487 43)⟩,(R u7 Z1129 7),(R u43 Z1748 43),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u6 Z648 6),Z3817,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1316 u89 89),(R u6 Z1918 6),Z2704⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z2854 u115 115) u127 127),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z858,Z3988,Z858,Z858⟩,Z1505,(R (R Z2165 u105 105) u110 110)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3306,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1025 u5 5),Z4086,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1635,(R u43 Z2387 43)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3546,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1172,(R (R Z1820 u44 44) u164 164),Z2580⟩,⟨⟨(R u7 Z697 7),Z3906,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1387,(R u7 Z1967 7),(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨Z164,Z2890,Z164,Z164⟩,⟨Z889,Z4008,Z889,Z889⟩,Z1525,Z2264⟩,⟨⟨(R u65 Z396 65),Z3328,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1056 u69 69),Z4108,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1679 65),(R (R Z2434 u107 107) u127 127)⟩,⟨⟨Z577,Z3608,Z577,Z577⟩,Z1202,Z1847,Z2647⟩,⟨⟨(R u71 Z732 71),Z3926,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u91 Z1407 91),(R u71 Z2002 71),Z2770⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2907,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z951,(R Z4029 u124 124),Z951,Z951⟩,Z1562,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z448,Z3390,Z448,Z448⟩,⟨(R u70 Z1095 70),Z4138,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1720,Z2471⟩,⟨⟨Z616,Z3689,Z616,Z616⟩,Z1271,Z1883,Z2663⟩,⟨⟨Z771,Z3946,Z771,Z771⟩,(R (R Z1450 u61 61) u157 157),Z2042,Z2791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u63 Z2814 63),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z809 1),Z3972,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1487,Z2117⟩,⟨⟨(R u71 Z303 71),(R (R Z3208 u110 110) u125 125),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z995,Z4056,Z995,Z995⟩,Z1620,Z2342⟩,⟨⟨(R u91 Z506 91),Z3489,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u71 Z1144 71),(R u51 (R u43 Z1754 43) 51),Z2547⟩,⟨⟨(R Z656 u142 142),Z3868,(R Z656 u142 142),(R Z656 u142 142)⟩,(R (R Z1320 u89 89) u122 122),(R u6 Z1924 6),(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2862,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z868,Z3992,Z868,Z868⟩,Z1510,(R (R Z2169 u110 110) u122 122)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R Z3313 u124 124) u127 127),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1034,Z4091,Z1034,Z1034⟩,Z1639,(R u63 Z2392 63)⟩,⟨⟨Z557,Z3557,Z557,Z557⟩,Z1181,Z1827,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u7 Z704 7),Z3912,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1391,(R u7 Z1974 7),Z2756⟩⟩,⟨⟨⟨Z190,Z2895,Z190,Z190⟩,⟨Z896,Z4012,Z896,Z896⟩,Z1530,(R (R Z2273 u107 107) u124 124)⟩,⟨⟨Z421,Z3359,Z421,Z421⟩,⟨(R u6 Z1065 6),Z4114,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1696,Z2444⟩,⟨⟨Z590,Z3613,Z590,Z590⟩,Z1212,Z1851,(R u51 Z2651 51)⟩,⟨⟨Z746,Z3932,Z746,Z746⟩,Z1415,Z2011,Z2777⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2911,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z957,Z4035,Z957,Z957⟩,(R u91 Z1571 91),(R (R Z2324 u105 105) u110 110)⟩,⟨⟨Z454,Z3417,Z454,Z454⟩,⟨(R u70 Z1102 70),(R Z4144 u124 124),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1725,(R Z2482 u110 110)⟩,⟨⟨Z625,Z3696,Z625,Z625⟩,Z1277,Z1890,Z2667⟩,⟨⟨Z778,Z3952,Z778,Z778⟩,(R (R Z1454 u61 61) u157 157),Z2049,Z2796⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2803,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z789,Z3957,Z789,Z789⟩,(R (R Z1476 u89 89) u125 125),Z2061⟩,⟨⟨(R u7 Z285 7),Z3158,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z973 u148 148),Z4041,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1590,Z2330⟩,⟨⟨Z466,Z3441,Z466,Z466⟩,⟨(R u7 Z1116 7),Z4151,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1736,(R Z2487 u110 110)⟩,⟨⟨Z633,Z3749,Z633,Z633⟩,(R (R Z1292 u58 58) u154 154),(R Z1902 u69 69),Z2692⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u63 Z2820 63),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z830 65),Z3979,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1493,(R (R (R Z2138 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z312 71),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1002,Z4077,Z1002,Z1002⟩,Z1627,Z2351⟩,⟨⟨Z529,Z3501,Z529,Z529⟩,(R u71 Z1153 71),(R (R Z1797 u107 107) u115 115),Z2560⟩,⟨⟨(R u70 Z673 70),Z3899,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u91 Z1365 91),(R u70 Z1941 70),Z2730⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z2881 u64 64) u184 184),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z875,Z3999,Z875,Z875⟩,Z1516,(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171)⟩,⟨⟨(R u1 Z377 1),Z3320,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1043,Z4098,Z1043,Z1043⟩,(R u1 Z1650 1),(R u63 (R u43 Z2399 43) 63)⟩,⟨⟨Z565,Z3583,Z565,Z565⟩,Z1190,Z1837,(R u51 Z2606 51)⟩,⟨⟨(R u71 Z720 71),Z3917,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1396 u27 27),(R u71 Z1988 71),Z2761⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2900,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u51 Z911 51),Z4020,(R u51 Z911 51),(R u51 Z911 51)⟩,(R u63 Z1538 63),Z2281⟩,⟨⟨Z433,Z3378,Z433,Z433⟩,⟨(R u6 Z1074 6),(R Z4120 u124 124),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1705,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z604 u5 5),Z3639,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u57 Z1225 57),(R Z1874 u5 5),(R u51 Z2656 51)⟩,⟨⟨Z758,Z3939,Z758,Z758⟩,Z1430,Z2025,Z2783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u51 Z2807 51),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z795 1),Z3963,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1480 u89 89) u125 125),(R u57 Z2074 57)⟩,⟨⟨(R u7 Z294 7),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z978,Z4046,Z978,Z978⟩,(R (R Z1609 u64 64) u160 160),Z2334⟩,⟨⟨Z474,Z3469,Z474,Z474⟩,⟨(R u7 Z1124 7),(R Z4162 u124 124),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1744,(R u57 Z2497 57)⟩,⟨⟨(R u6 Z642 6),Z3811,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1306,(R u6 Z1912 6),(R (R Z2698 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2835,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z849,Z3983,Z849,Z849⟩,Z1499,(R (R (R Z2143 u44 44) u58 58) u170 170)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1013,Z4082,Z1013,Z1013⟩,Z1632,Z2382⟩,⟨⟨Z538,Z3521,Z538,Z538⟩,Z1163,Z1803,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u7 Z691 7),Z3903,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u91 (R Z1369 u89 89) 91),(R Z1952 u110 110),(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨Z161,Z2887,Z161,Z161⟩,⟨Z882,Z4005,Z882,Z882⟩,Z1520,(R (R (R u43 Z2196 43) u59 59) u171 171)⟩,⟨⟨(R u1 Z385 1),Z3324,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1053 u69 69),Z4104,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1661 u161 161),(R (R Z2429 u107 107) u127 127)⟩,⟨⟨Z574,Z3602,Z574,Z574⟩,Z1196,Z1842,(R (R (R u51 Z2618 51) u59 59) u179 179)⟩,⟨⟨(R u71 Z727 71),Z3923,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u91 Z1403 91),(R u71 Z1997 71),Z2766⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2904,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u91 Z929 91),Z4025,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u63 Z1550 63),(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z442,Z3385,Z442,Z442⟩,⟨(R u70 Z1089 70),Z4135,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1716,Z2468⟩,⟨⟨Z610,Z3665,Z610,Z610⟩,(R Z1237 u27 27),Z1879,Z2660⟩,⟨⟨Z766,Z3943,Z766,Z766⟩,Z1439,Z2035,Z2787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u63 (R u51 Z2811 51) 63),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z804 1),Z3969,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1484,(R u57 (R u43 Z2080 43) 57)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R Z3205 u110 110) u122 122) u125 125),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z986,Z4052,Z986,Z986⟩,(R (R Z1613 u64 64) u160 160),Z2339⟩,⟨⟨(R Z495 u27 27),Z3473,(R Z495 u27 27),(R Z495 u27 27)⟩,(R u7 Z1130 7),(R u51 Z1749 51),(R u57 Z2505 57)⟩,⟨⟨(R u6 Z650 6),Z3823,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1317 u89 89) u122 122),(R u6 Z1920 6),Z2706⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z2857 u115 115) u127 127),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z860,Z3989,Z860,Z860⟩,Z1506,(R (R (R Z2166 u105 105) u110 110) u122 122)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3310,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1027 u5 5),(R Z4087 u124 124),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1636,(R u63 (R u43 Z2388 43) 63)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3550,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1174,(R (R Z1823 u44 44) u164 164),Z2583⟩,⟨⟨(R u7 Z700 7),Z3907,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1388,(R u7 Z1968 7),Z2753⟩⟩,⟨⟨⟨Z187,Z2891,Z187,Z187⟩,⟨Z892,(R Z4009 u124 124),Z892,Z892⟩,Z1526,Z2267⟩,⟨⟨(R u65 Z399 65),Z3351,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1057,Z4109,Z1057,Z1057⟩,(R (R Z1687 u105 105) u113 113),Z2435⟩,⟨⟨Z578,Z3609,Z578,Z578⟩,Z1204,Z1848,(R u51 Z2648 51)⟩,⟨⟨Z735,Z3929,Z735,Z735⟩,(R u91 Z1409 91),(R u71 Z2003 71),Z2771⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2908,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z952,Z4030,Z952,Z952⟩,Z1563,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z450,Z3412,Z450,Z450⟩,⟨(R u70 Z1097 70),Z4140,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1721,Z2478⟩,⟨⟨Z618,Z3690,Z618,Z618⟩,Z1272,Z1884,Z2664⟩,⟨⟨Z772,Z3947,Z772,Z772⟩,(R (R Z1451 u61 61) u157 157),Z2043,Z2792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u63 Z2815 63),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z811 1),(R Z3973 u124 124),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1488,Z2122⟩,⟨⟨(R u71 Z308 71),(R (R (R Z3209 u110 110) u122 122) u125 125),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z998,Z4058,Z998,Z998⟩,Z1621,Z2343⟩,⟨⟨(R u91 Z512 91),Z3491,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u71 Z1146 71),(R u51 (R u43 Z1760 43) 51),Z2548⟩,⟨⟨(R u70 Z661 70),Z3895,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1321 u122 122),(R u6 Z1925 6),(R (R Z2724 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2863,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z870,Z3993,Z870,Z870⟩,Z1511,(R u43 Z2181 43)⟩,⟨⟨Z368,(R (R Z3315 u124 124) u127 127),Z368,Z368⟩,⟨Z1035,Z4093,Z1035,Z1035⟩,Z1640,(R u63 (R u43 Z2394 43) 63)⟩,⟨⟨Z558,Z3559,Z558,Z558⟩,Z1184,Z1828,(R Z2590 u113 113)⟩,⟨⟨(R u7 Z706 7),Z3913,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1392,(R u7 Z1976 7),Z2757⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2896,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z897,Z4015,Z897,Z897⟩,Z1531,(R (R Z2274 u107 107) u124 124)⟩,⟨⟨Z424,Z3372,Z424,Z424⟩,⟨(R u6 Z1067 6),Z4115,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1698,Z2450⟩,⟨⟨Z596,Z3632,Z596,Z596⟩,Z1213,Z1852,(R u51 Z2652 51)⟩,⟨⟨Z749,(R Z3933 u124 124),Z749,Z749⟩,Z1418,Z2016,Z2778⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u57 Z2926 57),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z958,Z4036,Z958,Z958⟩,(R u91 Z1572 91),(R (R (R Z2325 u105 105) u110 110) u125 125)⟩,⟨⟨Z457,Z3422,Z457,Z457⟩,⟨(R u70 Z1103 70),Z4145,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1727,(R Z2483 u110 110)⟩,⟨⟨(R Z627 u69 69),Z3742,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1280,Z1892,Z2673⟩,⟨⟨Z781,Z3953,Z781,Z781⟩,Z1456,Z2051,Z2797⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2804,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z790,Z3958,Z790,Z790⟩,(R (R Z1477 u89 89) u125 125),(R u57 (R u43 Z2067 43) 57)⟩,⟨⟨(R u7 Z286 7),Z3178,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z975 u148 148),Z4043,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1593,Z2331⟩,⟨⟨Z468,Z3443,Z468,Z468⟩,⟨(R u7 Z1118 7),Z4158,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1741,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R u6 Z635 6),Z3756,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1293 u58 58) u154 154),(R Z1904 u69 69),(R (R Z2694 u115 115) u124 124)⟩⟩,⟨⟨⟨Z35,(R u63 Z2821 63),Z35,Z35⟩,⟨(R (R Z840 u89 89) u113 113),Z3980,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1494,(R (R (R Z2140 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z313 71),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1003,Z4078,Z1003,Z1003⟩,Z1628,Z2352⟩,⟨⟨Z530,Z3505,Z530,Z530⟩,(R u71 Z1155 71),(R (R Z1798 u107 107) u115 115),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u70 Z676 70),Z3900,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u123 (R u91 Z1366 91) 123),(R u70 Z1944 70),Z2736⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z2883 u64 64) u184 184),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z876,Z4000,Z876,Z876⟩,Z1517,(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171)⟩,⟨⟨(R u1 Z379 1),Z3321,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1045,(R Z4099 u124 124),Z1045,Z1045⟩,(R u1 Z1653 1),(R u63 (R u43 Z2401 43) 63)⟩,⟨⟨Z566,Z3585,Z566,Z566⟩,Z1191,Z1838,(R u51 Z2613 51)⟩,⟨⟨(R u71 Z721 71),Z3918,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1399 u27 27),(R u71 Z1991 71),Z2762⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2901,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z919 u27 27),Z4021,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u63 Z1543 63),Z2283⟩,⟨⟨Z434,Z3380,Z434,Z434⟩,⟨(R u6 Z1076 6),Z4121,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1707,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z605 u5 5),Z3641,(R Z605 u5 5),(R Z605 u5 5)⟩,(R u57 Z1226 57),(R Z1875 u5 5),(R u51 Z2657 51)⟩,⟨⟨Z760,Z3940,Z760,Z760⟩,Z1431,Z2028,Z2784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u63 Z2808 63),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z798 1),Z3964,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1481,(R u43 Z2075 43)⟩,⟨⟨(R u7 Z295 7),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z980,Z4049,Z980,Z980⟩,(R (R Z1610 u64 64) u160 160),Z2335⟩,⟨⟨(R u43 Z478 43),Z3470,(R u43 Z478 43),(R u43 Z478 43)⟩,⟨(R u7 Z1126 7),Z4163,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1745,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u6 Z644 6),Z3813,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1307,(R u6 Z1914 6),Z2700⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2836,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z854,Z3984,Z854,Z854⟩,Z1500,Z2158⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3304,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1019,Z4083,Z1019,Z1019⟩,Z1633,(R u43 Z2383 43)⟩,⟨⟨Z539,Z3524,Z539,Z539⟩,Z1168,Z1806,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u7 Z694 7),Z3904,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1375,Z1958,(R Z2750 u125 125)⟩⟩,⟨⟨⟨Z162,Z2888,Z162,Z162⟩,⟨Z884,Z4006,Z884,Z884⟩,Z1522,Z2260⟩,⟨⟨(R u1 Z386 1),Z3325,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1054 u69 69),Z4105,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u65 Z1670 65),(R (R Z2431 u107 107) u127 127)⟩,⟨⟨Z575,Z3603,Z575,Z575⟩,Z1198,Z1845,(R (R (R u51 Z2619 51) u59 59) u179 179)⟩,⟨⟨(R u71 Z729 71),Z3924,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u91 Z1404 91),(R u71 Z1999 71),Z2767⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2905,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u91 Z935 91),Z4027,(R u91 Z935 91),(R u91 Z935 91)⟩,(R Z1555 u27 27),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z443,Z3386,Z443,Z443⟩,⟨(R u70 Z1091 70),Z4136,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1717,Z2469⟩,⟨⟨Z612,Z3668,Z612,Z612⟩,Z1269,Z1880,Z2661⟩,⟨⟨Z768,Z3944,Z768,Z768⟩,Z1440,Z2038,Z2788⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u51 Z2812 51),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z806 1),Z3970,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1485,(R u57 Z2081 57)⟩,⟨⟨(R u71 Z301 71),(R (R Z3206 u122 122) u125 125),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z990,Z4054,Z990,Z990⟩,Z1616,Z2340⟩,⟨⟨Z501,Z3475,Z501,Z501⟩,(R u71 Z1139 71),(R u43 Z1751 43),(R u57 Z2506 57)⟩,⟨⟨(R u6 Z651 6),Z3854,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1318 u89 89) u122 122),(R u6 Z1921 6),Z2707⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z2858 u115 115) u127 127),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z863,Z3990,Z863,Z863⟩,Z1508,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z3311 u124 124) u127 127),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1028 u5 5),Z4088,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1637,(R u43 Z2389 43)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3553,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1176,(R (R Z1824 u44 44) u164 164),Z2586⟩,⟨⟨(R u7 Z701 7),Z3908,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1389,(R u7 Z1971 7),Z2754⟩⟩,⟨⟨⟨Z188,Z2892,Z188,Z188⟩,⟨Z894,(R Z4010 u124 124),Z894,Z894⟩,Z1528,(R (R Z2270 u107 107) u124 124)⟩,⟨⟨(R u65 Z405 65),Z3352,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1060 6),(R Z4110 u124 124),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1693,Z2437⟩,⟨⟨Z579,Z3610,Z579,Z579⟩,Z1207,Z1849,(R u51 Z2649 51)⟩,⟨⟨Z739,Z3930,Z739,Z739⟩,Z1412,(R u71 Z2004 71),Z2775⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2909,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z953,Z4032,Z953,Z953⟩,(R u91 Z1565 91),Z2317⟩,⟨⟨Z451,Z3413,Z451,Z451⟩,⟨(R u70 Z1099 70),Z4142,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1722,Z2479⟩,⟨⟨Z619,Z3691,Z619,Z619⟩,Z1274,Z1886,Z2665⟩,⟨⟨Z775,Z3948,Z775,Z775⟩,(R (R Z1452 u61 61) u157 157),Z2045,Z2793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u63 (R u51 Z2817 51) 63),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z814 u145 145),(R Z3974 u124 124),(R Z814 u145 145),(R Z814 u145 145)⟩,Z1490,Z2124⟩,⟨⟨(R u71 Z309 71),(R (R Z3210 u110 110) u122 122),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z999,Z4059,Z999,Z999⟩,Z1622,Z2345⟩,⟨⟨(R Z522 u107 107),Z3495,(R Z522 u107 107),(R Z522 u107 107)⟩,(R u71 Z1148 71),(R u51 (R u43 Z1763 43) 51),Z2551⟩,⟨⟨(R u70 Z664 70),Z3896,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u123 (R u91 Z1355 91) 123),(R Z1926 u166 166),(R (R Z2725 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2869,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z871,Z3994,Z871,Z871⟩,Z1512,(R u43 Z2183 43)⟩,⟨⟨(R u1 Z370 1),Z3317,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1037,Z4094,Z1037,Z1037⟩,(R u1 Z1644 1),(R u43 Z2395 43)⟩,⟨⟨Z560,Z3560,Z560,Z560⟩,Z1186,Z1833,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R Z709 u143 143),Z3914,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1393,(R u7 Z1977 7),Z2758⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2897,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z898,Z4016,Z898,Z898⟩,Z1532,Z2276⟩,⟨⟨Z425,Z3373,Z425,Z425⟩,⟨(R u6 Z1069 6),Z4116,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1699,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z599,Z3633,Z599,Z599⟩,Z1214,Z1860,(R u51 Z2653 51)⟩,⟨⟨Z751,(R Z3934 u124 124),Z751,Z751⟩,(R Z1427 u124 124),Z2019,Z2780⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u57 Z2927 57),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z959,Z4037,Z959,Z959⟩,(R Z1584 u127 127),(R (R Z2326 u110 110) u125 125)⟩,⟨⟨Z459,Z3424,Z459,Z459⟩,⟨Z1105,Z4148,Z1105,Z1105⟩,Z1730,(R Z2484 u110 110)⟩,⟨⟨(R Z628 u69 69),Z3743,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1281,Z1895,Z2685⟩,⟨⟨Z784,Z3954,Z784,Z784⟩,Z1457,Z2054,Z2800⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464015 ok2464015)
