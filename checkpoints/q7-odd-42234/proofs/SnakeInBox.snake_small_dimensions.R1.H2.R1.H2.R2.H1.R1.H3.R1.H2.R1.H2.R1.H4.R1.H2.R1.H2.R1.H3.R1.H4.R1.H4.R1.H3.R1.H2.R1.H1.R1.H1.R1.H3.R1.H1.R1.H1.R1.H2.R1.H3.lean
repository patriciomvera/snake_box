import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 1204359) (lf 138550545711156) (lf 1204359) (lf 1204359)) (lf 16040452263) (lf 114912791199888) (lf 16712016057)) (node (node (lf 801725406134829203) (lf 139652339056726) (lf 801725406134829203) (lf 801725406134829203)) (lf 66524816023607) (lf 8523603999) (lf 3424567)) (node (lf 14832607389) (lf 139101174472891) (lf 1908841) (lf 14228168788)) (node (lf 127005875298467) (lf 13356277955) (lf 139104127639781) (lf 1187912))) (node (node (node (lf 581639) (lf 12482838586) (lf 581639) (lf 581639)) (lf 8855301943827497287824) (lf 712789) (lf 16980484285)) (node (node (lf 7822230220957885309060) (lf 136354877866086) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 101717107974297) (lf 15504023779) (lf 3539297)) (node (lf 4362346525) (lf 9298023808194401632412) (lf 57731139051561) (lf 1187975)) (node (lf 128104447402149) (lf 1026937276495052932) (lf 9298240007367613317292) (lf 16644186232))) (node (node (node (lf 1679517) (lf 126456722931776) (lf 1679517) (lf 1679517)) (lf 101716973740197) (lf 991257) (lf 16980582641)) (node (lf 2214797333) (lf 136902151184537) (lf 128108474425509) (lf 3482023)) (node (lf 15235113123) (lf 106115691372719) (lf 9150666052579048063144) (lf 14228185172)) (node (lf 102816082649251) (lf 120410416455883) (lf 140203907735759) (lf 128653061865496))) (node (node (node (lf 927837191354318982) (lf 117661971955796) (lf 927837191354318982) (lf 927837191354318982)) (lf 105015777091751) (lf 121510733455565) (lf 3162383)) (node (lf 120409073868947) (lf 855787295844221098) (lf 1612345848116068390) (lf 3359103)) (node (lf 8412526037914533249156) (lf 9371810785588483047582) (lf 1071986469458690218) (lf 16912539772)) (node (lf 15906250925) (lf 15906480325) (lf 13577312605488510992464) (lf 131952670539816)))) (node (node (node (node (lf 1597587) (lf 12214403126) (lf 1597587) (lf 1597587)) (lf 62126769446959) (lf 14765695172) (lf 1024091)) (node (node (lf 117108257235091) (lf 131956025983066) (lf 117108257235091) (lf 117108257235091)) (lf 35737953542185) (lf 122610245099679) (lf 3195197)) (node (lf 10805829787) (lf 139100906021037) (lf 57731273498665) (lf 15301640197)) (node (lf 8486322021408760414342) (lf 15235342531) (lf 139104127639725) (lf 14362484822))) (node (node (node (lf 1630343) (lf 125356808634426) (lf 1630343) (lf 1630343)) (lf 12148170899) (lf 991319) (lf 1720444884026638398)) (node (node (lf 118207768879251) (lf 136355146301546) (lf 118207768879251) (lf 118207768879251)) (lf 136902151184567) (lf 15772475619) (lf 3457381)) (node (lf 106113677893785) (lf 35738356244535) (lf 66527500509225) (lf 11275395112)) (node (lf 101716168319113) (lf 56630687899719) (lf 69826572574823) (lf 17046839422))) (node (node (node (lf 385041) (lf 138551351017536) (lf 385041) (lf 385041)) (lf 103915996881045) (lf 121510733373595) (lf 139654890193136)) (node (lf 6789122479188201341064) (lf 9150449853405299277976) (lf 130307766132933) (lf 3424633)) (node (lf 55528894308389) (lf 140200686117023) (lf 1117024664621449384) (lf 14630838362)) (node (lf 837765199746654370) (lf 120410416439491) (lf 131407411994799) (lf 139648178307096))) (node (node (node (lf 401425) (lf 128657088397396) (lf 401425) (lf 401425)) (lf 855785096552530086) (lf 139103053766813) (lf 3375401)) (node (lf 1286173) (lf 855786745484361882) (lf 128108608643239) (lf 3473791)) (node (lf 30239724216359) (lf 11806208975238779568176) (lf 1941613) (lf 10201735192)) (node (lf 8707709976289488486564) (lf 7449731143) (lf 13577312604388730732592) (lf 100067638165556)))) (node (node (node (node (lf 303109) (lf 125356540198966) (lf 303109) (lf 303109)) (lf 106114751783081) (lf 120960574849172) (lf 1040443)) (node (node (lf 99516339658901) (lf 126459138850916) (lf 99516339658901) (lf 99516339658901)) (lf 66524279119913) (lf 140202699579551) (lf 3408193)) (node (lf 10671579287) (lf 139101174472885) (lf 66527500755017) (lf 15704342533)) (node (lf 57727649128487) (lf 55530505183301) (lf 139104396091565) (lf 15302008932))) (node (node (node (lf 237585) (lf 136351925076026) (lf 237585) (lf 237585)) (lf 12550824099) (lf 8120885273) (lf 140203773386943)) (node (node (lf 118208171532435) (lf 138554572243056) (lf 118208171532435) (lf 118208171532435)) (lf 106115288703145) (lf 15772442787) (lf 3424615)) (node (lf 11208532131) (lf 69823350956087) (lf 136905372803303) (lf 12214919222)) (node (lf 8560118005452542083208) (lf 127008023109831) (lf 69826438324327) (lf 102264782405656))) (node (node (node (lf 1433745) (lf 14630469704) (lf 1433745) (lf 1433745)) (lf 846776247694688404) (lf 122060556427418) (lf 138555110064320)) (node (lf 828750302635278472) (lf 105016045559963) (lf 1062977070778040516) (lf 3539321)) (node (lf 125905692565667) (lf 140200551866543) (lf 130307900334283) (lf 15436144742)) (node (lf 1417261) (lf 981897982156300482) (lf 140203773452463) (lf 105564391079976))) (node (node (node (lf 1450129) (lf 139652204838996) (lf 1450129) (lf 1450129)) (lf 855784546461073558) (lf 995415378645057692) (lf 3522857)) (node (lf 10537361557) (lf 35738221977645) (lf 131407143526599) (lf 11275378728)) (node (lf 96218610196643) (lf 106115691421857) (lf 68727060930661) (lf 12080783412)) (node (lf 11879702699) (lf 16040714443) (lf 16175177961) (lf 116560312827956)))) (node (node (node (node (lf 1613957) (lf 136351656640566) (lf 1613957) (lf 1613957)) (lf 132504104607917) (lf 14899929238) (lf 2072701)) (node (node (lf 6641530511650192507012) (lf 138553766936676) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 66524816023577) (lf 1144036915261587614) (lf 3547567)) (node (lf 14966579351) (lf 139100905971869) (lf 62129454227529) (lf 16912449541)) (node (lf 89464347826477860678582280) (lf 125908377182403) (lf 9298240007368016167084) (lf 15704662122))) (node (node (node (lf 1286289) (lf 116561118134336) (lf 1286289) (lf 1286289)) (lf 1387141674337476644) (lf 8120868937) (lf 17114833089)) (node (node (lf 7895918115861830975622) (lf 139654889193596) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 136901614280873) (lf 1603340847951945764) (lf 3375473)) (node (lf 11476983971) (lf 106115691405495) (lf 132506789388457) (lf 12886007872)) (node (lf 129204361732267) (lf 1035945575865442438) (lf 132507192090799) (lf 117657945423896))) (node (node (node (lf 1695879) (lf 16107044936) (lf 1695879) (lf 1695879)) (lf 1396149973103861782) (lf 1810525) (lf 3547567)) (node (lf 120409073885339) (lf 105015911276715) (lf 1062977070777794724) (lf 3416479)) (node (lf 125906229469349) (lf 7084410014100092207262) (lf 131407411962027) (lf 16107233392)) (node (lf 12684992683) (lf 14832738507) (lf 9372026984762365821102) (lf 119858042454056))) (node (node (node (lf 12013707411) (lf 128657222615126) (lf 12013707411) (lf 12013707411)) (lf 31339772813337) (lf 1826911) (lf 3473717)) (node (lf 12684894365) (lf 95509714816837451367415836) (lf 1071984270166999206) (lf 12482723845)) (node (lf 127005338443943) (lf 12953575585) (lf 132507057873125) (lf 12483436602)) (node (lf 11745452199) (lf 8781650092566125297862) (lf 1859763) (lf 126455917625396))))) (node (node (node (node (node (lf 1335431) (lf 139650057355316) (lf 1335431) (lf 1335431)) (lf 16040583343) (lf 131955422773392) (lf 16712007864)) (node (node (lf 1220629) (lf 125358956118106) (lf 1220629) (lf 1220629)) (lf 31339772715033) (lf 69825364418639) (lf 3473719)) (node (lf 8117414157133615939732) (lf 103916399665325) (lf 62129454243941) (lf 14362386518)) (node (lf 127005875364007) (lf 13624713411) (lf 130307900350669) (lf 14227767313))) (node (node (node (lf 1122439) (lf 116560715481146) (lf 1122439) (lf 1122439)) (lf 12282405043) (lf 5839167561) (lf 16980353213)) (node (node (lf 1237015) (lf 138553901154406) (lf 1237015) (lf 1237015)) (lf 136901614297269) (lf 15772459235) (lf 3375461)) (node (lf 4362346521) (lf 9298010295745849426076) (lf 66528037642313) (lf 10200743943)) (node (lf 128104447402121) (lf 8412670172895966150788) (lf 1957999) (lf 16912449553))) (node (node (node (lf 1679533) (lf 128655746220096) (lf 1679533) (lf 1679533)) (lf 101716973740181) (lf 1794139) (lf 16980582593)) (node (lf 84626873552489231146975240) (lf 136901614182553) (lf 130307497681093) (lf 3539313)) (node (lf 8338730055520019054755) (lf 106115691372703) (lf 1080992019110461608) (lf 14362001415)) (node (lf 129204361715875) (lf 120410282221763) (lf 140203907735727) (lf 131951596797976))) (node (node (node (lf 1187857) (lf 119860995244116) (lf 1187857) (lf 1187857)) (lf 105015642841239) (lf 139103053766869) (lf 3211535)) (node (lf 837756402579759250) (lf 855787295844221082) (lf 13208364209916567142438) (lf 3383707)) (node (lf 8412526040113556504708) (lf 9371806279240076607646) (lf 1071986469458493610) (lf 17046683655)) (node (lf 12684992677) (lf 15906611405) (lf 13577312605488510992432) (lf 136350717116456)))) (node (node (node (node (lf 1597603) (lf 116560447045686) (lf 1597603) (lf 1597603)) (lf 62126769446953) (lf 14765695124) (lf 1024059)) (node (node (lf 99516339626131) (lf 136354072559706) (lf 99516339626131) (lf 99516339626131)) (lf 35737953542169) (lf 140202699612367) (lf 3277117)) (node (lf 10805829783) (lf 139100906021021) (lf 66528037642343) (lf 15301910628)) (node (lf 8486322024707362447494) (lf 15235375299) (lf 139104396091621) (lf 14630469649))) (node (node (node (lf 40134926082057) (lf 126456320278586) (lf 40134926082057) (lf 40134926082057)) (lf 12550856883) (lf 712729) (lf 17114718431)) (node (node (lf 100615985504407) (lf 138554169589866) (lf 100615985504407) (lf 100615985504407)) (lf 101717107875993) (lf 15504007363) (lf 3539301)) (node (lf 725166411895472272) (lf 69823350956091) (lf 132506789404901) (lf 12080021511)) (node (lf 128104447385737) (lf 118211393151171) (lf 62129856897103) (lf 92369177608216))) (node (node (node (lf 647185) (lf 139650862661696) (lf 647185) (lf 647185)) (lf 846777897163571364) (lf 122610245001371) (lf 139654890193088)) (node (lf 720660063086346376) (lf 1531963) (lf 130307766132901) (lf 3449251)) (node (lf 95119098552483) (lf 105015911309487) (lf 1925227) (lf 15301640199)) (node (lf 1053937981860438178) (lf 129206509461699) (lf 140203773485263) (lf 98967321215016))) (node (node (node (lf 663569) (lf 131955623329876) (lf 663569) (lf 663569)) (lf 855785096552530070) (lf 139103053717709) (lf 3408169)) (node (lf 4093911069) (lf 1548349) (lf 131407277777095) (lf 1187845)) (node (lf 56628003282983) (lf 11806208975238779568160) (lf 62129722712165) (lf 11274616849)) (node (lf 7449485359) (lf 14966989007) (lf 16175194349) (lf 102266661453876)))) (node (node (node (node (lf 1122437) (lf 126456051843126) (lf 1122437) (lf 1122437)) (lf 132503030849705) (lf 1761367) (lf 876635)) (node (node (lf 117108525703317) (lf 128658162139236) (lf 117108525703317) (lf 117108525703317)) (lf 66524279119897) (lf 1144036915530088654) (lf 3440961)) (node (lf 12819095707) (lf 139101174472877) (lf 66527500754985) (lf 15704563818)) (node (lf 89462576903014139050622984) (lf 55531042054213) (lf 139104127590605) (lf 15435874321))) (node (node (node (lf 368657) (lf 138550948364346) (lf 368657) (lf 368657)) (lf 12550824083) (lf 696393) (lf 140203706269886)) (node (node (lf 118209782145171) (lf 139654083887216) (lf 118209782145171) (lf 118209782145171)) (lf 106115288703129) (lf 8634112179769926238370) (lf 3457383)) (node (lf 11476967587) (lf 69823216705591) (lf 132506789404841) (lf 12482723847)) (node (lf 8560118009301034123400) (lf 963883583311200390) (lf 132507192090855) (lf 105563317338136))) (node (node (node (lf 1695889) (lf 15301640264) (lf 1695889) (lf 1695889)) (lf 846777897163456660) (lf 999920078253801626) (lf 3219847)) (node (lf 828750302635262088) (lf 103916399648939) (lf 1062977070778040484) (lf 3187075)) (node (lf 125906229436579) (lf 140200551866527) (lf 130307900334251) (lf 15704342535)) (node (lf 4094042157) (lf 1053955576194228418) (lf 9372026984762366017742) (lf 11274879016))) (node (node (node (lf 1712273) (lf 119861129461846) (lf 1712273) (lf 1712273)) (lf 1515577) (lf 1135028616763703452) (lf 3375413)) (node (lf 12684861595) (lf 35738221977629) (lf 127008828350631) (lf 12080021509)) (node (lf 100616656707747) (lf 12953575613) (lf 62129722662989) (lf 12214255633)) (node (lf 11879702695) (lf 14966972615) (lf 16175145169) (lf 117659824472116)))) (node (node (node (node (lf 73735) (lf 138550679928886) (lf 73735) (lf 73735)) (lf 132504104607913) (lf 14430027926) (lf 8389500989)) (node (node (lf 7822122132367603810436) (lf 139653278580836) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 66524279021593) (lf 761937) (lf 3473761)) (node (lf 14966841503) (lf 7084401006900703232156) (lf 62129454227497) (lf 16912523388)) (node (lf 89464347826477860678565896) (lf 125908377247941) (lf 8855504637150434525356) (lf 16107044881))) (node (node (node (lf 1417361) (lf 117660629778496) (lf 1417361) (lf 1417361)) (lf 1387141674337476628) (lf 8120868889) (lf 17114800369)) (node (lf 7896026205551422750854) (lf 136901614280857) (lf 1603338648727093284) (lf 3408241)) (node (lf 12013854883) (lf 106115691405487) (lf 136904835899561) (lf 589831)) (node (lf 102815948431523) (lf 4899528773) (lf 140203907735783) (lf 119856968712216))) (node (node (node (lf 1433759) (lf 16643981384) (lf 1433759) (lf 1433759)) (lf 1396146674501730326) (lf 6241869909) (lf 3178765)) (node (lf 102815008776339) (lf 105015911276699) (lf 1892455) (lf 3441021)) (node (lf 125906229502117) (lf 9371810785588751548590) (lf 131407411765419) (lf 16643981319)) (node (lf 15906218155) (lf 15906480331) (lf 9372026984762097385646) (lf 125355600674856))) (node (node (node (lf 10403111059) (lf 131955757547606) (lf 10403111059) (lf 10403111059)) (lf 66524279136309) (lf 8523604059) (lf 3522869)) (node (lf 14832378013) (lf 106115557187765) (lf 1044962122311188646) (lf 12483338298)) (node (lf 127005875314855) (lf 12953559225) (lf 139104396091627) (lf 12885426193)) (node (lf 12819226795) (lf 7583965263) (lf 1851570) (lf 128654940913716))))) (node (node (node (node (node (lf 1597575) (lf 102266795671606) (lf 1597575) (lf 1597575)) (lf 8781505959783715651750) (lf 131955422757008) (lf 1040509)) (node (node (lf 46732801155093) (lf 126458467762266) (lf 46732801155093) (lf 46732801155093)) (lf 66524279136297) (lf 122610245099727) (lf 3522871)) (node (lf 4228128799) (lf 103916399665309) (lf 66527500755045) (lf 14630469637)) (node (lf 6715398561535624495238) (lf 15235326147) (lf 130307900350637) (lf 14228267092))) (node (node (node (lf 1237127) (lf 117660227125306) (lf 1237127) (lf 1237127)) (lf 12550840499) (lf 8120885333) (lf 139104060407996)) (node (node (lf 47832447000599) (lf 139653412798566) (lf 47832447000599) (lf 47832447000599)) (lf 106115288719529) (lf 15369789635) (lf 3391845)) (node (lf 106113677910173) (lf 9298023808193998979228) (lf 66528037642281) (lf 10201653272)) (node (lf 97318121808009) (lf 1026937276964839556) (lf 62129856929895) (lf 16912621692))) (node (node (node (lf 918828892453732484) (lf 131954281152576) (lf 918828892453732484) (lf 918828892453732484)) (lf 99517816152213) (lf 122610379350219) (lf 16980517057)) (node (lf 88520954929301) (lf 7084382990303170461848) (lf 130307497681061) (lf 3375481)) (node (lf 1351717) (lf 140200686117047) (lf 1117020816129425576) (lf 14362402902)) (node (lf 129205167055019) (lf 129206375243971) (lf 140203773485287) (lf 136349643374616))) (node (node (node (lf 139273) (lf 125358553464916) (lf 139273) (lf 139273)) (lf 100617327796375) (lf 121510733455517) (lf 3260687)) (node (lf 981871590655615122) (lf 855787295844155546) (lf 131407277777123) (lf 3408255)) (node (lf 8412526040113757855876) (lf 1581121) (lf 1062978719843958954) (lf 17046757502)) (node (lf 15906218149) (lf 8707854109071898132676) (lf 111225344864161882050265136) (lf 138549740404776)))) (node (node (node (node (lf 873787397950718084) (lf 117659958689846) (lf 873787397950718084) (lf 873787397950718084)) (lf 97318524526761) (lf 14295793812) (lf 1040491)) (node (node (lf 117108525670547) (lf 138553095848026) (lf 117108525670547) (lf 117108525670547)) (lf 66524816023605) (lf 140202699612319) (lf 3277119)) (node (lf 12819112095) (lf 106115557138605) (lf 62129454243913) (lf 15435874309)) (node (lf 8486322024707295297670) (lf 1017924579749298371) (lf 132507057823949) (lf 14630920282))) (node (node (node (lf 684626317392527492) (lf 128655343566906) (lf 684626317392527492) (lf 684626317392527492)) (lf 12282388643) (lf 8120885321) (lf 17114718399)) (node (node (lf 118208171548823) (lf 139653681234026) (lf 118208171548823) (lf 118208171548823)) (lf 136901614297257) (lf 15504007331) (lf 3359079)) (node (lf 864779649745649808) (lf 35738356211759) (lf 136904835916005) (lf 12080701492)) (node (lf 6789194545579406164104) (lf 127007486173379) (lf 62129856897071) (lf 98966247473176))) (node (node (node (lf 9961593105864873607174) (lf 14227767368) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 846777897163571348) (lf 122060556427466) (lf 139654890127552)) (node (lf 828750302635278484) (lf 105016045559987) (lf 128108474179749) (lf 3473785)) (node (lf 99517145063587) (lf 105015911309471) (lf 131407546245323) (lf 15301927012)) (node (lf 1053944579064430763) (lf 129207314800843) (lf 140203773485231) (lf 100066832859176))) (node (node (node (lf 1187977) (lf 136353669906516) (lf 1187977) (lf 1187977)) (lf 828762948696850582) (lf 139103053717661) (lf 3424553)) (node (lf 4093878293) (lf 35738222026805) (lf 131407277777063) (lf 1187973)) (node (lf 56628540153895) (lf 11806208975238511067168) (lf 68727060930667) (lf 11275477032)) (node (lf 7449468967) (lf 13893198023) (lf 16175194345) (lf 105565196386356)))) (node (node (node (node (lf 1220741) (lf 128655075131446) (lf 1220741) (lf 1220741)) (lf 106114751766697) (lf 122609976533143) (lf 876603)) (node (node (lf 117110136316053) (lf 131956697071716) (lf 117110136316053) (lf 117110136316053)) (lf 35737953443865) (lf 1144036915530088606) (lf 3473729)) (node (lf 14966579355) (lf 139101174472861) (lf 57731273269289) (lf 16107217008)) (node (lf 89464347826477860678582308) (lf 117111747289283) (lf 139104127590573) (lf 15436226662))) (node (node (node (lf 630801) (lf 139650460008506) (lf 630801) (lf 630801)) (lf 6863008549520194945170) (lf 991317) (lf 17114833145)) (node (node (lf 118209782210711) (lf 138555109113976) (lf 118209782210711) (lf 118209782210711)) (lf 136902151184565) (lf 1876069) (lf 3539303)) (node (lf 12013838499) (lf 96114251527134608856825886) (lf 136904835915945) (lf 12483354682)) (node (lf 8560118009301034107016) (lf 1035941177349128326) (lf 140203907735787) (lf 10201137176))) (node (node (node (lf 1302663) (lf 15435874376) (lf 1302663) (lf 1302663)) (lf 1499191) (lf 120960977551514) (lf 3449251)) (node (lf 120407194837147) (lf 103916399648923) (lf 1044961022799544484) (lf 3219847)) (node (lf 99517413531813) (lf 140200551833775) (lf 130307900137643) (lf 15704580202)) (node (lf 11879686315) (lf 1053962173398221003) (lf 9372026984762366017710) (lf 116559507521576))) (node (node (node (lf 10134659219) (lf 125358687682646) (lf 10134659219) (lf 10134659219)) (lf 35737953558581) (lf 1135028616763637916) (lf 3391797)) (node (lf 14832345243) (lf 68723839311925) (lf 131407143297191) (lf 12080685108)) (node (lf 127004935774371) (lf 12953575609) (lf 62129722662957) (lf 12215001142)) (node (lf 12819243183) (lf 16040714439) (lf 16175145137) (lf 119858847760436)))) (node (node (node (node (lf 188423) (lf 139650191573046) (lf 188423) (lf 188423)) (lf 7084346957107568115856) (lf 122060220711062) (lf 1711436585126035516)) (node (node (lf 7822230218758660702340) (lf 128658296356966) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 106115288719541) (lf 663585) (lf 3490145)) (node (lf 1318945) (lf 9298023808194401697964) (lf 66527500738633) (lf 17046741118)) (node (lf 97318121824421) (lf 954875284410613892) (lf 9298240007368015970476) (lf 16107315312))) (node (node (node (lf 1679505) (lf 119859653066816) (lf 1679505) (lf 1679505)) (lf 1387139475112755220) (lf 991305) (lf 17114800321)) (node (lf 1253401) (lf 106115288604825) (lf 130307766132963) (lf 3441009)) (node (lf 15235080355) (lf 106115691405471) (lf 136905372803241) (lf 1105992)) (node (lf 129204227498147) (lf 40136939708425) (lf 132507192058063) (lf 125354526933016))) (node (node (node (lf 1695903) (lf 16912449608) (lf 1695903) (lf 1695903)) (lf 101717107957927) (lf 8389369947) (lf 3195149)) (node (lf 120407194820755) (lf 105015911211163) (lf 1612349146718330950) (lf 3473789)) (node (lf 6641602578041397330052) (lf 9371810785588751548574) (lf 129207851638955) (lf 16644104312)) (node (lf 11879686309) (lf 14832771277) (lf 1974385) (lf 126455112319016))) (node (node (node (lf 12013723795) (lf 136353804124246) (lf 12013723795) (lf 12013723795)) (lf 35737953558569) (lf 6376087583) (lf 3359031)) (node (lf 12684861589) (lf 106115557187757) (lf 1071984270166769830) (lf 12885991488)) (node (lf 100617059360931) (lf 12953559201) (lf 132507057873101) (lf 12886089792)) (node (lf 16040452267) (lf 7583965261) (lf 2039929) (lf 131953475846196))))) (node (node (node (node (node (lf 1335443) (lf 105565330604086) (lf 1335443) (lf 1335443)) (lf 1450033) (lf 121510330671253) (lf 1024107)) (node (node (lf 99516071190675) (lf 128657491050586) (lf 99516071190675) (lf 99516071190675)) (lf 66524279136281) (lf 140202699612375) (lf 3178813)) (node (lf 4228112407) (lf 139100906021045) (lf 57731273498697) (lf 14630821978)) (node (lf 8486285992611741450374) (lf 13624729795) (lf 139104127639757) (lf 14362001425))) (node (node (node (lf 1368199) (lf 119859250413626) (lf 1368199) (lf 1368199)) (lf 12148170915) (lf 712777) (lf 2089087)) (node (node (lf 100615582834835) (lf 131957099724906) (lf 100615582834835) (lf 100615582834835)) (lf 106115288719513) (lf 15369789603) (lf 3424613)) (node (lf 106113677910169) (lf 1564735) (lf 62129453998121) (lf 11274616839)) (node (lf 128104984289445) (lf 1630279) (lf 69826572574827) (lf 17046683665))) (node (node (node (lf 253969) (lf 136352327729216) (lf 253969) (lf 253969)) (lf 103916265447573) (lf 122610379350171) (lf 16712081601)) (node (lf 101715094462613) (lf 9150449853405433594024) (lf 125909316706469) (lf 3408249)) (node (lf 55528357437477) (lf 140200686117039) (lf 1117024664621465768) (lf 14630469639)) (node (lf 129205167022243) (lf 129207314784459) (lf 131407411994831) (lf 138548666662936))) (node (node (node (lf 270353) (lf 126458065109076) (lf 270353) (lf 270353)) (lf 105015642742935) (lf 139103053766861) (lf 3424537)) (node (lf 981886983952621714) (lf 846779546229620890) (lf 128108608643271) (lf 3441023)) (node (lf 1368103) (lf 35738356260913) (lf 1071985919098699946) (lf 10200743953)) (node (lf 15906349229) (lf 1695823) (lf 13577312605488242360368) (lf 139649252048936)))) (node (node (node (node (lf 172037) (lf 119858981978166) (lf 172037) (lf 172037)) (lf 106114751783085) (lf 120960574849172) (lf 1040475)) (node (node (lf 117110136283283) (lf 139652607492186) (lf 117110136283283) (lf 117110136283283)) (lf 31339638497305) (lf 140202699579599) (lf 3375425)) (node (lf 14966595743) (lf 106115557138589) (lf 62129454243881) (lf 15436128358)) (node (lf 1384489) (lf 1613893) (lf 132507057823917) (lf 15301640209))) (node (node (node (lf 756683911430455428) (lf 131953878499386) (lf 756683911430455428) (lf 756683911430455428)) (lf 12282388627) (lf 5839069209) (lf 17114587327)) (node (node (lf 118209782161559) (lf 136355548954736) (lf 118209782161559) (lf 118209782161559)) (lf 136901614297241) (lf 15772442819) (lf 3408231)) (node (lf 864779649745617040) (lf 35738356211743) (lf 128108608659625) (lf 12214255623)) (node (lf 8560081976655523119240) (lf 127008023044291) (lf 69826572574799) (lf 100065759117336))) (node (node (node (lf 1302673) (lf 14362001480) (lf 1302673) (lf 1302673)) (lf 828761849185206420) (lf 999920078253801626) (lf 139654621692096)) (node (lf 828746454143238280) (lf 105016045559979) (lf 130307497435301) (lf 3506553)) (node (lf 125905424130211) (lf 140200551866551) (lf 131407546245291) (lf 15435874311)) (node (lf 1053944579064422562) (lf 129207314768067) (lf 140203773452495) (lf 102265856147496))) (node (node (node (lf 1319057) (lf 138552693194836) (lf 1319057) (lf 1319057)) (lf 855785096552431766) (lf 1135028616763703500) (lf 3457321)) (node (lf 10805813403) (lf 68723839311931) (lf 128108608413863) (lf 10201636888)) (node (lf 56628540203047) (lf 11806208974138999439392) (lf 68726792478821) (lf 12080021521)) (node (lf 7449600047) (lf 14966972619) (lf 132507192074417) (lf 12080185396)))) (node (node (node (node (lf 1351813) (lf 131953610063926) (lf 1351813) (lf 1351813)) (lf 132503030833321) (lf 14899929286) (lf 745531)) (node (node (lf 117110136348821) (lf 136354743648356) (lf 117110136348821) (lf 117110136348821)) (lf 66524816023593) (lf 1144036915530023070) (lf 3522881)) (node (lf 12819095703) (lf 139100905971885) (lf 66528037642341) (lf 16644087928)) (node (lf 89464347826474012186542088) (lf 125907840311491) (lf 9298240007368016167116) (lf 15704342545))) (node (node (node (lf 9887797121271134814212) (lf 12885491776) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1482805) (lf 696345) (lf 17114833137)) (node (node (lf 6715326495144419672198) (lf 139654620758136) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101716973658265) (lf 1603340847951945796) (lf 3285391)) (node (lf 15235063971) (lf 96114251522628260181950494) (lf 136905372803301) (lf 12885426183)) (node (lf 102816082665643) (lf 1035945575395639430) (lf 132507192090831) (lf 116558433779736))) (node (node (node (lf 1433735) (lf 15704342600) (lf 1433735) (lf 1433735)) (lf 1396149973103861798) (lf 122060489179290) (lf 3482023)) (node (lf 120407060603027) (lf 103916399583387) (lf 1062975421309026468) (lf 3391869)) (node (lf 125905692598437) (lf 140200551833759) (lf 131407411962059) (lf 16107044871)) (node (lf 11611234469) (lf 13758980293) (lf 8855513644349823500462) (lf 117659019165736))) (node (node (node (lf 10403094675) (lf 126458199326806) (lf 10403094675) (lf 10403094675)) (lf 31339772813353) (lf 1135028616360984732) (lf 3424565)) (node (lf 10805813397) (lf 95509714830349899919622172) (lf 1071984270166999238) (lf 12214902838)) (node (lf 100617059377319) (lf 12953575601) (lf 68726792429645) (lf 12482723857)) (node (lf 16040468655) (lf 16040845519) (lf 8892402629997261095088) (lf 125356405981236)))) (node (node (node (node (lf 319495) (lf 105565599039546) (lf 319495) (lf 319495)) (lf 8855301943827497320592) (lf 122060220711062) (lf 16980484317)) (node (node (lf 7822230220957683957892) (lf 131956831289446) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 101717107974313) (lf 1585318752055590944) (lf 3514795)) (node (lf 4362346527) (lf 9298023808194401697948) (lf 66527500738601) (lf 1187847)) (node (lf 101716168335525) (lf 1026932878448541828) (lf 9298226494919463764140) (lf 16643981329))) (node (node (node (lf 1417373) (lf 125357211287616) (lf 1417373) (lf 1417373)) (lf 11363464596172608667668) (lf 598041) (lf 17114734785)) (node (lf 2214797335) (lf 136902151184553) (lf 128108474425541) (lf 3457393)) (node (lf 12013887651) (lf 140200686117051) (lf 1117024664621465828) (lf 14227767303)) (node (lf 129205167038635) (lf 113813212455107) (lf 132507192058031) (lf 126454038577176))) (node (node (node (lf 1695919) (lf 17046683720) (lf 1695919) (lf 1695919)) (lf 101717107957911) (lf 8389369941) (lf 3260685)) (node (lf 120409073901723) (lf 102816351084699) (lf 1612349146718330918) (lf 3539325)) (node (lf 8412490009117514285188) (lf 9371810785588751483038) (lf 1071986469458690250) (lf 16912449543)) (node (lf 12685025453) (lf 14832738501) (lf 62129856946257) (lf 128654135607336))) (node (node (node (lf 12013756563) (lf 138552827412566) (lf 12013756563) (lf 12013756563)) (lf 35737953558553) (lf 8523604047) (lf 3408183)) (node (lf 14832345237) (lf 106115557187741) (lf 1071983720075411622) (lf 1089608)) (node (lf 127005338427555) (lf 7121298999747529801888) (lf 132507057873069) (lf 589841)) (node (lf 12819226791) (lf 7583965257) (lf 206716307046456) (lf 136351522422836))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x932342c6990d0928a635984dc944f002403d89ac944b15741744a23809e00e4510c07f01c5004637687210021287e2508a1d844617ea50dc2bd06fd279e4f389d8943308d42fd49ff93fe10624f3c9e70f1a18d430787a8942f082c2b589a693cf00e401e84748527279c1498774942b08944bc4a138a5a13e2508c3af082d283e21e87a0941b1b0435f4a0b884e1e22504c2250bf5281e11485fa93f712840ac852f09a927de2b584b88d3f14ac268469d8d3e1a72474c04f0e42025404780b68cc7002407089ac8cab0ffc3c0454f93b6014c028803d007600e44fb89d90c6a18ec31e87a50f3a18cc3be847508ee153c2ce85d70caa17e447482e28cab1e642b6845900a21c8401d86ed0bf608ac4798231044a1dd40e5877104ea0b9417a84490c3a1b6c32a86770d4e08ec04189fb0f2210341c784b70a321e022a7c7a513b61164390803d00761bb42a782e1045623cc112877513fa1dc413a85690b420bd41cc861d0ab31b6c32a86770cc608ea2a7c7210dda15642a785fb13fa23ca502c5b50c65280e09f85fa91d3038447485fa940310e43c049ff814609624fec3cf11d60b7c22b49fb87321344275838c93ef276c390803d00721bb431187a513ee23cc16a847508ae0f3c4fcc6070f3127de31189db00a600f401c847513b218ec31985fb11d20024070845705d2156c1e948e980a6014439086ed123a23a42eb49db93b61e244fac4270f0127ce037806d057627924f8c769012a0acc06949dd809e1c840638075016d276e4ed89dd13e11b8637086e38dc61ae24f8c7a913df18143d249ed8bb6157a4f5c22505c527a619382eb06fd279e037806d04e609ec14387710ed2279604a80d293c710fc3c049e180de01b44efc0af055e03424eec9cd00a6013c231849693b700e401e848708ea18d44ecc7a113af10f43c049d58b4a13724e9c4410ed1248e2588922936f0e9c4db48ef810623ba4e8c08f04a1273e0a484b8939b271c3c249cb8a5a176a4e4c569096d271e2198780810b021411e49c582da137a4e1c6e70d031b2c34046b18d961ac2496c149047224f449649bf815e0a9c068429380de01b41398293137d2706254855e937f1da405780d0937b00f401c84768967001c00484b2923b1c8437684ab123926ee10581989373082c2f149b78b4613724dac90f097126ce0c084fe936314743c049af87a611324d6c3d308ad1a5e038806d0a02147c0da876c8cb3196434b48d591aa1a9a4d5c2a30446092a4d4c3ff0bc1269e1ff85e887230e4425b49a5814a0ca412c49a38ad218924d0c16d09c1267e113822900192676320879c933719043d249998ad6145c25b41218242194e329804c91c30ea41ff85e10d721b8c470432f823e0cbc1b6499785da0daa4cac16709bd196e32d8036932724f425c431f87060f5c1d1431d863e00fc18e499180fa02da4a1c3151285263e2df817f09f126061d88980931b0f7c1ce498b80160ebc27b84fb0b7e06124c4c3df074526164c289870fa6146c42949878a4e14643ed4985912a216429087e091eb11a447a49778622093233dc67b12ee17fa4c1c215036926062de84f692ff09cc301497d8576180a36ac92f0d451a3629e864c8ccb199435b868c8d131b54344497b875213724bcc4a30bf525de32c86d092eb089417d824a92e717e42b0497187020ed24b7c2a30c0525b607082e892d7163402246718cb219c24b4c5790bed19b6365866c92cf11fc314496591aa19da4b1c5a909b925862d4850309bd256619c895892bf08ac1a782e28db307fc03046878cea1a4217bc68705ed19d636c86748d4b1b64352468f91ca19a233ec67d0dc61a3a364c6550d912576115830105c5256e18382e292b308ac1354957873601124aac223054609aa337c679032e195e32b866e92a712144a8c3cd08ad253e2ca80448daf1b6436b494d91ca19ca499c9330cdd252e244841e9293168c27c4947879e115a4a2c6590cf5250e18980449283088c14f826c927f0ae4301493d8d5219e249dc6e30dc124e649786c4926f1b2436586bc926b121c20f49338d821b32008c22f045a0032007c011001e08f2486c90d0ce924c611182a304d924be37186ac925b0e4c25d492b861a0112494c4d509a60f842c78044924f135426983e10739247e1fa891e924b17441fa80609247071c2b3492182ea14d427d491f8406018248ec4ad0019246e1ed845492331ab43718668922f0b542284915836e0b92489c4ad0bf5244625385fa921f1a94486c6d90d8d242e34186b38d821aca484c353092218ca483c62505a617ea482c2e31207046c228490181c21142354c6570d5123fe0b6825691fb0f8c2af48fb882e22f247cc4a90bf523de26b84d10a76057247ac467008923ce1188233001923c62b0856703ce0f6c02248ef871e1032331c083081919760ff81428ca7198c01b86530cb923b62d284de91d712bc1e7856491d312bc258800c91cf095c36288e58dc619f2471c3950811238635684dc91bf16242c3804491bb0f3446dc48b089923661e4838c91af198c02648d58caa1b6a469c3850706157a468c0af0835142e28585fe919f145c2ff48cd87321032465c0950819232604a824e918f0a3440348c5900e230e14b87cc918310a421e884e917f09ec14087ec917b22ec21a842910c122ee436842110f9) (q (ReplayFast.packedGroup 6 0x71c52c43fb87fa0fec3294ad9812e0c3c1264ad7822a039256ac599008a0e6c26b4ad383fa08040a14ad182fe13fa567c1c70afa1582566c57d0abd2b2e02f83ef1593159c39a81c8958f182c562c60710592b0e014802508352b063048607110d0cce1958333100d2a7608a80e28adf2a74453856f11292afe3d7843f10112af6410843f0f612aee3e4843f10bd2ae63f388a513422072249c49307ee125c02d81190bb613ac20d4ab780b6126224ac4b1044e17ea249c49500ba124a55ac05900aa1262559c5ed0be2157a558c60b155f181441a4aad895e17ea555c119017129165228aa9887a11043da4a458f8a10fc42d4971948a25c2553c11901752a9625584f69547089c2fd813704952a861268253044e057a017c06d005d2a7e54f87cd04fe1eaa54fc29504fa1eba54ec56d0ae2224a54dc00b027e0f442b34a99895e12c40064a9793b62a5623a840893b7103407f84088eab276c2308754952702cc1354a538c12182c4134a45885211043dc4a3d88521c0a4c5c383072a1d823a8c00704521d424b8c87d08561f124b1c7f308521ffa4aec04101c51d96014802709fd1d862af87350b411d7626b872d82661cb23acc5250bfd1d5622284650e6a01123a8c08f0e9b093c12681e302bd1d261e783c7088a0e7c20447458512052411c4741865209f41b4473d901208b411787068e730f3c1c647358abe076c2b3473182460a541b7472d83ae0572394c32904fa05b412b87258cfa0da234dc49f0d3617a2390c50914791c76255898a8e2b140c4b1400d8e2a0032381c7030e891c6e38087408dfb1bf439c46f78dee1cc238bc71b0eb91c4e38b87548e1f1c743a8470b8e261d32383c6ff0e791bd637a872c8ddf1bbc39246fb8e1e1d22378c70b0e691bb637887288d6f1bec390465f8e0e1ada0f8c33912b9008e376865e8027004c011406183e225c2017c013005d00b6009802c800b0014030400380060182000c00100c100363ac800c8e8b1d1400647418e82003239cc73900191cc6398800c8ebb1d8400647558eba00323a8c76500191d363aa800c8e7b1cf4006472d8e5a0032392c72500191d263a8800c8e6b1d3400647298e520032390c73500191ade3a4800c8cbf1c84006405780ae003202ac055001900a6014800c804f009c00640238046003202cc05900190096012800c806f1adc32f8036866b16a419a492d8a4224b24c5c0051315273e1168a5293230a9c522495b844a256a4c7c509139d2636256898e924b00a44924921895a24824c4c2b512e925c60388a9292d314ac4b4491f805225c200cc0191319101600c8988880700944c8407380e6100a1d9c02907650ede01483b6877300a41dc43b580520ed21d0c019074100be011802e880301cc202409980e6100200ac0150131027600a809c8137005404d409f802a027a10ec071043908860388220825f01bc097402d804600b2095c06f02550e76014891e816f009405b40b9804a02e20c5c0270315061601381848177009405d421f80320e72050c01501410596038821e802f005c0b2412d80de04b20c4c02703110636013818c830f009c0c343a380320e8a1cfc019073d0e9600c83a482c7005c0b1415f802e057a0b0c01702c1057600b815c94db00545364a3b87ae28ea18fc019063d2a4e0ea821e9523048c145836a951f040423b8a8d80860c92545c3cd08992a261e68564950f0ec427f4a85879a157a541c3cd0952171c2af4a818a6a180a53fc3cd07f129f61c084fa94f7055c0da46cb8aaa115233bc6cb0ced29e608a82e28afb15f42bf80448cc306fc170404d8cc2013253bc1db039507be0f781ed04ad29d653a86c190da1afe21e884c88bb1174431469b8d7e1b0434d4a758c7a190c539c8710c0a21ba538c53b0c051996332804c92e725cc1704a6f85d6020c11d4a6d80ee03c404f4a6b827604e4170494d929a096a534c1d705c1299e2d18632866b16ac2d6804d0cca0cd2532c1c705c1298e11282e094c318643244a5f890e18ca371c5e10d5b1b8c3564a5d884e213252dc3cb0719296617482e101e623c24b5c5690bd116662c7896a8b2f165c021859894af05ec1344a558a3626e2529c18104e12946020803f0b350d7608b811b08310d6e1ae805b06b5293e236846b0089293602080430635292e08d835e94930ffc2d2850d0ada1782523c24f049603f404d4a45868602ac1354927924e006426a4a4384fa0ca412b46d9804e1b62520c0150032103251ec149147a273a51fc75d00c11b4e08b841e8cc31b4c3304a3d927a08e251dc38307a51b5626e86d5096d28e6319833f0ca128de1a78270946b082c2f44a338a0612da353c6cb071e1a9c25b499f8dda1c844cf496980e601c42d9896894631e04213854e945b08ac2fd491d8a9e279c23184210f0923ce36586a68ccf1b2c333454f93ce153c23189cc8a9f1e9448e854f0c161de22a7c9e713b61e2420b86ed0e4223cc1c3845705b6153c4dec6050f5124764f38a2d13b61e2420c89bd082e1c840298a31015217ec48e8389076928c620c804f0dda1c84029803d016e01d42068419001217ec51384a3073d28be2ae8456945b1e244eb87a113b600e401e84770832105c05989e100721bb43908053145a0ebc48e80110bf528b61da89710712103450e8098945716c44e24699811e) (ReplayFast.packedGroup 6 0xc9c150820b174e1bba62ec2730532093404886ee98231bfc6288bfb0e2615ec00685810de2008c46f85690502233c36386a50632145c25c814504a202446084c5b8b4616a43b286fa97f718d45fd4c59849a094415c815e97f71bfc012802712621bdc01188df063215ec2c0856900aa015c3878c4d06c21bf41988c5117f60934078895b18af184435b4bfb801a1bc415d82b90dde1bb4105851b174e1c1c5fd869498a3314412186ff0c3e2b0c205870308421c6a628c6ff0046237c6288091012e31563778c53886e1c6a628c6ff004a004c56180cf189f1c1c381842f0ddd313662686430e25313637f8ac31479312e25484fe98930bd430e41eb82d607ac26f4c47854a09ba622c4a90b923012621c1110171310624484188ccb0ed420f43378cca0cda61fc0b504e1308e0c38201184530f62268c3b87ee157a61cc5cb091618ca61bc4f5083d30d62f6863298670a9c0578958986307fc0c34c2f8d5a179a616c30704a130ae10583ff0bcd30a60658bef0831309e29984f8984b07141744c2383f21582610c1c50acd307e1018360983b07141a882e89837072c173499784ea0ca44cb4c1981a6305e08580ba982b15c430e4c13830a13fa345c1f9039500de01b868a982311043774c0f8d0a096a606ca3d0e25302e18082e092cf0c9c23c86328b5f16bc4b344838b5e120c3144c0986da03ac1b44c0785a607220f7c20903de178a602c1c50ac1300e19882569803147c0a489b5936a17fa5ffc11b022a0b925fec4fb0b7e0612520c0ad02591c06201805d07691bfe37f8a4108661c025fdca0d134d2fe61d489d49763052428d820b17621a4c1b44bf781a6033c085812c97eb04b40848bef08a12fce2e38ac897e30fbc22a4bef821e04b25f6c5850b0601125f5c2bb17d30254126459f808200fc2cf4be7862e0c640224be581b211525f1c2e303b20ba219ac503131e1c840b686a305ea24bc47284df04b6095c083833497c30bbc39449378bc224dc2ff4bdf93d60b9c0fd8a7697bb05642694bdb82922ec25ecca5517af1a9435d4bd5869e0b825e9c35701712c3e2548b0e97a30a8c1344bcf856625d25e6c48f0b9e18ca5e5c111016d2f2625584ad0e15255e205840d0202255a495cad912552b262fc8ac8978f147c2ff4bc5800600140124bc38b6613e25e0c41b07e6247a5dfc3f5123d1a7e1cd869e921b243411d4bbd8ae217a25ddc381073d27de28d89f697730e1c1f683b293ef05244fb4bb78292065a5dac06b00d2179a4a7c593129d2ece0cd81490f1d2ec647984b8975f1aec2f04bad85220a244234bab8e8218444014ba98a62180a5a6c22d16992e9e14a812306d92e962048ba387062e861eb839e97332d2c2074b4586562d123a0cb990e812e7e213888097330b2c55847418c2222e45cc8741160b21c4576c43310bd1d063f3864310961904459820b05120bb457686750d221d04398836f160a20743e4811d005e217c0688427015e2202576c7e70c86212c14482ed0476020c5cb8aec973b2204213885e8d4319643504b9b886a21c25ccc611116e18445804b9788c6102a5cac09308152e4e33b823a97230f5c22a4b8f87fe1f4a5c6c21f09ad25964b2823a971710dc3c14b898e7e10cc39d4b87887e1cea5c2c8511707109c4394b7b96f621ea1fdc06b07f52e06213874296ff109c3bf4b7d884e214a5bdc42710b12de6296860296ef1f5421987d296eb03dc0964b7396da21ba5b8c2af0c052dbe210887e96db10cc42e4b09961220e2595c52d16552dae213887e95e70cac1768af296d320ec213883696cf10fc41b4b6590fe109c42e4b5196a211325b1c57909a12d8626b8b5f8e5a15920f6c1ed10d92d7621e885c96b708b45acc4b10bf52d5e5a5840a93470bac4d14b55885221fa5a9cb4b08a92d4608a8454969f060c27f4b4d82fa09a25a5c0f100ee0052473c51302da239c2ff4b318b021892360cb310d812d2621e87ee968f0bbc5a2c12306d5117e3b88001000a000c37a445d88be11725a1c43d10a12d0628484ba967f000c3764b3d80061c4a59acb3510f92cee057826b083609bc116822f08120e040134b398f3e2cde21e877e966b109c42d4b3387321022598c43503d92cbe3fd85a70ff92cb625184d29657128457883af124d2ca609c81c8964f19ac0ca4b2590960ca440e4b23845a08bc38741ed8866216a0cdc06500d2066a0f5c1eb03da06524f0c7750ed227843c44b21912a169c4494b1f8d0e08ea58ec4b1037a158258dc0050002009a58ac4a10af22c5258cc4a30b0a135a58bc4a1162b14ac26943fd8ae60ff42f0467b8cf608e2589c08308152c461f78a3a961f16cc27b4b0d845e17ea585c93d04792c2621988368f271e4c3a78652960f05244774b058e621d043e482af103923be3528675097623bc11e4b03815e1062580c43d10bd2bfe26a84d103ca057257ec20b06d12bee057826a95f3082c3984af7914e0ffc42b4a5d8842297257ac53709a52bce105828906d12bc6250852d09ed2bbe10589a68f1b0e641c6465f8f1a001400080030cbd1ca6105872895db1844575c617111d2ba6116818695cf2b9c14b828d0f952b9e3e882910fd92b96572828505221fa2572c7cb04f61f323a2c2ed0e892b8e308860f104d2b860dc856295bf10341c0841a95bb123c248800495b7))) (q (q (ReplayFast.packedGroup 6 0xde01b82f88cbf0254207447f838e1582214c6a90d9a17fa149c17304d1018e32f87a113a611fc36288e50d8e19d40298051009e1c7c22f865f0f42018c3be806f00da10d42148a310f0a1e244df82930eea1a5c15e876d02922c4c11e469780e201bc03680d101a6028c3b889e904b111fe0298051009e1c7c22f865f0f4211043b4847f086a17fc214878505261e2223fc71f0cbe1e84031877d096a00ec280851f0eda0af423f86968e3f197c3d080630efa1c7c3c2806f00da11044f8471f8cbe28043d046eb86c60dfa364c43f0ed1197e031877d0c0a120632187a480c7018c24089d8847f19d411f448193ea09544f189e088ff1b240b143fd84462f420a3c297178d018e38f80630dd61dd4198865f0eda09f447481470f42147c5e386cd0d8a1b44506893b11ca19644ca862918061e7423f848102d2082c52a83fd009a302432dc5750cb51ae613e85090d1305b426f86558d6a1a14601414793de197c3b681470a3626720a3c9ef0c821e74474865f0eda082c0a38695141a19542f341478cbe1db410588e913de247430c877504fa0cc438f806318120db41b4811f05d618942b485e30d7a1ae430888f30d0224ec25c8c030b5e051c0a4816905f21a2446b48e993de168c4e388e90c821e742d38799120e18445048778920f27bc48e865f0eda0144313804f138e014c22f8bab02921de44cd89070ac1266e3b686410f3a146c105856909721a9435d89a70f0123a61b286270f42193c3ba865f0eda09f428f89ef123a0144027805311d2117c0a48c01134619ea474c6110c1a1de43cc83070af6189216fc2df0bf5197e474879d0cbe266c3d046c980e201b40da81310365197e3ba88e90f3a1b242d1828113621b1447286c70cea288c3ca85b10f3227bc027805100a61dd4307865f0662189c1b28361138e15ec2af8561079e32fc30882590ef2028c0e3895b0046117c119808114de0b8a65fc04f007232fc00381c701c532fe028803b004603840e44cb9870e0ed2511c9c70a6613e40b38c028d9323a43ce877519721e8414089950dce1b244d8c9b10bfd26563ba828106620144313804f06ca0d844e380530c0a18a430686110c1e1e9423c87990ef2197c48e857b089a11441e780e11446008c0e38a630ac20b8422f85b305d61e5428285ff0cf61b340a286b3132a050a65cc8e90f3a266e302899a965314f449f49dd88661e12474c5dd06ca189c32785dd06ca189c25a89c700e201bc03680510076014c51888e90f0a27743b482c301a632e449f864d0a0214d43c087950bb616a465285690ad61e642b0862504920c1c59481ac93bb12d447484370f0923a63c08a0b146201c40368051007600f4204840b073e002c1c0841b13ba23a43018163197b14d40c681ac8ee3020c11d80950ee1262e1cc898a9977176c2b04cb980de01b401c80d301a201d404f4ae984d62ba41374a5792620d82152c2a514ad288e03f8a230462008a65bc09b04a132d61e7844c9967093c03a8a4699630e241da4a91864e2a424f3c46313cd32be07082e6995b0bd411d49c7946200f44e3878508120e141cf8a31138e1e1420483850816014c25084a7076a008c3c0808900ea1da420d842f0f1132ae24b841899530e141d14ca781c21152652c3ff07261784651cbd7096d32861c2839e993f0e146334c9d94d6061264dc0d301a201d405d4c99812a102a64bc583072e157c1fa838c933314bc4cc4c95862a237a649c5210292264c3a24a63860e298a5d0c8d3174132464028835145620b2647c26d186209aa646c0ff0032002404d4c8b838e1592644c2250496321e18183050089321611384a7049e092c26984d501fa0f840f380448cbb12c42a681e50cba2962641c23104661bda640c3510b9a18ca63fc0d9020531f6101836300ba176263dc3e30202011263cc22517d115de0bc84f8872315dc1c84c778eea000c00080050ded31d625284a70ded31ce1138229158531c611484a9044e1d94111822515920f6c1c1838709ee13fc0c289fb133314cc2d048cf919e243c4cc4bf197e21142637c7690006001400086ee98db09d412b492b9256095c12c816d014a1efa635c7cb0ff21fa43fe87ed0e521faa495c8ff10ed1bfe37f892a97cf1bfc5f34bc58dfe2f124a7c6ff129d2fb637f8bec92af1bfc4ab4b3b8dfe2cea58dc6ff16352b5637f8ad4959f1bfc5674adb8dfe2b6a02bc6ff00ad2ad637f8ab4959b1bfc56647558dfe1d5202ac6ff00a9009637f802480b31bfc02c40278dfe009a014c6ff00511d9637f8764949f1bfc52745998dfe166252cc6ff14b115f637f857c948f1bfc52349438dfe250a47ac6ff11e924a637f892891ef1bfc47b40458dfe0112478c6ff11e1237e37f88de98d3040407a82e4866b09dc19a4c6787c20e7a632c3db07a5318e5618c6198c21c0a561c6ff15853186213870698bf0f5c1e84c0783b2301a626c0f301c5250637f86390c861c4c188805500b225043128c4d092e314638986ff004a00a46284c5d83ae072262dc6ff18b5314620f8a3c928318e44a0870e989b118c21a871a982303d4072467b84f619ea4a0c94117f7183438549418dfe31442c086f117f61c4c01188df063215ec0068c4d0dfa317446786d10cb231442bd800d189a1bf44a08c110ded250637f8027004a2504138826d0dda) (ReplayFast.packedGroup 6 0x337666e87b305021eba66ec299050e201a66dc6150c26209a66cc525126d335e1058ba699ab053412541c38386000a669c3b30ee13346173811301c9333e17f82fd008933363128ccb861633261848044998f293c17c4cc583760b825b7c2dd16dd3256044840a8a2732543ed851311213256282851f0fb900460088c9498f7004463d4c8980223222642c01119092f9e0088be6978b00445e2494f8022253a5f6c01117d9255e008895695ab004456a4acf80222b3a56dc01115b52b360088acc80070044001400180220002002c01100092b760088adc949f004452745998022166252cc01114b115f6008857c928700444a148f5802223d2492c011124924a60088928805b0044016439d80220e72022c011008923c600888f091bf004446f4c1185ce0b840898c109987223430788b8998300440278001000a000c01484fc997f141425b4cbd8af6158a65cc01108ca11840224cb3812a03ee07d840a8dff0a8404a86fe994b07941284b3d8022001459e4a3f8022122c2468a3e993f0044527859c992f0f841f1840e991722cc1988844990f0cc412c4c5d93aa242c12c4c4b8022321a37fc01117d2093c37f81e302020c8259fc1e703ca094a53cc09105662a824a2c5f91222129437643e98022237c2b043678022001459f42f788ae24d4226823d81ea279a0f5c41903a701d405b4107823629e2076c27702da14240a484bb0d461aac49788e50ce2251426f84e104ae096c0f58195047208f41f4810703a60d9c076804d05ed310e2fc84fb154a301e10081849807118422a4c01866218a25eacbd511722fe6304888e97ab1814307888c97a322c430288b2936b145c4da4bcb8aca157c0fe81c8979300440018001000a1ada5d8c55f0ac612c45b7c1fb03912d1e0b6851509c12c6e1f6838707a12c4e29a84f895a302cc1384acb846608c437a4a9b8ba218ca4f3c11113cd2a4e06c82e694df045c20c4a478c0a2002518c1170101288e08f83fa8cbb00441e783c701b20384022865d00ad283e1ec83d2941720bc41487cf10561ddc40287330669280641481490f9d27e613a82890f9927d63f687eb05de31aa4f9c11706b127c622b844d01ea038a4f7c03f08ed27a641785711051279e03d80e293c709fc1948b4693c3141c281885893bb00440008bc493b3219c21b87be93af10dc3e149d390d610cc42c49cd83820b824e3c31f08ae113407a83df08ed26fe0568418937b10dc3e349b182ee09a24d1c0fd0649267e1a4835310920bb4419499d8022000c00280010e2d266e43a883b10f61f5c17a857105121c824cac201009d262e21b87ae91d310dc3dc404f8022013a3d4c01109222b74001800118ee009c0128270866b15c419a43bf895e0efa2eac22f1525174e00880f1008911ce2e9805f0ba911be237804108e51e9628c8ca48f430a245d843bf877e325a3cec29118011e4e1c2898a8e1b17e454d469f8e1a1e4a2c6c58d0d3d1e661fb8aca8f2314345fc478d895a2b423c0c4b119151dc62e28c4a8ed308ac5ea471f894a1e32375c3ed1971130e2618c9e8db304fc60346c9826631722a7c07b179512062548bc8824300440018001000a1bea037c0110006000400286fc80db01ec62140638022000400280030ec9014e00886d8809f000c58d403d96de21ba008c0110f0100ee0038153148d00e617a802384ea08e2008c0230f4a10f43d087710021008e0088641141d004601e801100de013c4ee89e70c9e189403187910a9e0e6400889c7007600e421f840b0ed202244f980230636014611885fa809f00f4008864c807b277403187910a9e0e64037806d0f32013c029891f1416271c2fd8a3100a600f4205841700f2121c011862b1535013e2a789c700a200ec2e288d30ac2013c47c406d8f3a01b43d28635141d01c608f812080df283c01d803d0e3e167431a87a90e3e18343cc4011807600f4507801111d21c7c321859c8023283c3238a0f0f3a00443cc848100db15b43644011933626544e380510076014c00885db00da1584027c13f004608cc0e44011933626540318791141e271c29684d300da190c038806f00a2013c01d8039133e004409a815d00460afc11983230dd5266e03187910a9e0e644ee49958c7a283a4b4c3ff0a1a16943718bf88a9f153c50549498d7a28d238fc0630f2215a42c0871e923b08ac1a78268920f088c05782a104d923a603187910ad2162c38f466f805619bc042454f8826153c20489dc91af088c5238cb3000e323a38fc7a50d9327344eb87a10f021c7c36480630f221e5629d876c8f0b102c03a84188edb0b0c301471f8eda1c7c3c2879500c61e443c085270f3a25a44fc4789866231b23c2c5150f011df611589788e3f1c7c4ec47798276061238fc76d0f021c7c364477582ce252238fc71f0f3a1dc631d89bc8e3f014c028804f13e6117c3c08a3107fe1c7c3be863d13791c7e17a8289146a1af433b87710815018e031806d938e17ea031c063044a1c7a031c0630f52276431a89d900c61ea43d2863b0c7a1e743be857100a60144027845f0f0a1dd44ec80630f5212d401d827505ea182c3bc823102c601b43b68149047219e431d86a90f3a146c25c406d93b2278c3b4807100da01441618cbd03691e16115871f8ef2276403187a90c6a182c3d246978266057a17cc3070c49)) (q (ReplayFast.packedGroup 6 0x379657385fe9bc7023c046831d03d201126f0cda71b2a378429b864c9bc3192c6d3c62f1b4d377e02e8a3b1aed2b166b38ddb0c222b126eec6070ff5376e5d588349bb3017c1ac4da79b2a12fc0e685fb08a2113403f8dd69b2b365469682d10c4a369c19f8d4a9b4f36540e68d2d01c2375c22682d10c4a0b6c6c98dd91bb6369c1b04ddb86a2236c002899d0c0e1c2a6ecc34f0bf60e146d94dd794760e0c02c4dd58446093a500ca010fd5374e40e827b10051b561d486d49ba3121400280011585371e6e3840a9b9f10646e6c41713ba372e05983ab00513726305882e9b8f35bc6964dc590ae370e21f87c09b830e041d94dbf80f602e26dec8ab0b62228a6ddc85310ea10bc3de4d959b2a34b40898db99ade102a6dbc857084e21e26dac45501c236ce5618ab49b6314d46094d959b2a0c7c1d0838508aa36be16d85fa91db05b44764da79b4e015a6d6c8c7103209d442348c7917e231a6d5c8711b5310d445b4da7870a17ea6d2c22312ed365618f8d771b29257622a8005000225741d14da39756208a6d0cc4d0c49366e6cd8d9f8c223676306882c9b3720d430a88ac9b2b0c7c6ca84549adf01dc6b74d99958e20cc30a88aa9b2f10d4437443990ae10e44344d9587420e94004895c9aeb010402183209a9b0e041d041cd839a364c0018d751a9a07346c9800306a234b416886251a9535360e68d931a9a000a6c9c11b022611426a6cd751a993616105883e9a9b353402d80071b09364642e8d8f887e1f1a6c2c40b1ade34b22b7c56f1b0a22626c6cd47148935d62588d7c9a9b07340058d751a9a129c2668d8b0006037c08d845314760f1c10f4d8b846207fc6c4c1c10285361e1a8835300053616455856b1161360e30688929a97352c6ae4d81956235fe3088832887720c4411843b0f6135f610181fb0ac135ee3f388b710060a443f388a5116e239c40e4d5d9aba22e26bccd3f116d35d6005821f00820f5c6ba8d778236044c2294d75800e038c22a4d739ace35c65d58aae9adf03c40714d6d8a7635ae5d58d699042109c41247f38fe6109c3f74d67975620ca6b0c8c116692446213887c8f232eac41841cd839a244402e800717e2038c078840a86e31ab452443458ff21fcc3fd87910fdd04ee27f813b0bf507360058d4d094e13340e683c117190c8e06780d101ee027a154c3450ca107366a684cd094e244402f805d0016001c6b0836306be08b41b88b8d0552010402180e308a612141fb855f039a050c1338643008214ec01780070646092c04f80cf175635964108825085e1ec26a1c9430c49113e0058007089e038c020821e86e30174488800b000e350c10f432386460dc4068803a9ac3353426684a71222017400580071ac2038c0208b8c9a8701040718d429ac70dcc3124d618916114a6a1cd4308a5357e57285fe9abb181430688aa9ab712b40284d4785662fa269fc60d11512446118891117e20b443128d3f1a8e12141f787811ab3352c5b24d478016351c22640ed91321d7c3d188a30fca206c07688009aaf1e9c3b187e711362294401833510393556452860d1139354e42e887f085e1f1a6a8c89f075221626a7c85f085e1f220c5c18b0285353600583a09a97181430388ac9a93129c0284d4787820e7a6a2c6250602193a6a1c485117935061258251056e026a69fc2311222122c118844d0bf60f0465048e991d2108421587b691d323a44304d3d8cb21aaa69dc2d10c49316e62d85a90b4e120437d4d3981b203f41734d37808a0f1c5664a9398962a4a191c04100860c8a69ac0d314e200ba0cbc1490512065a699c50509be24e42ff4d3182b20ac41294d2f8942106c20c83f31961341e0018d06985b08946164d2d97e228ec22a4ce5808a0c346724d2b8b8a18ca694c4a109ee13fc29781849a4f1284297814f124d3496465809508160f7c5278be71a4705541294d21882e10641d880ad13b9288e511836c9a3f13fc27e84a10a913476250852f09f12bf614b8afc9a3702a404042c9814e0b2268cc22f045a318a68bc9f70ad62f62676c11504560ba408381d903951ea66768491091e18bc3158cf30f5217e40314cf38922123c687818319e617e41168d1109fd33ce0c1827119e610543c64d0f845e00040c18ad099db33b40038d031a1e0d541ab8cfc9a1f340c117863309ea2b42676cced0c66343c4e78d11083d33ee013827099db0d541ab862d19f633f468b8059095633b413384fe9a2f2f1467b42a7815e0a9c1374d15870a1022689c35506ae001253bc40d13b600520a0c14114ed33b600283ab19d9309e2dd8c269a230ebc0144d0f816a33ba679cc3f04e22b446778cf31a16009261fc357187d342617a836a9a0b34146844d0d932a13ea685c3af09fd342608d83f70406341e00080050e1d34161fb811b0406000a681c0b3083d34062e485c713b930de24880b5186d33fe1e78bca99fb0ebc1d88001005133ee0c084ad0006173c5434cf9800a0004001870299c7088c14f8ce299ef330403184e7083d06ce0d981b103ba059267ac39b081133ce25684ab004933c60c1835504d133be2e785d113b933b656e841e99d700bc0674ce9869e18ca673c13b026a06ba672c0910499338e0bd826c99c317d42f881e8861b0c3c186804499bf114422680d9078e0112343c3690d0e08e2330c3090cc1) (ReplayFast.packedGroup 6 0x2a3a6f9c8f51a9532561ad8d051c3a37dc1c28383039a32542318d4b1b5f388c6d74d0586ee0d6c0e683df07f237cc70084bf099a14b429d8b8d197234145914df3839a0f7c1bb83f906b6380425f84cd0a762e3465c8d050bf608cc1188df29ad7105c702841a99c308946b543f98a6e0e7a1bbc35b039a0f7c7068383070238746fb83f9099a38fc47a83091c86001467084011c1e193c1bb81e905ba38f422b4e0f9c46383a670ce0d06b638746fb83f9099a073471f88f50612390c00283831c7a338271fce0d07f20e641ad8e1d1bee0e0c0e683df1c7d390e0fd81f503d13906211887c9c7f11dc06c84571c46352a670c45705ba0b446704e3d890a358260dc34b0456306a1fcce0d070a0e041fc853f1c7a358270ec385070615946be88d305ba115c08d8e1c9c7b38cc20b4e319162389e30388a69c470d44245800487f338341c2838306b6073464a8cb90b82383464a81cd07020e0c1ad83f91c4536be6d784569c47118c6a543f98be60fe22e0c1bf0ac90fe61a88353000a122c2e083f89c3714e41cf4e0d86b63804704c4bf1b9e3582702c48513b937ee1b08df7823637da6e7c5fb046608c45614d6d897e17ea473c89d0fbe239c40a4d6b8462058253fc48b0b9629fa682c33f06a2088416685fa98af121c20b4b91844a3412591cd7d037e15842b283cd0bb52a2608b89dc925720542b688168c630dd432742cd85b20b340f4435b839a0f7c70284bf099a0d6c6be8631172224ac29d8b8d080e32e4544836306ba35b46b54a899afa386c2fd8a89164608bc62b4b91801625743cc811b000924ae0e6863106b6381425f8d7d1c4632e4495811b0eaa2a241fb8dd10931267e222855f07ee176a495c63106b6381425f8d7d039a00642038463197224ac1b18117021a267c29c8648933f00bc0658a44925735f470d8a891b9d18c61ad8e05097e35f426681cd07be18c45c8895d1c6214dc296853b171a00bc232840708c632e42fd8dfb1c4e24ac1a48a891c1924ae193835913e6043406589f51256182c4cf8e089257201441787cf103e1ec413b892b0cfa335a4fac9f51001389e6b68e269bf70d5c6fd8bc90c162672318c4450c62157a71dc60b106138d612582530452026a718cb911ac1383611a8a2112a20002701c28511cd35b62fd8495045201525c8c35b1c0a12fc6be81cd0bf6257400c8cb90832045c03e8a890049257600483cf12b90d6e70284cd097e07341ef8e031c1a0e041cc8e311c6a0d6c08d84991c1628746b6435b97220d6a3dbc43f0f6d38e621988209c6f21c4562c4370f910d6e29d847701fe04045628a1d04a60ad41ad4e359ac238147068e03023607342668485000a07ec0fa8d9911ea188c0f44e33823612140298005040613fa718c62f1c0707347018e0c9c5f21a430688709c5b094412582a1013538ae07f810104a1382e02e8e0a9c530a7c6ea4e0d839a38347114e278c7a0d621a2c3450ff938961868d309c4700640e64e218286015a70fcbc90c22341a707c62d07f138160e68e0f1c0a046c2228d951c02234c70ec3f70009386e5ad8e1a951306f400184b11511386e08b811300aa08bc0404e1985da382270bc81b114622d447387e49c2b182c4144a8b87be2a2a709cbbb082d3846186824c9c1f073464a8e0d88c63662545cba315160e7a705c05f06c53826419881b1092228c45887290fc9381e51f8a3d800a000c0008a3c9c0b07347008e0380120e0c4ae4e01839a37f61ef839e9bf708b411780589bef01740898a3b08ad32560e683df07492e4620d85fb04c6190c1ad4a1997ce2862545c00912bb257422b49cb90de21fc21288b492bb03d408980e2839b073464a895d172212fc6be89cb0732364c6fd8a8b1ac601643838df90a6e14b42ed8df69bf72a2c3188df78ac20b642fd4a8b88a20b6c4bc49cb9bee046c4ae8c95172212fc6be8d631bf607346f08a8b07ee001438389cb1bf137ee5c884bf12ba32546fb86310ac20b644bc4df7992a2e4425f84cd196a11341e38b8c9a0b312c1284b9192ba3414312830906160b445c880449a0b37f44ae8df71bf632546c98ba315160fdc6828dff8c0a26726fec62f1bed37ee4ae8c9504062e8c5454df7974611326dcc2810bfd2a2e2b182dd08a925764ae8db9073207346c98c95097e35f4545879900022f246fb86110e1d37e60008df49bef36e46c98c9512ba12fc0e683990c5e2a2e6be84511516038c35b80f30c4a182c38b49cb8a6e272a6dccc9512ba12fc6be81cd1b72046c3cc8005174136e664a895d097e073465a8ba095172a2c0004ba19bc237dc10f495d9742073464a895d1b2637e40008db917e137e60e68c951b262e8c22a80e3008200fc6508bca9aef36e42284ba1992a080c5d08d94995322dc5d8c6051169257618f8d771b2a2574226879907ee32a40218bb092bb0c7c4ae4df780862f2a6cac20315c22ec264acd95192a12fc6d78d2c9beb10f43894df397f61c3a6d3c9011bae11326b1c00107de329a64acda71ac63662554cc951551373e6e78d6093a308a44e84df1906a37be30588b89bdb181c45a4deb960222da6f4c4171ac132464158c910f9d379e2ec8062965f2cbc4014de187ae0e0c10f4dcb8832372c20b4ddf861a09426d3cddf1b2a12fc6d3835b06be017c51d8de10c4a11540798b0d01c5)))) (q (q (ReplayFast.packedGroup 6 0x2e4407085d3037e06ec6eb4ab780be2ada189cc91062635ca635c05700b2015472d4b1d9146226445887e51092206c4e1c5a90d710e8e54e8c8e86270d6c18984bf0a6e14b429d8da30746118c312839b0bf6190c1758be70816357c07e8079187a01146318e57045a2c742288c6b1b56168c23c86110f9e20ac40f880502da300419889c318d936ae41a88a511661f9c42587291039368e1ad8d79956235d66c088b89abf39146968a3b00ba35ba4f6ce61187a27b21adc3131aea0d6c2968ba3073e357c1d04d758c6a0c4a1adcc9106b635ca505ca0b0fd535ce5d1839f1abf0f7c71f48d591aa12da675c223054637542fd81370e990d6e189863d06b52f8642b88ed0fa50d6e18984bf0bf614ec29b81cd17c20c546b4860b10020d6c521473d8e7a109c3814be1943a281c11386ed0d6e003437b86fd0df62f8438b4c9187420e8e25f80191bc213345c68041074617ea430ca5d109e10cc4304a439c32212249cc25104960aec04d43a388aa2d44510431386260e8c23180188dff10d46d143a392720e8c37f84bf0a5e35cc6b08c730bf524e637f81cd1ac2315c2758a5e8dff24e418983df074613342808a430a72006420386ff174320c45a2c60b11691bfe6b086ff168a2eac60b4b4598e6377a37fc6ff1ae52b5655888328dff31cc128824f05d609cc2ff86d10cb22ac441988b91bee212437f8b450f8d290e49c8648884b10944114939839a113e18a8d60887705b4521435b845a08bc38b431598ae297c1fa83b486270d6c6cd893915060e8c297852b06b6113c31284bf0c9e350c1888313062a0dec1eb839b179639a45d580071cda027c675843a92730e8c1ad844f0c4a12fc56a853917420e6c49c4ad58c4a133425f85470bda2acc2b08de103b22b5407e8b969273250c3274425884a2092227c35b0746140470f8e210a5614e42278c911bd635e42298bab1272357a648c35b1b5635e435fc4350d7d113e1ad83a31c4214e470e835b0746388429585391ac207342668c91089e114e64c8a44889f087c2278485076a35cc020822308a60a746ba841b016638b2229c22315f6235a227c21f00823784227845313ce288420f8271076a017c0c34e77809e27741374e75883239ce1f983b49ce301ec0124c91874638842958e1f1ce124e649c8c90964b2c9441a4e7180ba28ec73683b512963582736c1191cd939be088841e9cdb04442294e1f9cde0e8c25f8e6d06b6387c7104e6f874639b41cd8e210bda03742288e498912358270fcc3d1c3e39342058e491bf300046fc87069c3f16e470f4e6d8746388425f8de1156530f61e68c3c841f06e410781e88387070c5e24c3b879a30ea72bce571add398e111829f049538861ad86489b8f09ec4864ba19bc2087c5d0855f0aca398402080071cc601742ed4bc58ac2265471085da86b70e8c25f835b0c4a371c5e28e6701e628842fd4e6788a211542458a3a9b8f0ddc46e835b0c4a07342288d2b01e6279c6e3435b86b6123422881cd178a0444695805d1b8f0ed449a8d60978b123402e8a3b08991bce00080d7178a01121adc35b1cce371c1d1839b097e07342fd865106ee39b2007c00f0de539b646e84510c6634ac6b7807f132a17342a3800313ba3894623823486b7371c2da81cd06b5371e6e38e669cd70ea436686b3168d39a66f08ba11cc2000a733c8bd090e37842264d859b0a1f6a6a6c0630f1a1d92486c90d0bfd2aa62588a9c87472aa41d1853e953b01d401243a387462a746a64e658c1a2052731c0e303860fdc2294e499cc20f1c726856103723922730c55f03fa159272fc611105d3976308882a9cb726743028d069a9b35341d18aa90a7d2b862e68ae09cb300044ce812100061bc40068571197d395e02d85db01b9394e02d85da9b7f187430589e8978b17340dc856087472a0c25483a317460e7c70b855f180601042e481151c01101669584a91506123431587710ac207e403143a389522a0c20283a3063e010c2b28b5103862f2a155cbc502ee09a413882ab1b7d37f63198e55089935365548d4c9be705541254d4d8c9237f46f98d4d1ca539561f88a3a9be737cc696840b091a35ba729cc571179394640f833110092aa66fe8aa91c360f5c1d08e3f9c8a102a554ce3f1551393e20d80751585393625881c30ac1388e25881bd0ac9037606a80dd1c460112164c27104d20b240124e4b921e2d02724c0450392023402b4e47883617ec05984b1004939162268dad08a938fe5d185450b662702711cb1d00a905f61358269004a05f44ee4e0d9a5a2e5c6d6c1151add2a767068dad17460e7c1d0845500822a7403b8b969b5b11346f9831e9af318444184c95830609c25e2c001178a013c1384aa99c2e32545d1839f074201041ef8c03153a2aa46bc48bf917e36b43f44e1d975620c460bc43d104125c60698751182e033a4b1c963193225c270bcba3073e0f7c2264e0f82922002706c4630809381e245848d1c0d380600080e29bef20cc45a87e51036212414283291c2d37ce2268d7700ba28ea682c439115132565d1839f07be11341bbc4871ac10d6e52f8d60839b07341ef835b06ee34141c183851c3a37dc64a84cd073228b46d78df3007e38041b0864308ed381642c887b0f8710bc3e145b18b6216a42d3889c8b63227c2d888a69c030cec7218c4b0612) (q (ReplayFast.packedGroup 6 0x11342288da71bfa245c51d82d71226078c02f8e17097e14ec0c5417d85fe070c1098313039a0e3c28084791622329c22a8b5105aa0b5c0be86430c6a180432085fb1ada36cc489813d08e609a428584850006081410385c30c1a15022e1c8ad102a2bdc45388430b62179c3708c008a83229442f889b11660ffc2b585a51946179a285cdb70c1a2e72214cb7d10e90fe643b842710a905f618982ff03862c4422a82d501b2084c0be83f91ada0e7c021863d06490fe60e18d4a831728b40c542ff83860c4c0e6862505fe369c6fe823119890bfe5888ca716a2352c24582ff0462273400142ff8e160aae30387168387084c18981cd05560bfc480844d08a2337c65b891701be078c0e186330aae17ea0e1c3d707f20f341898c6b0962300c0e142ff8556084c18981cd144a0bfc1858309008a18d41eb8db485ff07341898a2505fe0aac28581cd062628942f78ba3039a0c4c5128213097e14b461e82d312f10bfe1558213062614dc5d182fe8557084c189817d039a231c214862505562404226845119be009402b80550026016401480d9037e0b844b9822b083e150431e8bf50c02326c00a86ef0816314a2a0c5db0a5a2e8a155c1cd0626231c155850b890e142c63042ab839a0c4c463854105550b7e16f85648a8310a40e68313118e084c25f852d187a27b422582e304662b0c02a84988853073418988c70426189431d82130a6e0c4c155cba30bdd084e21485410a7e0c4c10985c30556386c1eb82ff88aa0b5c2f685628557170c0e6831304260aac5128541085205f428082fe944b1e0422582fa85ff0bac17f85f90bea329c38986f5004e009437686f104e2052436cc67b0ded17d62fc844b14490bfe1c786d907ae332c53285b50a1615842fa81bf05fe0112532c6d90896243c17481bf008a0bfc32545c38556084c18981cd118e170c70d83d7194e189438b860506ee1c3a463c23114c9170e21485450a830aac10984290626073425f84cd187a170c29c88c70db20f5c66583770db2112c17d8c3d05a60ba40df81c5008a03f463585411ac50b4e11982d300ae32ea463cb3114d60ddc6b9844b121e0b8a2e1c4cd097e0aac1098313039a170c59888c714d708c40e38a6b0285231e1bb85ef08960b8c1198df50e0d17be6538c6a8b8712fc1558213062607342e185ef0db20f5c2258de105f6332c463890f846631aa463c6d908960ba40df804501fa102a36cc45505ae15922f7c4bf187a0c4c2da848d0a16158472680570db225e22e1c4290a8d0bee11882fa8a830464040450b891a08cc0708c1d1ac50aae1098429062605f40e6838f120211342288cdf196e0f5c1e680df037e170c5dd85411c360aac170823115961c4c02b86fb001a362428542ab837e037c480891705fa078c1558bc5096231aa155c0df1902315c0018b3d0242117c155800d118e142e72c890f0a1515062e1817d04260c4c66f81bf08a2037c22683cd085207341c785010a822b4c170897319c217bc0f44ad39202245c17e81e30bea12c456d8ad3000517d638986f50de21bec3768de50292392a2e1c3130426337c0df8901039a170c170823118a1170e1098313122e25e2109ce1919220c4c0e68213162211545a885c31c3e189416b85ed0bea377c0b8c1710409170e189821316222d446488231039a170c17081c11bbf38f400145c39c32387c70d804302fa0c4c1098b1108aa03645a88c91039a0b5c192821b1ac2121400181710bda0812109c2130626324411881cd1bfa06ec17083091c1d084e6488ddf0626073473380df1c32387c5d188db0006170c0e081710426081270fcddf0852151270ccddf085214fa707c2fd0c9537f6226845107ae03640224df7902a0cc44214ddf862612fc0288c918626369c5888ca70e163244306870e9b130094013827304f609bc37b4429862607342148a83188a362411881c7000636ae06f82e89b1310a4254831315ca318a65bc313179e337a572c2330bf510a65728313196e385c5d18b510a0205f42998ca708520e7c0218017046238f46014429871e1c4c37a86f10dda05241488429097532de18981cd1a5a037c0708cb71a8a192266cc3f307ee13fa65bcdfd090e122c6e08c91095a000c2e88d4c9923121c02b8e06991708c4601c4ad192205fc0014ae5862605f425f852b0a5e2b946964bcf86121892572c0e1145a17ec16a82310c4a1c4c3838765001a1bb4385871715ca168c2b683ff19b129a611883a09313068410244539c1e1f921d0c05700b201546f3431f9916205a17dc1c705d105f618981cd044a0bec0be83df080e32e46258a69172105f618982fb044a102c64c808f02fa244c4c4417d85f6102c0478c9906260c7c1d08225039a2e8c1cf8e171806114c0be8bcf156905f624283b502fa153c20d4bcf86260bec17c83a1039a2e8c22987811a95114e205808f19320c5422989898e0e10fc377445385f21e046a986071b6d0e861128d6c863f114c17dc01907420c4c0e682f9099a0bec29b852d1312193418a886082fb25541518e6d02f90bee2668313039a0c7c65382f9179e2c5c10f804105f61942648cd8900052f3e2668313039a0c7c65382f9043e010417d8c910c950bee11282fb179e32da6d1c78100b235ce2af8e610bb532460e6831511790c7e11283d7063e312c26682e113d6) (ReplayFast.packedGroup 6 0xd346bd41cd8e5a07340ae475d8eba243c6a54a6b85663392487c4a31c92272c4f7890f038e00146fc490f91d615942258dff02360bec48782e88ebb352c29c81090eba285425189cb13de299426b80df09461cb4475856514d60f1c66f872d14d60574022823102020b9a535c1e302a20b9c119871294cb000459e475d9a9628546a5875d118128961158c828ebb128c29c81090eba272c47583b5082d27be2dc8c048ccb00144ee866493970f342db855e91f70d2c00048c5844a001c0708901011e0c4c230815b172122ee68184248def2f8c65c46d58792016230dc3c90009170e02189ee887312942538c0c884b05f420f431388ae0f64625820793d60b9c0fd81ca83ef129425380270591075637b86fb0e26380c37641cd83c60b920bec4a5094e0092084c17d07be08641898207080a118c0e681f7021234ac6cc410984320c4c0be83df080a11942968ba3040e115c0fb89e7080e0e7c00480e30212016c02e8ca100162eec2318cb90a62073421288eb03b2075453544258a6214d429685d91b6223146758d6683ef0864189817d07be10142968ca11746081c22b839f0016118c65c8bbb0a6a14c416f8a2d03ee36c41ad85cf1a950d6e00280df08ad0c4e0be831308c6081c1ef821f070223ea189c20702fa0f7c1898bbb1bd10c4e1ad83991c120c4a1adc4bf040e05f41ef8de1043e00241c0845701ea0d6c4f380e31296272c21288ba86b701142e08417139622ec3038438843308640be83df06b60e92266c5c3030d0cce1998b24889f20b43068834884b182c212435b899a12fc10c820702fa0f7c5c68381082e218210cc20702fa0f7c22c81cd071e140423284071972118c10c844f186a18cc30085a3144a2eec20b86d506b600241c184570a86279c071805d00b604242eb80cd11d600b40ea81d7035a059c5b28e150c36182c415461b89be1abc35286d7096e186c6df46d5840e05f41ef8a251776105c22781cd0c66168c61a84630a020e3c5d18ca108ae0b7c2b78a650c0e21fc42e88a30daa2262532c89310ae227436a8878944b113c0e683991ada0c54189823114c927360aa824e889f081c0be844f08c611944e6831300120e0c1c2845701c601746b98d4a939b081c0be83df139a2eec20b844f08c607346ac8cb914ea06fc47549cd82fa2734227c17d08c6113c6a54541972208940eb8540889f086429b8ba302fa0f7c6508ab28433113c29f8219039a081c61a444f843207341cc844e84330864512853e94eb118c65c82d30bf212c45f180e118d5289610c817d139b118c65c81cd097e0e641898d4b05a717040df8449079a245c5f182d305c908660be820707be358410c8e1292e710f442b42199ac205f42318cb9040e0f7c2668399062611cc22b80e111aa06ec10c864a91ab00a4012841c88e71bac20b42198432333c0f444058a5a0e92103c473080a12242428487040e25cc0be8447088a0f7c0e683a5043e12fc29680051ae6352c47a82d71b3511ce0be8463080a121c22283df08e62eec65089cc8fe3333c172447382fa32e42428207088e07342968d6d0732247c1898473122e08cc02b4405840e289431a84048d531f5443488651072345c3f8440590c228942458dc1091a07344b9817d088e0f7c22c838f0a0229d446a8405073e328400285d109fe07e46cc856f05ca0bac35484b708511aa635486dd154f18745b248d592e6289453a817d1972101c2328207091a122c0e68447088a0f7c22c88d506b600145708d9891ab2f8c2fc85c117c608cc1158aa7071e14041cf8543000a06dc17282eb199e2fbc46a82c3019923562b78d531b76235430e4a7582fa32e40e684471ada0e64189891714cb08cc6304a2582fa28942318860944b05f41ef8a65074a35640be8cb9144a081c1c28973039a23ac61d81d903aa12640878a6b8c9a18041bf4a2582fa111c0e68a2494cb21840be8447039a0e6465c8a258626245c5f18233156925ce103863b12e527362448d6b1cc2352a4b9c17d040e14dc1ef83a508c6352c0be82070a6e0f7c65084451565081e10386c0922b07f40fc84fe8b8707e42e142d786122452103c97302fa118c6cc81cd02fa111c65c83df08c6081c1c08d6118ae21d40db82d705c926265ed86da92e7081c1c2817d088a398443a88bd040e05f422283851cc230ec002848d08c61924103817d088a0e14559420782fa073418983df043e111c65c891717c608cc1034917846206ec17442079586015c7038db282fb05f40048383070a0b54103844c918b150c6b889551b610b56312845516a217ec16a8c4c840f081c0be8383070a062c6cc4875890a12240024473891235aa17fc3f70bb1081e0be838308aa03645a882ff039a11cc2458487000a081c43046ef937a21ba103c38507020e641ca85fb008a0b5410381f7836e150c2fd82d519c207a40fb81f309fd17be43c842110d10bfe2f786410bde05f41c1863b05fd17be0be85ef070611322f7c17d0706002437785ef08aa2d446d04207841a18ac10346ef82fa0e0c22a85ef070a189416a85fa8dc318941ca8cc88bdf0ddc23945c383e607a22a0cc4b05c111ce0be838305ff0e140c58d4a85af333c3254213886a29d2103c1b7131207a20e1c8c505020a143e8418b96a230f4730800482e308440b8417d84260c4c0e182ff02fa))) (q (q (ReplayFast.packedGroup 6 0x1c2239c003000a1bc21f3c34f18690e4622386f680e307c41bb8070862724040f5c5c30625074605b841880e317c40848071147d05be239844c80e31afc2f881090bda07c431b8c53140a35842308cb90a8a07c44848a5f19d20c9c1a88071119605540f58b9080e319941f381d10a0222fc2ff86c70d8a1b4435288e50cb201c430389ff103501c6449889d11561fec3cb87530e22210c42b88151a120e44636816f00e126b67008005135936e62438a6e98a707c431b8d99140b17c45024adb86a22b6c02b4a0583e218dc502843d18a536d61e684571ade10326d0cd6f081d28160f886bf06ee16d46018c81037e158c50283cd06a6199451e418b895e0f3c0c54a2f81c228bc5e24769807e1da26c4c2b7019e06ac1294c5398a621726bdc0a9004935c65f78c9a9adb18bc5b78456967b118c59e46c19c8a103a0f8c1f10d8214fa6b1c1bf1789356607080589a870f3c02b41df83c6077c0d64d3f878e332a030c58900c208341f4856507e2176a365c0d90d962a4a68dc2b10622118c47a846902aa38d2683c735180532de0708233196d33fe59f8cb899cb32bc65c4ce184f609620a1c1c70285337e07b80f904991b063608dea9993118c5cd493d84620b9a011c4bb127a008a57bc1fb05c508fe11f86c693930ac40aa81ac8d832724360846315ee1022662c4b315c932ee3068856976323d4222844706130c240df85c10bf20b9a149c22d052527265d8843d0c0a217219cc22b0672333c4e44cb78112346a602cc0508ad32be1818155044a092a651c05907a5251665c8367089a0f1c4a24c918866208a641c00b095e33fa0a5c14b037a07a2630c4af079e1cd2629c60b104129d61e380ff008928c61198a7514620002628c4af079e272c4f7835a989b036422b4a93844a2a4c0224c3d81c208cc53a895305d230ee24481c500012b6e258823115b530361198a74823f047c24f4c058f0203843894c039972337a5fdc09708151ec622087b0975b019c034836c97332f9c31249c985c60b8406c89c88e7312bc39c49c9837e011210cc501071e272410c469783ae1a5a59ec10908112bde2f882188dff0a5c14c87aa889f023c20741f183e237aa21ccb3d173107c621c8703089e07c457b84a30b02135c37f8bfb1062193c5d68baa8dff1c0c21c8af70b02128c26b844f03e21bfc5fdc14f02ae2f2c47a83c717eb350c32746ff8e0610e457b85810946135c22781f10c9e1bfc5d6c3111733056c47a8b308dff1604251872d0aca0f1c6a184630dfd2cf60f185810946054c5f383c717952bde0f88d9a91cf118c204463190aa26a444f42c9914e2bdc2f041f1889e10e4164894f0b26132c06c81f1191218c44ad41f188720b244a780d9089e16042b4850111ce07c432748e79a7e16c430688a710ae1fec4738814889f10e4381858b05922cf422784a309ae056c0a988f517962cc41e38be6889f10e42c582c90c22113a59ec4390b160b243818d9b0b16128c34584d6926f182c41a4439887224dc6f84ae788ae03d45f640a7814e00921d1c22309ae093c25284a707452b2e0488252947f102435f4a2b81ea115a4a2c5d3081d24de21c8d80921f0d9c65c8b9891cf09ec1ff89369143128c50e4769812e2b2a381c4c9043110e632485f105910d9e65c8450858f0ddc61a41dd894e129429c81dd05a6122c16342d386a60d3c1a8800111410b1e02c80e108ae1bac62b8d6083bb14e42808c350916123431f84a50bf207740708be305c60c94020810103ef0f4c65341dd894e12942fc805703ee06220eacd631201045650481148313001463b8121167a0d9c4ee806f0e0e00a449a8db91cd61c0a08ac10909ae075429c82d30a721cb40a282c90a0207740f18151178a1da40c486d51142073461a81150c5618fc102890f058e01bc22f899d147e0bd421c48a1864e0d441a988a08dab1b5446d48a198ee048459e8e0306cd0756164810909ae28240ea475d885e31ba0eac53903aa0b4e028815c83ab14e439681e302a20b4c5e28769064e18bc1a8835303aa17ec00286d985b60f2422b42d3839a111c61a42c982121d7416484a309ae2e343458b7d05a623d4598830b008a0f1c6538da285a7128c0f18b2305a62cc2345c4a30a7217b4396856085930b243ae868b1a8a118c0f6468b85921d745fa8d448be70d341a580028873016402a80570dea39dc36c42c99bd634fc3ae82c917ea0be2164c8a1094e12942fc875d0c8a14e40848501087238f45fa86250be60c2c184804507ca112c5fd88e705920d3447d42c985d21a2c16448e795ce18346fb88e688732b9c25384a50bf228ac21c89010c4a11440be89450e161bec01386fd05a219541388c74887332c42338663084a10e2515c05917ea2402450cdeb0eba042426b8b8d0c8a14e42808c03114222a43f188470ffe2eb432a8a2d103119560b686551455300e6a485390eba042426b8b8d02ba078c3128bf588c61afa5e2c233195d2e3617c815b11e9243e0ae81e303ba1cb417081cd0456037c4874b7d879e0e342af8ad387ea35ca565ccb9081d0c4e11280e106262402559c451089a03641e180448ebb1d743244a7581c224045f182e308ae32e408083d908ed285665c8408921f062410280048ebb042429c8d4b0eba285425189cb13de341c06f890f05f6073426b490f864e) (ReplayFast.packedGroup 6 0x314e033806906dd2cb62c08b2c985f0a4c0b983550365272e2bc89ca939b128c2c084d1139a134a21cc4a30b0210e42694c159122219c44f889d16322152607c3db0b352f264218837163315ac3d2492d9126215c49687de9563106425185790bf6134c03e813511a92a2e54585150a1a1f82545c8590a1e1f4a15ac2b50c05290e0a98c84940b1cb4475427984f209fc3d649cd9bc2269673086c90ac925ee629863292e3129426849458cfa09fc4d2427984ea09e43d9482383c601123f6c07701e2026a392c60301af035c11e84630816114420480f10212237c6af46c58fee15ac3fd45598fee1f2c52a87ec898302cc64743718e060dc2214c61110450e8e42f87a510e10dc629d82a30746287206bc0d710aa0454213887681af035c6cc43458ffa1fbc1a283710ff5035e06b842909821c0c11e84a30bf610242068cb900f22c640a88234885304545b280d70e0636642518a050bf608b411786b685071c9463640d7822a2d94214828301ae08f44a284c10d8a25ec2b885010c16201441087eb07fe18f440f82750ab2168c4b8455985ea18cc4e684591516156460a49cd9b2635da362c283047a2514362897b8c162092362c5710a02182c41083ff0d8a25c6371897a8d8b168c2d28633105a0d541ab8bc90d8a36d2141c28316f525165588b649217290c419486d80021bc237bc8b10b5222e230ac05d1ca513361f185a084e313346ca8270898308f42608703081208f465c84c10e06056c37b4313905e21ec3f088591aa2205c189884489830a0c11e861501ae0ae448584c11b31077e1138aa30bf604f40ef44c181ae125415c81150ed221b426087170d6f182c35b490b9746385c084844d072a16842038b3e90db113c114808f139a32e2260c73901c60ee225ec5b10b4a22b21d1c4c1097a0e8a389c2230bf6038c1c58d1301ba2552379c3ff041630bc271403b844e00ea30ac2830a8511ce00084728507035c31d82831cba2292141cd9901ae18ec29e802f0a6e140430a885f0de6045444083a91bb622043f381dd103a0f9c55c816d0f921ad414180a5181d1bce06b863b160a185608a86111ad10f9e04a82bb12e10bde47786ae858f04c4013423d90c2045608a841883bb0a8c24a822319d617ec64784af1539072630888b882e310cc65d4115882e1bac06e40d785ee035c1f3883081bb113411e845681af0454381807101ae151c251858109ae23140a788f517960f1c07940d780e2151c0f881c9089a114446e8cb503ba0bdc08a8703128a216c43680d70b9a0b1a06bc3c7094603745f6855501aa035c5328713068e05c20e4c0710a8e07c417b81c90b96173408a8703128a216c43682c79c821c0c4a2861483930bdc08a84a30e06242c43681dd03e2216c72081c9058d037606e86f314c932062ca815109ad2b9e47a861f02b6135a50ac82f0f9e26e440f476190721fb404287b285ef1d840388a15022a1c0c17b85d718a21afa1e4c3f107a50bde3b08071142a045446081f105ee2b9c22642f783e2151c311861f08ce23d431c870302ae135c1e484a71b960bda628c46314550f2647a8a5f0792187c6284c5380ba37621e4cdb914bd038e02e80090792038c22b40f3966211440f180f3008931467218358986b05547314a8587ea0fc41c680588baf017402d85d6947b172c5424a2780f6289c22b83d908a11d8635f876100e2285451e85d700b6045446081f10e0628ac230846505ee17ec510845715cf1bac62b42f7894a32c41e982f6947b1d840f883f507e20bdc4604a05940a161458c81d711d5285608a870300e2151c4a286be8c2b285433285c30c2928560f886651b720c54502c3cf196a2b9c6414945928a23160ab8b188ec31d8435f46f39c9a1bcc02b41c98946017c1e688fd0ace280c0e4476180e219443b0811503e21c0c46286329217119465c8bed1632075c2b048c597420d241a3846508c223144d642c794be0b1c20c48fd879a1cd2462cbed14091d8603881150e0601745158cb90a8e055c37bcb191b310c861e6876083b323c40ec83208d17043408b80d08c2b114408884188be30ac40a682528b330ac47084539878e23f221dc21506fd0b1e1a38db913b90776038865083130f8c22641158a7e01c60f8837700e20b1c0c481f10c6e04542f881f10c6e1bdc0ee42c7831207b40c4883100e21c0c16383e78c2a22a2189c43b12162d1a163c4a30af2135c50a868a831307c431b8c3500e2314c189811583e20f9c29c85010be218fc08a84a5094e0b1c683835100020622189c1f100e2314c46281dd8b3207c42f88115094a129c0ee831300b1231625185b50af2320462885611396071c4628a3d1a0f0d4c6068054918b2424332459983e218dc0f885991a0e0f9c29c8501022a129c0ee82c71b42231419f835106a606222ccc58f0b3203641b34da183e2341c25284a703ba231402c4d07894616d42bc8561037e300a4e5c4a3139530d624388c0942b056c50a4c0587b2115a5d0c451147f103c0898d6e945736842284a05894635f42b086c909ad01c60f8863703e20ddc03849ff84660e42038c1f100e230d245fc3cd0bda28ac46e4545879a341a038c1f100e2151445a835106a629942f886f70c0e22a237bc3cd18a230122a2c1f10c6e1512362ca8b1aed17b62be89ca8a8b2e84038c1f10c7e)) (q (ReplayFast.packedGroup 6 0x12942538ac301c20a3c2428489000211e42fc81c10a7629c413982ad058606dc6538c65061506de47a8623036e2f12185c0e1194e189451d830b09b202840a2808101462b1416686e71cca19dc3408c870ec10b36314860d1bed0a3e20b8419144e027e1f68456810b1bb4717886510c228b42fd8233046207043768ac30faa11e42428875077e11a447a8447129e0b5c04f832703ea0b3416281450c0614040428803114a20743f3885f0f9205b414740858c521b9c33b86b1010a29b458e843317c22152042c7e9100e1ebc4fc8084813f21843768865038228b42fd823104661f5423c8485013e0efe2fd823304622b0c51681c1096a0b542b4894f01b2115451d838715fe106c28080a31432229442588b3103a1f9c6d78df9077d28662d88e6514da286458ec89f0ffa1f8432a88a694db18344214a1998020cc437386e90d02283412c89b904ea1f2a04fc865005e21842fd823304622b0c0e08a2d0faa21d423c86ed08ce11a447a8a19088e027c5f781b705ca34d4065832704e6028c0e08a6d0c52229442588b3103a1f9c42f8df9151609646158a0d0d0529b6373868104b210cc40442d585aa18941e18cca8fab2b0c20b84190faa0e041c380ad15fe113422b846914da04b43008d3490cb21840e08864946f13443128397199528be23488f5129e219e0ab84d290cb14ec2fd8233046228b45388ac3058602743ea8489025e02dc20d838109a2253c310861f18fd1f5620b8419070e1bee2a784568ddb218451b86ed10ce20e4432886b14e621c42d48e070faa1bec35c8bd8944b079400b46ed8dda186432649bd83ce0c9248dc1e712350e961f083a48ddb28dc4308e090dda2c744de89d784562c0c05782af15f612142f98c8e8ddb1bb437dc5f90df60384706895305ce30ec51746fb896212bc56146ed9c1e17ec4eb8ac5176208cc1188a250dda1bf437d86f118b61ae2707cdfd0bf62ab42588ac301520384706841912a630ec5e24e098c9a381e4308e071c1217e425784b1158603847068bc5145e0b8c0e2848906c138363118ccb078e329a704cdfd0bf5381e1158a2d055a2ab42588dff0baa0384059834d12a63806029826c9bff0094013826c9bfb08c41198ac317630f3c5d888df0c3e2f925d8c18b176227f26fdcb03015e28b42428cb1083528de51b864c9b7b128c4f68dbd08a928de1b884a30b02332c51b8624889311242e04dbd81b22fb252bc8b91b7a295a6d1c8990c0e224a6c1c24905cd35b66c1889a8c5316c43144d0781c228bc68384569ac714f43014a579146212444c88b90fca1ae440d46cb844a0c1c3658d630cc2009c02b8055004a295a365c8f505f2161c3654b1d963a22e2683c3c71895246e2d084cd123531d62468d0691db129c2528c75001a1c2c38b86ed0dfa23b437d4b8d808200fc2ce48ed8b4a15b44764a9392d220da4cfc03f02b624a2476c50f077f23b435689b886e3128c2c183c71cc235cc4f6899f077e115c0708da28383089418386351ada0dc40e0861f08ce11a447a8b8d127232240708bc50c02256c0db8dfb09b1070618382f9129e164c2ca80d91526256c5ef81c11207240c1b043719ada0c1c11282a306e2290c1258b8d129e03645ef4d6d894616045c68c7789ae04242694a3d89462b6c591835319f228f41e685cb0b0a35b2591cadb1872379467c4a3791ea06fc2e08b2308931124172412195b630e46f28120809f013c00289dd18ee289451b43fb85e20fea6fcc5a30c8218d46fe88b30b62128c2c08df89bfb18d42d184b50b4a16a425e8daf094637e62af85611bc206fc0e388f69adb248c6b6856680df2b6c61c8de500dd2be65f181ca865b0bd457c4209865a08241b64df5855a29c26f8c53716c537a62ee864c97b328b4405498f97b2263a60ec3531bc921b64368de508e62b6e56d823301c230726f2c0df05f6377a436c3511b0e0d4c002886c9bbf016c2468dd11a0d37661a8835300dd37461e7835a95b717340e28adb095e372e1e7856691b7122c61c83cd0b96236c22b85c3099a0b742b14dbb8b861332626c3cd0b6e2ab449180588bdb0f3462685ec9b73016c06f845108ae0f6454785c308ee0b9c07f8a311b720f4c00581ca9b730f3c0e380548393182c0e44b6389462d8a6dac2b914e129562818a550d5a27126d7c89b0b0222b26c0c001000a36026d2c5a51631368640487290fa53656000800500061c1a6c0c0030e3535be004800b0469130600384c094d308cc5344d2788c6349a679c4891ba133b61aa8cf294f3046c676430f861e29e2184c589061132ee1d78cba91db143c4764d25856e349225ec5dd09792b461178ad09abf35bc0674a1999962862365c6cb008928c60708a30868b136c1a2428384ea0a0a337c3531b5d0a3e147866e898308bc260465585121952534c5f914d1081e11282069a4f38344734cf38ba233ca09dc4ad027533de4ee8cf699db016c676465d8aaa197253cc03f14f12f7e1128bde917f122c45f454180861502689c4071abd32ee2558e32993f002c6934c438016310a646c46517292b6e2e68ada939308544e444bd89b612f24aec95d196926ce25689b2990b0f8c64f4acf89622b3a199c2cb066509e61b282789903129c640429d853a3692641c40719191636250858c98f7189c6c04c5f8706317a636c1e718f5) (ReplayFast.packedGroup 6 0x251a50cc6410b86006429884fb09ee16fc4ca81cb01be282454782e4889300646ad80190892190c4308c0d11b523661d688d892db006425085a691af0064250896c889300644308467003221842248c0d144e235c4e38a371b76286402885c3074234441c683d908ee31a448a81ca943330340f58c45000a000c46a44498032218451b844908cf0ec420b444988ce11242548663144d112623384490cc6286251bc9011432289e25584ad11a928662fd823111b5283e60681eb188a0014001802913dd27f627d84f7040217624f7cd0d1a99275e254896d08ce198c2d3496d803224042d3470f8bb236c2378c4f902fe04e46d58cc08893119c66588f508d2237c0df84488b4f12b425584810e1e003438d86f10e0e169c58c492191be27f2476c4fb132a13da45dc5350766248445d48d78032128446b8d490bf608cc46dcd11082d235e32680190a5a128446b83f5125a017c25088db11da1132496c3f107da13da476c467199628b464e43f589f20fd427d48db8942327c517890108a2113406c83cd1bae18a246bc0190a5a235c46d80190a5a128423388f5145a17ec11e821f1b82310a46dc4a11202114406c894f09a6134451b8dc1058e13ea46bc0190a5a128464f8a2f120222ec5598595146d22ee1d9802709f521a635e89b90c0e1f7a426c98b178a08c402b47a5846625b23a9c8790c0e21fa0e0c22b145a0b4425280e10382329a388c4a3037e2fb42b246ed8c1a21a449687fa83830f4c5f181c08ccb00b40da4629847a13441ed804485a335241158a2d094a05f467d423d89aa079426841eb83a2037c60682fb00a9074602d805d1ba1070602083248033006431e863b10c20064243823d03d618d40e083710cca236c66282d10c5225f40e8462990c20064243823d038218d433281eb11b60b4437688390c521c446d142d183d6218400c8487047a18d433288db1b460704314850118ae0b7c4f787110dd60eac15d8aa308ae0b4418a4711890e315c20c83a70756028c18a83270ea61c4445187618c0e22723a9c8690c0e21ba388c7111bba10cc42c883710ae09d462e4711916221746d288aa8ddb121c3a9466590c20064243823d0c6a0dc40f5866506a22b6c52f856f1b46168c60a89e1082e0e9c26e86b10d7a0b2430387a510dd0dc602e890906a637942eb41c190c20064243823d0c6a07ac6748a2d1bf6168c1b888d70dde1c4446d856f1b461bb430381c08e2332c462b43a380ba36e21b8c8610032121c11e834f055a21341498761016a37320f5c8610032121c11e86351a921c440b785c31176275c0f58a0f1bbe19920f5c8610032121c11e863502de170c4eb837103960e8c47681eb151e2f12507c97918720b6c4a949ef890e315c16f8419075635ea4ebc635090e0d4456d8c0d06e223b41d148bb90c20064243823d0e2214ec3a9c76d05bd1c466a48635090e0d3c5168c0d1176129401447098c86352a00cc0850032190c4eb46538e221d4c3cb8652884b1c243a5878f0ca5006650780191a950e8e6a485fb044a0574269870311ed0dc61f1859c803302143238a0f003202144308a7306e21214244887507450dc600c8a0f10ea109200cca0f010a21844bc8d4900320dc411989ef090a1224513833b1431289e4308a0f1a9200641b88979046627bc2448485010a333c50c81c500ae0b941e784471b7928660028db293df21844f7816e941f190c04243a39cb60cec0e28c3d18d612bc1e788eb0ace15a42d187a50c0a22cc1d1889a8f4b226445887a510b9109643089c7010a05bc6dd842518d630f4070833d0676254c3324425884a2df24f7c47701b2115c20c83cf004903b605782af1c022bea042c0ed010a19044ebcc7b160926c629e876c93172bdc17344258712105a0f5c4a7094a21840f58029084903b637d8861131603b446b80850c820aec30185371362295c3028b049363089443a8aad13621d340438db291af08942fd89d70546130446b81371bfe129467586970fda360a076cb05010a19046a580850c8203b430286ee81db021432088610032262c16589d70c0a03b21c9c0a9083503b6437889910ba0e4c07649b1844a2ab424a85fb1a0e313402b80550cc9262e042853d12ab1db437d487584622d62426c419055a1d843d747b7855a358a37dc6fb109a10dc3da46fb88661eda16fc41708321bac37d4019894637c42bc8de113de0b7c22b845510ea006235cc81f0f9e20a435c8804810b02142148b0490cb2194498486b904230ac3e7486580a62552214c4290c2238e2042c0850c9920e6545889f0fba149c42a41eb90c207ac0b7480b83960b92403c457141e11423eac8ab100221244588d170fc91bb641c8bc9108918a6314880a8d531aa443541c1913a1fec453898f0fbd05c63068dc4810b02143768e2f02e207023d7c4850912000c679476184560d2c4d846c584ea09f43e546298c5220521f2c62507ca332a314c8111026205c6d28808877f1b143fe430b84ea0962147c811102a15ac40b41c1914a226c459885f1b4a22b2042c6ed010a38ba0dbc15709b1021604284a7094a17e40e086ed10c22b0c070828f08f212142448001036e0c2c1df8d2f01462bb416686e70d02262c5368331153e09621dfc4a5094e2b0c0548d2e861703844eb80b30696020417180fd014106de43086ed010a))))) (q (q (q (ReplayFast.packedGroup 6 0x29da225cd650c16354a1a2c3450ff10fb64208a9310750c4e189889e87d71a941ff8bae8783165c08443ad89162542190c7df0fa625a43eb42ff97ae178216dc5c90aed0b5e2e38320843f0ecc476415d924e2bfc0ae8043043d0b56496838711d903d62e4856681c7115c22680f501c5003600c8051001a12341a9863d1a5618d46ad80df06a6123402d870f044a11441f685c310150036028863b0019098625584f8843b002c00183b30ba21e320fec3b309f9075625682310006361c2e886f0801b014400680a1890e2182006c051003205c40ea80a11ab600320fbccdf0259003600c852d03aa00345138860801b075400c805102e207dc00280631b0211cc6ca800d0b46171458c870a83ef014400c805911b218d44e341d5803201440b8800701c224040008457079a0f0431a86d882e30d4454d40a18142000c00c84ad00a2173c27b83b110c102860288019014212ac2508481001a00a4013871b00ae016423984fd0b462c6438340a194ae01544908a9b000901562e783ad09ed014600c805105aa12ac25684a90142037c08d80548143028432381710142190400c853105aa12a425684ab0bf201440ea848501da07dc000834b1a1d07de25684ab18a9075624c8ab7156a0fcc1f583f701c2075427e870f0b8605ec10e8c1b18da17da0b8c0a10c8e028432080190a620b5425484ad095617e4028817101c207cc02f85bf156e262c0fb81fd09fa014c16b41fd882a0204123860283ef0f7454781f682e312b42558c6a8143028400c82d509521c22050c01905aa128402880a109d2169c0b88861090a23ec56841718032028416a84a10b4e038425484ad0bf201440f98ab700320b5425085a709ce12a420d80a902e238da0f9c3610e1d028600c82d5094212a425684ab0bf201440fe84f107e600a4660849901c210544c580810c060bac041824701fa09cc05082c3130a098459781f317261af437688b3109622b442f8a170fcd098635486ed116622b442f8b19113507f600c82d5095212b425585f900a207f402f83f700b20384387826106c107f60fe805305b613f20fec1fd198213f402b82d783f21e920fec2ff03fa1e9402b42d585aa191c16b405580b60154119870e8893263400142d780a20b5c16a844b0c86014400c84770a5a1f543a9844900051d4e00c805105aa112c32184770a5a1f5472d86430a5a1f5429a8cd9145a061223bc40511da12641d78dce88971c2416ac05100320b542988641080a112c4c6800301be046c17d8d4a8897006402882d50a62101422585b3161e0b5c23b45ed90920cc440d4477924217b4660444b85aa19046a5440587e60fdc27b42d58032356c326805108ee0b5416bc48910c10b562fd805105aa37f424c42d58032014457287530742379c24c8d111976245416a82d705ca23d446b8cca85ab0064572844708960b541c683e10809235e1e184548fab31142e481c50ace112c1e7891b10991d4e24c8d1111d91c3e57c82e88bdb17240e285670f4a0f3c01445bd83f207f427c447780a2006402f8cd907e60fdc27b85350bf628b43bc43a38faa226216ec1bf0afe15820f9cb211135014600c80510c8207cc25684a90556038448082d908ae170c02f83c108ed0b6607082dd120107ce00c80510a6207cc16c898d074601741fa81810c8e0d821d1c01900a214c416c82310c8207cc490833d07450fb6547845087bb010454642d98032014429882d90b7a24b427b8457075a356216cc0510c8207cc00c853112420cf408b80df05b20e8c22b823300aa0e1c4a58a5d0ea50b6632080190a6217b400c8921067a0f72028c01905b2017c02884ab095a12a402c80e11202115c1ec83ed0db3170c23bc477039604045e243ed85b2014400c84ad09560164070845707da017c02e81f30c860d84681886084c313f4130860288930f342e3892280a30144224466387e20fb44d9444983e60b6457285fb0db2016216cc01905b212a44b688d701c20b76602866285b307cc16e82d9067a0cec00142d985b20064224852d0a6a0b7438782310016006450483a31916005c02185c3135d1c3e00c84490a5a14d416e82d90462006450483a30006322c5128c44889307cc16c801912420cf432643a3941236e216ec1f300320e8c19e833b12420b746f343a380320e8c16e81f305b6112406f80e100a613fc68888608893006450481f307460b7416d82d908ae11441ec85c3151e0f4c60d838708921c3a16ec0190a5a0b640f98a0f01c20b744eb8cb51b7623aa507c0190a5a0b640f9845708a20f641e78dbb08ee35f407f8a3113af235443043a385b207cc00c892107ba27f406f801914120e8c22b838714d10f7606f83dc924323b4029839d09f10f7600c8a0908a2115c54783d9079e11dc52b80ff0466262c51842d980320b6425089d685b307cc00c8d5b05b10b6e10185d885b32b941ee85fb145a0b6c228845708d20b641d083870e1e080c224c1ff09fd0b6616c864312420fa402a8c1e87bb295c2fd8a3705b611a422b8921070e27f20f9c019089214c43208c0d10c2289c4c08d5b0c8e07ca155c4ab095a0aac24041f38c82303400c8531141e295c51b8a19070e0d6c22b85bf01b213e423b81f307c60f742fb4a57804e00a427d4a37889a114406f88ed070e00a2507cc0d141e16cc2be876501b2) (q (ReplayFast.packedGroup 6 0xe2418a41e190921f9444c88331002082c0a480c785da1a1a015c63516ca004c12a802b16b6031c45084a3040217ec58684730e79031e009802b16b618d4063863b0c7a078410282ad054620e40b0831d041a122c246862b0e9238fc22c8cb908c21d542fc84af19421adc206800100ea09c42b485bf04720b463d6843f0fdd08e63058c49105226243e7420d8c6a004c1518b5b055a058431d827303c2031c31e820d1c2e32d422c828b047216fa145c60b0fd508e617a8dbf0db619dc11c860b14010836383863d0c6a004c063831d0c76103453b8b4b161a115c2ab85510aba18cc0f483550441081601581e1002618d4063863b0c06150c0d980d683c318d400980c70c760abc301854301ae122c246862f0c561d2473b8e3f02ee081465c40c784aa0d3c56d887518720cd2015c02b0c6a031c6cc41c1921e055c0da81e109b1031e00986350c7a0d3c11580c701c230344af848b07220704696844e8403004c15786030e0610242068089018e035c245848d0c5e11141dc8e770e3e2d3402b40c7869e0b42015c63d0c760fb400986350ade165c01586ad055e180c1a285010a860424204840d08b2022462486db0dba1ac450680c701ae33a448e85a302ce137c31840c7891612343178445077239dc149817700ae09a405cc5f9071900ae31e863b07da004c31a802b068a031c15681b3040233a41a7822b198a175c05c826a8403004c31e86350c760fb40158345018e0ab439281b3891612343178e7702ee09bc134822f1555031e17a856f1b461d8430387c10fbe0a2c390402b8026088c15185fb096600ac09e80270716031c0bb83850ed205f43898ce5089905f6245848d0009031e0c382011862323c555863280570a8c111893117a609a2009c63b0c6a18f410680131092031c0158487082e0e9c45888a31156169442e82df0a1a0ffc4ea86b10d7a1784615856f0f2a1f92063cadb10ea10bc1d6899c805718d45b28013841a004c24384190c6a18ec1b882f7082e0e9c31e82df02de1bac3568cb708b206cc6a4879502fa2b0c1cc866f081a297c04180c70b460b2c41c8e270626227440987f90ada00aa189cddd05ea27e411d8a290cf106ce20b8059081a020c0d942f795b621d41d689dc836715bc0d982cb8c0e210a0d9c1b31bba0bd4624827512c906ce303881480b30e0470b4013841a004c6a4863500b22b6c51e842f075a04862138d9480b30fe431d801300b21e545bd812103660b2c42741b383660b2c42b41b392d201be21587b480b318ec02c863d07da20e4713806f024315b46db406f8642082c303887910ae269c1d486bd0d622682015c27505ea180c38183128027083431d86350c7a004c1f6887500de18bc31682f71bb1004e106863b0c6a18f401581b315b621d421780f702420b0c64d8013075b122c2e582f7879a151422b84af1ab1048631a820d00561ab431e863b036621d41d682f505ee150c41c8603093209cc225889102421f742b883270f41112e17a86350c7618f44cd844b0ae2109c39087d2889721b46c287db187205b41938282875b10bc56d83ad08be12bc24585cb0a890bde31e8635041a21d421780f715b61ab431d889f102e21ec42c8d51112a1ff413a89e105ee1f841618c9b0026122c2e583cd0a8a115c0708a9880270004002801281ef04b407b80fa885f01746ef42f7968e052417b41b38ec21ab41a28e2700b209d417a85970ade06cc161860302120c4e204840d08b2020c13cc965189106ce2b7899b1b461c843e989690fbd00ae106863b0c6a18f4016802b06262b6c43a818d03662b6c55f8279085e1ed442787ef0246029412c8327187237946ca442f887e109c3dc43ad95b631d437a845f01c20eb219acddf009d06ce11284f1057217ec65c81b308ee1022165c6071b850166404867d101900ae106863b0c6a2a7c41c8e0500b2112c24c802b0f7e21dc3fc8121024602941938258805718ec41c8635085e00ac3d587d70fb61f4c3e58123014a15c412c88e1064e299a015c2cb041615dc015873b0efe1fbc19a88528aef1d9c39187ad066a1ef2015c16d0056066433488e504ae10ac1938b22893320243f488110f9a0ffc2b88bdb129110be56d848b091a33e4637842f1b29112e303844a80b300b41068635044a17ec24c8adb10ea2ab463a85770916341c02c457799f215dc6ca44998c7618d424c87bf10ee10bc42a44998ade381422585a50931112e3e08879085e215a189c6071b89083610681150c7a2da4225820d01ae180c161863b0c7a18d435689f5121620e417a8313104a20ac417880510421f3c1d4820b02da0a0c19386330b461bca189c44b041a035c30182c30c7a18ec31a86ad13ea242c18983f905ea36843548729084e1f5a225c20d022a18d4225470786ce32e45ab46f18012002c11a8aac841b18d424386f116c908160dc820d04091bc63058d688ddb109c41046d981121032356cc99012a0aec67f82bb1196042430146a9884e203233ec817125625a440a43ed908a210c2b683ec8b8725144f145bf8c16207a2d3cba30986158a2bbc22512f20f9c3ae44c39746130c2b344f1857232ba24cc839093215da1f6c84507da210a24cc4f1093115de303887889e323843e1449990b220244298a550fa512063568c2a84b3096433e8d0888ef130c08444738732) (ReplayFast.packedGroup 6 0x121c0b88013121228e46608463039d0b160368487058a0b24231801300da121c1308a5f0ca20d24165c46719ed0b262758416858b01b4243844d08a22e8c11a82c509d639bc6bb42c5890e114451f8a5e846b121c228844d002605c448080df0c36235411a80030b9e28e2121c2430b8a34ac25480131972118c47e82610ca20d2403142439a56171425488dd08a2090c0898062855712844968a3b09a22e3431442a98a46214a0fec633041a07f4255892083fb18cc1ac820d03fe07f212ec05d04b90a2e28c8896813f004c13086330552098c3bc89ad1442027c68f4279801604d41e483db09ad09c6264810884d7113402f805b147628aa131c05d02260d5c4038457001612ac1c38c1284c32a6c1a386508487016c6bb42058ba205e427c820509f908e625588d9000907362fd82251a92004c1cc800506a6037c32881cd0fe2076c26b4235843e17ec25684e5194618cc1ed8d3a843f08c4631421d8ffa269c3f741e182e2385c5d18238839f1134480817c80ab12ac02a41c189423524268823d0bf63214559823314ad05f649684ad0da901b60098d6080b3049c50d404f80261942015cd2d0811004e009863d0056121c20c841707620ebc31a863b009e015c25485c511f234ac639807d15860c9c1ae826300a6248472680f7016e2c4c29686011aee15a401780d308b2020c02c88b11092206c36281e080b3372428085bf09321b14036828a80af03741e988070082279a027c013090e105c1d783b11ab6015c16c8ac28057004c31e802b009e12a42e280570276122c246805900c6370448a8af10986158209dc5c5095234ac106895d07661dc427b813b03fe36c202cc04f00ae004c47c85c50952122c2468755043a018c2078e4500f2350a02bc01311f21714254887515b608cc1d6876502fa3742027c02b002618f40278057094214b42fd805903820e640e7820d100e370410f807f09f6016c45d8778839f122c246821e838308f426a8cb9048204d420780790469016600984a10bf614b46ad8635141208cc52b8399047a13542688aff1972067c3ca840f184e2e3400a40578c76073c02b804f0056004c30081c100b2385c004800b095617ec62182b90469070602b81cf1746004c245848d1b82070471f41cf8c76015c5d1804f002618040e781711c2e08e6255805506b5073e02780570c02004c6ad8ba3091612346e081c1194e23b431584ab004e13f20e0c46108c632842cb810911d9015e31d8057009e00ac009863d11ce1024206856f0b2e116465c81c10d5a0b0c044831d130a073c489813f026a07a4110805f00b608720e7c2350bf612ac37e871704721bd20e0c8e70382015e31d80131ab6013c139802b0c7a073c0b888e7081210342b784590106090c35682c3011226140c2860100ae22c4424885d0fca2264400845307fe28d447786ba80af0b2c713805700da168c13086f484871024206808308b218f4473856f009e09cc015801304860ae45b282cb0c0e01b43fd42439ab60b14504808f0956313a0e7c04f0056239c204840d0106073c356844708b215bc246848b009e09cc00986010c5e18ac1c88cc10bf216f417282eb154e1b6c33b823b0fe5073e20484471972103431e81cf057229dc31789fe839f0b1412183031316073a0d9c22517220c0c0eb82e6809f004c5bc804f0c76180c31a83c0809f004c31d81b3009e1284296823d09a232e431a840f0b3a0f6c722425d8c66044c4038457070e2a92106c5cf12f5081625583b2809f013c0d988e703832b1c6c841b380262de402781c10365073e246848b18de10fc6ca41c1881218bc1c88233044a29da027c02b002618f40278a8113b612340178d708367013c0098ba91502239c0d98a090ea20aaa0d9c40d0106102422c88e70c7a15bc0158a77181a0c9c71881b310921f9445588990f8e200466b8d3d13ed06ce1658a9f05a201b617a8278809f00ac009863d0d5a2ea454088e7081215bc0178459009e1a2c31985a30746389c1658057930a21a4479826b0d761b5c6248ddc809f03dc64d402b802609c401584a90b8a2c345168765079e1cd431d8cb90c6a1e4c360402b802609c401582af0546013c250852d161a11cc52b404f8056004c0368ba3009e015c2458dc10366118471f41b3873e32840be85d1169d015e02c8e17095617ec12e860109f5013e5d1801304e2095451684ab1942385c230848b091a329c02b804e80db0a8c15682af00da004c138816111ce10242068a7708c22d2c11780750366122c246800106aa32520d9c0090c7a201c02f863b039e08842cb8de280db0a8c157834f0456239c2048a7707223032015c01304e200ac016806d094214b450f8b0d14ae0e6457f81b3038101b6009802b00da08146898ba90c062e5c1e04205802600ac03680130c061034106820509161234555886514ed00ae0098b79005509c61168912840308044f8426b930a0b242f085e30ab236144fb8b8e841b004c30189db081a081453b82230e26244c6ff4205845e2c3403a84e904d901b61a78a2d045612b41358cf100da1c3a015c0130c7a1ab45d48a810c0618d42b785970212102422c802b040a212442e87e5113220cc6498800840b26145b482390fe5080630d8663194500ae009834f145a08ac1c884e50c65004e0158487082e004c08a834f145a))) (q (q (ReplayFast.packedGroup 6 0xe5408482f91bfe125c149805f149500a65dd8381123e00a423583e100be0a4c17c835e84cb14d416f853b05b202cc13284171776010423580150815099629d8ba305ee14d416f82d9016a180432186350c82124c24b805f04ca102c235861f073e32844698a2d1b350996059802d002a010401f839f194205940058163035a09942fd42f7972e118c5a942df9782106216cc2d305af017408c891f082d0b4e0e980b708160024235839e85a3103453b807500121064739841a859710ac44042c98e7226dc63042c78ae6196a162c15b0089087e119821e85571174446845b10dd0aa60438940850f0af404880c5050d07c600981f08517053411383111a810a1e186843b008909ee1868d23008909e604b82bb1966034a135c26315020062131c2c31c6d090e112824d1912025c0f28044841b105c20d848f092201f401289dd0b9a1c3209dc5cb0b8a0ed2071c0e3027607b445a84630026239c5cb8d271a5a3514078894e827704ec0eac60d12e504ee0098b0081c7038c45480130c1a22da071c0131aba038c0c4860d1a09038e07188a70026183445940e381c60754732813b03aa0834139827b08c6004c4738b971a4e34b46a283e10ba607944ba860d0ff5083623180130bfe1b1c3528d9f0c1a3514449856911ce0e3c25b41d588c6004c40e88ad113607546e9828719321f220eac8cf071e239a0c4c013173504ee009864e814309fc3e2406382b6134a02bc157125101563e8829b0f65004e00980a100ae075400c800d04c634ac31e818900aa018c4f98419027506260ea80a100260064131863d1a5618ec121800d00ae06244f984190026075402b80a10032098c121863b027606262548063079a2a0c0c482d68277004c0ea80a10032098c31e800d027501560098019094214b402a83f5041a249c58682c6841b004c00680190c7a0832131c01303aa090c0068d9884c338ac49c425d870e0eca121c63503a908e661b8c3e846b12044e2420581be201a100c4a10a5613da0ffc2550f5104e609c818480c734ac2e284a906ae018a0fec16d033107ee256874c83d7302451141cf83ae072a0b7c4ad02ea0fd2079c0e3115e225428e885881c7073c145885a80af028400981d50032003454d85d103f618ec31a805701e612a40718d7d0ace14b46dd83db0b421064228803f13cd03ce0ea80a100ae004c00c805b0ba2003454d81ff02de017c11c40578142016c00981d5003217440068a9b03fe05bc02f8cd300be004c0ea80190ba2028454d81ff00b600340b78057100e016c02f85d1153618d41aa834701e607f401786011abe1bbc30385ee83ab004c0f680130d7d073e28b82a882e30a04461416f801212ac27f838713e1028600980a0822b2f5c4d340f38a6a0812071c05b00be34ac254892081af03dc065409f8a2617fa04cc76f17661daa03fc07918c501c625085fa80db2e645f38ca4809f293431240138026013c0388637116a01b471d40718026013c036883100e2118c5a2407180fe004c038805d013e05bc0798d6080e301b4038811501c501c6009804f10b6299406b891080db013c04f816f0026300c56d81cf02e23074532404f809e01c408a806c80e301fc009807102de027c2da8c03039e010c2bf80990bee085c1698632822b027c03f8114839f172c1e689230759013e04f807f009e045403640f3996a11441da81111269038e04f816f00fe23741e680e308c20edc2008a7e809f03cc04f816f180605c4027833f05fa07ac46383ad087a3652027c16f013e300c027817188c616245e740f38026358406bc07f013e05bc56d80d70b9a016c0098a5f068e19442318c51196a385c1cd80f3165905be0098171115237b404f807f0026118c0b78d60839b085453d417182e2181c4b9417182e2118c5ae41b5842e05540da4151894e054426941c18a0a1444429417d929e011431281e309a505c603f809f02de01b206ec09504a5027e009837680ff01b4243807f1a56027c4ae80dd02e214ac558417180da01fc06e84a9117e121c695809f12ba171470b817108ca15f46be8a6f19ed05c65d08d2a81bb01fc03684870486027e2e284a9090e05c42a2890919ed01fe036848703aa128403f85bb0a56297c4c0825d124101fe0ea806d090e027c2e785d102fa01fc23181c10556037420c41c180da027c24382c880ff12842fd844d08a2395413c807f14563444737417d894217ec2438d490466089468888d5083e0e641ad83c3000a02b40e0890f0a5e08d423181cc813f075425085fb00da121c0098a5f039e05f4232846108c6027c13086510a5e34740ba834919fa13da0beca5f094217ec243844d08a209ac5d0811300fe33dc138817c839f121c00981cf1472118c11a41d580da121c0ea85bb14be080402d825d0a66098a100c06d090e0b2c0ea85bb05a2118431f8201058a12ac11c4201890e017c1d8820d1a060802162ca5f00a6121c16284fe85a30754165806d0b76297c243844d08a22e8c51f42cb83aa01b42dd848702e2242416541e1913220043ce87e483ab075403681e1090e173c20b82c5875e08e602b841883c3075403682c5090e119c243825d002633dc130846304d5075603682c5090e05c40f081cf0b9e0b6451381d5197208e41a980df122e236a11cc5cf047224944f741d588a228dc06f81d4839f) (ReplayFast.packedGroup 6 0x102a06dc32111d1010631a80510076190c1908307013601046a740518076002400386350c86014419f8901194e113c3658b10813700ec0038225060e256c03b854118b101064748009000e089404789d1049a3164151804303ca075c0d9816501b60d8402f83d10ac618340ba403b8c8218d43218321044a0c1c0dd82f904c200ec020824d01361fb452882e7131627ac2a98a2d06c2041c08b841911d1010601d8261001a06ec17c86410c6a190c112830705720a8c09b8939008200fc0a085fa826f089418381e50d2e057c53182e702ca0c7c00581370226010452883610ace017c1e8403b862606ec17c85950b020c1c13083210fda081c00584a70076054c3008926862708940dd82f9185a13142fd426183760be4130894f012e30b4267841084c309840dd82f90c820cd4189859a866b2fec46f4333812e237a130c1bb05f20894021803f03b6165418f88e7194217ea0ddc6410c6a190c1908225060e187c19f8c1104c2293c23681bf03ae06ec125820118c60a8c300833309b217ec08383890956105c6b68d551b8a077c459888110be15ac4b4426184c204cc0eb8c63068a0cd425285fa868b318c04d8045049a31641ef860112e10cfe2318050866b00fc07f8c588643089418382bb049a024463c800d010e0c7c125813303ae190c31a83210666016c0e588df18c612bc022805d0c820f142af85db15022de434b4333844a03944c5836113d50c7e1128307063d0c8615d830718f2190c112824b10c225f408681ab005d0c7e6688a6286270f84204430989962b2a17fc8530ad6215a090c58109462d82001c8df0c4900060008003000a2b0c0908cf885ef00fc0df83e885db1024222838c85bb34046e54209865e08241fd836e85b30b0c169c68d0c050b3620683df081502a65ea8d4b197212a42d982dc804b02b4054844900490a3e20a811911d907de15d8279012a06dc06780d30c862902086c2bb0446277c57d810d03ed09be2508af104cb301c27d41418bf2312c5c885d305ce262c2a9814084030f7c1288e2b080e11c20f9c399081e31b426b41d38f16004c3d341b784f21ab44658c9907be11d20cfcaf1075e12842968b2b0262067c0ae41af807e11d20d1c43f10a105d621587c082cb0b9c1708113183d058e59283331ca102de4078331107902c60588153162e14c452182bb094224a41138e2b0bd602dc5fd8b2a816f38ac5fd88e8816314c44b780b701620ebc0b288608163128429882010162058a0b2c0b7094214c44cf858d0732276c022416389422ff410040b78a6212845038a56816317ac5ee407997c6268c171404f809e102c20683df073e00241c08adf016e046420b404f8c060afc139801500f202c445c87c71036200442481230662013c1b540b18c0a2aea03cc0830d2619dc0148a4701061a4c33b823b009e2d9c3d9404f85ea3642014c84b100632b445c40158c6a00a43b6893f009e02c400a846b08c6188c03c85f9095212ac2568ca1081a2a7472784190762125c0838d9a80f317ec0b18405092e046420d83af073e103403c8a7682c7105c20c83af00fa0e7c53b4015816200a43b686350c060ab4027802d127e190c320840908162e8c17b816302de0e041d8839f0082010c00a878500f2125c02d8165035e13cc2fd416f8836105c08c82d282c7067c0b1839f194229f20b1c041008600540038162816300a43b686350c060ab4027802d127e190c32081a309420e6c1cc816f081602c420c841b07e605d40ab814f008a023456141758732128459684d31622253c2ca82f7011a01c424b8ac319ce016c0b2416f949e187c43340b1953a074c0a7816f02ea016c59685d91a39013e0148603055a1db43218635009e068c1cc82df0162102c16b81d28163153c52786230c3e055c0a884d3165a2b0c2fc80b11b36262c0f941a380521024527861f036d06361768b1f132d013e014876d127e180c156804e80c320bc41487151055013e16882d905bd00a632186350c8214ec30085350052349402780af1606234416f83f313b6239c5f7849713be0d740d1826e809f1404321863500c2293c204840b071e024c044804507c20e540848ac3009e077c459889b10be229445683ff097a15ac17f8a32809f21d402740618c6a140432180610836105c05180a9015a11e40c682650b620b3437386e90d022834189831f051e20fc3fb830910210c7e18f88450ffa0c2c40b428f851e26a2189c7ef106e2024184c33106150a3e1df856b051e37dc185884284cb22cc44d885f04ca22920c6c03f11be2cf401f88df15ae125c1f78309031909961ff88ad097a15ac2f086bd11e61ac425b83bb09b9018602186350a020e9c3758bbb0db21024473861f00c209940ef88b31136217c45288ad07fe12f426e856b0dc5099671185c107122b0a0efc60d0c1e221a030c0431776239c31a8ae300c106363788e23158501865758834805314d430086350c8200a420482d111ce293c311861f09e237cc2fc80610832106c24986eb0abe366a030c0290812293c29a82d10c02188c6f985f902aa398c01681df09e2276c32186350c82100c02d818d035a01846cd40298a6a180429d82df05b209941118029149e188c6f940298c6a190c29d86010a6a0b7c05980b50052105c111840b012e0c4c5f383159be60112189c22307c2)) (q (ReplayFast.packedGroup 6 0x343208409172e0e3c696808301b20d241a280150a150d161a2834f114e224c3ef81490a3612ec1448b0a869f0d1430687e71166226c144856b0292146c58584b686930e6c4a78ccc868f210c306884a868b1fec306880283bf077c31a8320822b149c105856b022a27da190cac1064222aa0efc1df115a184c447433586621a1a199c43710c50c86309888c862b172c2e68000824309042c084a30dd604845df855e8483105c20d81190926125c1f7855e82f316041868b2d02f20c4c3018979048204d403f821f172e0982189c4a30b02134459689cd1bc200ec5af4179894616042688b2d07320e5c1c18178861b0054184c53b12a90b6e11182291a22099216ac00101560d0c57442cd8d061acc32b867f0d4a05b45a38149032e0ef45a040818102318a10eccdb105a185c44340f1841617743f78527043901de1128307185a0b9c03b80f1063d099613284f684f7089c13d42c586122fb2154c9a5125a317a14fc2270452318a147c09105420932100c2010c49018e2ca80628517149c6154287858a092a13dc22504522f2c1c18c628467128c2bc8af482f3128c4d28ccb02f22cc20e4c84d131604fc1198c62829f131c207408d906a1d0441a84a304f61344269839b0732055c0a7804518c60234205846d039109ee41a84b50a9636bc6f742618946134426989a50e5a091e62f83f10ac1090e11b889b043608dc44d879510ea25e4119847318c5086e251887512f22bfc11982118732318a103c5b70b7200020edc56107e215920ddc5c7150d06d66258247059906ce1a58c24832b082c28d819483630aec04a80ce834f0ec42028416834b0b0430141a193da0f5c0be8ba282f305e4006846f0c6a0034576860f033b10cc4284179801a11bc31a88630c1e21c20bac2e705c2044c1b0416f85862a020b2c3d91635057e1a983510001054e65a890118c504a65568c62824b071c49e410388360a3c20b40f58002061466c40ef867a0b82073c33d00010326158831102a6057c32280ef0b0e237c2c48129012229ac12985f1053a08941148c630c72187c08180c906fe2dbc089836301ce0f3c07a40c98422069c0d2812502220322077c2b102a6057c18880110c72059459f82531a6209342f8829d181e0e9411480ef017205bc68881ab183236220b7c8611a2213dc54289fc82cb00440a98091129e0e94043828b18c618e4158815f02ca05bc688838d07b60a1c20d416f802221820b2c08702ca0ac40b7897518fa382c430812b9a2213fc095805282df09142fd416599c602bc430415f8bf212ac25682a912ed054e3218a448257046c36941258952000416a8bf281df17e4113822907410046008802707c204aa013c2b115b20c3418a4011856217e411382290022295c0778027024a0e641f0859f04f60254122815e824b009c00880ef056227ec2cb821b024a0f8c2078095048a1992092c027002203bc4fd85970b3e0ac413d8045012a00b40da4027802203bc11482270bf2295c1588645004e27ec528812b0b3609ec0f28095024a166a013c2b107320f84528859b04f6079404a815e8023088c15882370a6614d4297802707c22eec0a9801114a209ec04a8c8302de258a008c3330021054e29783e1073e14cc2cb89990f2600442768095005a2722013c02702570f8c20440278a5e14cc1148223044a089c158830d004e165c528859b18c609ec10a8095005a272427780b90c7204ac1ea8d1b081104ae02e8e0b02560dfa013c229044e004404b809511be011401689c909de009c39c8a9481df00441228227012e237c04a808f09520ac452b815f01de054a0afc3e102a70114092c02d130503be25482db00860f6c638838d09ea00b40d84011895203bc16d8011192e0ac459f8e250b3216842d98c70802303bc1588b3f0952160446f80110b0e293c4bb82530be2090c1148c630d92103c1c084c309f6171c0ce8995024a040c089837e81df0ac459f815301de059431c88df0022161c527829d04a6040c12181a706fe044c1b141538a5e14cc1588b3f0b9205e40a98b3f0952161c52784ff1776103a077c5330a5e057c15880010b8e059446f801106f225dc07785f113d608a463183cb15910596297853305622cfc0a9c4cd02a616820afc2b1167e049446f827b099a054e1f0841081ab035422a414190fe10c43e3412f89522f0a083c87f0c1221ca06dc8830a361f6204dc43d106d022e14f8caf198d01ee248848f000101d665c86c080db007400f825b0e5d01461ab80008083039c097810280770c1c112803b000e002403d8041011e3164021839f0819010603d809b007618d43218321044a0c1c03687ed00ea262c474804106c2041c20c4041860e0c8401d8051008201ec0368075000e1fb4045822509b60a8c49881dd0496068449f407b8282036c112814100a200ec00385fb12f2022c03d8d2e8117089418382e7040e00fc0af4041864208942fd8041028212844ec40418082089401d85fb00a2001c190830702a601b43f6808b05ce057c10384a913b1057e02181db08e20be2036c0510076001c112830718b2010c01f847100d9054e04d803b00a218d43218225060e023c4e8801506ba33ac34b836105ce017c03d8caa808300ec31a8041110221dc50384a90c1a21e2020c04101b6050601d8307011e27440ad8137949e) (ReplayFast.packedGroup 6 0x2cb42c08261134a13442318c8d02f907ae402803702de1f3c320882f041602ac3f58a0103660bac16e8ae2815700dc0558abd02de02ea055c037157a0a8c111816f012a2fac01780cf04f22794055837d025900de4108c91043a00da030c635106900de12f824300c200dc41a81eb0c99090e01b853700c2180c1578abc821302cc697406180c2095441580610f9e2014084882f0fd6097c41a816b043a207a0b5c5a90a1e05aa0eec4a5011d00de01b806184862af201bc0610c76077440f87cf00c208bc4158635006e20cc505825581762af20eec63d00c104ee15682d280c30184084c6410209018641a822f105620a44178aaf0a0616a44198255104e077c23181090dda209400a840903ba38fc1c78a01079e12ec09d86a3074e24bc0304109845e190c41586b9021200546b242558c1e20d210ec63d0439090e0828635106a0424571422f99222082084c2c30026006411782d3191a077c16e846311ce2e5c71f88df049204245968ba2845f004c10ec64315a907ae57181df0362118c0c58d1912f105ae1448688823f08bc10e4105906635e40098a5281d7118c5fa404d853e094201bc013105200dc02682430fd6088c417820b031e0d9428186f90e6618d44188147052e34cc36686d102ce05ac5068659142a179c2ba81eb064e09d4134404d905e063c4148503131e27a441986351062051c3668a0d10d500de00988270c4e095441788290df21ddc39985ab0b5a097c41881470d9e1b4434e8659020a0bac01b82f305ea1e7416388330ad2177c026862508b211f408f4037905e16ac2d6825f10521fac3998777105e09543138831028e1b4432c810505d61b3c34e82970b46082c009882706ca1be43288609051e26d42b485730aea177c312803708b203ac6048967093d0a3e11187330eee095431381470da2196408282eb028a092c13ac2a10f61041614b820b15fa0dbc082833684bf004c31a824394a620ca0eec1dd03bd08be0098d9a8453146c105832f181207ac02682c7146900460088bdc844f0464680421189d217ea106c3ff11610436076810c8413004c10641b384ea0cd20c6c01316f904ee68c8e4682171484166410784ea0632054c0a91af103e6111828e810b004c04240f1845606ca072c5c51381023e0478c62816702cc63140898112318a043c08718c503860708c62801300240724007800e0392007c09d0612003a074c21f12f10276007853b01f206c42c18579094602743b682d11bea0e6416f83490bf61c04106409d801e1e54037c06f109e10fc3dc408d90a201f621f87ba80db090c046400f801e16040d88bd4808317b445c400f801e01042c081b101f215e431e8226801f01042c081b100fa03e45f680e90af215a404e863d0a020aac37d810b16e62ddc584813b0db61b7436f86770d02283432c81070d8a003c078806d041628d424e82088277312430487f4813b128c04e85fa820f1f345778808813b03e4020807d094608c410f8aff0702027443080fb95ba105a04ec1b10b06128c02f85cd0e1a057457f8d6f07063082020c07d10c218f42c081b100fa11bc07c8bed094628b42fd8b5b063a08bc63180fb15fe1804086809d0082016c1ab80b515d103ee26483810c06097c20d407d80fa2fb425185fb16b6276c117821080fb06c45f68583094603ec2fd89db05be0e6403e8ac3041a04fc58d813b0acd03ee2bc858117da06c407c863d020e024c01780fb01a6180410d822793ea294c48540fb8b022fb40d88107012603ea083c10700df109c03740f99b6a25e4113822918c62fb407c8097119903e637d802f05762fb4048860301a603e41624129940e04a20d8c0130b0206c46bc426f8baa0a4c631408d811a200a0d8c26f03620032137c0130b0215e432441b197da03642c28cb908aa0f3c2aa821f05ce34e44ab41a181fe293c231808f03ae0c7a09ec5f904da04f4647410d815e0abc01784c1021a0c8a085c9d3021606c44448013191a22cc0d0810903be237c30288b083430dc40d88889002619340d88889191a004c085826f172e077c23188df01122a640d0417d87ae05f20d8c60f116618d40d843718c8606c2085c3631162239c085888886c718640d8c8b10c122f440098888821718d430788b28177025415d802f04f227940d8810b119607dc05d83e704520e6c5f48823049d0d7605782de86b32e8c1ac435b82121e4c63343598f26319c2af424188ea0f641f1855f15a609021a9c2770a122c1a18dc16d04ee14245db42ed86322a8216ec1df08c62e5c049800284df2dec1378635116209bc009860911110b06160860306362de43218345196e356c6e78d111422106c6b582ed122a042416e859684df09bc45980ed02de180c72f8d5b06362b946e78d11082e106c08c80f500be24540ef82dd092d0c6e18d84e7072509be13784a903bd09be16180ed0c0209ba1a8c17903bd09be4598e5f0bf6373c1d78c42845b002c1d7826e825718f424b40ed855e2c0c46883b1045a046c09585f901d908b62ea8350825723441d88b03023603b41ce822d045e04aa1a8cd11082a273a1a4c01506910d3e0098aba8693180c15f864c868f17e434c831a868b02b4620433f8bf20b6e11382da84d7004c135431b895612b4631424981fa078c124831a83bf077c0098d4b1b360cfc32183470076)))) (q (q (q (ReplayFast.packedGroup 6 0x168c1f5405780462c1400a8bd4805300a4011853d04c6180a014c6411a9619045ea80230c8e212c008840b010600a441a8e3f078e0f3c02b87c9024602a405288028153008c3db81071039029615c81cc80af191c32086ad191a022418e857d008a085c0a540298046191c320802905b21f22014c01104d2102c40e80230c8e212c13f80bd0106004432088b9165221d44018b4b02a60bd422a8029079e19d404e8691152217d2027c3cf043d004600880130046013c0ef80a9069e118c459889b02de229445c857100ae23cc519838f0d62140c65c82c9026a21d46bc40578026004444d804f1166008c054834f02de22942818463117215c465c81df0d7a24dc0df887510be26a42d18c610b4e04d2027c013004609ac00980570046004402788811972190445c881d0c8e212c0e6827305860ae43e488030b8602940918259106a0c9c6a5857f10ea06fc475821f02a107360098d630045015e00980230f6e015a0adcaad011d015e02b80a9802609ac01140578026077c23184610c9a0ce46bc40118026004402b8df50045015e0098dea8023004c40e8011114a02a402b88b908c623d4234827119020c4c153801902b6055c2fc84a5116e1f9c7018ddb064e05460708be28153004c0f883190045015e30c801300ae128c6a5405780ae004405481510032077c65c81b102ae31da0a8c01314c102a600986190046192202bc0130022015c45b80a903e6200a054c0130022015c05488b680af004c0118057003102a60548237002610d4438805702a2376a054c0130022212c17a80a905f221c2054c0130022229440e846500ae24a442f80230fce051445b85150cf5004600984a10022073445b864f0a560a9c21a80a910e107360098023094214ec0e6826b00af32e42328056839b004c01184a10a7628bc32640118942004c0e682bf047a008c29d801116090afe1388ae6847b004c45b84a10c9214ac0f9c99f0611073600981cd0c8e22dc0f984410f91073600981f3047a118c65c8649004614ec15f802d039908f60098e3703e7004c18d8023116e07cc664864883e70c6c009802303e622dc2508ddb1736054665c8465047a163c17e8929073205440eb80e1043e0b9a18dc4a1002614bc18d8463197211940b781571252192218dc01316090c6629d81f0862709c44a784d8861332e45cd42718026118c438827109420be600c8da884e309c4153c01308c621c451780231b51091e6d38b1108a907ce29581f082f314cc0f8416382fe197a06ac10101fa03541e78080826b02242064121801612c416e4113802617ec09a807f172e193207ac0e108aa34fc13040d38b7215840dc8d36818f128c59685810e5a13441238564813b087c2fd40938816102404988df0dc101d629683128047217c0118b9e80db02540f94023805e2aec5768871004603b45b8835d055e23444ef80af1606276c375810f027a0fcc5f783b502fa125c323895900160a9c03a81df0a8616146114023903a00bc55d8aed10e207dc401885f0fce008c45c86410c8622cc0ef884b0a4e082c2a5806d114a027444d8daf02f22cf4089409d82da09dc0a48353164d01b63f3864310961904459820b03be07dc401881d04ee01b40a48039006e058c06340398952190c6e78875075e105c20d82650232180407b80f501a6311404988de80472aec5768871004600e442586470c1600dc1608bf8807300bc55d8aed10e207dc6ed8023005e2aec576887103ee200c01c84a1045a373a01cc3650c32207401c85310e3a181c45684a91b9d008e0178abb15da21c40fb88030fce207442f88a50a2a2eac04e889b1aae0d8c0a483530c8e19ac357884b06362ae417a83bd0045027630c802f15762bb443881f71bb6077c5ea809d094603a45028c76822705e429684a30b021904090406d9006226c296806c800f044c00341b5844a12c40da808f04a10bce1128129038e23c40924039909622cc45c87e7113605242b8851b132600e216ec5610aca0fc41e842d185c20d341a58000859b18d444642c7810e0202162c4d502622bfa156c08f049907ee2fc84ad0956023c0fd422f881608bc20642ab81ee0224065428f8576044213cc4bf081909a61158aad04d109d637b88a284d328b45ad815301c203c422a8bf10002364c2fa422d8a5a08b2133c5b30ac10986130898b08a211541f7800084c3037c48241f383e6056c4ab840d049a0e6414f41f3849e094c2fc81f3053d0806100817f949e0c5c0bf42018402253c04b8319081e133c1cc804c8403080420441dd894e0772100c39b173105fe2368a4f129e056c0bf82510bf20a7c0cfc39909ad05fe527815b08da253c203817e829f08940a78a4f08c6187c0ad820104a205fe26b8c8103b9053e11282f9129e164c04b8b91029e17ea06bc0d7015a35ec6778a1315e205fc1d8800081af2de42508419092201ec3158a1300e2067c0bf807f01ad097e1018a8884ab0e0457f4243895228b2117c3df194108761508be8819f2c0c15780af005e0344067810f16e9013e29e8b291362013a0f5c9b30166099c25584fe804b0ebc1d8802482fb0d041a180008223025413c8bf6815702ac0888006815739c4088800880c31fac01b88311b8e201201bc22f157a00dc03080ed1ad1018610e810500c2207c01b816f0156367425481eb0a5a) (ReplayFast.packedGroup 6 0xbc3bf8047009200cc0258031006a005c34f805f0f4619043cd84270f0e190c3bd80651606277c033c10f01ed01963b9816b0071018e21f876680bf017c3b78619020d017e02f879b008e0124019804b006200d400b869f0a1e01a403580630d7a179c2d480bc80c7063c017877f00be1e6c02380490066012c0188035002e1a7c287866d00ca1dcc04380630f0600640898b0313be23441f9810d021e04aa031c77f00c6109c3c34063808e0124019804b006200d400b869f00be1e6c287866d00ca1dcc04382af031e00bc034806700d623441ae8b0313be02bc375840913b611e41f9810f027a1164096869b05aa181c2b48e610f2d017e02f806280cb011c0248033009600c401a80170d3e01a4032827703f9017e00b818f06ca02643b7805f04e60a543b3802f022200640a8405f81321dbc00b818f0186314c5d682eb05de0c9c3bb805f0ee60cc431d87a680bf08944d583fd0262061c02f81f905a1030e04c876f008e0124019804b006200d400b869f00d20194349866d01861404284878f0c761e9c0a3896f028a1dcc0b68192828f011c0248033009600c401a82330c1a194a061c66d0cce1dbc02380490066012c0188035002e1a7c034806500ce066c0cc814502ce05b43b98223054624c412780a30106030c3b38095120e0622089c4230f0d026602380490066012c0188035002e1a7c0c7823705120bd462986930cda044c21285090131044e303879705ea0a2462986930cda011c0248033009600c401a80170d3e08cc0a2819b0a2a1dfa043c767087e1dfa03ac63d0f4d018e323877a807318d43d34017802e2cdc0ef879e802f00e400b8063056a2ce2031c03909521dec0a9879f052e018c3c780750f3615e458b8145022614a43bf407580d201ac29280750eb2051436684d3141a25aa031c1530f3e1dec03187a300d201ac0a3851f0d9a28340438bbd0f35021e034877b02a61e7c14b80650a3e00e4043814682a7018c00b8107831e1dfc0178152817b18240e9401780c61e8c034804b0092011c01a803100d600cc05e879b002e10942b8851b0bd2018c3d1876f017a1e6c0198035008e01240258031002e109428d8571020d005e00b80630f4600e425484d303620546304878a817b005c05e8b150f1d02f63b780630f4600e4097816702a202f43bd82f5030102f601c812f02ce054432b86cd02ca02f20c0c6570d2a0a24629416585222f1a0a8c14900d201940c9828905221dec05ec6470f3d005e3b784a9031e012c0248047006a00c4019872d017a10940b08017026207940a882670f35054603187a3007212a4034806b0ae2146c27c85a30bca041e5ed86bc817b063c3968039020e02f45b1879a817b1dbc0c7872d020e051403187a3007212a405e879f058a13e42e2814b8c0a0042083c4cf0952052c009805711d60274083414b895215842b285c718bd041e3088776817b0a4403ac525020e1d62031c039017a1e3c596814500c61dec32186450f3e1e6c29280750ede0a44089c5ff020f24cc0cd407586222cc40bf84350f05018e05e878f095200e42c084d106ca01d4031827b00e101d60c78039017a1e3c03a84a90b022cb4063872d002615842d9864e80eb160459684a90c82041c063872d11d6044c03a4107895216042688b2d007610e415440bd8072052c3cf897f02961e7c321877b017a1e6c28d806900ce054401d8777020e0db4629832b05d605940e94107807212a403480650d261a543368a0d020d059601d877700d2019c03581650ad217a435e86c30cda19640cd836d028a0ca40c0416580761ddc033806b0c4a116431a801108f60cac24f86a11759054601c814b0f3e190c3bd80bd0f36146c25a84a9031e01a4035876f013219ac32b866d0cea1a5435e874518a617a45da877705d615a42d182f70c4a13dc2af88f502c9052e254814b050a0a443b98a1d0edd052e05e879b0a3600e4254806900ca17fc3668a0d0cae041e5da8775033102f6320879f0a3e19143bd8297007201a403285ff010f1b3432b819902ce04ba01cc03902a21e7a01cc14b007209cc08384a9031e0a5c14d828505221dec3b387730ede0c4414e830f0446092c46f89910d2e021c05e84eb07d105460a58039031e00bc0c1876f02a21dcc321877b052a1d9c14780ed03131e0c210878682a309f40a84183829600e414481518c861dea0a5c0390952063c3d18b370f3e1dfc01785fb02a61dbc13b860b0ee608ac3bb4039831e052c3cf877f005e00e40a88152830326ac3b94153886610fc3c181b70ecd05463218433087e1e0c14787668073063c0a5879f005e1dfc298879b006600d40238049009600c408384250a021dbc04c866b0cda19d435e81510f46063c219843f084e1e0c3b387870c8603b43bd80390e8a1dda0a8c06900d62ef20a5c1510d9a195c0a54151806600d40238049009600c40838bc70849052e0838501031e01a403280990332059c47c829f02461e1c216877e824712a41d784ff082e089c20d41078a5a2ce205ec4a909fe34041364087895213b40c08183010e00041e5855e8153095462140a5811e102a02bc0111bd500a665c81888047081c3244011804600a4582801102de14d43e48349059500465ce8b050052077c459802306920054280853b1172226c42f857100ae0044204835b0432)) (q (ReplayFast.packedGroup 6 0xc4406486248077190c28080f30c72190c2518581165a13441cd8399128603ac16e8b3103ae293a01cc23f0bfd00ce2358a4f08c606f40904015896204d2003c033059a00cc31e81df01d2186444480150fb2019c41e820b0072018c3dd8007065a1cc45d387f505d60c9c11282e305c2231c34b825102b61fb2003c0630f760ccc0748889002a1f6441e803b00ce220c2b88695141a28d44dc85a30d2623cc5ed87f50d221b5c30c803903be001c24d861c80c700ec00a87d9107a03a44448067110615c403186bd0416269c428406381ee186401c80e91112019c4418571007600543ec88f317b612e43fa8145044a0aec46440478962018a003c225155a0bac25c8145049609440da8097011e0bcc00388c68077019c00a80db01d22222019c011002a1f6403388830bfa06744318bd50c8600cc41e803b110a270c407808d0c82150c5b8403b95c600ec32081df0c8600540338243016e293c30f8623037e3114023822102c2019205bc5fd0066019c00a80db101e1f64441870515c600ec32187f5107a02dc0a48277041606cc17582f10c4a15a425c86a30d561a9449d88e50cb21aec2d781ef002d005642880e310a2034400884270c0a21cc00a888c81a3068c3dd876d0a7a222403388830a02214406884590c6a22342b880ff13521af4353840881ff068c3dd876d0a7a019c31a80d110a205bc22c85a303be2e0c204840b05be0d643c98aa881a30344074c6410c76052c44640d1833a218c068888d002a2e12068c0d1110a05bc04640d19112019c441857101a21fd40ce88630c0a004431e883d18921b6c36e88f3141a28cc1c788511112019c44185030ae2186452489a9087e221c2d187bb08122a5c05484cd07b2157c25884af026903564ed847481a3067443182b910a22e1400a8603111a1814008863d087e1eec14788cb012a32640d583df08ea0404129406780ce03da03ec38701a9019e033883d0c8618f4008864700fa2e140ef801b018f128c29680e916660e6412080ff081901f6033883d10a2069403e406790a2019c3fa80e300da01f2033c0f7011a077c06380110c6a00e444682f5046e18ec44483650f2a1f641058289043614042968601110a1df4428802f101e08d40b685a305060c9c06880670c65034669a80d10106028c4a68cac819f37d406740c78c4e2f54063803b15c5031e2fe80330fea2e1418687d9018e214414586c30cb22bcc01b8d49020a22140b5880f145a1294084410589422e1418680c70fb21fd42fe803310a20a2c2fd86c30cb22bcc01b8a2d045a087a063c5fd0066077c2d488850a5a031a07bc85101c710cc43140d5875635ca05cc0b9043d030e16b82de80db0aec03640bd97fe125a055c095149e188c03540a9808606ba04ccca108d6102a043c14d1c5101d6111821c80d70adc69140698c3e2e5446f40658c4a07a4527405186aa014202ec24909ad013608c84028057016c06f802b0016017402682250e1e046c22b838b0bf5013602e802b0016037c032861908c6077c5a88451048e0f0c53c80e3009a332c2c8862480cb017402fc0131a95017601581d1079e12bc5a88cb9037e17040f38bfe8057037c02e845108c60d9c009821f17c60cf432580df00ba114423183670026087c5f1802b022e004443a8081011218146c8405d8056087c08d81190722017c5a8402b843e0174102811b0722037c015405f81be0b8c5f183c705f60354022404d8016016c65c81cb16a2103c5ff83c3199603f466783248097038422a404986a619fa00dc611006d005e00b801b0451011e3c083d9024100e601c81048043049c05680cc803f02ac20d401d8622000c598830e80371cec00d843d0eb5006e39d8b81008e1d2c010874f003e006c00e804b0c82190c3ab87370e76146402480ed02de1cbc393827d13761a3c12d404b8ebe012c3ab863b0099012e3af804b0e6e18f4026c6050ec5012e3af85dd06ca1934009804a808f011c010874f01da0122023c04d0ebe011c3a386350c1e1d8a026c047009718243a34047808e00843a7852d0942012c15c82db0bf5012e010874f0a5a12841a8875f00261d8c30580370bf6087c118805f0151011e0108b790e9d0086010875b087a1cea010c0470e86007c00d804b0e9601343b1806500421d5c302850312c21d7c35a86430ce21cdc0cb8727002a2e22010c065009a012c3a586410c8e1cdc3b1801f0036008403484e10d6a19c434281970f121c9c09d872e80cb019439540698a0e1cea032c04d0ec618143af803b0c221cca031c8f1038e0762025c04b0ec6013600986350e8e18243af404b809a018c395804b0e4e007c00d80210c82190c3ab87370b52143c14484e3123226ea031c0490096011c3a1873b005e07dc219873e80bf0c34026c6050ebd012e29d876d00932e1c3914047884e1cea01cca530c2e223201ac05b00ba0b440ba403391121904445403180f6348200bc01716fe1e1a00bcb370f3e005c3b5803105861d9c01987a3002a2e2a019c605017900c60188b370f3e005c3b58033002a1e8c1698627017900ce019878280632cdc3cf807500622cdc321879e806710cc3bf40318c0a1e8a00cc17f081e0e6c1cc8be70099005e59c805f0f4600e400b80310032183c3c540318efe017c3d1818f0062018c0178643051d00c63b78087031e) (ReplayFast.packedGroup 6 0xc141e380470079012e01580131af20bf466783c7124600f6048804a802b00ac0098d79043e00f4078804100ca020407e8079137a0b3c1a6801480cb00340098d790056010445a80a701660502020c92305f60f342f9403d801a21241ee8801116a0bac01580131af2087c020881b007a019402380a5007e04042b481b10b42078444c817900ee0514098867b0a0a04bc4514077802635e417d84b11b16240a032c00d00ca22d40098d79043e0204051830b0d021a4c1b580c10f8e35ec5aa4065801a22d40098d79043e243411d86730cea2394348825719c20da41b581670146064408e80bf0fca1f1c06680cb03520194040403d801a200445a82eb010603f403c890d137a0b3c2b084a909460704451402b802635e410f80bb079a155c2ad854d05d235f412f8077000200ac05e8605083200f205ec01300ad02ee22b800d002635e410f807705d207143d788c1195102e60098d79079e251c22a8091000b00146304091801a22d465c8d96800b0fdc25781bf0b82079c1728bff04060012026c2ff10b100de0098006803700fc04882ec801f105c026841a801b003401b85fd003602c4305800e8037003400d404f8026185c00340118266073a006c00d03bd003e31a800e801b004400680070172004405d401f837e0b8417285f9043e17044758387003d0046008804f0c6a001c05cc609001d013e05c80118026004443a804f0c0a003a032c4b100c902ee31a800d0173001c3078010816f00dc41840b583ba0062058c011116d01ee03d840a8153189467a8cca8033103c00c839b099e2e62052c4b108fd0266150822317ce03e41434093894a067a042c4a902f606ec0be82a5188e346405a8d011a1501ee049808880ef080c08d83f7000101b619d80e680cf238c0524007800e2d0c44540658462050a027c463009e087c07a4059853e04a2027c463009e18840c540558736058a029c6ff00a9005600a8562809324b412e402599da01ea00bc3b103d6107a007c85d001e019200ac3cd0001003e6c880170eda009400781df155a17ec23b8014801f003c5ea4025801e2f5400b876d0a7a21740b780250a02003c4518b650bf2226413a88b11172077c1a2804909ba0e9c20b8d6b0e9239842b48611135220cc35e80b911e60862024c8b10a021abc35886a50d7a086430889a9106615a40c6809c802f005c02480590456014a02cc00f1acd014e00b82af16ca2c0c46880af15f60fcc136811b00a5012600786ad1985005e3f280251132003c45c881b002e228c0b680490c8e22c44b086af17aa1ab41a988008093005c05d88490fca206c451816d001e22e4012889910021e24085885c802f02ec0078017175620cc024853110ba2dac1608bd4802f206c05d88010fca09dc02485311162009444c8453001e22e438c8849008235741058d7f095206cc04e82f100b219ac34886bb0dca06540b38169024621fc241801680b3140401288ef1131012640d8603057620040128273001e069402087e511320164451804911fd016630182bb001e22e40d2805911622eac419860f111a32346ad81df025e15f4622818480b3003c6f4402596ca364402c806d00ce003c5ea80ed045a191c29b84a1130202c401783450206112401282ab02b901b603387e500b214dc42e800f1172228c28a8d9112fa180c3238801055e212440d86550c1e22ac44684a30af2272c0428c8d068a034c000406780b221744d88d8e80b32174032885d00b2019c0d28d8e80cf019c25284a71a5e2a7413c406780ce003c6ba4067801e352c2fd821f073214b406381b103190166007864c808707e409c400f8c7621746c7807710ba01940ef806716ca003c021822f095e12c4044404380860d6406183148087004c54b840900860f64266855f1cc2172c03d89bf0001003e5b2806706ca004c02c80cf00da128c00788010bf6242c10f823107322ccc05488f680cf22c41b2885d041a2dcc0b780670fca00bc44c8987051e20042298115115612a42e28359013228d42b480e50812004c1ec80d4813322c408a88ab09520a2435e866d0cee06543a2816710662dac6858dce80cf21740338b6a80ef18f4424406780ce14b42508059005e069c31e8103075e035c6c8406790ba2dcc0368d8e80cb10cc437405990ba14ec3b68d8e80770f7c1eb844c803b190c01d80590c3e2914692801c80b300ec18886430c4a293c02c81d7148a018615980dc80b300ec1888625149e18e432280590bf20a7c2b085650c2a0e0c1f88001041e0914206405980760c443218d8c804f0c4431c86430c8a089402780271a8a293c0df866100ee0dd40d08976804f08942c088df0b0e2b6404b802706ea30b434b8a62809f118c00180d917ca013c130403b8c8619145228d61004318e4321806900ce00ec527846b08c6188c02c80211c3901660df85c105ba2c6c1e580bd082d00ee03486390c8618942058d4505d60dcc1bd80830076008459d8bab00c1008603380210c4a10242058943072a0f5c0448a030ac9008615e806700ca18e4527846b0066188c10a8021080e022404680590002125c6be8e6108762c6c062841c80b301641a186f0811b0eac52d4021857a1034010808d07022344378408d9af60b740dc80010f321062033c4a3095e12c40448099026901962318c8d1c7e000c1e3894280c7))) (q (q (ReplayFast.packedGroup 6 0x87c0368c0a800f0ebc0074001800200f435f80018016002400386370002006c2c084a30022004c2fd80190012006c2518007002a17ec000800b0c6e004400985810de2008c00b846b006608246bd8e74802f00540058001000e002431b801b0022008c37884a30bf6004c2c08b310816293404480e904121bac7114013894616042e280170ac207fc038813f0de2008c03f840b006206e45274011894616040098029013a0e6404c808d009201cc00883e516620f146654013894603842e28017121202940ff80128037002c03e8007801602c406c801b001602c430780068037002c02840199a320e6404c80d50091005e25185c50ac2039400d8bb90a5e1dc4396804301263464108400b802e002c01b8617182d005e00480010016017c04d801f002e171400c401789460bdc5278016803f002c01b843d0c26215a00cc63700be005c00880490435005e25185810c4a0bac665839b081e020c01c40118946160401b8a4f08d606fc01f88c503b60e64069400b80162c0430880a280172c0430780090102162c06480a88013002c0088009009e02da008c00b006e185c60b8009802a002c01b80230012184c053400990ea01a403d8a4f08da11ac31181bf003e00240af808d0269001e06480810af618940038cca8017015c307800b0192102c2048ba301ad002e02b860f00ae005406480e7018a030400580c9038a0204008857b017a3332005c60d014d001e05e8007019a032c1034009974632842b2400180022f9c235801880030064527846b02fe00242c48001004600ac00a40018032293c004817f08d611b40408023012a01ac017801511960e7c00080ad185100062578207159a0fa41e581b90001002600c817f08d6293c00b8009005a18dc011809500ea01ac020801511960e3c1cf800b013e1b1c352843d009900b600c80c9002e183c58040199932008a00bc01901b6005c04080231932293c235861f00ee016c015c8cb17460e7c1c08ae101f5006e07285c50075006631b80b10046326430780c8802f05fc00c80b50176025c4a78b990c4a0e6c02e40098012008a008c20719790026004846b19310026004802b044609cc5f38075049a092c04b804502aa014a004c02b0122002401a804b052a0154050400980220284692802b0012004405080f1149e18dc1118273005a01bc00b80eb008e025c617806680230244139818f052a00bc025809500362fda004c0910056088c139807900ca00242fd8011014202e409e8295015e012a008c0c90056088c1398d25005a00441838be70116103c0438ba3072a02cc068826d02ee0302045c2230492035c07680c7011d004601582230bf609cc1268d1501c500260158091044609cc0758097012a012c0168295014203c452780ef060e022c551824b0006038c5ef8011001103c618b8c3481df024401580eb012a012c14a80a1012e088c13980ef049630d40a6806780ce0112077c091005603ac04a804b052a02841398be7049203bc20440ed82e603b414940ef84460e54033826f02e603b613681ad022e07d41af40eb844609cc6ea824d03c604da03cc413002900ae0158d2500f101ae18b806a80f301e40e180908073134426b8501028a00e2026c85510a6013465f40e9808a293c20580fd0c49039e5d280d081c70a7c66a808e819f17e425884af0559033606680e3159e033a071c0bf095e157a070c1c50b9a158206fc02111810376066800681ab135c5168157149e1894124840e802f005c06a40db804a02c403ec07d0c2600da06cc611016d0266252839909a1016e213806480ab05640bf8e6319ea2f9a01ac0550131004602d80110069030606280c10001035e0688dad000d014605880258c1a01f200bc0510b9e009400b40d5804a2f343198a9b0472000202fc7ef087a017a03cc17100f209f4050403f807e1c42004c4430011034e22183d0800f115400340d1889a001a067c0e1000d033606c80068197037c00340c988c6001a063c3c3000d0316244800681870f3400340c1890a001a05fc3cf000d02f61e38006801712ac00583af04c900660bf8018806b03bc01a40bb860e053a046c4af011902e625081fa814f25cc03e40a3982e02da04dcb49051a026a006c00d0f21028600687e2812300344234081801a193a03ec00d115101e6006881880ef003442d4065801a21f202fc00d0ffd012e00687c4809300342a34047801a14fa020c00d0a9100f600681ec8077012427b402b801a337440c80a1108d00a60068b34804700345224015801a3582002c00500be0c82009ccfd1a5100160068005000e18245ae88b4800b004c6bc800501be005410f80e1038e12c4011856714b2029432e83cd00da17cc1b04023801a004c6bc800501be008a00ac00d002635e400280df002a008c6304015801a0f3c25780131af2001406f80d9008a00542268c0300760f8c29c88bd071a081c1d7807c802b004c6bc800501b20114223818b07c202f43028b6d081221ba002c0131af200541e780b908aa18140588029128e0f3c0024015801a004c6bc821f002a072417182e7024a06fc1308cb9005600044a988bc8057046c08b845714ea020200ac0150c0a02f200ac00d0056004c6bc821f116a012c424801505320a3414087c71002206c0208065058d0056009804b005635e400a83031896) (ReplayFast.packedGroup 3 0x5400086450012036c0078001002200746928001010a001a007c0010c7200240588025001e0046004803c801f000401080228013000431c8008801718e4000400780020c441588347092a17ec003805880132c04004800b04021afa004c00100120c44007802300ea1afa004c009023e008c007800118662302007c011001e367a008c02300161afc00082b30622351c04a8061019e0074008829f15421a5c0208c430b12159419f8bb88023000400e80ab00c5002e0078d9f001e10a40058022801f0754000860f0006084a005c0df0001002601188c10002008435f40038192000418086250006037405f80c30aaa)) (q (ReplayFast.packedGroup 1 0x1c32280090162009c06c40078016004a001c0010c72004400780070162004c001800c8027003c02840038c1e000a008c03d001f00043228008800f) (ReplayFast.packedGroup 0 0xa000c008800b0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h44 h48 h58 h59 h61 h100 h105 h112 h122 h123 h125 h128
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u65 Z25 65),Z4061,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1155 71),(R (R Z2059 u100 100) u112 112),(R u128 Z3096 128)⟩,⟨⟨(R Z417 u105 105),Z4131,(R Z417 u105 105),(R Z417 u105 105)⟩,Z1382,(R u48 Z2392 48),Z3575⟩,⟨(R u70 Z679 70),Z1511,Z2647,Z3918⟩,⟨Z939,(R u65 Z1670 65),Z2784,(R Z3992 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4078 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1214,(R u48 (R u44 Z2224 44) 48),(R u128 Z3199 128)⟩,⟨⟨Z473,Z4155,Z473,Z473⟩,Z1404,(R u121 Z2516 121),Z3764⟩,⟨(R u48 Z755 48),Z1531,Z2663,Z3942⟩,⟨Z981,(R Z1743 u100 100),Z2805,Z4010⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4096,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1297,(R u48 (R u44 Z2242 44) 48),(R u128 Z3301 128)⟩,⟨(R u44 Z540 44),Z1420,Z2571,Z3830⟩,⟨(R u65 Z837 65),Z1565,Z2695,Z3958⟩,⟨Z1041,Z1880,Z2840,Z4027⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4113,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1353,Z2360,Z3382⟩,⟨Z625,(R Z1476 u125 125),(R (R Z2618 u49 49) u59 59),Z3880⟩,⟨Z895,Z1585,(R Z2748 u125 125),Z3976⟩,⟨(R u70 Z1099 70),(R u70 Z1950 70),(R Z2880 u64 64),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4065 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1172,(R (R (R Z2164 u105 105) u108 108) u122 122),(R u61 (R u57 Z3111 57) 61)⟩,⟨⟨Z451,Z4136,Z451,Z451⟩,Z1386,Z2421,Z3599⟩,⟨(R u71 Z714 71),Z1516,Z2651,Z3925⟩,⟨Z948,(R u65 Z1682 65),Z2788,Z3996⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4083,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u121 Z1252 121),(R u48 (R u44 Z2229 44) 48),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z504,Z4159,Z504,Z504⟩,Z1408,(R u121 Z2525 121),Z3780⟩,⟨Z777,Z1535,Z2667,Z3946⟩,⟨Z991,Z1754,Z2811,Z4014⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4100,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1312,Z2311,(R u128 (R Z3311 u112 112) 128)⟩,⟨Z574,Z1427,Z2579,Z3860⟩,⟨Z860,Z1570,(R Z2699 u100 100),Z3962⟩,⟨(R Z1051 u69 69),Z1889,Z2845,Z4031⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4118,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1370 u123 123),Z2365,Z3508⟩,⟨Z633,(R Z1480 u125 125),Z2624,Z3884⟩,⟨Z903,(R Z1609 u64 64),Z2753,Z3980⟩,⟨Z1105,(R u7 Z1977 7),(R Z2885 u64 64),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4070,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1194,(R (R Z2169 u108 108) u122 122),(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨Z459,Z4147,Z459,Z459⟩,Z1390,Z2427,Z3615⟩,⟨(R u71 Z723 71),Z1520,Z2655,Z3929⟩,⟨Z958,Z1705,Z2794,Z4002⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4087,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u121 Z1260 121),(R u44 Z2233 44),Z3257⟩,⟨⟨Z513,Z4163,Z513,Z513⟩,Z1412,(R u121 Z2532 121),Z3787⟩,⟨(R u65 Z821 65),Z1541,Z2678,Z3950⟩,⟨Z1001,Z1789,Z2817,Z4018⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z4104 u100 100),(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1320 u122 122),(R (R Z2325 u105 105) u125 125),(R u128 (R Z3316 u112 112) 128)⟩,⟨(R Z578 u108 108),Z1457,(R Z2588 u122 122),Z3864⟩,⟨Z878,Z1575,Z2732,Z3968⟩,⟨Z1057,(R Z1900 u69 69),Z2850,Z4035⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4122,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1374 u123 123),(R Z2377 u112 112),Z3515⟩,⟨(R u70 Z664 70),Z1492,Z2632,Z3906⟩,⟨Z925,Z1616,Z2764,Z3984⟩,⟨(R u71 Z1139 71),(R u71 Z2000 71),(R u128 Z2896 128),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4074,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1204,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3158⟩,⟨⟨Z468,Z4151,Z468,Z468⟩,Z1394,(R Z2433 u112 112),Z3620⟩,⟨(R u71 Z730 71),Z1526,Z2659,Z3935⟩,⟨Z976,Z1727,Z2801,Z4006⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4091,(R u70 Z271 70),(R u70 Z271 70)⟩,(R (R Z1291 u25 25) u58 58),(R u44 Z2237 44),(R u128 Z3294 128)⟩,⟨⟨Z522,Z4167,Z522,Z522⟩,Z1416,(R (R Z2563 u49 49) u58 58),Z3826⟩,⟨(R u65 Z830 65),Z1561,Z2686,Z3954⟩,⟨Z1034,(R Z1797 u100 100),Z2836,Z4022⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z4109 u100 100),(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R Z1345 u25 25) u59 59),Z2329,Z3339⟩,⟨Z616,Z1465,(R Z2593 u122 122),Z3875⟩,⟨Z886,Z1581,Z2739,Z3972⟩,⟨(R u70 Z1091 70),(R u70 Z1940 70),Z2856,Z4039⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4127,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1378,Z2382,Z3568⟩,⟨(R u70 Z673 70),Z1506,(R Z2642 u123 123),Z3911⟩,⟨Z931,(R u128 Z1623 128),Z2780,Z3988⟩,⟨(R u71 Z1148 71),Z2005,(R u121 Z2943 121),Z4057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4062,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1156 71),(R (R Z2062 u100 100) u112 112),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z421,Z4133,Z421,Z421⟩,Z1383,Z2399,Z3577⟩,⟨Z682,Z1512,Z2648,Z3920⟩,⟨Z942,(R u65 Z1673 65),Z2785,Z3993⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4079,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u121 Z1246 121),(R u44 Z2225 44),(R u128 Z3200 128)⟩,⟨⟨Z474,Z4156,Z474,Z474⟩,Z1405,(R u121 Z2519 121),Z3775⟩,⟨(R u48 Z758 48),Z1532,Z2664,Z3943⟩,⟨Z987,Z1744,Z2806,Z4011⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4097,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1298,Z2276,(R u128 Z3303 128)⟩,⟨Z548,Z1421,Z2573,Z3832⟩,⟨Z840,Z1566,(R Z2696 u100 100),Z3959⟩,⟨Z1043,Z1883,Z2841,Z4028⟩⟩,⟨⟨⟨Z315,Z4114,Z315,Z315⟩,Z1360,Z2361,Z3384⟩,⟨(R Z627 u69 69),(R Z1477 u125 125),(R Z2619 u59 59),Z3881⟩,⟨Z896,Z1586,(R Z2750 u125 125),Z3977⟩,⟨(R u70 Z1100 70),(R u70 Z1951 70),(R Z2881 u64 64),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4066,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1181,(R (R (R Z2166 u105 105) u108 108) u122 122),(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨Z453,Z4137,Z453,Z453⟩,Z1387,Z2422,Z3602⟩,⟨(R u71 Z717 71),Z1517,Z2652,Z3926⟩,⟨Z949,(R u65 Z1685 65),Z2790,Z3997⟩⟩,⟨⟨⟨Z161,Z4084,Z161,Z161⟩,(R u121 Z1255 121),(R u48 (R u44 Z2230 44) 48),(R u128 Z3245 128)⟩,⟨⟨Z506,Z4160,Z506,Z506⟩,Z1409,(R u121 Z2528 121),Z3783⟩,⟨(R Z787 u112 112),Z1538,Z2674,Z3947⟩,⟨Z993,Z1783,Z2812,Z4015⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4101,(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1317 u122 122),Z2317,(R u128 (R Z3313 u112 112) 128)⟩,⟨(R Z575 u108 108),Z1428,Z2580,Z3861⟩,⟨Z872,Z1571,Z2700,Z3965⟩,⟨(R Z1053 u69 69),Z1890,Z2846,Z4032⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4119,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1371 u123 123),Z2372,Z3509⟩,⟨(R u6 Z647 6),Z1481,Z2626,Z3900⟩,⟨Z905,(R Z1610 u64 64),Z2754,Z3981⟩,⟨(R u7 Z1120 7),(R u71 Z1993 71),(R u128 Z2887 128),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4071,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1196,Z2170,(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨Z460,Z4148,Z460,Z460⟩,Z1391,(R Z2429 u112 112),Z3616⟩,⟨(R u71 Z726 71),Z1522,Z2656,Z3930⟩,⟨Z972,Z1707,Z2796,Z4003⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4088,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u121 Z1261 121),(R u48 (R u44 Z2234 44) 48),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z516,Z4164,Z516,Z516⟩,Z1413,Z2537,Z3789⟩,⟨(R u65 Z824 65),Z1547,Z2680,Z3951⟩,⟨Z1002,(R Z1794 u100 100),Z2833,Z4019⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z4106 u100 100),(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1321 u122 122),(R Z2326 u125 125),Z3320⟩,⟨(R Z579 u108 108),Z1459,(R Z2589 u122 122),Z3866⟩,⟨Z880,Z1576,Z2733,Z3969⟩,⟨(R u6 Z1071 6),(R Z1901 u69 69),Z2853,(R Z4036 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4123,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1375,(R Z2378 u112 112),Z3563⟩,⟨(R u70 Z667 70),Z1493,Z2636,Z3907⟩,⟨Z926,(R u128 Z1617 128),Z2765,Z3985⟩,⟨(R u71 Z1142 71),(R u71 Z2002 71),(R u128 Z2902 128),Z4053⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4075,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1207,(R (R (R Z2220 u105 105) u108 108) u123 123),(R u61 Z3167 61)⟩,⟨⟨Z469,Z4152,Z469,Z469⟩,Z1395,(R u48 (R u44 Z2446 44) 48),Z3761⟩,⟨(R u71 Z732 71),Z1528,Z2660,Z3936⟩,⟨Z977,Z1736,Z2802,Z4007⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4092,(R u70 Z272 70),(R u70 Z272 70)⟩,(R (R Z1292 u25 25) u58 58),(R u44 Z2239 44),(R u128 Z3295 128)⟩,⟨Z526,Z1417,(R (R Z2565 u49 49) u58 58),Z3827⟩,⟨(R u65 Z832 65),Z1562,Z2688,(R Z3955 u100 100)⟩,⟨Z1035,(R u44 Z1801 44),Z2837,Z4023⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z4110 u100 100),(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1346 u25 25) u59 59),(R u48 Z2330 48),Z3372⟩,⟨Z618,Z1466,Z2594,Z3876⟩,⟨Z889,Z1582,Z2742,Z3973⟩,⟨(R u70 Z1093 70),(R u70 Z1941 70),Z2857,Z4041⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4128,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1379,(R u48 Z2385 48),Z3570⟩,⟨(R u70 Z674 70),Z1508,(R Z2644 u123 123),Z3912⟩,⟨Z933,(R u128 Z1626 128),Z2781,Z3989⟩,⟨(R u71 Z1150 71),(R u48 Z2019 48),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4063,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1158,(R (R Z2063 u100 100) u112 112),(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨Z437,Z4134,Z437,Z437⟩,Z1384,Z2419,Z3579⟩,⟨(R u7 Z694 7),Z1513,Z2649,Z3921⟩,⟨Z945,(R u65 Z1676 65),Z2786,Z3994⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4080,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u121 Z1249 121),(R u44 Z2226 44),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z484,Z4157,Z484,Z484⟩,Z1406,(R u121 Z2522 121),Z3776⟩,⟨Z768,Z1533,Z2665,Z3944⟩,⟨Z989,(R Z1745 u100 100),Z2807,Z4012⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4098,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1303,Z2304,(R u128 Z3305 128)⟩,⟨Z554,Z1422,Z2574,Z3858⟩,⟨Z845,Z1567,(R Z2697 u100 100),Z3960⟩,⟨Z1045,Z1884,Z2843,Z4029⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4116,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1362,Z2362,Z3386⟩,⟨(R Z628 u69 69),(R Z1478 u125 125),Z2621,Z3882⟩,⟨Z897,Z1587,(R Z2751 u125 125),Z3978⟩,⟨(R u70 Z1102 70),Z1952,Z2882,Z4046⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4067,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1190,(R (R (R Z2167 u105 105) u108 108) u122 122),(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨Z454,Z4138,Z454,Z454⟩,Z1388,Z2424,Z3610⟩,⟨(R u71 Z720 71),Z1518,Z2653,Z3927⟩,⟨Z950,(R Z1687 u105 105),Z2791,Z3998⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4085,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u121 Z1257 121),(R u44 Z2231 44),(R u128 Z3246 128)⟩,⟨⟨Z507,Z4161,Z507,Z507⟩,Z1410,(R u121 Z2529 121),Z3784⟩,⟨(R Z789 u112 112),Z1539,Z2675,Z3948⟩,⟨Z998,Z1784,Z2813,Z4016⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4102 u100 100),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1318 u122 122),(R (R Z2323 u105 105) u125 125),(R u128 (R Z3314 u112 112) 128)⟩,⟨(R Z576 u108 108),Z1455,Z2583,Z3862⟩,⟨Z873,Z1572,Z2729,Z3966⟩,⟨(R Z1054 u69 69),Z1892,Z2847,Z4033⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4120,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1372 u123 123),Z2374,Z3510⟩,⟨(R u6 Z650 6),Z1482,Z2627,Z3902⟩,⟨Z907,(R Z1612 u64 64),Z2755,Z3982⟩,⟨(R u7 Z1129 7),(R u71 Z1997 71),(R u128 Z2890 128),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4072,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1200,Z2214,(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨Z463,Z4149,Z463,Z463⟩,Z1392,(R Z2431 u112 112),Z3617⟩,⟨(R u71 Z727 71),Z1523,Z2657,Z3932⟩,⟨Z973,Z1724,Z2797,Z4004⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4089,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1263,(R u48 (R u44 Z2235 44) 48),(R u128 Z3291 128)⟩,⟨⟨Z519,Z4165,Z519,Z519⟩,Z1414,Z2541,Z3792⟩,⟨(R u65 Z826 65),Z1558,Z2682,Z3952⟩,⟨Z1003,(R Z1795 u100 100),Z2834,(R Z4020 u100 100)⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z4107 u100 100),(R u71 Z308 71),(R u71 Z308 71)⟩,Z1322,(R (R Z2327 u105 105) u125 125),Z3333⟩,⟨Z610,Z1460,(R Z2591 u122 122),Z3868⟩,⟨Z882,Z1578,Z2736,Z3970⟩,⟨(R u70 Z1086 70),(R Z1902 u69 69),Z2854,Z4037⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4125,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1376,(R Z2379 u112 112),Z3564⟩,⟨(R u70 Z668 70),Z1494,Z2639,Z3908⟩,⟨Z928,(R u128 Z1620 128),Z2766,Z3986⟩,⟨(R u71 Z1144 71),(R u71 Z2003 71),(R u128 Z2903 128),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4076,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1210,(R (R Z2221 u108 108) u123 123),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z471,Z4153,Z471,Z471⟩,Z1402,(R u48 (R u44 Z2453 44) 48),Z3762⟩,⟨Z739,Z1529,Z2661,Z3938⟩,⟨Z978,(R Z1741 u100 100),Z2803,Z4008⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4093,(R u70 Z273 70),(R u70 Z273 70)⟩,(R (R Z1293 u25 25) u58 58),(R u48 (R u44 Z2240 44) 48),(R u128 Z3297 128)⟩,⟨Z527,Z1418,Z2568,Z3828⟩,⟨(R u65 Z834 65),Z1563,Z2691,(R Z3956 u100 100)⟩,⟨Z1037,Z1803,Z2838,Z4025⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z4111 u100 100),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1350,(R u48 Z2332 48),Z3373⟩,⟨Z619,Z1468,(R (R Z2615 u49 49) u59 59),Z3877⟩,⟨Z892,Z1583,Z2745,Z3974⟩,⟨(R u70 Z1095 70),(R u70 Z1946 70),Z2859,Z4042⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4129,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1380,(R u48 Z2386 48),Z3572⟩,⟨(R u70 Z676 70),Z1509,(R Z2645 u123 123),Z3914⟩,⟨Z935,(R u128 Z1629 128),Z2782,Z3990⟩,⟨(R u71 Z1152 71),(R u48 Z2025 48),Z3052,Z4059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4064,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1163,Z2161,(R u61 (R u57 Z3110 57) 61)⟩,⟨⟨Z450,Z4135,Z450,Z450⟩,Z1385,Z2420,Z3598⟩,⟨(R u7 Z703 7),Z1514,Z2650,Z3922⟩,⟨Z947,(R u65 Z1679 65),Z2787,Z3995⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4081,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u121 Z1251 121),(R u48 (R u44 Z2228 44) 48),Z3211⟩,⟨⟨Z503,Z4158,Z503,Z503⟩,Z1407,(R u121 Z2523 121),Z3778⟩,⟨Z771,Z1534,Z2666,Z3945⟩,⟨Z990,Z1746,Z2808,Z4013⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4099,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1307,Z2306,(R u128 Z3308 128)⟩,⟨Z556,Z1423,Z2577,Z3859⟩,⟨Z858,Z1569,(R Z2698 u100 100),Z3961⟩,⟨Z1048,Z1886,Z2844,Z4030⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4117,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1365,Z2363,Z3434⟩,⟨(R Z632 u69 69),(R Z1479 u125 125),Z2623,Z3883⟩,⟨Z898,Z1589,(R Z2752 u125 125),Z3979⟩,⟨(R u70 Z1103 70),Z1958,(R Z2884 u64 64),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4068,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1191,(R (R Z2168 u105 105) u122 122),(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨Z457,Z4139,Z457,Z457⟩,Z1389,Z2425,Z3614⟩,⟨(R u71 Z721 71),Z1519,Z2654,Z3928⟩,⟨Z951,Z1693,Z2792,Z4001⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4086,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u121 Z1258 121),(R u44 Z2232 44),(R u128 Z3247 128)⟩,⟨⟨Z510,Z4162,Z510,Z510⟩,Z1411,(R u121 Z2531 121),Z3786⟩,⟨(R Z790 u112 112),Z1540,Z2677,Z3949⟩,⟨Z1000,Z1786,Z2814,Z4017⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z4103 u100 100),(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1319 u122 122),(R Z2324 u105 105),(R u128 (R Z3315 u112 112) 128)⟩,⟨(R Z577 u108 108),Z1456,Z2586,Z3863⟩,⟨Z875,Z1573,Z2730,Z3967⟩,⟨(R Z1056 u69 69),Z1895,Z2849,Z4034⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4121,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1373 u123 123),(R Z2376 u112 112),Z3512⟩,⟨(R u70 Z661 70),Z1485,Z2630,Z3904⟩,⟨Z916,(R Z1613 u64 64),Z2758,Z3983⟩,⟨(R u7 Z1130 7),(R u71 Z1999 71),Z2892,(R Z4051 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4073,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1202,(R (R (R Z2217 u105 105) u108 108) u123 123),(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨Z466,Z4150,Z466,Z466⟩,Z1393,(R Z2432 u112 112),Z3619⟩,⟨(R u71 Z729 71),Z1525,Z2658,Z3934⟩,⟨Z975,Z1725,Z2800,Z4005⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z4090 u100 100),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1269,(R u48 (R u44 Z2236 44) 48),(R u128 Z3292 128)⟩,⟨⟨Z521,Z4166,Z521,Z521⟩,Z1415,(R (R Z2562 u49 49) u58 58),Z3823⟩,⟨(R u65 Z828 65),Z1560,Z2684,Z3953⟩,⟨Z1032,(R Z1796 u100 100),Z2835,Z4021⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z4108 u100 100),(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R Z1344 u25 25) u59 59),(R (R Z2328 u105 105) u125 125),Z3335⟩,⟨Z613,Z1462,(R Z2592 u122 122),Z3874⟩,⟨Z884,Z1579,Z2738,Z3971⟩,⟨(R u70 Z1089 70),(R u70 Z1938 70),Z2855,Z4038⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4126,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1377,(R Z2381 u112 112),Z3566⟩,⟨(R u70 Z670 70),Z1505,(R Z2641 u123 123),Z3910⟩,⟨Z929,(R u128 Z1622 128),Z2770,Z3987⟩,⟨(R u71 Z1146 71),(R u71 Z2004 71),Z2908,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4077,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1213,(R (R Z2222 u105 105) u123 123),(R u128 Z3198 128)⟩,⟨⟨Z472,Z4154,Z472,Z472⟩,Z1403,(R (R u48 Z2459 48) u64 64),Z3763⟩,⟨(R u48 Z749 48),Z1530,Z2662,Z3940⟩,⟨Z979,(R Z1742 u100 100),Z2804,Z4009⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4095,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1295 u58 58),(R u48 (R u44 Z2241 44) 48),(R u128 Z3299 128)⟩,⟨(R u44 Z534 44),Z1419,Z2570,Z3829⟩,⟨(R u65 Z835 65),Z1564,(R Z2694 u100 100),Z3957⟩,⟨Z1039,Z1879,Z2839,Z4026⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z4112 u100 100),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1351,(R u48 Z2341 48),Z3376⟩,⟨Z622,Z1471,(R (R Z2616 u49 49) u59 59),Z3879⟩,⟨Z894,Z1584,(R Z2747 u125 125),Z3975⟩,⟨(R u70 Z1097 70),(R u70 Z1949 70),Z2862,Z4043⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4130,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1381,(R u48 Z2390 48),Z3574⟩,⟨(R u70 Z677 70),Z1510,(R Z2646 u123 123),(R Z3916 u100 100)⟩,⟨Z937,Z1634,Z2783,(R Z3991 u100 100)⟩,⟨(R u71 Z1153 71),(R u48 Z2028 48),(R (R (R Z3074 u58 58) u59 59) u64 64),Z4060⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
