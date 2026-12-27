import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2444370 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 132506789224625) (lf 548869) (lf 548869)) (node (lf 30239724199971) (lf 105563317338136) (lf 30239724199971) (lf 30239724199971)) (lf 96111964126363120197550110) (lf 119311441764553)) (node (node (lf 139273) (lf 9482770506747171700928) (lf 139273) (lf 139273)) (node (lf 837765199746654370) (lf 131953878499386) (lf 837765199746654370) (lf 837765199746654370)) (lf 117111478853827) (lf 436900847076180048)) (node (node (lf 3246879176145877762056) (lf 3277119) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 106114751766697) (lf 17047519358) (lf 106114751766697) (lf 106114751766697)) (lf 1486230763086635074) (lf 136905372803303)) (node (node (lf 4228112407) (lf 16107217008) (lf 4228112407) (lf 4228112407)) (lf 9150418326558640242840) (lf 132505178595533) (lf 9298226494919463764140))) (node (node (node (lf 565253) (lf 2072789) (lf 565253) (lf 565253)) (node (lf 127005875364007) (lf 117659019165736) (lf 127005875364007) (lf 127005875364007)) (lf 140200551833775) (lf 9150562459341049888920)) (node (node (lf 10403094675) (lf 3227913) (lf 10403094675) (lf 10403094675)) (node (lf 12684992683) (lf 116561655005256) (lf 12684992683) (lf 12684992683)) (lf 56630687899719) (lf 9445746396616225063072)) (node (node (lf 7969822190145161576596) (lf 3342673) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12685058213) (lf 5167996997) (lf 9150666052579047833768)) (node (node (lf 53330676293661) (lf 12885426183) (lf 53330676293661) (lf 53330676293661)) (lf 104466222637226) (lf 5839151123) (lf 69826438324271))) (node (node (node (lf 79790579942186610048679940) (lf 17249050861) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104447402149) (lf 1786036) (lf 128104447402149) (lf 128104447402149)) (lf 106115691323553) (lf 12839366271999003951132)) (node (node (lf 6641530511650192507012) (lf 3162391) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449468971) (lf 131955623329876) (lf 7449468971) (lf 7449468971)) (lf 7896134315035445444742) (lf 61029808365607)) (node (node (lf 120409073901723) (lf 3342703) (lf 120409073901723) (lf 120409073901723)) (lf 105015777091735) (lf 14832738501) (lf 130857723322538)) (node (node (lf 8264866511433774596240) (lf 15704580202) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 139101174472891) (lf 423386749323591750) (lf 131407411994799))) (node (node (node (lf 253969) (lf 17114710206) (lf 253969) (lf 253969)) (node (lf 8560118009301034123400) (lf 15302311990) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5033730115) (lf 53332690001999)) (node (node (lf 118207768879251) (lf 3309863) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737416622121) (lf 16107913328) (lf 35737416622121) (lf 35737416622121)) (lf 128107132035271) (lf 130857387475110)) (node (node (lf 12684861595) (lf 12885991488) (lf 12684861595) (lf 12684861595)) (lf 66524279021593) (lf 13893198023) (lf 132507057873069)) (node (node (lf 125905692565667) (lf 14362001425) (lf 125905692565667) (lf 125905692565667)) (lf 35738356244535) (lf 66526963769431) (lf 508967238012370992)))) (node (node (node (node (lf 9518817198302440767492) (lf 9445818464107209818288) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88858040197222780681601030) (lf 123155503644696) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115691405471) (lf 123709622509721)) (node (node (lf 1187977) (lf 9482761497348356702400) (lf 1187977) (lf 1187977)) (node (lf 1417261) (lf 109964048269376) (lf 1417261) (lf 1417261)) (lf 117111747322053) (lf 123709890961617)) (node (node (lf 119307280507029) (lf 3227973) (lf 119307280507029) (lf 119307280507029)) (node (lf 7084346957107568115856) (lf 138553901154406) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 120410282221763) (lf 136904835915945)) (node (node (lf 10805829783) (lf 16912523388) (lf 10805829783) (lf 10805829783)) (lf 34638710399027) (lf 123709085556937) (lf 69826572574827))) (node (node (node (lf 1613957) (lf 1745077) (lf 1613957) (lf 1613957)) (node (lf 8486322024707362447494) (lf 126455112319016) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 9371810785588483047582) (lf 120960977551514)) (node (node (lf 46730922074131) (lf 3260685) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906250925) (lf 126457259802696) (lf 15906250925) (lf 15906250925)) (lf 98531217785703672605851654) (lf 7181459523)) (node (node (lf 1269787) (lf 3244383) (lf 1269787) (lf 1269787)) (lf 34638441930791) (lf 6241787981) (lf 61030211084331)) (node (node (lf 87046201075363972919820304) (lf 14227767303) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 104466155389082) (lf 414379549934632980) (lf 110621361578709332299202606))) (node (node (node (lf 6198790635083801870468) (lf 1153060608667254972) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128105521160359) (lf 15704948842) (lf 128105521160359) (lf 128105521160359)) (lf 106115557105825) (lf 123709890977949)) (node (node (lf 30238247673875) (lf 3195163) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879702699) (lf 14631485526) (lf 11879702699) (lf 11879702699)) (lf 8486466157489704943750) (lf 495453140528414758)) (node (node (lf 981886983952629915) (lf 1105925) (lf 981886983952629915) (lf 981886983952629915)) (lf 104465954168982) (lf 1695823) (lf 1941613)) (node (node (lf 2886000675) (lf 16912449543) (lf 2886000675) (lf 2886000675)) (lf 139100906021021) (lf 119311441649815) (lf 140203773452463))) (node (node (node (lf 647215) (lf 141304358969569) (lf 647215) (lf 647215)) (node (lf 58827831861283) (lf 136351656640566) (lf 58827831861283) (lf 58827831861283)) (lf 5570617411) (lf 69825498701855)) (node (node (lf 100615985488019) (lf 3260715) (lf 100615985488019) (lf 100615985488019)) (node (lf 62125695672361) (lf 15302656096) (lf 62125695672361) (lf 62125695672361)) (lf 128106595147913) (lf 62129454243881)) (node (node (lf 14832378013) (lf 14362001413) (lf 14832378013) (lf 14832378013)) (lf 101717107974297) (lf 1712209) (lf 139104127639757)) (node (node (lf 125906229469349) (lf 15033573472) (lf 125906229469349) (lf 125906229469349)) (lf 35738356211759) (lf 66526426882073) (lf 141303419363561)))) (node (node (node (node (lf 1335443) (lf 811059) (lf 1335443) (lf 1335443)) (node (lf 100616656707747) (lf 138548666662936) (lf 100616656707747) (lf 100616656707747)) (lf 140200686117047) (lf 123709622493337)) (node (node (lf 1204243) (lf 3219847) (lf 1204243) (lf 1204243)) (node (lf 3288703013) (lf 123158187999296) (lf 3288703013) (lf 3288703013)) (lf 8412670170696942895236) (lf 123709890896033)) (node (node (lf 119307280507017) (lf 3293511) (lf 119307280507017) (lf 119307280507017)) (node (lf 3959873587) (lf 138554169589866) (lf 3959873587) (lf 3959873587)) (lf 129206509461699) (lf 132506789388457)) (node (node (lf 12819095703) (lf 10201653272) (lf 12819095703) (lf 12819095703)) (lf 279256166205636650) (lf 8265082710607389065360) (lf 62129856897103))) (node (node (node (lf 319495) (lf 141303956185273) (lf 319495) (lf 319495)) (node (lf 31338833174537) (lf 138549740404776) (lf 31338833174537) (lf 31338833174537)) (lf 292768064666533936) (lf 1810525)) (node (node (lf 10182981046450943836164) (lf 3211535) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 8707709976289488486564) (lf 138551887888456) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 127007083520195) (lf 15638241477)) (node (node (lf 87421711769747) (lf 3342687) (lf 87421711769747) (lf 87421711769747)) (lf 30239992635415) (lf 7315628109) (lf 495455339820105770)) (node (node (lf 106113677910169) (lf 1785991) (lf 106113677910169) (lf 106113677910169)) (lf 68723570860077) (lf 14832804037) (lf 132507192090799))) (node (node (node (lf 368669) (lf 8523726910) (lf 368669) (lf 368669)) (node (lf 128104984289445) (lf 17047126142) (lf 128104984289445) (lf 128104984289445)) (lf 7121298999747529801888) (lf 139103053766861)) (node (node (lf 47832447000599) (lf 3211553) (lf 47832447000599) (lf 47832447000599)) (node (lf 11745452199) (lf 128657222615126) (lf 11745452199) (lf 11745452199)) (lf 3837319128084159971396) (lf 131407277777095)) (node (node (lf 2214830101) (lf 11275378728) (lf 2214830101) (lf 2214830101)) (lf 1515577) (lf 7449747535) (lf 68726792478797)) (node (node (lf 11476967587) (lf 1474577) (lf 11476967587) (lf 11476967587)) (lf 139101174472877) (lf 118761685827734) (lf 9372026984762365821102))) (node (node (node (lf 1695889) (lf 141304224686305) (lf 1695889) (lf 1695889)) (node (lf 129204361732267) (lf 109963645616186) (lf 129204361732267) (lf 129204361732267)) (lf 13624729795) (lf 12913288357932668928030)) (node (node (lf 6715326495144419672198) (lf 3309873) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 91882494582086001678942224) (lf 136354475212896) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 128107668971721) (lf 66528037642313)) (node (node (lf 8117414157133615939732) (lf 15033475168) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 101717107875993) (lf 62127843418185) (lf 132507057823917)) (node (node (lf 8412526040113556504708) (lf 15704342545) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 69823350956063) (lf 66526426865737) (lf 141303419347177)))) (node (node (node (node (lf 1089541) (lf 2040037) (lf 1089541) (lf 1089541)) (node (lf 127005875314855) (lf 102265856147496) (lf 127005875314855) (lf 127005875314855)) (lf 105015911309471) (lf 136904298930329)) (node (node (lf 1812127763) (lf 3293443) (lf 1812127763) (lf 1812127763)) (node (lf 7315234853) (lf 131954281152576) (lf 7315234853) (lf 7315234853)) (lf 47833655337027) (lf 1013430876934635680)) (node (node (lf 119307280490633) (lf 3244363) (lf 119307280490633) (lf 119307280490633)) (node (lf 3959840787) (lf 139654083887216) (lf 3959840787) (lf 3959840787)) (lf 1053955576194228418) (lf 136904835670185)) (node (node (lf 53328528793625) (lf 12214255623) (lf 53328528793625) (lf 53328528793625)) (lf 279255615845777434) (lf 5839167571) (lf 69826438324327))) (node (node (node (lf 1368199) (lf 8389492828) (lf 1368199) (lf 1368199)) (node (lf 3837174995301750308872) (lf 12886376512) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 106115691421873) (lf 68725987057741)) (node (node (lf 99516339626131) (lf 3326223) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228259887) (lf 123159530176596) (lf 4228259887) (lf 4228259887)) (lf 118211393151171) (lf 130307497435301)) (node (node (lf 120407060603027) (lf 3342701) (lf 120407060603027) (lf 120407060603027)) (lf 252231819058266134) (lf 15906480331) (lf 131407546245291)) (node (node (lf 123705863938201) (lf 1867911) (lf 123705863938201) (lf 123705863938201)) (lf 11658630518499585654812) (lf 52232641470535) (lf 140203907735759))) (node (node (node (lf 1417373) (lf 140754603065534) (lf 1417373) (lf 1417373)) (node (lf 6789194545579406164104) (lf 116560447045686) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9445602264933327044768) (lf 139103322218701)) (node (node (lf 84023517438318590189256710) (lf 3227941) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16040452263) (lf 139652339056726) (lf 16040452263) (lf 16040452263)) (lf 114912455614661) (lf 130857454854310)) (node (node (lf 6241361941) (lf 12214902838) (lf 6241361941) (lf 6241361941)) (lf 66524279136297) (lf 7449862223) (lf 13429734148749316948012)) (node (node (lf 95119098552483) (lf 12482723857) (lf 95119098552483) (lf 95119098552483)) (lf 9298023808194401632412) (lf 48934106603593) (lf 62129856946257))) (node (node (node (lf 1433759) (lf 141303956250817) (lf 1433759) (lf 1433759)) (node (lf 102816082649251) (lf 123157785346106) (lf 102816082649251) (lf 102816082649251)) (lf 46734412128323) (lf 53332690051105)) (node (node (lf 18143619768341) (lf 3178813) (lf 18143619768341) (lf 18143619768341)) (node (lf 132503030849709) (lf 15705342058) (lf 132503030849709) (lf 132503030849709)) (lf 8560262138234951729288) (lf 132506789404901)) (node (node (lf 4228128799) (lf 15436128358) (lf 4228128799) (lf 4228128799)) (lf 101716973658265) (lf 101553901283135817486237712) (lf 139104127590573)) (node (node (lf 56627600613411) (lf 92369177608216) (lf 56627600613411) (lf 56627600613411)) (lf 69823216705583) (lf 53332287234073) (lf 141303419347121))))) (node (node (node (node (node (lf 286739) (lf 9445818464107210014928) (lf 286739) (lf 286739)) (node (lf 56628003266595) (lf 109961363914776) (lf 56628003266595) (lf 56628003266595)) (lf 96114251522628260181950494) (lf 119311441764505)) (node (node (lf 270353) (lf 9482770506747171569856) (lf 270353) (lf 270353)) (node (lf 1053937981860438178) (lf 136351925076026) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125907571876035) (lf 436900847076180000)) (node (node (lf 88520954929301) (lf 3350935) (lf 88520954929301) (lf 88520954929301)) (node (lf 132503030833321) (lf 128658296356966) (lf 132503030833321) (lf 132503030833321)) (lf 113813212455107) (lf 132506789404873)) (node (node (lf 6375596055) (lf 16643981317) (lf 6375596055) (lf 6375596055)) (lf 9150449853405433495704) (lf 123709085573321) (lf 9298240007367613317292))) (node (node (node (lf 1122437) (lf 2072757) (lf 1122437) (lf 1122437)) (node (lf 6715398561535624495238) (lf 14631108648) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200551833759) (lf 9150593986187708924056)) (node (node (lf 10403111059) (lf 3178765) (lf 10403111059) (lf 10403111059)) (node (lf 15906218155) (lf 117661166649416) (lf 15906218155) (lf 15906218155)) (lf 56630687883331) (lf 7181492323)) (node (node (lf 7969822186296669536392) (lf 3277149) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12148056213) (lf 6241755211) (lf 9150666052578913616040)) (node (node (lf 53330676293657) (lf 12886007872) (lf 53330676293657) (lf 53330676293657)) (lf 104466222637210) (lf 1744981) (lf 69826438291535))) (node (node (node (lf 79791760533807327459983364) (lf 17249050813) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 101716705222823) (lf 15033860192) (lf 101716705222823) (lf 101716705222823)) (lf 141300197744817) (lf 123709890978005)) (node (node (lf 7822122132367603810436) (lf 3227927) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4228243495) (lf 136353669906516) (lf 4228243495) (lf 4228243495)) (lf 8486430125394151096454) (lf 56631493189671)) (node (node (lf 120409073868947) (lf 3252619) (lf 120409073868947) (lf 120409073868947)) (lf 101717107859607) (lf 15906480325) (lf 1071986469458493610)) (node (node (lf 8265006124671624773776) (lf 16107044871) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 103916399665325) (lf 423386749323591702) (lf 140203773485263))) (node (node (node (lf 385041) (lf 141304359002353) (lf 385041) (lf 385041)) (node (lf 8560118009301034107016) (lf 126456051843126) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5570601027) (lf 69825498701911)) (node (node (lf 100615985504407) (lf 3162411) (lf 100615985504407) (lf 100615985504407)) (node (lf 62125695688745) (lf 16644784248) (lf 62125695688745) (lf 62125695688745)) (lf 114912455614601) (lf 1908841)) (node (node (lf 14832345243) (lf 13422862408) (lf 14832345243) (lf 14832345243)) (lf 11511056563710617518104) (lf 16040714443) (lf 139104127639781)) (node (node (lf 125906229436579) (lf 1785873) (lf 125906229436579) (lf 125906229436579)) (lf 35738356244527) (lf 53332287348761) (lf 508966138500743216)))) (node (node (node (node (lf 1204359) (lf 9445818464106941382832) (lf 1204359) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 15302066200) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 140200686117051) (lf 136903762043081)) (node (node (lf 1319057) (lf 3162371) (lf 1319057) (lf 1319057)) (node (lf 3288703019) (lf 116561118134336) (lf 3288703019) (lf 3288703019)) (lf 125907840344261) (lf 141302345474265)) (node (node (lf 88520954929289) (lf 3342661) (lf 88520954929289) (lf 88520954929289)) (node (lf 8855234388183685070992) (lf 139653412798566) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 129206375243971) (lf 128108608430249)) (node (node (lf 12819112095) (lf 17046683653) (lf 12819112095) (lf 12819112095)) (lf 34638710399019) (lf 132505178579145) (lf 62129856929871))) (node (node (node (lf 1105927) (lf 1135043460841767092) (lf 1105927) (lf 1105927)) (node (lf 8486322024707295297670) (lf 128654135607336) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9371806279240076607646) (lf 14765744282)) (node (node (lf 46731190509587) (lf 3293453) (lf 46731190509587) (lf 46731190509587)) (node (lf 12684992677) (lf 128656283091016) (lf 12684992677) (lf 12684992677)) (lf 98531217821735768159698950) (lf 7181459491)) (node (node (lf 32437539397651) (lf 3277151) (lf 32437539397651) (lf 32437539397651)) (lf 34638441930775) (lf 7315529805) (lf 59930565173291)) (node (node (lf 88521357631641) (lf 14228185172) (lf 88521357631641) (lf 88521357631641)) (lf 1548349) (lf 396363501956268052) (lf 132507192090855))) (node (node (node (lf 7379382255801213173892) (lf 2089087) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104447402121) (lf 16107602032) (lf 128104447402121) (lf 128104447402121)) (lf 141300197728417) (lf 121510733455565)) (node (node (lf 47830433718291) (lf 3244315) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879702695) (lf 123159664394326) (lf 11879702695) (lf 11879702695)) (lf 1646665) (lf 468430992672604198)) (node (node (lf 1286173) (lf 1089543) (lf 1286173) (lf 1286173)) (lf 101167352037526) (lf 5436465227) (lf 68727060930667)) (node (node (lf 3422871587) (lf 16912539772) (lf 3422871587) (lf 3422871587)) (lf 106115557138605) (lf 14497276102) (lf 9372026984762366017742))) (node (node (node (lf 9961593105864873607174) (lf 141304358904033) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10994520702001000833058) (lf 138550679928886) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 6644392003) (lf 69825364418639)) (node (node (lf 118208171532435) (lf 3309867) (lf 118208171532435) (lf 118208171532435)) (node (lf 62126769446957) (lf 126458870415456) (lf 62126769446957) (lf 62126769446957)) (lf 128107132035269) (lf 66527500755017)) (node (node (lf 12684861589) (lf 14362386518) (lf 12684861589) (lf 12684861589)) (lf 106115288719529) (lf 62127843434569) (lf 139104127639725)) (node (node (lf 125906229502117) (lf 1867793) (lf 125906229502117) (lf 125906229502117)) (lf 35738356211743) (lf 53332287332425) (lf 132507192074449)))) (node (node (node (node (lf 1597587) (lf 679987) (lf 1597587) (lf 1597587)) (node (lf 127004935774371) (lf 139648178307096) (lf 127004935774371) (lf 127004935774371)) (lf 140200686117039) (lf 119311307448473)) (node (node (lf 1543675923) (lf 3227907) (lf 1543675923) (lf 1543675923)) (node (lf 4094042157) (lf 15302393920) (lf 4094042157) (lf 4094042157)) (lf 8412670172895966150788) (lf 141302345474209)) (node (node (lf 119309428007063) (lf 3342663) (lf 119309428007063) (lf 119309428007063)) (node (lf 3691405347) (lf 139653681234026) (lf 3691405347) (lf 3691405347)) (lf 129207314800843) (lf 128108474212521)) (node (node (lf 855771900802187414) (lf 11275395112) (lf 855771900802187414) (lf 855771900802187414)) (lf 279256166205636634) (lf 8855378520966094717072) (lf 62129856897071))) (node (node (node (lf 581639) (lf 1153058409375531192) (lf 581639) (lf 581639)) (node (lf 3837174995301750325284) (lf 139649252048936) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 292768064666533920) (lf 53332555767885)) (node (node (lf 86321931657363) (lf 3244303) (lf 86321931657363) (lf 86321931657363)) (node (lf 1433647) (lf 139651399532616) (lf 1433647) (lf 1433647)) (lf 118211393167559) (lf 15638241445)) (node (node (lf 102815008792731) (lf 3178861) (lf 102815008792731) (lf 102815008792731)) (lf 34638307581975) (lf 14027432139) (lf 495455339819909162)) (node (node (lf 123705863954585) (lf 15033171975) (lf 123705863954585) (lf 123705863954585)) (lf 68723570860061) (lf 121510330671253) (lf 140203907735783))) (node (node (node (lf 630813) (lf 8523595838) (lf 630813) (lf 630813)) (node (lf 128104447385737) (lf 102266795671606) (lf 128104447385737) (lf 128104447385737)) (lf 9445602264933595545776) (lf 139103053766813)) (node (node (lf 47832446984211) (lf 3277089) (lf 47832446984211) (lf 47832446984211)) (node (lf 12819226795) (lf 131955757547606) (lf 12819226795) (lf 12819226795)) (lf 3837319124235667931144) (lf 128108608413863)) (node (node (lf 4093911069) (lf 1474565) (lf 4093911069) (lf 4093911069)) (lf 35737953558569) (lf 6375989323) (lf 68726792478765)) (node (node (lf 11476983971) (lf 1474705) (lf 11476983971) (lf 11476983971)) (lf 139101174472861) (lf 14430027926) (lf 9372026984762097385646))) (node (node (node (lf 1302663) (lf 141304224686273) (lf 1302663) (lf 1302663)) (node (lf 102815948431523) (lf 116560715481146) (lf 102815948431523) (lf 102815948431523)) (lf 111063963566275) (lf 12913288357382309134366)) (node (node (lf 7895918115861830975622) (lf 3195187) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 91882494649641645491191824) (lf 138553498501216) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 8560262142083443769540) (lf 66528037642281)) (node (node (lf 1302559) (lf 1867781) (lf 1302559) (lf 1302559)) (lf 136901614297241) (lf 62128917192781) (lf 139104396091597)) (node (node (lf 1368103) (lf 16107044881) (lf 1368103) (lf 1368103)) (lf 34638576148527) (lf 48933972287513) (lf 132507057856721)))) (node (node (node (node (lf 73733) (lf 2040021) (lf 73733) (lf 73733)) (node (lf 100617059360931) (lf 105564391079976) (lf 100617059360931) (lf 100617059360931)) (lf 140200551866551) (lf 136903761928345)) (node (node (lf 5570224147) (lf 3326211) (lf 5570224147) (lf 5570224147)) (node (lf 7315365933) (lf 136352327729216) (lf 7315365933) (lf 7315365933)) (lf 56629748359235) (lf 1153045214430691488)) (node (node (lf 119309428007061) (lf 3342667) (lf 119309428007061) (lf 119309428007061)) (node (lf 11289668611578869858322) (lf 138555109113976) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 1053962173398221003) (lf 9150666052579048063176)) (node (node (lf 53330676293663) (lf 12214919222) (lf 53330676293663) (lf 53330676293663)) (lf 105016045559963) (lf 5704933443) (lf 61030076833871))) (node (node (node (lf 1630343) (lf 8389492796) (lf 1630343) (lf 1630343)) (node (lf 97318121824421) (lf 13423247432) (lf 97318121824421) (lf 97318121824421)) (lf 106115691421857) (lf 68725987057693)) (node (node (lf 99516339658901) (lf 3178773) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449485359) (lf 15302557780) (lf 7449485359) (lf 7449485359)) (lf 127007486173379) (lf 15369543845)) (node (node (lf 120409073885339) (lf 3162479) (lf 120409073885339) (lf 120409073885339)) (lf 279253966913847318) (lf 14027432133) (lf 130307900137643)) (node (node (lf 123708011454621) (lf 15435874311) (lf 123708011454621) (lf 123708011454621)) (lf 106115557187765) (lf 52232641470487) (lf 140203907735727))) (node (node (node (lf 1679517) (lf 17181958334) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034123428) (lf 117659958689846) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9445602263833815416992) (lf 139103322218653)) (node (node (lf 84023517546408279781031942) (lf 3162407) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16040583343) (lf 15034171488) (lf 16040583343) (lf 16040583343)) (lf 119310502125765) (lf 1071984270166769830)) (node (node (lf 6241624093) (lf 12482723845) (lf 6241624093) (lf 6241624093)) (lf 66524279136281) (lf 14027448523) (lf 132507057873125)) (node (node (lf 99517145063587) (lf 12885426193) (lf 99517145063587) (lf 99517145063587)) (lf 9298010295745849426076) (lf 66526426882133) (lf 62129856946225))) (node (node (node (lf 1695903) (lf 141303956119745) (lf 1695903) (lf 1695903)) (node (lf 129204361715875) (lf 15302344762) (lf 129204361715875) (lf 129204361715875)) (lf 46734412161093) (lf 53332690018385)) (node (node (lf 18143619751945) (lf 3195197) (lf 18143619751945) (lf 18143619751945)) (node (lf 106114751783081) (lf 16107995248) (lf 106114751783081) (lf 106114751783081)) (lf 8560262142083443769480) (lf 136904835916005)) (node (node (lf 6375612447) (lf 15704342533) (lf 6375612447) (lf 6375612447)) (lf 106115288604825) (lf 101553901350691461298487312) (lf 9298240007368016167116)) (node (node (lf 30239724216359) (lf 12080840728) (lf 30239724216359) (lf 30239724216359)) (lf 69823216705567) (lf 66526963769369) (lf 132507057660081))))) (node (node (node (node (node (lf 548883) (lf 9445818464107210014896) (lf 548883) (lf 548883)) (node (lf 56628540137507) (lf 116558433779736) (lf 56628540137507) (lf 56628540137507)) (lf 106115691405495) (lf 123709622509769)) (node (node (lf 401425) (lf 9482770506746634698944) (lf 401425) (lf 401425)) (node (lf 1053944579064430763) (lf 138550948364346) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 125907840311491) (lf 436900846807679008)) (node (node (lf 84122774184073) (lf 3178821) (lf 84122774184073) (lf 84122774184073)) (node (lf 132504104607917) (lf 131956831289446) (lf 132504104607917) (lf 132504104607917)) (lf 120410416455883) (lf 132506789404841)) (node (node (lf 6375858207) (lf 16644087928) (lf 6375858207) (lf 6375858207)) (lf 9150449853405299277976) (lf 132505178595529) (lf 1957999))) (node (node (node (lf 1220741) (lf 1876181) (lf 1220741) (lf 1220741)) (node (lf 8486285992611741450374) (lf 123156577386536) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 7084410014100092207262) (lf 121510733373595)) (node (node (lf 84672462880915) (lf 3195149) (lf 84672462880915) (lf 84672462880915)) (node (lf 11879686309) (lf 123158724870216) (lf 11879686309) (lf 11879686309)) (lf 56630687948871) (lf 6913024067)) (node (node (lf 7969822190145161576584) (lf 3162463) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 846777897163456660) (lf 7315497035) (lf 1925227)) (node (node (lf 87045020344130017658339344) (lf 13422362631) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 855787295844155546) (lf 51132995510293) (lf 69826438291503))) (node (node (node (lf 79791760605864921497911300) (lf 141304224653533) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318121824393) (lf 1867956) (lf 97318121824393) (lf 97318121824393)) (lf 141300197744801) (lf 123709890977997)) (node (node (lf 7822230220957683957892) (lf 3277079) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449468967) (lf 138552693194836) (lf 7449468967) (lf 7449468967)) (lf 8486466154191170060422) (lf 61029808136231)) (node (node (lf 837756402579759250) (lf 3187075) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015642742935) (lf 15906611405) (lf 129758144315562)) (node (node (lf 1335331) (lf 16107233392) (lf 1335331) (lf 1335331)) (lf 103916399665309) (lf 396364601467912214) (lf 140203773485231))) (node (node (node (lf 385055) (lf 141304359002337) (lf 385055) (lf 385055)) (node (lf 1400875) (lf 128655075131446) (lf 1400875) (lf 1400875)) (lf 6644342851) (lf 53332690001951)) (node (node (lf 118208171548823) (lf 3195179) (lf 118208171548823) (lf 118208171548823)) (node (lf 62126769446959) (lf 16913219708) (lf 62126769446959) (lf 62126769446959)) (lf 128107668906183) (lf 66528037642343)) (node (node (lf 10805813397) (lf 14227767301) (lf 10805813397) (lf 10805813397)) (lf 106115288719541) (lf 16040714439) (lf 130307900350669)) (node (node (lf 99517413531813) (lf 1786001) (lf 99517413531813) (lf 99517413531813)) (lf 35738356244511) (lf 66526426882121) (lf 141303419363565)))) (node (node (node (node (lf 1335431) (lf 9445818463007429755056) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 131951596797976) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 106115691372719) (lf 119311441666201)) (node (node (lf 1450129) (lf 3187075) (lf 1450129) (lf 1450129)) (node (lf 4094009387) (lf 117660629778496) (lf 4094009387) (lf 4094009387)) (lf 7822338331541218279556) (lf 123709890961569)) (node (node (lf 101715631349911) (lf 3211591) (lf 101715631349911) (lf 101715631349911)) (node (lf 8855301943827497320592) (lf 131957099724906) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 129207314784459) (lf 136905372803301)) (node (node (lf 10671579287) (lf 17046741118) (lf 10671579287) (lf 10671579287)) (lf 33539064487979) (lf 132506252353741) (lf 62129856929839))) (node (node (node (lf 73735) (lf 2039929) (lf 73735) (lf 73735)) (node (lf 1384489) (lf 131952670539816) (lf 1384489) (lf 1384489)) (lf 1581121) (lf 120960977551514)) (node (node (lf 46731190542357) (lf 3326221) (lf 46731190542357) (lf 46731190542357)) (node (lf 15906218149) (lf 131954818023496) (lf 15906218149) (lf 15906218149)) (lf 113812943986883) (lf 15906709733)) (node (node (lf 32437673615379) (lf 3293535) (lf 32437673615379) (lf 32437673615379)) (lf 34638307680295) (lf 6241755205) (lf 61030076801067)) (node (node (lf 106113677910173) (lf 14362001415) (lf 106113677910173) (lf 106113677910173)) (lf 35738222026797) (lf 414379549934518292) (lf 140203907735787))) (node (node (node (lf 7379454313395251101828) (lf 69826438225983) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716705222821) (lf 16644472952) (lf 101716705222821) (lf 101716705222821)) (lf 141300197695649) (lf 139103053766869)) (node (node (lf 30238650343447) (lf 3277083) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819243183) (lf 15302574166) (lf 12819243183) (lf 12819243183)) (lf 57729796874311) (lf 495453140528185382)) (node (node (lf 4093878299) (lf 1089553) (lf 4093878299) (lf 4093878299)) (lf 855785096552431766) (lf 5436465223) (lf 62129722712141)) (node (node (lf 6644097059) (lf 17046757502) (lf 6644097059) (lf 6644097059)) (lf 106115557138589) (lf 14497276054) (lf 9372026984762366017710))) (node (node (node (lf 1302673) (lf 141304358904001) (lf 1302673) (lf 1302673)) (node (lf 10994736874783114616866) (lf 139650191573046) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 13356277955) (lf 69825364418591)) (node (node (lf 118209782145171) (lf 3178801) (lf 118209782145171) (lf 118209782145171)) (node (lf 62126769446953) (lf 128657893703776) (lf 62126769446953) (lf 62126769446953)) (lf 128107668906181) (lf 66527500754985)) (node (node (lf 14832345237) (lf 1785989) (lf 14832345237) (lf 14832345237)) (lf 106115288719513) (lf 62128917192783) (lf 139104396091621)) (node (node (lf 6641602578041397330052) (lf 1867921) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823350956087) (lf 66526963769429) (lf 132507192074417)))) (node (node (node (node (lf 1597603) (lf 6577340466) (lf 1597603) (lf 1597603)) (node (lf 100617059377319) (lf 12080971816) (lf 100617059377319) (lf 100617059377319)) (lf 140200686117023) (lf 136904298930377)) (node (node (lf 1812111379) (lf 3260675) (lf 1812111379) (lf 1812111379)) (node (lf 7315267629) (lf 126456722931776) (lf 7315267629) (lf 7315267629)) (lf 8412670172896167501956) (lf 141302345441441)) (node (node (lf 88520954912905) (lf 3162443) (lf 88520954912905) (lf 88520954912905)) (node (lf 3691405331) (lf 136355548954736) (lf 3691405331) (lf 3691405331)) (lf 129207314768067) (lf 136905372803273)) (node (node (lf 1318945) (lf 1474567) (lf 1318945) (lf 1318945)) (lf 279256166205571098) (lf 8855446076609906966672) (lf 69826572574799))) (node (node (node (lf 1122439) (lf 2072701) (lf 1122439) (lf 1122439)) (node (lf 3837174991453258285064) (lf 12215287862) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 292768064398032928) (lf 68725987057749)) (node (node (lf 99516071190675) (lf 3260687) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719403) (lf 117661971955796) (lf 3288719403) (lf 3288719403)) (lf 127007486189767) (lf 128108474179749)) (node (node (lf 120407194837147) (lf 3195245) (lf 120407194837147) (lf 120407194837147)) (lf 279253966913945638) (lf 13758980293) (lf 495454789460115498)) (node (node (lf 123708011454623) (lf 15033491552) (lf 123708011454623) (lf 123708011454623)) (lf 68723839311917) (lf 990910679573102740) (lf 132507192058063))) (node (node (node (lf 630829) (lf 141304358887615) (lf 630829) (lf 630829)) (node (lf 128105521225897) (lf 105565330604086) (lf 128105521225897) (lf 128105521225897)) (lf 9445602264933595545760) (lf 123709890928845)) (node (node (lf 47832447049751) (lf 3293473) (lf 47832447049751) (lf 47832447049751)) (node (lf 16040452267) (lf 136353804124246) (lf 16040452267) (lf 16040452267)) (lf 3837319128084159971336) (lf 131407143297191)) (node (node (lf 6241394717) (lf 1474693) (lf 6241394717) (lf 6241394717)) (lf 35737953558553) (lf 6375989319) (lf 68727060930637)) (node (node (lf 93469629776035) (lf 12214255633) (lf 93469629776035) (lf 93469629776035)) (lf 9298023808194401697964) (lf 1777753) (lf 9372022478413690945710))) (node (node (node (lf 1433735) (lf 141304224555201) (lf 1433735) (lf 1433735)) (node (lf 129204227498147) (lf 117660227125306) (lf 129204227498147) (lf 129204227498147)) (lf 1613893) (lf 1843297)) (node (node (lf 7896026205551422750854) (lf 3178809) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 91882494649641645356941328) (lf 139653010145376) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 7969930299079227113608) (lf 62129453998121)) (node (node (lf 2214846491) (lf 1867909) (lf 2214846491) (lf 2214846491)) (lf 106115288703145) (lf 62128917192777) (lf 139104396091565)) (node (node (lf 25841275035683) (lf 16912449553) (lf 25841275035683) (lf 25841275035683)) (lf 34638576148511) (lf 66526426865689) (lf 132507057856689)))) (node (node (node (node (lf 172037) (lf 2039989) (lf 172037) (lf 172037)) (node (lf 127005338427555) (lf 109962437656616) (lf 127005338427555) (lf 127005338427555)) (lf 140200551866543) (lf 9150593986187843240136)) (node (node (lf 3025491222364862709779) (lf 3350935) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 11879686315) (lf 138551351017536) (lf 11879686315) (lf 11879686315)) (lf 47834058006599) (lf 1153045214430625952)) (node (node (lf 6789122479188201341064) (lf 3178833) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12416622757) (lf 139654620758136) (lf 12416622757) (lf 12416622757)) (lf 1679437) (lf 9150666052579048063144)) (node (node (lf 35736342732825) (lf 12482723847) (lf 35736342732825) (lf 35736342732825)) (lf 103916399583387) (lf 5704933395) (lf 61030076833839))) (node (node (node (lf 1122313) (lf 8389361724) (lf 1122313) (lf 1122313)) (node (lf 101716168335525) (lf 14228553812) (lf 101716168335525) (lf 101716168335525)) (lf 141300197744829) (lf 68725718556749)) (node (node (lf 117108525703317) (lf 3227925) (lf 117108525703317) (lf 117108525703317)) (node (lf 3154468903) (lf 126458065109076) (lf 3154468903) (lf 3154468903)) (lf 127008023044291) (lf 1062977070777794724)) (node (node (lf 102815008776339) (lf 3285391) (lf 102815008776339) (lf 102815008776339)) (lf 279253416822489110) (lf 14832771277) (lf 131407411765419)) (node (node (lf 123708011454617) (lf 15436144742) (lf 123708011454617) (lf 123708011454617)) (lf 106115557187757) (lf 47834326425623) (lf 140203773485287))) (node (node (node (lf 1679533) (lf 140754603065534) (lf 1679533) (lf 1679533)) (node (lf 8560081976655523119240) (lf 14631223350) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1597507) (lf 9298154428528259072156)) (node (node (lf 87421443301523) (lf 3211559) (lf 87421443301523) (lf 87421443301523)) (node (lf 8781505959783715651750) (lf 1867994) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128106595147973) (lf 127558852591782)) (node (node (lf 10805813403) (lf 12483338298) (lf 10805813403) (lf 10805813403)) (lf 66524816023593) (lf 14027448519) (lf 139104396091627)) (node (node (lf 125905424130211) (lf 13422362641) (lf 125905424130211) (lf 125905424130211)) (lf 9298023808193998979228) (lf 48934106603545) (lf 508967238281003088))) (node (node (node (lf 1695919) (lf 141303419248833) (lf 1695919) (lf 1695919)) (node (lf 129205167055019) (lf 126456320278586) (lf 129205167055019) (lf 129205167055019)) (lf 11953832472922519257092) (lf 53332689952801)) (node (node (lf 3246879172297385738248) (lf 3277117) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 132503030849705) (lf 16644866168) (lf 132503030849705) (lf 132503030849705)) (lf 8560262142083443753096) (lf 128108608659657)) (node (node (lf 2080595991) (lf 15704563818) (lf 2080595991) (lf 2080595991)) (lf 9150449853405433594024) (lf 114912858317001) (lf 9298240007368016167084)) (node (node (lf 56628003282983) (lf 100065759117336) (lf 56628003282983) (lf 56628003282983)) (lf 69823216672815) (lf 66526426767385) (lf 141303419314385))))) (node (node (node (node (node (lf 548899) (lf 8892402629997261095088) (lf 548899) (lf 548899)) (node (lf 56628540203047) (lf 117657945423896) (lf 56628540203047) (lf 56628540203047)) (lf 106115691405487) (lf 136904298930391)) (node (node (lf 663569) (lf 9482770504547611443392) (lf 663569) (lf 663569)) (node (lf 1053944579064422562) (lf 139650460008506) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 125908377182403) (lf 436899747296051232)) (node (node (lf 101715094462613) (lf 3195205) (lf 101715094462613) (lf 101715094462613)) (node (lf 132504104607913) (lf 136354877866086) (lf 132504104607913) (lf 132504104607913)) (lf 129206509478091) (lf 136904835915977)) (node (node (lf 10805829787) (lf 16912449541) (lf 10805829787) (lf 10805829787)) (lf 1531963) (lf 132506252353743) (lf 62129856929895))) (node (node (node (lf 1351813) (lf 1876149) (lf 1351813) (lf 1351813)) (node (lf 8486322021408760414342) (lf 15302197288) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 9371810785588751483038) (lf 14765744330)) (node (node (lf 1220629) (lf 3244301) (lf 1220629) (lf 1220629)) (node (lf 12685025453) (lf 15302459464) (lf 12685025453) (lf 12685025453)) (lf 98530627489893313900199942) (lf 6913024035)) (node (node (lf 7969822190145161560200) (lf 3211615) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1499191) (lf 5436448837) (lf 61030211084387)) (node (node (lf 87046200935750735069642768) (lf 13422878792) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 103366643761306) (lf 414379549934633028) (lf 110620845065368920025317422))) (node (node (node (lf 110512261243017) (lf 141304224522429) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104984289447) (lf 15436513382) (lf 128104984289447) (lf 128104984289447)) (lf 141300197728441) (lf 139103322218715)) (node (node (lf 1237015) (lf 3162395) (lf 1237015) (lf 1237015)) (node (lf 7449600047) (lf 139652204838996) (lf 7449600047) (lf 7449600047)) (lf 8486466157489772093574) (lf 495453140528414790)) (node (node (lf 981871590655615122) (lf 3219847) (lf 981871590655615122) (lf 981871590655615122)) (lf 104465954168998) (lf 8707854109071898132676) (lf 130857655943338)) (node (node (lf 2617548835) (lf 16644104312) (lf 2617548835) (lf 2617548835)) (lf 139100906021037) (lf 423386749323493398) (lf 140203773452495))) (node (node (node (lf 647199) (lf 141304359002305) (lf 647199) (lf 647199)) (node (lf 58827831894059) (lf 131953610063926) (lf 58827831894059) (lf 58827831894059)) (lf 5033746499) (lf 69825498701903)) (node (node (lf 118209782161559) (lf 3244331) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737416605737) (lf 17047437438) (lf 35737416605737) (lf 35737416605737)) (lf 119310502125705) (lf 62129454243913)) (node (node (lf 12684894365) (lf 14228168788) (lf 12684894365) (lf 12684894365)) (lf 101717107974313) (lf 1071971074416656582) (lf 130307900350637)) (node (node (lf 125905692598437) (lf 15033171985) (lf 125905692598437) (lf 125905692598437)) (lf 69823350956091) (lf 48934106505241) (lf 132507192107217)))) (node (node (node (node (lf 1597575) (lf 811091) (lf 1597575) (lf 1597575)) (node (lf 96218610196643) (lf 136349643374616) (lf 96218610196643) (lf 96218610196643)) (lf 106115691372703) (lf 123709622493385)) (node (node (lf 1712273) (lf 3195139) (lf 1712273) (lf 1712273)) (node (lf 7315234859) (lf 14631305280) (lf 7315234859) (lf 7315234859)) (lf 8412634141899923931268) (lf 141302345474257)) (node (node (lf 119307817394327) (lf 3227975) (lf 119307817394327) (lf 119307817394327)) (node (lf 8855301943827497287824) (lf 136355146301546) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 120410416439491) (lf 132506789388489)) (node (node (lf 12819095707) (lf 1105937) (lf 12819095707) (lf 12819095707)) (lf 2287666513556575436826) (lf 132506252353737) (lf 69826572574823))) (node (node (node (lf 188423) (lf 17249018041) (lf 188423) (lf 188423)) (node (lf 26940786663433) (lf 136350717116456) (lf 26940786663433) (lf 26940786663433)) (lf 35738356260897) (lf 14698496154)) (node (node (lf 10182728842672787832836) (lf 3162383) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 15906349229) (lf 136352864600136) (lf 15906349229) (lf 15906349229)) (lf 118210990497987) (lf 130307766132933)) (node (node (lf 1270031589472165906) (lf 3318163) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 34638307680279) (lf 7315497029) (lf 495455339820105802)) (node (node (lf 123705863954589) (lf 14362402902) (lf 123705863954589) (lf 123705863954589)) (lf 68723839311931) (lf 14564368533) (lf 132507192090831))) (node (node (node (lf 237585) (lf 8523726942) (lf 237585) (lf 237585)) (node (lf 97318121808009) (lf 16912908412) (lf 97318121808009) (lf 97318121808009)) (lf 141300197630113) (lf 121510733455517)) (node (node (lf 47830836387863) (lf 3178785) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040468655) (lf 126458199326806) (lf 16040468655) (lf 16040468655)) (lf 44535120453641) (lf 495452590436827174)) (node (node (lf 6241361947) (lf 10201636888) (lf 6241361947) (lf 6241361947)) (lf 104465886920854) (lf 6376005711) (lf 62129722712109)) (node (node (lf 11208532131) (lf 10201735192) (lf 11208532131) (lf 11208532131)) (lf 139101174472885) (lf 118761685827734) (lf 8855513644349823500462))) (node (node (node (lf 1433745) (lf 141304358772929) (lf 1433745) (lf 1433745)) (node (lf 102816082665643) (lf 105565599039546) (lf 102816082665643) (lf 102816082665643)) (lf 13624713411) (lf 12913153249393488019486)) (node (node (lf 118209782210711) (lf 3211569) (lf 118209782210711) (lf 118209782210711)) (node (lf 91880723694654925561987088) (lf 131956428636256) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 128106595131529) (lf 57731273269289)) (node (node (lf 14832607389) (lf 15033171973) (lf 14832607389) (lf 14832607389)) (lf 136902151184567) (lf 53331750395977) (lf 132507057823949)) (node (node (lf 8412490009117514285188) (lf 15435874321) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 69823350956079) (lf 53332287332377) (lf 141303419363537)))) (node (node (node (node (lf 873787397950718084) (lf 2072825) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005338443943) (lf 100066832859176) (lf 127005338443943) (lf 127005338443943)) (lf 105015911309487) (lf 123709622395033)) (node (node (lf 3422724115) (lf 3285391) (lf 3422724115) (lf 3422724115)) (node (lf 4094009381) (lf 128655746220096) (lf 4094009381) (lf 4094009381)) (lf 1630279) (lf 1153045214430691536)) (node (node (lf 119307817394325) (lf 3195211) (lf 119307817394325) (lf 119307817394325)) (node (lf 3959840803) (lf 138554572243056) (lf 3959840803) (lf 3959840803)) (lf 981897982156300482) (lf 132506789159081)) (node (node (lf 35736342749209) (lf 1474695) (lf 35736342749209) (lf 35736342749209)) (lf 270248416591036442) (lf 8855446076609906933904) (lf 69826572574767))) (node (node (node (lf 1237127) (lf 68726792364093) (lf 1237127) (lf 1237127)) (node (lf 3837174995301750325256) (lf 12483723322) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 292766964886405152) (lf 53332555767837)) (node (node (lf 117108257235091) (lf 3293455) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719399) (lf 14631469140) (lf 3288719399) (lf 3288719399)) (lf 127008023060679) (lf 15906676901)) (node (node (lf 102814874558611) (lf 3309933) (lf 102814874558611) (lf 102814874558611)) (lf 279253966913945622) (lf 14832738507) (lf 131407546245323)) (node (node (lf 106113677893785) (lf 1867783) (lf 106113677893785) (lf 106113677893785)) (lf 68723839311901) (lf 1761367) (lf 132507192058031))) (node (node (node (lf 9887797121271134814212) (lf 17181958382) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104984289417) (lf 109963377180726) (lf 128104984289417) (lf 128104984289417)) (lf 9445602264933595480224) (lf 123709890928797)) (node (node (lf 84022336846697872777953286) (lf 3195173) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819226791) (lf 138552827412566) (lf 12819226791) (lf 12819226791)) (lf 3837319128084159954952) (lf 130857454854342)) (node (node (lf 4093878293) (lf 12214255621) (lf 4093878293) (lf 4093878293)) (lf 66524816023607) (lf 7449731143) (lf 68727060930605)) (node (node (lf 1315075282931302404) (lf 12215001142) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 9298023808194401697948) (lf 53332287348821) (lf 1974385))) (node (node (node (lf 1695879) (lf 141303956250849) (lf 1695879) (lf 1695879)) (node (lf 129205167038635) (lf 14631256122) (lf 129205167038635) (lf 129205167038635)) (lf 46734143692867) (lf 53332690051153)) (node (node (lf 1253401) (lf 3309881) (lf 1253401) (lf 1253401)) (node (lf 106114751783085) (lf 15436906598) (lf 106114751783085) (lf 106114751783085)) (lf 8560226109437932765320) (lf 66527500509225)) (node (node (lf 2214846487) (lf 15435874309) (lf 2214846487) (lf 2214846487)) (lf 106115288703129) (lf 101553310987325458780586000) (lf 139104127590605)) (node (node (lf 30239321546787) (lf 17046683665) (lf 30239321546787) (lf 30239321546787)) (lf 69823216705591) (lf 66526963769417) (lf 141303419347153)))) (node (node (node (node (lf 303109) (lf 2072805) (lf 303109) (lf 303109)) (node (lf 127005875298467) (lf 116559507521576) (lf 127005875298467) (lf 127005875298467)) (lf 140200551866527) (lf 9150593986187843240088)) (node (node (lf 10134659219) (lf 3178761) (lf 10134659219) (lf 10134659219)) (node (lf 11611234469) (lf 139650862661696) (lf 11611234469) (lf 11611234469)) (lf 56630151028807) (lf 1153045214162190496)) (node (node (lf 7969714099905612644488) (lf 3211601) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 103915996881045) (lf 139654889193596) (lf 103915996881045) (lf 103915996881045)) (lf 5436448843) (lf 9150634525732254580904)) (node (node (lf 53328528777241) (lf 12483354682) (lf 53328528777241) (lf 53328528777241)) (lf 105015911211163) (lf 5839151171) (lf 69826438324303))) (node (node (node (lf 40134926082057) (lf 68726725247036) (lf 40134926082057) (lf 40134926082057)) (node (lf 92919941079177) (lf 14362771542) (lf 92919941079177) (lf 92919941079177)) (lf 141300197744825) (lf 68725718556701)) (node (node (lf 117110136316053) (lf 3277077) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228243499) (lf 128657088397396) (lf 4228243499) (lf 4228243499)) (lf 127008023109831) (lf 1892455)) (node (node (lf 120407194820755) (lf 3309935) (lf 120407194820755) (lf 120407194820755)) (lf 105015777091751) (lf 15906513101) (lf 130857723322570)) (node (node (lf 7084274890716363292816) (lf 15704342535) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557187741) (lf 52232641372183) (lf 131407411994831))) (node (node (node (lf 918828892453732484) (lf 140754603065534) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118005452542083208) (lf 123157516910646) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 4765294659) (lf 9298167940976408625308)) (node (node (lf 100615582834835) (lf 3227943) (lf 100615582834835) (lf 100615582834835)) (node (lf 1450033) (lf 15436824678) (lf 1450033) (lf 1450033)) (lf 119311039013063) (lf 1071984270166769830)) (node (node (lf 10537361557) (lf 12885426181) (lf 10537361557) (lf 10537361557)) (lf 66524816023577) (lf 16040730831) (lf 132507057873101)) (node (node (lf 99517413499043) (lf 14227767313) (lf 99517413499043) (lf 99517413499043)) (lf 1564735) (lf 53332287348809) (lf 508967238281003056))) (node (node (node (lf 927837191354318982) (lf 9482770506747171700960) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167022243) (lf 128655343566906) (lf 129205167022243) (lf 129205167022243)) (lf 112713432342723) (lf 53332555735073)) (node (node (lf 3246879176145877778440) (lf 3162431) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 132504104607919) (lf 16913301628) (lf 132504104607919) (lf 132504104607919)) (lf 1663051) (lf 128108608659625)) (node (node (lf 6375596059) (lf 16107044869) (lf 6375596059) (lf 6375596059)) (lf 9150449853405433594008) (lf 123709085573325) (lf 9298240007368015970476)) (node (node (lf 56628540153895) (lf 102264782405656) (lf 56628540153895) (lf 56628540153895)) (lf 69823216672799) (lf 123709622509781) (lf 141303419314353))))))
set_option maxRecDepth 524288 in
private def p2444370 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2182681c7850dad182e25b860b0b95340625b8cff8c1a172a67ec2050d4e1b2267dc799109d33e613f83a099ef18342e64cf5904628f2679c6050b9533c60c3815d038133be0da81410325338667086c699db11d42b484f499d70eac41d4ce98972172a673cabb19cb209c51e4ce38a2211ca670c80f0b89337e43e858f10152d4e1d483a102c22d4a5e9c7490e811df63b88bd28ef71dec02e877c99bb08641a34cdb8432307266cc31107ee0e4a66bcb4110a20f9c52a4cd5843e0d3a669c4a10b8d334606885c6999f18ec41e81530d0533361ff8ccb8cda214a2f3c0d10bce1712664c4c10aba1594403465b88322dc232cc6590cb6017a223c447087a0d1a663c5750f0e1b9c3a587dc998b175c6314cc3881e038c1a44cc18d46205265fca7f075e2a5a65ec53f0b2132ee1888cb987c20cd25dfc039177d32de17e87bb101532d6211885a915f25144574cb388de1462658c86110ae102c444493b928a24ea657c06b01ae22d449e88c4995b0f7c4304cab88360d3a654c2ed0fc5329e3188ba2994b1d2c651c631107132863008b3e993f1a8c3cc8b6c97e71e145f94c9d87be214264dc0c70ba5316600980a318b1326600984bd01e2174a64bc7bd10ad32561bd84509927028c1d14c7d98fa1732648c2130db1323e3c28850991b12842ba84d099170f9c4284c898e1e2032643c3330d99321619b8b65066922ce459806a990712842e24c818f0a202263fc0130286316263ec0c7066d31ee3c38c798d461b1a63bc5750bee1a0263ac42f0d0531ce2fd8c6c96fb129c5be806a98e3039c1b6812498df16646144c6d83461a0a4f6c82713d931ae2ed8c698b32170a633c0d10b85319617687de98c716642d34c618f12213a62fc5990b51228e02b8501122a228a62ec21f0dc1316e10f86dc98b314643174c578f321b1a62ac663109d314e188833698a315d43f14c4f89421b2a626c7990d91312e1b2845a9893167c4454c4787c20cda622c1ff0d95310e1888814911f251c44748b1916201aa620c4970b8930fe2ba87dc987b1cd439885250a0130ee3cc8bea9873066c1f58434986f07cc3644c358b32198c2e04c338e161b5a618c8a300ad30be1d5883c985b1d2c41c488d8c6a20e2445c88d111530ae1ef83ab08ad30a625085c0984f1d2441c4c2580d61e9c45b892f127d24564a2891487af11bc29a849287ab0f5c02c83d48eeb16343ba4c2386d6308610c826087a30f4c1e84c1f8f6e087436c4c1d86d60d1a5fbc4bf17ed306e2a2805f0cb61e0260cc5410919305e25e8c170dae174c3db87b501de01fa60bc015097a1b5c36e87b7044530562a0849298271edc4054c11807e0402607c5cd09be174a5abc65316ad303625c84729817104c42fc7bb10bd3026208885a980f0dec0de8124980b185c34f4c03896a1b5a600c30708a52ffe5f8896497fb083c12f4bfb84220d2a5fcc4b30ba12fde3da86d697eb1e144274bf383e61b825f8c5db17492fbe24b86e097db0fdc5d84beb87da21425f4c1f30db12f9e3318be297cb1e3c4274be387da214a480c1e904bd10060358401116a24f44804be183e61b3247dc94711f52f7e35186e517bb128436345518a9e15425cac375172924964a28924973f008400e8b9e91730dd41838450913b01ac44e88b8912f22d444b892b0cdd2f6e1ef8bb097b315d43424bd788da130a5eac14307512f4e3b7805e97a30b541d04bcf8f46213a3bac76f10191dce3b98774979b10445cb4bcb880a0d225e4c2190db12f1e20d83a2978b1f1c42b4bc3896e1b5a5e0c219171d2efe16b807e977b199c34285518aa2213a5ddc6050b991dd63ba805e977312dc2e84bb78f321b3a5dac3110669231e4a288c69767214c2ac88509193251c4644bb18cc6214a5d7c5c10aae213a5d6c795109d2eae1838458974b008400e8ba497531b945d3c6a30d912e962cc85aa97470ebc41e4ba18a2618ba3bcc77900bd2e7e31a85ac973b12f42e94b9b84320d2a5ccc40b16852e5e1b28348972b0c1c22d4b938a2a18ba5c8c6430c550f461e8805e971f0d9c1a54b8d892e174a5c5c37503d2096a5c4c78f10a12e1e4a9882712e52e1624f86c697071c4c4b948df9286237a5bdc4b716f52e0625285c10ab21b1a4c1c983103225ca5bfc4b70db92df6459890f9286243a5bdc6010b9d2de64378b778c0a1a7a474c8cd127a23a25b8c56516e12dd613f874696e71eac3a34b7185b601fa5b7c78715d52db60ff86c896d7158c3134b698f722d9e431885696cb03540698b63840a081c59ccb3900112d8620f886096bf050c3154b5d81a20cda5adc1ff06692d662a2873e96af194402f4b55883a0ea25a9c7410e8e0abc29c805e96a30b5c0ea48a580ae069c452894711a122c64588b4f80ae224644888a4969b1e1c364488b911600225a5c5150e892d260048057111625144514b4785460e823b5c6cb15d51da63b5876900bd2d16289862696870eec1d14b4187ee214259fc4b70b952cf62568b3b8a1e11ca59cc06b111e251c4584b37916201aa59ac46f0e7d2cce07385ce9663086436e4b2f948e1b945254b2d94aa0d7450b4b2b957a1b945604b2996522b2c2fb8aa2965317842f28aa4964f28d4592c35714712c8e57e8af70dca2bea590cb2116462ad42f08ab8964717b42ed8aca96432b0c56a85d715e1) (ReplayFast.packedGroup 6 0x17e43404d8d87ce214a255c45f0955362e4f789bb1161362637b8aa69b0f00fc0d180fe9b0b180c6c1c0e70b9936060d286869aff07f40fc8b388adf15bc3404d7d8eda200a6bdc2ed086135e61b6823981ce0d22106c239046e071c1064d77961a15d45554d75922a30c26b9c3f7066d35c66338a669adf1bec36b4487890e11ca6b6c2e30fc135ae1fd83f91161342e44a88be99a722f44534cc98aea135265ec08701061a1264cc47d0012242a465c8931195313646188b29883069460cc89b11a52dbe51c835d1429285e50a8359146927365738adb0cc62b224e5c3e1075e10c24e3c27f16a527162b9856d1161270653f8a9707c20e4a4dec9bd142e0d844fe49bd86b60d644fc49b988de18b24dac361007e08e24d8c2d505b207524d7c21d0dc126ae698873e934f1c0c36b49a3807600dc2e7499f8d4631324cdc3e707ee29524cbc7870e5d263e4c78afa93270fdc42949818fd21fc439f4979930225e24c8cb6f15d902263798afc809b0224026498f8e962be24c6cae90bf6282a4c0c981159617a4504498981da0d224c2c29d0e8126062f085fb140d25f636c86e109ca1c8a4bccaf115aa178c5074971948628fc2f08a4c92d7016c0a24967807600e437045bd8b7a0ce24b1c73f12ba1e0a4acc1d112b1258628a847292bb1cfc151874692b30a7c0f6435386220f841a98b5a8bb3176463740179302005a4a8c96b134d253e4b389a2929b25844cf494b92b2266a4a4c989132d251e4b88992928b26144c84943931a263a49ec97d129124d64b18946925f25544a2492d929e250a48bc979127924464ba893492072544497459792ba24b203fc96d122d00d64a689108047008c01a402b929600aa00cc0191205009e0138596809b008c026404980460122025c0230095006e040801a8083020402040458102011200dc02d003501060168040808b00b4022400f801e01fa006c00d00fd002e005807e802f271400b49a7935e005a4d1c9ab002d267e4d180169337266c00b49979396005a4c9c9b5002d26464e38016931f273400b49499382005a4a3c9a7002d25164cb80169287264400b493d937a005a49ac9b9002d24be4c98016925b267c00b49179362005a488c98f002d01d603a801680e701cc00b403b8076005a01cc039002d00d601a8016805700ac00b49039292005a03bc077002d00de01b801680af240c02b400992060022035c92f00d52266497889891ff24bc48848d5925e2352479c92f125922a649e88a8913724f444d4895927a2252449c943112523664a188d89187250c46148bd928622f2450c94311410c6e4a3831a91cb251c49a48e3928e245a46dc94711c9235e4a388d69183251447f48b7928a238a45ac94511b522b64a288c0863723cc18d406b916e01aa454c8b500d5015e4568056914f229c02b489b9152015a004c89b0011226644c8008912b225400448939126002260bc35b188130562f28cd29817003c60b4b65805e2d925b1c03116c52f7e01d8cc897af003c64c4bb78f0e2f7a32dc6a3176d15de01d865a85eb0db466142f390da302a06cc02f01b10bc604282f285df021417841a9810a0bd20d2c0830349069e04181a88163020c0d3401d803a02c20ebc08505dd007e00f81d681b700bc06d40d7805e035a105c031041508260188208841b00c410644a78066129a255c033095512a601984a888fb008423e4043810e15da00dc01b0085010600d80408af7021c2bd4579810e15e2022c01b008902be00e80ae8b2f0a7c685408f811e32f22cac03b17ad00a60148c188b2700a460a4591811e165a264c03b0991130601d84c0898b00ec26244c78076131a261c03b098512460148490809b00d4026430f811e1642185c08f0b2903060478592804b009406040c3804a030a062c02501890236046830a8613023418441bf811a0c3a045c08b037d012601a8048809700d402541c1811607025b8c03b16e103c601b80f081e700dc0794229807208a2111c039044503d601b80f4891b00a4246430d811a0c320e1c08b0385089e01c8226845700e4115422580720892249c0290925123e014848e892b00a424a41f1804e07c20f7c02703dd07b601381ec99e3022c6784cb38a6a32ca1ebc02907ad31062f480d106760cdc0f9881318821b7a6b4c1db03ca0a0a6b3c16f0cbe01741ee4d65808e04926b1c5130e8935862be84f49abf12fc3704d5d8d3a1a5c0de86209ab7144c39f4d59836e116a6abc8050abe20326aac5130f7e1cfa6a9c5131a31354668188509a9f011c27d4d4d8a26159a68fcd1f1581352e25b85d29a930ff44284d47808e049a6a2c5650ba5350e0f382629a8305041d14d3f84ca1cc269ec23b0db134ee0ae84549a73157436b4d3784de0b7269ac48308e534ce2c6869c9a631d7c3b0805e9a5f09dc1d048af915e01aa670c4a119c131e62508c789a5b1e1442e4d2b858e0b1419a4d2987fe349e3348852912f225c0354d2599ea2b12691c5610e7d22ae02b892f115534860b686989a3f2afc68ec74b1075346e402853f1015223e44780089a3318c43134d178d9a031c5c64d15818e125c2e8489185de015c44888ee9213250c4844d1384fa0e82688c3ab0741241e4a389069a1f0ce440985c49a1b1e1442685c7092e1b6a685c1d103e13426023811c9a0f074c1d04d058f7a)) (q (ReplayFast.packedGroup 6 0x19dc41e883907621d62148c327085a27444ca8a470522383c4fd42918dee0d8401f829105760b1411b4291915e22cc47688df1c52083207dca4d13a226544a98a43142a214407d8a35142e0c445da8d2b1bae38540ff81f713f6291c6e78ca1147903ee3c2842d13a226544a98a150522291c3cc87a51492382451e8635107a20e41d883b301f617b46c040fb86c203ea704c6010b96173425784b301da03bc4978dfd04360bfc206827b05b9380e42982358fae10b452689d1132a290c50a83fb07ee0fe451a82350cce198c4268e11115e22cc51f88d711da237c7048e4313f60d847018a3b007e38a44da820d1c7e007c1d88299107538a617882951c170ec441d4e03942a38244e8899512a60a445238e3f1c0e28f431a8e031b9d0a464e98703052138264e98a150dc61bdc3768a3b148e0a4625b8c0b18b6174c076892e846b29344e8899512a6290c11a85f71c1508d650a8a3b1c92213c1fb8a3507be29344e8899512a6290c11a835106c227ec7048e0a846b0fdc51a83f907f60f7c3eb842d149a27444ca8a431c9e27ec1b68e290f4622bc459889f11da230c00d8e4d046e08d414882f09c9b27ec51a81f30d8a0d34073897101ae28fa714c9fb14760fdc51a83f907f61f5c21689d1132a254c5238e29115e22cc44f88ed11be006c10682f100a201547264e298e061e144e989550a921b6410f8e289c9f27444ca89530bf6382e6678e0d0c6a382a726c3f907f622746b5894107621e9c725c753107539265fa8a15149a1bb45238a450dc627444ca895314862f0c4b88ccf1c1a18d4723c825147939160d18434858317b41604e0f81ce383c25f85d285830c4419b8c4d0b3a024c04c82c10b51383e1b68239081e383a721c3df07ee35e451a4e418c1a360a6ebcbb11bae28fa71fc6a703f21b2271ec46f0a6a123a71dc8a1114d0f8e1f183e5167138e6340817b0d0d15ce2b9852f0fb938ce24c8e329c6f024c06c4e35857208da719c59f0b8138c617487570fbd271604389c49c5f16642e04e2d9b5603a41a44e2b833222c204ac095073138a611082f51b55389e45b826c9c4b1a0c3408177034a15cc60c4e238ae21d343ee4bef83e62fba710c1a51152234a70fc6850a521a0a2abc6f7007e155a664c2210dc1269610d83468957135425584d6805b00cc0168cc9134938760ff8bb49c371bf45e142c187320e4c14682c11b2e2cda70cc2650e81385e04380830d0d38561d8883b051e0e42709c81b147935b63cb8d6c9c230fec1fc8b368aaf15442ab84d49ae70c446b94e0f881a37f249fcdd5127e2942706c85307f20fec41e88390d0236c41d8852b116124fe49f8e0b9c0e28f263ec31107ee31f2704c23912e1381e4128a44927f24fc5204e03876220f249fcdfb127e290c50a8a1706ba0d8470189fb148617b431a89d1132a254c5d8885110a628fc3c2866901ce17342e9860d107a20e41d883b30e92360452287a50f421e5c5238a49149612fc37c88030e7e3816299830e9c070fe41fd85ed0c6a27444ca89531c0320f441c83b1076636026ffc3af034610ca6fec9d30016003c006892e927f285449f8dfb949a37a640c8a44927f290c31a89d1132a254c2f6883d10722e8c6d883ab07620ecc3a48a391bf62ec44288853147e1e143348dfd148a03ec3d287a10f2e291c5248a4b0df21cfc4018bf7178637a207dc5ed0c6a2cdc457806b1b9e2d3c476893f0006001c3aa87510a5614bc17887a70d0e16b43768d7f01f537f631a88390bda36c441e83ab07620ecc5d18a391bf6214c33488510f0a27444ca89531b020acc3d287a1058a1e5c5238a49149637f45da8a349bfb1d241c38a450df21b6410f8741100a0a741404d819b6222bc6f588cf0a5636026fdc7490bda18d44e8899512a60e1c1ef83fb07f22cdc5a784790eaa1d44295852f1496292434086870b4e21340ca880f0b3a371422b81c5060a0bfc14087410f56291c3768d7f0d9137e631a8ab682fb05f404c812e9bef00fc07f4df5830205e407f4923830a198459b46418c82226c4914df3801a240a6f8c00d128915be31c856e81af171c2e0809b01ad37be04985a10b8537ae5a78deb166d37b6182880c9bd7199c6d88551188318e462086849bd314341874de78b4202642e14de582f21a0a396c72d04d920ce30d870710652ebe3358bae9bc7155c2e04de18cd62f3a6d8c6671b6137364578dcd166d20864108a3c9bbf292c3c78a469bbb29243c48a4a9bb71c0c5e14dd99b8a169a6ebc60d0b9a031c0738c53146937565278dd3903e29126e7c5ed115e2cdc6cb8dcf1ba337142d44dcf815a02a46e6cc3108f2223a6e5c4b70dc137263cc8aec9b8f317c29685aa9b8b166c2ce888e9b8722bc59b88b3112630c46cb84789b83074c1404dbf953e0f845364dbd8cc631a26ddcdb90ba52ee63068bb89b73087c25f8daa9b6f04a43154db585760b141194db388ca205223cc59b08f2169a626c3371a56313406c4db18aa21a02474c12f11d209b26d7cafb0f122be26d6c2750e8136ae007800b007136a601f823681f703ec11b45258e62149439a4da7807e135a6d2c5730fb9368e15581ec9b431a943538b389b3f1e844284d9d8f561b5a6cdcaeb0f1e2bba6ccc2df0fc1365e31b8633169d36563c78b409b27166c2ce888a9b2318cc2b74d8f8aea) (q (ReplayFast.packedGroup 6 0x3d7e3da85669ebb163c30786969eb71c147acc2170db13d5e20a885a9eab219c3e4841310b1275e4eb800d0016003c4a54f53907a3d4633c84329e9f2a745428cb914d53d362c7887d0d413d2e772831311252fce02b89390eb1273e1fb8b4117e60cd2496c9cf001a003c005892c9e93068431b86829e8f1e1c5244f45959e387453a4e6f85d622c24aac9551cdd27964aa89e48eef25543bb4e8792aa3a1a6dcc9551b7136ae4aa8daa9b7725546dd49c792aa271a03ac95500e926ae4aa89aa80e72554039403792aa00da03bc95500ed00e64aa8038934725544d1403b92aa00ea4b3c95512cd1df64aa877c96a725545a94d3192aa34c260dc95518351dce4aa877287a325541e84b5792aa2d5a02fc95500bd1da64aa87689e8705bc0b183a49e830b7c12e4f3f82c2051279ec28705613cee14f82809cc3153c7304f398392082a79bc6630d013cd62c7870309ed3cce2e285550b853cc61b5840519b93cbe1b5834c9dc703bc1a44e9b8f823a6a6d3c03f1b4e3b8c2694f2d8f561cfa795c18d01e51f9e3f3869c9e531c145e44f278f0a2fa2792c4c30ba53c8e41483849e4303bc1a74ec99d92089278fc1450c553b2616c8ec89e3b115422887ff10fd3c6e3cc88509e3315a478bc2df100d3c562c388029e2715442bd4f11913e0102787c41b10b53c3631a8cc49e170fc44584f0990c6216a783c63518c53c1628987af0e7d3c0e2cc88149e0318d441e4eff8b32171268ccd1910793bf63e1886082f305e40bd88529df70b341864ef988363bde43087e910b53bd61b680e717953bce20d88609de30d3c1b680f29ddf0b5c1124eed86da06f42284eeb83e60d3a774c347069e039c1c24ee790da104442c497585860adc218495592ea2552772c3150b3a2052771c54d0af53b860d18c731dbf1a1c2a7857892eb209c4ba4edd90d63b6e3d688569db3222442d4ed785da15d43f04ed5883a0e8236fc2170dbd3b4e0d084329da31eb44444ecf8e0a1b62766c27d075138ee71d80409d9715543634ec985a21d02763c2db08512d5613e8b549d8b035419b449d8cd612742e04e999d32214a761c3ed1711181e30385cc9d831e7c4574ebf8ac21b8275ec3ff066e060c4294ebb87fe033419b4c0190e630024b6c63d1071186630c896c88c311842804de58cca379275cc0d50b8523f644d88fd07713ade0a0862f0e7a0ea275ac81f0efd3ace205885a9d630eec1d04eaf859e0232693c3fb1a4d3ab62ed8c5e9d5710d40a984309d53219442b45298a4e14a46314ea79d4a10cc0aa815118bd3a960ad815718bd3a8e3ca8667109d34ae1728d2b0fbd2eb63358bac9d430bec16e4e9f842a10341a64e9d87fa34ac4284e9b84fa1d0274ccbb3112d3a5e3d58dda833f15e40cf86869d2b064408e4e938f1e1f7a748c4a118f53a3e2ee8c669d1b06343154e8b831e1092744c08b0316216a743c7670eca017a742c1ff0d4a0ce4741c0d311253a0602d80590f0139fe38a84fc9673128c2528b389cfb163c27d4e7b88da132273cc3a305420ea215ec2bd039209aa73bc2ed0de61f8273ac3b7033a10da739c3371cbe0fac45746418a52190249fc83b10720edc1da8529127d39c620d83a093d327a4006800b128d39be315862f02de14dc02f4e6d80662d3c7314e6b902a0cdc19a86a5019203345b14e698f8e2182733c86f10b539960c680f09cc71554730c185166d397e19b82c3067112662cf84990b893976389804709f12d363518b4c93cb0034007803692db06f409346598f561b62178c64713ca1962106c2f1041919664b686589cb716343504e59860a115a72bc09f004939562fe8da69ca70c1440444a989521712728c3910e522142727c63f0c7a35aa726c8c702f939262ed8e2e9c8706f434d4e2d8ab60302715c4dd08da123a714c4710ac21302709c91d0085384604380850fc11de61fc8e008eef1ddc3bc4c71837a18246384e0f806600bc2e24e098f12214200dc89f003524fe0218057124121e63048d8281af179406b42918aa2155426a42358c0a2cfa07dc93f1486375407d823510f228e41488ba29c07363451c4dd78d8e203c2e042359baa29444e8899512a6290c52582350cd2199c6eb8e011b1d2f4e5e987e29c031e5c4284dd78cce19a44e8899512a60fe46c7c8af1b0b23944e98c311adf18e43aa883893a718ec442c3b3107908d6528823510a517e62ba85f91b1e15bc342863b1c5508d6528884f14a20fdc51a83df142a290c6ea80fb127e20d44428a4b046a274c51f8d851ade27ea6c2c36f047135be2fc8d6e9b031d5c17487e293a7177c1fc83fb132a27443ca88af12a623944e94d6f8f1e291c3c285750dea00fc26a84971ade29124e9cccf0ade30c2472c3b105831d5c41d42359476214c1ef83f7146a0dbc11a884e852318d4709423593a625543c2878f148e1c1c36c86d7043e088425884b51c5a00e207dcdd5106a29444e8899512a6290c50a893f149a220c43f842d0fae08d470186690cce198c51f80fb147621441488a35142e0c4419b8bb51a56385406381f7166e22bc4768e290b9a23944fd82c10c0628f2472c8d70dee007c4da42918bee198c51f86670cd210b44e8899512a60a443cc87a5166e22bc47288ed1c5236044fd8d85147a18d47004d818dee17dc1b0803f046e1b1426984d50a4e) (ReplayFast.packedGroup 6 0x2d7406a857508f622bc26a88a703f6228402045e7946a147c42b8de9149a08045258a4f07be27444a9888914722c9433a814f146e107c20e8dfd1c4e39342659029092e12fc2b08a3f0bca306423d883f208a226c11682ed11a60df40268435032a179c4158723182e27ec3088f7e8bcf37a452685e5104a179c51e8c170b3202c406a85c4907f3a9c41f8a3d104a3fda23dc57109a2291423d8e46a08b28546f48a4d0bca27444a98995114e228452288250dfe28f436c8c1703e6010419a84d308ee3d2a60cc3b505d610c241fc3b71f7620fa2f3cde9149a17944e88953104a1bfc51e8a150b323eb475382ed0b8a179c21a843101aa02c41da8c18a05337a45268a4b13a2254c36b86e103e60cd419d88130626031c2e98a3f0bca0b0452288250dfe28f450a8fb11f5a0bb4453823311b2007a726ca3b096a1b5c37e8a449c4f37a452686e30de21b5c25a8a3a8a3f08045258a4f05b6147c20a8dfd0f86158c5249029185924ee0de869e8a3f37a45268201149e2c9451c82db0f0a292c1ef89d112a6053c51b841f1bfa1f0c3e38a49148e2cbc3a58c2d0d461b247d4883b0fba1cc4397815b0a3e0af445b8c30829f0ebc1888ba31f3223945da8393072214c40a7874b186225d40e48e268403293c1ef8de9149a27444a9820105b61ee46fe8415083e108c51c8a37146a0ebc1888b2517463e6470a8393066e14c40a787a99c9a30c2100ca4f07be215c4368a390402107c21187a88403293c42b886d127608046fe4ee1948637a452685d50bf625c42fb85cd13f6172c51d80e5096637f249dca3907be108420e87a9946a28dc18883af17460e4c3188129208908062a4885710da28e44358a430fae293c42583df1bd229344e88953132a29144128a3d0c6a2e8c51b841b146a2c9482e8a491f6220f441c829b0ea230c44538b4f122a24ec48f8ee1101e204c2cd8d93066a140410081c9040a1ea439a4ee1917a17b42d385a920be001423b8ee1015d417e7a58335066e205404981cd111541763ad90489aa7354c524505b968a29026a9cd53148141663dc8856a0af1c5c4065055882a104c6fe50538b32310a828c0eb00e5413e4468a4ea09b0644052504b87f23e6a824cd5b1481411e7cc8a38a08b18ac5205043968228da820c55b1c0940fe5a08a34a07b0fdc51a503b81ba01ca81cc0fb146d40de14e8308a06b2f8c51a5033842a3072818c21304bd40be075813f014940b611086d8a057207452250298c62409e3138a40a04b33ec5244de9903a37a2811cc2d1491408651b83111469407e29b8518a03b18bc31381630289406e02c865ea033028c0a2501780da216c7fa8856a02b0d541f08dfea02701b400589e49e8f292c7a38a469bf337e456d5011a01a18bc3138163201f14f432f500d8ab614cc185500b87ae18bc31381630a82197a804c0e50b99401e10a834696a701b413e8b52a00b108442c50038f86215a42cc7c510b1400616d87ce9fff12cc2e54ffd80da0034007800b12913fee2648ff989f213ec29d84929fef1d2439f898e9feb06445b84ff3808e098a7f8c04704c13fbe16c8070939f03bc2e6407180da01c23e6c311139d1f2e3e5807d0f99389665e8e249e9720447a54f798dda2db259cc033167135fe0188d7e9c43140c7bc4d91810638826c5c9771b1517ae2f58d90936b1bdc4da4c578d46315a7adc7b71eb539860438e609cc700cc7314fed8f7a1b8274fc36b1d3d37061688dc09f7f15847df4f3b83a23cea732c0a31cc93fae27c855d09f93cae036800d0016003c48b4dab80da0034005800f1299300e6018966977f028c795496780da002c007800d12cd27b60368bbe80e300346d5406f958a2c7c6de8ad680db01c4036806f13da37f27f4c31119813ef61fb8bb49d233d9c7de46e78dce3a427f3c66318c13f9620d83469fc7039c1b4834a9fc31e1c3ee4fdf901e16a27eec60d09f93f6e3338bce9fb30a5c14982329faf07440f74fd584fe1d027e9cceb08b53f4610883469f9f00440624c5387c2314a7e6c3790c2602fc6a34fcb881621627e4c0cd01fd3f1e2088c1c804b004c0124fc58e021b5a7e1c5310a561a1a7e0c66907e2214a6dec5d71b793efe23884c29f7b1e5c3f04fbb82aa10ca7dcc01102893ede42981810b853ed643e8d5c9f671e1464e4fb1876e18fc41e4faf876a20ec14a84369f5b18f423d85a69f570d5c19d4e6f85ca39ba7d4c75705d61f7a7d3c7971a913e9644e89310ce10b061da82c09f471d5c41d8fa185261f7a6f1c5591bc53e7e413871c9f3b0fbc7cdc7a510a13e661d7883a9f2f0ed4218454f8a9e15643ee4f958a2a189a598c6ff16613e4e4118dfc9f2313fc3134f8f83321a0a7c6c29508613e2e1a7824906913e260a183a69f0f18d46164f85828618b27c1cd0704450b8e2ed8efe83eb0b8c0fa82369f03209c6fe4f7f824e049404f80f49a07125c681884e9efb20a46fe4e7b89f639ec27e4f7b80d623841044f798eca12147bbc73f0aca11ca7bac4051eea057c5a14f75904e01642028365064a0d1c1d083a303a605740f7823b08a13dce1d78a529ee30c1c40245bd902616f27b7c34b1dde0d227b6c01301853dae13f87449ed30f0c1e2805e96a31cdc1568b5116a53d9e15c8e009ecb20e441e8755076630c27b1c13f0c553d862a2816f00bd)))) (q (q (ReplayFast.packedGroup 6 0x1f6c104826d0d9220441c8507587c241d213dc27b0019426e37086d90dfa130284cc21f04221c8284bc7fd0d3542561df83bd00bd424e37e8c02a1230f241e3805ea11f10141a3508d94420d74546508b90a22ecc6124f8d85363e32844c39f204d421e3d787b100152d4651386ed15ed01b60368b509ec301b47b0495580da25524f2c06d13c91dde03687769d0f01b47434db980da36e26ddc06d1b75271e03689c6935701b44d5400d80da0032005c06d0015003e036800e8efb01b43be457780da15da698c06d1a61302e0368c0a983701b460d477380da1dca1e8c06d07a12d5e0368b56809301b4024404b80da012a5b8c06d16e1017e036805ea10b0a6c47e50839bd24206526882715f9166e2cd859d16c541fe03683a1074609dc09d805ea0fb1c0c3da84b50db5193e03680710016003c006803b0db5192e036864f0c96017a641c5e5190541ee1b882389be301b40078df0a0f32c641f68a98a0ef297c0ff8aeaa0eb0d5c0a74f6980da3da2839c16f07b141c615782ad064941be1f0814e8ed301b43b48740a0db172c2e9860d01e11f9e3f287e69be701b40078df29feb01b41a586dd1fea1b62835c56320d318bc2e9862720cf058c7135065813e03c2831c41d07420b54430506185b2088a82fc0130022124c02e81f08caf01b432a865700bd41767a588a68bbf177c614505b8e8a1cfc16a8280a09301b4006800b001e165a822c3e120530d5c642502785a60a02377c1ff0dde1b2a28bc56108e2145a80cc6490c55144600a851105053fde036850d00be04ae32481350c5502ae5a7888f015604ac04e4b7f8e162dfa7f8c0ed069d3d7e0ee89b09e8f004c0794ee18f922182726c69b0d3a18140604e27831a40625efcdd317bd372e25f85871ebd2f7e5928a4f17be1d2441c86311b9615848134dcb812a29441ef88511b96292478d8a4717be1e1436b86ad1489372e5278bdf0e9220e4318905b16492f7e04a8a5107be21443c28b2517be41245244bdf948229146f4809514a20f7c428878914963c6c5238785164a209437c86d717ee12d425d85610aba28fc5ef86271006372c2218882964b025452883df1c4e1d246e98a4f10a21e145928dfd1c9a0b4c5258741198f1d2c5244b25812a29446638de907be374c52088510f0a381c4158e270e922f6c51f8675164a06440c785d30c5e18ac7df84710a6e197c28c802902da1d04817892f04fe074451b86bd0dfe03ea713ccc71c0e28f44468dd4998f381c04a8a5107be37a45208ee11ba6293c415885110721e14318862b031e37f44f682d3198e1d047138ddc9dc3374c3a48a411486381c04a8a5107be27444ca8a4f10a22ecc42987851c4e292c3a5879714921d041698dfd02e6063c44e862b1262372c3374e279bd2025452883df10a21e14703882b1482290c5928e4d0322063c713862b0ba6372c51f4e4d9bd2025452883df10a21e14703882b1bfa27b4169874114923c6c5238e3b8df21b62713c06d00f2063c317862b1f7e11c432480290c8a1be428c805f0d7a1d0413b8f3a9aa7055c5a74b259c0e2c9451f8d5317b6290c5208dcb0c56063c6fe89ed05a6291404a8a5107be331c3a08a491e36291c37e86d8998f331c35686d9148d372e0368de9149a28f42ed809514a20f7c52089d112a6265431886490c8e1914631805f149e0a2442888391766214c41e852f0cda3a946188057115e24e43cb87a10eb1354e04a8fb314a1348e09d83a697b702545ed8a509a1709dc3a04b259a162c94302809514a20f7c6fe81910ba6303c25b84db09ca291c647809514a20f7c78d8a491bd2291440f8cc70d7a1d0479d8b890812292c4418802964b342c5928dfc9a17025452883df05b60b5c1698dcb148e3c6c5248741148a331e04a8a5107be3c6c524875b182f2e245254b258322173241fc0e717f1179e3cc8a488b5f1c5c7f8451f86b628d223dc18f0c55092e68580ae8403011c12c40959ba602520bfc423084237f204aca4f0402292c04a841b084610442108a371bfa28e47cc8ba30e96354a04ac201146a147c1258095146e107c20e8dfd1c0e01b46f48a371962292c527882b02fe30b45248a41168a144c3248e870e7d05fe5238a4b0c6229043138b4509fe29247a3874b0d461cba04ac0950496291c51a851f10ae08045258a4f07be27444a98995062223940a78bb5066e28e4103886f082a104c5218dfd1dc236144e98549148a22bc4128183019a28f431a8e24812b092c5238a350a3e215c6f48a4d0402292c52783df13a2254c592835b10de1054205841313f6290c6fe8a371b0a152418888e5148a209451e8635012a30b441c8a3f14921d24691817e812b254c4e88d851bd229344ca86350b323ab46168839102a29243a486a50d4e1d044458265012905fe45b83111bd229344e889950b96174c3068603018e28ec51e833d198e18d4103820504da31dc457817f0731092e51a851f10ae37a452682011496293c1ef89d112a6179c43784150816104c21f8445148637f451b8ee11b0a274c713831111ca20fc50b835906b627ec23d86d704961bfc2e58603105511ee24b84b5147615d423d424b8dae1b8437f81f3049620ac19e8f7f018e16bc08e447b93a2254c23d8e3b09a920fe1888e270a9227444a98995176a0cdc0f986e1092e12fc25a8a3f1476) (q (ReplayFast.packedGroup 6 0x29ea275c4ed09d61a5a905ca7b07ce2a4a8a8ca8315360f9c8a851f58016051270eca85163628c45358a9d06b20f8470e51bb8a82189a89cc6b1227145b68b6878f0f122c0a8b6cb050f322c3289cd1390b6246ec8fa920b22da44e42a08631092a1c5440b91b8a41f15042d88492a2db1ac48b6520d85a60b341585207952e1d2c54c516da37647d490591390c6245b4903864d2371482e2378745073e18ba903d1390a82125427691f508da18c423a92070c8e48262e58b2123fd481e89c916d240b18c48dc52038f0a48064288b00a3ff470c566516da2da16c489c51fb84ee1d128b6d1390a82125438191bb23ea11bc236918323f60f7c317839f169645b28fec567001d47ee20e841f001e1ee42b351f5a27216c48fa51f98bce21428fbc5cb16e2215a6a6c7c31a9947d689c86b10b2547ce8b982770e821d1428987d2a3e3064480951ef8702116a8f6cb0f145e2c1c58a919314d147ae532874b14cd47a613b82b0a2c32c3c5178b07162a458454d51bb8d6246ea8f3ca3d149a47968de8a3ea3c7315453a51e186b22d6a8dac0130a2a46d28efc64900bd47768118a4aa3b728d42f38b40a39301ec8e451d994ea03444ff51d7a2c6292a8eac2db10ad474e0ea8074a3a317d42ed8a069ac709d46b1800ca39f06440c780a500e547361d78a389c3b2a145358b091c3a28c28e5ca7b17462a4a8ddd1390b6246ea86dc2db21b5472603e842aa38f003c8e2c00d001624428e1cc63157547068bf8838a37744e41eb91bb0b2546fe5628ad7163646f62cc85db0b4d46ee00991b5a36a18ba8dcd17f236f20e457f51b582c6063c0a2462d873e18b28d9cb45001546c6530835b141546be16d873ea35b2c445358b09193e28c268fc83d0c6a347a8d5ca37146a292451e9191148d46a62f285db154137766ee8a50891b14d4237848ca33717348cd85caa34f389c31451a590a229427a2ca5b1e8a28828d1caef15d62bb452f91931449468603e8424a33f220c404871a8bcf179c523519da026466e07684b90075466605180f2a32f1e6458451958016005a8c9c1ff169945960509164a3230c442cc8cc0a31f2bfc4c7918d9576462e4468ae8a27f44fc58d5189814639948b28126a30f263c41d5185955617c455f518389d614ec24a43d980b601741ec518183be0ac28bfc98f15fd45f613c81d4a2f7107420f800ca2f3214c58051779e362be28bac85310a2450c3c79144a2e70b6c1698740a2e321f44045151a2a22c728b7cf99153d45b68a78b00a2d7063c314516988461084006516781f629ea8b2c15f0289313e56c8b0b189e2aca8b1ca47147e29243738a3aa2c30bb43c3915f8e961f7a8aecac10b322b4a8adcb1b162e2c445188a6b16121e1c8acc6a31ef141de83b8a24a16f104485b515794ea166453944dd89da13742e55135a26a2aea8aacaf9159a2bdc55391538942315a8a8cb0f1e362c1a8a7c851229b2be43cc8af6a29721ac34b5149963e2b5c3318af2a28f44dc566514595d6198c567514396322b4c3318aeea2832be43518af6a2731ac489c513f962a2c3c5618f8715e144f67b587cb0acd44e689c882917bd44ee56a866315e144e61eb8626a26f198c57451358c6a2ba2899d133226a28142f18ab8a26b175c2ee8a08a2672b2c55a85ef140d44c65238a3f149a292c5248bb7147544be5218a4f149629247c38a3ca25b189c2b188569cd718d454843c98792017a6d0ce6b102a0ff46d0512b853622c2894c05f0a1a26aa893c7410ebe34c4892cf691a45448e0c8818d0751448616b8428a23f063405180f4927721f449d511d87e60fd459b511b83d20dd419251198f0e1a8c37286c6a22f07f43ce86c8a1b3003486c4e5b90fa396a88ac40d08b1444e183870504c14446404880305920a743888308a21f11fc27b910d8a6611ca885c1db206130162c78c04a1cf084c87351098dae1b8437f8222a20f03ac2e951058de20bb4628510383ca0c92880c0e5202543fe37f86d89af70d746bd50fd87ae13da87dc0df070943e62118860a1ef0d1437050f581ce0db41a650f38842108c00750f185f60962877c2111e4143b621180e306993b3e3d98ecea1d712f401d4a038bea17c45014f2188463c82874c4bf0aee105c20c8966a1cf1bfc36e50e58dc21ed43db800ca1a712fc207840d21a5438e25e86e0a1c30dac5cd50df880a0e8a86ec21906d61c147fa8cdaa1b70b3440450d98016003c4a1401d911611dc00e50d781da174a86ac40f13da0d9420690130695434e00690c4a1a31f043df9012a19f1ed43db9012a19b202c40182a90611432e3d9886d10b9432628a905aa18f0d9c66e50c5897a12fc005803aa187059c04550c1801e002c00689509b7708846dd50bf8a06159c29d84729b6f2e8c1c986311b6d0c36130825f054a0c3285ec367200d42ee1b0803f01f942e636c8221180542de44488568d2b048c08e815d03861a5442b50b5904e2c02859c2fd100d42c6165808c9d831e8476050af86da2f2a63ac5e10cc618d441e8c75176142b63ff87f1056142ae1e683cb00bd42a60f981ff1fc62982853c62b0c4e04ec286805ea14b0fb43608850a1470f1c69750a1a14228041ab89fca1430d7c1ad8a5496931bcc3ee439587320e5418b831907660ec45a4509f871a1cc284ec04909e91f6e21882e505da) (ReplayFast.packedGroup 6 0x124c009849509da460c1eb8e2b0c6244e423a900b0c5e192469b930f10be05140c3869f10de46fc94c8afc90bf44e4979854125fa1ac4249900b1c5634dc987864907ae18bc31884750282217c38e805f23fe17744158f6903ca0de419280a72429217e977886b10be003a69bd2f30a824bf43588493201619241eb862f0026125427784ed230638ac31884751a6e389c0a285cb00f6061c34f915113024ab28a8d1510e3a47fc4408c070bb94546580887d2536454269bd2f30a824bf4358900b0c92017c1eb863123f646e498992f30a824bf4358900b092a13b48c1863108ea34dc49d93158bba47fa69bd2fd25e6150435884950e2e0f5c249900b0c92017c8fd862f0282005427691831c5644e45808a451ed20e8414f92eb1a6e1fa434f808b229e0da41a35313a5e6150497e86b1092a13b471585caa5d74bac112499b933636fa1bec04d06f93966324868d0d16396402f531194422b3c5688a5b03fe2e9a94dd1bf25334a6c5d19298a61f216c986c68b0b954c2e34884569d872c7c58b8a9d16123b0c53551fd943e07fc52c4d378c5e05048fe93051a6e003a984c87d060a425422b8453037a0e02983cba70d9a128455553058b0e159a8fec80105f247f2977c7b910ba1ff42b352dfa5de4b7a981d2951e5a2c7a383c305212a0ac237dc6fb0e0e1252386c70d0e2a1252980c57515614bfe84a83a4a5db29e45d18a90a5d70b44976528d964244fc94692eb185a3c1a97ec5b125e54bee52f863514b14be69618aeca5ef0e841648452a5034254940805ea5eb0bfc22b52f3a41e11bc313526f86d649bc60e5179a416451c8bc521b860e0dac2285097a12e1a6290bcaa10bee2ae2908cf1d24361c1458092172421486e38f830708a20dac90d52f185a20b5437052ef909e214c3cc92cca5db0b2c15852eb95824b1c8de8ad2a50309bc94052e995262f8c53052e78be22a92972caab157e2c0c568918518dd2cb6596835706b2286a971c29d07414b8613783a0a5bf2a5c5f18a648bbf1b2c40785dea5bb213436652db8c4e18ac29a813b00bd4266371827325a20e840f99099077a4b66528916d10a24b345d392d794ca0fb454b4e3d8e061c1471e52d58756461a969d17d043a0032968c27303a941e683c8a66a59f31e496552cd952a0fb453152cb95522a2461d8a56a5933474616874b02b61f7c398873305261aa445152c7a53e2b02962c27f0751453e5308a9307da453a8a9cb1f16122b5c588915315614b0e31a8abea583453442752bf8f32315295ecaed18aa2b4295dc00d043645f295ccb2115fe2b3489a91c2a56f050431452b5a2fa083c8e2521595fa2aec56685db242949665828abd1606496461652b39a3a2c128bed17d00194ac63d69128a55f3dac03b92ad8e7e495c3e952ab84420d1a954ca37254f292c5238d951469469e8d385cc86a7289c549835314c14a9654a83e114c54a8e92c8abca543498c56b529f962e18d45775259a4b22c22434c86910b5483e358920ea53b1e4c457529b94e646f453a5299951646f454651e5a3ca28f294bcaa515962bac63c8aeca52b4a4441e52938b9621842b284c2991b2c2456b8b1715e632345585291a39a28da947c0e320254a3656291bd15ad4a2e41e8839197e1d2c5408ba3153149b66458a38962703446b94ab396262c2c5198ab314da2b64351926c92571e643518c57133e213c01982c30aaa0614454892b0cde2f7451d4107868e041c1a74f0796222b445768f07157d49de03890130699262e58e89f713162a1c58c9277163d331e6638a4a9b7f36fc5434c4f96262c2c3518c4ea5132a1453c863514e544ee89d8b1ca50f06342e9524b831a18a28f1d24b109d3cb67968c8b23c629e2942c62b244a061c3f487eb0d39095678e825508ad4a0e138928185ee0ac293fc31124630d64918527d84f6474a93dc27b03a93cbe01b80391e5d49e653c866314e949de54f907514d9474e3a08fef23a61f4a8e8ca3b1486323452342958fc20a543ee45dda3a22b5456185dd141d47468e88ab50bd2281293ac39707260afc136527394ae299c5318a65176e296a938c7ad10b934ee0b08d3aa4df091c22849c1a4be473468e89c086fb0df408e526d89421bba935ca7514b62a341f08f44829f277c4b28a7315822964545925b029d49a610d834ea4cf2bb45a68aeaa49b1d04926828180b204e403a8280a4cb32f44f35263959618d455a526188a6115c1bd8cf0a4bf2a641f08a66a4b7496c52c525d81a62ce204fc09f006d496e1f08a8aa4b318d457552578e7e0b543a252558f0a494e580925194f6493e5a08a60a49b47d4921805ea49749243c78a6713262a02924ca7d1326298a923c20f03a949160ec81d4a4871f14920c2710e8148fe09f8072a47b45b4427520fa41e189c1eb923b9052291291cc8610c4e48de2b18cb2a46b29bc1f68a52a46706d47a6523187ee2d6a917c27b0e8148b613a8744a457004482d52298c56489609a813f244a017a913c1390c5543ee1a7834721f600da796ca9f151a31545484e3d9c7a3cb438f52259b5a01ca911c349068e00dc10d9012a4430ddc092521f87ee296290ec82301f5465e8cb884ea437484458052198f6e0bfc8b85211a42245e290bc365207148562d58599159917be5788a0f0bde2b0a909ca8507ee29aa908ca6107ee))) (q (ReplayFast.packedGroup 6 0x1e143a08277166b262c8534ab390a21b341ef81ff069e252a517d1731a25262e32291de8d6b209435a49598c1224ea35ac70f0d6a3c1447984ef028218bc7df85cb1257174c072862291e745cc34646b59e0a1ad41ef917310a213bc3c2819111331cfc418cfbf0ba51ad634684ef02823adc80c8e7922511a363d88b5289df003c8098f2488df101c97a410d904a0432135c7a5115d043638786e3021a13bc4138a5104d6043438787110dc61a345838a2f161e327c5348405161e2c1c237899f092e07cc2e590f50c451a36135810d0e1e1c4415086e30d1a189c7df86b50b96174c07386228d6b1b8c086870f0e2246b4150826b0d1a18ac3138fbf16be172c2e98623021e1acc08986b51e3a0eac84a839d107a142401b81d503e64a8c418899f25851ad60a08407073e08a435a487b8a1e01da358c50f001d1a3635884051af2188c34685ca90d3017480d46b18c621c1c8d6883d23f20f7c1d583a302c6197c02e851d0d611c1e90b85ed25cd1ac61ef8631107a0eac1d089590746050431281430d62341c8be8549148e20c452483df0c6220f41d583a104ca1e643518c57133e213c39a8033092e47f4161866908ce1c1c2e94831944a2bb464f8a5e8d630a0c03a84730d1b125c5238c57149109ae371870f021a09ac277c82714a213bc523868d161e44ec67d468d948e28fc346884d0f324b92346cc55252d09ae086870f0e221b8c358862709fe3efc41383870ba6172c2ea862301ce29448fc92cd235a4b7c426818525ae1a8c9658c57133e1cd43978033093e126c83b91fd05860724147826b173e23ac035868d11311ac6086870f0e220a84371882714a2220c358883107be47e2418cd6707460e840b1865f00ba14f488882d50506341c77446b18d622c1c5178b0f193e29a2358cd670c6246b48fc92df149220e41ef92cd109a061435192cb0d621d444cf8033092e127c24d907723fa0b0c2e985f70e0f2e7c64983a30742189413284730e6a00dc28081c512362274004868d9dca2752326c62f0a6e3da4262c3a3074e0b4c141410d898a1c3c388810d0d1a3ed42c6862b0276193402f468d898a1c3c37188270c4e13fc2db8675070e1a3452846fb92563c6a346ca49148e3c6c3cc892b0d46213c03089f50e5e1a8c4cf8c570e6a1d4c2aa82bd0cde23cc475410d898a1c3c388868d104e0432377c3b51c95043627783df021a1bbc526410d8dc62acc62781f302191bbe37191f90dde04340f98a47133e2b44972884d260d04361a3834f070a044c08690968ddf47e496f92cd109a4c4498392cf1556299454b90a517b91a3641384c50c56050438786271f7e2d7c38886e30ba6172c304838501e21acc34681f3068e0e7c20b86b583aa404c28780368d1b29442d8ca49133e291a1eec2ab07b91316322864900be1c4426285b10c9b209c37d830510fa425498484571dda06d473c83a1233209cc14f92eb069d16c641386450c92017c38787110b62172c7df864d0d661c1a2d8c6450c92017c182887d212a39643468609080a47ba262c6750e1e1c4437184c5139227d45848b1114622c7c5588a9d0d46465c8a985b718ae445c78d849f07e2225a262c6e305421c4438786450c92017c2d88827147e1ad424b84c5098e005403e82250df61bbc1a780c721060b8c51e46b58c6228fc41e83ab0df61ad2377ca491566179c8fc92cf25991ad673c83a1028618940a0829f08e60e84139826f25d624f448b8077126a240c87d86a309421bbc4eb45b1904e1c3c322864900be18c42d88fbf0d6a1bee1ef84ee8d6b1934688883c8d63315c96691f88c9b18bc0a1827304de00ec25c84ec8b631914324805f0e220a842e585d30d161a2430485b10322436c214901301da0d1435992d1167600da2d8c3850c6239e40a186251cca0d1c2398037185e341a277d1f914a111be5838c57161d0a8697985410e1a0a842d886fa85434bcc2a0863108ea13bc323864d08de0a8489c870d10b613bc43392f3108e19345ab8d0510c248dc3e38ef71dc21ad437e86ff005206fc00a84ed1e7913be89c870d0542341443092370f8e1b4442d8ef71dc24bcc31886b109de41a42d8883090bf42ac158483188ea2bf494691bf10de4a62277c62f0282471a276c00f028218ba150d2f30542193432385410c6211d4358846f9c561254276920885431c3497985410c6244e43588e2b1062483c009846f0c5e058c713814500be061c2e984ef166a2d2c71e878505420a7442f8643090221fc39184572606431c796898a90bf11d48c18495201613b434f91e7110211441bb931489df1504715846f0c5e058c7138013028a174c0c3863109de190c2408b0123721c1481c91792156451c90844ef88ea460c24a900b09da13bc381869f15fa47fc44091e524421772418d2f30b621ac497985411c561c34318847507ae125427687030b96402c8df864900be47ec8e048178b9618245eb470d8e1a205c97e86b125e615043868647092a13b4715863108ea4822386d2fd0d6244e442f870d10d2402a386cd3725fa4bcc2a086b1092a217c38c870d0926005400984ed23060f5c31891390dc6402c31786491c4e051403d8079030e4ab4112869f106221ec580834d239646b269bd2fd25e61504358885f0e1a0f5c318900b0c92017c8fd91b890bf4bf435892f30a82) (q (ReplayFast.packedGroup 6 0x41ec07680ef203a3efc2e586230cea37c44e489f516122c445588897093e315a6f8c3df1f1603bc07691dd1be218c43158e271e7e057493792069be320ec5258a49071637c22b5d16d12b626744ec8a8514e229f45408a7f176e1d2c42787dd234a15d42b8856b030a4b2415f88969c5738ac8b6903e9c5745b44ce89d9150a29c453e8a8114fe294c5db874b0fba213c8d285750ad60ffc1fe88969aff45b43908a4b149228dc07d8a47104a35fc30285cb092e44626bfca3d149e28fc2cc91a519820e2468e46fb9852209c37d489980e6253403a836524ed1bee37d8a4c89a7227449084d28df7043437d875b1e0a1c3c38886e3113105ee0c1817a9133226451b8e2b148e35fc50a4e4b894221445ee86cd07f20fec3538f7a9aff35fc3c28741104a38f451d8bdf147e28f4250834f018e0b8a71ec1d31d9135fe42883df07f60f9c4e88953147628e451f84a10bca2f746f08ce10d9a1a9406381f31afe0d34065836d13f538ae5238a15142e408481e8b5b1469226652388990b6e28dc07d867510f2285471587850e7e14547df90d70ba603bc91780369c5721447158a3a9c6b0d844fd4e2b87f20fec4e8899513f617f401f884f112e154424f84d49a2f07f471a48999a2e226453e4d17942e40fc3c2873f1f7e174c0638d73146922668108a171432294c0ff8339018e345c3c2889882f705ec07f44d389a61354293857a8df7209c37d4d3f87620ecc1c585251ad51c3650c835914a51abe357870c8df71b8c08687110e1e29444e88a371492291c07d86750df50436356810c9a33425486f4c93a2da21425a3c3bd168d11ae399873108d61a8c28089ef1ae9250e325862a922f2ac45508635154921ee43d862692072f7c77b47d38b022022086c81f0219092620c841700190436150810d04921f4c48b8c0d1206250a3e9cf6b04fe324c28685130fa5245e41382a1021a092448b8c0d12064abc68c850d0a2609fc3e9c1e10e82429c02f87d322e63d0a481c143189e2d7c31791f322e61434289805f1206002a68cc2a1125e303628a84730e7e159495649179926303448b4c939ed609fc0ea85130e820b643e94c0d97be313a48bc9170a263ddc03b4917a55a145401d807300ea00dc48b801723a6174c3c7827712a2429c62a898b13d109266148827049119360a1864d16bd2f562578472849304348b68c9d04912c1e325898b0e0d1f2e31586270276142402f424984922c1c58786a3021a2c5458d874b22da34fc1d083ab1a3916c6651862684931acc12485b10e2604348b687cb05421b8c4128bd50276050402f8c0d19260e840ea83ab03e6083c00685050c4e18c429e8567092e20f43668b08992704ec02f814104f200342828627131644ba606c13b00be05046278c0d07420eac6498b0916222c5c4a4850908e6125c63d4c939a32324c03a4d19992624d403b8017122e24f42778bb72181324e2848d18981b04ec02f828300ea142431384730c62125c8ee8b09073b2c4463d8b16849316c4389810d0542079c84c8e79028605044128c9307560e741de82a7181a092401c8e3d1d8608547154e3da2da38f410a92770a1e3462606d16d0f960b747158e3d1f160d1c4f2803706e2143c60680f29c7b214483c8d1d25ad324e73c814102861b8c1d0826504de38ac6498f8b13ca00dc28786270c624772649c14322da324c4274e2b96122c4458b8ab11ffa25245db850f181a2b5a649cce722da21440c28c93149237c63a58c2d0e6634de3188f90992727cc4bf8aad160a2c3400b8a670d46267c62b845d1dca127c5b14c4f82862d7c73c83a30c5e192c4c5816f0a6e197a4a2c265074116c608689450b6230d60a08bd59cf2313a4a2d16d193916c635985b09247262c68845b1821a1c8415086e3104a16c45838b1516362c3c8b08923128a2cf4627813b00be2f548be81f316992f56561857d0a0a189c89e898b092e12cc5ea4b3d877a341c968494595862cf462781430276251402f85090c4e11cc4c58497095e2f565908af1186a2b5259ec05d00b239e49408143167a2aca491c40523d916c6390916d05421b8c64e85b1189e04ec02f8923038a2f54006917d2576213c15981f31a0e456c50b92d9075620f468f88510c62468c0c28589192618145c393110cd634dc9598b029a6f1b344cf86c9006627c45158a6510223a144594c938d2e112c34c4bd5a2da15f42828547227a262c24b84b3148e315c95e4923a2da3274627892317a9313e4aa83a292470acc265916d028604ec03a805f08ba1474284862708e618c44c58497095e4a34523847d120e315c91e885113e226fc576892315a12f56627828317a916c6371916d193a1c843e582a1192609bc1d082a70b620b72688c69d09e21a6a649d16d193a39e40a18c4f04e607542d8c1f30b61313e1128b3d1e56003c8098df3127a0d3c3518f7913ad2cf659e8076821b0434614c82714a104360868b29904e2932481c19112052ace0058df0821b209c086490382da029235ac5991905043608688f31e0a1c3c38886e30d6a240c5948ab3028218ac4c582771cf23ecc3a04ab3801a003c00590c10bca24d2481c82512060504315862f0a1a2acc5274bd78f0a36b2559c631107a0eac5ef907e92073cac038800d001e404c00590c1120624d44a784a10b3230a433189e91566) (ReplayFast.packedGroup 6 0x29128a9c50d1ed544f657f88f3227244f489a883d0756429c8a9827f04fa24440a1862f17424134286816d00bd459e4a78635128d4136627904d001523ce28a8f0511e613b28b0c05b2251456602f8f6902da0c928a9d125074214341ef8c8f0e854546892850d0e894496892805ea27b44e459a48d38b1a234a89cc3c3060609dc888c1e5056143ee09d862aa1b7208c5264f0b87de3c2a002c005021a2bf2854c1f3068d42965d18a82800b04340028a44a147192c85340059052001284cc275230141e628a8bd488d33bd451b43c9a12a41fa196c46905730cb440a40518106021421a4005821a001457b40079046291a002c007021a001438f82b90eba0a8483c805110a60f7c1e483d1104641fc8b343c987be0f249055097801637ca83cc75d0a1a162c32885469f7714342c58546879341fc85183c88573001c08680050e3e132c3eb897313d626dc55d8aff05722ba489a85ed199e223441e884f179e1a0414d87a50a5641e215cc58f1e7a3eec15c8a929f77363453d885307be41fc7b48a448573163c79e82b89b6b274c6b54d138d0a24742bc4bf5a12a344a442c63f1109241e93289df0bda279a15ccbf5120d08ce6da885105720b0c1194f3d8ebe0a84469419f923a067a6ecc5790d0d35fe1b284b3095e43546bf4dcf8cce19a459b8b4f1aa718ec68ac3b7107924de41c8631214d248e7b4907e920f163c43e89070ec2394a483c05f0376248a469c75f0a1a1b06322854689d70edc7dd883c878f00cc01886ca800f0434002871f15ee289c0038051078e487453d43c78eba015413b83c716963e244888cf91e0a23cc1d3818f001901565ab90a680a31d7432388710b1e2124688869702ce185c3158627030e14341e8808a800f2bfc4158abb136e27ac4b986e3000e203c360805115d244d433386690bda223441e85a70b522cdc14d852f1aa5014636086a70d4a203c02a84eb00a11b0615987a510a20f7c1fc83ef07fa29ec5498a6107762d0c7ba8365028234c4782927689d715245d98de10ab215541ef8acd0d9a18140f981ff14c2172c7f885cd068e12bc01d80ef063a49ea02ac81102e605e40c2866d0306214456687850d82181479e833d152629841ae84330b960ebc2e684b3095e29ec076803704f6449a028c58f0cea2aec4db89eb12e6132c44b88b31152176c48689091126234c028805508fa16ac0548a0b0162185c49d8a9306ba3eba003cabb136e27ac4b9872509961f5c37184eb15d244d48a386630cce19a42f6888d107a0a6c48387a500d622cc59b8937121e1d64003852f1bb1241e4db89eb12e638fc36481fd2152373c50544eb8b1e13ac1ae83611526282c30b893a89d71b8c265897313d626dc55d8675120e21443d28bb30b1e3454486828913160b9c549887d124613ac0dd8d3100be3e5e286854685cf0b9c7cb4d1590a21e943c28bb30cea26dc4f58acd112e181479e81791a2a2a4c21a8a6110f2172c50584970bea1b2c117817a921b2aec4db89eb12e6176c486863d2386406e2978838920f21340c28e3f0d921b1c0fe85551cc6225c4838dc50bb62ce42518815012e317c80d85aa9e7b21f42c786051e7a1a5c3b0898aa0f3015c5a78921166e15e40bc8684a07f0a7c7eb503d8bda223431a8ccf1c1a421441e4f0b9f623c2a002c005021a2be268ac1ff0d96345419d490d8cda176c59b8b4f0b7318fc0fccea51079001e00381f9094e1b2a002c10d000a2bda292c52508ce129c28088e3121911a62aa85b908d2129a602c365068d00167bb8823021a289c7bb871f0dc620a42658004871321f418dc1bd1809001655d8aff136e27ac4b987992282213c62b9117193e38fc78d85551cc606144838dc511662054487800506362ce41c48f01112d001655d8aff000a025c25385b71d5a485480dc63d08f940660c3815d01153e462c786050d2d3dee15e87349eef04345224f438c863d7279ec87d0b1e1814729898b0d2d3c9620283a09e3b289c5b68a609ddb18042e54a03940628142fe8aa0900321f41b2858d1002161c85590d508a53ba686a83489cb3163402f49f986ba0d7c4fc410d903e0432727cd770e5e1a8c5548b05187e2baa6bbcb0d15da35dc3ee4e4ba4da28da715ca811682299a086c10d185137c631f863d186135fe4c49222981b18bc0b18e86821b04345944b7d81be00da086c82702191bee35286c68b7f47ac1ac8a2d0e9628aa2b5ca7d143229fc8ac8a52821b043437d86af0dc615ac6bf84cb0e2616fc51b88251be21ab43598c0d16f937c651e899512a627445278a4b147e37c42ed859907f20fec5d788e5115e393c7b24b7d9c9613962e984e50b9916fe5259021142e4a9c4ce89d914fa2864529878f1ef207fc7d38ebd109e1a9419c86cd0b7e15545be4d7f8ad61bec08686af0e4235fc72c86ad0d66303439086e31be20f7c7c58e4b1bbe08b41938e2b109d392e07680ef1c9600da761c513203938ae4e88995148e28ec7158a3e9d6f058c3174e598d5e1b8c5388a7d15021e3c41286ad0d6629cc60685f110a20f7c7c580c719c229d407680ef0b2e392e80e851324f935fe37d92a71afd38ae3358e4a9be3377c4284d7f821a28da643c5e50942321c670456b821a1bec3718d7f0e2638ac2b5871322da213c4288c8b104a475c1ef8f8b07f60fe48b686e30b6e))))) (q (q (q (ReplayFast.packedGroup 6 0x12479c717190a21a431880050f5a23cc3a092b11fae05b40b7832506d2472c70e48f3800a321476e816302da05bc49b919f1e0a23cc82689109dbb21a49584e39a11218ba642cedd000904363c987d91c722cda002c10d154a00121f5c35707d632126e8c5fb0bea2ae2691ca430bf627ea66bc2771f1124de13f8d22921b050c03b46019fce28fa135ccd714de2fac52942558a0a1424264409d8c2e0de405d81b91a8d001600291d68117010c3ee4005800a043404e8afb15ee1e3c0459147109d022e0868a45021a2bfc0028afb15ee1e3c04e8ae910fe022c57e871b0e3a1b8c42788510cd20f7c49b826b0c0247bc92883bb074633c412a426b95f61e3c57f884f15d226dc4f5897310fe2aec89a888d107a1d5c3aa83ab04d609544868a7a926f2ba4751878f136e27ac4b9842d0c1a20a46c18abb226a298444685ed107a3e9c67e8b410eaa42140ab8dd1166d243667883a291332f94584409d800a043457d8af70f1e213c0868a45021a001438e871b15fa022c44c8acd15ee2bec3c786e323e620a457b8afb0f1e2bf457f8acd141621441ef866d0cd62aec04e893714f61de4472890c926f0dd41dd8f7523da313c49b409d8b321e3c42883df13d625cc530925101a233f47d383bb07460b8c59c8129062a02a404e51f386ea1b8c41481bd0c2e011c55d8127024a176c2cc80a7018e16ac1718475092e214427a91f307be162412390ab08a1226657b8afb0f1e226442750f1a1e22aea44cc899148947be2e584af06d626247e88910913320a444c50f18bea282a44cc3750c0a2bdc57d878f085a21441ef90f123de49442e58989096612bc7e88898a3df0dd41dd91ed0746313c8f78324a1e321440c283df06ea18142db89b713d619d40de804710f20494530925101ca3e9c1dd83a3112e43c42a49012a1e30bec0de8047024e11442039164841f083c87851f38c2e0dd40de8047024e13d405d85690b121f8402f82df20793dde13f81d48117001408686e301162bec57b8a930f1e213c3c78ae915fe26dc4f589731f5221441f78d6f1b9d138631c88388117043491d8f77021a2bdc0028881021a2bf438d86e301162bec57f8a9314f61e3c5d191f30c622b34302869709c2172a8fcc9ff14022e8c508408b800a22040868afd0e361c743718afb15fe2a4c3c791f3159a18148f685cb1ffe138425784e50d2e1a7c0c4864901164ad48cb51f3957616642ed8baf1f52213c42883ef121947be09d80c2a3db07940ed898b0f962d7c48851e78c8a162434b51e58b3a02ba8a9c75f22a5477e0f781d122a142b618b888a9bb330c45a788af123e066c6ec427384e6077c8564005800a475e0868b00a3a70e441cb83e5025d46fe13b83a6a3730b24404519f9a4604ec8c5c2d3074545e61de9095131634ca6bfcd7f0b9545862cc8a58a273003c4f450c9a12a101c22b503d86ea079412c48e399f62be246dc8db11c60af615e8c3c9e5f208c5244e03834602ba002c10d154a00126dac36b1fa226247974aa590462912491caa30cc62a92095c823147d0016002812b021a4b02002c10d000a29122f5ce03146d001641480048103021c04089e109421352002c10d15fa0434415810d15fe248c095810d000a1c5c4b989eb136e2a9c55d8a7b10a636341ef920b1b6a2ba42f5903c9b6b36d479ec30706ea21f485584529b6b163479e4923800a250c095884f10a61e141ef91611245250e3b0913884d7199c33489d31b6a30c41358850926f030c192412b821a001438b822d0dc604ac8a089eb136e2bdc8a68aa715f22bfc4cf8c571e360b0c2aa8e630936061445988db11c6237c61e81c904120fdc15e8753051a20ea469c82914911fce3138fbf0b951fb65af805d07860794158827304de18ac31381410d62192e03b85188257043409587490fe21fcc3b08d3124762bfc55d918b13161a74138c15d0c5504ae49b810d04e22604095864b11a6250a095c10d148a24dc1388981021a04ac8a387ed0c56234e313850d00be04d409c908712211fb6002810d0e2e2bfc4c0812b226a472c1ba883d07561fb4915850d1f7e189402f816d1e5a02923f6c717130224440ed8f05064a130c0b687ec82570a84469898b00be04ac9138910825704ac843cf0517af2f5c0064f2d81c2188c2e54981802a43223f6c05f0a1a44a44c087850fda214431783df1c4e49842e98f2c985f06e43104bd78f6248ba42fc87d172909c649b810d000a2bfc42f923b021a2bfc1388a4490bf291442f8a7b060601640f28c2f1f2a45e454991bf19162f5c4884c2f8c6230bc8e5837510fa2e548d683252372030a42fc05900ba190c5c88f95250a05148439241236509c64348f95000a0c0c02e810d0e2e07948e9862b0c4e04fc289908723660c3c138885f233d474e8e9928922ce09d46d691c3248a1e1410883cb19ad474e0f28c2f238601d401151c383b209d4158517983ca0c0c02c805d06ea21f48559179235a4a0c19291b3018546fe3158b45027e002c8439240a37306d4348908722e146b61bd81bd08b5468e28a895ca32f268c07085cca30329f48becba3152945e643e81b5172945b65388ba3151144f609f8f0523e9008e2cb807300ee008c01c8ba304b20dd46d54937821a44f43b08aff0e9224da89ec10d000a44f48519139148944f60868005227a) (ReplayFast.packedGroup 6 0x6342724b838c621e1426586e3107a47d453d890987660ec441c8b8313d62bec95c8755114e242423e846508be1b1a8fac631107a0eac3e284e509ba41e480980eb031a01cc317850d0cbe47ce0b68a4523870dd40ed8324988745746218a6696b314345ac4ee7803a234c0028ee710c1076603983d503b2075412391c2a3db2f7c4305017882610547fe4f438602114277cc36b08a206241a44ee79112104c617c415238d234e002801d185e21bc469917f22823b9c57f4ef7a2fe4504773ce190c4e13fc75b883b152a0ebc53e4eb7907632fc397878715023e6454c4e198c62472a696c4b319e530be617801d11a6463a688ca85158a2b5c8298a6a985f00744698005185e21842b192050c4d30be414809491a7007400287c30a26234c4b18b258a8a189a469c513000a1f0c39f4863883e313c039401d800a007477b41878c561a740c3815d23e91ffe29b862e8fdb209c527401d800a007441380948fd7144c3f58eb7168909ce1e18272803b007457e4271882a104c13847eb9a623c12138d0591565008e1d78f9907221d2470c401d800a1b8c0119141003a21b43f6827115ee2aec5668af90b3233046048a6123e60c4438b8a7b0816234a138c005003a21b43f6802322821b8c1388af7159a1ffc7a18aa710c610543f588568fff2b3443686e315d21ffc53d840b10c62a9c38b88d3981221743c28f1c90c721b46968c788fff1b8c43687ff154e1c5c5138c0914c23c741ac81ff0f0a2ed41ef885c8fff27ac4b98c7909421e143cd86cb0ffe3b9c53047ff862220542cf85a116ca2d8c3328c148fd71ee459242718046234a00ec0232282001437187eb003a1fb44318c2f10461ffc77c91ed12e627ac4db8af715762a4c5668a6115fe3c0c7d891f30e2e09c45138631131607fc41c82890d961d44251905c93bb2b142ed8ad6810327bc04089dc8fff47b46888717099630bc3718005003a405c43187eb004645043eb8ef9104625cc4f589b715ee289c55d8a9315d23c7457f91170c6a1e6c41e88391f620a6c3ff51ed80462be2688cc2f0dc6001400e87ed0fd6008c8a08ef923e530be41488638fd600740028ef7083a107c82c8dfc8fdb3444617401d800a218c3f4886b0fd6008c8a087d70dc63bcc00e84cb0e2e291441487ed16422be44b989eb136e2bdc5138aff15762a4c5748acd226a3c74530835d222e07fc2cc883d1072378c7ec8fb10fff1d446ec47ed9de62d8443084e5083a404c259906d00222d7c434864c803b00143f587e91de61fc43ff802322821b8c38f801d148a20a43f691ed23e72bdc5538abb159a298425085990d6a1b2c1988814a3db2d84430862b0c4e10741cf84ef0a0a4492744d2f91621007600288630fd221ac3f58023228218c491d870715f2218477983df12e627ac4db8af7154e2bfc55d8a9314c220f47d883571dca20e414d87511862229c45e801d1026364c1028334803b20542d485a706260072688c85709ca416477b87bb23e12c963dd91c69207002c00789108fd7001448187eb104641645928ef6985f215c82c8ef70f76467c27747eb920600148f787eb0e2e09c431891cb1c3a41648f642718b1e34448a5861704e23a223f5caff239618c43158005120647bc91d91f3239618c482c88571dee1fac3dd818f22961a740058c2f028947ce42d8857233e47dc82c87bb0c0a13ba8f7d23b22d9405e2ea8b210b96405c2e651ed90ae3bdc3dd91df88463ff28ebca931f3229ea8cfc191031e20c43174903800a218c435890322db2bfc89ed1352395240e4148903000920c627288309f77472c5274dad83761a724f2c857000924de1bd84588047001449b802291e710744e380748ffb411c51b402391e6001476d89e50ffa0a8400287ad00463e545a2862b1f2e36b2011c63113ca008c00288631dbb4a545274dada44a421c92649e59b5a27948514c6f961231bc5624dad800a36b44318eda9b5b008c4154c858016165a4f2c0050f5a342a497c00b125d008e414802292932ac448b916c926f1fc476d4023800a1eb401187f110ad008e01188f3800a1eb4140c86d10ad094e49b8ad68047008c02c80050f5a1d04479898100b6094c1409229210d0a06140862a926f4a845468ba314e9008e4798253190a00144f292b110461eb46d681e506061cfc9218515126e25248b3802293cb00143d682a104a61c7c7dd805f1b5a23cc64288230e7e490c28a8597126f44f431545979292165c4a69167174523ce12980050f5a23cc02d8059224a1cfc13f8b5f0a2a2442479c0050f5a4ac413b912684a7321400288230f5a094c434886d1f961d0442e9027082a421a129c25315162b146428631000a2e8c5398edd00b6058c0b7907f16aa3c1449b841f001e002c4a74253990a18c400288f30e3e094c4f28fd7a3962bfa5e3d16d156127964348edd00b6058c0b7907f224a2d545e3841f04fe3c14277800f125a3cac00589d72182034435a893484a721a41bc89e513023b740b6816f02d20c940ed8253024e047430e8f2d81c200da4f2c37910d23b7402d816302da05bc0b4907f22b22d5420f8253024e0474782861d0b923cb44f248f3990a21a400287ad0e2e23cc8eb919f02da05bc78287411fae0c941c18ef722d2409a8ebc71710d200148ef919f00b6058c0b79159178e0e0a8cfc8692562)) (q (ReplayFast.packedGroup 6 0x459e054888aa263010c3f050b7a4ae3cec3a244dd89ba218284ec4970ad213ca835c3e106220d545ae4f1f8c6a290a6ffc31114aa37fc4fe415f8016003c80e872100b614dc78f40c3a54641aa050c0a102be030a835ca7d22fa2c22833c5450a7a20327cbc0fb14f93e2e6b588509eaf215c3e191de9df3310c5404eab962e1e3c58f4e8595f61e3c5804e678a8a1e0a71ec00d232937ce2ad8d5b8a660302670cafb15f22ba47f38acc991b073c01c4c6f97da2882606cc0d0b9900b66f4802c98b3487c5394c0d8b963efc4744bc794c20c4453d4b838bce29425b1d14d16012ca632285050c4d24be42b892f10b527062c690aa925f13bc800492b8c4e23a45c149098c86189a474c62720ce18ba016c02d165200b457e47218ac61462357cea90c8e219431385632002216a349ca9706ae29922b5cacf0f0e2b4a272cf031519137603d91a0898f108443043d5894a31ea0b0c16100bd00b6016881f154a00b20bac265240d02062188433056a05d4474402d803a0014371802d0cea0204263872109960f5458b8987139227d45848a8514622c448ad87870d4606fc54e835d05da39dc3ef8c7b222e14ac3a7854d0086247448f88af169e0f9475543d589ba00b400e84c70e42209404080050dc6209c2b583d50f0a076435791dd208e18c4313862b0ac604a480087cf1fde1a4c1a784e51c4e46640ae86170d3215a4484874b149524265868a2b1cee2a5a359c36901e51abe371878510de06fc48491ab26211a4e82391cd204247ac4e0839289cb181427288790b9603b41c284af134a00ea1eac85710de0f522b5c56b14fa2a0450c8a7f037e1e1c3a58c6514dd131e26e8827149e001400e802d01021374389882723da44c451b84ef2002399c1ead1cd1492347452542478e96265a0ecc07b00f21f3a0dfc86f1811025630480f0810300b426e86af003a00143718825012a1c840ec86ad0d66209c90487c51256293c3e287851bfa24bc144814f037e2dbc1ea82b10e7a38f43138c0d0c5e18c48da818d069e4084040926a829f21bc7ab40819496384441c8755107a285c0a79181239a176c04041d98f86144c4f281879316189a04ac4dd104e293c00292090f8a137435689e9104e1c4c00e802d0d5e37f4497805d01822d8c2638961181a1cf404a862b030e04fc43781d8812b482400284dd0d5a1b8c01688250e26209c4f487c51bfa24bc3578b63098e2584606873d0f0a1acc318809510b621bc34983d50c4a0ac40c98247018e491403980dd0bba2f1c8c0883d19c2473453a4c0d8c5e48b491f4b63a33e216c5b18fbf0c5e189c0c68b838d1617325b1c5d3261e3a324f4c7c31ab524be4c58ff70c4d20c609a8628805b13744138825005a007489744ef8aca41aa114c0a318b218bc29b862a805b482426e86af003a001437187c30f8a00b438990b70d66209c808892b106213244978a4f16421f143e18785147e13bc4f4822916c618c4313862b0e7a04fc8e24b63942e2ffc8108a4b148620f441c8e11148e0a6c3aa808113a6285451e8a35132a229c71f8e851e0502065ff899d143229cc5298e3f1e063a9404049e988460bd476c492f8c3e4272495d07909ca404c0c680eb01de00dc31782290e7a0752418cf950b2f21a460644efa0923cac809800f001a430400589e9125e165c00c91671be600d4015801713a62f3441c8e311c7e275c3aa831106b23de4040ce85114d00b690480050f8a1f0c3c284dd003a1b8c390822d104a1c1c277802d15ae2d8c5848ffd156229ac670842318dd00b626e86af241200143e187c5003a1c8441284ef098e258441386ad0dc616443c2892f170628fc0168631122e4a8c313862b1f2e128439e8135027e1b3402f807303e64912016c6e30e0e28fc040883d1072292c52183ab05361d540168831148e47440108a37076628ec51e8a35114e338423b8cfd1d0520c620a8fc7048e3be2277c92b09de21a4313862b031a20c2637c0c71f152e0e44492951706216a495c00509de467c60684c312564a4a606c5151f2a30344c04b6395622c2456b84a1162e2bcc2ba85f713ea27244c38ac505c6035406880d3191a13546378477008219845b1889f0d96483e353888aa413001426e882723d915ae2b58a7d15021e1c53f520782520e628ffc82723b924be006892ea16f209426e49978d46265a77bc9d911f92796289895c8b6342dc43044dd95fe001400e84dd13ca16c477b91f510b60b6c6174ef790b60b6c77b49099212216a8efc85b05b6477a4f2c4dd13c947160ea8072a08b144c4b14ef7a1e6108c8e24ee789462d922d8c7c30ac645fc2d8490985b6467c2728b7120d6404a26ec4dd15fd234e188904489bb0014484886f003a3bdc002890910de48ec469801d0e361c7477388550f8a19d442584dd23ea25cc4f58afb14f62b3455d8a93239623942cc8fb10c7a176c31880571f2a24c48e281731f16031c63591fd9e6619c226ec4dd20f213948e280ef23eb25cc4f58afb14f62a4c83a8a609dcf0014484886f11a60074773518d831606440924ee790c225cc4f58afb14f62a4c8e590750c6229847ca90f9084247125c1c63108f5242657f801d121248ec8bf918c92132bfc00e871b11a648ec0028ee70f8a1e14444871d15ee2e0c7ca91c514f647d489a84cb0dc6242441e51f58c56) (q (ReplayFast.packedGroup 6 0x241c773c0c7174a16649338f8716121a8c5a68eeb16123b9c535539195a24e24569538f904e44f29c6c17701f236428e9c3af199e3e643a987511862474c40a85c106320c5c9c651d3918e204c2d08c4904d2474a9c6c4a311153c7e9a98af69dbb293c78f8edca71738bc1295389a54230b456b538789461e1c2cc8e0f174a205418c831711162ce445d8905019e02bc04285aa9dcf2e047738b4ca4cf031c5759267094a128c0f98b65069e297a3c5c78b1ced1b7e38586dea6bb4d7455486f116094e1603c807d25ea34129bcd3790c5d4e0e381801ca4d31084934538186e2011c95743c988160f229bfd1f515fd3b0e03d8ec2a6874d0c430537d964e293228fc51f13f54dee5888b17132e2c229bcc56108e2407a6b2c37b1ac9142602d850900e60512970c41d25c13b563e58ed4a6ef0a742285375a3ba293a9b9c4b108e54dc638e936f809213da9b6c3ab26d7292c5278d1d149148967ca86270c56143409a8d3124494da63188edca1474c1c851536790c2215c20a8888a50f3e5431584c3250d4d3e5828a7d269e298a9b2c665115d4d8e4138af6a6c30da41a4535f8c22390a9aec6e50dd62ab29adc20518913f86591917f10722c245798ab116222c5c2ba8fe0a6b322244974d438602350a9abc30303ca098a9aac86d10b54d4e3758aa6888f111c73853518606098c1568806a69f25dc4f78a9520ea2c229a6c82524751ac603e84bf2672435c358534b897e1b5a9a4c41512cd4d1e3788aa6847b0c04228823d05614d163e48ee12687215c2098888a5d745fc8eb8afe9d7f4bac00749afa68626bc10987c71d7d4d0e43d91c6992b06c464a5341842e43fa882cafd154e2ba48828a26a67f12c4279533d91d2146480f805b1c4d4cee430818f203e18bc23886d6a6731f1c26e46b1a03a1ac463f864aa50b068c4ff527ba50a3fbc93d4f598f823d6299bc7bf20894cd626092dea6673fd466e5331a5b211c496f532f8a2a4072747ca7514e6455c5298e8f13fd4cb63e08746a6572a045da8a66a653107c61a53278282107c98d49af802a003426087c9135d4c9620e8ee0a6474bbc99192f51dc2003a991c7c7264312ec36b531f84421b6a98ecb571acd4c6e03c9256983f307c00653198a82125298bca9d07da29aa98acad322ba170292bd25707510b2e16782cb0db14c4e16882d50db131966329096a24b077c89253119072293a984c141203d4c1e13b87610e814c0e6d78b008fff050c3ff8b5ea5fb1b5440352f78a261efc5ba4c7f8ac6158462e47ff8ffe31fa97ad2df13da2dc436c504d82da462c82652f385b61f42977c03900761b72975c4bb16754b9e007800d25654b9655d8acd1602451c71752df8dba3fbc36b52d98ac6158436b52d78db2159436e52d180ba191485352cf8d461cc2966c58710160c14220898b0d394b2e53083ed15254b26184829d054e0e823e5cb5f04f209bc3e58074a58709dc7438744a2c3458452d52c182f210ca95ed2210282313c9628072a44301e403d9220a577016c02c8782916325ec4df89f111614ad64b989b713d622c23bfc5450efd4ace01d80370ba54ac689e8a4ea55f0bf4953c21504c1462e8c583a68d1b105c34652a381de404a94dd13510794a6617e8260a52f0b4416b83a0a52713ec27c853b06154a16038830ca03f18bc80f862aa00f105c803528383ce1af293ece650c5d49ee167826097f7039c5fd4f858a861252423c847212214347c25277806e00e41a54d699ad240fa937cabb15d2175c9518c5ea2f72c047428c54a2a70c54449512784fe45ec89387af001a05041d391531ed149b605a80dd014945ee3d8827d224d218e479800d22f6218a935c05b00b21dfa92ed0591ff932ae03890131956275a71cce390e8d495e73c8282a4a30fa41728434a49b15d473787e08df7128c37d52438e921d2c57688f313d248a489c522d883e216a6d2c7551b4948ae31a91dca453107c4314b55a446218c8e388f391e6050c5aa486382824b144315223883a240e8bd841f1205218e03c88632443145427648f38f8a09f447985150e8d487e77e85130f86189c31788691cce0e7c3a1521d90d2399a4e3c853109e0f7c3c289c6a42f035492e52159a6245c2908c0d311163612138c86d04e2216a904c26304be0b2c1154e6b9f3239ac41c52079016023e047880490b3104c42c51ed8016003c8f649358016003c0068934a3db00344a751d18eb645ca8e2c53f061546d618081e71fe546ae30b81b30d35464e245805e9a9f185c2c78d4ea297163c30b914a9ecb23947b24c878dd6321a8bac84b22e942ee2fe90ba9eeb1ba48c94e0d878a3dd23edcf8d0fb532f665e8e0c815737140554695a2ca1a5249fc087127d155e2fe8556a09b050c8264ef792b63bda8bcc87d22f1205e25e8816a343101c97b5189831a4622036c27f00d9080e3538202a1f7194c87d51178d46445a479c7c511e540f6180903ca33f17fc2e54db9a36a3e5241fc60d107d266e1108db88a430e1c4cd451180fa1442230c52108c13d861578f609fe70dec7f940858ae611f2041c083010a10da8ccc66503361a0a101c79304061b224bac79312ea1b22784c79d040e2e9a0bfcb6902fe3c228cac75b1e0944ce8a088149ae344cc8ae8ad3141a450c6b84c498b4231228bec635102a317c6c286a50d4e) (ReplayFast.packedGroup 6 0x245431c84670a961402177ca7314f22a1453f8f87150109a69c882f304a5001e1c78b67000e1f1442b826900f201f4420922e84d304ac3e2886110ae0b4c9cf9172825701e49978074800f0e3c03c807d0256111c17784c708423fbc7f8901d201a32cc0038b0d160a1a8c40f8b05098e1e14210934d16461b1c24b85d30b96039c1348a4a800f01f403c838f02560bbc21084c71fde3fc480e8cb3201a111c0038b030dca207c58184c70f0a10849a691410d8e125c2e985cb01ce2924134c623217a4dc2003c07d00f20e3c09582ef0842131c7f78ff1203a32cc80684ff0f0a0c9c34a8447005a18cc159934d19ea001c35186e50d921b1c70884970ba6172c99e80e708ba188c26584f7009208b485e8a37132e1cd43a782690412237447088ff094e15342aa8a4312a6365c34042ef80fa0e3c0958447125e219c1598079269a0d4c56089c312fe2bbc5828a8115322c34533925f0d460c441ab91e1102a4cac19b8205018e364c2e985cd11da1ca480f84c3025218341458a0d05de39121a9cf2f071e04ac2239267103e0d4a394c01319a50d4e497886700fa00b403c8a7b0e52218416b82cd15ee31ec24b85d30b9608a40788111022609841a94729925e219c03e8a7b005a01e457b8c7b092e174c2e5822901e20444089927b06a51a569a685d50e0e172c2e684af2679111e095838f00f201f49a68ee10f923d541ef842105ae4e8499e901f0ba6173424b84b70baa188c40f8afb15d22be49a38a93148a2a9c2ba844709aa3b5c01e8a2706f21a52223ca7b152604a42ba84d514c200f4188869507320de43949104825718cc095438f883a4e8c1c7841d00f201f4430885b1fde0b54444844710864b869d88afa90874b841c7841d269a18cc47988432722218403c8785189e4c9448b938b1d1247fc588538ba69a339c7c387ec922f1b948a0917f0d8e1f7424b857520da2bfc48b91c0a5c32ba484fc8271485310631e8890908710741c7934d264a23cc55e88610f764ea21c7c41d10b6210c1c74991895e41b2319d0830b6e4b849a68aa5164226449d98c41213e1eec17984c7018618cc9c593af8c6a209c94a53a5904e2c9a7f4cba3152e3fa452a538b8b3229e452f8a9106220f84660802315d918ce2cc85b7056627d44c389c915e62a145358a9d06220d5c1f0906b19720cdc75c8ea7040a034c59c938b0cc222bc4548633119a30c48e9c17d0515427e55293a5269a2a9497089910b6e2c8462091d3056601f49a187852002021484f878b8f162a0284fc5990b6e2c84372885b111210b44838aed1e0e29fc4e9935b0ae623949d749078d463e1c3a58cc11a3a427c53c408596222c5c4fa898713922bcc5db86e5120e198437d8084a6cb2c443518d10a3a74e949d44c418b6e25944ef89a915722af45628a7318821eec17984c71516496c52c83af06ae3d4c9cb86a323a5310655e89a913be25941598ac111461f142638a591b0a41d4620866126c94ece4c8934d154a4ecc179916ca7674d3455293a5231d4e9e1ab8f52a74b1f149a14991883a4e8c4c84dd98a4e3c0c3308665062a0c4c59b888f107a3ec423c83b51bb1264655292e111e64e949d3899127521b949d8c82714954eb657586e515dd26469a68aa525c223cc20e93a50b6e2c8415993a9275a25144c88e8916222c3441c883d26b61d543ab8ea5275f199433088b093234ea45d28387132227cc58b929f275720f441c8ea51dcf1d4484249918b321a8c5c08787176e31ec37d8ee6928b2bcc577924315da26449d592cf075625129d6caa5083a10b476c4ee78b32383c5d28e11010a3b9c2e153ab95e62bbc921883aa7532bac5828b091f0e2c0a9d3cae915f22bec7c38afea74b2a9420e88f325c24d3455c8ac511464e8e3dd8860a70f171419886ca9d73199475c48a3957e2af44ef896515822cac3a58787185a347c4cb87df0fba1bec31c863b0526152c45152e1a69a2a942db807900fa3b8499287c908260b5c9d0909b22d949361889132a1fb0214635478b961a2c14351807900fa4d34621878b14952a9640f8aa49e9316647078ba50dca1a8c3c38bb718f62e0437d8e11010a170c7a493868f17131c21090fc8adb0d5c1f0831119720cdc40a80d301aa1aa4355888f11ba2cdc105856d0f151ace1a386b3069d0216332889d166e242c04291bd0cee0a546cb4e239c4649325b3c7bb16cd43f67f78b57869e0d1c1b4822901e5234e37d88d2875b403487e438f9daa4b845ab428b875a10c4145838e8c6722a445f8633015e16a29d0c01319a61b829cfc769108a489a669c47120392e3e6fe8b8f212d149e2eb859918e616a46678f0d107a37bc34080af0a4e0ed46694caf805e32ba384c7091eb14e364138b2ea6b718d42cc8ccf18be38bc6358e0f0d021a0c2a6938ca42f166440a86a71c5e485c6354c418622333c4728d851882129445780d507ea170c9ad833ca73b2b34712c827147d31062e38cd101aa38944e28c40a7371fb457f5399904e28da9cbcab515162b145398a59075e496c1ab831109d638541c88393176a07246f38080a72b29ac9c9d2fb1745499e40f8b228b832a2c4d489df12ca296492d835706222ed419b820501a6035459c8dd70b821e442cf88d2a27f0d5c5da4eeb84e244fa0b3c45308b2425485582af02ce0f6a483cc6b1c5e)))) (q (q (ReplayFast.packedGroup 6 0x2a9400382692672094c42187b310c210948b686f92675210e56089f312fe2bbc54c8a67162e4a7c54083e106ae0ebc7a9852684d34e749a68b21154a09a4420838f1086226e524882715f1210e4208ba5070e210c5488a9d13b618d441e8ead1072055c773484390821ecc430884310cf209c5ef4843974a1ecc43083df15d22bfc31a8f0d1f6220f475691991072298491189eb076a1d441ab854900ae226c45392b5123622fc2308727056a204435486ab1d06397a15acee50e6a02bc15a8e448e4f0d5c39382bb062a380c21a4841a69a339a2e0d34d19c90c369a68aa516421f5c186884310820bbc129934f0e9a17049b28ba513e22a5c83a8a6490871f5c37293a9165521069a68aa510824e245684841a69a2c84552830d0fae22243a693a9071e2e9442089f115da3a245888a9714ca1a4c78384672332216c1ef8ea71832210c3c988b3116211e47a5902890871bec2b9905d205121065d2878718f62edc2b684a515e62a4492187a9927e1f723a6cab911462b122b6cf870f5229aa186caa50fae22249a680070d7e215c42d878507be09a41298229084a05cc8b6856d0dc61bc4379830d12f627c45888695952e299483a8a7e861b0c3433fc82714710c3633f8007269a0f7c11486950fae25247c38a6b146241ac1ab8311142232e402381f3061a0de452746959f0e2a1233fc96f13ce1a522b6c7d70ada3a249458b108adb2c841298ba51c221a541c785990fae3e1c5428a9d14d634442b6835706221aa4355806905ca49447538d2b1cbe1f8433f8e230e9a034c64c928c8d2b2bcc53c8a5f20ea2a42134caa511122f14003922d04d2471a1f1d1411df10e3633286950bb215e20bfc82302fd002640a8319062e0f8c18c8317111e002446e891b187a099c1c68d7b04111eee14f82828f372bac8c88a788d9f1b3c19a84a31e95119e25284668b831f5c2e085990f361b949d6897713de26ec53e8a9514c64a9418883571e061aa4355856d00ca099c72f8ea70732034c465812e8f3716641c78ba5088e1e6c3c386a30df62e043d48a5514a6205418c83171126246461e82671e911ea63c38e110b321a8c5c086fb169a2edc5d2820716ca43f23cdc59914fa298c18891330e9f209c523444795d61a8c22345c18fae25944ef89a915722af45398a8b14b22cac3c388d300d219842e0472985d61d3c3ef47278e4e3c0a390c00b00e21aca34ac66518d605dc3424633843243fa2a6c0e326c100be019802f1dfe26b22a5c8af1116034c7994269801600344b393230f0a1bf413444678cc238ba223cacb14f2414c52f438f806600bc17189ac86a730d4655427184264b5a044cafb0112289a134c00d156636ac89c800f126a4cd400b85750dfe39dc84b412b95f604469a38afc800f37a49a6800715e22b0c0888b1b0256104c1388861162a1f147c38b0e8257001c54d934d02222b0c5788b1b0c6a04ac20e90a48257216c43087bb1111044600390da821f004c4c84007a69a0e3c0958269021e04443e28007098e0bcc43091d107be2bfc1a985ed14be0b3c5484353a69a0d4a134ca730bda29e2095c10f02221f1443091d1071e001c9a6810f0f8a131c08882f30c66094c43083df073a215c134802d059a01e403e844715fe39ac3a49087235e201c0958e05181e031c05180e10c56428431892ed174637fc19b8a54888f1f14179886110ae09a49a6802d150a4a245378c2714f20b3403c807d210e46bc403812b1c0a15a4607868701c24a121ced34d158a29cc1a9ca8b14b20b3e188837e84d34e143f891728223043c3e280072685043e1c78007269a18cc134810f05e61eec263886107be04448f7807d0d2a08a4061802d059a0b5c15982cf06a60e749c98a54873b043c1c78111005a1eec9a68633000e09a443082cd05e601f434a84c707be08a415980c3059e0b5c8f7835306220dfc9d78a9086ff0ebc6db4353805a01e403e8a6b153a38741888357066e031c2e985cd0e52130c273860d04c209740f4837e859f29e44ad899d13b22a149448a7f14de294c7d888390d460d5c77287490ea21d4c403889b115630c42b488c511d61a1c340819b034622bc06c879b0aa63dec19d422992ca277c5628a73157e2a2c52c83af06220d5c275883b0ea21d4c1c987a9066d04469a6838f000e043c3dd886105ae0bcc71d916c821f01f41c7934d0c66001c1348079268a4d0c016935920023fbc08790f51fe24074659811100fa4cf4934807482234d348088cd30b96188c27b8fc70091043e9a6838f000e4d14319826926860b3c03e80791fde1e149ac802d021e2c345828a6715f61a8c5258b8b1ef228b2087d34d071e001c9a282ef0c6609a49ac842d268601f43c2869505660d4c9d486e51c22111c08780910452174c24b839d0d9a1b1c5cf8d8500621a94907410f88ce4d34003807d071e18cc134934500f24d0c7f782cf05de1e141a993a90dca400480e8cb3021e407c4b58720821f407427f9359005a4d3400a8cd31322174c2e586231c9e043c08881130e92114413086bd104e368a233c2b3000e4d34319838f04d24d0c3c2934526b210b4177807d06a601e49d486e5088e450448b86c704522e32223ce1112de2bcc52f8aed11ca3474616915f1eea0ecc620435392ca277c55c8abd158a2afc595874b1b0a20e44cb87dd18f6) (q (ReplayFast.packedGroup 6 0x18d42cc8ba50b52292c59789d1132a3d9417a89fb22fa02a437d90ac8a971c846fe4461821a3894129810d08c2209c82a4461a69a2c840428055154a043412987ed000e1184233874f0ce6152c9cc87270ce64e3431a8599071e46f401088271d72385c52588611b0a1e141f9454b8b3225bc4d989e714f2297c89c93ad15de0c440b988150d4a1a9c3cd83f30f26152a3cdc8e51be23d92233c96513be26a455c8ab5158a29cc52c91ed157a05cc20a867316562b046c283f30f224a721f9c31119fa1bec624854b1116081c1f980d30679118668287bd2691094e042810d154a219c101410d954a0154042934d000e04341c68253082219cc4308785159a2c8c5908af715761bec5d28a7b15d22bfc31a8f0d13a6385c41e8839076214bc02b890b148a11f45cb80c70d69094e0038085021a4d345528055040636e48b484231909080e4308ed110b504369a68aa500aa0214392800708c2094c6178acd08c24d345528085000e1c9402a82530ce62c845918af711460e3c5d28ae908ce29ec3a691c70c6a3c3441e89d302e6385c41c83b10a5e2d3c59b8afb14c204341018311223a081c37d921106791d365528afe8ce721b493842539642094c0618ae9152619cc53d874d06ae4e523a6c599174a4e5401784671d720c441f08cb900a23a9c19b8207040a2cdc06988c923a6370a339cab9158a4e5c5398a591516496c1d793a688c34d345528055010a001c68287bd12ce215c1ef84151b72222423086d9152607cc53d8661a27e4e522dfcaf314be0c44011456da0422c9c7a78a43066a18d452a8ba314a511863de87030e0a1fc426087411fda088e0e98222871b34143de842312cd0a2e188833701a6225427288cd025e0a2a140c32708363bf495e8caa80ab015404282810f861fac6584281871a01540038085083e0a021f1cb590cbd0e3602a8085257a001c77e82819f022d5202ac81f010a0a043e180071206001c42d91c724420504962807300aa211c66b428196c2021442b8281000e3e4a140c5130c4e015442282770e85066e68287bd083e259c28992f713ca38e2042c08503362a949a68eea810b066c9a68aa51642001c140838d08223024430886d0f0a1f3c2b193910e9a0f8c2b685bf269a3024436874d0b3210444308785010a118474491fe88c3241c9d84085a69a3024436874d082221843c28b11162e118404286e503e6445c60e8a308b7f111c0f988e9069d15b692c8b0887c7066c1c68281181221b4208886103b22a9462783e303e61e149a6874d088e4ea443081f30f0a2514230863523fd11865888ba9162d111e8a08b230d924ea21f1c4111de23f921c6d39d050215b40168aa503364d3459082ef1082166433283e3071a149a1f4cff3039e08aa1c6c7d7085a111c5d28f0d0c6a385c0178ead107220f43a8875302ae2d3c02b891f12361d3c3518467071a118459b908504ce1e7439a43e3a2822f1c40a42ef96421d3417785990cca19cc53383e3253e27cc5778b0d138625fc91586611072169c3a483e90b7d19ce3328673088e2bb2332d365161115b60cd8aa5269a102c2b69355272115b69a68b21154a066c1408ce7081615b4332879b26aa18d4915882723811e6e205935515dd19969a68b21154a066c1408ce70ada102c33286738ce6209c31a90228ce73e1c57c46658fae2514575456d881627245798b11161215b49aa8b168adb1b942b6466186223c0c35486ab107a20e44e98eb907621d442724281954a066c42082b50cc21994413863505024702332c82715d10fd63a583110b323c0c41d86a90d560ecc1d88c2d0c7a13941fa8ec48cc30a049158a4289cb229c61888930a96034c72f42818f660a020cdc19b21050d4e430885b0f662222186c42321e6002c93b4269884615320cdc269061a066c552934d271e3b72186caa504d2066c76e882715fd0ad6552939a84d32a940cd934d19ca44f4562419b83360c9c55280071de6106c42d88890f720d4a0cdd34d154a09a40cd825301860c341148599056a3a247f48a7e856b094c590822922da030c18686a3056a2954537831109c90fa623a81e90d790ad639385990f360ad431a8fe9133908a6539925b04510c365628a8516224644535419b84d24d345908aa5061a199400e8007109619844b489e1135a2ad456592a115ae296c5468ad1159e0d5c3518ee5107a3ec441c83ab076a1d243a888a700ae30c44618931108643042a487b9033622bc33983e9040e31cc06c833a8337066c61c8f190d0d210e0a0841f07451986134934d16422a94186884110861984393c827146919869a68b21154a0c341348841070e19845488a9d152e18d44ed895f27551986421802f0fda427c15a8527904e292215ac3570c6a385c2cc85a91d723c345d2883d1f6220e41da87510a4e229c02b8b4f0cc222f448d8b3708c20fa439382b50d461d3a421ca9314c22bdc8a0934d06ae2e940178aff117e1bac57c8ae913d644d441e8dd91f6220e41da8842918b488c6a091c6917f2e942cc8b8115d23ae457c863519823c2441e8ee51f620c4c4f583b51b9922c69938141002a407a451d34d1575199656089f3138625fc5778ad315322c345338b05162e4a7c35183570a4e3c0c3308665062a0c4c68f8fb110720ed46e188438ea2229c10383e90f3a1b3a134c30d269a) (ReplayFast.packedGroup 6 0x435c07383450a0a156c287864b073a07b40ea8285053a080e3b8880683db1aec0ee936e838713bc4308411010a0784016807b000e4d3425985610972157480e86270c5e23a4434802902721df440386bd0612093411d834a828b007402a802109de21840898411154a16c404281e1005a4d3403d900b0386174c83490d701ce0d04282855b073a13dc02481450c5618c443490730cbe1e040b68807049e0c947dd41458092459479f81451d02201c12783252561070e2778861082216c404281e100f64d342598561073a4074313862f11d20044434907322ca04e441581c31fc60da4192811d047e3bba0f0c07b097e1ac428290688227008402a801d09de2a949a6811317422d14761813907c5044e02a801d154a044c01084ef10ae0784436934d0e41044e02a8021003a13bc42b81e110da2a949a681130a262d144348e670e7d044e02a8021003a13bc42b81e110da4d34552917f022641a427f81ed15ee4dec8e08e89132e4b1a0f6c02100aa0074277885703c221b408990690a1e14142e585d310c210f421f934d154a01ec0f6860d20da399483280110c5618c44349375064a30cc0f741ed8b96174c9a6862301c21b8432586d704261c8a089caa5004201542598561097e189c3188fe0803b4d34552802100aa001c00e828108363bcc42d8e690f72158c2b2855f1112189c31785d30b9618c409d80e70cbe188c2a08113104e001c140937482273bcc3c28abb26e2111c0f98fc6803b2a94010801d02261f0c8ca8cb0822700749a68aa50042044c20588610f721c82089c01d154a0084433886110b61ee444441118df21b5a00ecaa500424d3400e87c30a262e8477e921f16ea04ec0a1839f00ee34c45a5401d954a008403d8055269a0074089840b10c2313c55d87850f7241b4088411380aa00742e585d3269a2a94805802100f6001c4158b3b03da0044078906d0226042455d82030a0a189c29e85670f0a1ee408842039ed20c946b49124803b080c8a0934d154a008402a8007092e12cc2b28561097215744308cb10c4e18bc205801d10d204ec1cf81ed0cbe151440383091056076c0ea81f315ee4d4c3654203a69a0154552900b004201ec0038e69097e1f1c5e28ebf0816174c2e58cb103da004487281cf01e21b5c4158113021209cc192839b12a907b6003934d00ee2d7c43482830c9a4c747c441e189de1372061c60d1ffd008602a800704a6030c552922903da00b4010842301de216c1018bcd0ba617340f084e7073a136c1a4834f06d611341128193039e04d474386bc83c34d34415402183da2a94061800700aa094c9a6835309ce152c02a80c3000e094c552922903da0d4c273839d09960df420a88610f0a19cc2e081e1220e41a42e98515018e063401b862b038a209c31890211486385c0108033146e292c5238a4f173e27ec51a8f6506b6364c19c86c31029078602a800704a6030c552922903da0d4c1be84150ce621843c284e7073a1704265802d092e209c0f086310043292c5238a430dca1b1c366880f0d4a1a9c01885a70b5200842b98c99015227ea0f0c4af1ec618ac313803b031a04d428687370b9a017c26d81e10d79139e914934d01ca04342e992870b2e130a1bec0c306a6001c02a8253154a48a4101818f0c56209c9b4435383da2a94061800700aa094c9a68353082a19cc1be84e70a97374450285ed1411139e02a80c3269a2a94805800704a648a40f68353082a19cc1be839d20f221843c28b2320222aec2738497220e41a42e99371256614340c6862b0cbe05bc8f944e795ee1b1c57f86cd14f6203c35286a700622bec4b989eb226a282c3cd91670b510e769a6862318190df6914934d01ca04342e99287098621a4733898086a7030c003805504a62a9491483530f5a4dfa1a9caa500aa001c12980c3245229ec02a800704a6030c5528203032217349148db903da174c261810d21424d340c7862b0c6247e4317850d0cbe05b41ef84e7005a0d4c1be8a93174638741ce81db149d0e7633081a303e63d0421a437d9b7240bc95941ed8186001c02a8253154a48a49a68d050f7a0e341ef84150322062c0c793671bb61734317862b0c461434318839d0cbe05b40f688271fad0d4e2df8a9083db15b41be81f31d9d04360728cf68187001c02a8253269a0434230886110b62a941a9802d0f9e1f942a580ef0ba61734061872710d207b425784db203e1af409f8c8d069d07b69a685950986188c41386bd002a41ec0f6472781de174c2308f632472189c35e8471191a3c82061c055000e094c2a580ef0ba6125c2e6846110b621841a987cf10da4d345528785021a450439384af203e04fc01d90ef16a21b1c0614727a282188c2a68a4726a61b1a2a5d34d00aa001c1298461154a216c43083530f9e21b4086822922da209c76e43538a960154003825308c22a949a6835321961c86413912e8a970154003825308c22a941a98841219621843c28111096e174c0c692050c55044657d917f02222ba46bb87dd1f0e4c02230c191031e4de42e9425380164b9a086c055000e1ffc45892e680ab015484140858a261f0c761862f027226aa02ac08500aa04343e18efd0a2627943a3902700223b0a086d34d154a01540428007021a11841c68253082219cc43087851c4a33943a787ed213e4e642a588271642))) (q (ReplayFast.packedGroup 6 0x1c437886b269a19d420f802f15322a544ed895f0e961a8c37287870d8e128c6168d1d132e4b3c31f863d0a020a346ba402f805e071215ed3150b8a09c60c18670838b001c43592e0805f001c33a8009073e1524125802f06a20d5c0e2841b1fca20d46278c2d1a3a18c41d58d0710f507163a58a6312ae1b94138402f80121d2c9a680070cea21ac437839f0a92092c20f82c110760eac1db8bf1185a18f4017878510aa0e84132846a805f4d340038675001221ac437839f0a92092c20f8bf10e963bcc017927314c6132c37287870f5100be656839f00124d34616863116be21ec0e2874b1076001c33a886b10de1524125841f0c7a00bc5f883b705820e1c02888a711be0af423c84cb127e4e343ee87e319521e1c3c68e6f0416035419d4479904e458a15ecbf115ee2c8c3c382bd18f5107e4b28abd15822a2c595874b04e31e1c5db87a884970e7c0e1824b0f8e01ec9a68271156a17c45519093159909c63e3807b269a176c2f28aa121262aea125c39f0f8e001c43083df1de6152403d886f10d64d3400481c30cea09c455f897b137e27c45868a6515a22a5c34985991d4e092c318841d2126107c7d68aaa883b20d48e0424b8f8e001c43083df1d4e16642a4867516be21ec0e2841d01a2034c20f863d08f2092c2d4441f98322d3c468841e84e34e74004800710d609c43188835185a11ee41c8447a76245fa138c007073e1f1c779886f088e2c9c59681c300f62d7c43d87c710c209c410981db0dfe1c2c0ea89af0c59111e0e1839f00f62d7c43d81c5001221042cc87c7000e21841ef8ef30a9221bc435867510962fc4017844714ce27cc54c841d09d603540698afb21262ab47d686ef114e30c444989250ce238ca223c009000e21bc223844d8cfe2a4a223c841185a18f468e8ea517e216643e3800710c20f7c77985490cea0b040288b4f11a2107c51a843f904e298220fc051083a03540688e6f016210d220ec5c517de0cea1f1c38723da4304005800f001a32ac6d58f2b002e0064015893d0d461b943c386c705820af21cfc00903864ca4003886b0016003c006893d002e1d2c41d83ab1bfa209c46240098386001c1ce800910b6215c230825316e2158c8fb84ef0ba618bc304841b1cc900260e1839d07c64d341cf8007083a19940df8cb524ba002220ec1c3073a0f8c20e922d24b910761cf8eb300110e7e9a689dd15ae2b145e2885710b63ff48ef9017083e0e7a1f1c41d0386001c1f186af16d23e4a1f1c41d000e3aa40e18bc507c6057a20ec00710b60fae323847a87c72f140e1922d1f250f5620d8ef30ac61594987862680132c5c5888b090f0e1b9435189c9130e27d49a68ac5153a2b5c2cc86c7094a128c36483d5150a234c00443d5962e2c4458487870d461b949a686c903e62a743948ad7158a1b1c4e48987070e0af4535841b1de6313c0ec86b3149d0af635186c9094612942cc88151e96239c48c82bc873f16645428b111392261c4fa8a9d14d64ce41ab831107c23ff478181730d521aac8358c471d4e034c145888b117602bc6e3439d800e21949cd439b800e3aa416d885a8387070c1bed1d510b50d4e3a58c2d1a6e265a123c599147d070e003886b10de21940e18b0f16362c5454d874b06fa001c43281c3163621ac58a8353161d07b6003862b26f24c320e1c1ed000e2194437886b00f2070c21084c71dc20b647f8839b203a13fc970939b25d6209c523824714910e6e003886b25c2001c43588650386131c16a8e7107564e6c1a9824d8a4e461a0e1c1ed000e2194437886b049a4e6c0e182cf073625ec4f88694859f2a0492f82ce87371d2c9a786a31d6e34dc945434192ca277c539907514b1070e9cd807900fa001c770881707be4cf42e6860921422e1c16781c313e229fc532906f152d0b3e5408a99059e299a0e1cd1d2522209c0e1424d83da001c432886b00f210749928c4f10c21e1404a8497049a2c3458186e50d8e149c8a0424d800e21ac432932500f207b420e8c4f012a125c4308785049a2c1435186c727622c8a126c00710d62194992807903da10746278095092e0d4c5888b0922322c5a04ac0070ba602542e541ed800e2194437886b049a07b41a0839b149e1e2c524874b0ff90e6e26382d9084201e403e8b568683001c0f684c705b20b54210886510d601e46278e710d664db20f6c00710ca21bc43581ed161e2c6c58a8a9b0e960d041becf9915050d060f68b0f000e21ac58a886506a62c6a0f6c24d269a001c432886f10d619d41a081ed050a19949a7837d14aa294c8f58f9886fb16642ed8bf106fa27c45868a7f20ea2a5a1bec6a319823be437383110e961b943c38a6f0fba2e0449f4341800e21ac432837d104e0e6c66383408737001c432886b0fda0df657f92d520c5019e2cc85db1e061a9435384e500ce0faa1a0c83b068220e21a9cc2d1a3a0d0631883ab1da90a164b28ac5157e2af45458b2b15821d2c5db87870fba0f5449f424d800e2194437886b00f201f499287c91dc20b5c9d0909b25d507b64b489e114ea2b4c5468ad720ea296a0e1ca7b028b0ebc5494113836224da042c38d0a263554592933680ab11c42604021801e003400ec00b203e407400585090a31001e6f4908300aa001c0108aa5003a13bc43081130b62104404281e1005a05140e185d320d2) (q (ReplayFast.packedGroup 6 0x39bc48f913083370d7c23c40cb8dca176c37d8fa91d4e176c824817313b226744ad884b0496205461886a7124a222c0658f330ce231a2065c0cb08f104fe3e284c680d327644ad884b07be21843c287c5209205cc3728fa904963ec46188b4f1182249448f840300d20b94142913081d73414210838c814723cc1404021800e2194437886b0012005c01080a3059e2c5a033c4eb1746385431e80668147001c435886f10ca005c9a6801d012a23a428a80eb14d62954529813f20261f145d18f990c621d24315922f0146252a09fc18d194e18aa075c00710de11349a6800710d621bc4328017003a0254063835718a64d34003886b10de219400b801d012a031c0558a7d01d6408441391f481d70d5c00388e90a2a031c19b833907be07cc0ff886114321f1439e90491fee03ac92292b281570d5c6298a84812b001c2e685d30c0a1a2c7ca84c2803b1c9433a884b005a007452d8a5514a6298c4cc895713aa29648b085db075e23943cd8fb114c2020441390208103249445b88c7102a1a94353888b24ea05f46f3812d23f9007600e8a8d14de276c54589a112be2a542cc85db06222054472879b04961a94353888b01a60b8c0558f33057900761a0808106220072040c357012a0ebc1f088e51972311c27583910726072404c8080812b0d0400ec95b133a276453a801d14f900b65358b0915ae277454e8ac513ea261c4e48a850dca16641f0835706223a9c7a78337040e081406a80d3167238bc7d28de30a9e1bec14580238a5e14c48de40218012001c435886f10ca005c68283df0f7a0e74016800710d621bc43280171a0a00844338a92804300841ce8d0507be1ef4011802f873e28da016ca5514a6008c21f902080430c441cf9020802f4d34479819b10c648a47fe91ed001e404c0058f2b1b56275c01a80190056005c01d85d321820076160813e8013420c0178095003a0024277885680130254003802f003a2f14016854900124d340e28abf15a229fc5818021037e299411483110b3227c44df897b161a20543cd88e504961a94353888b01a60b8c05582bd8d86447419e41c5812a001c017801d178a00b401081c504531ee4966885c838b00240178095003a00845e281c30d46001c0df934d06a63be20e1d363148d008604a802f003a002442b905916d618c4945401d805e070c00e885b08c2094a00ec009012a00bc0e18007003a137453f8cb5029e299418881c5152d00760e18007003a057c04a8021038600bc00e934d000e07b40288229029e4124795919113ad08a65378a9523222952010c1c3005e00740f680070042057a0f6c007037e32d46d5415fa182053c5464021a69a001c0e18051005e002442b87b3012a057c0a7802082bf176c41a8a6f1532276c4d0895f14aa4bac9d283f480a347b40a78a8a803b002404a802f038600740288cb502be215a028c05114ea296c18881c587c20dfa028c85b269a20d4216822907be3a2c0288a5314c61664216862b0c623fa2028c5db0b3210b41ab8bf11c1e01441ea901f0c5611743188f4b1982460200ec1c300124d34017809510b60f7c42b87b3038a32d487991690039071621681c5083e299a0e2c42d083e2a0462183af062213047cc4095805e070c003922d1e1e025442d885704a62dc48fb85630ba6182493e4095805e02540e28eb3152d071604a802f038648b426e8bc51e1e29940049059161a0b045818b0d269a2afc56889f1137e25ec09fc6e506ae092c0e24095812a070c004802f027e07b482c8eb3153107b60178095038648b47598daa812b070c004934d005e04fc04a80071e1e48b433a884b0662152482c8ac113e6270c4bf8ad322ba2c1453385db19821a8c1ab83d51e96128c15e85c512620354197889d0f3a07b2198c42d000e4d3479590c123da32ac007800b001a0f8c35185990bb600d400c802b1e060c547d883d5117a3d2c25185c501a20cc449680af0d96317c3758631229624d21eacfb1049a20ec41c83b50c7a229a126c7510ea6229a0f6c5db0b323d2c36784a30662171209fd34d245a025409f8c2d0c6244b209fc7d70f9e3f2c1f14095a45a2f1442b885b001e002c00687850f66102c00b894d0e96488c97a86e30dfe3192017c89b005e001c437886b0012070c04a813f09b507864139046827f001c435813f088e1d2c7cc835314f904fe0f6800710de21ac41a81e104a611840c6813f0ba643ac66a82cf0e9620ec9758827252102560178007038607b40a0825302860f5404a85610c4e18c4004886b106a093423d43d587aa001a126c0950ac23294313402f800e21bc4358009005e11ac12644dd801e002c006893c849b32fc126446b801200bc23584dc89cb286c1b08a0089bb001c437886b09b72a643a58a6f107647344138a990e96475a235c009005e11ac003886b088f2a041d78835088e20ea260c72b072111ae004802f08d511e68248a3713fe09a4529446b800e21bc20fc74b10760ebc948839f904e29ea017c02f11350a162ec82710d69092e3aa896c838b3ec42ed8599114e019c7a5881109464e1a017c24b073e1524003886f10d64d340048675005e0a144b48ab5159e15ac5468ad30be21b940e24285800e21bc43588350cea4d342ed8284838b1d2c3d4402f8012092c003886b005e2b3c1a98ad2805f0024125839f0a92) (ReplayFast.packedGroup 6 0x11fc6b04229882608a2115c1ed02be0204096871301ca038438b837b008e1dec134815f051604b4073882901ba020438c80050e26011c00a84af04e213d423f90ab00be079481e920d04550a2e1bd80bb050b06dc6a34271a30611cc299855b0a3507b609680e501c2057c1bd804704e209a425784f5221a057c1bd81ed1a8e06dc05541ed86f602ec08181ec84d309a401b4271825a0394070815f06f6011c1388103036e3ffc80980ab08fe00dc0ed820e850340f402f4271825a03940af837b008e351c05d81ed08fe027c134c1db041e08a67ff9012825b03740408719000a1c4c1bd812d01c620a413880a70176040c4118281050a09a423a8abb15fa2b342ed8228850b160c2c49013081a07b2134c04702be020441487190e26031c13484f4850309c4053882901ba020438c8005029d09c641480dd01021c64002871302be031c1bd804704e2351a096c82901ba020438c80050e26057c063837b008e04b47bf8271832a06f44118ab716422ba45718ac905c6125c5728df91e1a33b43434005800e0012096c0810e321c4c06e815f018e0dec02381b11a8e02ec0968269892e094e55d8afd05c62b32096c19103da029c38c812d013e11fc27a85890a7a14cc9258823029f2c840ec412d832207b438c87130e2e0054411814f164204b427a900d0a7a492c0eccab7042a04fc2d4412d904600540c8911f08ea0f5c2c9924b0196208c0968b2100f201ec43083a303b2094c2338ac284a72c84114c5ab042b1664564414f8b1213d42c98698825b21fc22a80cb8756066a040c0dd02be011c040807b01ca06c44138fcd019600547fd40cb82be0dec04081b11a8e03740718047012b0c8c904408181ba057c063837b008e04b46a380cb104e06f40db8081202612cc25685650aba025427e801101be482411581e504c2017c2278441091221740a7408182be032c06e837b008e0bec7f9826103b6085404080e1095e4aca096c0dd02be0dec02380bf016a02ec0818229013e04b427c84ad095e404c07a82fb254d08a600a81db104e2ff4006809509663fe2096c09f08fe42ac02f8301025903760af837b008e1c2c0f480dd202612d406584fb016a157c5e48bc301e90376385837b008e442c0af80dd032206c40398d47096202ec27d84f90a7607b68558f4300bd07a610b82fb04c1078625a81c58afa13da0afc15f104e070e0038adc83372b946fc883c82bf0dec08488270c1a184c30b80c702be0c941d583cf15762ba4780806e82bf07a430686130c2e031c0a7cacd15762ba46de8b00827f37e4572412d81d609842288345045503ae03e807905f609844f6845081970dec0238d4709f613e40db853b015742ac881805e810308ac03e80790101028e4148aba812b00dc07a808583b6084412f408388ea4ae2040c4c9002603d2034c1910855019e06e81b11a11014666e82191fe900d62af869e805744042e6402183e61b6a00ec00714a1006654685db1515005e9819252800f37a4003908080130d5450740078012008480180090042006400b8edb000e21640a78094802f002401080190056005c00e402ba00a32d442b87ad0129005e64b801700d24d3476d802a805b1d844c2880480572b044f989c312fe2a645698b051502299c92f831106ae019a00ec0090042021400c8edb162d005e04288f305023b6c00b4019801200849a68007192e028c0428069005a020c00e80810e4a215c42d885902be053c3c283df1b7201442cc85db2092002c0068f2b13ae00d400c802b0dca0c4440a86a50d4e23943cd824b116e0fcc4458065025a09b41ca4083a00a07b2040cc9700d200b40428a9d202e216a034c00710b60df41298191031e032a016c085014600b42168007192e4d3400e9005196a01a442d91ed001a3cac86080810b32204418b830d06a2020a016c42d000e325c33a934d10963d5c535802d0156216c1be80c71d16032e2e685d30c5e18147df40a38fae021400388f30502005c96883c8810b208c1cd885b1bfa0fac00340218012001c435886f10ca0084051808515022c5c09f8a98810b002401085130146001c0cd8549269a2194437886b0cea212c07580cb151a29bc4ed8a8b12be176c0428a950f3624941428a890b06353424b82e304e238ba042c07d014601ec77e8425010a35543a481e0833724ac00340cb8012008407580cb027f04fc7cc40cb8012008405180cb146d04fe3a489e881d7001c4328a4f0197209c003886516521f0c43590448147144c3e1800716ea2cd431791a312190086003886b00424b8204ac00f1c7900860048021012a001c43780a30899025609f80eb25460252051c0070012008409f886501464d34034839d01961b9442080811022204c18b808306a20d740cd90f908461e1461b83468337404c0388b8e81070e3c1d783270e4a3e64472824b1f624e7404186e512ea176c5f88b81114e22ac61888df11d622bc1f287da810321041c78007027e1c9433a884b03360d7c04090c1147e09a45034081875e3ec404081bf93d6209c4e8419b90820e3c1d780070e4a19d44258fb101064e74040c8e50b32176c5f880810f35032e07581c2804714a401187dc80d304fc07583270cea29cc4ad899d13b22a1453a915714fa41242ed86e500d205cc87c87851f52066c75380cb1022092c5c08bdd169e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x223c6e2845f0b550ebe31982cf04322cc45b8819106950eb60728b7a858f213c1638852873f0dec5d5439d8c7a0e6e3a88838872b092c5a7438d979e1e8c2aa86cc86ff204c40786ed16da21348f043358c1e39f200dc1ff06b21bb4364881106720cd40c086a50d9a38fc64380d101a62ce4445801b1a2d003e64786da8017003c006800b1bfa209c488437d9b62364434143558b1e1c5c27d4353860e1c5c66f43418c2a1c5473e433d801a002c00785d513462acc006800b001e43042ed8f7d129d0cc602c82770ed10c7e3b38d0a862f167c354881485972b1c31a8b1e853f481c14f90cc82bf03940708c1f006d023e0af82cb0f6e023a186c0ad0b510bbe83086dc85cb2ee46ed80e5219d0b3e59884bd04321bfc96b86331fe24bbc66a8f5f25450af64f1800713ed0aae3318a6d000e297214fc30f00ba0c22145ca9f000e2a3a138c1c3160109a66ce87ab0a2e1cfa12ad07d202508f697d8a6a845708bc19d42299596166455c421594aa3dcc535420f874e0e840c78ec683e336fc290923483db2ed48ec833a8357085455b415f8596304a0a7c0e3035602ec08e414983fe127c3c886cc822708645bf40dd88be129a05fd2d90a3102568da919281032f24598840f16e101c6258848309ed019e023837b03d201fc18391131fe601c40d8806700b20ab414f82ab03ce08f422d918d0322184c08e80c520be020436a84df26a1020627b87ef134d019e023807f060e0dec8898ff3042602040d88c2303d2017c0f88067191a12c424184f7012a044c22d819102d6047204ac7ef2211019e1bd80b300cd020602d805d0b1607c4245877d25fa13da03fc37b008e020411480dd0e1607a4885814900be01fc18391131fe6025403881b1023a02d405f84b1191902562c581e10f6a150c403407f808e0374385837b03d201fc05a8067001602543098617096a209c41186d70f7e463a03fc2290292017c06e837b008e1c2c88581e9012a183430b815f03c2053c258807e82bf1c2c23f807700fd053e114814900be03741bd80470e16442c0f480950c1a185c0f0814f00ff251c039895100fe193c003878518aa43620a7c095008e037438586130c2e209c1d6937282930374385815e81bb208c041c0950c36183411486130c2e02041bd80470106029c41380ab1a1206c406e81c503da0c1c2d7814f014a083c0a48bcb252e04b2107c58b0026402c27b84c904aa1594592880683db209c04a86170c1a07640038acd15d245ec57b41d9904e2b7206ec827012a186c06e81c5800a2b7206ec08106f6020c0538d09036208a40558047104e03740ed81d904c20bec488847f038a003a0ecc08106f6020c0538d09036208a40558047007211fc0ec89ed038b12b40e241d98072025430d861701020dec04180a701ba08ec0a781d9045202ac3098b9708a604b443f82d9017e162c40384710e9215143138ae51bf220e20ecc081179a04b416c82d710c1053e04180a701ba08ec040837b1a12209c04a860d0c2e0eec21d844b172e04b416c885d022f2b345748a6114f62fb458040dd81020dec684832508923fca041c0950c1a184c30b85d50106125c41381d9000e2aec5668ae90b3216a471786352291020e41380950106045c05a8229041e037403e860d0c26185c30d85d501020dec023814f03da09840968ff3039e2f3418f80bf10fe312a041c229041e037404a860d0c26185c30d85d506f6011c41380ab029e15f404184f6845302041bd80bb036e3422107c8270102011c1bd81b1023a01e404a860d0c26185c30d85d5029e07b47f9812d063e103c64a41ed829e0b7c18381d91646001c55d8acd15d2166493785ab08ea16a427b92c70c6a15a475587e0825b0dec02383e904c1037604a860d0c26185c30d85d501020dec02380dd016a002c41380ab05f63a7c096814f800a0762096c00b04c227b47f782d1025a162c403854309ed04b60ec83ad189e2bf456682ef164a1d0a06ec04706f6025430d80dd025a00140a780711202471a0a7c081008e0dec08e82fb01d60c7c7f9412d812a183430986170baa076205fc37b008e4d5c05f805e81bb011c1bd80dd012a183430986170baa045c41380ab03b2185c309861b008e001405f83ad122211fc313853d09ed02fe1bd8047060e162c2d784f708fe00e204ac08106f6011c0918c070516359405380bf016a06c4411812d01ba07b404a8229029e37a4002820e8453025409680811aca06c4023837b024602fc385882703d2003c7fc414f829e083e73d84f9252614ec9ab805e812b0204023837b024602d46b281b1025a03740f68823017e029c1458c07007612c4238820f012a053e38c814e812b02046b2804706f6048c05a812d0362037401d84b1001e3a7c04a420f9bd20014313900f1cf507b62e884af134504b60408bf903da011c145812d1bd20014107830100be15f428291bb09f9083e0f68081008e0dec0918de9000a02d414582611fe6073c01c81e5095a443c02f41ed8516011c38584b509f615f402f815f83ca0c047f9412d9bd2208c040804706f6048c05f80a7180e053a06ec1db041e0032040c82303da08ac09680e501c203740408719000a057c145814701ce0dec023822904d20bec16b8259207a076c02f803708fe142c5ea4269a02610ac25983bb074e09dc13f805f006e) (ReplayFast.packedGroup 6 0x176c29484a11c25003640c81870ece262c30d80071d0e1d943b1875b0e92189c5a28ff70e7618ac006815d1c9a22040ea862b002a001c413821b1cca18243f985cb0d3215a4271918906f629345258a512042087450c8a7d0f1e2d2210eca35142a48c4523421b8b9a174c30284c283ab086c35b81d4830f18b40c385130e6e191c006821d0d5a1b62323c1870ece3fda0c3c767030d18b63b3898b0c5a3e54039462d8ece262c9138e868c373a1c09d87670c3625541e2461b9d0e04ec5c987670ec6113430d80731ec2413230dc44d0a2618bc0b1814300be388403946198b32176c5d745f389064cfa2f7c1bd0c2e1a622e4c00b0f7e300a2dfc8130bda16a20b4c54508aa114c0b482a900bd0fd61fa91428b77439c884457d8bc20b1c9ad40df81c6037c2be45b1881611521e6c3cd08a1167e5758dc915e9165e51c83ed14a10aae52f82ab14b515f675f80728ae712f436b456d8eae3a4a2b5c21316fd0b4e1698cc900aa4cb22a5cb631e3914ee661800a814b02940394527882a115a074c163074500de07480368a4306f443e845a8a373f8c07382f51b750ab62a282ad1a621df43c0445d8a8a3d8422e451788a24b8c85883468a130bfc88a44f7837a185c35041cb8d4e20540e586ca85df0bbc36b44ef947e2904331801c89cf29440038a40838f071c00f40b9817201ca26fc45508b60b3404644dd84321c1499944db8f5e1ec4005439598323ec41ca44c98e82158c3a244c78f7e357a260c36b179511ee20b8ecc88f301ec03e842688d70f7c66e4467874e0e840c7842888c328ec2ec8a3e88bb0e8c5a3816300bd113e3348d8e889b3e545af8072878b09fc1d3433190fa36b2151c4b1090213ca128c21d13621b62127c4bd0b9504662ee81190baa172a120c54b0bdd08ee15681ee8233177425b80e19406283c56185f3155d00e641183311d0e038405a803900e6084c0ed81d505461cec733823a807303841918039097611c425e80e110460cc4743837504821e143de87c10da21b54005825f04b606c408c83010f06399c29f8627049e1a644e6424f909e2b9a120c03908e2208c1988e8712c6151411dc62715b900e607080b5105201fc41183311d0e3e1411d86e1042600e44b08adc84770384414807f10460cc47438f850e6e1ce405a832308e601cc10981d4831b10241d040e186ea0c9407081b1031a09043df87c10015063607081b1037a0dd44118331015614e474390711cce470c4148749031a01f425d8073236604fc8db418da3860dd4005844d05f61c242298d0510fd03861ba8823066202ac29c83251d0e41c4733882900fe3e1407082fb04a208ec12786d90dba4b5c08e81270f0a1ef439c849700ea002c063924b0b9206440c683a5078a186457389cd109d0f161e28ae708c23162070c375064a470c228844f103a117422687bf0e8e409c8448ce716be029406380e10482125c230c46115c5090636b82410dc111861718ac8889b1134996800a88bb063c936444f86ea11441ef91c300e611cc25d844d0e8e1e145b8916b0f7a0f12226d02705a610ee204800a878b2144573433180b601641e680bb22361e0a17ec18b23924bd2134ca1306b629b20d7c5d30b9a12dc31140778e0a0c1c12d4075a1aa431a039c07300ee01d4005403b835e2bd401d87490eba2c7c41c8a5110520b2a01dc03b088e29b438287ab163a3dc44018805153e0b7c1ab8331163e0f1413482fc878b2a7c53689cb150d0bf63d5870500762014181805f088e29b458e8f71153e0d5c17e82df100606bc57a873f0ab64104005813308760e8c1e28a5088770f7c0c8818b086a068c5288a1306f202ec68443318f561c1401d88050606200c3a0873f0a66017c32c86d71b8243ec28b403b8e0a1eac21d875d0e7e3d6c32c86d725b2084c005803b0662017422e43318e0a10ec3ae87ab0e7e196436b82131eb64b64005803b03e6111c5368b1d10e62a7c1ab805f066232ec543403b88e200ec02d81310a2e194c315443b835e220c2268705060e112c0d7844714da1eac58e8807087607cc36b84970aba0c3c0338ddb142625e456c835b01a2343a225c7ab0ebe201c134c5330e7d06be38287ab035e113c134875f0b1a201a134c1af10e2113c58f87051eb609a43a48ca30e0a113c7ad82690ec234c43d586d708961184005444b889620c457342698f56201c3478587001648941344461968a2b9a227c7f906061eac227845da2522b9a227c3030e0a1eac02d844f08ba1cfa227c2fd0016355457341af888e29b438287ab163a113c16f830706060bf454f83570486017c0d7800b0852161c40187490eba2c7c4e58a8708c21a740dc90c320320e8a230cca3163d06be3d58705035e1b62121c75f0b1a200a0d7c447089e0c1c18187050f56090c11d81af0eba0bc43a0873f100621246e08533212106be58e82df14da2a7c1ab8b1f13962a1c230875f1a621fec52881af22b21a72230c7ab0e7e200c299845d88963672227c7050f562014226c75b1601112e7fb8516889306f430b8d64888f086421dc7050cb110963db87b50015107e34e869b0b1e1882201c4b5134d0fd60038ae087e7001c57143eb8dbe002a1f4c29d01190f9600a805d0a86416a1f1ca750622296a1f0c36904710f563d98dda879f264c2dd8d7286ab185c02383548793)) (q (ReplayFast.packedGroup 6 0x1ea64c78425134d1e764c787878e0612dc62d8d4b01de1e1a3c9cb971489110e22188068dbf263c3a486df06ce29123c8cf29131d1b7e10c907d0e0633745cd81910016109416692af0dbe138c403478d959a214442783df15ba451c335878d028239e44c5862a8f1b2be43a8875313d625cc4db920b14f635ac1d9883d148a18c41b28e8d1dd11a164028d570fa915e657c87510ea627ac4b9898f0fae333c02b8c3112421a142bc855104e11a164f589b715f21a140cc8add000e2c047608c54838f1d244c7877120562bf42c6887d1ee2201416f830500be2be44f589730296093446c898f0b1e2a9c026858d036a21f40e38a0b148a0ddc85580bb1d2a11520e3ca270dee20d406f8af90ea600fc4da81c7046d1dc643e84251e2a1dc23c5cbbf172d1e1e212857301d91dc6212800b05fe20123a7c4bd097e03bc60f80ec8e43076c03b456f86e215ba38ccf5b0015057e25e84bf02bd172621288068adf039c5cd44cf8bca44dc5748853058e36c42b78de5199e10e2266c307100d08362f2913715d24994667856f099a36c410644cd906e48ec94d420d8bca0b1c429898f0fae10e469381790c9e0ffc0c0868514c2171c60a84cf099a2be44b98a9315ee29ec3a9824d169e3cc446f88ef041a289a21ccaf908231d4c95a41cf90fa161c2b38e530a0a073a1c7c87d0d82394c0e7c05f13160cc206fd17f0e920d4438c8721144e29146f48afd06b229840e782f5084a0e3c5cb92ab068e002c10f8b7d09761b5c56e82a101bd0e3e0e78719144e37a457e835914c21c84522851b0e9245fc3908a45039e1c645138de915fa0d6453082f5084a43541c784390dce104458083df10a62b742e481bd228d10e685584390fa517264148c4b087a0c142c3898b1ab90e3e3908a271bd22bf41ac8a6108222c041ef917f10fa0e3c21ecacd17622ba21c7c719148a289c6f48afd06b22984390851b039f29145138de915fa0d6453087210e320d448bf8749071e0f847f1872707be10447778b01039e074c2e4843d08860c9415880bb107e017c38f8581191e201a2e4cfe307c23bbc0e7872701ce17241828439064a02ec41f805f0e3e16046a288028b93355c2e4871e871f070c57f8acd0ee237a457e8b5122821c842168719160248ec55d8bff071e18643a788371d4a46f42978af913d62bdc5b190851a7e3c6a3a7d17f107a4a6c31881bd0e9d1dc65228de915fa1da62ed80a28e9f455439cc6171e991cae3368fb68e531034207800a8e4f43541f045038e12140c9824721944e2a4c1ae90828e33282c51383610e2b37a457e470990fa42ac22a845303761bbe182805e8dcf1c0c368c58510051b3e43687b31f951b2e9458e3b23951b162ff86c3897e172a293c1b50a4d1aee5e787a31d951ace7fa8346834f05e40d346b18f462e12357c7ab0cb200b46e046ad8e0a0c1c7b8880710fa41021cfc1bd10fa0e7a34fc0430fc51a560da869e8d270604429468b8432336c1b58ff481e70644079467f8dd22d6c4088b6c8ce7204436183388ce306f41b684588ccb176c53a46618c7e0c32329c63d203646f21cecfb1073a30c47858ec110a1193e1f88cca8c9b1e5c1f788508c9737a454146478cd205e434146418cd23e3a040c6ff0102336a316ca85104628da27bc86f09ed186e0da869c826304c405245d995e615d458b45d18bb6485a0a1c5f717b104de09e931a80e704dc0394131826201ca09ec13d00e503b60768072816702cc03940b7816e01ca05ac0b500e503160a18072812302440394013802603120a3c013028d0046008814681e3004407840f3802203ca07ac01101e91726259860d0ba1165e0ee825904b61c4c02544a58b0612cc27943cd86ea0f3215ec1bb0d35087698b8b1e83ab165c51a418785962bd2045cb1f1d562142043cf590b91003600387630eb6003430d8a4b148e29445278a43146e26544a989d100672f943338779089d008e4c48fd100e50036412800d1032001c0c387630eb619d430d8e8702961d24019803103aa021c0118ad712d22b644f08ad5159e29d4372878f109e153c12588e51f15021e5618a73158a2b1c4b289df010e2af2011c7490eb61d8c743814b000e186c0c3800d006600c40ea8675210616642ed8bf100462a1c58f82bd1616092c472879b0dca2d3c492891f043a153c33881830b8a1ad4045421d9c5e1764252808b8d8a022a011cbf10bb616640188baf004629f458489ef0ef2092c4728d8b1ad6332a011c5db0b322ebc5f880310dca1e3c5c48be51c22008c3ee87df030a0b0c45788b3123a30c446f804305d2321c25081cb041107564bf89f3162e2c645608b0515022b4c6f0883b076220e4825863d03aa30c2019c75b00664ec20eacd6b199622ba006c76713163a1c313800d0c56145409cc13900e500ce01981870e9d00ce0c387630eb6001c40c86750c363a1c0a5874900662b0c5398ac5158e25944ef808796561e3c3ee883911ca1902019c819000e1d8c30d8e8702961d24019895b13b22a0c5428a870dca1e3c427883b04961f7c366885105263d9c7364033800e30a43c788511032001c3a4875b0ec619d40ea8e870296420c1fc83fb0f1e1b9442787dd0a9e021c12588e50d9a39b40198bf1112d075658f89c913ea2c6c75586e50fba213c2a786cd10a21de41fd8897115e) (q (ReplayFast.packedGroup 6 0x1f5c53d8151137e27c40c08bb503f6070c8458b00830305cc0e1842a82a3298453d82a304e20c441ef884b085605cc7288bb31d3a0ecc20840db906a263c38280df001e298435f82a30fae0acc06d83df080e104c5808bb314f60c4475e8439009e0ecc728815081f32ecc42982a30cd210e44e98a7a81b70acc4c78705105a003c151874903862c0406d8acd03322b740c08ae90cd203e421c89d3148a00bc1dd8b4307424bc413c84bd0189060603c807d243216340c08817267a14642e686890c4d06664c7870503862c041598703154e20b40078a6105461d24429899307fe00bc0c08ae90bee333c07c843883030bfc43e92190b1a432484a81bd037646841c0831d250105464df908a81f3199c427879f15f1036e41a898f0e0a037c17f82b30e062a9c513800f14c20a8c3a4820d199a48642c680db087219ac4c7887d05fe264c42785570f3e282c53f81bd2191036e4c7820d10fa17940a5805f148a0f2c384845706ee065450580d11bed003e4c78749106a003c07c80db159a070c58081511e52037c6f48afd0bca08340cc81730cda214c0c085c715ba125c0e78cc900150666522800f01b6070c5808acd04420a8c0cc843903f20b8450541f982a21d244c7800f01f2036c794883503862c0406f8acd041a179417a8771100206f44c7887d12761a74308863103f22aea110c835131e003c07c80db02a23ca406f81c3160237a41108afc85c317944148abb0b321982110ca45159a2b741068365105a132c4c78af90f4221441ef87090b1a19144148fb482a3036c566883503862c0400782a31526054451380df20562bf437b820d0cea193c522822100c60b841f7843509d6214417382c50f4208dc4bd803f114908860cc864f0546088468a843885471d4457c42218c9e14c40cc84391f62028a0ccc6190145054607c879081b709c40cc80db02a203bc1a78219144e1b4c1a48079097e125c07c800f0996263c15180ef069e07cc1a48351131e1d2457e822114160f8452242218dee17f401f82371e3213520a8c22101b6066425f8497001e263c4cd800b069e0d1c15980c70e9e039c1a886e30e021c145058afd144e17f401f90bb09aa03fc6fa852b0aa20542110c0db033212fc24b800f131e08844cd800b069e0d1c15980c70e9e039c1a886e30e021c145058afd144e17f401f90bb09aa2ecc42980ff0a5605ec0a8c15108710a8e1b78607105e0a7a110c199097a12fc110930915b9088606d80ef069e0864513834906a22ecc0b987931526472c27588370a620cfa06dc199097e03e44c7883507be434c54982210016108c20c8b0101b61c143698a2701be0a8c17086cb106e10c206dc19921a620d425f82210016108c580818f01de0f7c25e80f9001e132c4c783350432087c5138091014a029c06d829f068337a444140db81de05cc2db83270cea21e43038a0b15fa42ec06d88c31766214c494866e866b03e436c42218332434c1ef80f905660884210841716021b64151c98f0e0a20d406f8a9301f213ac3658bb3106e14c496084388333174c4c780f903322ba462e80ef01da33240058dcb0a1e2b720ccc98f01f206647e28afc8333263c07c81990e0a086436d4199801e17dc0cc8a93106a289c06f85d3018e039c6c38a0a833303e462e800f131e20d42e980c701de039c0768a0b0ae63ca43708cc90dc61c0451380df03e60d0c1a2800b15fa00fc2a485fd046e03f407f82df032a054422c845110fa21b41d58ae9160220f40cc85310cf204de163843881f304dc4c7842501f22b3407785d2826f263c3d98b01084a03e456680ef0f0a1b543d440f9931e1ecc58085b7084a1ed43c2878c801f263c553800f019f1ed4201400f954e1e7456686df131e1c0c00784b10dae1e143d98b01019e1eb41a083730091033e4c784b10e061b5c3d98b010f0a4b7c3ce8acd15fa033c5058c5515d2163c30b80f909e60a8c23a8cb3157646f431892b715b903e64c784b10e061e74566858f0c2e13cc1518475157646f42bc86312465033e4c784b10e061b5c3d98b010f3a2b343db878525be0cd436f80f700922b7462a885115d20f7c79a8cb309da1e4c2bc400f931e2a9c38180cf001e109498f800a801f29144c7870318b603e41b2800f026e15e60b9879d159a20d436f80df144e09c48e58531106e2a4c53d8d8d07ce19ac275833f88620b8421c400f87be108c19f800f160103e619a8349031e1ec2067caa7019e03e44c785790c2e163c19a834906961ca410f89ed0366106434c81210c6202d494a437390ee0dcc4194579866a1e745668ae915ba001c5808bb107be0d2407cc3691489033e553879d159a282c0678ae90bc62b740038b01226e15e2067c98f0b1e1b7c0248a0b092e0cd43ce8acd106a037c38187490c2a2bf43de8803100e21f443582df15262c040678abb0c1e03e41ef8f23069103e621a8add032a190c34c40cf8bd216642e28e490cc2033c335865308720fbc21a843101f220dc2d447bd866a263c3c287b30daa2c043d4cc9d069d0cd63ce898f0e060cd425a84b10f522efc3d846158c2a163c43b881b1cfe164c34b47b1a03e2b723d4c0e3183e2df219ac79d0dbe263c38187a901c6012436b87850f662b344c787030f620d0419a8f3515fa2aec1eb8475237a18c49258adc8f632c043d6d137109d) (ReplayFast.packedGroup 6 0x4d449c085650fa9018e0e18b01001e0184549806307e201965b1885080c702c40308a931bd22bf40e18b011f3a132c0078f1f22821ac415184391f62228a030c715038602c4030935300622ba45538b0115f21d4c4f580b1001e45044b982a30d6245344cf8c5719f63c6c161849b1cda398c4e988da80c300c457480b1001e450426581c31602018457c89b713d62d8c7ed8cfb1e3619a40318a0b131a019416182bf0cb6149439a40658546263c3eb8439115e18ec0cf4063906a018c0078b5101062912031c1c31602132c0188ae9085a02c4007914112e60a8c1e38fdb15f227ac3a98cfb133e3c6c62b8669058639b444e89d312260cb420040618062070c580913711c602c2018c1c30061013e43e830701b500c64c7887d105a003c3a48061009e2a9c2c78031060a018a018c98f00c2013c553858f001e2d448a08b0101621aec5138031141621f4416874900ca2aec2fa80f9026e06040a8884e830320b43a4818510a2054656e8785000a200a09bc0b1054610e488b8af881f3263c0328abb0296017c3308599159a2b7430291e680cb195c7ae404f801e2d4441a80df22822c0405886bb078e289c0188a0b131e21f433a882d05461d24265803f0e3e019416f830505fe26d411b81fd01f2200c3c2884f10a22f740c28439009e225a07cc2990b1a161c02f800b029605cc95a4065801e4504058898f10fa1d2440688050d0a16343c282db16da298452283650e110186030806481b7163c82b4065931e01942c68f3d148902c60078af680cb263c183887d105a003c3a48063838a2032030c3df131e2c0443e882d001e1d244288785038a3dc2018c1bd131e21f4416800f0e920c6c56e800716020014018805d060a1a1440290c90f0a0b6c53d8671249d00c656e80071602003c78f898b0d3618248aa400f8e2a09c406d8a93001e29841ab92cb09d6036c00792cb05462ecc018806100c610e2018c0db001e4b2c5498a6106ae01947c6803080cb036c00792cb10a21e145498bb30546263c03284390c9e2b346ed8a45154e17c4051406581b6003c96588510f0a263c15987a1148a01945538ddb0ed22b32032c0f915d220b426581510bca461419e86c5159900c615180db152603e44b98b4f11a230c4492800f14c22f8c9658bb310a20d5c0188065058a0aec7d58435016203443374031801e298406d8a9317c64b2c5d980f915d20d5c35f89730546263c3eb84390c9e05e40c18ebd159a10d47d58315062600c411a8aa6806300c46188b4f116a222c48f820b1e261bdc11784d508be135a07cc0db1526003c5308357054603e409b81c316024b2c5f38d2909d621445d98acd08720acc162800b1f5612fc64d40f9801e298406d8a930cea0d5c07c8270826f003c53080db03022b3409b8a0b01ca01ec56e85d3097a4c2209bc00f14c2036c09b817315260d5c151898f202a068c53d819916024b2c5de84eb086a214415d843883331ecc5b0418195262f9c1384137931e17ec2f085ed0bee07e45058acd15762a9c1d6842481b7263c06d87b316021e1409b800f14c22b745a0885114f60f7c0c041518baa17942fe8acd2012282a06dc0db131e1d240a88ae910fa071c401415184e219d409b800f131e1d244258add041a18c431a8abb054229ec0a88acd194206643568626854310240c0c1811489083656e8675026e083441e80f9075608862048d40841b04dc03d80db106a003c530898f0e92037c1ad83071416201c0339041061e14f43134137826e2b720fcc98f0bc217dc5668ddb154d04de3a4898f01b61dc40078007026e29ec0a88acd000e2c040cc898f039f109436b84bf0e3103e60078a6114f60c441fb80f915d1066641a800f14c229ec18883f715d2037c07cce9d01f105465808ae917da298209bc0070e92263c06d8771084a003c5308151080e002c2a48bf7159a04dc553858508861b9a0a8ca45000e1d244c780db0ee210940078a6107762d0c1d0813b02a22b340cc807d0a9204dc553907d0b0a13347c14137960244dc57484cf0c7604da0ccc00b05fe09bc3e588070a7a017a0a8c4250ae603145fb8c1e81b72be40fc800f14c2263c3828add000e2c040e78151105a0a8c06d8173033210e4333866b0f3e2ba4566925310fa06d467791790302115407283808333001c5808a45030229ec1fb8311076639420c0c1411685036e0fc800f14c2263c38280db15ba001c58081cf0e920a840a882a3084a002c75f85490302066421c8ae9228e274c25f8a4514f60eec1d18f8321ca03120fcc00f14c2263c381870501b62b740038b01039e1d2415081510546213c429899307fe29ec0fc87530f3e4ad40a58a4507762d0c1d08141207e002c75f80c5167a017c2c085050a8e1b045838ccf15d107e60078a6115ba001c580898f01b6214c1ff884f039e1afc3eb89bf13e207e40058549184907e656e80071602003c530899314f605440a08b431491073e1fe88510f422be209bc2a31a5204da0a8cadd131e1c1441a80df01b60544367800f14c22c04204800b0a922be421283df10a6060415188510f42104452287490542066457491470c7612fc41e85d302ae031c19b85bf014506662c381cf0ac20e3a0c0c00f14c2263c3a48ccd1a522b3456e8ae9097e073a0a8c3df131e1c14513883501be036c0078a610d7e)))) (q (q (ReplayFast.packedGroup 6 0x22ec05783c881b306fc26a8315105a2c8407b88510f423b0445d8827015e11f2030c82d164210b41c880d910260c442d480a7067a0c94413802f207e0e841ef88532292018441c433d87560eec41e8a84857f20b4590842d09960afc1d590ab0776143419e8391107a03641888a84867b18c4944831107ee0e4c0948628857f20b4590842d09960afc19e8ab515720e443318bed2512271c226433d899620b4590842d057e0f8c9508619199a2fc42cc8827075a16ac296833d06224a24110847d05662d14005447d837e135418a8313166e0f24972433d837e135430c8ccd1d3a0cf4457890508f9119606984a8875b06fc26a8827254220b45908619199a029c0ac8325207e0eb474e88af117602bc8a38dee875b0c44944822107590f8e41380d910260c442d4802f014e0884192903f075b0e841ef840710a2002c3c289e5214d0afe4168b210c6221a41c8882701b2204c18885a9005e029c192831d207e449c90e915081b313540df8ebd1d3a03645658af312de1864329883d107216e489540d9837e135474e8ebd1b6222bc4598b37120a230c1d6896914422b5c44683cf0b3a371406c82be879f169c19e852f08f90eb60df84d51d3a3af46d888af120a3c0c79b8c6308ca14a423e4391956a2ae45628ccd0cc608da1bec01d087e20a457380f7085a208c4168b21139a04fc42983ff15ca2b6c11bc4d5058e333c1be41d98b522ada018c1bf0bb62fc432a401d83b2185c0de860b10460e244148675087e175c03f84cb006208dc00e8ccd007b0f8c75e4031837a185c01e84cb00fe175c21f86751052182c1c490ab10460e4400585830d3218c41bb8827075a029c0188ad71d5a2b121d6c325024240fc88f83a68063262c318800b10721d2401885131ac60eb4062862e872342ac0b98221046f13540df8237150a2a1c53a895b143229cc5408fa70c32176c32986f3113a2cdc49080430b72185211bc1bf09aa0ddc18882a11ae63a741fb8fbd07222d0201ec617037a208c21f85d706ee01e47bf803d037a185c3058389105219d403f84cb216a06fc26a83772156197415982370cf20c446b98fbd07ee2d0475e8391818e2ecc74c8121115201ac1e780bb119a23ac40a805f039a0a24396814d87220e640a6817c8cf306fc26a82b3085a2a1453a8a1914e62a0466686190ca61bcc44e8921008619c44288e090f0a29fc33c845122e61d2441c883b0fc6056c1748ef68cf30b7c1648bd28ce30f7c4268d9908a108de4c9885307be19742288a75143229cc54082df18d61bcc19982368cbb101c1d082c908a1195675290848c2b36045a7460b8b12191434c45d78bae0d6421f431b90de0c6a303c45b0552137a2f1c33509bd175e03f8827144d171e2c7893a8b5f06f439c458185e6002a2bcc6f1187d155e1b583ae8a4f0bd4292c425217113b687b85d289af0dc45fd44d5932a209c4db44cf8626454a213ca590bb6296a169c479084e0b6c16944cda3522a8c2f88ab4893713bc521413384fe09dc09e81330a16017a244c07900f607e42334481836240ec6b2446d907630ac42844638caa396a22fc7170b1e32dc1a9804f060e1ee400581b50a4e3d8434e4443860e0dec2d7407380e6017a21cc3670432431c3858ff4886f1514640885088471c443ba438f8c120e3a210c0631071105e3ad81c2882307cc32c44038dc243441a541d79ece075a1eacedf0d050f2e0da869109b645c21e3c3770a410eb628a8f9523f6262a1c7c58712750e0608e81210c2e01321b9c1bd0a420dbe2c38d5710163d843f3433f806e002a19ec4631b650cd602e80590cb90cb67f18eef04710c7619281ef904e07ba00ec01d16010836324898b258609dc3128513041a0ea2002cde900090076413801c85df012c6a142e79d36002a170ca6d06b228ca15fc1f706710a8e30684f509fa12dc00242a198522c0214cd2ab251e0d22080c15302ae0402145c589091613f2107ccc50bae11d4340909d1c5d04c68288130841b11ec20c800a83fb0e84107846705ae1b620fcc3a10832105c00541c78dea0ba43ab8c50838b3aac58441c38f561d020cfc0b9014906663858c208303198c1454151a62640dc4034137896e1bf430586dd05de074c67f82350ba639940788191026e0f5440f8ed8826f03ec1d4802e81f3075442840df85b647c2058c1b50015020e0738c7117720132031c71504e220b400781c500c62a9c4c780f915d2163c0308a930162003c8a08749106a020c51380df16a2054435d813707e205e442884350f0a3c5a0a8c00f01062d4441a80df00c62a9c4c780f915d2163c0308a93016245043a483b71f6220f455d863102aa183c56e843705be201c3c286c7092e189c91b84f281f302c40308a931f3a0a8c7ed8fc11aa610e2041c0b100c22a4c7ce800f228225cc1518af913d645343a98f1b19f6322c1f88083186210e473688b70aa63dec32d408380c62a9c4c7806115260a8c4b980b115f21d4c4db89eb1f3a33ec6e78ae90b1e0edc7d8883d157618c4307869915ba2e44041901881b718ec41e40b7808e02142c786171a9e13f423680b516fa048a041c063154e263c2c78af9008e13f4240848901b60dc404180bd016e017c10883030b5d036e030800f229d020e4c78063154e353c023858f10960184058800f1a8e06e478d805f2596) (q (ReplayFast.packedGroup 6 0x6fc6574413837e22421f4c4d5037e39ba1f1c1bf11f90f560df84d5112d0f3e26a81bf1e150f260df84d51b9d0eb60df84d509a50e460df84d521150df626a81bf1d810cf626a81bf1b410cd60df906e862f06fc842430b837e166a17bc4d51cc10bce0df84d51ce50b760df8e62857f06fc6c242a389aa06fc2fc427b837e13546b5427389aa06fc6f5422789aa3642110c4d51389081e26a8cbc83f713540df8c4c83df135444741eb89aa224a0f1c4d51115076626a81bf166d066e26a81bf116506060df84d5115d051e26a81bf113904fe26a81bf115101ae26a81bf00d5043e0df88aa80af06fc02b410b837e229a081c1bf169d03ce0df8c3081b32a440c08a8c8197362451340c39576026e2f88aa6801f003c41c408d869603cc1a34087a4922c2a030c71709e50076385808680230074680801d002206f430680610c1642ac06c8cf280c30ddc00e80110136208c0de88290c1a01fc41680610776030c43780cb0c620cd4413871d15ce399c0818a2f011a11441ef840910a2002c3c284a507ae1cfa081c82d0205032e008801d037a183406585890d31032e008801d06ee026c03083bb018621bc0de807f104e2b9c2f785690196042c570810d97122bda085cb510ce22bea065c3bb06ee48f442989c707be04fc9bb83a0813718342e34061803a00442db843f0bae03dc03090ab104e030c437809a8187208c0de860d105201fc1bb85e31c8501862eb843f003a00440de858916f2066a008c0111052208c03080ca8023018400e860d087e01fc1bb80c302160c940a384b7095e12cc05a88270022041608285cc80232d4424b801103620394092401180b60044005918b136200bc57b8311021a44cc13d87470a7248ba085c0c300ba01fc08581ee821b203c6228a22821707440f180c300b6018400e860d0b6e10fc2eb807f01ee04347ff8b3f0022002c1d3809b0826042c430880f14462b7c3c28f788217104c4308a7b0f8a4932081d1c122b5030e0a3801d0186042c411860d087e175c1bb84af0966043c0db805f0b9a040c79681df0649043e41685b706ee03dc413809b0b9a0394005840708aa114417f887e82171834414807f06ee172c086810f0b9a12cc005882705e6104c249830b09fa042c22882f71d5e2182061c01d0c1a01fc41681d9036e06c402f80c30b9607ac25985808187007403f882d018607ae67f84b71f3d030e0d8801d0b6e10fc2eb837701ee1c3c18281eb08a6030c0058407013507ae18285d7003a06c421f807f01ee111467f87e90e1e1c0c2db84b30136002c139826f044e0b720ecc823003a18341bb882d028e12bc25984e90356049409380e50176002c02f82f703be114422d920d08261fc443f414799fe0072030c0612156007430680d90b9504fe02f80bb06390366003801d0b6e10fc2eb80f7104e026c11080d880c30184411882d000e00742db843f0bae01fc1bb80f700ba051c43f84df077604fa0d5c0b51e5a04820a3c05d003a183441693830b16051c1dd822101b213cc2a092da828f001c00e85b7087e175c0a3419b8b6e051e07b813f904e026e0df84d5160229ec1888b4113260fdc04c8ebd0ab2000c6264099837e13541888b4113260fdc6b98e9d1d7a1564626806b01360264475881519b20e64146872c80c3208c416801d0c1a01840a3813f0206173209fc1b1003a12cc00582ff095e20b49c1813f036e001c306843f06ee066c855805f064a41c40ef81eb005e3cb409184e3100e1e145a08b0083370074416813f036e18342c585cd02160a8c29a8541234d051e9c1813f0c1a051c2c584fb0216173a0a3c1b70c1a20a41bb90ab0cbe017c0a3832503be173c0858e271e5a26e427c41478c1a040c2e7413f836233fc06cc3bb095e12cc005840723160e8413c80c480c306c400e800710460ddc416887f19fe12cc06c80610015036600e88230362001c21f8195105203dc21684b70966002c1598827037e135415091e315762ba453d92530bda19a418883f7038a22347e18b9f13a638546f540618776468200ec8230bae10fc00e8829000e01fc1bb80f70996036409f82bf00c2066c0a383df082610540058a7709aa06fc2a487d7105a2c840d584cb06222ed419b81f320fa41dc7a28eb901a607ec457891d03b2014c0a983d483b306fc26a88af117602bc0ec41fb83f6081c5144147800e066c1d5886d08aa114c0d882ff00161ee442e406190da001c1bb83bb1732102c0308d3b08a606c41828147002202d418e42bf800e2b8415f831686370b241f44317800e2b945648007027e10b455b883d1072092c01842bf837e04fc4168b2103560c440cd8ae5107223941d98755062e2adc5f882be862f06fc4b48ab5057f015c48583ce81b3001c414807f06ee06f430b886f063603641d590ab0b1213dc318883d15c9036600384df066a1a6a030c3bb0b61007641481bf09aa0df400e843f0bae01fc1bb80f7085a132c4168b210542208c15f806125423a2466680d91d3a0c5c19e8ab9158a3f9c3318c550c7618e43cf8ec11b22344a19ec1bf09aa3a746668f030c3216645f886ab0d462274459891308ca224a06cce89254220b45908813175e0cf455c80d915e50cf6409866317620cbc2e140d9837e135418a8313102633344168b2101ee2fc431f80d907fa0cbc4578b370b8a) (ReplayFast.packedGroup 6 0x12842ef419996de1f2c10c8a4714720d7c4fd85b70936001452583c917ca29420bfc7cb06be27ec071835121da0d343e584190ab1035e3178280801b1bac2508dd701ae1e8c3d2860a800b1f2c5b787172702011c5238351000a00340bf86830b1e353c4388dfd0aca200c6be93510d2e1d7460d417f8f962dbc0028a47001a05fc52880470e2e290c72087c709de28fc40f92bf149220842d18e2f041e0a0424b86311f2a3fe2006c4e70c1a185c24d90250c1a28fc3098a3d0c2e126c2ea87cb16de1c5c9c08351001a0a0463480c70eba3c14005841906910036425860d0c2e126c2ac40059472293c1e48a51000a185c30686131486003451f4005800a0664140400d98ea28f2002c0050792294451c8a4f0f9600345218e41147e31d462a8a3d0f0a428c140400d800a1f2c5b787172702011c1a8858f001a4d44106cb350501066600280070f962dbc38b9381008e0d442ac8d8309361a0c2c78d4f1bfa13f4256856116524654484849282bb08640cc85eb1df63372006c3c90f0a1f2c51c800514a2214464583df146e0a0495e8dfd0a262914006820d1ed61132002c2811492293c5238007000a29445258cc7000100165248a3906be27ec5238b6f0f960d440038a5117061f4c51f87d5000a175c51d4005800a011c6a7858f0c2e39ec27e85610aca4d444c586290d32057402f848b14891f5651f92bf14851f4e0738e4114761bac5c68c568d931b9436447cf91322c5a274cf2d09d10d1e1a3836506d603ea09ecde902791f2e6f4937c89bf37a426f40899bd202221f9cde907e506be6f481ae883f37a420f403b9bd200ea095cde9025504666f4811881c337a407042419bd20902129cde904a51f266f48fb48bbb37a42ee47c79bd225c23e2cde912f918766f4861c870737a41c143859bd20e123e1cde911011ef66f48af08f7737a454d47b99bd2221a30fcde90c3d1ede6f48a688f6737a443f47b19bd220aa3d6cde916351ea66f48b208c4337a431046239bd2188a38dcde90e351c8e6f487228e3f37a438f479d9bd22c8a12ec25d06f6012a2dfc1db248d16a683f828080ab015436b45638e2e011c30b8e7a801337a48508a6900122a6a2afcf2d0ba501ce039874089d302cc05244e1828e2502238c4bd08e1113e333844e83a307443dd43c9800e0a021a7c55f0d310d0e2a285370e8503160628280838306240e0433b80f601e427441fb945e1d143a084670ac607e209ec22d0dda0e14854899e8237039c6c185d3097a43a411c834f19aa046c1a1813d133502be0c080af199e387c07940af8792025e7e184e0812707ec45d8093015e055c7694093812e024a0fdc8ad030238dc162833a813317b42d485bf0b3a07ea001cbb30622026400181fa84db0f9c7a88d8c829b09b40a646738966002a2e2c6730b891e6e79c814c898f0864263872919b5129e36486cd0d4a129a19ec73f2082201a064c0c906791cce1fe8f9a80a70a6c47c89330772014c3ac47318ea6382a2e3c78f175a12845ee86cd0d4e171a354c4a10b37060478883ac8a4717f4608451186e21372283c36d0531108e183842282671bb488b86a30d76327c78d8cfb030a1002039c73f04fa09dc099800b0a0e144403945018e621ccc35485230aa6166c280443b880e10ea3c9c30706ea114a276d0d309d91e461ea81f3071917ee41f872681b717ec08080da8f1b1de40c0843e8eeb054c343476999e2486a3a7c2c30d991ce618385208e5b2ebc32984d28e3b0dec059811c8e03109471d46f5a6260a0a373c6fd096e03bc0768483266211ca36fc1dd0dfe40c2340c7ab100d08de32382368baf1bac63c4207999e1a0441c883d040e14ac18b44e593f21392140c5d715b9062e2c3858d10fa3cf48558b95031606ec4f682808b9f18142e746d58eae3f6441d46d386c236a2367c1bd06d20eec202845510fa145a2e7c4b70e06316c12780ed0b9d1b2e75d84a48d8301ac47846b186f63562355c3650b1a161c39487088d230c1c8d641f79f7a07dc04c456d88a21fe422a439b8c720e6a19bca0b1626298202ad2d900a90bae175856c8127024c19b46898e8240dc40446838366038c092438f871e002a33fc0131e5919e60f4800a8ce30ecc13d465d827a0e8a0f1c2111eed02a605481e28cab0df407940438086015c490422385a2088a30ac4b919c50a1605e837b0509182e461819a896b12d42c284fa8bf320b4590882912e117ae12f82a504c1178e3c7867e8baf209c52040b78e2e02da2e8c79503b111c623884b9255908861108ca88b8f066c2e1c8df0411047e0d9903b023d16c631489cc8b5703b47b7459b922a03ca2c4c37922050d0e1a180a48b032fdc212902d001515662f58a508a972ba4505898d18d90ade6bd8a2680031b94000878f0a9e213a000cc610dca0adc5c48185028e246c0ec878f132e4b3c41d883902b60a3429181030002140215bc78f0fbe0adc4cf44f98f1e3d9c3ef44e989d2002a27bcf69231513ce2a58af689d3106492b43f387e644ea26fca171499135613a805e89a7060407944cfa12a114a254c4d5099d06fe0df8bf2894b13540df8e98806713540df8032880313540df8400873b13540df839c872b06fc1ca444f89aa06fc227401b89aa06fc00d447d837e1742232c4d5037e370a21fc1bf0f3509360df824c882b))) (q (ReplayFast.packedGroup 6 0x1d9474387631496052c0db8a4f103a28ec02387130b660f7c1fb8a37212a03ac3e342618b66137c16e8a3b0e26098216ecdfb146a0f2452883510f96147c1ef83f7146e15e452583fd06561d2421685f105e21bc451f884f05c60b7440f88fb26d61f7c7528293077115e63be81b7077e15b2178cdfb0792292428f87490f96292c3788579148606f4304876d0fba15a4178877f0d31098651a8dfb09be0f2452883f7146e168c28f80950f960d443bb8a4b0c0228fc1578d01036206dc1308a468eef011c183877d00ce04b40db83bf01d518066fd87cb09be147c2568047079229445248a4b1fce290c30b828b1d690abe3068047055e14fc093800b0cfe05ac07545b3879246922bfce2902fd14fe07282af8c1a35920b0c1b1192a0394157816103250f4e02387131fb90dce29f80c0812b0f242bf8095104a28f440f8749111a1eb204ac3730afe1d243e583510a3e292c04a81b707a628ec2c987631bba15e22c9c5750de219d452787b30fc60b7c7e943d3812a147c2bf87490f96137c1428a3d07a61d8c82743d38afe147c3e58095036e0dcc525867514a21d24524926b07a6164c16f85b3148e3404300409586e6292c28f857f14a21d2426f87cb0eee3a1c5278a491bba000452386ff0af228ec02384ad012a078402f457f904a207c52787490afe292441c86310ffd20862c186171a42351a40ec6f11076092c40e87de8aff28f451a8dfb0f96137c521881f149e147c0de8a5106e6292c4a9822d085a1c943c4926b0eda017c3bf851d0afe17bc51d86f1185a18fc68e915f103b3e9c14984128edb29443c484df0f960d4418082af193a114227fc63109fd0dce3a484df0e221db43be876f0eb60f2440e8dfb09be1f2c18383510a3e0dcc521481d94a229240a584df0e221f2c183807d146a10b46fd851f06b6293c4108bf7025a207451d48218f9606dc5288a3506a228fc5d88bed07be28dc84a8450903b17dc4a98a470bce1bac1cd883b259e3c24694828d04e5206e09d8280903301544ae87eb02fd205e37f86090ae643fc109919690031fac3ffc51302fd1d0e34c80c10ab60d3c3a147fd8756425441e86310ff11fee304824e8d8319a4333884d0fc20a547b386c103511fe6286817e8fe71b1401542618dca147c30684df008e1f2c1a88713012a39747f5849700160bec5f082608cff3f3c33f45c98a261cfa2d9c6e51d25164e1a884df0f96147c023871301d6292c528845b025a1ecc6808763147e3f9c524444388861c5c18382d9025a1ed403344f58e2e0c1c03e85850b9204b2240c617037a011c6808213096212047bf42f190ea0bc435040138c2e011c2f784fb09ea05b42d987130026164a3f4d2ab0fd10a960628280805301f403d87b50df2424c0888633100e12ec18482a50d7a209401447ef897a11ca2c0c6f90b011fb618287eb8c5218bc02f47e99dc6002a3f3c1b508491f96282817e884721f421147db8c5218bc377887d1aae203421d930a8fab050414047d38b0e1a723e3c70100150a7614e82f908cd1ef6237800a8f77163c64447b7a15616344ac412982520a023d2c18f000d1c760778560817f035c1408537017d0ea60058c1f26260ea212ec1b70e3901de183825d00ed1e8e3888685100a0b6c5e847738276017a3aec3cf1e350ea606283a889ff13fc0bf41d1874e462c0e8474b8baa360c3d4418d80f207440c6470d86fa2142380c141074518de31185ca81bf431c5e08705043211e407780df183e438c076430d8c6e0c32374ca93056e1c52369ccf90cb91ace5218dfb0bda391a349c51f073e137a338c9ed0e01198638186b28ca3087c359452b8fbe14ac3f0464b9a5a002a16bcfe305ae0f82324c1b90c5e1a62315c66d0d2630520ebc62702fd06a60eb81a88afb198c2be4517880a145a039cfd500e500063a580008b774d042dd414f86d2053a02cc05925850a0631582808c8b48fc140413982720a02287c50f050118963128280826b04d4140413b82760a020a0c1410501190e32882808c5f192414046298c8a0a02313c6430501144e28982808a0b141414045158a2a0a02286c50d0501182e3eb879c886f14f421b454b8a961c5228bc36d0a2d023e03e808e8be70ec4338437390fa0dca293c7030a4d14ee1b6853a82df17d433040e982de03a22f5d1f50e29177e37b86d28a470d8429144898dee3952196c369065906360c68488816f0da405b45bb8c6616ea04ac7130129019e385806682931ba40a4440d881a40ca283c7290a0d0a163098284896b1c0c25a45d78e161a2a22fc86d08bd15861b28ee8810b0d9c04241699ec205a2273c6fd0be50f9629a83e4895b1c4c8da40ab86ea02aa038c6fd00e1109e21387b6855b1dcc156403b879200ea245d3ad0f79006600c87ba8907348c6fd446b97fe260a226c70d0c950d365978dfa84ab2fc44c1420f890639720ccc4251e510576023870b02b905fe3138280800f18a4140400596de1f2c1a88a3906be27ec1078a3f093606640bf80071476011c1e48a5104aa291c0028be5149509563858b9b02ba4abc12a4007841e28fc0cc8006841f2dbc3e58a3906be27ec5ef907a800f290c3e583510b6e126c1078a4716de1f2c1a88a41000e29442358852841f30540638bdb0699066652185b709362dbc3e581f30432291c0cc8a3b0dd6) (q (ReplayFast.packedGroup 6 0x47ec21d862525fd07ae0338e9b0f7e10ec3e34013802637ea0eec6090055073e7d3884f05ee21420b0c1dd0426096a0a1c1dd025b084c7bb40eb8c121fec8cb4095837a024421d8095077a3d0a04ac1bd0fd605fc28690950182017a048c51300b22002033ce9b1faa1cfc28985150a1a10ec00590950cb9009e3cb85d08027058407b8a350f9610b41e48a511ba6293c0098a3b004e290c0338a3f093604b45258c770286214c31d83fd07fe2eb4113406781d628dc04884df0f96019c204843b097e02543828129884a1b5a04ac12901d628dc3e580670876004c51d802714860f246e98a4f012202541a88a4b0b26331c0bac7bf0b9104a60758a370f96019c21d8091002628ec0138a430bee137c04a8195088a11040948a4b0aea291437f92d902e904a63828d5680cf009c26f83c91ba6024409483ab02c21f2c1a8806708a632543d98705039d05d6343863102fd019e0098a3b004e290c2fb84df0792374c527812907561f2c1a882df060e292c3d986f10aea11543f18195106e1a1a013c0eb146e024409483ab09be0f240b087cb06a206f439c8027147a1844033845105f605d43f98a3e82eb0d443e584df02c204a41d58739004e28f40de83c9012203ac51b801300ce3d0c32b845105f61c0400585b70c2201ec1a78f7f04ae09142bf86da80cf29441ef843b0c4e21440bf85131bb9009e0b087cb037a004c51d8a3501d628dc26f83c91ba6293c048812907560254116842d1496009c51f86090062331c74d86c30876002c12786d2806320e431885cb02fe1a6425f8d5a804f294412585f1146e0eac4a98ea500620f8c40e82890f0a37743f580c1055e1cfa009c0eb146e137c0488129075605843e58351008e1c2c6808067148606f430b844902d6351c0ba911f08aa0e94013825f0902004c347828080cf1f2c26f8161012a02440338d010e16011c0758a370792294433a84ef03d628f4142861304c2213a0f5c1610122340451f85e109de1f2c1e48a511ba6293c4a9842d0c6a081a0bac0471a02185c8c68f7e82d706f430b816a81d704b452580eb147a04a451a8dd3149e0ecc1d884df079229441fb809112a605844298a45049621447d381030f0a113c16e8a43102e28fa096c0910f96058426f812907560c1c04a8705025a1c645ef8c94825b1ed469c880680cf019c03d84f481d728d41e48a5107ee03ac09483ab06a205843e584df060e1484048870507922944429849b0c06083a075ca3506220f2452883f7012a03ac52188510f0a3774313828102ea1d02075ca4b146a374c52783c914a2254c7d3844f132502465228825146a207c52787cb025a024402f814b079229440758a4b1bbe0d34523812912a610b451e824b1b2a0c5c7d083e2812328d41e48a5101d6377c1a68a4701220bc45244091946a0f2452880eb1496377c1a68a4702520eac4a98cfd1b2a1ccc4288a3707be0ca41ff8cf90d921b341c6819b0d4a125c0f58091090a142c239412d89be28d41e48a5101d6377c09483ab012a1f2c18081e7056204b45248277208504b651a83c914a203ac6ef834d05e2291a075ca4702520eac04a816109be1f2c1a8830704ba1b8c3758a3b148a011c22184ad025a03ac40381b70b16017a12eca3507922944523825d14922e0c178c2f1174d097626f8a350792294409483ab06a205843e583070a42290c3eb80f7085a1c9452286b304ba293c7ed8d290e66391c1dcc14712720604446829b00a61d644e982271f850bc6194885085c71cfc98382af8a1a017a130c7851bba1d0439f8277201a017c29a84fc8253381c09440738282136c03941299baa28d41e48a510252292c51e8953107a18f431f8261147e16642ed8baf10763e9c666875709a5098641e863102c21f2c1308a43037a182434c8569055e1b8c51e883d0c7e18f426f8a35079229440948a4b12a608b43e5842d10763e9c3ab8a4508261bfc6ef87e0855f28f441e863f0c7a18c40b087cb146a098452181bd09be0f2452888350252292c4a9835110764dac7d3875702060b7451f8609055e1a640bf850d1c590b7630c8ccd03b10abe0de86171a8e112433f8821055d09867808a3c825328f426f81610f960d4418381290a42290c12e8f01149d09765ef8c00825328d41e48a510f96097452783d1078228dc321812919b1097651e825d1e02290a12ec7cb17be1a4a107c5cb02be17320b0c51f1bf5025604a8a44818304ec1e28171016614540034095904a137c51a8dfb0792294413081610eb6377c52587950ec6293c3e5851f1d0e06dc3b28953012a1d241a88a3d0182083c51d85931486182451f8839199a18c43c6881b146d083e37f80470c2e07a436f91c5001601c481d825c831f19b43c640c189be1f2c28f81b706a203040b5c0471a8e359436f809f0962083a060c3c90f96147c0db8a4b06a228ec06085930c92290a0b0c26109be28d46fd83c914a2147c04a87cb06a237742f383070e221df40db8161031e1144349857902d628dc09083f710a6126c0af85ca831f06dc3388191031e04840b6828082c31f2c26f80951bf6147c1e482611bba29442f3882500ce1dbc16e800b17be137c3e583070a3e1a4c0b0861c85bb137c1e4826114a2179c3c2934084c3391c51a8dfb12a6137c1e48a510a3e02543a4822d0f9610b41a882610eb6) (ReplayFast.packedGroup 6 0xcf2037cdfb14a2290c703806f01b904be039868904a901be5288a431baa381c03780fb147a10b431a883d075640e45238a1502661a34524406f9bf629445218e0700de037606e8a3d025e375212ac47b08a2002c3e18419074504be3eb8635111a2e7c323883d1b620a6c5238a391f623e741ce8181037e22ec2978fc30b4e16b40d191e481bb17b451e406f9486381c06e812f19ce10b4270848f04aa16743c187770fde01bc3d88bb1058e0cbc23e459d8c6a1a52270ce07025e339c06e842d09c2123e132848e89c301cc68c84c98a1a035a06ec12f1c0e339c06e8a42857301cc96287410e7e0b8c12f827d0a260efc3b240dd9baa17b42db8387085a223431a8b9f0c8e20f46d883ab05361a342648a49146a291c3518f1b07361ccc15c83e3028e267c32d815712261bac06e85ac8993101477a874a825f04bc5214399947a3754132c57d147d0536539862d0afa29d2097c42d1c0e04bc4a98a3d1baa291c51b8a490c6a17b444682070e621d4433389d304f63c6a097ca451c0e1f5c392875b12a628f46ea8a47146e1acc31a888d0c8e274c41e8fdb20960eac1d8806b027e06fc47588cd0a5e3f0c0a685a7032a204c2ce921b025e0f7c394839904ca1322247c7830fde33ec3dc426d9472290c6ea8a37252209b494a414d946a291c6ea8a372042476c1fb8fbd1ae61c9470a814c867b1d6c19e40258e02009443e87010bfe189c11a848e86133a5c3d58e9b0e7e0c2482084e088af101477a90df074233c418d8456905720e4411c63108a1207e10b87c1080e09f4750481d86fa35240c0481b898210349514817954a4c423e7caa50f9d1fd655292ba838b2a940e24187954a061a045caa50115176655285d8843b2a9410e4215954a0852165caa5059508f6552823c82cf2a940b347f3954a48721eecaa507b91fc655288688fdf2a948a447e3954a4b1a3eecaa525111f46552917e8f972a9490943d9954a0f62037caa500dd1f1e5528e808f872a946b347bf954a1f0a3dccaa516211ece55287b286832a941a047b1954a29aa3d6caa515391e9e5528a108f372a9458b4783954a2c223c0caa515e51dfe5528b1e8ef72a945584777954a2b5a32fcaa50cbd0f6e55283da8edf2a943c0476d954a1e0a3b1caa50ef516d65528a308b2b189c0eb84510a1a2fd2012c62710fa17fc8cf869b0d2e4d7c7ae81bb0b0e165426180250b691d6606483388d2b20f41d5868d80e60e8c21d86898a26035a102c68d08a10536102814c8c1f21f426d8803100a161c3ac45af8c1e1c0c2c785af0ec6195c154880b0d2a1092173c17505cd0c2640190410e7d0b261f78d9e805b1d2403187ab0e821cfc0168703208246e4344402d8e8200b440282c9061105463d581510e811da628a8746891f172c2e6869726be1a6c25e858d0376123c72b85b48ecb1974005476390fa1c0c2d7858f1bda195a0a9c153062d13d61fb8ebd09e905462c7870302a116be381860f0b5e48cc0248425096a337c3acc2ff0015064e322819284131a9c73b82088087166430c80431ada1c2a34fcfa71076035430c870b03020a4c48e869e8e971da486f424185ca09023a2c30706a621f41b5862504b23ffc7f74073827634c403947138c0a163c7c88699050221f480c40eb8f561c1464880ea8e171cac3964701954a1ec236fc17f0db7145415246d38a2a1fba309c3bf0c25090e43e87ab0e06163c121802d00be1fac198419990fa0c1c1b5862503311b360a087d51cf21faa1e5c3cb08ad1b260da84548d270904008870689e74504279467f8e960902339c6631a063922321c5fd14c118960da840f08b1184e21d84568c1b0ddc0db80bb024d000e5338d29150238ac1fb8bed0005091639487e880b3091428980588c071ca414c425d81ce180c12e8e9f0ce5180e3068b328c03377c42745fda28e264a2f8c5750d8117462e88a148bc32bdc3c78f1c8ba3377c7bc8a468ad736547de8d7306220fdc3cd401d8ad6352c00e8e6520a2172628a80d688a31ffc22845b3a4f23a3a238c51508e211ca294c5b716820fdc29445a38b963efc0bf459f9c6a28520b5c37b02d50b0e16185de8b271034005458b99b615fe3ff87288af301540bf4247848e28f229fc57f0f9914d620b8f5b1e7514ae51c8a4309de40d215cc30b057114a66b98003018e03dc0d7425584aa25a2285c35108662dbc5cd80e3033113d674e839089c31c1434444df86ae29b2021c5290085134e43c8432895b0fec1ea44638a56118a242c52f0a62318a240c50d0a8d118e02187e088a31f54005444f86be0d5c505887914c111268638bc103220b4a01ec03d01ab19b406a8c6a888b13843d343a595262be45808afb074a2982221ca3b0bfa27ea219ca3906be27ea0aec37102b90fce20c819287d30c640f7419d89b61cfa0cbc4310866065c0ce43d1953e284c5368a8720d62b621e0caf51522167c5f58a5e8767143c0bf43a587da38221a7c3c90f710aae54f835d14650236108808c81b3212c0f8885307e603641ab82aa865306f4308846285ef087c046419d833a0fa2178c1bb0882485212dc6290fd642ac18287610796116a12cc25904b61c5c02542d58a1a1d12158c7f50fe2114a142d2f30fa20b5475841eb877607aa130c6ad0e7d097e28a873e84bb06c429f425784ee132421d424584ee))))) (q (q (q (ReplayFast.packedGroup 6 0x1d240dd846c80c3163c302804f03ce1d1435c80608407134c0094193832637ea0fcc1e71dd9064e0148351002629140c9859f000a0c1c0fc8711104a080c0258623255e172c2e680ef2339080e0148013000a167c1a8830703f2079c2e980ef01da04f4287859283f308442cb41e7895e12cc3948db483272914014800500260d4477a903909ae0c1c38880e70ba608e4394856509721574403877d027213a2014c3c9005104f62578d348167066443e81bd06da1424059807b0a0d02ce37c842500161b640888587043e12ec4018b7d0efa02cc1c0413388323b8a05fc70f0b1e185c1368355008e0dc42b2828b26a2017c0dc882080e306d443e858f16ed01be0fc8f98805337ec52281330df201bc09e80bf053a00a40a080710faa035c31886270c5e38a42468dd5107a1df435e83ab061101c60a0807b148a064c2c787d50c5218bc3f5877d01ae079c024815100e214620f3c6f90606079c3408cb30d7900a614e86f9084a080c153862f0fd61df401482bb00150a9e10182a684ab085c94c4203884a064c37c858f04aa1fac10182f906064b24067867084ab163c15c804900e2095215cc71920fa0ecc10982a4853b064c05f86f9104a0ae40a0829d0faa035c3178e29091a1df435e83dd061336740c6429d8366050403d86f90b1e185c27386490d321df431487eb1cf2106414e86810a32035a15cc6f9084a0ae4014800b054e18bc3f5877d05770be4402868f100d0a9e21286f9017e15e2014c193017e1be42c385790c5e1fac3be820300520a76153829c8573163c30b84e704ab033c12a419383260a7e20486cc832721f437c8425032606ec14f419390fa1be42128193053f1df440188050b1a1bba0c9c87d0c5e0efc3e987bc817f1be45fb8193181609540a087d5017e18bc3d5875b05c5095637c86710751064e37c882517ee08d47ad800b02821f5406b862f0fd612343be9282827b2944099806f148a1f5c6ea8a37032604f451c9291104a0f9c51f8dd512a628f432985db107613ac12a8f8d037d04f651f8a37148a04f4524829f13f617a441282559baa1cc451f8953147a091c12a429f947e37544a98a45104a0e242668a3d048e1cc412ac6530c3216e4395872d04f6367a0c9cdd5146e291437c86750b6e083c4fd824d0b02064c0b98a392522392c1f3843105761292126ca37204228d41fb8e9d0d95083e304820e83271be45fb81990b021ca460581b501de33540c941cb841e038209ec87d0df21abc20b4133826637ea09bc83909fe1cba099ca51026e381c0378a4512a628f46ea8a47026628fc12385db0b721cac06e8a391f3a1cb414483b50fd620ec3a98f8d149208140ea40dd948e0e1c06e4133948e381c51e813700de291409982550bce29243518a390b6e37544a986751f623e74428884f18760f7c0ea83f110f20f5409e85530aaa1cbc39a865b049a07242e14133948e0e1c0378a4501bb10b40e58a4901ba04cc50a428f88f6002c0d980e307e509b62c7856284ab1d6c04880730502035c31787eb0a2a0b8c13b84db2246086a0e5c75b012210ec15c84db0faa18a402c87ea81bb108c38880dd212a18bc3be87da826f294409b8dfa80f321f438883070c4a01e209bce0700de04dc12a8dd5099a19d43eb8953147a291c51b8a3f048e28ec2dc904b0ca612846f0872b19061bac09f81d9028e1c2c0e588cd12420ec40be857b10761344147847707d20e5a12ac1371c0e01bc12a8dd52522254c51e8a47147228dc51f824707ce176c275883b20963e34385425584aa3752120c87d0e1e163c3ad80790f7606d4182824084ab21f4522870f0b1e254c51e8a47146e28fc12385db0b721cac825872d05121cc43f58a490c3601e2120c7eb0d3904de70387d7026e37549488953147a291c51c8a3707ce13ac5d1883b0c7a07e67c68f1b037d04de2db806f0cea29140fc8137148e28dc51d85e714921a8c37586c7093e213c428904b095904de43e8f91026e18bc3be41f980de21f4522875b026e37545238a3703f2285493f8a3517be087431887eb107a0c141d583ca843b1ffc0bf8fbf0a2a174c0778bd701d907e651b875b10fa1c441838f7100f21e140da8bdf168211641b58a34826f21f47c887ed0f7504be37686eb143903a684a805f04de07e206ec307084621f484a87a30efa06ec3e98612811f21f43e9872908b101e63ad860e80df37ec5218a5100de381c1208079148a1be40978d2501ba03ec31683410df22fdc0748137043a023c4288785053d04be0378e07048201e4522826d025e0952132c57d151904be1a086f917ee03a409b808f053e03e63c280f881d31be409780e90b010906528806f00f20d047038dd5148a1be4136824104ab28f451c8c75147d09061208bf71eb6002c0b9814112a60a043188839107a36c43a4829b147a28e41ce8309149101e603c8a4281d3050419d8015017d01e603c8dd481bb19cc3bb4079948a01bc06e82551c0e1be403c8a51085a099451e407997ee302c21d83a900f203a2120c7a904821c1a12ad03901bb01bc7038a51148a10b437c80dd04aa339c2be8f5b147e03a65fb843b0016050406b828101d214dc32f4255946e274c040825481bb0c1c37c87ab0eb61a0406e80670a6a1af426c8c3284ab254c51b8a351492349c5a087310736195206ec6f90f56) (q (ReplayFast.packedGroup 6 0x1e5c11981f511ae38c400f4095858e213c42987951bea1e3420040838aae020a00dc01b1ba902466fa885280370f2400d82a1085a29145218a3f0afa391a020ca5b0afa296200dc01b01f6010400984690b3d010600d80fb000a0a8400089531486292c51b8a150de63a8c02089fb012228ec2ba803f038e35b406d82a30cd200a2048ca45104a1bf470d84b7147a1e1436e863510a20b6441e83df075600d47c14041800a292c521895300023bd46808a3514763e9c69485f70aea071c05e8028806b12dc37e8c5b0dce174a00dc0050542000400d835100263cc426383af146e29243e8881712e6461c5218a4b0c723a8c2f98e08803708b40008005054210b4522855712a6290c5258a35008234a47518fa7030223b415f8a37003628ec2ba86f1006a1e146ee934100ce01663a4882a8037290c0028d2913f6120c5258953104a006c51e881306260c54446830d0eae1192020c005149608b42db86bf01ee340451d85f70aea1bc46948ea31f4e06040cd889f121e010425540299d4607646b78102803720945bf81f30672031c0d740019baa291c014801b01ba0f245228a51000229240488013080a0162048c3c901ba294451b80911c0e28fc4a98a3d1bc2063c5f240918b6e00a41e4800501ba29440008a491bbe1b9400d80130cea21e42cf8be510a2412c1ef83fb1b6a0f5428a85490a9e1d249564035852a06a43f0401b948e037401483c914a22e24002834d1bbe213c0c280011492254c01a8a45012216dc33586fb012a28d43998cfd003607640cd8a1503de12a404588250b42034c40a85dd0b8902561ef8387085a0c9c04a840109f21d2409e40919712213c0c283df0002292452286750122285402c8a350e6607fc05f405981d21fac314845d00b102465c483df000229244278a3f0b2a28f4125818512a6291433a842d045a022c4fd8091146a1ccc1ea85510d760a54407816f01650246048881a827b0244956800b0a1a050468c412788a209dc3f540fd88d625a2074c281027611443fc87ff01d100d652280dd000a254c1e48a4714a228dc6ef8b89109e0fec01a8a3f0cd602a63c68e46806b291406e8a4700520f245288001149200141a68ddf109e254c51b8b8907f20fec1ef80350cea16dc1ea88790a9215442a786bb071a27ec3f087490d4a1a9c95685151b6a086c50a80c7045e209451e85f5087e02a407e41118dca1e3c7d380b281bb00145254095870e0acc5a98401191d022e1bd809480f319b41fd885280533754521808b005201e428f800512a60f245238a3513f6292c5288a1517ca17440ff86690cce203c408875881170f24116802900f2147c002842d0542377c1a68a43148e28d424189fb149631544278b8907fe0ff433381810336227c48785f10d820114253867d066603fa03cc3c90052001415087b312a629145218a47149600045f28033149213bc51b80790ffa115a03cc405103636d428784b9027a121c31b40299baa00a421680790792001407d82a1011625bc6cd8aeb15de122c52f8a2520ee213c5c4801b030a0ff405fc38d07a9022e00289531bbe0d345238a351496285462a884f171207fc334866707fa066c0ec890f1c62369404584a7020615d405ec63b0eea20f2045c6670cd21e3c2fb867b1d221b040cd840103fe243c25340798792290c00282a100f23bd424d860080f30014150802914963e5c3c78b8918aa0f7c6bc8a3e80530f246ea842d005201e41c380050542291411689531bbe0d345218a4714963154427808b171228fc6d286c10be215a433b8a3b07a620e441e882508ea0c5c0ab85ad147902ce0818413039e1f82045ca450bda170203cc2a1006b001495440298792001415080291486291c525803509362f9201ac0051496254c77a8033146d00a600282a1045a10b4014877b04ba1fbc3e740298f0600143cd86e50f020a842ec808b0d821f3a012d175109e45140c283f5124617c456585c709421d3a006c7731a3100166fd8029000a004c285800c800b001400680290026066450a80251c6a37ea012c02900260034002819910fa0d4405981bd0e0214242d78611065201340938683017a1094005805f0b0e0c1472986a11ec21482002c029004a00146fd40259bf60f24014800d002643742cf835101f628dc283908f215e1ed410f8b7d09760444522400d879237ec101802900260d445288a47001a167c219830710fa291403c84230e2229241088f1b07be1164229816703760f6c02782ee801b29440128a3f148e080c33a802900260c9c3eb80f7006a28e45b7835d148a02fc51d84a10dd61794315800d0cd63e742cd403581ee29446ea8025147e291c4a982030cea00a400983270fae00d450a86ed04da20941238a3d0bb637842dc80dd0e5628dc82581d9119209041c48a3b09423eb435a83ad020610540be823107620c6496e8392848329445238203004a213c23082410bcd09b6101887d0e02189c9af400d8bca0032108c405099d00d643e83070052004c1cf8691037a1ca41b785870e221c0430880350d423d848b842039bf600945288a45148600a4002842d104a0e620c9c5f90fde1ddc3c1800d0ef501862fc8a7524f229c4006c62b001900966fd81930052004c1a8820310fa21e42cf830714a23754012871100f2108c0308b8300964abc6a1868500be) (ReplayFast.packedGroup 6 0xd49a6874d006607c457b8b01152629ec4b9806e806700d42db80330cea2c0453d8a61000b0fdc18889931d3a2ecc0024091800221f40318375060e062c12d861b012100ce000842d006a4d343498af716022ba453d897314c2494c55d9135209634a40198fdb06223ef46b98799107a0ee418580c8806b1d349a6803515ee2c045498a7b12e6482c037cabb17122e8c275863d00dd00d600080350cea4d342db80a715ee2c0453d8abb209602a457d8e851712213c1ef83fb0f223012054c00115ee02a451389730cea1f5c43c887d0d56282c2fa8083107220ec318863d0c7e022c1d8869d00ae2a9c0ca89210a4616946d340a9a09619d42db80a915f62e245f283df07f61e4460e40a9800210344b9836510fa0c1c3128095001620e441d85490c6218f42f987ff22ed029e3ce8b511e3e1034038864a812b0004355887d06ca1894048c74900c6136c404408b800218144e78d7e81070004031836510fa020c12d8f908107000443e83650e92018c12d821c806b1d349a6913d000200d44b9934d15ee2c045748a7b157644d4446803308421d2457d808109b61ebc38e408180020d9412f85ab0e7e1d0428981d30e520d1a01ad34d227a0a844b98a7b006a2ba457b803315f500d6000934d14f625cc1b38af715d22aec89a904b111a17b44e98d271fb620f4210874903b20eac1d881030a5e025c2d68195014e22e419287290a2642da009c5130acd001675e83d4800337ec04080050002292c01a801316de10cc0ae856f147628fc3788091148900d61e48a51000a292c0008a391baa254c5228825147a00d451f82470bb60b047d8864d0e1500d6040800500020f245228a4b006a1bc451d86f3142a294408980f91c3500d65228825006a28fc0028a4b079229440008a390c9a37544a98a3d048e3ec42ed82c10e1500d60008a39000a292c0418a1505da0f24528864d1baa254c2db803503aa13ac60c8bb310a610d40bc808a806b00140008083142a02540408a3914960bb401a8a3b17be046c4fd83852152177a04ac3c914a200145258001147237542ac8e4b252221346bd4083800a292c1e48a51000228e43268081148a37544a98083147e193c5d681d90122075451a852b10a20e5419a87851bba28f451b831f0286075c32b86da812300140008a4b079229445d68a391baa254c04086330f0a21447d18825147a092c1e740838102001400083c9148a1bfc5258a51147219346ea89530b6e020c0ea885109d630645d988530f0a4d042dd8c91218a05cc045c02907a9020e1e48a510102000431980830f0a392a041c633166215dc1674035810200d45224081879237ec528808114a237547038327000a00044a9834d148e28e45258ddf147a0bac5c483ef04963ec41e7810b0aa21aec1c688df041102060008005148e075460b4067804e39d42314001800237ea01fc6290ff1003684a800d04ee3c9200fc3bd1a5d006e64e816880030f246ea8a510036004c00f8a3f0002167c70380830e0100c62c185ee8003000470380810e01006e528806700620004522801f000a006c33a8953149628fc4fd8a150bd21bcc0138a3b104a1bf451e85b9008638c479386d4804f17a405f803f004e040441e815502b2148a013cbad007e02540458103004e07644288f670585022e336809080cf006c0de80310002291400f800512a6292c5288a3f142a1bcc5d6808b147617940418a351f4e33340c08e07048e28f42dc843f0e1628dc14487571c621fac41d87851bba0eac0334083800a292c5d68953003600040418a3700f202a2045c005149628543798a3f12a60004522801b0cea132c4128247147a176c32985b9008623943ab8a370d3e020c51a406780ce0304743408386da06f45e585070a2e423c84a821f0c520ecc5be4031803e00c45288005149628fc4fd8bad0bd2254c0008a450dfe08b400d86750d7e10b40408a351f4e33340688b1300d6066c0a38a3711c2246c0418a3b093212a45ae833907be07cc1058d0d039a07247818c3d147a16545244083800a292c7d38bad199a0604467889f01a2132c4128045147a03fc2dc81a6806300145258001003e291400d816b010228d45288a3b147e3e9c2f28bad199a04fc466819b11be1bc44a9822d085a20942b58247147a28dc7d685b901163774059402b8b721c2a00fc01b0002007c1a880130056167c0418a448057000400d85570e021b14122401f8056037400f8001148a006c11a882501c2254c5288a35147627ec51e8fa70de2092c0568a15007e02f401880bf020618fc080883c817f1d5c174883b052e26d205ec1791f9102b60028001003629140158825046a038433a85b7003e29444fd824d01ba28f41258a3b0de228d47d38953085a08b405e884f10a202cc0c283df029618fc05683d523ba20f42d685490286207c74383ab08ea002c238865c817b000400d80050f0a37749a0806708a21d9c3f540b39f4e3e8c05940958eaa15c441c852d091100c601381d90522213a015c01b0c1206f407b801f000229142db8005046a172c2e684bd097e0394796802b012a294450a8a3503ee28dc96980310d6e0b9c663409586f61bfc17d8160803f0004522801b085a0c9c2ab80dd0106294450a86f312a627ec52285b70cea08d44128443147628f401f809502f60a4433783d5124e))) (q (ReplayFast.packedGroup 6 0x17c0558301213202d2018c031005e052c3a480fe829700cc01887ab02ea1cfc3a0850d02863864140414384be050c02f924104ea1914005414384be04d49178138827b00041f08fe3043e27b405a91ce81eb1eac3828818806300041e48725003200cc018934d027a01340a187490ebe34c43b090ab028e03d441c863116020064310842d0fae052c43e82bc829700cc35f8041023e16ca07ac00106ee06dc05d811d0ada0c740c880f4828f00043af90ab0ec234c43a4804d06ca016c30e88390c1a18c417b831d0afe05942b6414380620064019813d0f561cfc3a080211c52088c370413d800200c400c8033269a1eac1ba84470e0a0c1c01d844b215604bc3a48761107204f402591131b8201545b9413d800218c400c8307085a0f2401983c7008214fc3ee412f8f560982018c033006200cc3eb83c90e4a1afc0178a611602047e18884f481a700048558377064a02d405d84d4806300041b280210e921d7c41c90ab0c6215fc1588bf70fd100860008365006205d430140198002209c1e480190042034c2f540ff9f322a4a06dcd010039034e01980cd004229ec0a280d30dd2482c58040d380322bea066c439000100861e480210032033400088270ec50336000882700024d3400c842d019a00445c380db01a619d407f40db806608d406d40cd8002006401087f500664d343a483650bae20e4318883b075600f406682f704760c947b6817f013e144c2b040cd8002175c1b282350f6615fc30381c1172d00f600083650ffe180a010c001019a00844138019002d0086000882700660064066934d0042046408f8b870996018c21091870bae022401783b1007a19d457d8b010762056c097878918c238241c58500825f2afc56880431455047e11a8035022f44d421040cd8002209c0108033269a00645c380cd01b619d411a80ff94f62c04043807901fe2eb43c68a591626281207fca0d1626299a06dc033023200645c382a114f6045c25b87cd25f6297c52c8a670c8e36c43c640d394f6036c06940cd80660084018c00106ca05d43948561180a4aac3f48bbf043e002c2e4803680430004019801106ee180c01080350002004401983770c0620fc00c934d00c6461c41c8631005e25cc1d88031007b0a843f1926325f21de47f3802a804305d401940198792033401e8749003220ec41c8021023e32fa010c0cd007a1d24019801901fe20ec10a81f10e063a5c20881ec80330004010858f019a4d34019803d05ca185c0978749104e006409e412f8c9234c200cc0191f3204ba01ec001019a00cc9a68143023200f40108151046a209c09e414380660084066803d02a24d3407f858f0e060b9430b8035027a00640a18ca7025d050e0198019084e1a640d98425100e0b7c4e5812f8cca29ca01ec0cd004200cc381812f0e9200f409f883b197e20e408fc035023d04fe000858f0c2e209c1bc804726ae13f42a1876e807b00040978749269a033407f81f100421f5c01986bf0e4a3a5c01d8d31013a20ec135821503da0b141c88ccd007a2ad2097c001019a00840198827027e018c089883b197e472c08fc0cd00664d3408c80ff004208d409783d0822700042c787030c2e0de40238355221612d42588113016a047a09fc0210b1e00cc381868106061eac3a08dc10cb1044e21290b3001503fe0008827019a00cc010934d022604642e780ff027b018c8e5883b197e04bc8b78a86825f20ec0ad80fd14f63e641d88a8d151601e42cc872d058e1e841338500823718641ce40ff8e06196410f85251b3a12c401b80ff0c8a054414080a502da34c2089c001006600842c787030c2e0da429286510366038c0908699016a18c425884e71b3a108207fc00104320d9c33040cd806a00040198021019a00449a68243046a018c210883b0c620eac074804901f203ee38184250ee2337c3e382ff060a017c005854303c103e643e81b5083d03a600083530fce217a066c021006600d4000887d06ca0374381806310760eac292840f0d9100861e48001269a4e3c00080330e0610b49a680e900221a4c066802101a6209c06d4041808229b206dcacd16022c4c020c04114bd0336000934d006603a40088e97104e00cc2108063030e1f7497d8d7301b6033429440e9806a000406e85270f0e187c38184210c621a2c02484b50ac203865df828081bb000438183650ca236740678525096200dc2b040db9412223450240d3942628244fe8bed140d008654389ff24f2294c53a884f18ce33443c28497004216f2019c3c9006503263188420818300041b3808c817f406434e40bd800206f41bb8609024902ce03d8fb9000d016e000887d06ca016c0dd862f0e121f4c39440ad825e2aa437b8a28806700d401940a98f1e3e8a01ac827000100ce3a68b0100662bdc9058b89241625cc53d8a93006a472c7cc8f1b1f1a14c40df403587ce13aa019c74d000200cc01a8af7160229ec5668a610c860c441fb91e11712289c57d830710fa2c4c5058829002246b4053d0ab0c5216343e44087800a296a037d145010d00d6000842d00662bdc5808a7b159a25cc9a68abb0afa176c2cc8ae91bc2221482580790e161e3414483b10e622bec3f5883b15f21aac3a480350662017a01ac87d0fd6143439f854709b60f9424881b52356107a015cacb0f522ae4114802a8067) (q (ReplayFast.packedGroup 6 0x21e402d8a3306c2284a02dc001006a020c045871f00b61aac43e800306a220e441d863107561a7403782ff060a1104070805f180a1414059822480df202c7d9845280cb29641ad8a0480bb000402e88270026000c1a8806500de012c04882690002004c025818b104e21f441c883b0c620eac34e8793036a0f7c215885105b60bc45b1406f8002019443e8bbb00e23e44027906520e21faa032c0010f6e1ce202ec001104e0174580406180b61f9400080ab01420a0202ec013000210340708827060e025443e8839107618c41d587ff0f260f7c032401380260174037803500060b844de806106b22982037c00100ba004c116882700de2c04030c06115d101be8d8800280c300040378fdb0bf210b400180f7002225cc03089d32096349c0c0822711ea025c1b1827306220fdc70a4061800649e453a806114e2214c1958c1480bb000485a8001104e0174001808d0213282c1b08a26811b2ba4009934d085a000c1a8814d02960234286875f05ea0672046c08d0a2a144c00087290a7615844d28b7c811b047c0bf405d8002209c5748001104e2c040008827002610b40018351017a4d340a6814b00ba05a4084405d8a1a01743af808d20b505a628a851300021034046833f0ac1052e0318033111a3f6c55e41098212047e32f816301ad0426000857f0f16001a05ec22d064e17e4216800301ee0d8c47a88f711aa4d340a68d2713a606945de818120962bda00aca2506b2297a009c03515d200040848013000626f400880bd269a03dc017842d160202b4333803324a61e14040811f002a130c2e980e5245e1d244468aba823f047c01141098002004c0018827021246c20a2ca5f06b62822084c001104e2ba400080bd104e004c07b934d005e10b458080ad0cce00cc0008827002600449a6814524aa000400a80810046130c28685cb0ba642ac08491c2828b047c06b817f0fe2058c698905a823f14547df855e8047035c011817e815b08dc4c9823c8103144c06b87ff0047058c4d540138002004c017800306a2008c08f882700022d449a680ad0a9200cc3d7851301021ffc06b81631a61047e5128361141102b639480e1180a0b444d281f305b216ac3b484210066061c31a838d1579008e0008013005e4d347f180e70e4e0cb441f81f303a6152405685d3092e3efc2b28747104e047a009c001104e000c01780131e3e1034070830706a24d3409c86230b96173425c802301da0d140ed82588273000420680e10a923f8c07384d703e6174c24b84b90aca02d40528139015601746e080ef023f4504019876a81df0d0c3fc40e180024a8c2b040138002079c413840d03f2174c077800b0a9216140098ae90067018c4e9842110760b2c31a92f90c720ec469389650065004e3d78012817b02f4000934d0d2502f600088290cfd000e01a80030e9900ce079827b0e1900660de8609017a1a646f98006802f16643854005828a052a001c0350792000c0078005000600645808063107218c4019811f02ca1c8c00b816b01c205a439440e1800203845cb416b80020d943018169a5b205fa0b2c0011b5e214400b83df218d047e0008b010066005c1b2811f0e46194409880ef01da4cc40bf413180020d941a58b970ba6103c4cd411f8002431c1ef8c8f09d900160018005001d021e09884cc801f018c8eb4005a69a00640028003023e2c0453d806310760eac019800f0c6201343eb91350296021c0b0c00110fa0ddc1e381bd05fe0c143e984550016064408e87c9017639620a5c0010d561f22002c03300064d3453d85b71602003c31887d7226a05140018063000a20ea0a2c00110fa0d94355869d036a109427687e90e1214146e5411f80661c14345811e82631c142ea81ca823f0004019870506ea4d340018063003220ec1d5811710fa1ce442f8793009606d48e48678810f000c0318839066e00161d8800302b600cc35f808714c2494c0028d290f3e1e8431c92b4810f047c5324031800234c43d587051eb62fdc6488573001602e40984003879200c400181450066006401883c90006472c04381610c620f243df934d227a1ffc14083730295021e01883c90006021c0a2ca7b1602051457d920b056e2a4a043c031079200640018033010e05862f5815988920002043c175010e17aa0a5c69d0d2e182480c40878002431c5e091732545000e01880190066000c0a58749107218c4043872302fe1cdc02a408780020f24018814b0e9220e43188973000610b439280330d7e20a42c580868297000c21683c900621c9401986bf00424d3407e8087828619d453d8b01010e01e40a58bad0f1a2aea0a5c11f14cd050e1508a7b0bfa0102001c0010062050c3a487f5107218c401780030ffe0a040a58e270ac1000e0008031003200cc1e481430e9220e4318934d1f0a1b4c01781590e46000c1b2857f06921944076415980021d2441c8631269a20ec1d587f500720a043fc8155814202aa0a1c001006616dc1e48031004220a401780030cea050a0a5c6750b6e0f240a1ca61000a2c0205ec00106ee18240de91890179000e000801905421a4c0a18ae9157603dc0018d271d462e7c3c641438542188c63e8a60826b05d409a81dd0c1206f414087f90f82050c3a1413580020f243d98591090242ac07f86b1036e02ec17d8171026a002a07fc0012156) (ReplayFast.packedGroup 6 0x141508a7b14c20fdc009caf71d0a2142004c001104e0004004832700fe03dc1508ae9017a064a004c001000a01fc9ae82a100060d4411c83df269a21440e28827027229ea002c001104e000c00d8005002600c40208b2d001202c401980f5001d01060008003165a002405880eb104e003a019c0010e0a02740898d31027d00c600180050036029c0f8801306820364000803300062cb4004882700060d4464780010e0a15cc64880b500620f6468d8d3d064900c638280411016200c18180310edd01069a5830e8067000c0048d0101b1006e000801b000a000c01989bd002201040de887d009a0b841a8808a808300cc0028003089a006c216934d002b0054170806100820d6463740338002006c002801300060d443828307006621f402a804f0096062c405880d084a02344148545036a188472d404f800203a40278353269a42ac2a280f908490156000887d060e1c1403f88290e7242ac2c690670f9100ce00980350006006c002803300b601540a2934d00ca18d421088390e9204ba02ac0050036004c01a805b060e4d3458080550f0a109442883df00f6325202ac05500d2151402e406980aa0c1c0098705100e14f401986ad02fd01560008013006a001400d803300060d449a6861d00d200dc38290ab00e21f1c3b780ab0cbe07949ab8077022a085c2b6842b00aa1e92038c00121560c1c403830f00fa472414388b9036e444402f406980020c1c382812f1a6202ec0db83cd02423d64034405b8efe1f2c02d40338002004c01a801b000a000c1a88011269a187c03887ab006501c60018005028a01bc0328635084100ce382803300e212c46ce407180020c1c382844b215600dc4d3865909c608fc4038325017234c2019c001060e1c1422590ab006a444c12a9357096a3704005805f035a2e5401984b10e82124c3fb84fc806713ec3fb81c28047067c000401b800200140018351003626f41708011009a008c43e81bd0c1201c2011c001104e000400180050036005403089bd00220134009835101ee0b84226842d0d7e1f5c9a68693015a19a4333803324a61c943d580810046111428a850d0566002c0d880e5023a02ec1918d3101a61d02030c5b506b21ec200dc0010026000c1a88705006a0c1c00d806110fa08d4025818b04c6202c40687ab084a1f1c156861a80c3000c00d801306a200dc3828061009609549a686230d86002c0d7824f20a10186002801b002632840008003096e01bc01a81af019e01840c88189117201ee1d5929a80df1ec41ad87a680c310941f5401b80261c1400d80e502be04a200dc00306a2006c01bc00104261c8200dc01b0e322e7400080b50c8a029200dc70517ed001600088270002000c00283510026006c26e803709ca02441558061009a003c3d5808105320b4c0d980e3029e0d2c1c08d31043e097c05a406180020d443818617019e149432882990366038c1ef8121016a12c46a840378002006c001800506a2004c26e8091211a0aac414808f06ba01ba00dc0050026000c1a8801b09ca08e423c80e7173a04f200dc0df000100160008827269a004c0018351016603b486e806105ee012400d803721ba001408f80c8806f000406e80fb00f6103c2b08709006e11fc2588f3480c3018405940ed800209143da84bf18ba04c4276850301d902ce15080350e9a004c86e80030166042208fc147004102ce9a680130166000c1a8852701fa047c429800121ba149c026861d0c1a180c3da82f5024631fc7dc85b100460322091c0010c1a0bd4301812502462df4713850f01ad049600080b522ca12ec28790bf0cbe16c208fc00100060d4430183df180a2e5c10f8b7d097615242878473092a147401785f3253502ce0098003269a0d44059811f0c46049486985ca824b00043f48c05172e33a410f80ec823f1e1c00940b38a36000200dc5b506c21e9a009c0010026006c413800315260d5c53040b18f5a0d5c3d840a789be2a7a00dc013003600044138003012f2a4c1ae8a268037004c00d8001104e0254001401b8002025c9a6822d0036004c3eb80f7016e00d478f8af7160213345498f9d15762b3455386190cea193c35440978002209c009801b0006113c549409594160d7c54940918f5a0d742da408f9436289463a8a1e80df2a442be8a8a80b71fbc429401b856a4d34000938f00270ad4000801b00b6004c43e800306a201bc4de82e1002206f4026808b8106148422c90ab07be10dc6994083800220a418287eb02c227043e4406f8006006c0098061006a0422030c0010d5621f40de869d0c521fac8558305078d006e000801b104e0c1c009887d00060d4403082690106022c2c7871700dd023600090ab1e7a217c8e482db0161022e0008013104e01840418003003609a402d887d1e3e012c0c5883b0756217c3c981b508560b6c178915481071d24027804b01210186000801b00b6004c0018351002220a4053873880370004413801300b6006c580405d8a7205fa00dc00100060d444138307012a1aac9a6801b107218c43e4401b90fa0d4c02787850036000402e887d19d61e4c030872880df20ec1d5806e80bb000418381bd0e72023c31490aa80b70004009887d00060d4402e805b137a0b840088609037a0134038c12501ca0e3c17f845b08b242ac1ef84371cb5016e02e80130006)))) (q (q (ReplayFast.packedGroup 6 0x21c02a883b076e0ed407e8421157618f4079806125d22be45308acd0cda166424e881c80c3295c5518aab199a186440e40538002000c0278063105200440298087107625cc02a805d95762a4c57c8aa7159a193c1da8599093a0e7202ac705041d014e001804f22aa182421086310b45013e000894300e61fac003c00708a2143427b4047800200f44148379008e1c5c30b858f26ae13f43f583d702fd01360008003007a21e405b804d009e14448aa8b00809f00044a1807310020a3a01ec011009e4d3401e4051800600e4018c00100e600c201cc00300e601ec1d3918b07460f7c214885101ae06443c28038809f4d3401f8116809b00041bc86e300a23c7a020c00103b6078a01fc00300e611ec03d801a807b045c012c001000601cc018800300e600941d3918b074610a406b81910e7a00e628a873b00460b8a018c27f078a3da43af82d4804b00040018f69000601cc264401b800601cc1d1841900331a2400540118002209c1e4874d0002006c00180250d9e00640448829085a0e1c55d803112e62c0457d824b002220f441c84210e920c5c0f581571fbe1782008c0010036000c00c8829085a2aec57d824b160202244b983870c7e00448c38daf1f460f8a008c001085a000c4148019003600943678abb0c7e29840088b0115f63e9c1258a2706b22a9c04489730e460e1c01c883b07c638c40548fd90f0a2fa457b403980021d243ab81eb15ee178c0a483ff256900c6000800300361b3c008809a804b000400c801b000620a421687b3004a00443498abb154e00be001838712e62ba489a8afb111a15d441e824b02a61a1a012c00106ee0eec202845306363c9200dc74d0792000400c807f0256000c4148ce7085a0e1c00d8b010842461c4b9863f0c7a0f8c6d78fa315f5006e000807f0032000c4148025005e19d40958ce7045a10b407b801b0e362a9c4b98031159a16645808baf0b721cac7d68af709421ad406384c114c21ccc2cd80a9022100c600083770776182410681e5060216240828262805f00044148ce700fe026a012c0010032000c414811700360004001842d105201fc00c812b022e1c9438382a119ce08b45538ae900b625cc31a888d040e191c77a883d14c200842f8810c804318d46d88003070e2c1402987330301006e00083bb007207aa00cc74d0002000c00c882906ee0eec00d804d001e06f443e83c708de1154204838f0105006e000800300320ddc41483bb0022101470685270d9e045c00f8cf91a620c74764810680330004001882906ee0eec39c800f0e990056000830707762e64205886d24c1003e08b8005800200140014009800200161dd868c80070f2401a80030012025c00088270006002404a8001104e000c004800f016200142f5400f8002002400280150ade209c0ae874d0002209c0048159001d00560008827269a001453d8abb002a21e402a4015800a29ec00482a115260f9c0209174801300044138009000604240028009269a10b400180f7004a11341708061002a006c1ac8a5912ae299c52d8bad00f21e3200ac001000a002401280110e4601340018351004200540de86090ff606ac00086090032172c3f584bf03be09440ee402596021d349a6801510f203f4010800306a2180c2a48abb006200bc012878c8063001457d4021802a4d340028a7b00422b3443c804e804300c455d40158012000c084874d000600fc216934d000a29ec004801500b6045c01087f30079016e1508ae9159a2aec331857d0f9d00fe000934d000a1ecc004800306a200fc391805b00c2045c92987851d0a2bdc36c822301de1d04855876d0552181c17e816680b7001401f80090e460a84001835104720f7c42887850082434c36b4041800a0a840018351002708e41ef8012807f00042fd80108013000c02d8009006a46c2004d34d045a10b407b803500121d34002800314f62c0400dc0fd15f623943bc8abb04962214087810311ee0d8c16e8acc801300044138b01269a001400d800902ca000403f803f0081016e00088271602000402d801b000a4d34004882700ea00cc0b2405b8002006c03a8549104e0c9c004822d085a000c07b887906c623d40028a7b16022bec3bc8181004b01e4566401b806a009400d404f94c22bdc5808e85168100960008827001200140018a7b004a4d3455d804f00ab2b34018c74d160225cc30c80790061013e20680e10e9a2aec580854912e600cc20e8c93230e18f42f9403380021ffc289862f0c52055406b402580020c9c116842d01ee21e44148363159a2aec47b846b16021d3430c807900d61e348258b0480130004413842d004a00249a6814300b50026012800323621d340008005006600249a68025022e0104027874919d600e2027c50d24aa1cfa020c0012156125401c86d3026a03fc0b68163238613a2019c001004a0024001801100de4d3406d8116804b000400482a1104e431c87083df10a621443c2914721a643da004c00100060024012882723610096000882700020024019800526ba0c9c150822d085a2ba40278acd004a01040e2404f8002012c38d8085081a03849a68623233500ce000882700020014150842d15d200cc56686630f9e01062be80a2806700141508ae912e629ec20680e10a9207e455d874d1a4e00c63c68afa8013000441380090037) (q (ReplayFast.packedGroup 6 0x2aec31e83e305260a5c07d8a0b144e26d4553400fa69a003a00cc00d00c620ec210815b12e6000c03d842d070e1c1402e8ce7006e18f41f18289098a050406284250dae1bd436c84bb13da028a006c3c9001a45040318b0115f2453409b400d80220064505800d003e2b342f48973269a2aec01e84e5152600cc33a8b010022282c2f4800d0b7225cc0108b0514520b040138042807b00649a680111416007c56685e90006004c411803c804337845138afb1d0a0bb41758066803f004400c8a0b000600349a68abb0bea25cc00f84e500660834023807d04ee20e431881fb08a205fc03686de803f0064006934d157625cc001872500261144318883d10721d24010801f04190086008883916020a6c001807b085a282c2fa87b315d2115c320820714c200847d38a2700522bdc1bf816e80672a4c0088a0b15d20a840d18fc11f5e2ef40578f9d0c9a2c1200fc257003d006e00890f08033000c0398019041a01f48df4019800a2c049a6803f00d100361e4801900c600349a6883b12e6108455d863d00ee2c0200cc00d269a004400c85dd12e6006c5058acd012a2aec2cc85b9007a18f40198a6101a2094c7998a93008220ec1da810b01e60bcc25484a315ed01060088a0b160220dc1f6819715f500f655d85b90b3225cc0018387107220f45808485062e0a6c5d783cf002e380457d403380060104017c6310dbd006e006934d0006013c018801b269a000c027803e80330064006802f269a000c01988390c62114413e80a70dbd00ce530801114162aec2fa80031602011c54983ed15d244d442881a315f61f643434019801a00bc9a6800300ae401c099800b00820064228813b018a18c430a88390a82011c32f402f800600349a68073009e00c400c801b80722c0200cc057026611ec00c400da69a10b4673801b0006004c008934d001a10b4002805b08a21fac019843b003d0036216934d19ce003400dc06300060e1c41c863f0c7a25cc41d83e3051a2bdc5808af9229a4b3a006c00d000620ac009c40704fa028a006c0030e92006c0068725269a339c216822d00220e1c0048b01141629848d885f512e60834574913500261904751883d0eaa3e9c0cd802f062e22840228100803701ec038830123d1004e2fa8ae9226a1904010883c801b0174006881b080a36d480386150a821142008c0350e9a00d400d934d00262b3455d846b00262b34138803d0022176c41d8ea50b3202b4549401b80364b8201ec0350026004400d83c9269a2b3455d8b010bb611ac2cc8a931f62193c57d87570c9a1cb2009c0350026182400d801100060f2443c803d046a172c2e686c3097a03940058f2d25a609e4032806b0e4607f201ec0030022006c00980471072006c009887907921e7400887bf00061824318817f0faa1a6c34b81b91be614cc2ad808500be002c13783a122420b3401e84f30dbe01d47bb403d807a01c4100404787921d243e8820d04ee01f40fd4013806a004c02a88388027006c1e482a100064d3400987490fa22ba404d8e9b02e6050489a804708a203945dc931901ae11c428680850cbe0f142744047a69a2aec2fc80470022013463a8db10126296a023c0350006004c043801101324d34023801b069e3c3c15080530bf202244b9809b107620e43f1926302b602a45488ab9045202b632683b50e1502a6008888d0cc62ec454582c707e20ed4110409b8e920b9c3e840878832026a023c0470006021c07381331b7502660098003006a02342b783df083610f41504013879200d400882a1269a004c55d8ae9159a31d45494013806a4d3400d85b70022000c1e482a115762ba454986350bda107441e8647075620e46d887490126298404380a9002608940e981fa812703dc1ab83ed10a2024c04c4013807a006c1e48013054100061428000815707ac00040a985ae0002053c5bf000102963c9800081473ac4000409d863a000204dc54d0001025e9ab80008123470c000408f97820002046d0c70001022e8388000810f3f8c00040859ed20002041c365000102065a1800080ff0c94000407d8786000203dc3bb000101d60ef800080e30794000406b83b60002032c321000101761ba800080af0d9c000404786d2000201ec3790001006e1e4801a800f1fac003401b806a1d34580934d008e019400d803d000601c40658011165a19d43eb80030c62001c031883b12e6056c55d863d00d61afc0618a93144e298455392e915f20ed41f68beb0216015c08180f317661e84487892106fa15ec16e8179030612ac11584348037019401e801110f24d3458084cd01fa000c00d8631040a018c02e883a8037006c0014065807a011c0328b0100224d3403582e500ea03f40018631000e018c41d801115762a4c5308acd15f20ed406a811a80f31864327839c800f001c000406580064d34023801100ca2c040018079003720f421083ab00e611ec00d407996a225cc0018631040a018c41d8abb0c7a01de8a08a9315ee2be41da86bb0eb901d641c874902a2018a035c00300d601c641e8421075601be039918b024e0e9a035c0010c62453c003c073000d0196000870300c901a655d805100c622341e040658a4a10642a64061884201569a6913480a7023c510404d84ca2a42023c74d007a01340238b010002000c0278063105200440298a931e3e) (ReplayFast.packedGroup 5 0x2e1c000934d1576182c89a8421107a20e4392801505362b3432985b9037d006e9a6801a802b0024000874d269a2d4478f879d226a0d0441c8749004a0004371800300ae04cc80384db0da2002a004c0011e3e2d443ce80030012117c00a400980022d443ce8307000601ec78f86e30012008443e8cdf014a1e141ef9200804301843a6400980060004004879c800300d4000401d80222e1c6b880190c9a0b040158ea31f8202bc0d0802880330134545400f810a16a2000c0010e99001e003807d00dd00061e48000801b0a7c07d4001802200349a6801d084218c40079187075600640018001004e008467082a080431f5414090190f7e05fc011869b1be614cc2ad84f126621462000c0030c62004489a823502fe1f543918df305024cc401180c5004203c496c92f50b9a000468387c480471efc05f40218022000c86f8f250106028481f807e803b0064008800d269a003c010801d0706008c41c863100060044140845102fe028474d850d01161db2011c01900420044007801d07060034001874901363a6c0a08823107a0eac23383c504ee1b7c04e80d702da0aba00ec003003a20ec41c83ab0c621b7c3ff824919f10076001800d0e92026c74d814108320e8c1d5882310790066006800f0046009c00c801d0749008e001800d005a008c01788388047000c006802d004e003c9a68019003a1d2404d8e9b0282208c41e83ab08ce0e8c13b86df01ae06443f5850d0a2a008c32f402d80d604b200ec0110006015c047808d01822efc20c8f47013e00748c383ab03a201fa00ec2190006004402b808f011a10645df80cd080638a406b40138026000a00cc00f0032009c1d28019004e003c9a6800d0006004400e802d107620e41d5863108a21f0410b827d014e462c87180c4805b00340088003008e026c89a8623028220f42e683ab03220e8a013c00f269a25cc0018387085a339c0108063230e10840ad863d07c60a4c5808afb1b5e1f7a010c003001a004e009805901550066006800300ae023c046900702660f7c00584bf240643da007c02100324d3455d800f15262c04031883b076a25cc57c80791599008600c8063002200349a6811912e6108441d80270cea2aec31e815b001e008454983b501e6040c48f87d7046a2c045058a2715f22a9c6d385a52176148c0bb842f0e19009e00c80608043006400684210c62000c00fc70502fe1f54998842519220a9200cc019001a4d3400187ab260e003c0188007068200b441c8187007e00e200cd34d001e003401d84470006013c028400f80224d34002801900920034031883b0842056c3188973085a000c1c3800f0faa))) (q (ReplayFast.packedGroup 3 0x24005812b0dc6000c03d84210c621f5414080a10122031425883b325bd002e002800102564d340098b010022002408c80cd000600b400280db003a1b7c31886290fd620e4042800f04ee01c43a4920d08cd001601a83c90012000c00284210c62007a002c0050012111c012400580160c1c00086e300ba00440258263012e00240f48037000601ec00284c50506063406280a3084a4c8497a400b800600240678f5b0876002c0a080808027004c004c0350792006c00480010e9a4d3455d8f1f0f3a00445808b87002a001c0318421107618c43898acd0b3218643958af915260ed41ce4007800e000a00ac01b0e9a) (q (ReplayFast.packedGroup 2 0x46455d8003111a20ec2108ae902b608d407e8a93076a2b3457c82c9002d000e0028001269a2aec0088009000e018c06580890092000c446800d15d1001e00280011602032c044800900223a5c9a68013000e006489a91470a9500161e48035000a0024000812b0016003c06683a4801f0014000934d0022) (ReplayFast.packedGroup 0 0x1a8715006a1d3401a83c9000a0004065800900222c040038063269a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2444370 : (runProg 6 (evenMask 217) (s2444370,get4 s2444370 0) p2444370).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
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
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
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
  intro h26 h45 h50 h58 h59 h61 h64 h111 h122 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2444370 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z2904,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z909,Z4019,Z909,Z909⟩,Z1555,Z2251⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3312,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1051 u69 69),Z4086,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1721,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R Z553 u140 140),Z3610,(R Z553 u140 140),(R Z553 u140 140)⟩,⟨Z1200,(R Z4152 u50 50),Z1200,Z1200⟩,(R (R Z1874 u5 5) u45 45),Z2678⟩,⟨⟨(R u7 Z703 7),Z3932,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1425,Z2040,Z2804⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u122 (R u121 Z2978 121) 122),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z942,Z4038,Z942,Z942⟩,Z1578,Z2273⟩,⟨⟨(R u65 Z399 65),Z3353,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1091 70),Z4102,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1754,Z2487⟩,⟨⟨Z576,Z3696,Z576,Z576⟩,(R u122 Z1313 122),(R u6 Z1912 6),Z2698⟩,⟨⟨Z755,Z3953,Z755,Z755⟩,(R (R Z1476 u89 89) u125 125),(R u57 Z2080 57),Z2821⟩⟩,⟨⟨⟨Z162,(R u122 Z3195 122),Z162,Z162⟩,⟨Z981,(R (R Z4054 u26 26) u45 45),Z981,Z981⟩,Z1621,(R Z2351 u45 45)⟩,⟨⟨Z468,Z3422,Z468,Z468⟩,⟨(R u7 Z1126 7),Z4119,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1794,Z2607⟩,⟨⟨Z622,Z3825,Z622,Z622⟩,Z1354,(R u70 Z1949 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z787,Z3970,Z787,Z787⟩,Z1511,(R (R Z2191 u59 59) u171 171),Z2845⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R (R Z3263 u111 111) u123 123) u125 125),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1002,(R Z4070 u50 50),Z1002,Z1002⟩,(R u1 Z1647 1),Z2387⟩,⟨⟨Z504,Z3505,Z504,Z504⟩,⟨Z1168,(R Z4136 u45 45),Z1168,Z1168⟩,Z1831,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u70 Z667 70),Z3914,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1395,(R u71 Z1997 71),Z2783⟩,⟨⟨Z878,Z3995,Z878,Z878⟩,Z1535,Z2229,(R (R Z2884 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2909,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z919,Z4024,Z919,Z919⟩,Z1563,Z2256⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3316,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1057,Z4090,Z1057,Z1057⟩,Z1730,Z2472⟩,⟨⟨Z557,Z3635,Z557,Z557⟩,⟨Z1210,Z4156,Z1210,Z1210⟩,Z1883,Z2682⟩,⟨⟨(R u71 Z717 71),Z3936,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1429,Z2048,Z2808⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u122 (R u121 Z2982 121) 122),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z949,Z4042,Z949,Z949⟩,Z1585,(R (R Z2324 u105 105) u111 111)⟩,⟨⟨Z425,Z3376,Z425,Z425⟩,⟨(R u70 Z1099 70),Z4107,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1769,(R u57 Z2505 57)⟩,⟨⟨Z580,Z3753,Z580,Z580⟩,Z1327,(R u6 Z1920 6),Z2704⟩,⟨⟨Z763,Z3957,Z763,Z763⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2140 u58 58) u170 170),Z2831⟩⟩,⟨⟨⟨Z188,(R Z3208 u125 125),Z188,Z188⟩,⟨Z986,(R Z4058 u26 26),Z986,Z986⟩,Z1627,Z2359⟩,⟨⟨Z477,Z3443,Z477,Z477⟩,⟨(R u71 Z1139 71),(R Z4123 u45 45),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1798,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R Z630 u69 69),Z3896,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R Z1371 u89 89) u123 123),Z1958,Z2753⟩,⟨⟨(R u1 Z804 1),Z3975,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1517,Z2205,Z2850⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3296,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1022,Z4074,Z1022,Z1022⟩,(R u1 Z1655 1),Z2392⟩,⟨⟨Z512,Z3522,Z512,Z512⟩,⟨Z1176,(R Z4140 u50 50),Z1176,Z1176⟩,Z1835,Z2654⟩,⟨⟨(R u70 Z674 70),Z3919,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1404,Z2011,Z2787⟩,⟨⟨Z886,Z4000,Z886,Z886⟩,Z1539,Z2233,Z2890⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z2927 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z926,Z4030,Z926,Z926⟩,Z1567,Z2262⟩,⟨⟨Z368,Z3320,Z368,Z368⟩,⟨(R u6 Z1069 6),Z4094,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1743,Z2476⟩,⟨⟨Z562,Z3649,Z562,Z562⟩,⟨(R u57 Z1229 57),Z4160,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1890,Z2686⟩,⟨⟨(R u71 Z729 71),Z3944,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1450 u61 61) u157 157),Z2059,Z2812⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3096,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z959,Z4046,Z959,Z959⟩,(R (R Z1609 u64 64) u160 160),Z2329⟩,⟨⟨(R Z446 u26 26),Z3384,(R Z446 u26 26),(R Z446 u26 26)⟩,⟨Z1105,Z4111,Z1105,Z1105⟩,Z1775,(R u122 Z2581 122)⟩,⟨⟨Z607,Z3757,Z607,Z607⟩,Z1336,(R u6 Z1925 6),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z771,(R Z3962 u45 45),Z771,Z771⟩,Z1490,(R u122 Z2160 122),Z2836⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z990,(R Z4062 u26 26),Z990,Z990⟩,Z1634,Z2363⟩,⟨⟨Z484,Z3470,Z484,Z484⟩,⟨(R u71 Z1148 71),Z4127,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1820 u164 164),Z2626⟩,⟨⟨(R u6 Z644 6),Z3906,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1375,(R u7 Z1968 7),Z2761⟩,⟨⟨(R u65 Z824 65),(R Z3983 u26 26),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1522,(R (R Z2221 u111 111) u123 123),Z2856⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3304,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1034,Z4078,Z1034,Z1034⟩,(R u65 Z1679 65),(R Z2406 u45 45)⟩,⟨⟨Z521,Z3550,Z521,Z521⟩,⟨Z1186,Z4144,Z1186,Z1186⟩,Z1842,Z2664⟩,⟨⟨Z682,Z3924,Z682,Z682⟩,Z1409,Z2023,Z2792⟩,⟨⟨Z896,Z4005,Z896,Z896⟩,Z1544,Z2237,Z2896⟩⟩⟩,⟨⟨⟨⟨Z35,(R u122 (R u121 Z2974 121) 122),Z35,Z35⟩,⟨Z933,Z4034,Z933,Z933⟩,Z1572,Z2268⟩,⟨⟨(R u1 Z379 1),Z3325,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1076 6),Z4098,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1748,(R Z2483 u111 111)⟩,⟨⟨Z568,Z3665,Z568,Z568⟩,⟨(R u57 Z1235 57),Z4164,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1901 u69 69),Z2693⟩,⟨⟨Z746,Z3949,Z746,Z746⟩,(R (R Z1454 u61 61) u157 157),(R u57 Z2067 57),Z2817⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z977 u148 148),(R Z4050 u26 26),(R Z977 u148 148),(R Z977 u148 148)⟩,Z1615,Z2343⟩,⟨⟨Z453,Z3390,Z453,Z453⟩,⟨(R u7 Z1118 7),Z4115,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1783,Z2586⟩,⟨⟨Z613,Z3817,Z613,Z613⟩,(R (R Z1346 u59 59) u155 155),(R u70 Z1941 70),Z2730⟩,⟨⟨Z778,(R Z3966 u50 50),Z778,Z778⟩,(R Z1502 u26 26),Z2181,Z2840⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3259 u123 123) u125 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z998,Z4066,Z998,Z998⟩,Z1638,Z2369⟩,⟨⟨Z496,Z3491,Z496,Z496⟩,⟨(R u71 Z1155 71),Z4131,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1826,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u6 Z651 6),Z3910,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1384,(R u7 Z1978 7),(R Z2776 u50 50)⟩,⟨⟨Z872,Z3987,Z872,Z872⟩,Z1531,Z2225,Z2862⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3308,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1041,Z4082,Z1041,Z1041⟩,Z1698,Z2439⟩,⟨⟨Z528,Z3598,Z528,Z528⟩,⟨Z1193,(R Z4148 u50 50),Z1193,Z1193⟩,Z1849,Z2674⟩,⟨⟨(R u7 Z694 7),Z3928,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1415,Z2034,Z2797⟩,⟨⟨Z902,Z4015,Z902,Z902⟩,Z1549,Z2241,Z2900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2906,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z911,Z4020,Z911,Z911⟩,Z1560,Z2253⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3313,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1053 u69 69),Z4087,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1722,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z554,Z3613,Z554,Z554⟩,⟨Z1202,Z4153,Z1202,Z1202⟩,Z1879,Z2679⟩,⟨⟨(R u7 Z704 7),Z3933,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1426,Z2042,Z2805⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u122 (R u121 Z2979 121) 122),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z945,(R Z4039 u45 45),Z945,Z945⟩,Z1579,Z2275⟩,⟨⟨(R u65 Z405 65),Z3372,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1093 70),Z4103,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1760,(R u57 Z2499 57)⟩,⟨⟨Z577,Z3746,Z577,Z577⟩,(R u122 Z1315 122),(R u6 Z1914 6),Z2699⟩,⟨⟨Z758,Z3954,Z758,Z758⟩,(R (R Z1477 u89 89) u125 125),Z2117,Z2823⟩⟩,⟨⟨⟨Z163,(R u122 Z3197 122),Z163,Z163⟩,⟨Z982,(R Z4055 u26 26),Z982,Z982⟩,Z1622,Z2356⟩,⟨⟨Z469,Z3425,Z469,Z469⟩,⟨(R u7 Z1127 7),Z4120,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1795,Z2610⟩,⟨⟨Z625,Z3854,Z625,Z625⟩,Z1356,(R u70 Z1950 70),(R Z2750 u125 125)⟩,⟨⟨Z789,Z3971,Z789,Z789⟩,Z1512,(R (R Z2193 u59 59) u171 171),Z2846⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3292,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1003,Z4071,Z1003,Z1003⟩,(R u1 Z1649 1),Z2388⟩,⟨⟨Z506,Z3517,Z506,Z506⟩,⟨Z1170,(R Z4137 u45 45),Z1170,Z1170⟩,Z1832,Z2647⟩,⟨⟨(R u70 Z668 70),Z3916,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1396 u26 26),(R u71 Z2000 71),Z2784⟩,⟨⟨Z880,(R Z3997 u45 45),Z880,Z880⟩,Z1536,Z2230,(R (R Z2885 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2910,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z921,(R Z4025 u50 50),Z921,Z921⟩,Z1564,Z2257⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3317,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1060 6),Z4091,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1731,Z2473⟩,⟨⟨Z558,Z3641,Z558,Z558⟩,⟨Z1212,Z4157,Z1212,Z1212⟩,Z1884,Z2683⟩,⟨⟨(R u71 Z720 71),Z3937,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1430,Z2049,Z2809⟩⟩,⟨⟨⟨Z88,(R u122 Z2998 122),Z88,Z88⟩,⟨Z950,Z4043,Z950,Z950⟩,Z1586,(R (R (R Z2325 u105 105) u111 111) u125 125)⟩,⟨⟨Z428,Z3378,Z428,Z428⟩,⟨(R u70 Z1100 70),Z4108,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1772,(R u57 Z2506 57)⟩,⟨⟨Z586,Z3754,Z586,Z586⟩,Z1328,(R u6 Z1921 6),Z2707⟩,⟨⟨Z766,Z3958,Z766,Z766⟩,Z1481,(R (R Z2141 u58 58) u170 170),Z2833⟩⟩,⟨⟨⟨Z189,Z3211,Z189,Z189⟩,⟨Z987,(R Z4059 u26 26),Z987,Z987⟩,Z1629,Z2360⟩,⟨⟨Z478,Z3445,Z478,Z478⟩,⟨(R u71 Z1142 71),Z4124,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1799,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z633,Z3897,Z633,Z633⟩,(R (R Z1372 u89 89) u123 123),(R u7 Z1962 7),Z2755⟩,⟨⟨(R u1 Z806 1),Z3976,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1518,(R (R (R Z2217 u105 105) u111 111) u123 123),Z2853⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3298,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1025 u5 5),Z4075,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1659 1),Z2399⟩,⟨⟨Z513,Z3524,Z513,Z513⟩,⟨Z1178,Z4141,Z1178,Z1178⟩,Z1837,Z2655⟩,⟨⟨(R u70 Z676 70),Z3920,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1406,Z2017,Z2788⟩,⟨⟨Z889,(R Z4001 u50 50),Z889,Z889⟩,Z1540,Z2234,Z2891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u57 Z2928 57),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z928,Z4031,Z928,Z928⟩,Z1569,Z2264⟩,⟨⟨(R u1 Z370 1),Z3321,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1071 6),(R Z4095 u50 50),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1744,Z2477⟩,⟨⟨Z563,Z3651,Z563,Z563⟩,⟨(R u57 Z1231 57),Z4161,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1892,Z2689⟩,⟨⟨(R Z735 u111 111),Z3946,(R Z735 u111 111),(R Z735 u111 111)⟩,(R (R Z1451 u61 61) u157 157),Z2060,Z2813⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3103 u123 123),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z973 u148 148),Z4047,(R Z973 u148 148),(R Z973 u148 148)⟩,(R (R Z1610 u64 64) u160 160),Z2340⟩,⟨⟨Z448,Z3385,Z448,Z448⟩,⟨Z1110,Z4112,Z1110,Z1110⟩,Z1777,(R u122 Z2582 122)⟩,⟨⟨Z609,Z3810,Z609,Z609⟩,Z1339,(R u70 Z1935 70),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z772,Z3963,Z772,Z772⟩,Z1491,Z2161,Z2837⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z993,Z4063,Z993,Z993⟩,Z1635,Z2365⟩,⟨⟨Z490,Z3472,Z490,Z490⟩,⟨(R u71 Z1150 71),Z4128,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1823 u164 164),Z2630⟩,⟨⟨(R u6 Z647 6),(R Z3907 u26 26),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1380,(R u7 Z1973 7),Z2762⟩,⟨⟨(R u65 Z830 65),(R Z3984 u26 26),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1523,(R (R (R Z2222 u105 105) u111 111) u123 123),Z2857⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3305,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1035,Z4079,Z1035,Z1035⟩,(R (R Z1687 u105 105) u113 113),(R Z2408 u45 45)⟩,⟨⟨Z522,Z3555,Z522,Z522⟩,⟨Z1187,Z4145,Z1187,Z1187⟩,Z1846,Z2665⟩,⟨⟨Z686,(R Z3925 u50 50),Z686,Z686⟩,Z1411,Z2025,Z2793⟩,⟨⟨Z898,Z4007,Z898,Z898⟩,Z1545,Z2238,Z2897⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u122 (R u121 Z2975 121) 122),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z935,Z4035,Z935,Z935⟩,Z1573,Z2269⟩,⟨⟨(R u1 Z383 1),Z3327,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1077 6),Z4099,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1749,(R Z2484 u111 111)⟩,⟨⟨Z569,Z3670,Z569,Z569⟩,⟨(R Z1237 u26 26),Z4165,(R Z1237 u26 26),(R Z1237 u26 26)⟩,(R Z1902 u69 69),Z2694⟩,⟨⟨Z749,Z3950,Z749,Z749⟩,Z1457,(R u57 Z2072 57),Z2818⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z978,(R Z4051 u26 26),Z978,Z978⟩,Z1616,Z2345⟩,⟨⟨Z459,Z3412,Z459,Z459⟩,⟨(R u7 Z1120 7),(R Z4116 u50 50),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1784,(R u122 Z2587 122)⟩,⟨⟨Z616,Z3818,Z616,Z616⟩,(R (R Z1347 u59 59) u155 155),(R u70 Z1944 70),Z2736⟩,⟨⟨Z781,Z3967,Z781,Z781⟩,Z1508,Z2183,Z2841⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R Z3260 u111 111) u123 123) u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z999,Z4067,Z999,Z999⟩,Z1639,Z2371⟩,⟨⟨Z500,Z3498,Z500,Z500⟩,⟨(R u71 Z1156 71),(R Z4132 u45 45),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1827,(R Z2643 u113 113)⟩,⟨⟨(R u6 Z653 6),Z3911,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1385,(R u71 Z1988 71),Z2780⟩,⟨⟨Z873,Z3989,Z873,Z873⟩,Z1532,Z2226,Z2863⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3309,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1043,(R Z4083 u50 50),Z1043,Z1043⟩,Z1704,Z2440⟩,⟨⟨Z538,Z3599,Z538,Z538⟩,⟨Z1194,(R Z4149 u50 50),Z1194,Z1194⟩,Z1850,Z2675⟩,⟨⟨(R u7 Z695 7),Z3929,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1418,Z2035,Z2800⟩,⟨⟨Z903,(R Z4016 u26 26),Z903,Z903⟩,Z1550,Z2242,Z2901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2907,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z913,Z4021,Z913,Z913⟩,Z1561,Z2254⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3314,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1054 u69 69),Z4088,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1725,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z555,Z3632,Z555,Z555⟩,⟨Z1204,Z4154,Z1204,Z1204⟩,Z1880,Z2680⟩,⟨⟨(R u7 Z706 7),Z3934,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1427,Z2043,Z2806⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u122 (R u121 Z2980 121) 122),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z947,Z4040,Z947,Z947⟩,Z1581,Z2311⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3373,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1095 70),Z4105,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1763,(R u57 Z2502 57)⟩,⟨⟨Z578,Z3750,Z578,Z578⟩,(R Z1316 u89 89),(R u6 Z1915 6),Z2700⟩,⟨⟨Z760,Z3955,Z760,Z760⟩,(R Z1478 u125 125),Z2135,Z2824⟩⟩,⟨⟨⟨Z164,Z3198,Z164,Z164⟩,⟨Z983,(R (R Z4056 u26 26) u50 50),Z983,Z983⟩,Z1623,Z2357⟩,⟨⟨Z472,Z3427,Z472,Z472⟩,⟨(R u7 Z1129 7),Z4121,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1796,Z2613⟩,⟨⟨(R Z627 u69 69),Z3866,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1365,(R u70 Z1951 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z792,Z3972,Z792,Z792⟩,Z1513,(R (R Z2194 u59 59) u171 171),Z2847⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3293,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1004,Z4072,Z1004,Z1004⟩,(R u1 Z1650 1),Z2389⟩,⟨⟨Z507,Z3519,Z507,Z507⟩,⟨Z1172,(R Z4138 u45 45),Z1172,Z1172⟩,Z1833,Z2652⟩,⟨⟨(R u70 Z670 70),Z3917,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1402,(R u71 Z2003 71),Z2785⟩,⟨⟨Z882,(R Z3998 u45 45),Z882,Z882⟩,Z1537,Z2231,Z2887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2911,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z924,Z4028,Z924,Z924⟩,Z1565,Z2258⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3318,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1065 6),Z4092,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1741,Z2474⟩,⟨⟨Z559,Z3644,Z559,Z559⟩,⟨Z1213,Z4158,Z1213,Z1213⟩,Z1886,Z2684⟩,⟨⟨(R u71 Z723 71),Z3938,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1433,Z2051,Z2810⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3052,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z951,Z4044,Z951,Z951⟩,Z1587,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z434,Z3380,Z434,Z434⟩,⟨(R u70 Z1102 70),Z4109,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1773,(R u122 Z2578 122)⟩,⟨⟨Z592,Z3755,Z592,Z592⟩,Z1333,(R u6 Z1923 6),Z2713⟩,⟨⟨Z768,Z3959,Z768,Z768⟩,Z1483,(R (R Z2143 u58 58) u170 170),Z2834⟩⟩,⟨⟨⟨Z190,Z3231,Z190,Z190⟩,⟨Z988,(R Z4060 u26 26),Z988,Z988⟩,Z1632,Z2361⟩,⟨⟨Z480,Z3446,Z480,Z480⟩,⟨(R u71 Z1144 71),(R Z4125 u50 50),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1805,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u6 Z641 6),Z3901,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1373 u123 123),(R u7 Z1965 7),Z2756⟩,⟨⟨(R u1 Z808 1),Z3978,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1519,(R (R (R Z2219 u105 105) u111 111) u123 123),Z2854⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3299,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1027 u5 5),Z4076,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1670 65),Z2401⟩,⟨⟨Z516,Z3545,Z516,Z516⟩,⟨Z1181,Z4142,Z1181,Z1181⟩,Z1839,Z2656⟩,⟨⟨(R u70 Z677 70),(R Z3922 u45 45),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1407,Z2019,Z2790⟩,⟨⟨Z892,(R Z4002 u50 50),Z892,Z892⟩,Z1541,Z2235,Z2892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z929,(R Z4032 u26 26),Z929,Z929⟩,Z1570,Z2266⟩,⟨⟨(R u1 Z373 1),Z3323,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1073 6),Z4096,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1745,Z2480⟩,⟨⟨Z564,Z3661,Z564,Z564⟩,⟨(R u57 Z1232 57),Z4162,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1895,Z2690⟩,⟨⟨Z739,(R Z3947 u26 26),Z739,Z739⟩,(R (R Z1452 u61 61) u157 157),Z2061,Z2814⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3158,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z975 u148 148),(R Z4048 u26 26),(R Z975 u148 148),(R Z975 u148 148)⟩,(R (R Z1612 u64 64) u160 160),Z2341⟩,⟨⟨Z450,Z3386,Z450,Z450⟩,⟨(R u7 Z1113 7),Z4113,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1778,Z2583⟩,⟨⟨Z610,Z3811,Z610,Z610⟩,(R (R Z1344 u59 59) u155 155),(R u70 Z1938 70),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z775,Z3964,Z775,Z775⟩,Z1496,(R Z2165 u105 105),Z2838⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3246,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z995,Z4064,Z995,Z995⟩,Z1636,Z2366⟩,⟨⟨Z493,Z3473,Z493,Z493⟩,⟨(R u71 Z1152 71),Z4129,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1824 u164 164),Z2639⟩,⟨⟨(R u6 Z648 6),(R Z3908 u26 26),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1381,(R u7 Z1976 7),Z2767⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3985,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1529,Z2223,Z2858⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3306,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1037,Z4080,Z1037,Z1037⟩,Z1693,Z2435⟩,⟨⟨Z526,Z3581,Z526,Z526⟩,⟨Z1189,Z4146,Z1189,Z1189⟩,Z1847,Z2666⟩,⟨⟨(R u7 Z688 7),(R Z3926 u50 50),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1412,Z2028,Z2794⟩,⟨⟨Z899,Z4011,Z899,Z899⟩,Z1546,Z2239,Z2898⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u122 (R u121 Z2976 121) 122),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z937,Z4036,Z937,Z937⟩,Z1575,Z2270⟩,⟨⟨(R Z391 u137 137),Z3328,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u70 Z1086 70),Z4100,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1751,(R Z2485 u111 111)⟩,⟨⟨Z574,Z3689,Z574,Z574⟩,⟨(R u122 Z1310 122),Z4166,(R u122 Z1310 122),(R u122 Z1310 122)⟩,Z1905,Z2695⟩,⟨⟨Z751,Z3951,Z751,Z751⟩,Z1462,(R u57 Z2074 57),Z2819⟩⟩,⟨⟨⟨Z141,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z141,Z141⟩,⟨Z979,(R Z4052 u26 26),Z979,Z979⟩,Z1617,Z2346⟩,⟨⟨Z460,Z3415,Z460,Z460⟩,⟨(R u7 Z1122 7),Z4117,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1786,(R Z2590 u113 113)⟩,⟨⟨Z618,Z3823,Z618,Z618⟩,(R (R Z1348 u59 59) u155 155),(R u70 Z1946 70),Z2742⟩,⟨⟨Z784,Z3968,Z784,Z784⟩,Z1509,Z2185,Z2843⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3261 u111 111) u125 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1000,(R Z4068 u45 45),Z1000,Z1000⟩,Z1640,Z2380⟩,⟨⟨Z501,Z3500,Z501,Z501⟩,⟨Z1158,(R (R Z4133 u45 45) u50 50),Z1158,Z1158⟩,Z1828,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u70 Z661 70),Z3912,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1393,(R u71 Z1991 71),Z2781⟩,⟨⟨Z875,Z3991,Z875,Z875⟩,Z1533,Z2227,(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3310,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1045,Z4084,Z1045,Z1045⟩,(R Z1716 u50 50),Z2444⟩,⟨⟨(R Z551 u140 140),Z3602,(R Z551 u140 140),(R Z551 u140 140)⟩,⟨Z1196,(R Z4150 u50 50),Z1196,Z1196⟩,Z1851,Z2676⟩,⟨⟨(R u7 Z697 7),Z3930,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1423,Z2038,Z2801⟩,⟨⟨Z905,Z4017,Z905,Z905⟩,Z1552,Z2243,Z2902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2908,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z916,Z4022,Z916,Z916⟩,Z1562,Z2255⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3315,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1056 u69 69),Z4089,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1727,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨Z556,Z3633,Z556,Z556⟩,⟨Z1207,Z4155,Z1207,Z1207⟩,Z1881,Z2681⟩,⟨⟨(R u71 Z714 71),Z3935,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1428,Z2045,Z2807⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u122 (R u121 Z2981 121) 122),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z948,(R Z4041 u50 50),Z948,Z948⟩,Z1584,(R (R (R Z2323 u105 105) u111 111) u125 125)⟩,⟨⟨Z421,Z3375,Z421,Z421⟩,⟨(R u70 Z1097 70),(R Z4106 u50 50),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1768,(R u57 Z2503 57)⟩,⟨⟨Z579,Z3752,Z579,Z579⟩,Z1322,(R u6 Z1918 6),Z2701⟩,⟨⟨Z761,Z3956,Z761,Z761⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2138 u58 58) u170 170),Z2829⟩⟩,⟨⟨⟨Z187,Z3200,Z187,Z187⟩,⟨Z984,(R Z4057 u26 26),Z984,Z984⟩,Z1626,Z2358⟩,⟨⟨Z474,Z3441,Z474,Z474⟩,⟨(R u7 Z1130 7),Z4122,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1797,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R Z628 u69 69),Z3868,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1370 u89 89) u123 123),Z1952,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u1 Z795 1),Z3974,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1516,(R (R Z2195 u59 59) u171 171),Z2849⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3294,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1019,Z4073,Z1019,Z1019⟩,(R u1 Z1653 1),Z2390⟩,⟨⟨Z510,Z3521,Z510,Z510⟩,⟨Z1174,(R Z4139 u45 45),Z1174,Z1174⟩,Z1834,Z2653⟩,⟨⟨(R u70 Z673 70),Z3918,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1403,(R Z2005 u111 111),Z2786⟩,⟨⟨Z884,Z3999,Z884,Z884⟩,Z1538,Z2232,Z2888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u57 Z2926 57),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z925,Z4029,Z925,Z925⟩,Z1566,Z2260⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3319,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1067 6),(R Z4093 u45 45),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1742,Z2475⟩,⟨⟨Z560,Z3645,Z560,Z560⟩,⟨Z1214,Z4159,Z1214,Z1214⟩,Z1889,Z2685⟩,⟨⟨(R u71 Z726 71),Z3941,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1449 u157 157),Z2054,Z2811⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u122 Z3091 122),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z957,Z4045,Z957,Z957⟩,Z1590,(R (R (R Z2328 u105 105) u111 111) u125 125)⟩,⟨⟨(R Z442 u26 26),Z3382,(R Z442 u26 26),(R Z442 u26 26)⟩,⟨(R u70 Z1103 70),Z4110,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1774,Z2579⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3756,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,Z1334,(R u6 Z1924 6),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z769,Z3960,Z769,Z769⟩,Z1485,(R u122 Z2159 122),Z2835⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z989,(R Z4061 u26 26),Z989,Z989⟩,Z1633,Z2362⟩,⟨⟨Z481,Z3469,Z481,Z481⟩,⟨(R u71 Z1146 71),Z4126,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1806,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u6 Z642 6),Z3904,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1374 u89 89) u123 123),(R u7 Z1967 7),Z2757⟩,⟨⟨(R u65 Z821 65),Z3980,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1520,(R (R Z2220 u105 105) u123 123),Z2855⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3300,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1032,Z4077,Z1032,Z1032⟩,(R u65 Z1673 65),(R Z2404 u45 45)⟩,⟨⟨Z519,Z3546,Z519,Z519⟩,⟨Z1184,Z4143,Z1184,Z1184⟩,Z1841,Z2657⟩,⟨⟨(R u70 Z679 70),Z3923,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1408,Z2022,Z2791⟩,⟨⟨Z894,Z4003,Z894,Z894⟩,Z1543,Z2236,Z2893⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u122 (R u121 Z2973 121) 122),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z931,Z4033,Z931,Z931⟩,Z1571,Z2267⟩,⟨⟨(R u1 Z376 1),Z3324,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1074 6),Z4097,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1746,(R Z2482 u111 111)⟩,⟨⟨Z566,Z3663,Z566,Z566⟩,⟨(R u57 Z1234 57),Z4163,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1900 u69 69),Z2692⟩,⟨⟨Z745,(R Z3948 u26 26),Z745,Z745⟩,(R (R Z1453 u61 61) u157 157),Z2062,Z2815⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3178,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z976 u148 148),(R Z4049 u26 26),(R Z976 u148 148),(R Z976 u148 148)⟩,(R (R Z1613 u64 64) u160 160),Z2342⟩,⟨⟨Z451,Z3388,Z451,Z451⟩,⟨(R u7 Z1116 7),(R Z4114 u45 45),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1780,(R u122 Z2585 122)⟩,⟨⟨Z612,Z3816,Z612,Z612⟩,(R (R Z1345 u59 59) u155 155),(R u70 Z1940 70),Z2729⟩,⟨⟨Z777,(R Z3965 u50 50),Z777,Z777⟩,Z1497,Z2170,Z2839⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R Z3258 u111 111) u123 123) u125 125),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z996,Z4065,Z996,Z996⟩,Z1637,Z2368⟩,⟨⟨Z495,Z3489,Z495,Z495⟩,⟨(R u71 Z1153 71),Z4130,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1825 u164 164),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u6 Z650 6),Z3909,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1382,(R u7 Z1977 7),Z2768⟩,⟨⟨(R (R Z870 u26 26) u50 50),Z3986,(R (R Z870 u26 26) u50 50),(R (R Z870 u26 26) u50 50)⟩,Z1530,Z2224,Z2859⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3307,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1039,(R Z4081 u45 45),Z1039,Z1039⟩,Z1695,Z2437⟩,⟨⟨Z527,Z3586,Z527,Z527⟩,⟨Z1191,(R Z4147 u50 50),Z1191,Z1191⟩,Z1848,Z2667⟩,⟨⟨(R u7 Z691 7),Z3927,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1413,Z2033,Z2796⟩,⟨⟨Z900,Z4013,Z900,Z900⟩,Z1547,Z2240,Z2899⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u122 (R u121 Z2977 121) 122),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z939,Z4037,Z939,Z939⟩,Z1576,Z2272⟩,⟨⟨(R u65 Z396 65),Z3351,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1089 70),Z4101,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1752,(R Z2486 u111 111)⟩,⟨⟨Z575,Z3690,Z575,Z575⟩,⟨Z1312,Z4167,Z1312,Z1312⟩,(R u6 Z1909 6),Z2697⟩,⟨⟨Z752,Z3952,Z752,Z752⟩,Z1468,(R u57 Z2078 57),Z2820⟩⟩,⟨⟨⟨Z161,(R (R (R Z3184 u58 58) u64 64) u190 190),Z161,Z161⟩,⟨Z980,(R Z4053 u26 26),Z980,Z980⟩,Z1620,Z2348⟩,⟨⟨Z463,Z3417,Z463,Z463⟩,⟨(R u7 Z1124 7),Z4118,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1789,Z2594⟩,⟨⟨Z619,Z3824,Z619,Z619⟩,Z1353,(R u70 Z1947 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z786,Z3969,Z786,Z786⟩,Z1510,Z2188,Z2844⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3262 u111 111) u123 123),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1001,Z4069,Z1001,Z1001⟩,(R u1 Z1644 1),Z2381⟩,⟨⟨Z503,Z3501,Z503,Z503⟩,⟨Z1163,(R Z4134 u45 45),Z1163,Z1163⟩,Z1830,(R Z2645 u123 123)⟩,⟨⟨(R u70 Z664 70),Z3913,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1394,(R u71 Z1994 71),Z2782⟩,⟨⟨Z876,Z3993,Z876,Z876⟩,Z1534,Z2228,(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3311,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1048,Z4085,Z1048,Z1048⟩,Z1720,Z2450⟩,⟨⟨(R Z552 u140 140),Z3606,(R Z552 u140 140),(R Z552 u140 140)⟩,⟨Z1198,(R Z4151 u50 50),Z1198,Z1198⟩,Z1852,Z2677⟩,⟨⟨(R u7 Z701 7),Z3931,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1424,Z2039,Z2803⟩,⟨⟨Z907,Z4018,Z907,Z907⟩,Z1553,Z2250,Z2903⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2444370 ok2444370)
