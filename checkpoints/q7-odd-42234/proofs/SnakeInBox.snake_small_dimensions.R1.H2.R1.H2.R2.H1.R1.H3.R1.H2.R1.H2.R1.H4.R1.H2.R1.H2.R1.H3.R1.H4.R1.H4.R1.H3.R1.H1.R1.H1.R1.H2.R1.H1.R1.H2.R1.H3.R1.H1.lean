import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2466004 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3244321) (lf 286739) (lf 286739)) (node (lf 8560118009301034107016) (lf 136354475212896) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 55530236715075) (lf 59930430971941)) (node (node (lf 1450129) (lf 3391835) (lf 1450129) (lf 1450129)) (lf 62126769446959) (lf 5167996997) (lf 13355929156955920744490)) (node (node (lf 120409073885339) (lf 15301910628) (lf 120409073885339) (lf 120409073885339)) (lf 66524279119913) (lf 680005) (lf 1144046262788374702)) (node (node (lf 2886000675) (lf 117659019165736) (lf 2886000675) (lf 2886000675)) (lf 7084401006900703232156) (lf 8389369885) (lf 141304358756543))) (node (node (node (lf 565253) (lf 3309867) (lf 565253) (lf 565253)) (node (lf 837765199746654370) (lf 17047683192) (lf 837765199746654370) (lf 837765199746654370)) (lf 4899528771) (lf 7047241767)) (node (node (lf 3556974613) (lf 3391851) (lf 3556974613) (lf 3556974613)) (lf 8855234388183685070992) (lf 15906480325) (lf 59930565189677)) (node (node (lf 12684861595) (lf 12483354682) (lf 12684861595) (lf 12684861595)) (lf 1116994424494424216) (lf 14967038103) (lf 132507192074417)) (node (node (lf 55528894341157) (lf 136351522422836) (lf 55528894341157) (lf 55528894341157)) (lf 140200686117051) (lf 52232909938719) (lf 141304224751809))) (node (node (node (lf 110512261243017) (lf 3391803) (lf 110512261243017) (lf 110512261243017)) (lf 12684992683) (lf 44535120453641) (lf 8121032745)) (node (node (lf 118207768879251) (lf 3539315) (lf 118207768879251) (lf 118207768879251)) (lf 11363464596172608782372) (lf 14966972619) (lf 130307900350669)) (node (node (lf 4228112407) (lf 10201735192) (lf 4228112407) (lf 4228112407)) (lf 1548349) (lf 991305) (lf 811059)) (node (node (lf 8412526040113556504708) (lf 123158187999296) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115691421881) (lf 140202699579599) (lf 3227907))) (node (node (node (lf 9961593105864873607174) (lf 3211591) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228243495) (lf 58829979607107) (lf 128108474212521)) (node (node (lf 720660063086346376) (lf 3383707) (lf 720660063086346376) (lf 720660063086346376)) (lf 1396149973103722518) (lf 123709085556937) (lf 9298240007367613317292)) (node (node (lf 87046200935750735069642768) (lf 98966247473176) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115557187765) (lf 999920078253801626) (lf 208915598770236)) (node (node (lf 89464347826477860678582308) (lf 123159664394326) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 9445602264933595545776) (lf 1013431976714698912) (lf 3260685)))) (node (node (node (node (lf 1597573) (lf 3227941) (lf 1597573) (lf 1597573)) (node (lf 58827831861283) (lf 131956697071716) (lf 58827831861283) (lf 58827831861283)) (lf 6778626117) (lf 13134568224772871192612)) (node (node (lf 3422724115) (lf 3318163) (lf 3422724115) (lf 3422724115)) (lf 91882494649641645491191824) (lf 6241787981) (lf 131407411765419)) (node (node (lf 120409073868947) (lf 16107217008) (lf 120409073868947) (lf 120409073868947)) (lf 106115288703129) (lf 5570600981) (lf 1974385)) (node (node (lf 11208532131) (lf 128654135607336) (lf 11208532131) (lf 11208532131)) (lf 9298010295745849426076) (lf 139103053766861) (lf 140203773386943))) (node (node (node (lf 1613957) (lf 3391797) (lf 1613957) (lf 1613957)) (lf 1053944579064422562) (lf 5839052867) (lf 1612345847780524070)) (node (node (lf 99516339626131) (lf 3285391) (lf 99516339626131) (lf 99516339626131)) (lf 434227) (lf 5436465227) (lf 62129722662989)) (node (node (lf 14832378013) (lf 14362402902) (lf 14832378013) (lf 14832378013)) (lf 33539064487979) (lf 712777) (lf 141303419347153)) (node (node (lf 99517145063587) (lf 109963645616186) (lf 99517145063587) (lf 99517145063587)) (lf 140200551866527) (lf 140202833862875) (lf 141303956250849))) (node (node (node (lf 368645) (lf 3211583) (lf 368645) (lf 368645)) (lf 15906250925) (lf 128107132035269) (lf 62129454227497)) (node (node (lf 963857191877664902) (lf 3424633) (lf 963857191877664902) (lf 963857191877664902)) (lf 103915996881045) (lf 16040845519) (lf 139104396091621)) (node (node (lf 14966595743) (lf 12885426193) (lf 14966595743) (lf 14966595743)) (lf 33539064504349) (lf 8120967193) (lf 2040023)) (node (node (lf 3154452519) (lf 136352327729216) (lf 3154452519) (lf 3154452519)) (lf 106115691389089) (lf 1843297) (lf 3416479))) (node (node (node (lf 1433735) (lf 3244363) (lf 1433735) (lf 1433735)) (lf 11879702695) (lf 120410416455883) (lf 136904835670185)) (node (node (lf 828750302635262088) (lf 10201636888) (lf 828750302635262088) (lf 828750302635262088)) (lf 3825639449) (lf 8265082710607389065360) (lf 7584210991)) (node (node (lf 123708011454623) (lf 117657945423896) (lf 123708011454623) (lf 123708011454623)) (lf 103916399665325) (lf 122060489179290) (lf 141304224653501)) (node (node (lf 128104447402149) (lf 136353804124246) (lf 128104447402149) (lf 128104447402149)) (lf 9445602263833815416992) (lf 1153045214430625952) (lf 3211535)))) (node (node (node (node (lf 1335443) (lf 3408169) (lf 1335443) (lf 1335443)) (node (lf 129204361732267) (lf 131957099724906) (lf 129204361732267) (lf 129204361732267)) (lf 125907840311491) (lf 128108474179749)) (node (node (lf 5570256915) (lf 3424613) (lf 5570256915) (lf 5570256915)) (lf 106114751783081) (lf 14027432139) (lf 130857655943338)) (node (node (lf 1946378261) (lf 16912523388) (lf 1946378261) (lf 1946378261)) (lf 136901614280857) (lf 1531274456344330260) (lf 13577312605488510795824)) (node (node (lf 1351717) (lf 17047027752) (lf 1351717) (lf 1351717)) (lf 35738356244511) (lf 1135030266232520908) (lf 141304359002337))) (node (node (node (lf 581639) (lf 3522869) (lf 581639) (lf 581639)) (lf 7315234859) (lf 118210990497987) (lf 7584161893)) (node (node (lf 810733705035423876) (lf 3441009) (lf 810733705035423876) (lf 810733705035423876)) (lf 483379) (lf 5302214727) (lf 68726792429645)) (node (node (lf 8117414157133615939732) (lf 15704342535) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105016045559963) (lf 8120967255) (lf 132506789224625)) (node (node (lf 125906229436579) (lf 128655343566906) (lf 125906229436579) (lf 125906229436579)) (lf 1144019871287591070) (lf 123710025162911) (lf 9482770506747171700960))) (node (node (node (lf 1286289) (lf 3375425) (lf 1286289) (lf 1286289)) (lf 8707709976289488486564) (lf 936859236700815496) (lf 66528037642313)) (node (node (lf 88520954929301) (lf 3187075) (lf 88520954929301) (lf 88520954929301)) (lf 103366241058964) (lf 62128917192777) (lf 139104396091565)) (node (node (lf 12819095703) (lf 14630469649) (lf 12819095703) (lf 12819095703)) (lf 35738221977645) (lf 12765570287955625001034) (lf 206716307046456)) (node (node (lf 385063) (lf 123158724870216) (lf 385063) (lf 385063)) (lf 106115557171377) (lf 123710025212065) (lf 3547567))) (node (node (node (lf 1695919) (lf 3211601) (lf 1695919) (lf 1695919)) (lf 12819226795) (lf 129207314784459) (lf 1117020815994978472)) (node (node (lf 50031738740763) (lf 12483338298) (lf 50031738740763) (lf 50031738740763)) (lf 8120705081) (lf 712787) (lf 140203907735787)) (node (node (lf 123708011454617) (lf 131951596797976) (lf 123708011454617) (lf 123708011454617)) (lf 139100906021021) (lf 8389369947) (lf 140754468831420)) (node (node (lf 101716705222793) (lf 128657491050586) (lf 101716705222793) (lf 101716705222793)) (lf 5570601027) (lf 6778806307) (lf 3326223)))) (node (node (node (node (lf 1089541) (lf 3162411) (lf 1089541) (lf 1089541)) (node (lf 102816082649251) (lf 136355548954736) (lf 102816082649251) (lf 102816082649251)) (lf 1026930679425286276) (lf 1062977070777794724)) (node (node (lf 84672462880915) (lf 3408231) (lf 84672462880915) (lf 84672462880915)) (lf 132503030833321) (lf 14027432133) (lf 62129722712141)) (node (node (lf 6241361941) (lf 1187975) (lf 6241361941) (lf 6241361941)) (lf 136901614182553) (lf 6376054807) (lf 141303419363565)) (node (node (lf 55528894275619) (lf 117659824472116) (lf 55528894275619) (lf 55528894275619)) (lf 4228341791) (lf 1135030266232406172) (lf 141304358904001))) (node (node (node (lf 1630343) (lf 3473719) (lf 1630343) (lf 1630343)) (lf 7315234853) (lf 963883583378350214) (lf 8121098345)) (node (node (lf 5838675991) (lf 3391859) (lf 5838675991) (lf 5838675991)) (lf 3959840787) (lf 14027448523) (lf 139104396091627)) (node (node (lf 4228128799) (lf 16644104312) (lf 4228128799) (lf 4228128799)) (lf 104466222637210) (lf 8120885273) (lf 9445818464107209818288)) (node (node (lf 125906229502117) (lf 17047175226) (lf 125906229502117) (lf 125906229502117)) (lf 11806208975238779568176) (lf 140202699612375) (lf 3162371))) (node (node (node (lf 1679533) (lf 3547567) (lf 1679533) (lf 1679533)) (lf 4228259887) (lf 1044949476249731208) (lf 132506789388489)) (node (node (lf 101715094462601) (lf 3416479) (lf 101715094462601) (lf 101715094462601)) (lf 3422871575) (lf 132505178595533) (lf 9298240007368016167084)) (node (node (lf 1318945) (lf 16644186232) (lf 1318945) (lf 1318945)) (lf 68723839311901) (lf 122610379350171) (lf 141303956185273)) (node (node (lf 95668787273862) (lf 136352864600136) (lf 95668787273862) (lf 95668787273862)) (lf 141300197728417) (lf 141302345474257) (lf 3227913))) (node (node (node (lf 401425) (lf 3424597) (lf 401425) (lf 401425)) (lf 16040583343) (lf 129207314768067) (lf 61030211084331)) (node (node (lf 102815008792731) (lf 14362001413) (lf 102815008792731) (lf 102815008792731)) (lf 35737953542185) (lf 6107619411) (lf 140203907735727)) (node (node (lf 2617548835) (lf 98967321215016) (lf 2617548835) (lf 2617548835)) (lf 139101174472877) (lf 8389402717) (lf 17249067247)) (node (node (lf 8560118009301034123428) (lf 17047437402) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 13624713411) (lf 7181459523) (lf 3244315))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3359011) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1400875) (lf 138553498501216) (lf 1400875) (lf 1400875)) (lf 6778560579) (lf 13134568226422340206660)) (node (node (lf 1712273) (lf 3440987) (lf 1712273) (lf 1712273)) (lf 62126769446957) (lf 6241755211) (lf 13355938164155175485482)) (node (node (lf 102815008776339) (lf 15704342533) (lf 102815008776339) (lf 102815008776339)) (lf 66524279119897) (lf 679957) (lf 1080995317913600174)) (node (node (lf 3422871587) (lf 119858042454056) (lf 3422871587) (lf 3422871587)) (lf 9298023808194401697964) (lf 123709890977997) (lf 17114718431))) (node (node (node (lf 1122437) (lf 3178801) (lf 1122437) (lf 1122437)) (node (lf 1053937981860438178) (lf 17047715964) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5302198343) (lf 6644359207)) (node (node (lf 3557007381) (lf 3441003) (lf 3557007381) (lf 3557007381)) (lf 8855301943827497320592) (lf 15906611405) (lf 68726792478797)) (node (node (lf 14832345243) (lf 12886007872) (lf 14832345243) (lf 14832345243)) (lf 1116998273120665752) (lf 14430036119) (lf 141303419347177)) (node (node (lf 88253503491431971867082756) (lf 138550545711156) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140200686117039) (lf 12913153249393488019486) (lf 141304224686305))) (node (node (node (lf 6198790635083801870468) (lf 3440955) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 15906218155) (lf 128106595147973) (lf 7047028777)) (node (node (lf 118208171548823) (lf 3252619) (lf 118208171548823) (lf 118208171548823)) (lf 11363464596172608782356) (lf 16040714443) (lf 130307900350637)) (node (node (lf 6375858207) (lf 11275477032) (lf 6375858207) (lf 6375858207)) (lf 35738222026805) (lf 598041) (lf 679987)) (node (node (lf 8412526040113757855876) (lf 125357211287616) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115691421857) (lf 8265145767599913156766) (lf 3293443))) (node (node (node (lf 1302673) (lf 3227975) (lf 1302673) (lf 1302673)) (lf 7449468967) (lf 12175256455500821782594) (lf 136905372803273)) (node (node (lf 828750302635278484) (lf 1105925) (lf 828750302635278484) (lf 828750302635278484)) (lf 1515577) (lf 132505178579145) (lf 1957999)) (node (node (lf 123705863954589) (lf 102264782405656) (lf 123705863954589) (lf 123705863954589)) (lf 106115557187757) (lf 122060556427418) (lf 208915598639164)) (node (node (lf 89464347826474012186542088) (lf 125358687682646) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 9445602264933595545760) (lf 1153045214564941984) (lf 3293453)))) (node (node (node (node (lf 1204359) (lf 3309861) (lf 1204359) (lf 1204359)) (node (lf 10994520702001000833058) (lf 136354743648356) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 97926681079912863791333380) (lf 13134568226422339960868)) (node (node (lf 1812127763) (lf 3514795) (lf 1812127763) (lf 1812127763)) (lf 97318524526761) (lf 7315529805) (lf 130857723322570)) (node (node (lf 837756402579759250) (lf 16643981317) (lf 837756402579759250) (lf 837756402579759250)) (lf 136902151184565) (lf 761925) (lf 62129856946225)) (node (node (lf 11476967587) (lf 131952670539816) (lf 11476967587) (lf 11476967587)) (lf 9298023808193998979228) (lf 139103053766813) (lf 1153061708313116862))) (node (node (node (lf 73735) (lf 3424565) (lf 73735) (lf 73735)) (lf 1417261) (lf 5839118407) (lf 1612349146718060582)) (node (node (lf 99516339658901) (lf 3309935) (lf 99516339658901) (lf 99516339658901)) (lf 3959857203) (lf 5436465223) (lf 62129722662957)) (node (node (lf 12684861589) (lf 14630469639) (lf 12684861589) (lf 12684861589)) (lf 11584834534455804051498) (lf 991319) (lf 132507057660081)) (node (node (lf 125905424130211) (lf 117660227125306) (lf 125905424130211) (lf 125905424130211)) (lf 864796144299262110) (lf 123710025195679) (lf 141303956250817))) (node (node (node (lf 368669) (lf 3244351) (lf 368669) (lf 368669)) (lf 12684992677) (lf 128106595131529) (lf 66527500738633)) (node (node (lf 963857191810515078) (lf 3449251) (lf 963857191810515078) (lf 963857191810515078)) (lf 103366442524836) (lf 8781650092566125297862) (lf 132507057823949)) (node (node (lf 10671579287) (lf 13422960712) (lf 10671579287) (lf 10671579287)) (lf 68723570860085) (lf 8120770585) (lf 2089175)) (node (node (lf 335911) (lf 138551351017536) (lf 335911) (lf 335911)) (lf 141300197744825) (lf 6510338129) (lf 3449251))) (node (node (node (lf 1695879) (lf 3293515) (lf 1695879) (lf 1695879)) (lf 12819243183) (lf 129206509478091) (lf 1117024664621449416)) (node (node (lf 1269787) (lf 11275378728) (lf 1269787) (lf 1269787)) (lf 8120639541) (lf 8855378520966094717072) (lf 7449960527)) (node (node (lf 106113677893785) (lf 123155503644696) (lf 106113677893785) (lf 106113677893785)) (lf 103916399665309) (lf 1810525) (lf 141304224522429)) (node (node (lf 101716705222821) (lf 138552827412566) (lf 101716705222821) (lf 101716705222821)) (lf 1597507) (lf 827491) (lf 3244303)))) (node (node (node (node (lf 1597587) (lf 3424553) (lf 1597587) (lf 1597587)) (node (lf 102815948431523) (lf 136355146301546) (lf 102815948431523) (lf 102815948431523)) (lf 125907840344261) (lf 130307497435301)) (node (node (lf 10134659219) (lf 3457381) (lf 10134659219) (lf 10134659219)) (lf 132503030849705) (lf 13758980293) (lf 1941613)) (node (node (lf 6241361947) (lf 2080773) (lf 6241361947) (lf 6241361947)) (lf 106115288604825) (lf 1761367) (lf 13577312605488242360368)) (node (node (lf 24741763391523) (lf 102266661453876) (lf 24741763391523) (lf 24741763391523)) (lf 4362592303) (lf 1008927827197264028) (lf 141304359002305))) (node (node (node (lf 1122439) (lf 3359031) (lf 1122439) (lf 1122439)) (lf 3288703013) (lf 118211393167559) (lf 8121032805)) (node (node (lf 1237015) (lf 3457393) (lf 1237015) (lf 1237015)) (lf 417827) (lf 7449731147) (lf 68726792429613)) (node (node (lf 1302559) (lf 15704580202) (lf 1302559) (lf 1302559)) (lf 103916399583387) (lf 6510272537) (lf 9445818464107210014928)) (node (node (lf 99517413531813) (lf 131953878499386) (lf 99517413531813) (lf 99517413531813)) (lf 1144019321196232862) (lf 140202833862863) (lf 9482770506747171700928))) (node (node (node (lf 1679505) (lf 3408193) (lf 1679505) (lf 1679505)) (lf 1433647) (lf 8560226109437932765320) (lf 66528037642281)) (node (node (lf 84122774184073) (lf 3219847) (lf 84122774184073) (lf 84122774184073)) (lf 846777897163456660) (lf 101553310987325458780586000) (lf 139104127590605)) (node (node (lf 14966579351) (lf 15033573472) (lf 14966579351) (lf 14966579351)) (lf 35738221977629) (lf 12765570287955625000986) (lf 17249018089)) (node (node (lf 96218610196643) (lf 125357748158536) (lf 96218610196643) (lf 96218610196643)) (lf 106115557171361) (lf 141302345490641) (lf 3383707))) (node (node (node (lf 927837191354318982) (lf 3244369) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040452267) (lf 120410416439491) (lf 1117024664621220008)) (node (node (lf 50031738707987) (lf 12885426181) (lf 50031738707987) (lf 50031738707987)) (lf 3825541145) (lf 745555) (lf 132507192090831)) (node (node (lf 7084274890716363292816) (lf 136349643374616) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557138605) (lf 6241869853) (lf 140754468700348)) (node (node (lf 128104984289417) (lf 131956025983066) (lf 128104984289417) (lf 128104984289417)) (lf 5033746499) (lf 876643) (lf 3211543)))) (node (node (node (node (lf 73733) (lf 3195179) (lf 73733) (lf 73733)) (node (lf 129204361715875) (lf 138554572243056) (lf 129204361715875) (lf 129204361715875)) (lf 1026932878448541828) (lf 127558718357668)) (node (node (lf 1220629) (lf 3424615) (lf 1220629) (lf 1220629)) (lf 132504104607917) (lf 14832771277) (lf 62129722712109)) (node (node (lf 6241624093) (lf 10201653272) (lf 6241624093) (lf 6241624093)) (lf 864792845361676440) (lf 5839052823) (lf 132507192107217)) (node (node (lf 29140078370853) (lf 125356405981236) (lf 29140078370853) (lf 29140078370853)) (lf 11732417495893935505438) (lf 1826911) (lf 141304358772929))) (node (node (node (lf 1122313) (lf 3506487) (lf 1122313) (lf 1122313)) (lf 7315365933) (lf 963883583311200390) (lf 7584161865)) (node (node (lf 5838659603) (lf 3424627) (lf 5838659603) (lf 5838659603)) (lf 1482805) (lf 14966989007) (lf 132507057873101)) (node (node (lf 2080595991) (lf 16912539772) (lf 2080595991) (lf 2080595991)) (lf 855787295844155546) (lf 794697) (lf 9445818464106941382832)) (node (node (lf 6641602578041397330052) (lf 109964048269376) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 11806208975238779568160) (lf 122610245099679) (lf 3187075))) (node (node (node (lf 918828892453732484) (lf 3227973) (lf 918828892453732484) (lf 918828892453732484)) (lf 3154468903) (lf 1663051) (lf 132506789388457)) (node (node (lf 101715631349909) (lf 3441021) (lf 101715631349909) (lf 101715631349909)) (lf 1396149973103820838) (lf 123709085573321) (lf 8855504637150434525356)) (node (node (lf 35736342749213) (lf 2080785) (lf 35736342749213) (lf 35736342749213)) (lf 68723570810925) (lf 121510733373595) (lf 140754200363192)) (node (node (lf 95668720124038) (lf 138551887888456) (lf 95668720124038) (lf 95668720124038)) (lf 106115288670369) (lf 123709890896033) (lf 3178765))) (node (node (node (lf 663569) (lf 3490133) (lf 663569) (lf 663569)) (lf 8781505959783715651750) (lf 981897982156300482) (lf 59930565173291)) (node (node (lf 120407194837147) (lf 14362386518) (lf 120407194837147) (lf 120407194837147)) (lf 35737953542169) (lf 5839151123) (lf 140203773485263)) (node (node (lf 2885984291) (lf 102265856147496) (lf 2885984291) (lf 2885984291)) (lf 139101174472861) (lf 68725987057741) (lf 17249067231)) (node (node (lf 8560081976655523119240) (lf 125359358771296) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 13624729795) (lf 7181459491) (lf 3277083))))) (node (node (node (node (node (lf 1204357) (lf 3178789) (lf 1204357) (lf 1204357)) (node (lf 58827831877675) (lf 17047486560) (lf 58827831877675) (lf 58827831877675)) (lf 55530505183301) (lf 13134568226422340206628)) (node (node (lf 1543675923) (lf 3490139) (lf 1543675923) (lf 1543675923)) (lf 62126769446953) (lf 7315497035) (lf 131407546245323)) (node (node (lf 120407194820755) (lf 15704563818) (lf 120407194820755) (lf 120407194820755)) (lf 66524816023593) (lf 6241804357) (lf 1144046262788145326)) (node (node (lf 6644129827) (lf 123156577386536) (lf 6644129827) (lf 6644129827)) (lf 9298023808194401697948) (lf 139103322218715) (lf 17114718399))) (node (node (node (lf 1220741) (lf 3309873) (lf 1220741) (lf 1220741)) (lf 1053944579064430763) (lf 5839069255) (lf 1612349146718289990)) (node (node (lf 86321931657363) (lf 3457387) (lf 86321931657363) (lf 86321931657363)) (lf 8855301943827497287824) (lf 8707854109071898132676) (lf 68726792478765)) (node (node (lf 10805813397) (lf 13422878792) (lf 10805813397) (lf 10805813397)) (lf 1531963) (lf 122060220711062) (lf 132507057856721)) (node (node (lf 88255274378863047984037892) (lf 17047126068) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200686117023) (lf 123710025195735) (lf 141304224686273))) (node (node (node (lf 7379382255801213173892) (lf 3522875) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11879686309) (lf 110514274869385) (lf 66528037642341)) (node (node (lf 711652314142883974) (lf 3375481) (lf 711652314142883974) (lf 711652314142883974)) (lf 11363446580124630417428) (lf 14966972615) (lf 139104127639757)) (node (node (lf 10805829787) (lf 12080783412) (lf 10805829787) (lf 10805829787)) (lf 68723839311931) (lf 991257) (lf 203416228479026)) (node (node (lf 1368103) (lf 128655746220096) (lf 1368103) (lf 1368103)) (lf 141300197744829) (lf 9371954918371161129118) (lf 3326211))) (node (node (node (lf 1695889) (lf 3293511) (lf 1695889) (lf 1695889)) (lf 7449600047) (lf 12175328513094859710530) (lf 136905372803241)) (node (node (lf 828746454143238280) (lf 1089553) (lf 828746454143238280) (lf 828746454143238280)) (lf 4362543157) (lf 132506252353741) (lf 7584211051)) (node (node (lf 106113677910169) (lf 105563317338136) (lf 106113677910169) (lf 106113677910169)) (lf 106115557187741) (lf 999920078253801626) (lf 1711436585126035516)) (node (node (lf 89464347826477860678582280) (lf 128657222615126) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 9445602264933595480224) (lf 9445746397716005126304) (lf 3326221)))) (node (node (node (node (lf 1335431) (lf 3326245) (lf 1335431) (lf 1335431)) (node (lf 10994736874783114616866) (lf 138553766936676) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 112713432342723) (lf 130307766132933)) (node (node (lf 5570224147) (lf 3375461) (lf 5570224147) (lf 5570224147)) (lf 106114751783085) (lf 6241755205) (lf 130857723322538)) (node (node (lf 981871590655615122) (lf 16644087928) (lf 981871590655615122) (lf 981871590655615122)) (lf 101716973658265) (lf 761877) (lf 13577312605488510992464)) (node (node (lf 11476983971) (lf 136350717116456) (lf 11476983971) (lf 11476983971)) (lf 1564735) (lf 139103322218701) (lf 141304359002361))) (node (node (node (lf 188423) (lf 3473717) (lf 188423) (lf 188423)) (lf 3288703019) (lf 98530627489893313900199942) (lf 1612349146315407398)) (node (node (lf 702645114753925252) (lf 3375473) (lf 702645114753925252) (lf 702645114753925252)) (lf 3557187619) (lf 6376005711) (lf 68727060930637)) (node (node (lf 14832345237) (lf 15033491552) (lf 14832345237) (lf 14832345237)) (lf 11584834534455804051482) (lf 712729) (lf 141303419314385)) (node (node (lf 99517413499043) (lf 123157785346106) (lf 99517413499043) (lf 99517413499043)) (lf 1144019871287689390) (lf 123710025162959) (lf 141303956119745))) (node (node (node (lf 630829) (lf 3277119) (lf 630829) (lf 630829)) (lf 15906218149) (lf 128107132035209) (lf 66527500738601)) (node (node (lf 1253401) (lf 3473785) (lf 1253401) (lf 1253401)) (lf 103366442524820) (lf 1712209) (lf 132507057823917)) (node (node (lf 12819095707) (lf 14362001425) (lf 12819095707) (lf 12819095707)) (lf 68723570860077) (lf 1794139) (lf 17047683286)) (node (node (lf 3154436131) (lf 17047224384) (lf 3154436131) (lf 3154436131)) (lf 106115691323553) (lf 123710025212113) (lf 3482023))) (node (node (node (lf 1433759) (lf 3342667) (lf 1433759) (lf 1433759)) (lf 16040468655) (lf 120410282221763) (lf 1117024664621449384)) (node (node (lf 32437673631771) (lf 12080685108) (lf 32437673631771) (lf 32437673631771)) (lf 4362543145) (lf 8855446076609906966672) (lf 7449960495)) (node (node (lf 123705863938201) (lf 125354526933016) (lf 123705863938201) (lf 123705863938201)) (lf 139100906021045) (lf 6510321755) (lf 139104127525053)) (node (node (lf 97318121808009) (lf 17047404630) (lf 97318121808009) (lf 97318121808009)) (lf 4765294659) (lf 7181475939) (lf 3260687)))) (node (node (node (node (lf 1597603) (lf 3457321) (lf 1597603) (lf 1597603)) (node (lf 129204227498147) (lf 138554169589866) (lf 129204227498147) (lf 129204227498147)) (lf 918844288368394372) (lf 129757943210180)) (node (node (lf 10403094675) (lf 3539301) (lf 10403094675) (lf 10403094675)) (lf 132504104607919) (lf 14832738507) (lf 62129722712165)) (node (node (lf 6241394717) (lf 2080901) (lf 6241394717) (lf 6241394717)) (lf 136902151184553) (lf 5839151127) (lf 13577312604388730732592)) (node (node (lf 29139809902627) (lf 105565196386356) (lf 29139809902627) (lf 29139809902627)) (lf 4362592287) (lf 1135030266232520860) (lf 141304358969569))) (node (node (node (lf 1237127) (lf 3408183) (lf 1237127) (lf 1237127)) (lf 4094042157) (lf 927851487757353094) (lf 7047258185)) (node (node (lf 1677910035) (lf 3482023) (lf 1677910035) (lf 1677910035)) (lf 417811) (lf 6375989319) (lf 110016382146554406048989228)) (node (node (lf 2214846491) (lf 16107233392) (lf 2214846491) (lf 2214846491)) (lf 105015911211163) (lf 8120885321) (lf 9445818464107210014896)) (node (node (lf 125905692598437) (lf 136351925076026) (lf 125905692598437) (lf 125905692598437)) (lf 1581121) (lf 140202833862815) (lf 9482770506747171569856))) (node (node (node (lf 1417373) (lf 3440961) (lf 1417373) (lf 1417373)) (lf 3288719403) (lf 1044945627757707400) (lf 66527500509225)) (node (node (lf 101715094462613) (lf 3375485) (lf 101715094462613) (lf 101715094462613)) (lf 3825623079) (lf 114912858317001) (lf 139104127590573)) (node (node (lf 14966841503) (lf 15301640209) (lf 14966841503) (lf 14966841503)) (lf 68723839311925) (lf 12765561280206010400794) (lf 17249018041)) (node (node (lf 783718705347707014) (lf 128656283091016) (lf 783718705347707014) (lf 783718705347707014)) (lf 141300197728441) (lf 123710025113761) (lf 3178761))) (node (node (node (lf 139273) (lf 3342673) (lf 139273) (lf 139273)) (lf 12819226791) (lf 129206509461699) (lf 1925227)) (node (node (lf 10404224882845128286226) (lf 12885991488) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 8120639529) (lf 680003) (lf 132507192090799)) (node (node (lf 8265006124671624773776) (lf 138548666662936) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115557138589) (lf 68725718605901) (lf 139104060407996)) (node (node (lf 128105521160329) (lf 136354072559706) (lf 128105521160329) (lf 128105521160329)) (lf 5570617411) (lf 811075) (lf 3227927)))) (node (node (node (node (lf 172037) (lf 3244331) (lf 172037) (lf 172037)) (node (lf 129205167055019) (lf 17047617648) (lf 129205167055019) (lf 129205167055019)) (lf 1026932878649892996) (lf 129757741613220)) (node (node (lf 1946329107) (lf 3457383) (lf 1946329107) (lf 1946329107)) (lf 132504104607913) (lf 15906513101) (lf 68726792478821)) (node (node (lf 10805813403) (lf 11275395112) (lf 10805813403) (lf 10805813403)) (lf 1116998273120764072) (lf 47834326425623) (lf 141303419363561)) (node (node (lf 55528357437477) (lf 128654940913716) (lf 55528357437477) (lf 55528357437477)) (lf 106115691405487) (lf 53332690034775) (lf 141304224751857))) (node (node (node (lf 40134926082057) (lf 3522871) (lf 40134926082057) (lf 40134926082057)) (lf 11879686315) (lf 1646665) (lf 7584161833)) (node (node (lf 5838725143) (lf 3473779) (lf 5838725143) (lf 5838725143)) (lf 33538661834789) (lf 16040730831) (lf 132507057873069)) (node (node (lf 4228112411) (lf 2080775) (lf 4228112411) (lf 4228112411)) (lf 103366643761306) (lf 991329) (lf 9445818463007429755056)) (node (node (lf 8412490009117514285188) (lf 117660629778496) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 11806208975238511067168) (lf 140202699612367) (lf 3195139))) (node (node (node (lf 385055) (lf 3342661) (lf 385055) (lf 385055)) (lf 4228243499) (lf 58829979623499) (lf 136904835899593)) (node (node (lf 101715631349897) (lf 3473789) (lf 101715631349897) (lf 101715631349897)) (lf 1396149973103820822) (lf 132505178595529) (lf 9298240007368015970476)) (node (node (lf 35736342749209) (lf 2080913) (lf 35736342749209) (lf 35736342749209)) (lf 68723570810909) (lf 122610245001371) (lf 2072701)) (node (node (lf 1384489) (lf 17047289928) (lf 1384489) (lf 1384489)) (lf 141300197630113) (lf 141302345375905) (lf 3195149))) (node (node (node (lf 1187977) (lf 3490135) (lf 1187977) (lf 1187977)) (lf 1450033) (lf 1053955576194228418) (lf 13355938164705535475786)) (node (node (lf 102814874558611) (lf 15033475168) (lf 102814874558611) (lf 102814874558611)) (lf 66524816023605) (lf 6107586627) (lf 140203773485231)) (node (node (lf 3422855203) (lf 105564391079976) (lf 3422855203) (lf 3422855203)) (lf 139100905971885) (lf 68725987057693) (lf 17249067199)) (node (node (lf 8560118005452542083208) (lf 128657893703776) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 111063963566275) (lf 1876069) (lf 3178785))))) (node (node (node (node (node (lf 1335429) (lf 3195173) (lf 1335429) (lf 1335429)) (node (lf 58827831894059) (lf 128658162139236) (lf 58827831894059) (lf 58827831894059)) (lf 6778593349) (lf 13134550210374361710628)) (node (node (lf 1812111379) (lf 3277151) (lf 1812111379) (lf 1812111379)) (lf 91880723694654925561987088) (lf 5436448837) (lf 130307900137643)) (node (node (lf 120409073901723) (lf 16107044869) (lf 120409073901723) (lf 120409073901723)) (lf 106115288703145) (lf 6241804309) (lf 1144045712696787118)) (node (node (lf 87650737709102135901454371) (lf 125355600674856) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 9298023808194401632412) (lf 123709890977949) (lf 17114587327))) (node (node (node (lf 1351813) (lf 3375413) (lf 1351813) (lf 1351813)) (lf 1053944578930204834) (lf 5302181955) (lf 1612349146718289958)) (node (node (lf 99516071190675) (lf 3342701) (lf 99516071190675) (lf 99516071190675)) (lf 8855301943827363070096) (lf 1695823) (lf 68727060930661)) (node (node (lf 12684894365) (lf 14362001415) (lf 12684894365) (lf 12684894365)) (lf 34638710399003) (lf 794711) (lf 132507057856689)) (node (node (lf 95119098552483) (lf 105565599039546) (lf 95119098552483) (lf 95119098552483)) (lf 140200551866543) (lf 123710025195727) (lf 141304224555201))) (node (node (node (lf 7379454313395251101828) (lf 3277117) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12685025453) (lf 128107132035271) (lf 62129454227529)) (node (node (lf 963853893275631750) (lf 3408249) (lf 963853893275631750) (lf 963853893275631750)) (lf 11363464594523139899412) (lf 16040714439) (lf 139104127639725)) (node (node (lf 12819112095) (lf 12482723857) (lf 12819112095) (lf 12819112095)) (lf 33539064504365) (lf 8120967241) (lf 2089209)) (node (node (lf 2751782947) (lf 131954281152576) (lf 2751782947) (lf 2751782947)) (lf 106115691389105) (lf 9371954918370892693662) (lf 3350935))) (node (node (node (lf 1302663) (lf 3162443) (lf 1302663) (lf 1302663)) (lf 11879702699) (lf 113813212455107) (lf 132506789159081)) (node (node (lf 828750302635278472) (lf 1187973) (lf 828750302635278472) (lf 828750302635278472)) (lf 3825639465) (lf 132506252353737) (lf 7584211023)) (node (node (lf 123705863954585) (lf 109961363914776) (lf 123705863954585) (lf 123705863954585)) (lf 139101174472891) (lf 120960977551514) (lf 1711436585126035516)) (node (node (lf 97318121824421) (lf 131955757547606) (lf 97318121824421) (lf 97318121824421)) (lf 9445602264933327044768) (lf 1153045214564843680) (lf 3162383)))) (node (node (node (node (lf 1597575) (lf 3375401) (lf 1597575) (lf 1597575)) (node (lf 102816082665643) (lf 17047519332) (lf 102816082665643) (lf 102816082665643)) (lf 125907571876035) (lf 130307766132901)) (node (node (lf 3422773267) (lf 3391845) (lf 3422773267) (lf 3422773267)) (lf 132503030849709) (lf 7315628109) (lf 129758144315562)) (node (node (lf 1286173) (lf 16912449541) (lf 1286173) (lf 1286173)) (lf 136901614280873) (lf 565269) (lf 13577312605488510992432)) (node (node (lf 93469629776035) (lf 138549740404776) (lf 93469629776035) (lf 93469629776035)) (lf 4362592315) (lf 139103322218653) (lf 141304359002353))) (node (node (node (lf 319495) (lf 3506485) (lf 319495) (lf 319495)) (lf 3020251173) (lf 113812943986883) (lf 1908841)) (node (node (lf 810733704834072708) (lf 3408241) (lf 810733704834072708) (lf 810733704834072708)) (lf 3557187603) (lf 7449747535) (lf 68727060930605)) (node (node (lf 14832607389) (lf 15301927012) (lf 14832607389) (lf 14832607389)) (lf 11584825526706189451290) (lf 6510272585) (lf 141303419314353)) (node (node (lf 125905692565667) (lf 125356808634426) (lf 125905692565667) (lf 125905692565667)) (lf 1144019871287689374) (lf 140202833862871) (lf 141303419248833))) (node (node (node (lf 9887797121271134814212) (lf 3350935) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 15906349229) (lf 1044949476249747652) (lf 57731139051561)) (node (node (lf 1677910037) (lf 3539321) (lf 1677910037) (lf 1677910037)) (lf 101167217803412) (lf 62127843434569) (lf 139104396091597)) (node (node (lf 14966579355) (lf 14362484822) (lf 14966579355) (lf 14966579355)) (lf 68723570860061) (lf 51133398278171) (lf 2039929)) (node (node (lf 319523) (lf 117661166649416) (lf 319523) (lf 319523)) (lf 141300197744817) (lf 141302345490653) (lf 3514795))) (node (node (node (lf 1695903) (lf 3178833) (lf 1695903) (lf 1695903)) (lf 11745452199) (lf 129206375243971) (lf 1080992018976014504)) (node (node (lf 50031738724379) (lf 12482723845) (lf 50031738724379) (lf 50031738724379)) (lf 4362543129) (lf 8855446076609772716176) (lf 13503521126143666798638)) (node (node (lf 123708011454621) (lf 128653061865496) (lf 123708011454621) (lf 123708011454621)) (lf 139100906021037) (lf 68725987057755) (lf 140754468831452)) (node (node (lf 128104984289445) (lf 123159932829786) (lf 128104984289445) (lf 128104984289445)) (lf 5033730115) (lf 6778806339) (lf 3293455)))) (node (node (node (node (lf 873787397950718084) (lf 3522857) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 129205167038635) (lf 17047568490) (lf 129205167038635) (lf 129205167038635)) (lf 8412634141899923931268) (lf 129757943210148)) (node (node (lf 10403111059) (lf 3359079) (lf 10403111059) (lf 10403111059)) (lf 106114751766697) (lf 15906480331) (lf 68727060930667)) (node (node (lf 4093878293) (lf 1105937) (lf 4093878293) (lf 4093878293)) (lf 136902151184537) (lf 6376054855) (lf 132507192107241)) (node (node (lf 55528088969251) (lf 109963242962996) (lf 55528088969251) (lf 55528088969251)) (lf 4228341807) (lf 1135028616763637916) (lf 141304358904033))) (node (node (node (lf 1368199) (lf 3424567) (lf 1368199) (lf 1368199)) (lf 4094009381) (lf 963880284776317062) (lf 7047258153)) (node (node (lf 2080579607) (lf 3359091) (lf 2080579607) (lf 2080579607)) (lf 3959840803) (lf 7449731143) (lf 132507057873125)) (node (node (lf 2214846487) (lf 16643981319) (lf 2214846487) (lf 2214846487)) (lf 104466222637226) (lf 5839069209) (lf 8892402629997261095088)) (node (node (lf 125906229469349) (lf 138550948364346) (lf 125906229469349) (lf 125906229469349)) (lf 96716463925156082222497824) (lf 122610245099727) (lf 9482770504547611443392))) (node (node (node (lf 1679517) (lf 3522881) (lf 1679517) (lf 1679517)) (lf 3288719399) (lf 1044949476249747592) (lf 136905372803301)) (node (node (lf 101715631349911) (lf 3391869) (lf 101715631349911) (lf 101715631349911)) (lf 4228325415) (lf 123709085573325) (lf 9298240007368016167116)) (node (node (lf 8191210140627843104918) (lf 16643981329) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723839311917) (lf 122610379350219) (lf 16712016057)) (node (node (lf 92370185240710) (lf 131954818023496) (lf 92370185240710) (lf 92370185240710)) (lf 106115557105825) (lf 141302345490593) (lf 3211529))) (node (node (node (lf 270353) (lf 3391829) (lf 270353) (lf 270353)) (lf 16040452263) (lf 129207314800843) (lf 61030211084363)) (node (node (lf 10404368998033204142098) (lf 13422862408) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8120639513) (lf 679955) (lf 140203907735759)) (node (node (lf 1335331) (lf 17046896664) (lf 1335331) (lf 1335331)) (lf 139101174472885) (lf 68725718605853) (lf 1153060608667254972)) (node (node (lf 6789194545579406164104) (lf 138553095848026) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13356277955) (lf 811043) (lf 3162395)))) (node (node (node (node (lf 303109) (lf 3260715) (lf 303109) (lf 303109)) (node (lf 129205167022243) (lf 138555109113976) (lf 129205167022243) (lf 129205167022243)) (lf 1630279) (lf 7449944163)) (node (node (lf 3556941843) (lf 3359083) (lf 3556941843) (lf 3556941843)) (lf 7084346957107568115856) (lf 14832738501) (lf 59930565189709)) (node (node (lf 10537361557) (lf 12080701492) (lf 10537361557) (lf 10537361557)) (lf 1116998273120764056) (lf 12617996332616565440534) (lf 132507192074449)) (node (node (lf 55528894308389) (lf 131953475846196) (lf 55528894308389) (lf 55528894308389)) (lf 106115691405471) (lf 52232909938767) (lf 141304224751841))) (node (node (node (lf 79791760533807327459983364) (lf 3359035) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11611234469) (lf 5436416071) (lf 8121032777)) (node (node (lf 84023517438318590189256710) (lf 3506547) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 33538930286629) (lf 13893198023) (lf 139104127639781)) (node (node (lf 6375596059) (lf 2080903) (lf 6375596059) (lf 6375596059)) (lf 104466155389082) (lf 794649) (lf 811091)) (node (node (lf 8412526037914533249156) (lf 119859653066816) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 11806208974138999439392) (lf 140202699612319) (lf 3219847))) (node (node (node (lf 647215) (lf 3162439) (lf 647215) (lf 647215)) (lf 7449468971) (lf 58829979639883) (lf 136904835899561)) (node (node (lf 6789122479188201341064) (lf 3539325) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1396146674166186006) (lf 132506252353743) (lf 9298226494919463764140)) (node (node (lf 35736342732825) (lf 92369177608216) (lf 35736342732825) (lf 35736342732825)) (lf 95507501207548606221221916) (lf 122060556427466) (lf 208915598770268)) (node (node (lf 26940786663461) (lf 119861129461846) (lf 26940786663461) (lf 26940786663461)) (lf 7121298999747529801888) (lf 1153045214564942032) (lf 3244301))) (node (node (node (lf 1319057) (lf 3359067) (lf 1319057) (lf 1319057)) (lf 62125695688745) (lf 1053962173398221003) (lf 13355938164705535475754)) (node (node (lf 120407060603027) (lf 15301640197) (lf 120407060603027) (lf 120407060603027)) (lf 31339638497305) (lf 6107586579) (lf 1144046262788374734)) (node (node (lf 6644080675) (lf 109962437656616) (lf 6644080675) (lf 6644080675)) (lf 139100905971869) (lf 8389369933) (lf 141304358887615)) (node (node (lf 8560118009301034123400) (lf 131956428636256) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1613893) (lf 59930162520101) (lf 3211553))))))
set_option maxRecDepth 524288 in
private def p2466004 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x224c45e4ab9833e2ae40314b8f927201ca5c6c7470e9627a23f3c8d10fcd2ae655c82c097170fe423e4b0b8c4a2c2c3014b898b0a28925c3c2e3059d2e1615582c0970720e416d4b818a4e254a5bfc69d0ebd28f614287149123180c51e889096fb18c43014879919621e25bdc8cb11212de65bb894e907b216441e4b318bd61a9c59847c991321a9c3e44b778e9625725bac2f10ea12dce40a8b7195961d42459c8b511652dbe3a9877096db1a545b44b6b8cb21cf25b4c5ed0c092a0e16e8a8305b51fae3f5806096cf1b245a54b658d2e1d7a5b1c01302122d325b0c89f0cfd2d7e353860296bb0f941a0876296b70d2c3b14b578f061a2a3e4c7c911ae1d7a464ca350d4e232259ec5eb16792d5655188d4961b237c55e82c0958b2384456494b8e0a1a2a4a1c8c90ea1246637288e78be61892419c2a90581018e0cf8a9c80a72c34419405180a60144031895d0b5e16e42c9489b81420b1243ec1cb0c4d20ee0e587450c4e2b1445c4837919620da3e9c8cb11351f3e0cf82c115722a7a032c745116e1f4c413888d058a143c3034063929e2d5403e806300fe019407389410a5a253a032c063129e020c03f807d00ca246402888e70f9e14b44a080e1015e004c43e843b08ae20ea43ec94f010601f4032891900a6239c43e841b0a52252c21d845090fb197441dc52912951f3e188852d1281147e0e5828503c9018e4a78b550b362d5c031891901922514059894f09e2020c03f807d00c6246402988e701960aa4009809301d20b8c18c894316b220ec3e7887d0a3e14a420f894b08ae197420d845096b3072c16f4b5780fe01f4031891916ae2d644ac80c9062203a25acc52b129d2d5e03189190126032a5aac52b12b12d4e142870e96a32a1c3024b4f8b0a1dca5a6c47d0ad12d2e3c7877090af1e3c3b747d18fa2215a5a4c2b105b928ee51d8890968f10943144405880a180a5a2c0b916870e3c16e4b418d261dd259fc69d0ec12cf60e5862896771d841a082ca967317b434a86450c051ef646987bc8fbb1f740304b37846e08cc1df4b3586860eea599c2fd05560d0c16047db8fb6013a464ca3d1191192e3258b31880e180a52ec38d066d1eee3dd8a5c965f0d543b14b2d81420b0a595c2050412154c2a880ef01e6118422e8a5890cf2344433438587f2124c20d4383870a01541c14aef89ca2bba55dc37b15752c9e5938b298b1a1b4c3b74b27959e1dbc3b8858f15752c96251805b0b1e1b7a591c49f08292c8624f841a963b2c6436986d516392c7e58c86d10d9e2c76535805b16370dec3b94b198ede1dc41bc8a6a962f18d431b897e94d7162c5354b15862605c40734afd86ee0b32418c83115fa1d42589c73d04da1cca588c1d303f92c3e125805a961b23844464b0b95462232426c7ed11522132584c1b7160f196c30b4b058da20df43b84b03884a1892580c6b70c2d2bfe1838ada95830c1c5604afd8fa2233a3f8c36105951f1e03087c70fe12bee1a5832c95f30db43ba4af782120cfa57ac3670ee52bce365805a902f1f4440b48139196204a578caed0ec52ac6010801f15612bbe365873c95c71b3c5714aed947620aa575c5eb0c492ba62f5862895cf223c4084ae584ea01ca414c8d91051223e46c888e95c71b4402d4ae194a2203a428c83311c221423e5c7cb11911fde46887f695bf05541d84add86ee1dca56dc29d07cd2b661b6833895af1bdc26f873895ab06dc330861695a7233444e8626902b0d143b147cd8f9a2052568c745104e238445b4acf8daa016a566c7631597231c564c8d911ad2b1e1d08a46958b1f2444c4ac389ce179a560c29d07d12afe23c8568957b1f444184abb86f2016a43dc7cf10f521de46c88769573224c4164ab79546231255ac8c9119622c2559c56f0ec52ac62f58606907f1f4c41f4aaf8d7e1dc2431c8c310c52ab63d1876e95571e6c2d785e6950b2a144144aa98f260ddc3b84aa7885617cc3758624903f1fec454881e954b0aac1a582c09547238444b4aa1893e016a54fc4070c0d2a762f58604953713cc3a24a89892a2a2254cc25504152a5e30d861709421b3402d4a95843e1a42549c5ed0d2a19fa548c5ed0d3a19f244fc8d511c2227a547c4970486016a546c4970acd2a2e2af8a89892e1dba543c88f150b23644634a83817a02ec54048399072227645a889c9503073c0e88a419482000a53fc3350ad129f60c8861c94f704242b148938f9a224a53cc0b905b929de0e582da94eb128c3454a738ef21dc2538c74714df1d2c5124a6d8f9220a41614a578006068452b4a6b8b12016a534c3a7067d299e1b886c494cb1a34348824f092e016a531c275031d29860c8818e8fd31bf434647dd8fd21efe02787bf0fb9297e372862694bb1ee40014a5b88f21a3a52cc00314af013c3dc88d10fb5295616d8a53918a29464708832949f19143024a4d84860cda362c6c70d8a016a525c477149316f42af4a4786c20ce2522c6a714870d543b04a4180c21ef446987e8947f1fa40304a3d8ebe28ee3e588da94730fe43454a378c721d4251ac6450ea128ce0d482ce946306dc30d4a2d945628b417a82f1036e25f2517ca2f13c2151c4e74a2f8a6214d44e84a2d85c60b2c515c2eb05e22652514ca29141618c450c4a298c6618e45044a25944a289e29e852b13c128964f485271401) (ReplayFast.packedGroup 6 0x217260ac76f0ee60dec3624c138f8221a25edc5eb11012f4e5e9830505fa25e25e9c97d060226525d0c2f505d625e2474c34311d12cf615882da964f12ec262845695730e3c1a283b892bf087c579493f85ee0bd44af493b941e19344c8493984e609dc0c7493597de1a2a499c07109821a444718220925f131421d4921924224b650b869d141d24a650b8a1d124b1b9433e4923829e042a490ca171236283a48fc5eb0d3a180a48ec8a90102246e2f6860292032404508869d1411245e5078b3d1321244603685c6921b01ac03385c691ef1c74391868a8a6314c447b490982a6032a03ec6490ca6282a022c07d0089241617682ef12bd240634b86a7140d14c629889e10a7225aa47ec2a10492152611e868c8a6314c42a4896891f722ec29888c091ef28044f4853312e523d602b810a91e317ac0e5851d910218a428e82de91c3062c47048ed8ca61d42475c19f154923a615582f9033e0b02472c47907f9238e34582430d21238611f81ba91b30ac41c782ed03960b6c428c8510771234e0ce8a9c91a30aa460a48cb8c6e2ae2461c7a7164d005e4848016918323ec46c48bf91ea234a45ec91111a122ee47e88ca9173243446148b7922a2302454c905117d222e47b88bc911323b445d484f91d222e2040c901116d01d647588a880e723c4445403391ca2222011c0230065006600c884e804f009c5e9404784ce0202022c023008d010e01180428057008c022401b80ea00ac00d400f801e01ca006c00d00e5002e0058072802f24d400b48d99252005a469c923002d234649d8016919724b400b48c39272005a460c93f002d22fe4998016917b249400b48bb923e005a45cc91b002d22de49780169153247400b488b9242005a444c917002d01a6034801680cf019c00b40398072005a01bc037002d00ce0198016909f238c00b406b80d6005a01ac035002d013e427804e8007213c001480d909e2032030c88900c11f0e44487c290d722244354865911221923f0c8a90fc11f1645487c48f83230c3e04809918620223fac8c30fe91f6646187d89037234c40d480791a6201a40cc8d110311fbe46587ee9103236445c487f91b22202420c8d910811fb647087ec830f23840c3485991c221fa422c8591089221644588848e8b23043a24803917e1d123f7c8bb0e891fb645b87448fcb22f43a241879006061a030c7ef00c11f863f68060809f1f9402747df8fbe013a3e2c7e1009d000e3e280028f871f0c00147c18f82000a3e7c5ed1535193e32787ce961717ac5854a81805e2a02598c63b16612c7e3d28b1e8f73007c3dc44d38bd62e82144c31917ad02fe18c8bca80c718dc031402d805a02fa0b0c079051101de03b8160850f01e414341a3803e068a0d2c01f034910b6018842c88170084205403f80f6134a00dc01b007d2f4e11f8bd2976b1e845ed4b2386161fc2040c08118252c861838bb4805300a459144ef80522c8221dc039087510de01c8436887300e421c4435807210d220cc0290831011e019804689db020c27744e9810613a2275c08309d902b604184ea804b009405640af804a02ba150c08105410a7e040829e854b020415242a781020a9a0b9c07f02e5010e0198042808b00cc0224a99845a2a62062c0350189032601a80c8818f00d406341d9806e07620eac03703a9032e01a80ca882b00a420a40b1804a02c2151c0810545070e01381c282eb01fc0ba41d7806e075a0edc03703b5106e014841a882f00a420b441d805210720e0c027038106f601381bc837f009c0df41bb804e06ea5eac02517a92e2e2498b8a870b00a41c247b98bd617d42fb8003034a1ee44688804982b1d0415981a30c09304e11e82a298231b0430b4c0f825e166402c838a981b11dc2af4c0b89aa1142604c7ab0cca1d6a603c367169d30160b885e8980711dc3454c0182d60fa25ffc4c909761cea5fec735097a1cf245ac2e914f1229645a88a497f70104074482b919620aa5fcc8c7114323644504bf7823a0f8a5fac20f04f5235e46b88c697e7048c19c4bf189ca17925f7c6bb0d7a016a5f6c6c50ee12fae10b83368fcf1f9c0304be98486088a473c42511cd09961ae876284c7099413182da97cf046416147e3809e22243f14be5825a17825f1c6970ec12f8618a875a97bf1cd424e873a97632ec438647bd8f7a000a42dc8c310b52f7612c825705b52f6e1b3877097b305c45124bd78cd21d6a5eac095023e02ba5e9c18b03812f4602080de979f107c22b4bcd831a0cda5e5c04101cd2f262b7875e91af236446b8760978f08fc19b4bc58f3628925e1c1cf0bee189a5e0c4130c31213637386e900c221341cd4bbf88e2157a5dec21f066d2eee2078614958b047419c4897958a225a5dcc7af176f139c39d4bb5836e1fc25d9c70f17631d8456488ae975f104c30a4af3867e0cdc0908a648db31b3457946d78dae016436c485f91a2217a5d6c64916a52eae02b80550db50ebe2b1855f049e0484544805a875b0ebc03683ac975309cc1114ba7950a0b025d2c58d0b1e016a5d1c05700b20e02268c4d10dca18ec34b870c974318cc3a88ab70c512e7e16782cb025602b25cec9b1068a27125cdc2ed17330ac45cbc38f05b522e645c8744972b06ac30b4b8383962e0c3124ae5806e2b925c9c2930df21cea5c8c24707012a6e2038a9b0c06)) (q (ReplayFast.packedGroup 6 0xb6c67788d903c21c3c0f283bf016602ec05e838d072626e40c881950dc61b9c01d815915e6185c608895f147e038412187bd00b60fac05288b69a631d244f68d131592288c18b8a43139920be3a489ed105e34be29489dc90f714dc4bb482f8e9227b441789cd062e344a417c74913da346468a8a0f09e2103c51183ff05521d5c3aa82e306aa20bc697819110f60b02697c6170d6e285c2f9892f8fde236c3b0487b9056236c2868764905f0b8c4f6852d12ee13c4161882f10f61444293856b140a139c2f485df01ba24bc22b4d2d87ee10ea68ac2e30e9227b468c83ff1a2a205a68ecd1d12ed34ae27385e89a4727e427c87ee9963220441a48178bd617f4154895b127a26440e5819f0c6e31e444688951546294440b89170c4e0b7c0f184250856098c05e80b91961346615482bb0eae1d541718d191446348418c8317132227340e58d2306aa0b0441688270f9a227452882db071a0e3c4dc8d2b141e17ac46586370d261a9c0f08627143a09f437187349a57186c61981af11c20cdc19f8d2782420e2a68cc2a90e9227b43ab875505c634a44c881cb1a46349c4dc8d190d2634ac6968a0f1196018c1a1888d139a294418b82df017225da696c95d122a2abc63286c9142e27e450e85f309e6220431e86e51132189a695c69303960aa44ae891506820b044658827141e294404182db06f6306a68cc9911a46072c15487710c2a0d0450782c10c6e20b43e6889d1a31349e3a489ed0eaa257448a8d270ee21dbc1b78ba50a4e2812693cd2913220aa4171895d122a1a4c693834106e2232c0418a0e9a4f34a43ab874913da1d541718d270ee534a63a48d159a2a27b2693c6930576257448a89910396348c6938a0f0c6e018c44688951546205c68cc9170a52078c20f8d189a4f186c04188e102460cf2691c191033e348a692c2dd14db29b441a4d238c36283a690c9771a3f1d2468ec52d13d9346e19c833f04820e2a68cc03b08aa277268bc33904820cfa68ac3191a2714b44bb4d11855218c42f580631196072c44683551546294431382df05b605044264d0f868a305a55ac70d156a1d4212dc25b0302082a686c339067a09c45f44d0b836e185a684c2850ca61c4a683c88f115d34161ac815f077d31ae3b0875f06b20d5c2448c6a9a072dec41586051a031d041604cff829205ca659ccb30c0533f60db86c30d820b2c167812b00b5254e4a9800d001622ea52bc19914ad33ee1ad86b30ec133e62f882ad110133de21f870c99eb225c3874cf386121fc2678c14b0189050e0a18a3e99df285c52fc5f314bd33b63078611094933ae326875099d30034007803499cf05c40744ce58a862762418c3011061338e2a5853713d1338629c89ce99bf13942f44cdd85360f9266dc8c70ea1336614d873899af05c41f14cb58b4a32d266ac7a30ee5334e54282c299a305ec117820c999f19144c34ccd82fe0692665c52b130133262fa87ee998f14ac4f34cc591aa21642a84cc38a5624da660c84511bd32fe3e58750965b05c42f142fb85f62cb265ec44307ee105a5b6c64916d932ee2c7877296db067c5b64cb78a8225fa60acc150b1e32da659c8930fc901e603d80790e252b3e2a089d481071b4c567407f8a522762028ccb300fe020c02885e8997315044eb4cb7982a2fb41bc8ba4996b16141d74cb380fe020c2f34cb18fce32be3ea801a995b17cc4404cab8b0a16942f14c6b807e013c43a434985560d246354ca98d2a180a618c16907c915f61a18c308af70d342be87db0af61ab43af457d8afa0d3c3b1434d869a329e3578760994b08e43b041c78bee071c3134ca387f2124c20b4ca18a7a281262ecc5d1409327e61d8a0498e717e43e04085810a00b212cc25903c906160c28c72993b124c2b34c9b959220d264cc6170c3a197420a4aed95da2d6a64bc2ff1659325657682c28847108c3154c9390c210b2646cc8d0abd324640c820c991f284c2f68a0a991b053c2b34c8b8c82072c3a88a53167932161558c849913072c59e4c878d7e1dd2642c34917cd320e101868c99031acc4694c7f8cb2185a52ac641039629543a84945928a002c007800d111131f609480e898f704ec04580f698f317ac31b860698ef003403a4c75801a22e2639c67b041931c60ca8a5898df1fec07b4c6198c22812636c7e310420832635c0a3058d31a604f80f698cf22743f24c658ee61dc436a8a6a98c72abc35f865d0ede185c1258a6a98c314f462e8a2098bf13c44f64c5d8a4e316e3a489ec98b31fb4446860498af03ac2b1481f81ee207c1064c558bda2792629c2150d19314627887ee989f0aac1a48c4d81460b0a625c14907c93126007800b006d311e01e81e4988b19fc242868298871b0c30e4831833e19344188b84875f1dcc1d7876e983330542c4858b183131062608b8a987f17d42fb8a40987b19043a84c3b8a7a28821a3c30105560d1a284c2c50e7e14243034c3989ea13dc3dd44ff89fe1f0261bc5f9186b13f44404c338c36185412681ba98630a141dc4347868e30be0cd82c0985b13fc27e80f1148130ae00e801f058930a6501852713d5309e502852713d93096421888316560caa611c6bf0ede1dc430a849f025e164a610c5270a52274260fc3170eb530760798a5898370e3c4e64c198d8a2aec3b84c17850a236242ec40b0006) (ReplayFast.packedGroup 6 0x31260288c4891e318dc4784d118d4e344269ec63d1a792da63188d7e8e031a845b446ff80a2047c02d45958dfe01c438045918b22015c2ca4da98d4e2eca469c01f11a52b4e3208ad2954300c4550446788ce36ba69ac3011a6934ce2f68da8985f0be46174933899224ca640c637190108c631d8d32828701ec0a1403b8e8e00ea0c2c231030910d625f84349af7062c6bd4cf1812e33c245fc051001a002c00788be95cb01445724c49801a31226ffc1bb0c3937f60c883ff0c31324e3738c929bf70ac416f4b9f802206c45cf4df986aa20ce172883297030d045d34b779716157a4a7c8e1066d01465bb894f00a22e02653c34b194d37de05082e9058537d618682ce961b0d545864df386961d8211ac237046a07826f8cac9148537be0c581bc9bdb087c3464deb802202ba5a4c38f169137a63c98adc9bcf0aa416f45f18be205e43024ae18216158a0f1c2df15c2078a45ac2a9116934b65878d2d08ad1f5e3eb801a9bcb17ac3134de38386063a6f0c69d0bda2cfc30283411bbf06441654ceb860a33aa6eec6ab0fb5376e10081ff0312070221ac3fb0869376635c876e94fb1a4c53e4dd7822a0eea6eac35505520b0a6e9c35912bb16043b1405180a225725bcc2f105c1205e140881692b31abc141870e80a301443ca89590a562de26e8c1b105a1373e1a287609b9b00941684dcb83222a726e4c4790abd371e22d855e9b8b0bc451b4b4186da2d026e1c1090679370634e860491231a9c4484dbf8ae21d7a6dec57916c936ee08485669b7313442bc88af15922d92325ca870c9536de440883514f107565e681d49b6b03a40738093019536ce22b8d2d08b136c621d83fb0d1536be36084110d16131c1fe4dad853a1cd26d5c36d066d36a634a867c9b4f004c0124da5843e1a3a6cfc2cf059604ac6cf4da385960dae1b4836b00b5368616782cb0c2e186c09584a11b3f093c02d4a638d0a09345318af28fd308743f44d9d843a0cdc13c868c9b370cf42ae868e9b331d7c3b186ad069e1f6a6cbc339067e04bc120805a9b2b0c3c188804289ff128c097805a89fb13f427f4d939b22163c5d28ae306de1dc26c8c7730ede0dc45714d8f8d8a0dfc3b94d8d89ce177a202c6b10809362e27387af0bd1182e010801f0c15362602788a70d692ce62ff8d00928328d45438b38909f2504006800f0016213a6c3c2a905ca0b6a6c2cc891355205e14187dc800b001440b482f800a20ba674c00519d1020e002808298c700146314bed800a2fb265ac005196933f60028cfc91b3001446c43af800a0eba632c00518c930660028c189633001458c4c49800a31224afc00512bd01a60028068921b00144864935800a24d2033c00500cd00d6002803480d700140354037800a00da01cc00500711b6600286d8974b00145d24af3800a2bca5f7c00517dd2e7e0028b9e964b00145924ae3800a2b8a58ec0051639230e00288c29577001455d4b1f800a2c7a535c00514d52a3e0028a8e952f001454b405b800a016a532c00514c91b1600286c494cf00145334d1185ce34426c1c49308f5360612382a29aff1a9c54e4d7d8a4a1d326bdc23f044135e609283e49aef048c0864ba785d60aa4256cba70ea1050e25681429aeb04b46b9c2cd05a20c3c0de4d71825a0b326b7c53d117530560028c149adb1e443b74a5786aa1d9a469c4090806295a0cbca9d11a6065a60ac7a71829065e0cb8a5895db2bb4552471b8e3617926b5c16907cd17be1f183df0e5e1ec2200c4010bde181a6b4c55f1acf13243454d65850a0d545d94d639592214a6b0c56b0ebd35760b485e084c309846ae4d5f830605e41604d5d84ae0ee26adc2b51ab313dc4404d578ae21d8a617c351185d35561d383369aa714f445c4d51901206926a7c85315922cba6a6c279076129a610e8a689a9715ac2f14c7185520b941ca80bd05b931360cd8c7086a70d4c6264b3585ca0e3c59a4d458f56198c3ad4ca7992a1d8248ac3410ad61d8a423c35b194d12ce2bf875e800b001448a43c1859e0f04168435f896600261f78462800f1f14423835e800b002400380051a8a1d2c4604d498b7e157a6a3c1070ac535160048007000a1d1c29588b89a871d446a0c7ed11892b4e0e582f515a623b269fc361066d34f637285f3107534ee13682a09a7308743464d378a0a220244ac64d0602067c2f68605111a22543f68abd0a060b1269ac64d033e2d465a887509a67109448c4d318d4e005a693c4090806296268fc7ed11a934660a481749a2b1acc1ab876696d306845b44c638d861b0402d4c23839617d416f80bb0f811b7e02b80550dbd2c3e3318458954310a42158a40905f0df41bf805a902f1dc43b7837d06fe2a8201dc74913da1d5c3aa82e312ba24541548d1907fe00ec68f8977063226440e584f1102e283c29489dd082620bc50b85f311b21b2450e863d18ce33ba46cc7710ede185c0978b0e905f318c35f8aaf18461dbc30b824b1749204644c862883cb0e3c65882dc80771d244f68d131a2a283c3ab803b0d26185c0c88a2305520aec1718319062e264447089cd03960d54160882714a20b6c1c6838f13720cfc19b824b1a4d00ee68a8a0f14460aa43a489ed0eae0b8c4ae895b127a2454489882f143a34c4408883510a622644578d2106320c5c4c889cd039618f41aa828505be))) (q (q (ReplayFast.packedGroup 6 0x3c12787c5eb0be6281a786c5a70b6e309a785c0711e1307640c74f07852e19ca780ceef1dea16dc3a64ef59dea3c02782cda50b2a132a77ac6111de93c061c28f009e071dd43b783670f6d3c062af8eff8b6e3bf62d38a249df715e44fd4ef985960b4418680249ddf16f477c87471ddd35fe6bf85270a5a25aa6bfcd7f13c13be62af84691def39cc3ba4eef9dde18442de8ef580e23bd433081d9031e0cd42b14ef5802a1054249855e9de726644d08535132d3bc61548a549ddf16f43be866b0892177c7054eeb9dd62682776ca1b1396285450682fd12813bae4cf899d133628ac4a04ee98a6a2302773c10102560cf2772c1010e92158c2d285bb1dc7002c4a9853d18e93b8602d8471126938f61b58e3c9dbf09d41d8414b8296025c0654edd8d2a17b46594edb8f5e098255bc6331bca2adc3a84ed98a7a14ac50285a513d932ee1cb8399147d230e3d38cbb11853ae63d7817106123ae41f48ac1052a0a6c76b85e30bce2b0c272804500b604b40744ed78b6216b475d4eb9861205c43d78e9306e6139466f85e700a216c42d68ebb052a0f9c75c87389d77003475d4cdf8f5e337a704c5f31c113b5639c873304ce08f432d829e88a710342298ed389220ff2768c05b1d263a62767c34f0ec93b3615c87ec9d9706cc1694c1d81de3072764c34b1be63b1e660832c9d8b0d2c5f14ec3852207da760c5450a82259a75ec35507753ae675c8ebc9d7f02b42f44e8184d61ce266ac76f1d02335275ec155099209e475dc00b001e22da75cc4c902aa09e40064eb78e761ccc124829e9d6b20243ef4eb388f23932758c28517653abe09381729d5b003c005800d1181315e40a832d0ad6315a755c1ff03fa09141514ea9848a0a82753c04501cd3a960dc8d9f0c393a8e21985249c8316ac7204ea18dea0a4c39b4e9f82e2038a74ec26905412fce25187a117e60f940948a4d00b52fce251824917e6016a74dc31507c20f8c14b812900b53a6605582cc9d2f15c42aa4e958dae0942397c72f0e460942749c37506e6016a748c5630abe0404238805a9d1f0d5442a88db07762cbc0ac8d4a950720dc3f785f515053a361b78bea9d170bdc178896499ff17a467f85de9d130ddc165877115ba093425186da9d0f06ac30d4e8583520b2a741c7730ede3a06367882e91d323a42f58ad09cff1bdc0064e7d80861142089c38f022539ee10d800c9cbf17cc72f4e798e5a178a73bc33d029a043273ac36506c6016a739c37106de016a738c78f1b21364e3d18d929cdf084c19b4e6d85c60b3c5d044ff8c6619044c3405180a213fa6cac0511b29365e0288d969b3f01446cf4da380a2368a6c9c0511b2536460288d909b4301446d04c1580a23052002c051000920be028882e810701440414c6380a2318a5f6c05117d932d60288cb499fb014467e48d980a223621d7c051075d31960288c649833014460c4b1980a22c624afc05112bd24d60288934801b0144006400b80a2002a007c051001d1b6602886d8974b01445d24af380a22bca5f7c05117dd2c960288b2495c701445714b1d80a22c72461c05111852aee0288aba963f014458f4a6b80a229aa547c051151d2a5e0288a9680870144021402b80a200aa02dc05100b529960288a648d8b01443624a6780a2299a6bbc33d066e05346bb44f789ea13dc5404e6b8a82289c2a289cf12d201040b883131b6939a631981a1153a08ec1604e678bd618cc3014e658b9e1642731c2fd146d398615582fd1cbf350451b4dc18bda37020e0c24b03813976028882f0ee2396e12682d098eb01440078c74971f01442de85bf171d396602881b71a16186c2508d9e9caf14ac4f64e5595462944721874105bd044e17881129ca7178c2f3849b0159044e089875086d701441b54e519ac6373a0e6c0ab06120b3204ec86f10e221cc3f387bf039a02743e04e4f8af22dfa38dc0510d8a1a3238cc7190e3531de028800f18ed2d463228b509c9b1a3c3458273044101ce028800d0016003c0394e4b8f0a1a2a724c2710441391e02885890b1620bc5f64d8f80a2363c3b74e4580a21e8460c4e438396190c3144c09862a302223ac01508ea088a720c05108e2016c2c380fb0ac5384e0a58e128e53178c39485e09c7f05342b14e3d82020cf2700c6671c0138ee02081f69c7313cc4404e3786ae0a0c1dc4c918f86202a130c1710bcd044e46787d1118a2944463884115920d1415888151b9e0d3459e832d0656123c08986970fb609840c08c909c6b199c39e4e3380821142718c29b07d138be0a880989a5b34b402881f1008538b618c8bfa81eb01442ea816f17de1ce2047c08f01e913162628ae494c7014423c84710202042402d8a6300d138ae028866309ce35142ef8317062a010c714cb0f1c4f115c1fb84ee9617101c21286351615389615889929c47125423e4e2185ca2d0a70fc4f11c3b347c3af4e1b82a20eaa70cc5690abe048c0854e1780aa166270ac9b30d4e26ba709c0970215384631a863113ad33a6028800b19d12df62f58b7c93df15e42b889ee9c1f030405780e89c1b38342b4855f0246126c2cc4e0d897212442754e0b870a15a42af8123093e1662704cc67123129b65368a78917b0144006800f001622f2703c43b1c0b115422b84990835380e02082009c0301040ff4daf84ee31226bfc53f12d1) (ReplayFast.packedGroup 6 0x37c3ba833106de0dc464e805a8a8f01ac45c85350a8e3ab42d2895281bf089406f8611078a3e0c7bd862f1dfa195c32f865d008a3e2c6dd8cf507622c8c45b800f1b0a159c2d385b712122f543ab80e51afd33d66dd83a1149222fc00788bd18ee22a400b8f75050a1b9434b8cf49dfb089406f8611078a3e0c7bd8fa71b0a130477e8fad91723eae29588c09f4f36142d285b7001e3b8a6b7cd6f11713e0e038827104d62e2c6dd856700d20cc408084111f05130600584c11b753bf677e800e9e6716a42dc8a249b0b29ec72a855e878b3ccc6c283c50edd3b164da8a13143e286476289a09f47288448e87509b0b36147998f7b01be18441c683b300e22e2c7d186570ace03ac79083c11f4d36e650b8a2313ba28746dc8a0497070b9c5c14fa9933e264c4ce8f6712f13e9e4dc8a23134a3dfc7d2c2ab1d913e8e6c28f7b076601c45c58fa19e6e157a7cfc5a518c13e7678b8a209f37231c5648f8993723e245114f9993b214a44f44f9794423e564ee8f938a8e28127c8c9b905623d027c7ca250b4e3e362958eac9f17124c1fc84149f13285c50e8ec5134936163a587470f0e1df42af8b8b0972177c51249ff9b0a26024fec9ff13fa3dd44c24f879d260b42799cf3307593e165e987509f07094402d4f8193621a5c4d94f7f942e1a5c50e4f338f0e3cca7bec9bd137608c44e34f7b80de2e2c7974f7785560d0c1964f5d92ee15145104f338ac6157c0a68b8b1e2b01c41d54e5597160fe403544d19446134450e491d85d626923c0c30d059913a6224849909d1037e3c0838501be159c198877481bf3ccc1c28f2f044a0ffc317891d1ef6037c7bb8e55001e169c7b48f5c9cab0ffc3178f690831278629d89e081bf08943c08f331ef624741c28f2f1ea60ffc31786630cca106420e8045001e01642b3855f0b6e13240de87530e720a7c1e68b231e2a052c5ea80df1ca93dee48e83851e5e157c77f8eba9eef0e142af491d870a3cbc1ff862f1492003c00588bd083222a4040874b0d3a3ab448e888d154614ac63a86630cd2005c63b8f758396297a799c781070a089413c839d074e09c413585670abe0424198810100d21dd47994f3f94560b944e44f339ea60ffc3178f75081a016c12881911e663da479f4f338cc6199c7994f759eea3ddc3178f79942e28747ab89ed13ba223455182309eef16947ae4f758e721d4c3da85a51ee728847b2c52b1e6315044e74b199e623d5a3c0c781070a3cbc1d98385149223d62b3800f001623d420d47819eca1e041e28b189ee30f0c2f443c5878a1dd23c0c3850abe3d943c083ac9edf27b47b6c52b14413dae0908e128f031e043b74f6580da0e142b38f550abe0ffc3178f650f0e3cdc7b4c6691e753c8604a8f209ecf0ac42788d3c9ecb01b47aa826b04f23d4c39c87810cc63cda789cf1314413d8e4ee852913d932a65068a151952286a7b0c9010ec13d7e51d8dce9ebb277429d8a049eb714f45014f598a5627aa7abc92114453d5620c841d002623d27a9c449093210727a8c4990e713d3e02b8059070d3d3622183f708313d1e4ec89e90a6e25ca78dc53513d529864808f471419089611280151e3629843088de31e96003408381550ac22e2c238821f082a1a3432c87049e9709d47a4c219031d378e1d383a90019298678d8225002a0ffc317841b070a106402c8da50abe05540068ae504320e9c53086690cc63cec57c8de29e8f285434a8a1a94c3055400683a7073a08645728a609e8b27a429689729e873a2c3a84f3f9e7e2882530cda5144229843338f3f941e285c4e68a1d05e22502530cda514c23cca789ca23141e3c4c6754f3b9322288c50b8a1d1242072c4468aa314bd33ae4c88ceb13993c6e1128f3b0c223c6c5c58f3d001a055479e8e3f00193cf613c82710d193c6e78d8f3f02aa3cf27a0c99114422694180899114aa288279fc56101f63cf60068ae504e2063a79dc01508360e1402b8f1a9e7326445118a0f1372285c4e68a1d050a1b941a28da89e6f3b645104f358f5e1ce2799cf0f0c5e283c3038893119a26444e68ceb14413cc644988cd0ea2288278dcf1b1e5f05540a685609e37004478d4f21823e042a517ca2f1e3b27644f4852f14012d1e4f68b4713b92bee1558afa9ddf26644ce8231132d0896777807100de005478e86111e4211a423b84c1082a19841124f2d9e5a3cc4295898113d6279479789bc9e6326344e48a13143e3cbe14286e50d2e2eca796ccc714313cae07280e7024a02ba794c5f30c4d08960ec822495c313c44f342258022063c112805515c13c9e50f8a1b142a263c792c6e51e4717cc5694f219dde01c40378a4907653c7e4d489ab0a6e258a78eceef00de0e1400880150836015c78dc10b0acd3c662de85649cab27744c88a171446283c4f68977084a247c0e580b905e639544464f1797421d4278ac3cb078e1ce269aca211322285c5118a0f134a1a7469a4f13950e248277ac7970bbd3bbe77780151dea198c32b84189deb3bfc77a4f05853e1ed439c4f018cbe3c22742c30f1d09341e18782ca89a328144ee8a171242341c2684d1192b624f44c88a0f1a222692777cf0100e20054777865d0c22197c20a84931e0921ee43d89ec9e23276c4f5853712e921ee43d89dc9e0b159c19a8f089ddf3bbc00a841b070a106424c84431e1a)) (q (ReplayFast.packedGroup 6 0x282c50985ed11e93f8e1d3800f1fc31e14265490192023f7e1d385bd001d3f56175899a94ff1ed453f83b09e83085c34749fd93fa02c406f85851ea600141fb83f91d7a327a4fec0df093e1074058800507f20fdc7a98ebd0cce0ffc3178f411c1615a419a8a5b13f93ede39782511d021c847c1c4cb001d27f67898edb13fa1d327a0c0b1000a0fe41fb8f531d7a037c24f841d08960ffc0aa89011e7a28e4379800e9d7b0e9c1d4800f0b7a1bdc2654b5f941e28745af8a229c7f196c33384169953055471f4c5598aa278a644c9a505523d0253fc07109d23a024feccf10a490eb650989d9143227a450f8b6516aa08c2112c2170de21a32002c0df0162127c31784ef0052184422184490cc219641d680050b0e016c11283cb9e7a085c346868f08ee1c12112c5850ad6089451083cb1e4d08962c2836b1b463f541688fcd0f6608941914005800a27f479e884f191211dc53f868e99133cf43a6852502a233a24feca211e2e233444e853d13f90f2e78b88c715923dfc3af4005893e3f146d18599000a0f2c3db493394d60dbc63243ad81be13bc01486590cc2112430880b1093e18bc3a583ad144a161c7c1805a875b127c2b58a250b5216141d0838d075a1df42f381591e4e14c45d08f17118e233c56487d11fa23af43c4c9c516ca271a298ca13131a28644e489a10d2e1b946b243ad87420dac6d182d106461df4112c0db0bcd02c606f849f044a18440588f3d075a326429843ad802a0eb44998155001d14c606f85310162089479e80290cb21e24427c5570d16132438247898052110c1d981511af914c605880df0f121d1c29847898aae1e2434545318162089430880df093e15ac317874b075a14c42c28029089611243308f3d071a32a44278151028e0e9418e80e71f6e322c64488db1f8e3b8e4da8b5b1341213e79e83ab04c2392c23b8ead0a5a213a654cca907563a4c7e682ca9953051c3be85e68a63037c05883ad0e9602c4112861101be127c014844b0cc232a479e849f0a620e945c38599024615a423b8ee29c3714f44a94531863a0eac70d814701ce14c27cdc2f514a932a63be8fc51c8e16621d6c01308f232a2058c225075a103c7cd80b11fbb1d247b14fdb8f422c7264bc991134a325c4bb40b19f3608941d6840f01623dca7ecc5a70b9e1734740800e9faf276429d8a00816302c42d28f9b18c13e762c3805a9f371e1c0584f819fa63e043af43ad8162055406f82250c22127c0148c990cc219643c38f9b14d60eb41d98b1d15760f3c13882509f3718bc7ea8f9b1f393f563a68f7b8b4a3f142cc4f7180d23dc2058c0df1ef602c27e9cb5b1fa3267c5b2899c9f97276c29489ea9f8b04b47e24f6980de3da2777ceef133d3ebe50a89db13d608c450d4f918e9628ba058c2250c22037c24f862f0052326422184490cc219640588f910b0a162c7d78a249f23127c1c683ad1f9604b42cc8fcd1f223f3e74982ca9f9b0f241e585e69f970eb41c683c11f213f260c780689f8f151429589689f8b04bc16840b1893e32643a58b8901612e1e3c98b1c8163127c64c874b144a161c0588b8684c31e6c13040b19c7e3c842b48b8b00e20eac3cd85e702e20f241e182cb01613f0e4f5852b143d2e1e24f874b144a161c02d856b170d3f064f5852d12e93efe2a289709f7b0ac469e4b879c7e0e347938b8707561e6c2f383c902e20f0c1698f451cda3c5c4628a510a5627fa5c3c38d04e209ac1d1825106820e0c5c387631b37322446d43c58992003a112c22501be366c2ab83c502aa13bc00a8933001d3eee120868e932b0d2c1a289949f7317ac4484fb797a624144e44fb594aa25ea645c9b7143e322c4c74fb3935e20544e14c89906e1f2c3a889b519122632740c2791d013ec674982cc9f5f3eac2928b8b02a23da27d5c5251c2615a27bdc01307f232a22a3ca610a8d38fe037814d171615a247aca0b143e224450c422581be0e142778013044a23d42c2856902aa1e1c71f87490b8e3da603883b29c7f1e1c79b48f581be127c20e844b09de0e141ff88f51b3618bc48086631ed12c661588cb29203288c7b7856b0c5e16942cc812d025230345108b1912020b8c33380e9127d366e06f838509de004c654c2250ad130363af88db16f63d5a47ac013044a1e1c2b44547911e2b243af8ca8844b048c0a6810a81bf037c7bd8f3d11ea08947d78e3f02aa13042a384130cba103c6cd8fac8a8f38fc0aa88f501be3dec79e84c11f5e08947c5868b0992003c4458c0d0a8d38fe06f8f7b1e7a184447a82251b9229ec2af8e3f00d600d401c8471193231d42928faa9f5f1e1c47a83a901be3dec79e8611044a372453d855f00d611c43a58c99118214ac63a4fa786d60b426cdc4c100d60ec4772805b042e0d8c6cd4d119a2228727c1c2170f0a1a327bdc8f501be0e1434783350acd151e0058546981b195c38248f581be23d479e8225181a0554499800f121219740aa83b31ee3002c63a85b91f1d303606f88f51e7a08946e489090886197471f8c0d006a3cbe2928fac981b303400549099f16242420a4efd9b9218442af856308e23e2c0858c990892047445c85e1144d23d611288f501bd33d63d68f70993b26e450e89a5146e0aac66948f5870a3cbc1e288f51266157a47ac38511e9242602c8e4c878b09e434540df878a) (ReplayFast.packedGroup 6 0x40764d485351355406e22184130cb22aec80e87b699c714ac4d540979f42025c32c83cf14423b6480d4b479372285c4c88c5f0562072c2f98b470fc9338639883e697072e0c6718ce0812f025c1e78fa12042405c7c58f97205716942af50298d2e1c3a813c2cf07a20b42812c7b30b4a177a810d0171f32405c7b2501b9f16157a80cc95b122626e450e901b1445405e3308ff6991705c46454ff7943a288450b8f2513213f7e2a089dc9dfb14ac4de4d69983626e25a3c89d168d24264dc8a23139a3dfc6e747b193921a5c6e740979f42025c32c8f8b12121a2c34786f3191a39ea04bc3cf0aca025c2f7c4771ad1025e0028fa10c220f3c7ef8661202e40643d884131fee025c2e385212042002c800855d0132409402d8efd014a049419085eea04b0844811c28d04a1408681088b69fef01bc0368ff70e0a23f41f281490ac540661e78feb202a025e7d083cf012e1d3280bc3cf202e318204bc4132032110c30885630a4a025c01a90219cf63f2280bc3cf0f66405a6b3c4771acd407e4d282fd13993f7e1e7901f0ac931be65489b9143a288c4d28fdf18de021c66945659f161054484868b0d1e400402b80110aca01bc382501f879e110c630901d8e9a3dae2d28f6aa037044c4e64f6b8ac63dac292501980de3fdc2dd8562a02f3fac2e8501588ee169c2af4fc98d1a36bc7e48704879f0f3c6b68a6ea027158c2b385bd171535261958b77827a03da106c32f065a097410643cf879e16fc7d0901116ee01b403786111a92158c2498145020a3c1c03386890e961de47848661015a17945174b778b7e01bc5bb50118b7e01bc6a4856309262e2c3788f06a01f002c07f8ff300b5402e1aa89a680671bc43c5401998ea003403988bd117e005c00c8033022531be1a687610ec60cbc195848f07321f146374bf782422fda796c425119a227472149ff935626f41c789fe879f29bc2d48fa10c2218bc3a5855f0ac63e2c790844b0892198432c85d10bc21e6c08e81731c2603941e7831d05a20d047964d79825635e277ec0a91f0d0f3e525900b0826158c77e87791f6e1a34807805b1fe60f3a807c05501fe01a4110500d936a263450c8d0f13913bf6525874b000a1e2c37e800b001a3bf25abcb570abd402e7c58909200200327b8c5bd1ee1402675a81a2a00f0e3c4e3500581762a82669ccd30ea13d167e38f44a007024c01a4565821639ec2648564a0031a2c139868e96bf283c2f58b5e9fff08440348ffd83a6063a7fdc00b117a003404080170d4e399a7fcc1a7031d3fde03687051e0d3fd603687049fe71bf4108868c9f73282c50f8fb914313fc651d8df29fdf3f942af4fa189de3e827f6c1b305953fa679f8eea9f433fa41c28fa09fd716943a64fe989de3f9e1c28f330abd3f962d48a249fc716ac2d3800c9fbf26e451189a51fb30d2c1974fb79cf61a327d7c15301313d5e2a48738997f3234238806d1e0e158c0a985ab013232fc7824f0781f6041465f805a98f32a1c63c414f8abe053c2b34e25801631dc0398c75128a02044ca8830997f314c0334ca985523892645c30901cd053e0a78f20981b0b8c65f4b8392d214d44b34b6f940214fc4b94a39941e285c5118f5714762dfa2e8c4490bbd105e6518417093e157a25dc2950e710f3e005810a878b13bc2ef43ad936e287c4c789cb05ea0e3c64540df871e270a058cfb30ec62dfc5ce40058c5e0e3406f849f016200141d6801307f20f1465484bb0c22103c32b865f0e8e28e42e883b116461d241e7497193ae279c29b897094ff3bbc5aa8fd0879f0f3c4d245d1808a15ac1c6862f073a1e241a0833106d60dbc2b48c0f0e921d5c2e880cb01ce3c443b188db0fa60f3c7774a3994d6016c2c38db88eff0c2c16644bb81620eb41e2800501be127c1ff841d0cc619a4317874709761dfc79d49018b4e132a3bfc36f16dd12ee5358f3a875b037c24f8005075a184464c43cf93ba28744f68a17132217cc21286e505522e0a1d6c4ef01bd07ce32b8663082d001605880df093e00141fc83f7078a32a44808611081e07cc535858506de31943c4800f075a13b425d87b7079e094419a8a390ad112ee7ef877f09950eb600280b1078a32a4480861101be07cc535836f0f12003c2c2840f07ee0fe451c8a7e83e70014480840f0c2202c41e28ca907ee0fe406f849f097630342c3805b03e60eb43a6478984e209ac12843ad8b4a15a419a833104a209ac78383b083e7161c009856b071a18bc1d383a11fbe003c2b483350662094415281f30efa1e143a58ef90996032c77980af0bb6038479f83ad1e86231c46687cb159222747d78e8f0f113af634b89c6981b166408085691fbe3e5a25dc9010c2202c400283c519520fdc1fc80df093e12ec2c3805b1fb229fe2b48335066209443988fb68977240406f849f016200141fc83f7078a32a425d840f0b3204042b48a7f073a003c51cc5b7145d12ee1d38ebd001e12ec26f89fd8ad2048c2cc49018162001448083c587f21a3c79e8a39066a15a40aa83c49203037c7a989fd000a0fdc1fc80b119522404535858506de3f8c2ca8a25181a0e7400785b709953036535836f0b0a30327f1c3a7001e16f4265877f0ee130363db8770920302c40028ca901be127c20e844b1ea627f41fb83f90ad60ffc3178a6112023f8c6068a2291eb)))) (q (q (q (ReplayFast.packedGroup 6 0x28ec511431d91ae1ed404b8efb063a3c3c20c8005082e3c143338213066e0dbc69a48d78c5e001404b8419063a3bec3da88d7188232346248feb1e0531261ff8a2318923d841a0833704323bfc0064c4991b62dec49048d787fe18bc7828213066e0d041b7836314423bac7f484e889771be43cc84ba8f6b0c747f345219426287c51d8a0a89d3298477688d70ea10c7604b84190c223bec0088c490cb619640228f2f09d22c7c6c9877506de0dc47828d19015e0c740748f5c89d3184477d8c490cb63cbc32c8097083200146778c410ace32342908213066e0d8c3a6902b0b6e13a43da90408a43040402d84991dea3c945e68a21020201141c5874d0a4216dc82083d907aa039c7cfc54512ed3e5e4f2853513a93cbe04b901119de16f42d4877b09d24102677c55f1e0a2e2c1098f0a9893025c77d8419000a3cbc6248f030eea0dbc7f58f04989318447cb866119de3c146208c8d18923bd47924c4983a61d342db8c489e0b157c2b184930202016a677c62f0426373419b81c506820d8c7828a2b0ea22874466889d19dd3e5e308862f0ce6104c7cb8c410ace040402d8213066e0d041b18eb09f2f157c2b18b8b020201c402d81d91b993cbe04b8efb0e963fbc80981010c22124c5c5805b00e2084c78486611f153c165098a191f3e287a77dc0971b0a31046dd88b711f722e42dc85a911f5395604b8e551d213bd62db85a7145d39561b787749b9b084c0c74bc7943a26441548d3c96c31a5c5b08be283d307a413d4a1586aa2f8a4ffc21f067d1e0e1b58bc71f4d106604b80050832127c277802906d61844221865d066e0ce416882cb1f8a04242ac86ff004a03541098f2e8833025c0028e551b762be41ff862f0f06106c20c8f531e9a015c6e686630cd23bd44ff88b70e963c124ffcda51df60d041b08f0f14c227fc3018893111e23744578f61131e286c50a89cb0dca2eb277dc3370316035a4ffcf0f14c2283450489871386281c77d86e5050a151c4ff4f059176149c4604ef59b762be43a39025116e36942ca89011d76086419b834106c23ac26e6c783012e3d4c20c80051caa18bc77a8f970cce410c6e64a3b923e28ec59f4dcd95f20ffc6dd841b1ade369402c80572096373457c8da51f5a1ed482080711e0a13247055041801a3c9449c82690e713eb6037806d0e0e3c127cbcef50f06025c0028e551b7619b46b781a91fce28942af8c8d0b6e3e5a77ac7830836016404b8af91ea610640028e551b760ffc317902b2082199c77a8fad2092412e0de818b066e0d84789504987fe025c0028e5515f236ec3c1841b2056410420c86671ea63bd47d680572092362c3d7836102e2174419b80250b4e0b4c1ed8f3504e61c1a824cef50c5e3c4a7d6cda51f59410604b80051caa40943c18f4d1ea636ec3369041116e36940d4859512023e5a812c1070b5615827cbcf2503a63aea7a4c52b13c51e0e04b80051caa36ec30887830cae197c64c805701ae0d045918dbb15f21d1c823862f1d63288c50e8991139a285c7bf86e51d613c967a4800c8f07184404b80051caa36ec57c8f250cb2196c20a805700b212646e68783204a4124517855f0b6e3e5c383893900d13e5e3da8ed51e0a1ce47cb8068a09336ec6d288b6a04b025c0028e551e4a36ec3088659082a015c6e6878320561d326e6c36119e637323c1d0110cb2105424c8611012e36ec2af87830b7a1dec7b887391daa00347cbc269031d3bd62d48ef49dc31bc47704f25812e2be40028e551b763c9433984151642126482190251f2d411e6d2806b208940968128f62a08b1a2c8008704a087025c3a58a25000a3954820c5a90abd3e7e5f188db0fa6297a792c6110cc2104c1b58fa7066e0ce437f8217042622e403a88a91e4a005a72ac493070a0dac308833706723e9c08486ff042e084c72a4097812e15947cf84ef207524460388910a07f1d5c81b824b059940f67d08a229f3f3e7c63080970aca1064331838509de3e7c1ff862f141e26e45118a1d0bd61a9c158902b18be32ca81dc7530edd40e64dc8a1d1322305c4e650378eae0b3a81ac9c5182e2622805d0010bde252a7d0c9b9143a264468789cc8acb025c32e86571f3e00a42b2865d0cbe18bc3a48b469f3f1d1c04b4f7b930e308668789c293ff22bc38749e1984227844e740d785a20b2c1888024812f025c06b89ff16b3161463049ff812e035c2c28a6e81af025c7d080d70cb200a206bc9ff144227fc04b8fa10052127c2b586110c5e110c3308e5701ae2d647bd8e93201614940968093059603540124b5994463e7c29280b319522e8478b88c7118a2b24528903316b225ea819cb5b1349402e24f8f8681af1124221849f0ad618bc3d9900b1ef6035c292812d0126166401280d10bcd402e5e98751118e2b248058a2281af1124221849f1ef614947e282cf0b320c8c06b85e6a0431d441828cca93ff27fc5374b9b83962e6a805c763132a264c59789a6945b2654805899293ff025c7d0862f00521d2c22486610cb227fc2d4902d201a287a4ffc5a9204240b45168751118a14ac52889fea0631d8c3af8b9d0d2e26cc40a89c6a05f14ac4ff50218b5215ac1a09021205b09847a25021875a1d8c80dc8db0f961d4417a8cca879f0b8c0734097879e28841e78ca1079e3e8404b876f0eea406c7c5902b1ec9) (ReplayFast.packedGroup 6 0x2cbc4e4446394423c5c4638ac9114227142f98c450c4a1a0c231886910c6150421649c5933a2cbc4e24ef58ad2041c77a8efb17ea003a77fc7af053639d41f283e102e20c82776c6591f16005c24f8097082a15a4091805b1e82196c30880050c5e3f0c7768eff0dc63c14781889d119a3e1403f4f059e6227a2781cf0311ce14ac4ec4f038a56284a780cf290c5610944ea4eff802e127c04b85690246166402d810707ee15ac3178ef51df6003c107825106821d8c46d87cb1f0a288277dc4df12013bd6398828f1f053bb624f859900b61ebc14d8e751dd30f9473cc1711e893956123827a9b731bdc3c5872d09952a1e2dd8f409247083c7c14911807200d429245bb8ab6345a113c6570b75025e1138749012d24364c88a17139a26e42f7cf7510722e6a04bc2270e8e005c5ac85ef044e005c24f8097121a244420e8669109e36e23acc3e50eb20f7a486c097002e155c2b583ff0c5e13bc7379001147117be00b82270cae127c2ddc66308390a9e4d4897f173626ea113c2a7044d16e62e88fd68b6f15646cb44d18f9615743a84227802e2e2411382a78b723cda113c2271449025e1538096844f005c113856b07fe18bc26885a91471134604b85a90b4a0a9e2078f62844f025c00b8557200239bc2db8a24812f005c2ac849f000a365c04b41c384260cfa00bc01707f2243481d855f121a1d1c26881c3002e0fe403a890d000a16ec038806d1caa16ec1fc83ff044e0a9c334862f1e750a9e0368a86844f16ec1fc80150026103c2088071015a197c73c85950ace248c02a8227054e17ba73cc5670f5a248c08e85e88b7739bc2db8db90cd227822dbc5b70b76003a737c5a70b56003a646cf7d138913464868747191a005c1fc81c300ea13444864e558e92171a268c3ff0c5e36e4334865f09a136e61ff862f1b72197479d4e3f86c20c2c6b74c8d802e0fe403a8005121a1d1c2d281c3191a19a47b14c8d87f232342d3800f0e8e159c08083ff0c5e3cec00a84110b2a075c02d8d85841e09ec12383369adf0cdc13383e09a33184420888899cea222402d4cbf852a0f92651cbf7124531262948c5a8387070c4868c418cc62e2e3a489e0838724343d4876f002e24340e183f90b56198c32b8a879eaa159a4b7c96f147714a4296896692df273c2a1896883e70aa446541c3802e16ac2d3800f121a1ea41fc85670202070c00287472002195c1ff862f03e5243600b83f9121a157a49cce790bc1037e06f89ae921b3ccc79b48fb86aa193a46bc3631113083c81146898e9a40ac6dc45ef83ae09ea2e8c53d0a8227420f4c20f03d209422aec2f105ea25f20e1c2670385105e1338336863b083c19b41f394760cda0e1c20f04e63d4402d4075991a17bc800800e802f005c04b80750aba070c2af85631b0a3c145c58333049601c478084170cd23c220e1c0172076005c3a38097002e157403a8c410ace001420c8341063a0ccc64683ff0c5e070c46b83410c5e184432f8753031e3c243a4875700e209a42e38a1d134a288c75883e702e207cc5f182a911b620ac64b41f393ca14b44b741c380ea025c20c80170aba0c7462085670666040464686570cca07cc02c84990716070c78587ab20810c763a3831c8abb01d400b8097000a15746c28e6f1e0915763a38c41191a0c7419b82191e1a003218ecc411a3101d603a809712720e1404b80170cba2a1a03ac097000a01d45f58e9080eb005c3a38075000a025c624900a80eb001404b8bbd002e195c04b8663194636ec0358069191a07cc02c80571ca9005e18e8097000a005c03a89390926157477285a90ba235ba03ac075000a025c18e80170aba17bc3448dbb11f64112344c005012e312400b4075812e0c7448680751c7e124c49c4075921a001404b831d002e157444484190c5e19c422480748abb36942ae89fe80eb0ffc49c84931ce61a2437885d10d1a01d410b836500b51a2649c855d067e085c10e868900b60d940958075197e1302486c31d012e00145de890c9cab3b8475d490d802e0c7404b80051caa1bc4624868a9113005c18e8097000a17bc444865b0cc2243449c849319de3b9649c855d13fe0cfc10b821d00b604ac45b8faf098124366778c789113184400b831d012e001448688890cb23b9410f8bcd031d3b966778e55989234666dd88b699df16e42d48a2e91130c7448685ef0c22005c04b8005111231e68228c498aba0ce2486c31d012e243432c8a879f1624e62b383330d1d24363088017063a025c00286730892104c73985ef111241142ae89ff0bde0cfc10b821d00b60d94772812702561ecc2f4890d1f5e171a444c5bf0ba222247b845d18b7e042453484c0802f0c7404b8419000a0ffc2af85631d2239542498477042e174449c8e3f066e085c0838a7b06c6092c7e481070fd2003463a801714563fec5438a369273174420c831d012e3a4410b8563020e157c23b800507fe18bc19b8a7b06c6092c03a888992be24e400640759172222404080751f0a067c63c45d1863a025c30885d10cb619842af84770ac6041c74882170d1a36bc53d8fff1ff23f2463a888b0e963ba22e8c31d012e157c23b8563020e3a4410b868d1b5e184453d8dcd1172312432c8fc90a7a1de42e888ba98931a3433986f1116d1ed614f8738863b0c743da8f3694770d0446bca0f142e)) (q (ReplayFast.packedGroup 6 0x96c4d280050046187212dca17143a1b942f98f7f1226256c317828b159222845b28be3142a211c494867f0236120c3f18821104a096c52f889d0fa6233445887510e1e0c0412a8286851718bc44c88af118e18943868751087e0c044ee86611321008e0db8673036206e40118109051629ea011c55b0ac6157c080805b08da124401c802308a1156e145855b0aca28944888b7188620ff25acca730cf929fe2b1855f020211b402d4a738ad6371a4eac10914f6345c19c85690aca04bc24a8598938b15942f1497186c62f346e649398bbe0f642f0492386123b4238fc1510e3d23de0058c74911315942e8471f825a0262341c5651d21184637a8d388acb160c7ce453188ee1bcc34540c58cb227740628f73144216947c944e9873a32fa062c0c50cb216e2225c47300d510d6239800e8833016470b43cf97523b52145c569092a0dac0eac339067a09c411141c38f822072062c74d0386075432c828b0ac6041c815843514f60314292428b82e224e20e1c6591ec6075453d80052056158c08081c30c3a06e40d8805b08da24420e1c1d50ac6040432d80050c3a23840e1822784960e2a0f4c2f51de10756002865b0b06161c02d861d0372238412581c3866e025e1c68c88802f003c0838568800b00143a381d516b2005a002c01703aa161453781c3070a005c24f809703aa16142c58cbd000a3eac512400583860e1400b849f0836025c0ea856914d63d4c65e800506de3d0408382270cda1654265800f051607a2113c1c3070a005c24f841b012e07542b4810714d60dbc7a98cbd000a1dc438e841883ab07543a383cf002e127c0e181d5044e106c0098385012e15ac1ff862f1c1615a42c3810b00de411451c43cf802e127c0e18385012e15ac1ff862f1c16161c02d8f41147107560e18017093e106c009841d08963d4c1c280970ad60ffc3178e0b0ad2161c0ea874b09d2384c08581450bce1e5c3cd8fc31f72338c77e881511b61f2c3a883cf1e8913a60028017093e070c20d80971c1632f40ea874b0b0e016c1c2856900263d4c2b583ff0c5e041c7a085310cda40b402d84e906d6151e0d98ef889d33f0c47a8eeb1fd23bf41aa84e88a6336e43cb800f0df21e2a0eac017093e070c20d80971c16161c1c2856900263d4c2b583ff03aa042c03781450bce14c447b90448a6318bc51c41d583aa1d32152c9c906aa2682114cb2f1335075600b849f03860e1420d80971c16161c02d8f411e1e15a4083841d1ea632f42b5800507fe18bc29281d5144219b42ca85470996231c0078751051607a41b48e75145507562b48cf10c5e3b6c3338f128387005c1148585038615942078b8b03a908a60ea8747002e127c04b8611038615941fc840f03aa089c32f8015002615a4091810b00b61664037806d028a411411482a50f5a394a152c2a504a20d0481c41d58386159420781d50e9613b67b28f9888872b2c5ba43eb930227940e58f2883ab070c2b283f9012e005c1fb81d4851f1c7c2f341d58ad21d340918e130a49070e0ea8747002e00141f58a6b1d1a001400b83eb14d6345c2ad81d5051e0fac2248443002e29ac1b78097093e001453983370996083c0e1428f87d6005c53581d50b0a0a3c04b849f000a3e2c20a84ed07ee15a4083836f14e61066491833687d707541478097002e127c002862f07d6112420786610e9610642988683138a1662341c587150e016a298c56b0a62289473a858700b61e6c1308337064208f41f045319f8614c477e8f85118e2b245978fd087d707541478611012e005c24f856b000a18bc7c584150ce6004c2b4812300b616647a0874b07d616ee1b58ef887d71a0c3cd8e75052e3ba20eac28f0c22025c00b849f000a075432f865d19323e2c00983f70ad2048c083805b1e82118c1f5836f0ea631921f5c123002602bc2ca805b008a15ac31785990e92052c1f58e751112003c26584cd0bb603843ac897104fa3c442dd8f7f0e2916ee4578ac916ca275429489e488c70dac06b43eb8b2a00540eb8013015e0fac2658d85001d0fae022856b0bb603847888a7f07d6236c3e98c8d06aa3ac20eac28f0c22025c00b849f000a118c535858b0b0a0dbc63287b711122dc42218449150e16542dd81c3881e2d8c0e18661081e184448881d51b992dc67c5841509da3d041fb85950ad2132c083800e88c7005c24f800508c6016c4e2c1011b2d16ee2dd84ca88c7001400b828f08c62a1c80b41c3938a041c0e18066938b3e3463a46839f323f0c7798efd07d60bf45b84463800a005c04b849f00aa16647c58415051e19cc7a085951a2e041c4e2801307ee1a0c2b58462938b0fdc02a849f1cea346414b800f099617642ed83e488c7118c50f87218a82276a231c62f08c60fae3b1875f1fa227141aa8ebc851f025c00b849f000a195c32d865907d63e2c20a801507ee365c6dc81d70246041c007805b0df20a3c5fa43eb8c22025c00b849f0cb23e2c20a801307ee15a4091810700b61a0c1f5836f18ca1cb438e89230e5d1a0e3088fa71b46009406a8d7c87d7005c24f86591f16025c20a85690246166402d8f41020e0fdc00a865b0c2215ac002862f0a9a3bb428981d71dfe3bd437187211446118c3b1834107d60942231c8db0f963e8a1f5c68307d6080c1078463094e003a341c899113a2b244668f851342) (ReplayFast.packedGroup 6 0x3932398d0211df91c9e1588f771c4204ec0458a8085171dd463285850f6d053e2d58562816b20dc5cd40978d921614556403d807a288c04b89b91442066c3179019016a053c3988a21134a24747d181e3118d053e33089dd0c5e40645118a1d142e3dfc37285f3051606dc18387dd0cfa116c0a788db11ba1f4c4598726829f2f8c5b283410ad6053c16947dd8dca228c45087d3115e1c9e67b89188517285c2f98a1d0dca288c7bf89a51f122b2414540b5812e26e4158862f007a288480c8a23143a24f4489895b0a9a26447fb82f50cea1d4452a88c707320e5c564834d0fba02d437387e70af736642c0857f0fb502d60e582f513720ac43178751118a294416f88cd113a231c5648a55072e0e6450e891312b62b4c5e1862b0bea107c05a900513d902d60598a1d137224f4489895b0fea28142bd87bb016a25dc18487268feb169429247dd943a26e4511899105ea1d444638ac9069a210441482b114aa0e5c489895b134a40cc1a58df3154a3214356819518da31ba3a6c5690246318a398c3070e611c9e0cd87268e6306dc67e861c8e5b14ac4f247278e4e183c3608d9e8e4f187439381b9036211dc72647278c3a41140dc84711da11a262fa86248c1b0bd44c58697131112b64d9897b1e4626c2244c1230ad1078e4148ac903c509662a089a883c737cc53e8aa483931d44030c54105d6265a01ec097033618bc32d865900c21adc4dc899113ba072430e8191037206c4726847108f2016c45b80ff015202640598a210e9a0ac40e582f50182078c01e89768393288c4dc865b0d6e066c4d282ab069618745108991134a0c0431781910959064e76d8976830f0d2c155832a82c317dc611408d83920962030c0970cb2196c384862f1372285c2f989dd1322288449e891312b63dcc28982b105ea072c52a875107320e5c1c788c7119a231465687cd113a29447948e4305be1bac210808d197601843f587bd104a1fd41048187032600b40b08c4684b70bd465b419b8c1a001204bc0230c1e096c3608c63012e04041b58fc50e59025e011825b18c61b0c36080970e4e19845108101021e1a4c3178f17118e2334564882911661cc4460868912b6244c49e8a231322273464489a5143a0a141aa8833147a0e541c9870f033612bc24487dc918339d439647318ad6159478b88c715921d7c7ad47279442040431787271cea2224396c5670d0e0cf2393c69314561c9c76c8e908e4f1d444638ac90ad61a2651189cd14ae269212dc097202e096c04b80230c1e183433987270dba125c25186888e4f016402a8ea506d2090c7d3830d1b86009212dc097202e096a38fc363149916e624b84a30abd096e5108721012e0c9412d89a4812f008c307865b0cb21b2c36c87230e4e1cb404b85b90b4a13b204bce7502021c7c04b83e107ca05ac190472d8c5e1cb47d38da301560c8a396c69314422f4c3a888c7144627346f889a48e3f3f142b145bd8af2281226cc3a9074e002c0f4448382020e2a1e7c4830cb2196c01180050c5e187426c81b1079e0e9c1d083a90b7a13062608a7a8b7b112c38f43cf800a187426c81b10372120c32c80230b7a0dac1b083cf0e5a1294398877b0ac51cc61b5846906c206c4084810706661cc21e7c02311820cfc1e784910acd230608481070666112c398c6590cb618bc0eb871f0df201a413d846d0e6233b238fc00f18ea31dc45f88a9111617cc3a58b751e5a23022dec1d5066e042408082230896016c034846d07fa1d2c21c44d9800a1874241865b0046238438f81bb09b216f43cc822702021df419f45bd8376004447085bd074e0e8419881e9053e3c6437b84b90e7116f60c4833f0202041c1138557001a16f449445578df20a5413d44d98aae136238fc65b11c2008c12581af1b86112c19b81e9871a0e9c1d481e88897112c52441e998ea31dc0f489448ab3003411144838cb2008c24187971f21155e3be83368907001430e856b0cb6008c2418a1f0aae06e40d8871f06820dac1b0849b079e1d8c46d87d30ab20e9c1d4829f11ee1ed637b87388ab3156401145578cb6008c47087b5037615942ab49298dee1e2a3dac65b11c2008c122824b08322b5c4a78dc3074e0ea463a4483800a187432c8483037222222acc6590cb618bc19f81090ab2041c3c5874b0dc61be437b83eb18ee072c780471f83aa04042ac805b09361c7c1d383a10f0a1ed238fc3370f161be411144838cb6008c4708483083206ec2abc4d9025e303c02d83a109360cfc25d8559020e39fc3c544d9867a0cdc08083a70742378c02d829f0dee136439c44838cb623842b282450496370c5d08337071a0e9c1d48ad718ee3bc44a24023800a008c2ab861d018a156c38f8483125229ac643837100b611c46dd90469253092c1e58a87190d1c7e32d871d11c21a322adc9330edd155e5108023000a18bc30e8191018a26942ab81b514d62e043ba45579fee008c6c98a210cb23e5221fc33f04f6041c00640c595f206e45354023800a0314011843f090622dc2ad8d670aae3cf40aa8eba887f369410f843f08e211dc34681af00b61c140808f3d13fd155e6b3904508f2155c2388ee518f1156e08489d514f615a41e58f3d08e211dc02d871f0015120e23c83fd0d16131c822443f9b4a087c0c784770d1a09dc38240239e6e0c940628a211446))) (q (q (ReplayFast.packedGroup 6 0x223c80f85c9141e24f4489895b0c5e033443589b905560d0c6278e69193a027c46986a90f7e1ffc59a8e211c7b04dc03b486b8b0a00142808ef6904b002443588249bdf16141d748d38bd6234a6a3c6c50b16299c3b948d3953a234c3014d358a8a14f44b54cf1842e370a655c5891ce61dc20c6c26f031a076a649c10900d530ee18980410b0a1e9c0b885e3195616ac6da4b5f8b121dba59dc24b048e07da52bca571cc63bf252bc52b133128e636287748f6f40ac24b8fed0db516ee16a87b7128a16ea236c46908da10ea2ddc5850d8a00142dd8774928b0c34055816d17f516ee2c28d8f105e1da4280c4e114ad0b567238d8e857b06cc02d417d993e18bc15e8fa314423e7c01e80230cd6288415e862f128a1d443368ed90a5627b42dd889905c628745078a230d4e17ac49e8913087a18bc51c88db16f62d7c5b4850108061fbc0be82d5056a189c57487bd192528e60b8875f167615ac0d985e109c23b424a2c62f16ea273215eca21057a395a48acac90ec2374c44083570fbe05f440481a2857b008c50785eb118e223c511803d143a2da43178b5f0d4e16ec4d28ac90ec20af43af45bb804600f45118a0f143a223c5b485eb0c5e2d7c353893d1226256c15d85bb076a285415ccac90ec21d7c11b8581000e0ae43ed45bb804600f433585a5141e288c50e8ac90d4e19b44e687b31b9e26e46b085ba83a7074c76145bd843e063a2ddca7b0b7a158c0c981010b7520c609281270599181e77c8ee705a116f60d981a90aca29fc53d88b68327160c27085de807b3cdc01e8b1f144232840c9803d0046288475887af1bdd064e2de89b91446008c50785eb144218bc0c989a506960aac3038914832728840c98ca08ecf30e476687ba832700f451087af0b061594749829b0ece00f401181928ecf199c67841939442064c33845bd807a008c50785eb0ece16f44188a7b1d7a372473a88b70d7632da418ca211d6234d22dec03d144216f41b18565194116f62de803c8a97152c4ee4767807a2884295854513da25dc75c8ca08b7b008c510862f194215ac5078e3d1472101c4ee819389ce15140c9403d8046283c2de876713720d04510803d134a20c448aceb1132100f601e8945193d0ae6201850511020ae415b87ba8ecf00f461d8d93140916f601e8c9f0f462d3a2a3caf90e46364201ec023141e3acc46d803d0a8e288c1a08b3f142e24546a38693049e1d9c34185bc9a8f288c1a08b3f142e372453d88b71a8e33f248ac915144500f601e85478046283c4dc8a210a8e3f7a325c001056e05ec195832f072203da2a3c9cd0cce264467588c514a22e6a01ec0231d66236c7528ebd00463acc46d8a23125a273452189a51cfe283c2f5862f1daa288c4968a0f144218bc333854713ba192c01e4ed58a163c4a75eca7b1b9222dc10f8bbd067a05340808bef19f93a9651189cd144215ac73f88151d4a26e2759c023141e28843e58ceb1d63199c7ef4e7f9cfe2882752cca11c7b161c2b28bef1c7a085c37986f51d76041c19e4e7f9446283c317892d14721d7c20388db13ba1f2c3338cea9c7b085c63c8c531b8622da625c155189538be13883389c2f0aac3f64e13848229926bece79158503d614a86f501e932f61268d9e958320d416d482d853a29f46be8ac1197a2b940b78dc700b5181e0cf8301058220b441388930fda14043034e0b82e239f26f8c1210ac537be6c6867092a7003c4a94de19cea0e741f24509911e20a428488809baf00440124dc7860e06cc0fb4db98a8a25d26ccce730eed361618689729afb29f414e83070f5e3a4c1f04a7d89ca29f252ac72514a9359e24b855e807b174401e8b751a6f15044dd454794f601541b48546857b0af469b4d398aca179408e856299fb14c467e800c9a3300547594cfd8dea3eda560c7af158133de0d3821504a133c67608ced862605c41f44cd588f2238a65ec7af02d22b0265bc4711b493236096805a99132754717800a98f311e42988611002d31de71e805a98eb20bc3b9450f8a1e0b12637cff100c531b66568898816b0d143b180b511b5311e73a8a80988b0ae45504c23895618925fac6b908e2138c2c484a4970320bc3ba4b1d8a56253256bc36b15030ce419b8101150129f635d800514f92ab62c185de950f139c3d78a850d7a3362542c05b02de2712540c21700b529f635d84710b061292018c8cf0fa2231c56483591bae1d8a017c031005e18a252bc471094925761ae895c94ab177c35e8564949b08fc6f74a1588121ac430149458b0a1e8c66a4933911e2b246f048c182e22b0a444c145023a05ca2bec2a911010fd62738eda851722845648b7f14e62a4204ec4310071025e02c8ea4807b1ebc44485e30bbe05bc272805a804700f40118b1d0f4e3182011ca21007a066c4e68097143a027435f80230c3a26e40c887dd134a398c5428b32813b288404e86611fbd027604b8a1d0c5e02744868a21007a008c04186d30c1e3e9c0558f9e813b273404b8a1d13220a1451083050ce610f450b85f30dca24f4489895b007a18bc4d28e63119a233c459889d0fa23424387891914be122c25586930d36008c14589b918c20d0473082ab0afa17241fa8cd30722027401f40979442025c01e47dd8fba230204bc65913ba025c7c948c1837229ac64347dd84961afc0d8882f08e2) (ReplayFast.packedGroup 6 0x1fa463c868d11ee087c43341f58e46008c2ad853111e102d60588659004633bc26c89b5016219644ec865b131a008c05a81f5170e1d2c50989c913d217cc48a40b589b226d4058865913b2196c4c6819b004618bc50f80b50e9627a421284f109120ac40e585471392247c47b85bb0dc61bc47808c6d1425151e158871717360e3c2f9883514261bc42a34489936a1bdc3c5848914260ac40e585f3195a204205ac4d9143e26d4058865b131a008c3cb8799140227242bc80b4923f1be41d1878a922b109438bcb9b1072390a2adc6c90ab507a61e786cb0db21c5c5b181010f1607a46f1836b1a1923c639183ce90cf0ea44ea80668ab71e3c2ad485f849630c226cc02309b202c23dbc5f3066913663a586591ec911a6234805a89131bc435b82299e7a06fe3468d7b0c3902c601181bf10ce008c79980b1143e06fc505802309121e641d0874b045227a2244c0b10046287c50584890e962e34114879714490d7e4478ac911420d7a244c0b11392008c0df8a1f141617ac1c683a7075223dc26c874b13d213c41e08a1309120aa44d087b70ad615e453d85630abe112c5008101066211a442f805b0ce206b477c47b78bd618bc5bf852911b6276441b87d30cce263417681cb0c52146c170448994261a743178cb31c3a101c2b5857913b2217c50043c188ee1edc2448a4a837f008c0df8f3300461e3c3a58b89075d07d635c81f4837f02c450585eb004618bc50f81bf0f321d2c4f484f107823ccc11443c18f3226d450f83a5074623dc5c782b10dee1fbc3f688db111a23c426f877d0f6e284c34e8b7f1b8237cc2b581911342158c79083c091e3287c3f788db140215e47278e1d14261a4c60142298bd608a23dbcbef0a6106fe0588a1f136a282c2f58023139206fc2d487970e9627a427887b704531e2c47886f1113208a450947b7868a0e3415887ef1086236c62b41bf816226d450f89c9068a282c01187b7167e236c41b874b037d23c6317878b0dc62c0c31389d90396199c4c647b78162272450f89b50046284c378874b071e0ac42a38835037f2e6c0df898c8a8f0d1456488411b9e0cac3498c828163008c05885010b521d2c7b284e7205914761588880870714d44e94335918a2944466889d118e0bd40e582b10a3908a614586e30f1506fe3338a2e82370c0447540b180461d2c7a481bf004602c428087b704520cd43a5862f070619c442f856b1eb2406c5bf4007891a08dc08d80070a0a24520dfc0230e9606fc3964335960a29ac2a3422980461edc3a580b1037e18bc19a866711e2140442f856b04521cb2478c02310cf39c453586d106de2d2a1afcb7f123e2cfc34e8dc1004212341a0811b046e0cdc3ed820310ce19fc1af868084533e144628a51119a22744638ac917a608a45648b7f134627ac4c782a911e10b6631482d90fd908a65068229138502c601187b701621404435c5a91bdd134603780710dee0eac3c540b18f6e06fc011862f0a020cd4333885f0ad60eb405884d111b5217e2d48d8c905b3e4401147ff8e96008a3dbc0230f2e29ba3bec5a90b0e1dee0b785e48e5f0e9c4af8068837f06fc39180230a0216a452a450194de008a108c9950ec107d610881f480eb11e403a44d98efa008a0dfc1bf0707199c19ac023044b1d2c7b241bf804619c40df8225163e0cd43cc86f10b7633f43a5868d1c923f943c543358de21e642dd8cd90f6e137402c80550b322d5c7f984791c35089601186f1074208943458ee108e20d9454041f594d6215a0dfc1f50c5e06fc0118bd31f0a2314528874b205d06fe0fa81bf0ce2001401183350f1e2fd45358d98866b07d40df8023066a3b84080874b0c22158c2df8f8e866b008c2b28c0f0de214c434584d9092a2a020dfc023037e084602a86f10e3609045a541bf804619c43db8225083206fc3788c5300b22d5c298868d1fe60eb423c83350a0238920dfc0230ce21edc20c822507061bc462981bf00b21cbc10886f10ef614c41d68dc90ac63c1c71247b78de21e5c2738f56844b089401145578746155a3c0c0ab0f0116ee1d285018b7e1e2a0fac02303ea29ba19ac787066a158a12bc0c1006907d601186f10b521e5c53e878b14aa14c479e868d04ae0e847498a871af619c416581f51059095e3cb86f10b521d2c3c58e4b1e7a1a3423c833504ae158a19acf07066a0eaa12bc565047a1ce40bec4e71ec900f644e88b30dd2379412b870e8047327c011803d144205f4335866d0a0230ec3d38977196a14e44f645018b92008c507803d143a288449e895b02fa19ac21e866d0c5e27342808a170d2a1b942dd87ff143a285c3728585141e28847b7902b0f6e116c6998bf91e851ede186858520561edc24b882e8b77285c3728695139a172449e895b087a18bc00285bb0fff269480f8e6312822ad446688c50812100c459889d14a21c3c48c8281095600fc437885f0fce31c421645bb942e1b942c28af917021dd427084a508b634cc45187d3123214ac20f8f6b13d914064e68023141e17ac01e8a1d144224f44ad817d0cd618bc28086930d8a043c2dd89a51cc6231c44788d3055e35622ddc17d004600f43358a210cda16ec7cf4501939a161400285011702269480f87ff12ee21ac05089b9068632723ffca1d139a161400285011702269473188cf0fa2231452888c71052)) (q (ReplayFast.packedGroup 6 0x2a4445188a516f623745b48ec517c60644183834105a63c841d2814507bd0f0e50c8a130dca282c34a870f0e1a287c47a8b65090e236c46e8b7b114a2da405a8a9304660f0a1f7c0070046153431780b1143226d433681dd042a27242b080ed9416284c34a86e50bd6255c49b890b143e373c1a28da911b623742908b6107920a0c5bd88b3114a08245b4870d016a121c1f784a9001221b4406804f0f8e000c0d1839101da0abc764460d8176027c69241a79e0e069c47b457990860cb210ac135042915860498a6e889b0e8c1d288f6842b001c50580b11432287c35389b50bd6008c226856301d60ac428089c90e9627a42b089a10af228043cd878b0b7608522bcc5791c3d15860038a0b0162286450f86a7136a17ac6f9844911b5140615883451b9e0e3c763444d800e282c0588a19143e1a9c4da866d0c5e15ac3af8fb911b623545bd883f16d206442268501060e0f047e74501943e282c50c8b7b16d226d433a85eb0c5e27241a283c907e324dc48582b1071e0cb419587ef02f633441f880910385113650f8a0b01622864353856b0ebe236c2f589a105561ffc224cc5113d10f2614086e91b510f0e2548207075f20941434175823a05d21d6c6e513cd0b560378f1483d3321c2b181e3849606fe090805a800f001c09ac0230a02024e2c28791075d02063bc82d4805f0ee41dd8255026a207a00cc7931831001e0588019037e3c9c28080b1037e19cc00c8023005e0724049874b000e18bc3a88f4505c609840b8844d1b69001e01180b1037e1404003801901261e6c3a5819b118e2b240408e790bc502062b580810ac900be01180b1000e140400c81bf03c6066c31781e90f361e2c2dd838d042a15ac2b28097005e0b8c6cd42158ac6178c79083c307920b320f4c023016200640df8093842a18bc3a58731118e024c56488a1206215ac2af845b03d21a5c05a41e9973a40d20f1c62f042a066c3a58f171742231c0f18fa908910726037806d0e0506fe0038661004606fc4ed874b1e3506fe0038661003214040cd80b1004618bc3a5901d039206dc0df861d0abe125c6cf830d170507260e488c7119a227477782eb03c506fe2b5856503d2025c60688da8033008c28080070162006426c819b037e1bf42b088bd091a187475487790f0a12b442f83ac8ac3008c0df86fd0a02001c00c84d9033618bc3a58f8d091a12b430e81b91e2e2e84463852b0891123663186850b0e12322a3c61d1af606e43478471150906fe0118501000e006426c819b037e15842a383ad0d821b0c3cd8a84837f066c03681bf0d8612b22b0c0230a02001c00c84d9033618bc2a386930c1e318c36185870ac63c8408e81211cda271416887510f36231c56482111326290c4d345478c3a1a2c34681bf08e211e411f81a70aca158a26cc6fb08ee01cc2b2855e898f1bec60144ad8aca39042af448d81f6158200cc0230a02001c0cd83730cc215946e480b1202a18bc2af856308e23904056805b1a7203fc3cd801900d206ac73d8ffc883317cc70b43ab9b9210641d544499356078c4cc43ab88f237243a68d1886e706d46214215895a26cc37289b083d31d7c349861d036e3e020d3cfb7201e01a205ac5f31249024e4f38a110f6e262a040c75f0d2618740dc8f8080e711dc471402f8ebe1a4c306861d03723f4c6548fb4800f008c1c38023016219ac05a85010cda18bc1d586e30e9607a400387511e8a0b8c0c9804100e601b40b38703138a178c2f380e901ce01542b58449088e024c4728035015e069c10a8ef9031e0d041b981c50ec600bc5aa8de480e71d441718cc71b5e36d40b8816d14ae123402d86fd04e609b459d81b31d29001e3a586e303ba18bc46388c5159222840038081098e1bf40398169138a178c14b856b16b9131e7878a610e5a0f3e5ac875e810309e41d2807380e6003c0068ead0016020415884f10a8d07a637d84bd098e1b5c00281e88757008c058866b016a140433681dd0c5e1d2c3c583ab09b21d446638f4505c6064c02083cf057205b40b88ae500b6295c0d98b3b059513664638ac9111e23143a580070b760e8c0078073001a002c26c8ffb01020ac43af85050a8f17ac3f643ab804602d43c5874b016219ac280806f00e2136c81683aa816b02d401183878e963d6205ac0230a021e6c058862f070e298405a874b0a8d02d678788c7159202d45399030870f008c3bc83868a8f2dd477e448d96ea22fa1c3c0230a021e6c058866b0cda0774317874b000e1d447a182e3145625141c382cb036615945df805a870f29941208386800f00bc46388cd113a001a017c8ff12aa28244d781131385001e564888f0bd62ac42a3802f000d0f3e6da82b9828e05440734007800e0f3c3538b691cce373c6f9848d12920ae2003cac90a8e26cc4d38a450bd62b2444789b3128e38545b48761000e399a2adcfb30a8f1d7c3b18e150d4e0d144e344d980160034698808089130c1c7d843cf95c214721e0c47114e907d614b83de83d338cc7a240b5959222843b08b9d0cfa1b944d98dcf138d02c601180b10cb233bc01180b1016a156c26c865b03ea0f040f4855b0de21adc24443c18162196426c89d9004602d43a589e9084a156c50f865b131a0f0450983cf0be61a4c36c8e43020222642b18ac91ac107d6011855b0e461c740fa88f10913) (q (ReplayFast.packedGroup 6 0xbbc5a2411f823e1d1c4f6411f8bd6047c2f581e907f60c3c327c74720790fee3a3864e823f1c9c0f480070eb61e543278007023e158c2b485d9070a113c1fd84bf0875193e2788ca90fde236c10882a78d4e28720f4c7270f521c8c17181e91c560c2c18a83170e920a9c6548f1f0bd628ec4e789990c9e26020f4c7490e4e1c8c171800703d226bc4d385eb0f6e0c4418c87c7132632a44bd88fb13511ede4d5852d12c507a60f48372854f278c296896c83d31c9c39180070bd60a9c4de83450f6e0c4418c87c703d2273a3dbc00712d21edc2a189ce8f6f1d1c3a942a78bd6001c27887b706220c646548881106a1f1c29482a68f8f1ea42738ac30bbe037471447b7800e1d1c51d87538f52139c2f385df025215940b9806f00da34b439e873b0d7a1c1a391c7270f521c8a3a6c7a90eb51cc60d789808e4f1d1c62e41e3856232c45cd411f804a0b341678f4f03c5009604a811f004919be251866e8e47001c3ad466f89361cf2327c34b0c9d069e1ba8d70812f190c4c34007800e1d1c0038097034e19bc3cf8585169e1dbc6f880828e3b319406c882e834f001c04b81a70cde1e7c2c28717969e1dbc12787030702049c2f14703969e16145458aba8cdf317400341a7812e001c2dc866f0cd2069a2dcc79f0b0a2d3c3b785b9105d19be0038097042a19bc62e879f169e064c4174685842a1e842f7c30b1d1116663cf8c26842b1e745828a6b1d05025e0038747012d05de4288d86812f05dc00380970cbe1974022821513c2347481e87ad02e20c5c729806f1b6915866338b028a8f0e3c3934097800e1d1c00385610cd2025a224c5471371025e04b8215000e1d247e58ca90c5e11242cc85eb0d4e277462f8407196516664e9852913c5158604b8215144626e450e8547941e264426c89a4875f0ebc50e452180de3fd227dc4a30dc113663538c6e83373dec4d741358dca285a04bc0070e92001c09a865d033608544f0865d0eae1d4c04b85650abe177c246c4b9092202b209ac0070e9204d21e1c40713b90f06122824705a104d6003813506531d1c5114135826a283c1e08215000e18bc194866913ba101c7bc4329842a0f0419480070c5e19bc79c87ad0616064c5428e9300aa40fc165824507c20fa47b4817102d20094790801316990f06194800707861d1c4f18007078219a429489d28783085450489af000e19bc4c383c118410f0e003874707850ebe35389dd075e27321e1c2151372001c1e186690c5e17ac22486a718be27742038b188893279c29489d687e311c41f7c5830abd0f0e0038747000e0ca410a866f207a0f063d6830b03262a1474982cb035a08fc126824514b61a3434783e107d222dc13c847702d2002a1d7cf5f16610eae3a389b886e71d1c5074329800e0a2e3a38c26842b001c3a386631fb907a64c089bd13320be4155864e83931ea43318665008a0c5c0b880e70bce36d40a88ce0835f0bfc3274037831200da0d3c9e102ef1d2400341458a262d1a09ac747000d041635f876e81db091412583e481b31b4c5af4081839216ea00cc2e71341001e011862f0162001c00c8081143226d450980d901da19844ec874b143e1a5c37285f313d2239c21288991592228433f8a1f09e22f8c1948e0881db001c4c680b10102008c3a58a13136a03b44f440fb81720bcc16f40ed9ece286206cc0230126006406c866110590366003898d016200640118b87139202044da8a13143218bc2f740818032066c00389b50162286401180810d7e2e1c30e89c90fba26841a180d9182e263206cc6bf0c3a0dcc0d58a6b1c9a11c40f44081800e00640cd80230102372452585630abe11c406c86fd11ee041407d813481b3008c040855f08e2158c5258dc901da001c00c874b034e318c07d817711ed02060768007143e00640cd89b5004615ac06c86fb0dfa23dc040898d0e9628943cd848d0a8e18744d0819105ce2bb206cc0ed0032066c00380b100460f0404086730ffe05140bb88f711fa0e942dd879b1c1a16641d5812f0252048c21d83df02ae39f406c845082ef0e8c5e2878a828b11dc26c89fc8103001c0408018826b22e402d81af188503b600c80ed000e02063ff808081db001c50f80b1201902063308f988033001c50580b1143200645098695136a02041da81450dc617ac33681dd004618bc2a6874b13d20ac427887ed0fde38243f28cb3111a22b4451842b007a102454e870f016a08cc1d740198102008c00c80810046001c0a286fb0dfa23dc09986e3141617ac058866d136a28644ab890b0c5e287c35381351b92158c2af810501f611c434288b90e96016c0bb89e9052e0ac467b83410ec2236c46e87d301da1fba09ac007141602c450c8a1f0d4e26d40a280230df61bf447b81330dc617ac4ab890b0c5e15ac3af88db11ba1f4c3a589e9089200f431282b7188903b601e862509f62a82040c54d0c5e001c0588a19136a19b40ee89c9010204d40764081842a05140118081000e272450585eb136a268415587ff0516158c0758449071e210c7bb428b842a1ffc5c44215800e19d44e48a0b0bd602c44da8a190c5e287c3538dcf068a236c46a83c916f620fc5b483f10c05051600380b10cda008c317821507de158450f83b51416286450986950dca26d40ee854d051622bc387827d078615ac2b1855f08b6) (ReplayFast.packedGroup 6 0x24942b3843b0026328a108c79f0b0a1dbc3b9824f06820aec5d18381024e04ac1088ebf18be0aac3f68745104e20f4153870286370c6c3ad4703939a0dce5cd8990854f0aac716837284231e7c2c2877305761dbc1278381024e34ac7b141af81da1c9c2d48a230b56169c2d48211035e0a9c3818f630cba283a381c7ad03362f841a582ab0576317c5688c96854f0aac62f87ed11aa0a9c6f941af84221c0c0d789ed0a52232c32b866313a5232e51d881d89ce3024398c0431b651c0e0cd8171062e131c46541af86960aac38186650cc628ec4b48981035e273a381c34b05561c0c7568969103a273c6048730903b192c6048d450d2620744c04703855613c429487ed11aa2d6c6f9856b0d2627743d684e71b161c0c6a248cb8cca01146da4211842227b2445c03b0eb5207617188ca86e7273417d8976842313c415582bb14460d2c3f688d5104e14a41088ebb0d2627743258a1d139a1a9c507865d06e5192e3d4866309ce2c4a263c3171a8908a6005800f001a222a076c029000e258c114864b0bd6282c2f98a1314421e6c7a281710bc61e6c2c3856518c6131c22680ed0c2d1c0e1ed873c8c9708a44b180290c96282c30580290452258c4f48a1f144226d415584f10fda209c46a834b057637dc4b981710f36352c771464b8452258c01489b50c961e9c3814711914a1f92325c5fd055627a42788a1f06961fb444688d50c96286451486a70c06142c3b2464b93d21ebc2948d7d13b108a64b18229005222fc510434982ce178a114c0290c9617cc50985eb141617dc2fa89b5143e27244b189e909e2001c2948f4513b208a450c8711103a043c05185811ba6318c46d8879105614446fe83488e2317ac50582ab04561abc141834d0aca236c46e882b116630bc4c680410c3e13342f0845902da104c02d461f8e2a187c388481d943e0d0c1558937121615344ca857f165e236c46a882b106e20fc4c3881d11e9261e40489870f8120763fc881d18f608324cac343055624dc4ab890b0a9a264c3e287db104e1fec40c8a51107e083463d88f4845300a432585f3142617ac505800712c608a451049938fb61f7c3dd8809130f027c16182c705f20692114c6b70f2e1bc43c587330d1608a42738f8a8c9700a44da8a1f13920d0c4b182ab13d213c44ab890b000e15343f687450fca23544138845113a0bec4b98761102a374c247850d0a520b0c16389d905c60be40c88239131a1f143ef80410ff620240fe864b038a06943538601143218a42738bce92cb0e447bb4963805228924aac6ab03422a720cbc637032d047e154811e8edb1db45da41cd86ea07324a4c63d1ee9251e2798e9691871e8c5828ba51d05182e3d388c316522aea0cbc60b032d01ee03d8c6a866b190419a4945821232220bbc2e502ed234630588d0924b175470543c98c620f2201ec631007907260e4819a923f0e746b7476d8eda2fca48ac68714c51eae3d58e2a921b016472e49098a5639aa07ac5d701e923fe3c784d091fb0e7471f478380b21e0a47dc2ab194d23d61548e208efb1e6c3be472f8dfa1cba478c2971b8d23ae1558fd891cf1e6448f48bf8b52024a45ec2bb1e7d12062d78ed688eb01c423a40098902002242fc3f91b050146127805090a30c4c701482d8d7e185a412c6e7147d207e37681d11e5114c635b853080531d2401445b9921a18f44c84029805216e43cf828a8ed31da45e0882e902327b44dc8977139a317c1588cb107f5203624b86da8e2f06e430b45b980521c9c2c285b90e2d1ffe507863112191f1e3a48d7e8f6f0b0c70b882680531d24014460d865206dc10081fd0522076a20cc7ad0eb50ca60d88da0805300a4145874713da001c0cd87471a25047e05082e914d900a61948007023e1c9c014874708321c8c81e44498562112220cc747000e1ea43ca887b02970c443ad402980521d1c393811f083226e44e6814b13d90dce30b81911065052e4d280071952153427889950a5a0fc433a803b143a3e846b4897705ca18341b986930c2a185c0d581b50aca016c726856302da3e2c5ea814b17a10dce17289950422329c28088db11aa237c05187ef107e1f442fb8373065510663a389b900521d1c4f689a509e2242450b841911a900a6393811f000e1d1c3ca802913d9193e18c875a8053193c3e38bd5029600a43db810b8a5a2592014c7a90eb60c6402280e102da059c36c810b0c2a004c7c580290abd1f1e2b185690aca3e2c36686148c9f1adc32783f10c2a185c20a88e114b51ede65489b9132a13c44bb83fb106a20a465682fb13391e563d484e70eb6179c2ef875302da159454b86d9048a1cf2391c30f1cb1193e35b86150c2e3e2c0da81ab1c9911262f98d1e875f40046bd868e86e738dc017411f823e0ca20f4c7a90eb61f1c3a9411f8e920dcc08f83aa83371eb460f411f8bd61c9c08f87ad03d2001c3ad82e306160c54654874718be26943a28449157a23ac4c5411f823e278c393819b0f2a283a0cdc1e914121c9c003875b05c6270c4d7819b0562037c18c830f12da266c53c88371d1d047e1d5811f03d21c9c3278795075d193e08f81e9000e193c3a3887a823f047c39381e9000e1c8c3ca903d008202fc2ecc5d91c4e116205fc55f0ac60e140a58041017e177422c4723823e07a4003864f8eb60c6432743fb8562)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e7c51140bf864a3d8c39380bf02ee047c06382270f3e16143b9876f1ce60cc4546411f817e0e347b18727029e047a0bbc0bf071a1c9c06c8219144628744e689a513220d5414281cb02ed086639380d91ec602fc1c680c7023f3f044f689cd134a25dc1aa811e820b3474063c04106320ae41d8807103e502fe68e80bf00da01c408283251ec61c9c063822703e719a4020864f063236cc2ee8db4818f04143938f630f3e16143b9876f05120d0434989cd141e26944c8897903e502fe3938f63017e053c08282190b2a031c75d85a709b6275419988b707160ce419b8889042615942f0438b94c23c3c75785e10ad6317c511822913490cce26d842f086a2402063c14f018d08663938f63017e053c00b8ebb0b4e11dc4ea8219116e2ef44ff8a8f1b49086639385a71b922c4c2c18a80817f04141928f630e4e086405f82279a22288a05fc7270cd2010432783190bb23aac05f8fe303b5086639785a70b563aea0a7c79f0b0a1dcc1b88e7309c233fa082c1051a39031e2d58107018d005e2d58016820b1c9c06c8f630cba175c0a7810500e2089c10c801302122a1468b833f0716015c2b2847d066508664a78219066e0cfc43381010942185a113c071043a2bcc13b822715ee253a113c2271779253e619840f00d1089e4338f24820b197406c814f03b23aec2d389d5020a089a06cc58501b10416082884f1d762a042d38477202a2c4c02889d5208d089e1138b5d0c36103c209861316b201aa30dc94f0c352d764a78616844f2d7430d86151422089a5aec40f082601ac433861716b3373436e486791c2219c113414f820e053a2ebc65d0e4e010432783190f3e2d640368db50bae27540658f2a96b33aac0ed81ab179a36041004b1789be169c39d829b079a15942f24097962e025c4e9427b840609ea199c3330acd2d3e19c83370202042452680d695e7087457946df8dbe2d3a547c1010941118e1268462828f051c2f3443797d22a3c00a800d086e3bea53fc56514fd2d5e6cb856296ab0c3c3ad4b4f89420cda0b1c75b007700ec4d240c793aa031c0ab81631a352d36135873a968b29ec10c820f14fe01a2014c02913710a361468de096770c5c0b88db4966b085c631868e94db1e7c53640d98f3e03643b94b31960a185424b805a96530c5c74f4b1f942e2f1c4d24b19855237da589c4791b9215940288f40960b186c1268614960738445074ae185520b945344017802e041c4ea89ff00cd005e036806f002d053e68b8565029d1cbe3cf8585169e1cbc739849d0bbd1f2650e8a0f0f92245a568ca1d0d4e283a558c4a30db9226e174889a952f076c0ff476d8f421db2545c9ad13822e6c4c24a8782022a16717833c84db1cf4399826d053d259e29d853f12cd29f622b8455093213aa53cc5691c46158a53ac695175925e617282ed12f11286127838a883b128420e4a6d9a8e1cba534cc950ec51db63b68af494c7213c6234a55856a1f02525ca4d037a092c6e147558eaa0b2a365c6cb175d28ee37288969423015c02a86dc93fb06c42de49c580aa06e454b49b1939a288c50e8a1713223dfc09a88978c7a252444b8b52932b0c444c3484f8d8211c480090452016213c23385690212411a4c3c36b1b460b340dc80ab00b5031635f80c512d31874002861691cb345c111468988521a22433c101067d070e0e1820a81b30364739474d855e226a140c2810e1d1cbe655876e8b7f0ea42df471d8e3a042453445bf820e27fc03685bf10ce005e23c80168e3b1bf410e872f08f21a42342c41f089d08a61548e1c828b19743ad4029805216ac2d385a9028a08a475d437387d209ac1f142298d0a0c2c3d689ed18be288c5078a1d1ec617ac15886a70c620c5444087ed19661d6c4c88899111a0ffc69e852d122e21f45b48a1712ee107c371819111ca073481b82cb14ca029c10d88b6828b00a42d383730b520c2c3d685ab028a278c75689cf0c6a08a45a386650e9908a614a86f501ea0fa47498a7d17bd051601485a706e614a418587ad005216a42d385ab04521d3414a862f0cca051407a8a7d1d260fa210ac0290b5208544dc43738cc6204210ac963042a0dcc3cf871c90231ea4273875b1b2a36ca1b9c0290b5227b41b9903d0fff0c3c32f8e5886e71ea432b814b1a2508564b180290b520dcc10a85850f3e363c787879f143a3d8c3ff828910210dce01485a913da00a42d483730bd6283a1b9c4f1005216a41b98a1d139a288c50783450d4e0ac44974373805216a427887a9139a2044158814b1102199441a837292c700a42d489a491970a2c512480d860e3962381c6611cb109a610081fd04d2076a342cfdb1c8a1a12325c8991c8507ae3188bad112e21f2076c0ed035e07ac2d48a2083d728940d7c0ed0e4e07ac0d741058b0a1e7c08241eb8b52192c0f54315862a2f5a325c5eb0f5a283c7b183d38cba222a0f5c5a903d616143cf876f0bd617cc50786bf142d07ae2d48f630b52169c2d581eb13da288c6898fa100760a2402085d71b6907ae2f985eb07a506ee3d486630eb6139c325873d0c2e003412281eb03750f4e75d8a0f142e1adc32542a78cca193a0d7c0ed0e4e16a40d789b884230aa43f741af81da1c9c2d485a7035e16143cf876f0ee6093c1088fdb1c8a2c7c55d880d094212747b185a70bd233d41e9875b0cd2) (ReplayFast.packedGroup 6 0x9bc0d7817d142627a407689b509e217cc4d082b10fda1fbc46a884306be286437c88e70f1627241c6861a86bf0ac434b8d3d17c6373c4c6834113920a4418383a307c105f653885a9004e09bc0d7800706be05f44738cc682fb1d7408986f90f1609ac0be873a86bf1cb40138a710b5209bc3ae81af0e12044c1d1878b0dc601b431c835f113214ac48483ea86bf1a5c53885a9159222845b28a73016909ce51b852b0f2906be1378a710b52009c1d3878b0e961be41398337068206bc50989e9143213c434b8be30be6237446a87ed114a0aa405a89a108b60fbc1b541af804e29c42d483a70f1609cc19b81af1cea160c2af8491127106be0138a710b520e9c3c586f90e9609bc6638a710b520e9c3c58273066e1d2c3968639068229c42d4869717c606bc46d84cd0f96295c556836a84df08841c38a1e844322fc538403790d629c2013c74b14e21e443cd8797006e284c4f48a1f1432272427885f30d2e009c4da82b11a3e373a013c0370ef20e9c5098a710f2e28643728791143e1a5c2f989570a9a009c5148a0b06be10d444c88af11ba3ca445281c50bad00de53887910f361e5c01b81138a5623e44a689ab13ce26f44f58639022500de3bc83a714e21e443cd87970a9a009c7878a290a5625344f289bd13c627ac2ee88c716e9009e1d38a710b521e444ea8797004e09bc19b803712d201441278d670db900de53885a9006e10fc53f4027874e29c42d4879113aa1e6c0388221087e29fc2b28069168a06c4013443f849610fa21aca710b522d945f1856b068210d2110c3a714e216a403680711e4a01a453f843f041e39520a3c753028d035e7e280d680e711dc039869109420044110434d869a15ea328c6e90ca100ce3cc80328f5721440c4c18903b51e5617589988edb04042344753802a29e2398c23f04451cbe0db8727861a0b2a329c86510150a0e141869b0e1d19460e88de48a631944329897e83e7029c191407d80fa28642988a0880fb01f4667898c83e307cc0f889d88dbf27642038a0a8c9f14f44e089fb0c662dd2323cac91082186e1a28c5683e719140f945dd8c660d7a2ebc70f0cfe09ee13e827a8bab13fc3a842b9936a0ae44e445b7808207ea2acc0411b6514c6326898a89d70c841ef44a580a2396a250c06f08ee386218fc31f03f1120e45e8a2b134111f63308e8688db0bac17b896088c70c4c5e5443f874e0c7221acb451aa90f561ea83d91b6910ae1d186fd0f150f2e2df88f687172ddc197433f869a358c71b43318c7218fc4eb42b997360fec6c2898c851b18cc31f89d2844f020c02d87750496185a10cc74b0e8e28ba10ac30d1cb107ce32889d283e3191c50541e99426282c34e8a1e83770d5457041af8dca2ec20c9c49b09d5051e472833e828b266c4f188b512d9047e4f689a5116a25da06ec0dd0085041650e8991175a283a06cc98116da2792063c213067902fe542894480eb104c73940298e8e1d240024027887e0cdc19f824709050016393874f1ec600140d7821512c61eb41858145005100163938f6300ea00146a284c70cc6139c185881d0b4e1eac7e680be800b1c9c03a87ad1ec60c540028b2306c20c2c47e8ea9028a0fa41668a4d002f05c4012833c800b1c9c03a87ad180e3d8c18a8325000a089c1ce839f0f5a051400b85a71d75005e1ce839f1f9a136c75d40058e4e01d43d68f63062a1db406380170dae009c2d385ab1d76036408280050eae247c73a8583094a17a42368924820b1eb418a819b0e61036627085d51cea0a34543805a804f01d439387ad1ec61db406380170dae16544ea81931cea2d5c19b81070202009c02d897111ae22dc1998eba802f01d4393876d002e03642d38ebb043a2bdc065833f17aa2ca468e40d98e4e3d8c03a87ad0326311a063c72700ea1eb47b183150cba066c0218a63017e169c2d58db309c2175473a83e5066e099c11e8558817f1eb432e8315032639d45ab861b066e040420788e100b61c7c64c40758e4e3d8c03a87a90cc6139c3ad80c7017e20440a585a70ea5031e08285ab028d02fe05f87271ec601d433187a90eb6364c27380c703d2169c2d58db301b2198c0f88ebb0e761cf413986de818f198c3d487950b4e16ac0dd86cd0db215940808d2b024e0ce205fc7271ec601d433187a909ce031c05f81e90b5604166a68b4d076102fe33187950b5602fa063c7271ec601d433187a90eb6364c2738017017e07a42d38db3018e036618d80dd1a56160c2db40c78cc607c475d86f50e7502fe29886b7037501d639380bf018e01d406c89b10f3e16141b6877281b31c9c53680d9023e04141b586e100aa33c423141058b0611c48128d4d076209c434840d9909e047c361856518ee08743439025076101d606380bf0e4e03645a7836d06d626c42c184711b7601d43498a1d139a283c4c885eb03d61b8c4af88b71b922bcc737407588e236ec65b8075116d036606380bf0e4e036408289b082ef17cc33f414f8c7a2d4a082c84f15ad031e3938f63020a031a08fcf3d07960ec42b285ab1d21031e05f87271ec61ffc334830f0eb61e7c21e85c9018e047c53089ed122628744e68a0f142e18c409a8933113222bc48c870d083e10ac266807b089e236c1ff8b7b1235047e3938669061e1d6c3cf8ad7002e160c80a81f31a39031e334830f0eb6)) (q (ReplayFast.packedGroup 6 0x10ec00980ca83e70c0c3a64117897a13242f340898112045c52c41c3853e099c1358336835f13cc4fc415786ee1e843b841478f3e1dc43b781138b1a20ba076c6690e4502c61aa82851a9e0ee2049c413044d022e09c813705b901e6105868080e70c34381403785e23bf2013cc9111a100261e18a0e800f1d1c53885a9001201cc003802714e216a4004808b0e9600dc03c80ed13420fc4226842b022623da003c02714e216a4045874b006e01e407689a1136a0ac450f800713d213c44e4838f08d220d45cd82b9131a396450585eb0e8a1fbc42288db0c35022e0138a710b521e5c3cd87911432272450f8079136a0d143a58b8d000e403407684f113420e3c1588469106a0ae472c8a0b0bd61a9c497408185de25ca03cc02700121c741e54027801229c42d480730012020403c8a710b52009c003874b198e1bc404585651dc2158c08e85e281171af42a4873480f7092412783e480f30024040822114e216a43a580270a9a024c03d83f10856022c05887851f1a12b4115811304e618e465481330dc619d42a688c7119a2b2442088b3113a01e429588f90f2a26641a68bc30696334c4ae87f7103231a4106411394e216a4256816908563a4c1f283e3052e091411e8249204e0c247848a5b200600940ab40b194e216a42a6802704421d2c03d842b0b763e32045c0270e96338a013c221004d02060048a710b520204039c0710df601cc23b86fb14e216a454a86830ad23354649408194e21e5c004817d14e21e6c3c880270a9a1d2c03dc6751eb23bf403d807f8562338a03dc2f1146e233c3e888c514a2231c4208ce3068a0e3c19f8b97168600c4195832d0302022c01740278e3a16fc3a58f8c801329c42d4807b00fe00240408a190dee1e2c0138007162e0b52013c00914e216a403f807b0102286437b878b071a2e3427884df00de284c01383a1070e27241f580b103b2263475b867103960bb41998113055226840a381ad149622e20a3c0591b9a3e9c6d181f31171044e6568ac0816301ec0048081143201fc37b8a7109be0e1c1f58a0b006e07a402a8a13171a13c43a585f300de009c14c873b0e7218bc3338437049a093c36f835f19660aa44d040818e9601ec4f484f11426088450f86970dca17cc05889b505620202058c07b13d213c403f80091426088450f86970dca29c42d480b113920e843c584c30abe06bc2b5820316ca227c0bb40b180f6284c1108a1f0d2e1b940a3807b1216284c03f87090442287c4f480b10552268415982b5064a1a5c372893714e2044c46e81c3114a28a405a8177036e116c101835f06d6160c524411380fe1c24110807b1426287c19289e900de255c49b890b022500263a5807b14e21e5c50c8a130dca1e4450f86970f3627240048147912e2632004c07b1216284c03f8a710f2e28643c88a1f13d202c415489a1056226d415982b50dca1a5c25389370a9a051c46d88dd16f61f4c45280b502ee080c0048a0b036e0d7c1b4838686bf370c30341c38d2e1b9446e88a502ee22cc46d87d30d12207c4ac81c2801318c45be8689182600220a3c07b1216255c509807f14e21e5c50c879b13921e4450f89e901620aa44d082b1136a0acc15a806f126e044e0138b6517c609bc6e9856b06820d5c26087db089620643dd81a90852044c317843f1451044e3728697123222643e988a1116205dc54c902881631b942f984f10d2e02063f788a311b60f3a03fc74b00f6009c47b80b106be26d41588a1314e216a44f484f1000e03b42f98cad13422264040807f139211340b485bb15fe1b8c4c6887d0c8618dc4ec8a0b09ce1b2c4e2877d00b501fe040807b004e23dc058835f136a0ac44f484f1142632b441a8a710b520fec4b98167158601fa040c07b004e23dc058835f136a0ac401b89e909e2284c2f987ef11b6287c50c80810f6102c63a5807b142629c43c88a1f0f2e286434b879b139227a427880b1136a11246e740b1804e01ec47b83a9020e29c42d4814680f71d2c39680b114e216a403d84b3000e044c2ee852b022612cc2f9806f13ce0eb456989091301177637b8b170f15044e0588a710b5201ec25980930eba134408944b38e9601ec0138a710b5212cc2958ead137a02042a08fc71182273a259c093016201ec53885a90eba0ed4089852b13560d14158838f08d20bc442983bb02b2150456189ce88d329c42d4864681631d2c058872c870f29c42d483868163009c049807b09660d7c7c68cc714e216a405884df0dee1ccc39d82490aca17942af8563023a11a22ebc6a30d4a1f7a1e7ca710b520f3a259ca710b520d7c34b8f8d09663bf41d0878b0dc6130c2af856b0b062d9473a88dd066e22942bdc20302ed12ce1af8f8d1b8a29c42d488c715922d942b5855f0972177a03dc74b00f51286007800b001a22a203dc09300f629c43cd87970eba044a03dc07b0e5909be35684b280f709bc2538a710f361e5c04985c90a5623e41d689bd13ce150431c869705e22ad451b8acb00f510fe77c8a111a1510d605e82e087df01ec51e426f94e2009c2d4826f1f190fae3668969048a1ce21c3c5650abe1db42b1435f94e216a4137c3a9020e2d5c2c18562835f17cc53885a9066e39d41b085831342157c154845b0fde228c05a417d8e96331a049ca710b521d2c0498f58804f29c42d480270e96) (ReplayFast.packedGroup 6 0x2da457382850c9207821d8c669076226940ef8c5c876319a4187875b0e9216620efc79f1115064e31889550d56077a0bac7491afe00a42c885f10ed61e343ce85dd02ea27820a6c33d066e05341d84175863219a4020819300de01c41d88db502ea0ce20c9c1931b65181e5d58770874f0ea41d3800e8be32e2c14487c68bbb00a42c887a1176a128c1b38e9b0742281429f80290b221e845da84a306ce3a6c1d08977005216443d082891715171e19c871f0246016a2e2c2a91135170e6e48a7b00cd16fe4e68991173626e22ddc21f067916a63d7877a8b2b17d461a4561874a0e8c00745498b6235722a1cfc71e8d148e29b89d889e334d45b744d5849a06f2265cec119ca25ca260c75f144512ce0a98db4873f0e7c19b42719c9209c417bc39f001d07f617b8976805700ac0fe405780ae20bc3c044ad8ae227e2253c57113e90c7e2db831e847b08f41504499856226aa244c7970b5e1e2a23fc59f19750fc602083f088d313cc70e4039886200e222fc31315b5114e40d87bd01e60832228c4f90ac1112e0e980830b1e0dc43b9441986161062224c6bf088f1dbc30a849f11b110fe38583be886f1dcc2c78bec847f16e450e406b80e20ec2034c06b0f3e01a43e3406b847e00a4035423f86da1dc43b984a3086e004406b8bed00b6343404a890c81af01546ba406b86da1dc43b984a3086e35dc121805b01ae04b40c58d7280d30db418882cb059a00a405580a7087e08fc02d80690ee2128c3b9406986da0c4416680ab0052029c21f82cb031608fc3d0878d00d201b411186c500ce016c037879d08de252a034c10d150a0ec419c406780d601a4033800e887f0db473b8daa886f0db43b88773155e020c36a81231f8a06c40ea442b84de1efa1fcc7911ada044c3b841c7918a29440e582f5119a227432086270e820b7c16d81410bea18ac0e387cd0a6a02e405d8aa10f7632bc0464245848a074a1f8c4e70cce115a1f6c29d0cce2ee2122ca6704890fae15588e8801f002c3a38eba801723dc006800f001614f429589531d5a120448843dd8d92215a1ecc055042e1c6a167c41f0a4906260c482008183126424f85e48073010418680c301820b3c01c43d79ca22ae20b9cdb300de2c9c2ef85e7025205ca1eac45f0dd619f218ac7ad06290f3e566875087970144097861d093e0fe47dd805a87872544003895a840f081c19543b398be001c16e43ad867a0cdc0a68d4c870f0e3419b8d6886df24b4511435f8ae2272a19fcc1b16790cce2d785de85df27344d28dd514450b56624854114410af63548ddc855b13cc134c02913f109163b986c7174908ce0e58de683ff067c32486a71a0507de1f6842c83bf2a7438785f10466077c80441e793de27dc2b68a0283b7259c4e8854312d5074e3b8876f06de2e92068ccf9055a1ad404ec5fb110100d618980410f5607fa011c03508c6010418980e5014e2c54011809d02ca074c46585250862244204ec023006a3a8c038803508c605941898041013a19a414483d507ba3a1454b409d806a010458a8a24804700d40208b1500462c9c3348c9f0b822892011c03508c60594020831301ca029c58a80d103a602740208313006a118c0b281d3162a0cfc01181da83a706a40e9800c83b70104189803501ca029c58a88bb03b619a46a941db8c1a3812011c0d1002a1d2c3a485c5004609a422982bc81a3170c00385c6806b0c4c02081e70cc219a418182ef01820cfc0ed8377048a00d42188afd059603440d981ef00b60f7c20681f705aa1142110c4a30b25076e11081db03ef0bbc06180c103ce19a4181833f021a0c4c020874b06660a4413a81f711e206a402d8035081a11bc5b8433399d20ecc2198361067a085c10f805b006a103460541db8442079c33482ef0cc2030c06086670626010436b81db006a0ccc0d48f531e9a0e140e98ce90e9628842ca84cb0b5a32820edc33f05de079c33483030cc2010400a843105aa11442068e9300b606cc478878903b50cfe18980ab02d62fea16acf5307fa124425c847e84430bbc06180c10626010416a83330862114476982208573286452f8a1284430c4c15c8bfb02d6088215cc3130156034415c4333806a06a40e98ce90866114426a8fce85ab0bbc06180c10626010416a80d102d60ccc6748221081a00d40d481d2866701c41998015081a076c478805a866728cc01a42d585de079c3308f4d0cd2030c189804117f602ac15c840d200606a40e98ce90e96288465085ad05a90bbe0f38669062601041778bd91b690c0e003802285df079c3348313008205940a98bfb01560bbc2238a2504c23dba177c151057219a41779003081a11442708a2485df054415c81530cd2198400a82d514490b7627984f113bd0b56270845109de1782122c1a906ee3be20f3c3130082079c03780c30c1a091400a8e06848b0c4c0f3816517f602ac061804100de36cc13481b300b6138446541e783ce0c4c02080a7015603441679003048a115421880ca859f00540d483291622003406584331c090916801840d1d26016c14b824485733a4c0fa805a84e711bc1fe4245952e08ae038806d052207fc57283de84433a4c765805a83cf0c4c02082cd03ce07fc1eb8bfa83cf0c4c5fd8313059e079c0d482cd091201040b8816507b2039402081db00e209dc5ef8a7d0a46))) (q (q (ReplayFast.packedGroup 6 0x2540334013802602ba086c01302190046008810c81970044065419b86be26fa0c4ca370ea202fe320898a8153318c36186b7001a1d2414587470cbe347418c819b02da02a40208f62816327e44e6857105520b9413a40a99b6a01b415181891d55003635f800d0e8e02a434980b1144626944fc89910ae20aa4173875f193629da058c271062e076c1c3831704e20e3405887470152318c35f86930f5a05bc05f86c30d821adc73a8bbd07ca30cc1508d3b04ce3e2c3484387862e0e34058874701521b0c63186c10d7e1adc34980bf1cea105c5628758817f02fc511431784e201141c680b10e8e318c0b5831706720f8c0958ce718c10ce63d68c6084e302c43a3865d04e2066c63042718cba02c43a380a90e9235fc3d6816281631adc3a386bf015200343498a1d0162288c49e891312b626944fc8991139a06bc2b8863d055206ec1ca8d650726387404f86e7187d02c635b86bf01521d1c50e800d144626944fc8991139a15c44bc80b0831f27ac4d589811a1e26f2054c7470152063c3ff86c1132a010c1b5800d0d86318c35f86930e9209c41e3838d070e0ce410e86ff01f2003c7d386130c1e21ec26d8458878f288c4e689f9132225dc4f680b9039624142b882e119361d7a17fc63d147909c60c786c1132a1f1a054c18f0ffe1b044ca836b0d86318c35b830b164620c45cf82cd0c2606ac05486ff0f5a019c19e83390d0e09c43a483fd085e27820c7c6c318c61b0435f86b7031e367c41887ff0e9240f4749892303561eb46bf41ab87d20f1c1f1418f8ffe1afc35b811d861640f207fc53d151502fe4dc89771322269417f80a111f50036003800d1942001c0148a20801b003400389ed000e00a47b6400d8d861594631902b0b4a00342b1847901fe019a056c4ab0c55003601486c30aca02fc0038c630d821afc35b86932056169480a8e410d0e158c00686ff024204742f187b3015a06ac0c781b108cd063e0c78f8702ae3a7427541ab83563ff2056c5e30f66248c2f080ad08ce0c4c5fd4467944628845d08a1d137226941a588fb0c7214341e740bf805202fc0038a20817f001c76c8c63020202fc2dd812f0ac502fe6318101157e1b0c35f85c308ce019c028812d017d119e2e184770ad2048c084805b08ce019a26ec1710bc1131e39f875f0a0a180a1f0c4a307c60f84094824900b5111e6f484a30ee10f1e1358ea88703109427c85f3195a192a188c51b15d10be61b087f111fa3aa41f442c98552067c62c42c187420f8a153caf1058109d65868b2e801328745818a0f00123b720ffc12b04960b241c041c98f3e112a0abc27503b1054e17c8a4506aa07fc46d40538df61bf40074005800a198c029874912dd014e0ab8053000a198c33280450f3a1d240b883171676072438e81530e3d0a7e2c68aba85130e3c2ee415798820012029c053000a198c3a488c313c1047e787888080a71d2408f80050cc6014a08fc447000a199401482dd02ae198c294811e8387269450789b9139a0fac4c8415793c626ac4cc89bd07d6260208fc9d3132e26a44bf83eb1375014e6c989e0800b047c0ab8ae30f3a014c3b9837b1d06364435c844719523c3c3a38749000a0b743a2883d0b7d047e3ce82a702ae1ae43ce80531b221d1c7418ca9088e1dcc7878749000a0b743a2883d15c60dec6b4811e8133026403340538e8e055c36884470d722c943a48289088e055c35c86d1164a29ac3a480530e562b8c096812300a21b3c3ce81c3059a3654185829f00e236cc4f041c385ba070c26389e08387365c0e183c70eb505d61d283e4812f26e415589a480a7055c571812d0da2111c35c8b2500a21b3c3a4817500a6035c188868913c20054021841b161d014e3ce81750e76055c3688a6b0e92111c35c8b2515c604a409180510d9e1a4c14480530e921d1c04b874d0e0e2a145a342898f3a0a244f0417582ae1b443a484470d722c94571879d02ea13744f0474d8e921d1c04b865707d201ac6cb8b468caf1d1c01d44dd82ae1b445358749088e1ae45928ae302460144349879d09ba0a2402980d706220054021843b08a9014e3a482dd0e8e131c19c838d00a62692263cf0f19521d1441e8d7f098e16fa144c2891afd05d63a3805109de00543ad80d70075055e3ce876f0ee2195c02c866f0b1a126c0ba815716aa09b20bac79d02ea0f443ad4175825e09b40ba83808caf1d1c3ce8771105e058a223c6c90cae1e74223472382e21ebc1f446cb8cb21b2a19dc29507460f9a075cac910fe1d8c2a9834101d60cea2e3c4a300a2171a20bc41705411c7638e8ba48e3f05c46c58ea68e3b0de471841838bee22040c186288c0f1e9c3bb42218ee608843b8437f86fe181a38dcd8f086e01440a346f5815631f2379c6150822016a36ac79f028e1aac1bf80828d9b1d1c50e46c7853e1cda362c6c506fa0dfc04186b48d8b1e4435546b5974a35b2355c7710ee61b545d246818b661a02188c3111d311aa61f183e904d60a82344c30f05991a062da800e8c8f1ea4445461b8de61bd4007460d8a4e182c50245f1998a1d7a215c6310dce308c38641058bfa1c240828991095e192451e406f90aa236c71b8dd3085501ae037806a80a7283c4c882e700a50c7e333831e80a70aa4031805314ed17761588cb11679166634684c30d1d16460aa800e83c3) (ReplayFast.packedGroup 6 0x139c30e80070386217c3458f97142509a6378868d11c2196c6d64163800e2b240b141df908230dc33d81de8423153c27e817b11d5079e1c681e19906061a0efcc1d065d076e11c8eb502a5070e0148ac906961d1c6ab89f8832f1994694875a82e7017407b41638eba079c5ad415b95920d2c6ab414b9592052c5ad41538bfe33320a5c5710785051e14a87af02e21c8c1f380511d01047602c80550b2d04161fe809881db00344c883011441037621684b1096a154206bc2b70fd901a640581a4807713842098458802f20b435f83af0c2a217c209840f00e235ec06e400d8e92309c7ee80170f5228740068a0f0f3e288c35387ad139a264431b843d0b92244c01d8893111e2374457810507dd00ee00680170f521e7c3d68153134a26442e4843d141e288c50e86a70c6e17ac5b48c810c06064401d876106821d5201dc991143a27341428a230d4e18dc4ad8913127a237446f88b30fa201a438a81050dd2121c01f886f10e21f9c3df815b06b20bb41df4017801a283c2f5803b0cc6287400480d7134a1c6c51186a701da0c2c3a489ed002e0eac1588029035e27e469185710fda236c3b2888d0682377c5b4401786162c8c1b082f9149a005c3bf40ed8076198c50e800d141e035c4d280090e36288c35389910396273481e82ed03b6078437181910eae40dc6d182cb0256299410f8a23001228744c88a0f0c6e17ac01489f901da15c44bb88910f92029c1ff841f04e503b6176828514461a9c31b85eb12b624f44fc81af0ae213044488e1d11b6237c2048403056a2dec3e88d05032d035e01d86630012003415d80ed02a600a42e180d681db00ec3318009182a28740068a0f1322288c26c814a807700ec20c80ed1349003632e800d07a6188c01d400d8cba1e7c3d687a91446002400686150c2e104c0148191207a02c44d289951a4103b60768325028e04740a5ca2305760024688800d0cba0f4c30b87ad005206440584147800a170c00440ed857603b451180050f3e00a400483d3182a035a076c75d028e03b481e41478756264419c83d3141e136450e811d8cc6191a06ec68d0d1e130c23d40d7835e070a01dc7470eb6035c06e814700750376014874901ae037426d84e10eb603b43a38009207a00ec1b58d951b3a1c146d8868b10be115206bc14b0d260374270875b01da1d1c06b831b0e9231d40b1800d00521b7408e83c70486093c52e41638dae1b8402a824d0486093c168903d066e0eb40a6833d1e96238c0368095122a043206bc0510086037426d80ed06361d240b184550876035c582800d0d562ac206bc01500a2035a0b1c16300a2005420780d781ae13546d382d082c7058c36a84ee82c71384277800d005228442cb414b8e8e052c3ad40dd8eb61d1c0b185e701ba1d240b9814b829600ea0b1c75b03be36543a3816283bf2c9c3a48db283930164251826c81db1ea4331875b01da052c32b40ed89ce1ea433180430e9205ca013c2a90fd900263a483b3004e269450b800911b617cc1084069943a2d4c4e640278012237445288db0fa62dec489893d142e2874307874913da17cc118894913ba26441d880ed144629845078029152205dc5b4863113f2348c230822f02f60ad40134009942e002401481c9035e01a41d88fdc80d3285c50e8069132107265028a1d1b7a288a034cb1f1f7a01a41d5400984d200a451181af0856077c00481c90cbe08fa004c42b142e28742dc89a50c1a0aa4004460d943a10ac2dc8669163d16e603482d513ba19a42dc41df835e10ac4fc8a17143a183c0ef89dd0e9227b430681c90daa025c2f9863b08a1077e0ef83b1134a01a411f460d93da285c5078a1d0d2a183c325442b942e2874307842b0e9227b43068a0f0d2a184c325442b942e2874307862f0c92283c34a874913da10ac334864b96162772215ca17141e17b450e869513220b2421589a48c93183462d462388322692309c5ed062a264420c864905922692134ca17143a1a5c134875e8c1f1b343a3813484d315c413445ef919a227448b45c38f3e09122d0c34b16310d6e1ad8ca51a01167e1bb81ab059515962cf85a10fd5142602c86d31bfd054e51189cd141e28740a9899086df1ba441242898d4e373a0d4c571102903960e5828880731d741b7875d0b861d741b7852b0a11002e2188433008200e407280e7014e059c0d48b11001507a62b281e88b871d1c0f445a98f5e0a742738e3484cb15dc132458d89761be427386710e6915a626f85688a131d2c28445698f321ed22b2c74706dd0276159809c8a13279434e89e28a0b1a043c5417582d205d2275cedb09761a02264c2a905d60d745f383ce88bf05c43d7845e89570d546ab44678c7a10be53b874110f910ae3cf85ee882f1d0431182de854706641518cf88817139c1c343d58e8e1d2c4d5852b13690e1e3338b9286331bc46ec858f174a384c21b4279853a139c33383ed0e7a1ae436486d115c62c942d4816f0992312c1f28279001d0c5e0da8ba485cb1d2c4dc42af855e027c16242a38e7e1d0c284428b9be633040c3427588161442138c79b1809081e15887c10f7a1fac65d8206832701340c941618e8205820f5c5eb0855022600e808883b717ac0f541098be60f5207ec6310ca1019e07e80668207040c03340a5814a019a053c0a700cd02be0848066812b)) (q (ReplayFast.packedGroup 6 0x1a041f685a9053a1bdc007816902ea01442f2413d853a04f20adc65b1019052e2d482790d9e2aea09ec3131c01047e1b38af50b8e1dc2054c0a912b5046e3c8844a80cf019c02d40ed8f22074a068c31319ad031632d8aee81631c746c540a98e962c7200bc82d01521afc30a83af002e3e2a054c0c50fb902461208ba4810f00041808cda80bb05a42ed861b1e6900a6165830d1f3d009e01385770aea1f8a013c7630ebe0d6435887e2801b3dbc004c00d18ba3f7418a866907622734511805d06aa00a404382ad13f200246ab88d50162009c0c885eb141e02a430b405d98ba00347ee8669134a0c3c3ad87a9001219d43ff8a0f143a18c41d88a230d4e17ac3a489ed122624f44ad8029055a27e402e857115461fb4448875f01fa0ad41598409080623743e088b310d215940f584650be1021e62e800d0f52065a02ec88d11aa18143b081910682341a000c82901a200040768c4f00ba20a41a582ab01a200040e18a211322046c08f8195068e31840ad8a1d127a007c0a5887f1592021c04887df09fa220409e85710ec904f60ef8d88812315343d782bb0aea1d9424281af192e15442cd854111822772043c8290696034400081c31442264408d8a0f02b6287408f8191159227e404380910afe1d92048c6a302fe285a043c11f003e20a406881c3144200044c8834702961f6c1a582ab01da0b0c0ca893d1872027c44085f5189901760e180d114420004414834b055603b4161811f132206541a3811b127a007c0ad814b159227346f98763091e04646c480910bf2264a000c0d10386288415d81dd030a0004043901f02e500060c281dd01a2047c00f814b10822b241a582ab140a2acc6f987630472123c3e281db0ff6220409e805d000205ec1c5408781a2070c51082bb123a0344414834b05560b0c0f080d102b628740438a0f0cb60d2c08f819110520aac161809b0f5e0a74123408781a20d2c08f81910386056c50e882905560b0c0f3808701361ebc14e8185029606840cc819b042225dc123c1710626117c0b181f915ca054407142118556070c068811f02b62874414834b05860644510854b053a199c42881e083cf20a41a582ab058603440ad8a1d10820cb41c6845f03c302844bb419b83ba24f400f888f0c5e0c0c32d866713f2283c4ee87b90b2a101452c418581a2070c510882915920d2c15d8763123a321209ecac906961d8c08f8841030e2bec0bd854f00b9024608f801f159237cc1a58763091e08e40a587db055630e4440405d823e2b246f9823906961d8c247814b003e1f8c41087df10121f143fd88410556069459f820d012203dc02e813d042105fe35b896882e70aac0a5811f003e2b241a587631be6123c0ed888110520c2a0b1c1710e46137c5fe873b17fe014438c411f90520aac1a582c71592047a0adc1c302b60344510415b82b605cc00f8ac91be61a9c1a58763091e211c5f1814b108220a4155895d069a1f8c3fb8819101607840b182c306020694000817b1a91058e564895d06961d8c6f988410556141c04f888101ee04f40b141738696034441482bb123a2e120b1c18715f605cc0c240d1829621044148ac906961d74155800701a2058c6f98763091e0cbc0bf8c2b154a0b0c64282390f8a1f8c3fd88210336079c5f181e1010e091c6ab80f6848f01741c8821199a2061a0f3cd5713e507861a582ab065a23ac12e8cd082ff0d2c3b1875d05fa066a0b1c1c303c2058c3cd884115920d2c3ae82ab064a05fc3a5826914260ba44b982110746113434086fb03ce1a4c3b2856b16590846171879b057605c41f383e3048e0e24097821105cf1a042f1421185220b9c4c6417f8e960aac0e181e1000e08444148aa5000e070c0f089f513d213e4155888102fe034450c890b126e052c43f884115920d2c2ca831b0eca08e43568453183a0cb423f855286370c6c0f0c74b000e056c29589de823f14343b140d182c6001c0a5882915920d2c15587091be61d8c349848f03c2047c33a86a500720cbc19c8c2b058632142eb804f114e03441ad8d5712550d6e1558507013e31cc44040d18d4a123c28380d086731e5c15d82e317420a7432d85690e6a1be400783a51ad50cbe564834b0ec60c6e00381c3094d081e19d868083c32b246f9800703860cbc18d81e114261a940e1814b10820d2c155838f030e2bec104820683c30cbc5648df30d261bc40f0431b865e0c6c564834b0ec637cc2478709029620a415582fd110230ac642835b167232b46c4432f86962b243b180070eba066a0efc5fb0d4a077a18dc007063626fc27c874b13790c6e564834b0ec6001c0e188290556129c17e830b8a0e0b0a15bc5eb13c509ce49b890b1481081e4508841126e242c4fa8c3701e203cc60e82070d460422134c007042327d44f484f919590786420838f03c1047e00381c3029621044148ac906960aac1348273007227c44988903140e0adc3b28aa50aea15dc0d087df0422047a139c1630f2e070c42086f103ce1d2c282827309760a54273858d05f30c4c2a142738de21e5c019850501ea0cea134c1630f2e070c414834b057609cc0c88b8504d20ade1758a1284e7058c3cb8273074a0e8c00786810ad2137c147c3cd0bcd09ce0b1879704e6239c019878b0dee128430b879702d20a3a139c1630b5e16cc34086f90976) (ReplayFast.packedGroup 6 0x11d403342f7873a0bda2c6c6b1042115fe2708c04857f181415f87608acb0a74391454b8a96277a2a7c9c504d9152e1e9852b13e9152605d833a8a8f0e54181453f8e96289a29cc5f7061d0cd619a81c70dce0ff218dc7ef0635148e2288b8c89fb13e45c644f789e632b2271c983000e26421dfc1d107260b6a045c8cf0fa22314528839501160eea09cc70b06de0ee409c83be89bb354410f44d9860a19040e5875114a62de20efc17103bd08d635782350ec113567398c87062e20b2262c313180109de14e8cec83b3003c26f85ad1db5004e009825682af075c0ec815704ee257a261c021003a1442027c03f009e21d2260c55d049112d604f80a3078d12c6163840c890f283c50b89411439121628d82de880f199c271845886230c4416f43a395e6141203dc74b0f261dcc3b88693096a01ec1d183a101a626d45098a190dca17cc00389f50ad6242c20389e909f21f943f788a51106121a1d1c3a101a615841d18a13143217cc00389f50c161a045058a29153613cc4ec8e090fca136c20f88a5016a116c7f0407b8f2612145d2874b1cf201ea242c79307c2280425889a1061212144b944b194021e4c1f0800713ea284c50c84f3055234f425844b5982a29ba258c53f131a0c4c4b944ad92e6148c5c644a7892a24d2089cd8f02262fb2251cabb0c0d12863678776891f05542624487839a05da242c533171911fe1868eca863b1e2418e446f87a6287a22ac25701c10ebe1d7861c88a71e9c56e444f92da14e44f1444b86d62a1221dca1305d62672217c4ff128510ae5108ab7141d0a0637482808833034c3f6440d8d4a1a8c0f34407940227a4510859d000e27d200ccba1003226320d8c1b119e5047e3c983a1023d0ff63a088c514a20bd40e3816104c60b9a1f7ca7703c10f4e3a38008879b2a8c528842e878f0c2c0f34197880e2a7c3018239076106566ce814c8153065c0ca40278152009a139c0a904e50dbe0cb80a906dd064e0548192857b02a415e406f815201ba0e3c1970152071a044c197015202221e1c1970152349a1d8c0a920110eb605485d6874b065c42e4391832e02a440b438b832e1d9a1c4c0a9032e234a1c2c0a90a8d0dce054819719750d6e0cb80a915050d3605484f6868f065c27e4143832e050a0b0c19702c10cee0548aa08673065c61c432f832e1f0a001c19700050c9e0cb87bc863702a40cb8c24862b065c0548c2c861f065c3e0430b832e1eea181c197015228fa173c19701521faa163c0a9032e1f9a138c19701521f82134c0a90f89088605487e2809f02a4027421f81521f7a108c0a90f7d079e05487da83c3065c3dc41db832e02a442641cd832e02a459541c380b232f208ec11d141506be1788b72823b17ac075c9b51392078c4c640d3856226d2058c309039a0b1c0a3817100461d3c05885a50606087c749821104421fd416682cb01a606ac22a85d9070a40aa058c309039a0b1c0a380b103b604741b081c30f3603ac2e7821104d103ae16380b1039a0c240a3811d06c2070c3cd817103b6008c0f084e1062a15242f087510b3616b4463800f073a0f7c4fc8a23035e12b411e80ea83c30b1c05881cd0612051c08e836103861e6c0ed898704d1051e0b881471b1504760e682c70162076c0f38e93023a09c410881c30f3609a20e1c0b102e2008c18481e1038509c62e685d3038504761638171039a008c184811d0c5e13fc173830a823b076c0e682c7016205c45558a2303ce3a4c01183090ea20c6c187859b09ba0474138431b8636288a0f3c2c7016207340b881db00460c242708aab1446079c2f0859b062a1d44187831b895a0f3a18ac4ff08260c2a187c8c710fe26444fc89b9035e12b42a982b1064e3e6a0f3c1db039a0b1c058817109c22aac51180590e9e008c184856b093e0c2c1e783410d523994108866d0d0a079a185c62f09fe0ca42278431040d0bf63cc833a85cf0ca42078206858f0734160c74b194109c674c805a8443001c0e681db00460c243a7841f0862079c10383030651081e053825701c5079e27f85ef0ea1073601183091cae001c103837701621e4c0e682210ee205ac0f3420783b6395c3a782071449099e3cc800706120d8456383a1055a2fdc0b2810d0022029c166423d84ce08f2103c023061205c43cd820704920b0446383411d262b2427082710ad61d8c7ac42c1800e1aa40d581e707c604743c482e6855b0d8416041cd8f4a07341104279802a3932134c9f914462874507857111910926295898111da279a123c26707bd076e17a81da843f13842c185e0842305c418482cb059a06e40d880a71246103421884e107fa12542f042078f3605c410388c083cf0fa412486a883c3047435441db804614ac29e8981130a05c40ed81df1321070e0b883090bc6070c60285ad09c2003c749837283bf1e6c2d785e283b7008c29e8985016205c429589810612051c4c8800715561e6c08e84e11d261aa20a3c4e71db6051c24040b182e2008c18487a70162167a0e9c1711b15066e2e08928832f065c0cd8926838716c41a4419b8e9624f20ccc1911bf1065e49e8747198506561598a548207087c10b810301f211bc02d418580da0532002c6b90f4a1dc40028a2115761e9435c86f115121a2a0bfc6671b5902a64ad80a90e8e255a0bac277006905ce33384e71726)))) (q (q (q (ReplayFast.packedGroup 6 0x12b62d3854a894f16942a544998b0e152a241c5850a9511e62c1854a88ef11dc2a5447188f2152a0c9c4710a950126024819280170c3400543ef8e820fba235c0bd0a91058e3d7816285bb102c48b40eb81d60a3a003c00705b904ee31d813a873f007425a4185873e06120e4c49b03910f0e3d3871c804300841e143b1803e0ec21d2c0210749113e675800882e71e640b9444786ee111a1f0c05107c1052e3d3814a82a708e40a9444d8d861c5a21dcfbf043510e677e827a88573f5408e425984b20eaa212c91d0011107656782528833407c004440b92760022202cba10591095e2af854a83031a0c2a5402f830200ba04cc25701310f4e1e9843a88030f4c241401987a6006203ec3d300f90fee1e9842a80f70f4c03d43d787a610621dbc3d30959034e1e980d284e70f4c13943a787a6323a005c3d300150e0e1e984ca86470f4c278431f87a60c7a15cc3d305710c861e986de83e30f4c0f8431987a61132152c3d305490c461e98f4485fb0f4c7ae42f987a60c8a16cc3d30f650b261e9898c85270f4c500428f87a6242a13dc3d31391094e1e98a1284370f4c50c41d787a627620cbc3d313d105261e989a0828b0f4c4b9412587a619ca090c3d30cd504761e98a0a82170f4c514402787a6009c53740eb8a5623e2047c5510aaa04fc04740e589e60f4c08e40c989f2387203bc6370591009e1e985c70de2001c23587970e9600cc06485ad0a0a009c4e489a7138626f415885eb0c6613e44408535106a22644dd84e7070e15744be81cb0621009e37885c70f2e1d2c019810b019216b4282800708d603ac01389b713d628341c784f905e217ac03b80e509ce0e1c4c74027804e03ae1e986f10b8e1e5c3a58033021603242d68505000e11ac4f489b5141613e41c785eb00ee102c07540278de2171c3a580c90b5a19d43cb850504a6001c235870905e2048446388cd04f6223c564889d11de26ac4d784f90bd618cc0cb84e7070e25ec0e5887d1902134c25b86ef004e22aa090c2f10baa2dd4149862f176e0a32085c797063103261e9838d00661e5c3a585c7000e11ac06483a7063201dc273810b01a627a44e489b5141613e42f5888101d620d41fd81af12e5042e37885c70f2e00cc1c680c9074e0c6403b84e7021618bc31987330e7628344d789c30d2609f417883d682171bc42e3879700660e3406483a7063201dc273874b000e11ac08588ef136e26ac4d389af09f20bc42f58b750062231c46688c51592220444e82b3056a04843af8d150d261ac40f387330616199c214897b05b21362090c38d01920e9c019810b0f2e1d2c4d583190b8e048403b410b8b8e1e5c019838d01920e9c18c807709ce1d2c0858499028a3e6c2b589811b1a0e1c340410b8b8e1e5c019838d01920e9c18c80770e96001c23584f9021604862b581d707a60204003846b09f2139c1c687970bd2177c67f81491d5e1a0409283871d020c8c349844f0baa231c090888f1b960b4a0ebc4e70f2e17a42ef816d0d022fbc740410b89ce0ac40eb89c30bd6220441a810b035e157453b897c83af0ac427382f116e628342f580e51b6e263c4ba81af8cce156203bc74b0cea01da0a2c9eb035e26f203bc3d3000e11ac4b780cd0b9205140eb890b01a627a44ec89c9136a287c50584f90c6a0d142f585dd03ca22043f687ef03a2073c05e80bb10a62234421840506560cb4077821b0ffa079c03b822d076d086e40c830b19a210020ebc28d03ae0ecc0cb41d7856e17ac1c14197832e14d44d4851d19b5065e24c8d42828b3d941e988bd000e11ac48580d313d227644e489b5143e282c27c84250c6a0d1417685eb11021fb43f78899111a210c5748405065a073c077819681030f4c7458081139103263cb85b309be177c01987970b6613446c984df019204a42f340c98de2001c253859680670f4c019878701920fd43a58f448243231452888c719522f6c0a240c987a60324019856109be1bc43cb87870b8e19c4147873a820b0f4c7cc40c98066158426f87970f0e0a742b48bef02de179a019c3d30b8e1e5c378874b0066141407a85b30b6a0a5417e83e503ae1a443458935043601441ba8d79024203240828543064104160e9841c81930f4c064832103a613b2064c797062605cc06484390209075e1e987970de2141401980f505fa16cc2e3874b000e0be435d868708f6155c00a81d70626150e0b9854285f30f4c14a879709761cd427382f90ce1171e1e98a710f2e1bc435b874b020613b22e1c74b07a63c72033c0670d19026605280988b8305040ed45b98f3614122d6c797074512261e98fc2833712240cd86f9001d079615881e481b303644f1459d800e11aa0c5c18b0e61166e0298d4c8af30aac07887ef0af10eae1d589b48013002451043c788c211741e341998332185a216c6270c5617d4216427184e2221a16ec74b05b906f61b082d1059a0c1c0de454b8a961d2c4fc44cf832206cc5278ba5168104ee26786e70e1903de1c783430552231c4628829108229441a988f517320b0c6af832d013e04ec07b88810ff213d418744a3900e069213dc8cf0fa2231452888c710820e3c158834517322ae419581c504f511d627386590e7511ae3a5854a873b337c251421d8f5e2fc425140c5853a0312081c4e70cb21cca033c68b043a085c081800f08d6) (ReplayFast.packedGroup 6 0xd2c2ce884511be355a077c63b01e203bc0798211043e0dbc5e1830f0bea108431241758256086c0eb863b08de05241d58001115e0d2c212859d05520a3c6f9813b11b605d41458fa50382097c12a8bb2838303cc078834b05ce05fc2fb854a82eb04ac0a483ab08de37cc46a883f11b6086c00088af03ae04ec31d8899069610942ce82a9051e00d400c81dd08020ed416b839707320ae416382e7104605d447580f302fe17dc27e83d682ff0d1c664830e82eb080c34686e3176608b4143415582e2032c17b815506c607d20aac17103d2038c0c98e75014a016a071d001001e12d412b40cb88ee150c24240718f4e33b43bb82971749019e083861b00cd01860ba817e802712cc009403585d6006420082e3006a0a4414e820100c201c4149840100320bac14882e3006a0a74100853a80e30c64200801905d60a440a482a905c600d4215829d0e4601443d7807108be05c410081d70d26337c39485e900b6055426f872501c62b940fc81c10196129c27985eb0c6a32ca18cc2e300320bac01a829108020a741008320819303240cb424d853a2b8c3d284b0840301043338ddb049a0802175c46d075a0522148c291084902f605e80bb04e50a46095829105d3075c15fc74b03a10a461718401003200d42128a71008205c43cd807102621d2c60a84fb01cd04c60b881310dad08ae4478ac9057d04c63d380710db6127420240a5820216ec09880a508e213c201ac03502570bac041c54d1349004e0208463010603a40078013025608aa01ac0350849020e0618462806b100401a831902920ba40a2801905c6020c149874b0acd020e0b8879b07ce0f84148800f0d020d2201ac6930032100425684250b3a153417582a905d20514041846f006a16cc0b8879b00e215c41bd878b071a0e841d5834b0eca235441f832b0406098426b84b90d221b721bdc5b30df612f455885e480e30a5c1278cec806b1534175846f04360a4c01a81d70a5e2e3201ac54d05d60ba40a282a90802167400c86610ada13cc0208bc911ba22cc03880351c3a09f4293861f032e133421984568107020c1bd807a8967010433084db17f62c9c5f244b186f61312256c01908020a7432d84250f321bdc39d84df14e112160f4842788ee0d9e2568256843b1ebc55d837b06ce2b8c14f84e51ed23a042c8821c81cf039c25985e2802737ac0094175827a199c14e8174880b1e9c5d285e8871718f431c82c886030aec180840486f304d450e426d8906095a057c0af09d9035e58484e70cb2153a02cc0d70715015602c80550a3907a623c849900b507462948196818b1ebc0624095821a0252076c0ed0b4d040e08384b509d903b60e885930d26040c23780ed0011040e08180088333139c5b541038abe00e42c986930f2e1d2c0cb81990dc6040c0f1419983a2157c2c987970e96065c01c82530d2606641548149161207a43cb83a1148e0d841338d3f004a0edc6e887831752040a0f4c2a902921a4c0f4865903c507a64e2826d09ce078e29481d6833317cc3a5819709e613dc3f688351132209c0f1827b0332052458482c905da072c242862c833337e40cc819118fe075a0f1c74b032e0e84258845f0a5a05120e8c59304a60a3c34983ab01a607440f1837903d211bc004859d09e617cc3f68803104e221421384b1053a056c2b481490632168422f81448963167427987af059220ec32181d709ce040c25d86f70d02003c1fa816915560c42213c6eb0dda19dc2588946875b0ba40a2437983a2164c0f1869300122d2c11cc3790d69078e0e885930b4a158a0e8c25304f6162c20081d10ac6086c34d8699001217f41d5814906860e3c147859d09e617cc0f18e170a92177441380a3039e137441941d18b1610040a483ab04f6094c0e881e908de00242ce84f3000220d435285fd06860e3c1478d87173617cc0e78e170a92209c05183ad1bf107462c986930f460744241876e83a30eac13d858b02920d0c200838f01a6094c147869309e616b42f984f707ae15e42a487ef0bba226441380a3108607440e788330656064411c86790b8e1a7c300839f03ce189421382c68b8f2c1c08e45ad89e60eac13d8253059216ae2f981e28b17164c2c581e91186158a2c5c3ab04a61a4c2d685ab0b1516b62c9855f08de1b1400445ab84f617cc0f184f30b4f167400441998b3a0aa43a5819709f20e042f987ed0592209c32d8198875b069440483ac8b4b157c305846e8b2f0a4c2978196896303bc07884b085f30b3416881b705f1164e538800889a71d2c00440fb839603ea265c4d30995162e58482c88b131fdc047453b8a76075a2c3c45b04ad132e265805a8b0b043400880a68b071dc43b784cb1575159e29381968a6314c44c5865513ad158e129821b0d2a04722afc2530d2e086a2acc0391b9d155e30a861d0cc223822aac4db04c115363a589990a5605221fec0bd07f9152e2798d1f1aad0bb617882ed0591038e18983e90256038a2a4c2ab0f6d122e387848b0e25012e0b684990bc101260258048811f1d0c04742ef88320bba033cded00cd111e3c984468a87015459a451d8a9a165a282c54d0b2500462a68010821b1534086447b8a9a11ea278c5670a9513b62b1854a815f02bc2a5447388e6152a269c58b0a950406080854a820f041c2a544cb8b12152a25ac5ab0a95)) (q (ReplayFast.packedGroup 6 0x230c042821b0216065c3728b7d12322a4c28585170399004600b8a710f22230c1bf80108123005c048809594e21e4403a4093893e101a048c085002e232c21c83b30f22230c36282f106fe00441ea82b10a56278c62a89e71a8228d2042c74b002d01d6089858f1b1d00461fc87910b3a0db43b98ba5048612946d5833d0752004404a406d8f96193a02bc53d0c6627ea026c5ed0d4206743024017802e3182023c6bf0ede2abc097868d0d160904544805a807f0db43b84029860a30f200bc009002e395c01488c3009a00fc4e689a5141e13cc6c989b907d6011c4c8403f91861ae43d18d93155e1dbc02b8ba3007e2e92035c68f08f6092c1e540578f46376404884368053395c2898017005235a402689cd142e26e417884f3056216ac2f987ed0e8a26442ee81e5104e21140e780470bfa230c4d28343166603c417d85490656021410284a30fe5011e00b87a30a8227742a284e70cce25dc1f880410862002c22c841b09de011a026c7a30906129c07740479746128201fc24b0b321a3c1e5847a8053364c00bc009007e35a400b8ca900523e6c4c84029802e00fc10e8029001a011c35f8661172a01d441684490c2a0d045d1876b03fe06442078227024e01347df8639174e2692026c04108a9005e10e8029007e011c00b862f0cc2077c3a888c514a216fa023c03f047e011c65480191226273450e8a17137226942f98e5f146e13cc07b4047843a00a4006803f00e602040238a1d142e26e427982b11cbd011e0db80730cc2120c25384ed01de00943b482f8807f00a410e80470d7e086401f85210b360134065805700da321a02bce7306e2104c284801113fd011e10e800d0052015c096804703bd015e02b806b001a00a410e8661143a285c4d28a370552231c27b8483094e0834276810101262cc203ac775062e185a035c21d001a00a40238057943a285c4c883791e45011e1b6866100e606dc17c802515b20cf4542806b15be011c0c6800f03f60544292844508fa343430c404d8d7e19845d784d4807f1afc1ec868d174a155c03a8c86805300244e682f1139a00a44dc8a0f001a042c3a888c514a2233444e88c705622d24059803f0bd62bac20f85251c72129a01fc03f001a042c3a888c514a200a44dc8b991692283c50e85bf0bd61b9c4dc82b11226231452888c71082220427a84f3069a0e1424184a7041a13b409980b7134a064c790897700ae07e402d4029941e17ac01f800d0456042c3a888cd113a2874014887d1322231c44785eb09e622041548545134a25dc1b684cf0e4d00a6507821d007e00340858a1d0456144c21e8751119a227407e85eb09e6244c46787d1118e17244408d5b05520acc4d2804d072a00a44c8828509b204dc1de402986da231c44784cf0051013637384f3119a22cc463887f10ee223c1b7815d009a0c9c2b984030aa60444288404d858e012402680e280db3a345d2404f8916013a024c303058e084415e840916f900fe10e843d0b9200342898009142e287450786450d2a17b402484190ea2121c46684091166227409a870d0c4a07ac01f4049939a00240068513043a10f415d82f1143a04d450b8a0f0bda1a5400486450ea22d4424383fb118e23340bc888f116622740248a750c4a07ac0d1865303ed00fe0fb803f10c621ca00ac36d174a120c252806d002a029c0c240e390de038a10cc36d15f22e9410b8194809f013c38940e3857a00fc1c8871481971afc06584830432038c0c98e728457129c241820d09da064c0808e731471087616a89dc8433120c3ba420d894e09b20c2cdd7004a3432078c0f112c9057e07e8839077d057613885a2821b0ee41dd815d02bd031e80389b280db084c06381850021005600a8d0d021a01b45f48184840711cc1b341f986fa11fa0efc2ed0aba09ea0afc15f0721074615482c4837f0e4c2a3412b8c6a1f3a077c76f0ee6093c12b84ed151206fa02ec47903d23a4c14d86bd00ba0fa201ac57108d1006609688cb025610040778019006a16a40eb81d1025b1d2c21240f3843a117a077c12b00121d2c07982e30802006417580ef0256002446580e78b3a01040b8879b17f6077c0738db5025a14742da84e104c1077e0b88bfb03be04b40f741f189e6165413a41ef8082383c23140f388020064175803501de01c4538842480e31e9c038829f180a138455d40ef884a04ac07780f3038314ec14940f3806a10041758019047201c2060cb8d0e9616741d087e901e60f8c1f386810dc639d422880c10bd604740e081ef0c3903be212812b08de075c10d803505d6100417180ef074207e421581f10d4e080c10c81710f361d2c1f383e304fa0d0407986e31765080e095846f043607e421586a703e210940eb814907a60e9c115889904031d2c118819683f3109407784010b3a04ac0eb821b02920aa401a82eb00320b8c31d81f907a617cc372852283f30e843f481f90b8605c43cd868107ce0f8c0f78e75018218720fcc1d70e96065c079805302ca07040fac52f052507063f483a10f361a041f18e7502eb030430a40f38fd20e842dc859681df04ac23781490756000444c84250b3a075c10d828f006a18ec0ba80ed0d5a1abc34b80ef03821b8c346820301e623aa0e0c3ab000222641a582a9178603cc4758afb041a097416b83991036108c18140f38756) (ReplayFast.packedGroup 6 0x16c5cc81b5053207142db4135801215044ee812f1cad04c60008ce2825f1ebc2538d8d025e126436c412f8f5e129c6c68199053607a2096c6410c7e25fa02ac13f0aa10016002805481cf0014073412b800a1472093c005031d047e002835e823700141774119800a30a2089c00514c104460028d1a81fb001448740f7800a0b6207ac00508dd03ce00289ca81e300144d140ef800a286a074c00513b5039600289ea81b300144c74093800a26da03ec6b30b1901e63598761046e181203ac1e7078e206403c403f8d5a15d44a1401182de0042019c03300ea0474004821b000a11bc2ce85eb0d4e0524002803f08dd018e279806280eb01d40498019006601d42ce80910ae223240be40758066269400c8a0f021601f403b403f855200d2019c03311961d2c00480490067006403a8149023a03642ce802701da094c154803f059200cc0028149004e0aa4076846f0b3a13cc2f58173054a24ba01fc027055203b42ce84f30bd6067c01f40e38a1a140c68f8b2e81b301d400440a386ba16040518a68815f0d741e7811919a501d603a80271e1e1674279854d015e15c401c82288197066c740800e815f01d4048c74b00e1019e0808bef00cd01d650780751fbd0216002872080eb18cc4d28f9f00ee01d403ec5eb12261d44463888f15920a8c50a8cfb12ba079c19c857c80ef0014511407588020c041fa83f1027a123c22f4071800a1222030c0051b71011e2738d8d0bd203d4240403f8fda2234413850f0c11005e3a58310802b095c23880ae80230d94048400580220194305804700e2004403287a7002e01d40308005043600fc12982c9002a0eac2798fbc80e301944618016808f019400b88c3008d005e0088065182a005c023811d000a01f407682530012134c0388196802f00440328c15002e04741d3808501da0524279800500ee0b2200bc085000a032c00b89910e96332a065ca0f01271d2c7a440178106005c50b874b0e59005e15480050602005a03dc09306450196465874b18c101261608a26802f13cc0cf864d0bda0192002c011000a182c06c4005802e012400880d90296230c0028f65032d001600b801101b2052c02480cb000a34bc08f8ca91eca04740768253006704ac0eb400580220014019807b1f3d032e00b801101b2052c2ce8d2e80f700443d2807a810b00443d280ca80f705c40798276802f005c02480110c16232a038c04700c2052415480190b3a13e410d86e50bd600440428e090fca1d1465988990852224c55e840917861c041cf82c3068201ea030c04700220ddc03d40178092232c0238049032e005c076811d0436094c3728b0b03ae01c403040178092005c46540d98092232a030c3110093004402487a501c6093403080d90ba2038c00880490f4a093403080d90381038e19180d9809203640088171049a0c4c1e1839c81b30124008814b0705032e2c186d115c6132c58d409185ee0f92024c74b0012011e00880910f26011c06c80cb01c6012418840d980220244023844715520c1c06c81c300b503660088091008e37a418381a6808f0044023860b0195011e048817d0122032c00b8f0f008e153407183b305521fb4446852b01b1038e3a58090808f024406580170e96011a065c53f01210256184816b015603a2048c0911941024e05885d0812300443058011182a15144bb854113ba01c44c88011016226941548a0f143a285c34a889480e300440388c150261012618481710b3d011e0088f65008e0c4200ac0110f4e005457a4047826201c201fc0110906114a00bcc15002100562c78011182a1e9c00a803e8023005c0088049008e1e3c5b383dd0d9204bc0498d9301222e440cc82e8812729c400b40918092005c0238b6707ba04bc364878f0022364c5c881990449011e00b8a710092004400b859d0f221aac0488ba3008e024c13d809107560e3c00b8011003215342ce82530be61d2c0714093802e29c404a80490022005c2ce87910d562e8c023801700220064049854c812b005c53880918092046c00b406b8e2219fa023c6bf008e35b435a86fb048201aa024c017009229c2042c2a909ed018e2ca85391101012600b859d012213cc08e827b051e00442a680190552012433a8027010a086c08583ab02be17ac3f687ef071e0d0c446882710860b0c5c2832b06a6027c668838910320af2024c0170022153404882a900321674279811d04f603b412983a709ee04ac3f687e5106a075c4468827114a0efc0318353012a0424164874b04f60a3c00b80110a9a065c1888c710092086c6c980cb09ce06ba071c343055213cc147819703ca152428c850d063502560d083511065024600b80110a9a024401380850e9610e41d9852b13560adc73089e68123005c3a58095002232a478780170a9a10047b283b3062202442738881106a032c0d7902e8197005c2d988fe812b004400b854d0802364c049c74b01230ecc154852b13ca397c4f340858f220912008c01700221b145384011802e0254048811d002e167427980ed04a60e9c00883ab01a603941eb88030fca04ac4568885114a075c042832305260104186856d01961e3c74186f501261412065c11d051e086c08586e515261c342e581cc810b005c2ce809109e60e9c129801101a61f944528803110a13dc44c83d7111a0eac076811d051e))) (q (q (ReplayFast.packedGroup 6 0x420080138c720312008c0090076000420080330bfa01dc4d28a1d1226273431c8e6306aa0aa446388cd118a233c04583cf174e02bc56488b3113a29443e8884714860efc3568011043e08445e18809060606940e580ad1a11004621f8139022a0842000c019002601a42ce803b04360524041874b032e13e4154800104a632b469e8899059208040eb801d06210006041806900020e84019874b0f3600ec029831102e2017c0308681054200441f2812506ca39d4631817480c31bf4579401182e21e6c2ce8681054215542f182610022126c095405f8026052415483a10f3600ec10d81710626034400e836503ae318c31d80c08003004c1d580010105010e5e1805e8003004c0a482ab01ea0d2c034874b032e16742b8852d028a000441a803b04360a3c2a58d5715da010c2fa85f711b6235404f8327107e021c164838b039629dc1cb839906de0182043c5f700260a3c2fa830b100a0c9c07a8149000222bc01d821b03ba00740f0815303ae08bc09d8373030d020e465874b00d3004c0044061906e1f4c6f3805f88d618aa029c36317d5012e253818080870aac1a58a68803f072c46388c5038e220452886e707fa0b7a009c01300c200ec00980ef01e203f41da801f0602036451b88c514a2012c19280430e960aa408d80e4809700ec00980ef01e2007c1808a3701b203f4049807705563e6c1cc874b066a0392021c01300ed007e0098049003e039403b801d01d1007e08880138032004c041401d8626039a009c013022e00cc2fe8043009201a405b852b146e231c56488470c7200fc1328829003a0844424821f076a172419288c514a2233444e87cd116627b41548bc30b2a0d1c72f80a513ca014c099801f0396119c315839b00be2f74046804b010d007e10f830f0442202c0d282ae803b007400f81d0816f012408b801300861b8c372852b014b27b44f2879b07420e8a043c30304fe013a034c59d1cae004e02481170e9601a4289832500860ed431c8a37007e231c46688c5159222cc3e6889d14a2211c1328013132208cc48981cb04220aa416d884910c205041cd81db00be2f74046862b009610b2009ca37118e2b241328847118a2944466889d105218e401f874b006617f40ee891305521654043897700263f7a043c2a9042218e404380b680d3012425381170b3a0c9402183b50c7228dc46688c5113a294403489910466072c1548f9b016605040ed82cf0c5501a60218a37118e2b2442388c514a2233444e88290c72012425381170b3a00cc2fe81dd12260aa42648107014a25dc2e2826f025e08840438068820f167401d83791efe285c2f98106825f211c137895d0421045e08b80828237072c7cd81c70b82379a08bc117008628dc09888c6822f010c51b88c700020b9205dc103084e003a052c31302e205543618c6303d20d940524013862605c400940438076267c08b83010312231452888cd113a010c192898b0c82231c48383b5143a16743a582a903963e6c4f385951bce071c28d80bb0a2a05041318183061e212c1cd41178076331c0248033007610ec18981711972004e330801303dd04463a58076816f088410f880b034a07cc1874087839e2f0c16f80b706dd012e2208712808726cc4c58641010d00ee00c811101ea012c152803b004e03b4129854d055216742f98043032e13e44974111808601c401d859d004e1534025804308720d54154872d01c717cc2a5404b8076153401980430096065c465859d09f2009c12982a9195a20d404b81450a6e04440eb81730591025e01382530b3a01440eb83810592196c04b404b8096010c01d80e186223d94028c1710f32139c0e983f509d601442d986810ac232fa04bc29d08be0c4c0b185608097289c021c74b0077002472b804300963184019809700ee26944e6835501c601dc27386590ae20f3c2a2864112ee26442d88167018601042f080050076323407040978086012c03b89a5139a0d5404b80e393ba18fc062c571079d025e03b89a5139a0d540258c61006615c425583cf11b619044158991012e285c08d85f30552038a04bc65909ce1adc09e861b1d421a2c39b800f097e07b422b40439cae00cc630804b012e3f7c09a86590f5e04bc062813f0086051c08b8e7507a219ba09fc12f0cb2139c3d78457007610cc095800f052a004208bc7af07ea05c42748480818b04bc3d780c5053a0fb4095816f022e004209ac1690f5e139c2d885e6812f00247ef8033026a15ac0258077134a26e404b834b15da152c0c885f3142e04f632c8b00826b3f7c72b89a500663184097804b00ee26e404b89cd145a00042b8854b16e620d4310833e825f139c3d78d8b0bbe05bc24086d9052a0662074c53501d1012e025800882230aa407d4107959222843af867d0ad6161a025c13518c200cc0978e57139a26946308033094e04f441a88c70a821d442a2802913ba18bc4bb899109ce012c1f880410db210cc01d805b053206d439b831f038a36bc6c38107071a044209ec4a700ee26944e68ac9165e15ac2768067142e20a44d2811b0552141c656412f825e395a09bc52b0c822602097c12f0706129c3d781711db6178c27284df03d239d417b8cdc826b31840198077001226944dc8001106a231c2a089dd09ce196409a82fd139a14ac01489ed1322129c020804b0076) (ReplayFast.packedGroup 6 0x2046cfa70001022e7498000810f0dac000408586520002041cb21000101f61ba800080f702ac000407985a20002036c3690001019e1b0800080c706e4000405d835a0002026c1b30001011e0db8000808b0c1c000403b861a000201cc3090001007e005874b00e2002c013859d003a007c2ae80390ae210ba00fc00b003e1d2c01f8f64803f007c08c80298e96002a00fc00b004e00742ce80391b7e01b446d400b80ee3f7c000800b003a001419280730aba3284273801f122626444e681cb09e615c43208029079e250c46388cd06b21a4c295887f113a27b401d8a17195a3ca420686770b1100ee000865900e611340ab803b0d96011c4fe861b00b603e404c403b80021adc308844d0d8d007e65080050016196400f804503d200ea022c0010cb21b2c4e2836b00b604040558dd103a9002e03b8fdf001600740028325087a01142ae8913141e102c22789cd118e233427985710a562b2443f889d1a2a250c6e986b100fa0b7413488610bd61fec06e888107e6023a010ca0f1592223c01c8a171242131c2f6804d013a356c010403b80760002022cca1001600742ae8913141e102c4c8844f139a231c466852b111e2b2444e89ed1ba6129c16e81cb0bd6320420f83fb142a149425b8211016606fc26c403b80ce00ea005cfdf194214ac00589ec807713c405d8193089500b62538256803b00ec0428001000a0d8402e872f005a0074058853100c63d9402280310ae2150403d8942808b00041b0872f008a0c24092807880c70004184800506c2017416681b1014e261c00e817108f2040c10182f7001e091c69f405d800a00b402e806300ff000418483610b3a2b1c1d08d3f149a08f416983df015605942c24063800202c47ef405d80020014011836100ba0e842e8879b01a1017602e8000805b018c01d8045000200141b085d11eca05c43d7802d09d2030c0ec4063800200141848361004615942e84005800a01fc031874b006d01fe002807f127e01fc002803b04b501fe03180170002008c1128063800a015c002807f00c624fa03fc00100c60014058825a80f70bd44bf4079800205c42268329012a081c63186f280c7000400281fd00bb008c7ef400b80020fc4333800a80af0bc44e640478cb22eea019c923000100c665c8697083900be2bb8ece803f2714000400d852a11d2002c03300ba00c4000843d000a011c031800d0b3a0334039802f076609244638ac901d6331c0938057035225f4158801e80af00140238057146e23343e688c7159223bc4d3897b0c72374c137851f039608d4034c2110fad015e4d980c700ae262a031c005001a167408580470ea2231c56485710ab5011e023805d844a0032023c00d0076005a020cad50001006672686150926006201fc79709ce199c1f88041070e11641fb868107890016002803381220032002c031000200fc317800500c600040068005006600fc02e862f00e6011c09b405d807e00cc002800d004e0172031c21502590176000800d0b3a017403985d080bb19044bd897d13120d1415880e2807f00fc01840598002196c10a405785623e6a01fc00d044a00040198005001a009c32c8073007e011c006859d09e61cb421c8b75118e01fc656404789ce1e5c2ce85af06662b0c0e48129025500fe000800500e600cc3a888c514a203fa01dc0b1000100160068027006600ec3cb80050c5e13fc14684e717261a0431984e70f2e009c01c89af1386373c1a288df0fa2179c0ac80df07750016006801719b60034013803300763c3c01c859d007e0014279807f110100163cb85af09a2001201fcac9007e0962002c5af0f2e009c2ce84e71b1a2b0c0028b2502ce032a01fc9431b9e047a01dc00d0b3a015c01c87511286231c2b78ac9138215644d64033801a00743a580e080630c44017c74b001b0004017800d137235a41588f9b132215042a289dd00e625da017cfdf000202c47cf402d9916000200ccf8b04f21052009c2cb000100360068a0f00ee004c6b489b9139a17ac31983450562152c3a888c7118a233c018888f159221046ad8a510fa201e459f832b065a00bc59e4013941e007448989b90bd618cc00982b10ea200e435388c7143a220427980190706000425387af02e20c2402e85e28033000425380390f5e139c09a80470bce00641ed805c803b01ec00040138bd618cc3a888c7111e285400940198d2600e430d8738802718cc3a888c7111e17ac5648079118a1d84733834f0806079c263805880230aec000c03b000200442ce854d0802004c07a828f04f60a9410d82a9006617f425585710a96028c46d88dd11be06ec15385f50bee20dc45987d1013e02840bf830b064e200440287f30032007431e862103c20b6c6f38b37072a00b42938e3c803b17dc01f81a507de00746b2403f9c6e256400ec6e7037d006635686af073d004e009801d00e1004e008854d007e0d5400084010b3a004c01f80190a2600442a68355000210042ce803b120e12ac2b885450552236c1e781bb0a9620dc04f85f50bee188419382db1bce1fcc1ca802c807f000420080330bfa00442a6859d007603cc4e388f30c7228dc154803f118e02bc43b8ac9108e087c42d811f00c6150404f81f080c31b9434b8177103e2f0c105405f8bd6347c144401d8e96004200cc03b002216742a68cc706aa)) (q (ReplayFast.packedGroup 6 0x74349800b00521d2c0cb80070592072c0ef838b0dc61b9c374868b08b6005400988370fa60d6c1708741056611ac3144013800a005c00e800d0052167400581df04f6220c037801306dd0056002801d002e003437486e70d5a1abc00581df07160b2413d8395037e0b1c10887d51ba6006c46d88130a3d004600b80050006002c13d804701261984020807305c602c46088693028a0ffc014859d000e15c43af88db10f220dc288809b019e02345a483aa8013005c0008005001a094c2af800b147609ea001c001003a001400b800d001609ec08e800902161a9c2f5859d00220c942b8803511221d7c15a82b30806102446d88dd11aa0cbc00187d31166229401e8859104221b40f5827300261194372828300c1004e00b857109e601544a340118002001400b800d003a00242ce811d0d4e042c005827b0756034c1448345071e140402f88db11ba23541e48b7b0fa622cc41f8a9d03d60cac0bd8314801f0844027814309521542005c0290016003c00b8001001a001412985f30abe167400a82c9071613f400c400f802e0014000800b04a617cc2af80290b3a042c016819709f2003c3cd801905920044022801300ce0e84057891f024203440c6818b0055006600680050dca17cc69e887d01a622641d080af114215ea009c02d004900460008005002e0034014859d005a065c27c810b023a002c12986e50be6157c1d580d307ae1fbc0358c5911aa228c1048205005e02d422e8010801f00140cb829313c2009c29980230289002e00080050052007c005802d032e003c0eb81250a6e02840a28039010a004c3cd8171015600cc3608018802700140fa400f91960c443cd803902e202ac007807d0116104c2bf849518c60eba007c0010356004a005c005003e0b240e580290b3a04742f5874b032e13e4005814505e602e40078030801700340008005002e00a42ce801f023a17ac3a581970ae213e4353838b00fe00e406983d718b223540c8800b0ec9009e0068017000a00040cb811d0d4e1674149856f0a6603240a2807f01a5007e00280290e96007a012c023062100560008005002e157c04180d3006900360008005043500060168311000a0054014859d005a065c27c80650f2e003413d802704a6009416485ab075600040f1402580b200560028029005a065c032800d004e04740828015007e0c4200ac017000a00742ce857109f209ec12985f301da0b2431b81df0396005446d8b7b106e1f4c3f7891b103e2a9c31482b50566100c05e833b072a0b8200ac75f002d00360028029004e1e6400a8065006e034c0518067013e0e8405783b7004a02b40488ba9001a088a01bc005002a02941648065005200b40cb859d004e094c27b8097106a03ec0a24015800a00a401382530be61674016819709f20194082805102e6051416480b903960bcc00a8031800a0eac0698cb11bf500b63a58029800a002200fc1970622001401181e2803b00141474017800a03d200ac067013e0e8401280af149a01e2007c067013e0e840128053177a02ca002c00f000a005a007c0051f3d002e1a08012800b002c3a5800500ed002e038800580160054002801d005215c401b89428017002c007810a802b001400e800b019a007c2ae84c1118e233456487cd01d6005435686af199610e42a080219ba6008200fc01f000a01cc7b24029800a167472b401f800a00543538f48802b00140058cc6800b00540058005001f0cc40398030800b00140058049002a007c00e80290aba250c3a8856b118e2b243b083410ae21674253800f005a13b407b85e3092e0404053805b01b6018c03c4029803e005400e80b700e60d043b084431a6d007e005801f005200c631c80be80531d2c2a08005003a002c02480150d26003c066801f0aba15c41e78751119a1f3427988c710ee130c11d80290d5a00c41ac821f0fb2006c28f8990806300744e6402980162872010c0690a3d007e002800b002a1a4c01d804700e6029c047861d08223e2c04c8da50061003e2ce84a701ee003c23c81e9010e029c031831d011a053406a82130a4a18741fb8098801f129c01684ed0206178c2ef8101092212e404380a700b6003c06d8063041e02541284015802a007c3a5800b021600742b88020803f1d2c0058ad0802b001400e800b0092007c2ce810b002a008602b8942802b002c024859d0216007407b84a7000a15ac2c0802d0206178c2ef816d091a124425c808700b6003c10783371dbe09ac4e68b75118e00a400a802109c5005600a805d0b7900a601d804d1c75007e2ce86930226012c10b806d0329002e00e80050016009c00f807500521e5c3a580e5000203a203dc429015101d6002801f00b2002c013801d00521e5c000812d00e9000627380010d961b64043807b02da02b42f481231a1901d600580290f2e1d2c1d98027003a007c02c855d0b3a1d4446388cd113a03ac4508ac9000a0c947b284390e5a000440f809d0be632b434986d9056a1d7c3b0810f0aea0d5c03a40298052289a000c0d7000102de397800080e701cc00040b3837a0002058ca31000102be69f8000815b374400040ab855a0002053c987000102960ad80008147099c00040a1889a000204fcac70001026605380008047008c000401180220ec204ac3c10001024e381800081231e0c000408f9bea) (q (ReplayFast.packedGroup 3 0x13cc2b880350ebe0ad415988db11ba237c43c88a50fa2042405a846108ba0c9c1d281bf0a2238dc044810c800f00140068017003a10f4005827b00220b241c581df039600a42ce874b0ae2065c003875f11b6237441b87d311660bfc0a78281095e003c1738161006a01ec314400f800a002c13d83950869001e00280290e96065c2968005002e003400e82c90716002c0ef80290e96232c2e486ad0d5e065c003859d04f6004c00783cd11aa203c010400f801a001400e81cb001609ec1428393001e20dc3e9887d0c56010c20b400f800a005c00e800d001609ec1c98571110622c446d87131ba6003a009c005001a) (ReplayFast.packedGroup 1 0x2800103ae0afc01440018002001400b800d003a000c2fe800b04f610f4003855f04a600242f982c900e6051404080290b3a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466004 : (runProg 6 (evenMask 217) (s2466004,get4 s2466004 0) p2466004).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h27 h42 h44 h51 h58 h61 h63 h64 h106 h123
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u91 := (R u27 Z1322 27)
  have u108 := (R u44 Z2223 44)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466004 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3471,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1003,Z4144,Z1003,Z1003⟩,Z1696,Z2554⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3735,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1172,(R u6 Z1912 6),(R Z2725 u61 61)⟩,⟨⟨Z616,Z3926,Z616,Z616⟩,Z1390,(R u44 (R u42 Z2119 42) 44),(R Z2854 u115 115)⟩,⟨⟨(R u1 Z804 1),Z4038,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1528,(R u42 Z2348 42),Z3247⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3524,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z1051 u69 69),(R Z4166 u63 63),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u51 Z1749 51),(R u51 Z2598 51)⟩,⟨⟨(R u42 Z437 42),Z3803,(R u42 Z437 42),(R u42 Z437 42)⟩,Z1212,(R u70 Z1950 70),Z2760⟩,⟨⟨(R u70 Z667 70),Z3952,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1425 u91 91),(R u123 Z2215 123),Z2892⟩,⟨⟨Z863,Z4060,Z863,Z863⟩,Z1564,Z2395,Z3303⟩⟩,⟨⟨⟨Z187,Z3591,Z187,Z187⟩,(R u70 Z1091 70),Z1806,(R u51 Z2656 51)⟩,⟨⟨Z504,Z3841,Z504,Z504⟩,(R Z1291 u58 58),(R u71 Z1999 71),Z2785⟩,⟨⟨(R u7 Z703 7),Z3980,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1481,(R u44 (R u42 Z2237 42) 44),(R u57 Z2927 57)⟩,⟨⟨Z896,Z4094,Z896,Z896⟩,Z1614,Z2425,Z3321⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3644,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1127 7),Z1869,Z2689⟩,⟨⟨(R Z575 u108 108),Z3881,(R Z575 u108 108),(R Z575 u108 108)⟩,(R (R u27 Z1347 27) u59 59),Z2048,Z2805⟩,⟨⟨Z761,Z4016,Z761,Z761⟩,Z1508,(R Z2324 u105 105),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z973,Z4124,Z973,Z973⟩,Z1635,(R Z2483 u108 108),Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3491,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1022,Z4149,Z1022,Z1022⟩,(R u42 Z1710 42),(R Z2566 u58 58)⟩,⟨⟨(R u1 Z376 1),Z3756,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1187,(R u6 Z1920 6),Z2742⟩,⟨⟨Z625,Z3932,Z625,Z625⟩,Z1413,(R u42 Z2126 42),Z2859⟩,⟨⟨(R u65 Z821 65),Z4043,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1532,Z2363,Z3257⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3564,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1056 u69 69),(R u51 Z1760 51),(R (R u51 Z2618 51) u59 59)⟩,⟨⟨Z453,Z3823,Z453,Z453⟩,(R u57 (R u27 Z1220 27) 57),(R u7 Z1962 7),Z2765⟩,⟨⟨(R u70 Z674 70),Z3960,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1433,(R u44 (R u42 Z2225 42) 44),Z2899⟩,⟨⟨Z873,Z4078,Z873,Z873⟩,Z1576,Z2411,Z3307⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3608,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u70 Z1099 70),Z1837,Z2660⟩,⟨⟨(R Z525 u91 91),Z3860,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1312,(R u71 Z2004 71),Z2790⟩,⟨⟨(R u71 Z721 71),Z3989,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1487,(R u44 Z2242 44),(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨(R u51 Z905 51),Z4099,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1619,Z2435,Z3331⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3665,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1142 71),Z1880,Z2693⟩,⟨⟨(R Z579 u108 108),Z3904,(R Z579 u108 108),(R Z579 u108 108)⟩,(R u27 Z1378 27),Z2059,(R u51 Z2813 51)⟩,⟨⟨Z775,Z4022,Z775,Z775⟩,Z1512,(R (R Z2328 u105 105) u125 125),Z3199⟩,⟨⟨Z981,Z4129,Z981,Z981⟩,Z1639,(R Z2487 u108 108),Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3509,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1034,Z4158,Z1034,Z1034⟩,Z1725,Z2583⟩,⟨⟨(R u1 Z386 1),Z3778,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1194,(R u70 Z1935 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u6 Z638 6),Z3936,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1417,(R (R u42 Z2142 42) u58 58),(R Z2883 u64 64)⟩,⟨⟨Z845,(R Z4047 u63 63),Z845,Z845⟩,Z1537,(R Z2376 u106 106),Z3293⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3570,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1067 6),Z1774,(R u51 Z2648 51)⟩,⟨⟨(R Z473 u106 106),Z3828,(R Z473 u106 106),(R Z473 u106 106)⟩,(R u57 (R u27 Z1229 27) 57),(R u7 Z1971 7),Z2770⟩,⟨⟨Z682,Z3969,Z682,Z682⟩,Z1457,(R u44 Z2229 44),Z2904⟩,⟨⟨Z880,Z4085,Z880,Z880⟩,(R Z1585 u91 91),Z2415,Z3311⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3614,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1105,(R Z1847 u108 108),Z2664⟩,⟨⟨Z554,Z3866,Z554,Z554⟩,(R (R Z1320 u89 89) u122 122),Z2028,Z2794⟩,⟨⟨(R u71 Z729 71),Z3997,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1492,(R Z2297 u61 61),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R u51 (R u27 Z916 27) 51),Z4105,(R u51 (R u27 Z916 27) 51),(R u51 (R u27 Z916 27) 51)⟩,Z1624,Z2465,Z3339⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3690,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1150 71),Z1886,(R Z2697 u115 115)⟩,⟨⟨Z596,Z3912,Z596,Z596⟩,(R u27 Z1382 27),(R u57 (R u42 Z2067 42) 57),Z2834⟩,⟨⟨Z784,Z4028,Z784,Z784⟩,Z1517,(R u42 Z2335 42),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z994,Z4135,Z994,Z994⟩,(R u1 Z1649 1),(R u57 Z2497 57),Z3390⟩⟩⟩,⟨⟨⟨⟨Z35,Z3517,Z35,Z35⟩,⟨Z1041,Z4162,Z1041,Z1041⟩,(R Z1743 u106 106),(R Z2590 u113 113)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3786,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1202,(R u70 Z1944 70),Z2756⟩,⟨⟨(R u6 Z651 6),Z3942,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1421,(R u44 Z2177 44),Z2887⟩,⟨⟨Z854,Z4053,Z854,Z854⟩,(R u27 Z1546 27),(R Z2381 u106 106),Z3299⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3577,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1076 6),(R Z1797 u115 115),(R u51 Z2652 51)⟩,⟨⟨(R u27 Z484 27),Z3835,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u57 Z1235 57),(R u71 Z1988 71),Z2781⟩,⟨⟨(R u7 Z694 7),Z3974,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1477 u89 89) u125 125),(R u44 Z2233 44),Z2909⟩,⟨⟨Z889,(R Z4089 u63 63),Z889,Z889⟩,(R Z1609 u64 64),Z2420,Z3317⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3620,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1118 7),(R Z1851 u108 108),Z2685⟩,⟨⟨Z561,Z3875,Z561,Z561⟩,(R u27 Z1336 27),Z2040,Z2801⟩,⟨⟨Z739,Z4010,Z739,Z739⟩,Z1497,Z2306,Z3096⟩,⟨⟨(R (R Z949 u91 91) u115 115),Z4110,(R (R Z949 u91 91) u115 115),(R (R Z949 u91 91) u115 115)⟩,Z1629,Z2475,Z3353⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3710,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1156 71),Z1895,Z2704⟩,⟨⟨Z609,Z3919,Z609,Z609⟩,Z1386,(R u57 Z2076 57),Z2841⟩,⟨⟨(R u1 Z795 1),Z4032,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1522,(R u42 Z2341 42),(R u123 Z3242 123)⟩,⟨⟨Z999,(R Z4139 u63 63),Z999,Z999⟩,(R u65 Z1673 65),(R u57 Z2505 57),Z3445⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3477,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1004,Z4145,Z1004,Z1004⟩,(R u42 Z1701 42),(R Z2562 u58 58)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3737,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1178,(R u6 Z1914 6),(R Z2726 u61 61)⟩,⟨⟨Z618,Z3929,Z618,Z618⟩,Z1391,(R u44 (R u42 Z2121 42) 44),(R Z2855 u115 115)⟩,⟨⟨(R u1 Z806 1),Z4039,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1529,Z2357,(R u123 Z3254 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3545,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1053 u69 69),(R Z4167 u63 63),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u51 Z1752 51),(R u51 Z2610 51)⟩,⟨⟨(R u42 Z440 42),Z3805,(R u42 Z440 42),(R u42 Z440 42)⟩,Z1213,(R u70 Z1951 70),Z2761⟩,⟨⟨(R u70 Z668 70),Z3954,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1426 u91 91),(R u123 Z2216 123),Z2896⟩,⟨⟨Z866,Z4061,Z866,Z866⟩,Z1569,(R Z2407 u63 63),Z3304⟩⟩,⟨⟨⟨Z188,Z3593,Z188,Z188⟩,(R u70 Z1093 70),Z1828,(R u51 Z2657 51)⟩,⟨⟨Z507,Z3854,Z507,Z507⟩,(R Z1292 u58 58),(R u71 Z2000 71),Z2786⟩,⟨⟨(R u7 Z706 7),Z3982,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1482,(R u44 (R u42 Z2238 42) 44),(R u57 Z2928 57)⟩,⟨⟨Z897,Z4095,Z897,Z897⟩,Z1616,Z2430,Z3325⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3645,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1129 7),(R Z1874 u5 5),Z2690⟩,⟨⟨(R Z576 u108 108),Z3896,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1375,Z2049,Z2806⟩,⟨⟨Z769,Z4018,Z769,Z769⟩,Z1509,(R (R Z2325 u105 105) u125 125),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z975,Z4125,Z975,Z975⟩,Z1636,(R Z2484 u108 108),Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3495,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1025 u5 5),Z4150,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1716,(R Z2567 u58 58)⟩,⟨⟨(R u1 Z379 1),Z3763,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1190,(R u6 Z1921 6),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R Z627 u69 69),Z3933,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1414,(R u44 (R u42 Z2128 42) 44),Z2863⟩,⟨⟨(R u65 Z824 65),Z4044,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1533,Z2365,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3566,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1057,(R u51 Z1763 51),(R (R u51 Z2619 51) u59 59)⟩,⟨⟨Z459,Z3824,Z459,Z459⟩,(R u57 Z1223 57),(R u7 Z1965 7),Z2766⟩,⟨⟨(R u70 Z676 70),Z3961,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1450 u61 61),(R u44 (R u42 Z2226 42) 44),Z2901⟩,⟨⟨Z875,Z4080,Z875,Z875⟩,(R Z1581 u91 91),Z2412,Z3308⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3609,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1100 70),Z1841,Z2661⟩,⟨⟨(R Z526 u91 91),Z3861,(R Z526 u91 91),(R Z526 u91 91)⟩,(R (R Z1317 u89 89) u122 122),Z2005,Z2791⟩,⟨⟨(R u71 Z723 71),Z3992,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1488,(R u44 Z2243 44),(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨(R u51 (R u27 Z907 27) 51),Z4100,(R u51 (R u27 Z907 27) 51),(R u51 (R u27 Z907 27) 51)⟩,Z1620,(R u44 Z2440 44),Z3333⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3668,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1144 71),Z1881,(R Z2694 u115 115)⟩,⟨⟨Z580,Z3906,Z580,Z580⟩,(R u27 Z1379 27),Z2060,(R u51 Z2818 51)⟩,⟨⟨Z777,Z4024,Z777,Z777⟩,Z1513,Z2329,Z3200⟩,⟨⟨Z988,Z4130,Z988,Z988⟩,Z1640,(R u57 (R u51 Z2490 51) 57),Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3510,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1035,Z4159,Z1035,Z1035⟩,Z1731,Z2586⟩,⟨⟨(R u65 Z396 65),Z3780,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1196,(R u70 Z1938 70),Z2753⟩,⟨⟨(R u6 Z642 6),(R Z3937 u63 63),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1418,Z2170,(R Z2884 u64 64)⟩,⟨⟨Z846,Z4049,Z846,Z846⟩,(R u27 Z1539 27),(R Z2377 u106 106),Z3294⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3572,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1069 6),Z1777,(R u51 Z2649 51)⟩,⟨⟨Z474,Z3829,Z474,Z474⟩,(R u57 (R u27 Z1231 27) 57),(R u7 Z1974 7),Z2771⟩,⟨⟨Z686,Z3970,Z686,Z686⟩,Z1462,(R u44 Z2230 44),Z2906⟩,⟨⟨Z882,Z4086,Z882,Z882⟩,(R Z1586 u91 91),Z2416,Z3312⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3615,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1110,Z1848,Z2665⟩,⟨⟨Z555,Z3868,Z555,Z555⟩,(R Z1321 u122 122),Z2033,Z2796⟩,⟨⟨(R u71 Z730 71),Z4000,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1493,(R Z2299 u61 61),(R u123 Z3083 123)⟩,⟨⟨Z925,Z4106,Z925,Z925⟩,Z1625,Z2469,Z3341⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3691,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1152 71),Z1889,(R Z2698 u115 115)⟩,⟨⟨Z599,Z3913,Z599,Z599⟩,(R u27 Z1383 27),(R u57 (R u42 Z2070 42) 57),Z2835⟩,⟨⟨Z786,Z4029,Z786,Z786⟩,Z1518,(R u42 Z2336 42),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z996,Z4136,Z996,Z996⟩,(R u1 Z1653 1),(R u57 (R u51 Z2499 51) 57),Z3424⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3519,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1043,Z4163,Z1043,Z1043⟩,(R Z1744 u106 106),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z421,Z3787,Z421,Z421⟩,Z1204,(R u70 Z1946 70),Z2757⟩,⟨⟨(R u6 Z653 6),Z3944,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1422 u91 91),(R u44 Z2179 44),Z2888⟩,⟨⟨Z856,Z4056,Z856,Z856⟩,(R Z1558 u63 63),Z2382,Z3300⟩⟩,⟨⟨⟨Z141,Z3578,Z141,Z141⟩,(R u6 Z1077 6),(R Z1798 u115 115),(R u51 Z2653 51)⟩,⟨⟨(R u27 Z490 27),Z3837,(R u27 Z490 27),(R u27 Z490 27)⟩,Z1269,(R u71 Z1993 71),Z2782⟩,⟨⟨(R u7 Z697 7),Z3976,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1478 u125 125),(R u44 (R u42 Z2234 42) 44),Z2910⟩,⟨⟨Z892,Z4090,Z892,Z892⟩,(R Z1610 u64 64),Z2421,Z3318⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3635,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1122 7),Z1852,Z2686⟩,⟨⟨Z565,Z3876,Z565,Z565⟩,(R (R u27 Z1344 27) u59 59),Z2042,Z2802⟩,⟨⟨Z742,(R Z4013 u63 63),Z742,Z742⟩,Z1499,Z2311,(R (R Z3104 u108 108) u122 122)⟩,⟨⟨(R (R Z950 u91 91) u115 115),Z4111,(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,Z1630,Z2476,Z3372⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3713,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1158,(R Z1900 u69 69),Z2707⟩,⟨⟨Z610,Z3920,Z610,Z610⟩,Z1387,(R u57 Z2080 57),Z2846⟩,⟨⟨(R u1 Z798 1),Z4034,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1523,Z2343,(R u123 Z3243 123)⟩,⟨⟨Z1000,Z4140,Z1000,Z1000⟩,(R u65 Z1679 65),(R u57 Z2506 57),Z3446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3488,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1013,(R Z4146 u63 63),Z1013,Z1013⟩,Z1705,(R Z2563 u58 58)⟩,⟨⟨(R u1 Z370 1),Z3739,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1181,(R u6 Z1915 6),Z2729⟩,⟨⟨Z619,Z3930,Z619,Z619⟩,Z1393,(R u42 Z2122 42),(R Z2857 u115 115)⟩,⟨⟨(R u1 Z811 1),Z4040,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1530,Z2358,(R u123 Z3255 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3550,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1054 u69 69),(R u51 Z1754 51),(R (R u51 Z2615 51) u59 59)⟩,⟨⟨Z448,Z3806,Z448,Z448⟩,Z1214,Z1952,Z2762⟩,⟨⟨(R u70 Z670 70),Z3956,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1428,(R (R Z2218 u105 105) u108 108),Z2897⟩,⟨⟨Z868,(R Z4062 u63 63),Z868,Z868⟩,Z1570,Z2409,Z3305⟩⟩,⟨⟨⟨Z189,Z3596,Z189,Z189⟩,(R u70 Z1095 70),Z1829,Z2658⟩,⟨⟨(R Z521 u91 91),Z3858,(R Z521 u91 91),(R Z521 u91 91)⟩,(R Z1293 u58 58),(R u71 Z2002 71),Z2787⟩,⟨⟨(R u71 Z714 71),Z3984,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1485,(R u44 (R u42 Z2239 42) 44),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z898,Z4097,Z898,Z898⟩,Z1617,Z2432,Z3327⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3649,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1130 7),(R Z1875 u5 5),Z2691⟩,⟨⟨(R Z577 u108 108),Z3901,(R Z577 u108 108),(R Z577 u108 108)⟩,(R u27 Z1376 27),Z2051,(R u51 Z2807 51)⟩,⟨⟨Z771,Z4019,Z771,Z771⟩,Z1510,(R Z2326 u125 125),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z976,Z4127,Z976,Z976⟩,Z1637,Z2485,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3496,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1027 u5 5),Z4151,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1720,Z2579⟩,⟨⟨(R u1 Z383 1),Z3775,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1191,(R u6 Z1923 6),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z628 u69 69),Z3934,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1415,(R u44 (R u42 Z2130 42) 44),(R Z2880 u64 64)⟩,⟨⟨(R u65 Z830 65),Z4045,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1534,Z2369,Z3291⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3568,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1060 6),Z1768,(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R Z469 u106 106),Z3826,(R Z469 u106 106),(R Z469 u106 106)⟩,(R u57 Z1225 57),(R u7 Z1967 7),Z2767⟩,⟨⟨(R u70 Z677 70),Z3964,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1451 u61 61),(R u44 (R u42 Z2227 42) 44),Z2902⟩,⟨⟨Z876,Z4082,Z876,Z876⟩,(R Z1582 u91 91),Z2413,Z3309⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3610,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1102 70),Z1844,Z2662⟩,⟨⟨Z527,Z3862,Z527,Z527⟩,(R (R Z1318 u89 89) u122 122),Z2011,Z2792⟩,⟨⟨(R u71 Z726 71),Z3995,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1490,Z2276,(R u123 (R (R Z3050 u91 91) u115 115) 123)⟩,⟨⟨(R u51 Z911 51),(R Z4101 u63 63),(R u51 Z911 51),(R u51 Z911 51)⟩,Z1621,Z2463,Z3335⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3670,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1146 71),Z1883,(R Z2695 u115 115)⟩,⟨⟨Z583,Z3908,Z583,Z583⟩,(R u27 Z1380 27),Z2061,(R u51 Z2819 51)⟩,⟨⟨Z778,Z4025,Z778,Z778⟩,Z1514,(R u42 Z2330 42),Z3204⟩,⟨⟨Z989,(R Z4131 u63 63),Z989,Z989⟩,(R u1 Z1644 1),(R u57 Z2493 57),Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3512,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1037,Z4160,Z1037,Z1037⟩,(R Z1741 u106 106),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u65 Z399 65),Z3783,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1198,(R u70 Z1940 70),Z2754⟩,⟨⟨(R u6 Z648 6),(R Z3938 u63 63),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1419,(R u44 Z2174 44),(R Z2885 u64 64)⟩,⟨⟨Z847,Z4050,Z847,Z847⟩,(R u27 Z1540 27),(R Z2378 u106 106),Z3296⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3574,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1071 6),(R Z1795 u115 115),(R u51 Z2650 51)⟩,⟨⟨(R u27 Z477 27),Z3830,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u57 (R u27 Z1232 27) 57),(R u7 Z1976 7),Z2776⟩,⟨⟨(R u7 Z688 7),Z3972,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1468,(R u44 Z2231 44),Z2907⟩,⟨⟨Z884,Z4087,Z884,Z884⟩,Z1587,Z2418,Z3313⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3616,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1113 7),(R Z1849 u108 108),Z2667⟩,⟨⟨Z556,Z3873,Z556,Z556⟩,(R u27 Z1324 27),Z2038,Z2797⟩,⟨⟨(R u71 Z732 71),Z4001,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1494,(R Z2301 u61 61),(R u123 Z3085 123)⟩,⟨⟨(R Z945 u91 91),Z4108,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1626,Z2470,Z3351⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3696,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1153 71),Z1890,Z2700⟩,⟨⟨(R Z601 u5 5),Z3914,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u27 Z1384 27),(R u57 (R u42 Z2072 42) 57),Z2836⟩,⟨⟨Z789,Z4030,Z789,Z789⟩,Z1519,Z2337,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z997,Z4137,Z997,Z997⟩,(R u1 Z1655 1),(R u57 (R u51 Z2502 51) 57),Z3425⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3521,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1045,(R Z4164 u63 63),Z1045,Z1045⟩,(R Z1745 u106 106),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u42 Z428 42),Z3789,(R u42 Z428 42),(R u42 Z428 42)⟩,Z1207,(R u70 Z1947 70),Z2758⟩,⟨⟨(R u70 Z661 70),Z3946,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1423 u91 91),Z2185,Z2890⟩,⟨⟨Z858,Z4058,Z858,Z858⟩,Z1562,Z2383,Z3301⟩⟩,⟨⟨⟨Z161,Z3579,Z161,Z161⟩,(R u70 Z1086 70),Z1799,(R u51 Z2654 51)⟩,⟨⟨(R u27 Z493 27),Z3839,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1274,(R u71 Z1994 71),Z2783⟩,⟨⟨(R u7 Z700 7),(R Z3977 u63 63),(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1479 u89 89) u125 125),(R u44 (R u42 Z2235 42) 44),Z2911⟩,⟨⟨Z894,Z4092,Z894,Z894⟩,(R Z1612 u64 64),Z2422,Z3319⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3641,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1124 7),Z1860,Z2687⟩,⟨⟨Z570,Z3877,Z570,Z570⟩,(R (R u27 Z1345 27) u59 59),Z2043,Z2803⟩,⟨⟨Z745,(R Z4014 u63 63),Z745,Z745⟩,Z1500,Z2317,Z3158⟩,⟨⟨Z951,(R Z4112 u63 63),Z951,Z951⟩,Z1633,Z2481,Z3373⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3722,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1163,(R Z1901 u69 69),(R Z2721 u61 61)⟩,⟨⟨Z612,Z3924,Z612,Z612⟩,Z1388,(R u57 Z2081 57),Z2847⟩,⟨⟨(R u1 Z800 1),Z4035,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1525,Z2345,(R u123 Z3244 123)⟩,⟨⟨Z1001,Z4142,Z1001,Z1001⟩,(R (R Z1687 u105 105) u113 113),Z2541,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3489,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1019,Z4148,Z1019,Z1019⟩,(R u42 Z1707 42),(R Z2565 u58 58)⟩,⟨⟨(R u1 Z373 1),Z3754,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1184,(R u6 Z1918 6),Z2736⟩,⟨⟨Z622,Z3931,Z622,Z622⟩,Z1412,(R u42 Z2124 42),(R Z2858 u115 115)⟩,⟨⟨Z814,Z4041,Z814,Z814⟩,Z1531,Z2359,(R u123 Z3256 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3563,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1055 u69 69),(R u51 Z1758 51),(R (R u51 Z2616 51) u59 59)⟩,⟨⟨Z450,Z3817,Z450,Z450⟩,Z1215,Z1958,Z2764⟩,⟨⟨(R u70 Z673 70),Z3959,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1431,(R u44 (R u42 Z2224 42) 44),Z2898⟩,⟨⟨Z872,Z4077,Z872,Z872⟩,Z1575,Z2410,Z3306⟩⟩,⟨⟨⟨Z190,Z3602,Z190,Z190⟩,(R u70 Z1097 70),Z1831,Z2659⟩,⟨⟨(R Z524 u91 91),Z3859,(R Z524 u91 91),(R Z524 u91 91)⟩,(R Z1294 u58 58),(R u71 Z2003 71),Z2788⟩,⟨⟨(R u71 Z720 71),Z3987,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1486,(R u44 Z2240 44),(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨(R u51 Z902 51),Z4098,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1618,Z2433,Z3328⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3661,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1139 71),Z1879,Z2692⟩,⟨⟨(R Z578 u108 108),Z3902,(R Z578 u108 108),(R Z578 u108 108)⟩,(R u27 Z1377 27),Z2054,(R u51 Z2812 51)⟩,⟨⟨Z772,Z4020,Z772,Z772⟩,Z1511,(R (R Z2327 u105 105) u125 125),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z978,Z4128,Z978,Z978⟩,Z1638,(R Z2486 u108 108),Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3508,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1032,(R Z4152 u63 63),Z1032,Z1032⟩,Z1722,Z2580⟩,⟨⟨(R u1 Z385 1),Z3776,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1193,(R u6 Z1925 6),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z633,Z3935,Z633,Z633⟩,Z1416,(R u44 (R u42 Z2132 42) 44),(R Z2881 u64 64)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4046,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u27 Z1535 27),Z2371,Z3292⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3569,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1063 6),Z1773,Z2647⟩,⟨⟨(R Z472 u106 106),Z3827,(R Z472 u106 106),(R Z472 u106 106)⟩,(R u57 Z1226 57),(R u7 Z1968 7),Z2768⟩,⟨⟨(R u70 Z679 70),Z3966,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1453 u61 61),(R u44 Z2228 44),Z2903⟩,⟨⟨Z878,Z4083,Z878,Z878⟩,(R Z1583 u91 91),Z2414,Z3310⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3613,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1103 70),(R Z1846 u108 108),Z2663⟩,⟨⟨(R u44 Z531 44),Z3864,(R u44 Z531 44),(R u44 Z531 44)⟩,(R (R Z1319 u89 89) u122 122),Z2017,Z2793⟩,⟨⟨(R u71 Z727 71),Z3996,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1491,Z2283,Z3052⟩,⟨⟨(R u51 (R u27 Z913 27) 51),Z4103,(R u51 (R u27 Z913 27) 51),(R u51 (R u27 Z913 27) 51)⟩,Z1622,Z2464,Z3337⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3689,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1148 71),Z1884,(R Z2696 u115 115)⟩,⟨⟨Z590,Z3911,Z590,Z590⟩,(R u27 Z1381 27),Z2063,(R Z2830 u63 63)⟩,⟨⟨Z781,Z4027,Z781,Z781⟩,Z1516,Z2332,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z990,Z4132,Z990,Z990⟩,(R u1 Z1647 1),(R u57 Z2496 57),Z3388⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3515,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1039,(R Z4161 u63 63),Z1039,Z1039⟩,Z1742,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u65 Z405 65),Z3784,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1200,(R u70 Z1941 70),Z2755⟩,⟨⟨(R u6 Z650 6),Z3941,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1420,(R u44 Z2175 44),Z2886⟩,⟨⟨Z849,Z4051,Z849,Z849⟩,(R u27 Z1545 27),(R Z2380 u106 106),Z3298⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3575,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1074 6),(R Z1796 u115 115),(R u51 Z2651 51)⟩,⟨⟨(R u27 Z480 27),Z3833,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u57 Z1234 57),(R u7 Z1977 7),Z2780⟩,⟨⟨(R u7 Z691 7),Z3973,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1476 u89 89) u125 125),(R u44 Z2232 44),Z2908⟩,⟨⟨Z886,Z4088,Z886,Z886⟩,Z1608,Z2419,Z3315⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3619,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1116 7),(R Z1850 u108 108),Z2684⟩,⟨⟨Z559,Z3874,Z559,Z559⟩,(R u27 Z1327 27),Z2039,Z2800⟩,⟨⟨Z735,Z4009,Z735,Z735⟩,Z1496,Z2304,(R u123 Z3087 123)⟩,⟨⟨(R (R Z948 u91 91) u115 115),Z4109,(R (R Z948 u91 91) u115 115),(R (R Z948 u91 91) u115 115)⟩,Z1627,Z2471,Z3352⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3708,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1155 71),Z1892,Z2703⟩,⟨⟨(R Z602 u5 5),Z3916,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u27 Z1385 27),(R u57 (R u42 Z2074 42) 57),Z2840⟩,⟨⟨Z792,(R Z4031 u63 63),Z792,Z792⟩,Z1520,Z2339,(R Z3210 u122 122)⟩,⟨⟨Z998,Z4138,Z998,Z998⟩,(R u65 Z1670 65),(R u57 (R u51 Z2503 51) 57),Z3441⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3522,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1048,Z4165,Z1048,Z1048⟩,Z1746,(R u51 Z2595 51)⟩,⟨⟨(R u42 Z431 42),Z3801,(R u42 Z431 42),(R u42 Z431 42)⟩,Z1210,(R u70 Z1949 70),Z2759⟩,⟨⟨(R u70 Z664 70),Z3948,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1424 u91 91),(R Z2196 u59 59),Z2891⟩,⟨⟨Z860,Z4059,Z860,Z860⟩,Z1563,Z2393,Z3302⟩⟩,⟨⟨⟨Z163,Z3589,Z163,Z163⟩,(R u70 Z1089 70),(R u44 Z1804 44),(R u51 Z2655 51)⟩,⟨⟨Z496,Z3840,Z496,Z496⟩,Z1280,(R u71 Z1997 71),Z2784⟩,⟨⟨(R u7 Z701 7),(R Z3978 u63 63),(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1480 u89 89) u125 125),(R u44 (R u42 Z2236 42) 44),(R u57 Z2926 57)⟩,⟨⟨Z895,Z4093,Z895,Z895⟩,(R Z1613 u64 64),Z2424,Z3320⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3642,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1126 7),Z1866,Z2688⟩,⟨⟨Z574,Z3879,Z574,Z574⟩,(R (R u27 Z1346 27) u59 59),Z2045,Z2804⟩,⟨⟨Z751,Z4015,Z751,Z751⟩,Z1502,(R (R Z2323 u105 105) u125 125),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z952,Z4123,Z952,Z952⟩,Z1634,(R Z2482 u108 108),Z3375⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3733,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1170,(R Z1902 u69 69),(R Z2722 u61 61)⟩,⟨⟨Z613,Z3925,Z613,Z613⟩,Z1389,(R u57 Z2083 57),(R Z2853 u115 115)⟩,⟨⟨(R u1 Z802 1),Z4036,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1526,(R u42 Z2346 42),Z3246⟩,⟨⟨Z1002,Z4143,Z1002,Z1002⟩,Z1693,Z2548,Z3470⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466004 ok2466004)
