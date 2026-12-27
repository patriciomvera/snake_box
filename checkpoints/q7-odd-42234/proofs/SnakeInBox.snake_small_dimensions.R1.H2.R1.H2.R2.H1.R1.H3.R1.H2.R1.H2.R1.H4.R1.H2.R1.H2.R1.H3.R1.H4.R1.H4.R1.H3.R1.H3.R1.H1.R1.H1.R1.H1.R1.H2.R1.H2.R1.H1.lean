import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2476684 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 7852433461) (lf 548869) (lf 548869)) (node (lf 127004935774371) (lf 11274977320) (lf 127004935774371) (lf 127004935774371)) (lf 11732417495893935505438) (lf 68725987057749)) (node (node (lf 927837191354318982) (lf 140754603065534) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12684992683) (lf 138552827412566) (lf 12684992683) (lf 12684992683)) (lf 55531042086981) (lf 15369789603)) (node (node (lf 3246879172297385738248) (lf 3309933) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 4279914871868140961828) (lf 1679437) (lf 136904835916005)) (node (node (lf 10671579287) (lf 15301640199) (lf 10671579287) (lf 10671579287)) (lf 4501275802401721630746) (lf 4280040988602572242964) (lf 1957999))) (node (node (node (lf 172037) (lf 141303956054201) (lf 172037) (lf 172037)) (node (lf 3837138962656239321096) (lf 12080382004) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 17114325167) (lf 53332690034719)) (node (node (lf 12013707411) (lf 3227907) (lf 12013707411) (lf 12013707411)) (node (lf 11879702699) (lf 17046683744) (lf 11879702699) (lf 11879702699)) (lf 15503777987) (lf 128108474425509)) (node (node (lf 7969822190145161560200) (lf 12080021509) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12416606359) (lf 15906513101) (lf 4501492001575335968810)) (node (node (lf 106113677893785) (lf 11274616849) (lf 106113677893785) (lf 106113677893785)) (lf 855786745484361882) (lf 122609976533143) (lf 131407411994799))) (node (node (node (lf 9739988966106397196292) (lf 8255266875) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 6789194545579406164104) (lf 12483166266) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197744801) (lf 140202699579599)) (node (node (lf 86321931657363) (lf 3260687) (lf 86321931657363) (lf 86321931657363)) (node (lf 62125695672361) (lf 16643981424) (lf 62125695672361) (lf 62125695672361)) (lf 15637995657) (lf 4353927054535982596166)) (node (node (lf 981871590655615122) (lf 15435874309) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524816023605) (lf 13893198023) (lf 1071985919098699946)) (node (node (lf 8338730055520019054755) (lf 15301640209) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 68723570810909) (lf 66526963769369) (lf 508967238280806448))) (node (node (node (lf 1679517) (lf 139104060407996) (lf 1679517) (lf 1679517)) (node (lf 129205167038635) (lf 14630469716) (lf 129205167038635) (lf 129205167038635)) (lf 5570617411) (lf 436900846807679008)) (node (node (lf 118207768879251) (lf 3293509) (lf 118207768879251) (lf 118207768879251)) (lf 3959840787) (lf 58829979607107) (lf 1071984270166999206)) (node (node (lf 12684861589) (lf 11274616839) (lf 12684861589) (lf 12684861589)) (lf 16711622825) (lf 6107603027) (lf 68726792429645)) (node (node (lf 125906229436579) (lf 102264782405656) (lf 125906229436579) (lf 125906229436579)) (lf 139100905971885) (lf 122610245066907) (lf 811059)))) (node (node (node (node (lf 1204357) (lf 8523800679) (lf 1204357) (lf 1204357)) (node (lf 11745419427) (lf 125355600674856) (lf 11745419427) (lf 11745419427)) (lf 106115691405471) (lf 68725718556749)) (node (node (lf 401425) (lf 141304359002361) (lf 401425) (lf 401425)) (node (lf 15906250925) (lf 126458467762266) (lf 15906250925) (lf 15906250925)) (lf 15369543875) (lf 15772442819)) (node (node (lf 84122774184073) (lf 3187075) (lf 84122774184073) (lf 84122774184073)) (lf 4279914871868140847124) (lf 5436448837) (lf 136904835915945)) (node (node (lf 14966579351) (lf 15704342535) (lf 14966579351) (lf 14966579351)) (lf 105016045559963) (lf 52232641372183) (lf 69826572574823))) (node (node (node (lf 1220741) (lf 140754200232120) (lf 1220741) (lf 1220741)) (node (lf 97318121824421) (lf 12080513076) (lf 97318121824421) (lf 97318121824421)) (lf 35738356260921) (lf 69825498701903)) (node (node (lf 14161207443) (lf 3211529) (lf 14161207443) (lf 14161207443)) (node (lf 11745452199) (lf 136354743648356) (lf 11745452199) (lf 11745452199)) (lf 118211393151171) (lf 130307766132933)) (node (node (lf 50031738707987) (lf 12885426181) (lf 50031738707987) (lf 50031738707987)) (lf 12819259559) (lf 8707854109071898132676) (lf 131407546245291)) (node (node (lf 864779649611399312) (lf 12482723857) (lf 864779649611399312) (lf 864779649611399312)) (lf 35738222026781) (lf 999917878962077846) (lf 140203773452463))) (node (node (node (lf 237585) (lf 563017031416119356) (lf 237585) (lf 237585)) (node (lf 8560118009301034123400) (lf 12885590080) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197728417) (lf 1144036915530088606)) (node (node (lf 702645114753925252) (lf 3162391) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 106114751783085) (lf 139654620758136) (lf 106114751783085) (lf 106114751783085)) (lf 15637979273) (lf 4353927054535982366758)) (node (node (lf 1286173) (lf 917509) (lf 1286173) (lf 1286173)) (lf 35737953443865) (lf 16040714439) (lf 62129722712141)) (node (node (lf 29140078338083) (lf 15704342545) (lf 29140078338083) (lf 29140078338083)) (lf 106115557187741) (lf 16711884953) (lf 1007733))) (node (node (node (lf 385041) (lf 69826975227967) (lf 385041) (lf 385041)) (node (lf 129205167022243) (lf 15704342612) (lf 129205167022243) (lf 129205167022243)) (lf 13624713411) (lf 7181475939)) (node (node (lf 10671546515) (lf 3342663) (lf 10671546515) (lf 10671546515)) (lf 12148170899) (lf 120410416455883) (lf 1908841)) (node (node (lf 1302559) (lf 12482723847) (lf 1302559) (lf 1302559)) (lf 136902151184565) (lf 5839151171) (lf 139104127639781)) (node (node (lf 125906229502117) (lf 119856968712216) (lf 125906229502117) (lf 125906229502117)) (lf 9298023808194401697948) (lf 999920078253867162) (lf 1859763)))) (node (node (node (node (lf 1335431) (lf 545000433883349080) (lf 1335431) (lf 1335431)) (node (lf 8486285992611741450374) (lf 136350717116456) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 17114341567) (lf 138553297944780)) (node (node (lf 1450129) (lf 141304291885304) (lf 1450129) (lf 1450129)) (node (lf 8707709976289488486564) (lf 138553095848026) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1630279) (lf 4280131071041755430980)) (node (node (lf 119309428007063) (lf 1106053) (lf 119309428007063) (lf 119309428007063)) (lf 103916265447573) (lf 7315497029) (lf 15638241449)) (node (node (lf 53328528793625) (lf 16643981319) (lf 53328528793625) (lf 53328528793625)) (lf 105015911276715) (lf 4353827965996922093590) (lf 69826572574767))) (node (node (node (lf 188423) (lf 8523849851) (lf 188423) (lf 188423)) (node (lf 97318121824393) (lf 105565599039546) (lf 97318121824393) (lf 97318121824393)) (lf 292768064398032928) (lf 69825364451359)) (node (node (lf 1220629) (lf 3195149) (lf 1220629) (lf 1220629)) (node (lf 16040452263) (lf 15435956326) (lf 16040452263) (lf 16040452263)) (lf 8486466157489704943750) (lf 1062977070778040516)) (node (node (lf 102814874558611) (lf 14362001413) (lf 102814874558611) (lf 102814874558611)) (lf 104465954128038) (lf 7449747535) (lf 131407411962059)) (node (node (lf 11476967587) (lf 688145) (lf 11476967587) (lf 11476967587)) (lf 68723570860085) (lf 66526426882133) (lf 1144045712696787118))) (node (node (node (lf 9887797121271134814212) (lf 563013732344234044) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 58827831877675) (lf 125357211287616) (lf 58827831877675) (lf 58827831877675)) (lf 9445602264933595545760) (lf 53332690051153)) (node (node (lf 1237015) (lf 3277089) (lf 1237015) (lf 1237015)) (lf 864788446912544912) (lf 972891882010476680) (lf 128108608643239)) (node (node (lf 6241624093) (lf 16912449541) (lf 6241624093) (lf 6241624093)) (lf 12953526453) (lf 62128917192783) (lf 59930565189677)) (node (node (lf 55528894308389) (lf 16643981329) (lf 55528894308389) (lf 55528894308389)) (lf 139100906021045) (lf 52233044189211) (lf 1007735))) (node (node (node (lf 1433745) (lf 572024230804963390) (lf 1433745) (lf 1433745)) (node (lf 1053944578930204834) (lf 17046683732) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 14161600707) (lf 6913024067)) (node (node (lf 7895918115861830975622) (lf 3342667) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12550824099) (lf 129207314784459) (lf 66528037642343)) (node (node (lf 6375596059) (lf 688135) (lf 6375596059) (lf 6375596059)) (lf 106115288604825) (lf 14698569923) (lf 139104127639725)) (node (node (lf 8412526040113556504708) (lf 128653061865496) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1564735) (lf 1810525) (lf 8121131109)))) (node (node (node (node (lf 1597603) (lf 545000433077911608) (lf 1597603) (lf 1597603)) (node (lf 31339370061863) (lf 105565196386356) (lf 31339370061863) (lf 31339370061863)) (lf 12819325087) (lf 1826911)) (node (node (lf 5570207763) (lf 3162371) (lf 5570207763) (lf 5570207763)) (node (lf 7449468971) (lf 15704342624) (lf 7449468971) (lf 7449468971)) (lf 12027664488512300269574) (lf 4280131069392286416932)) (node (node (lf 7969714099905612644488) (lf 10200743941) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 846777897163571348) (lf 14832738507) (lf 61030211084331)) (node (node (lf 53330676293657) (lf 17046683655) (lf 53330676293657) (lf 53330676293657)) (lf 855787295844221098) (lf 119311441748119) (lf 69826438291535))) (node (node (node (lf 1237127) (lf 8523833451) (lf 1237127) (lf 1237127)) (node (lf 128104984289445) (lf 12483035194) (lf 128104984289445) (lf 128104984289445)) (lf 106115691421857) (lf 140202699612375)) (node (node (lf 46731190542357) (lf 3326221) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737416622121) (lf 15704391786) (lf 35737416622121) (lf 35737416622121)) (lf 14564335815) (lf 1062977070777794724)) (node (node (lf 120407194820755) (lf 786437) (lf 120407194820755) (lf 120407194820755)) (lf 104465551376534) (lf 14027448523) (lf 1071986469458690250)) (node (node (lf 12013854883) (lf 14630469649) (lf 12013854883) (lf 12013854883)) (lf 35738221977629) (lf 66526426882073) (lf 62129856716849))) (node (node (node (lf 1286277) (lf 139104127525053) (lf 1286277) (lf 1286277)) (node (lf 102816082665643) (lf 136352327729216) (lf 102816082665643) (lf 102816082665643)) (lf 1597507) (lf 436900847076180048)) (node (node (lf 10256524826167014998022) (lf 3277119) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 3959857203) (lf 1044953874766004360) (lf 131407143526567)) (node (node (lf 14832345243) (lf 1187847) (lf 14832345243) (lf 14832345243)) (lf 12953526441) (lf 14027448525) (lf 62129722662989)) (node (node (lf 99517145063587) (lf 17046683665) (lf 99517145063587) (lf 99517145063587)) (lf 106115557138589) (lf 121510733439179) (lf 1007715))) (node (node (node (lf 1695879) (lf 141304358887615) (lf 1695879) (lf 1695879)) (node (lf 7315267629) (lf 126458199326806) (lf 7315267629) (lf 7315267629)) (lf 8338874188302428700867) (lf 106993846205060452603936802)) (node (node (lf 18143619768329) (lf 3342673) (lf 18143619768329) (lf 18143619768329)) (lf 33538661834789) (lf 129207314768067) (lf 62129454227497)) (node (node (lf 10805829787) (lf 14630469639) (lf 10805829787) (lf 10805829787)) (lf 9150449853405299277976) (lf 51133264076869) (lf 1135037413930598572)) (node (node (lf 56628003282983) (lf 139648178307096) (lf 56628003282983) (lf 56628003282983)) (lf 69823350956079) (lf 51133398294605) (lf 8389566549))))) (node (node (node (node (node (lf 155655) (lf 8523817079) (lf 155655) (lf 155655)) (node (lf 11745435815) (lf 117659019165736) (lf 11745435815) (lf 11745435815)) (lf 11732696719070832476190) (lf 53332555767837)) (node (node (lf 1187857) (lf 140754602934462) (lf 1187857) (lf 1187857)) (node (lf 15906218155) (lf 139652339056726) (lf 15906218155) (lf 15906218155)) (lf 11953868503918561476612) (lf 15772475619)) (node (node (lf 3246879176145877778440) (lf 3342701) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 4279914871868140961812) (lf 5167996997) (lf 15638257893)) (node (node (lf 12819095707) (lf 15301927012) (lf 12819095707) (lf 12819095707)) (lf 4501284809600976371738) (lf 4280059004650550493204) (lf 62129856929895))) (node (node (node (lf 303109) (lf 136904835801273) (lf 303109) (lf 303109)) (node (lf 3837174991453258285064) (lf 125356405981236) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 17114325151) (lf 53332690001999)) (node (node (lf 14161191059) (lf 3326211) (lf 14161191059) (lf 14161191059)) (node (lf 11879702695) (lf 126459138850916) (lf 11879702695) (lf 11879702695)) (lf 14430101703) (lf 130307497681093)) (node (node (lf 1269787) (lf 12080685108) (lf 1269787) (lf 1269787)) (lf 12819308711) (lf 14832738501) (lf 4501501008774590709802)) (node (node (lf 725166411895472272) (lf 11275477032) (lf 725166411895472272) (lf 725166411895472272)) (lf 1548349) (lf 999917878962176198) (lf 140203773485263))) (node (node (node (lf 9740061023700435124228) (lf 8255135803) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8560118009301034123428) (lf 136351925076026) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197728441) (lf 140202699579551)) (node (node (lf 99516071190675) (lf 3293455) (lf 99516071190675) (lf 99516071190675)) (node (lf 62126769446957) (lf 16912449648) (lf 62126769446957) (lf 62126769446957)) (lf 15638077637) (lf 4353927054535982596134)) (node (node (lf 981886983952629915) (lf 15436128358) (lf 981886983952629915) (lf 981886983952629915)) (lf 31339638497305) (lf 14966972619) (lf 1941613)) (node (node (lf 1351717) (lf 15302008932) (lf 1351717) (lf 1351717)) (lf 95509714816837451367415836) (lf 16711885015) (lf 508967238012370992))) (node (node (node (lf 1679533) (lf 1153060608667254972) (lf 1679533) (lf 1679533)) (node (lf 102816082649251) (lf 786516) (lf 102816082649251) (lf 102816082649251)) (lf 6644359235) (lf 436899747296051232)) (node (node (lf 10671562903) (lf 3342661) (lf 10671562903) (lf 10671562903)) (lf 1482931) (lf 12175256455500821782594) (lf 1044962122311188646)) (node (node (lf 14832345237) (lf 11275395112) (lf 14832345237) (lf 14832345237)) (lf 16711622809) (lf 5704933443) (lf 68726792429613)) (node (node (lf 99517413531813) (lf 105563317338136) (lf 99517413531813) (lf 99517413531813)) (lf 139100905971869) (lf 122610245001371) (lf 679987)))) (node (node (node (node (lf 1335429) (lf 8523800663) (lf 1335429) (lf 1335429)) (node (lf 127005338427555) (lf 126455112319016) (lf 127005338427555) (lf 127005338427555)) (lf 140200686117051) (lf 68725718556701)) (node (node (lf 663569) (lf 141304359002305) (lf 663569) (lf 663569)) (node (lf 12684992677) (lf 128657491050586) (lf 12684992677) (lf 12684992677)) (lf 125907840311491) (lf 15772442787)) (node (node (lf 119307280507029) (lf 3219847) (lf 119307280507029) (lf 119307280507029)) (lf 101716973740197) (lf 6241787981) (lf 15638257833)) (node (node (lf 14966841503) (lf 15704580202) (lf 14966841503) (lf 14966841503)) (lf 103916399648939) (lf 4353854988144777773126) (lf 62129856897103))) (node (node (node (lf 1351813) (lf 136904768684216) (lf 1351813) (lf 1351813)) (node (lf 101716168335525) (lf 136351522422836) (lf 101716168335525) (lf 101716168335525)) (lf 2398355985748246003744) (lf 69825498701855)) (node (node (lf 12013756563) (lf 3227913) (lf 12013756563) (lf 12013756563)) (node (lf 12819226795) (lf 138553766936676) (lf 12819226795) (lf 12819226795)) (lf 127007486173379) (lf 130307766132901)) (node (node (lf 10404368998033204142098) (lf 12885991488) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12819259543) (lf 1695823) (lf 130307900334283)) (node (node (lf 1335331) (lf 12483436602) (lf 1335331) (lf 1335331)) (lf 68723839311931) (lf 999917328870719638) (lf 1144045712696983758))) (node (node (node (lf 368657) (lf 563017031415988284) (lf 368657) (lf 368657)) (node (lf 8560118009301034107016) (lf 117660629778496) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197695649) (lf 1144036915530023070)) (node (node (lf 810731505810817156) (lf 3227927) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 106114751783081) (lf 139654889193596) (lf 106114751783081) (lf 106114751783081)) (lf 15638143185) (lf 4353927053985891008550)) (node (node (lf 2214830101) (lf 1089648) (lf 2214830101) (lf 2214830101)) (lf 66524816023593) (lf 16040845519) (lf 62129722712109)) (node (node (lf 55528894275619) (lf 15704662122) (lf 55528894275619) (lf 55528894275619)) (lf 139101174472891) (lf 136354006220952) (lf 958563))) (node (node (node (lf 647185) (lf 69826438225983) (lf 647185) (lf 647185)) (node (lf 837765199746654370) (lf 917588) (lf 837765199746654370) (lf 837765199746654370)) (lf 14161584323) (lf 6778806339)) (node (node (lf 118208171532435) (lf 3162443) (lf 118208171532435) (lf 118208171532435)) (lf 1532083) (lf 129206509478091) (lf 62129454243941)) (node (node (lf 2214846487) (lf 12483354682) (lf 2214846487) (lf 2214846487)) (lf 101716973658265) (lf 14698602707) (lf 130307900350669)) (node (node (lf 6641602578041397330052) (lf 10201333784) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9298023808194401632412) (lf 999920078253801626) (lf 1728691)))) (node (node (node (node (lf 1597575) (lf 545000433883349048) (lf 1597575) (lf 1597575)) (node (lf 1384489) (lf 138549740404776) (lf 1384489) (lf 1384489)) (lf 140200686117039) (lf 121510666272924)) (node (node (lf 1712273) (lf 141304291885248) (lf 1712273) (lf 1712273)) (node (lf 1433647) (lf 139652607492186) (lf 1433647) (lf 1433647)) (lf 56630151012419) (lf 4280131071041755430948)) (node (node (lf 119307817394325) (lf 1187845) (lf 119307817394325) (lf 119307817394325)) (lf 101716973625493) (lf 7315628109) (lf 16712016041)) (node (node (lf 53330676293663) (lf 16644104312) (lf 53330676293663) (lf 53330676293663)) (lf 105015911276699) (lf 4353854988144777674774) (lf 69826438324327))) (node (node (node (lf 319495) (lf 8389615723) (lf 319495) (lf 319495)) (node (lf 128104984289447) (lf 12482936890) (lf 128104984289447) (lf 128104984289447)) (lf 292766964886405152) (lf 69825364418639)) (node (node (lf 46730922074131) (lf 3244301) (lf 46730922074131) (lf 46730922074131)) (node (lf 16040583343) (lf 136354877866086) (lf 16040583343) (lf 16040583343)) (lf 14564253893) (lf 1062977070778040484)) (node (node (lf 120407060603027) (lf 14362386518) (lf 120407060603027) (lf 120407060603027)) (lf 104465954128022) (lf 6375989319) (lf 131407411962027)) (node (node (lf 12013838499) (lf 1187924) (lf 12013838499) (lf 12013838499)) (lf 68723570860077) (lf 48934106603545) (lf 1144045712428351662))) (node (node (node (lf 1286289) (lf 141304224653533) (lf 1286289) (lf 1286289)) (node (lf 58827831894059) (lf 126456722931776) (lf 58827831894059) (lf 58827831894059)) (lf 9445602264933595480224) (lf 53332690051105)) (node (node (lf 47830433718291) (lf 3227941) (lf 47830433718291) (lf 47830433718291)) (lf 864788446912512144) (lf 1044949476048404616) (lf 131407277777095)) (node (node (lf 10805813403) (lf 16912523388) (lf 10805813403) (lf 10805813403)) (lf 12416622761) (lf 62128917192781) (lf 68726792478797)) (node (node (lf 55528894341157) (lf 16644186232) (lf 55528894341157) (lf 55528894341157)) (lf 139100906021037) (lf 122610379350227) (lf 974947))) (node (node (node (lf 1695889) (lf 572024230268092478) (lf 1695889) (lf 1695889)) (node (lf 1053944579064422562) (lf 119861129461846) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 15235342531) (lf 6913024035)) (node (node (lf 1253401) (lf 3178833) (lf 1253401) (lf 1253401)) (lf 12550824083) (lf 120410416439491) (lf 62129454243881)) (node (node (lf 4228112407) (lf 1106004) (lf 4228112407) (lf 4228112407)) (lf 136902151184553) (lf 14698569875) (lf 139104127590605)) (node (node (lf 8412526040113757855876) (lf 10201464856) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 35738356244527) (lf 53332555817045) (lf 8121131093)))) (node (node (node (node (lf 873787397950718084) (lf 544999333566283832) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 26940786647049) (lf 12080283700) (lf 26940786647049) (lf 26940786647049)) (lf 17114325179) (lf 53332690034775)) (node (node (lf 3422740499) (lf 3187075) (lf 3422740499) (lf 3422740499)) (node (lf 4228243495) (lf 917600) (lf 4228243495) (lf 4228243495)) (lf 12027736546106338197510) (lf 4280131071041755185188)) (node (node (lf 7969822190145161576596) (lf 10201636888) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 828761849185206420) (lf 15906480331) (lf 59930565173291)) (node (node (lf 87045020344130017658339344) (lf 17046757502) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 855787295844221082) (lf 122610110881943) (lf 69826438291503))) (node (node (node (lf 1368199) (lf 8523833435) (lf 1368199) (lf 1368199)) (node (lf 128105521160357) (lf 125356808634426) (lf 128105521160357) (lf 128105521160357)) (lf 141300197744829) (lf 122610245099679)) (node (node (lf 46732801155093) (lf 3162383) (lf 46732801155093) (lf 46732801155093)) (node (lf 62125695688745) (lf 136355146301546) (lf 62125695688745) (lf 62125695688745)) (lf 15638077639) (lf 1892455)) (node (node (lf 120409073901723) (lf 1089632) (lf 120409073901723) (lf 120409073901723)) (lf 1515577) (lf 14027448519) (lf 1071986469458690218)) (node (node (lf 15235080355) (lf 14630920282) (lf 15235080355) (lf 15235080355)) (lf 68723839311925) (lf 66526963769429) (lf 508967238281003088))) (node (node (node (lf 1417349) (lf 140754468831452) (lf 1417349) (lf 1417349)) (node (lf 129204361732267) (lf 138551351017536) (lf 129204361732267) (lf 129204361732267)) (lf 4765294659) (lf 3579091739248066953248)) (node (node (lf 10256777031044682629126) (lf 3309887) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 3557187619) (lf 1663051) (lf 127008828350631)) (node (node (lf 10805813397) (lf 1187975) (lf 10805813397) (lf 10805813397)) (lf 12953526425) (lf 114912791199888) (lf 62129722662957)) (node (node (lf 125905424130211) (lf 17046839422) (lf 125905424130211) (lf 125905424130211)) (lf 139101174472885) (lf 121510733439131) (lf 1007699))) (node (node (node (lf 1433759) (lf 141304358756543) (lf 1433759) (lf 1433759)) (node (lf 7315365933) (lf 128657222615126) (lf 7315365933) (lf 7315365933)) (lf 1613893) (lf 15504023779)) (node (node (lf 31338296188951) (lf 3318163) (lf 31338296188951) (lf 31338296188951)) (lf 33538930286613) (lf 981897982156300482) (lf 66527500738601)) (node (node (lf 10805829783) (lf 14630838362) (lf 10805829783) (lf 10805829783)) (lf 1531963) (lf 4280059004650550607940) (lf 1067481769849749676)) (node (node (lf 56628003266595) (lf 98967321215016) (lf 56628003266595) (lf 56628003266595)) (lf 69823350956063) (lf 68725718605909) (lf 8389566517))))) (node (node (node (node (node (lf 548883) (lf 8121147495) (lf 548883) (lf 548883)) (node (lf 127005338443943) (lf 119858042454056) (lf 127005338443943) (lf 127005338443943)) (lf 12953575611) (lf 68725987057741)) (node (node (lf 139273) (lf 1153061708313116862) (lf 139273) (lf 139273)) (node (lf 11879686309) (lf 14630518874) (lf 11879686309) (lf 11879686309)) (lf 11953940561512599404548) (lf 15504007363)) (node (node (lf 3246879176145877762056) (lf 3285391) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 4279896855820162596884) (lf 6241755211) (lf 128108608659625)) (node (node (lf 14966579355) (lf 15435874311) (lf 14966579355) (lf 14966579355)) (lf 105016045559987) (lf 1761367) (lf 69826572574827))) (node (node (node (lf 565253) (lf 140754200363224) (lf 565253) (lf 565253)) (node (lf 3837174995301750325256) (lf 126455917625396) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 9371810785588751483038) (lf 69825498701911)) (node (node (lf 10403111059) (lf 3350935) (lf 10403111059) (lf 10403111059)) (node (lf 12819243183) (lf 128658162139236) (lf 12819243183) (lf 12819243183)) (lf 15503843527) (lf 130307497681061)) (node (node (lf 50031738724379) (lf 12482723845) (lf 50031738724379) (lf 50031738724379)) (lf 12819308695) (lf 15906480325) (lf 131407546245347)) (node (node (lf 864779649745649808) (lf 12080021521) (lf 864779649745649808) (lf 864779649745649808)) (lf 35738222026805) (lf 999917878962176150) (lf 140203773485231))) (node (node (node (lf 11342651529) (lf 2072701) (lf 11342651529) (lf 11342651529)) (node (lf 8560081976655523119240) (lf 138550948364346) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115557105825) (lf 1144036915530088654)) (node (node (lf 99516339626131) (lf 3326223) (lf 99516339626131) (lf 99516339626131)) (node (lf 62126769446953) (lf 17046683760) (lf 62126769446953) (lf 62126769446953)) (lf 15638143173) (lf 4058752127208773959718)) (node (node (lf 981886983818403986) (lf 15704342533) (lf 981886983818403986) (lf 981886983818403986)) (lf 66524279119913) (lf 16040714443) (lf 62129722712165)) (node (node (lf 29139809902627) (lf 15435874321) (lf 29139809902627) (lf 29139809902627)) (lf 106115557187765) (lf 14564384921) (lf 508966138500743216))) (node (node (node (lf 918828892453732484) (lf 2089087) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129204361715875) (lf 15301640276) (lf 129204361715875) (lf 129204361715875)) (lf 3615931174303144902723) (lf 1859683)) (node (node (lf 118208171548823) (lf 3162439) (lf 118208171548823) (lf 118208171548823)) (lf 12550840499) (lf 12175328519692063703115) (lf 1071984270166769830)) (node (node (lf 14832607389) (lf 12080021511) (lf 14832607389) (lf 14832607389)) (lf 106115288703145) (lf 5704933395) (lf 110016824868412175078228012)) (node (node (lf 125905692598437) (lf 10201235480) (lf 125905692598437) (lf 125905692598437)) (lf 7084401006900703232156) (lf 120410684874907) (lf 4501537042519412064306)))) (node (node (node (node (lf 1597573) (lf 7986798679) (lf 1597573) (lf 1597573)) (node (lf 15503515811) (lf 128654135607336) (lf 15503515811) (lf 15503515811)) (lf 12953575599) (lf 139103053766861)) (node (node (lf 1187977) (lf 141304358969537) (lf 1187977) (lf 1187977)) (node (lf 15906218149) (lf 14630649946) (lf 15906218149) (lf 15906218149)) (lf 15369609413) (lf 8634112179769926238370)) (node (node (lf 119307817394327) (lf 1105925) (lf 119307817394327) (lf 119307817394327)) (lf 99517816152213) (lf 7315529805) (lf 16712016101)) (node (node (lf 8191210140627843104918) (lf 917511) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399648923) (lf 3468384250458863616022) (lf 62129856897071))) (node (node (node (lf 1613957) (lf 1153058409375531192) (lf 1613957) (lf 1613957)) (node (lf 92919941079177) (lf 138550545711156) (lf 92919941079177) (lf 92919941079177)) (lf 292768064666533936) (lf 69825364451415)) (node (node (lf 14161240211) (lf 3326217) (lf 14161240211) (lf 14161240211)) (node (lf 16040452267) (lf 139653278580836) (lf 16040452267) (lf 16040452267)) (lf 127008023044291) (lf 128108474179749)) (node (node (lf 102815008792731) (lf 688133) (lf 102815008792731) (lf 102815008792731)) (lf 12013854871) (lf 5436465223) (lf 130307900334251)) (node (node (lf 2885984291) (lf 12885426193) (lf 2885984291) (lf 2885984291)) (lf 33539064504365) (lf 1777753) (lf 1144045712696983726))) (node (node (node (lf 630801) (lf 563017030879117372) (lf 630801) (lf 630801)) (node (lf 1400875) (lf 119859653066816) (lf 1400875) (lf 1400875)) (lf 7121298999747529801888) (lf 1144036915261587614)) (node (node (lf 810733704834072708) (lf 3277079) (lf 810733704834072708) (lf 810733704834072708)) (lf 106114751766697) (lf 14564335753) (lf 131407277777123)) (node (node (lf 4093911069) (lf 16643981317) (lf 4093911069) (lf 4093911069)) (lf 66524816023577) (lf 8781650092566125297862) (lf 68726792478821)) (node (node (lf 29140078370853) (lf 917521) (lf 29140078370853) (lf 29140078370853)) (lf 103916399665325) (lf 1794139) (lf 958547))) (node (node (node (lf 9961593105864873607174) (lf 572024230805094494) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1053937981860438178) (lf 16643981396) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 15235326147) (lf 6778806307)) (node (node (lf 14429642899) (lf 3195211) (lf 14429642899) (lf 14429642899)) (lf 1466531) (lf 120410282221763) (lf 66527500755045)) (node (node (lf 4228128799) (lf 12885426183) (lf 4228128799) (lf 4228128799)) (lf 136901614280873) (lf 14430134467) (lf 130307900350637)) (node (node (lf 8412490009117514285188) (lf 125354526933016) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9298010295745849426076) (lf 990912328639266970) (lf 15168323762)))) (node (node (node (node (lf 1335443) (lf 545000433883217976) (lf 1335443) (lf 1335443)) (node (lf 26940786663461) (lf 139649252048936) (lf 26940786663461) (lf 26940786663461)) (lf 140200686117023) (lf 138553297944732)) (node (node (lf 1204243) (lf 141304291852480) (lf 1204243) (lf 1204243)) (node (lf 3288719399) (lf 15301640288) (lf 3288719399) (lf 3288719399)) (lf 56630687883331) (lf 3984965149814424109092)) (node (node (lf 119309428007061) (lf 1089553) (lf 119309428007061) (lf 119309428007061)) (lf 103915996881045) (lf 14027432139) (lf 1117020816129425576)) (node (node (lf 53328528777241) (lf 16912449543) (lf 53328528777241) (lf 53328528777241)) (lf 105015911211163) (lf 4353854987594686316566) (lf 69826438324303))) (node (node (node (lf 581639) (lf 8389615707) (lf 581639) (lf 581639)) (node (lf 128105521160359) (lf 117660227125306) (lf 128105521160359) (lf 128105521160359)) (lf 106115691421881) (lf 69825364418591)) (node (node (lf 46732801122323) (lf 3260685) (lf 46732801122323) (lf 46732801122323)) (node (lf 8781505959783715651750) (lf 138553901154406) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15637995717) (lf 1044961022799544484)) (node (node (lf 120409073885339) (lf 14630469637) (lf 120409073885339) (lf 120409073885339)) (lf 101167016493206) (lf 7449731143) (lf 131407411765419)) (node (node (lf 15235063971) (lf 14362001425) (lf 15235063971) (lf 15235063971)) (lf 68723570860061) (lf 66526963769431) (lf 62129856946257))) (node (node (node (lf 1417361) (lf 141304224653501) (lf 1417361) (lf 1417361)) (node (lf 58827831861283) (lf 128655746220096) (lf 58827831861283) (lf 58827831861283)) (lf 9445602264933327044768) (lf 53332689952801)) (node (node (lf 47830836387863) (lf 3162411) (lf 47830836387863) (lf 47830836387863)) (lf 864788446778294416) (lf 1044953874094915720) (lf 131407277777063)) (node (node (lf 10537361557) (lf 17046683653) (lf 10537361557) (lf 10537361557)) (lf 12416622745) (lf 12396644407632502292496) (lf 68726792478765)) (node (node (lf 88255274378863047984037892) (lf 16912449553) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139100906021021) (lf 122610379350219) (lf 974931))) (node (node (node (lf 1302663) (lf 572022031244836926) (lf 1302663) (lf 1302663)) (node (lf 1417261) (lf 14362083414) (lf 1417261) (lf 1417261)) (lf 14161633475) (lf 7181459523)) (node (node (lf 18143619768341) (lf 3211601) (lf 18143619768341) (lf 18143619768341)) (lf 1482805) (lf 129206509461699) (lf 66527500754985)) (node (node (lf 6375596055) (lf 14362001415) (lf 6375596055) (lf 6375596055)) (lf 136902151184537) (lf 981902380672499858) (lf 139104127590573)) (node (node (lf 1368103) (lf 136349643374616) (lf 1368103) (lf 1368103)) (lf 35738356244511) (lf 68725987057755) (lf 8121131061)))) (node (node (node (node (lf 1089541) (lf 141303956185305) (lf 1089541) (lf 1089541)) (node (lf 57727112224777) (lf 117659824472116) (lf 57727112224777) (lf 57727112224777)) (lf 140200551866543) (lf 53332690034767)) (node (node (lf 10134659219) (lf 3195139) (lf 10134659219) (lf 10134659219)) (node (lf 7449468967) (lf 16643981408) (lf 7449468967) (lf 7449468967)) (lf 13893165251) (lf 130307766132963)) (node (node (lf 7969822186296669536392) (lf 11274616837) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 846776247694688404) (lf 14027432133) (lf 4501501009324950700106)) (node (node (lf 106113677910173) (lf 10200743953) (lf 106113677910173) (lf 106113677910173)) (lf 855787295844155546) (lf 122609976631447) (lf 140203773485287))) (node (node (node (lf 1630343) (lf 8523833403) (lf 1630343) (lf 1630343)) (node (lf 128105521225897) (lf 126456320278586) (lf 128105521225897) (lf 128105521225897)) (lf 141300197744825) (lf 140202699612367)) (node (node (lf 46732801187861) (lf 3211535) (lf 46732801187861) (lf 46732801187861)) (node (lf 62126769446959) (lf 138554169589866) (lf 62126769446959) (lf 62126769446959)) (lf 15638143175) (lf 61029942616163)) (node (node (lf 120409073868947) (lf 15301640197) (lf 120409073868947) (lf 120409073868947)) (lf 35737953542185) (lf 14966989007) (lf 1071986469458493610)) (node (node (lf 12013887651) (lf 786449) (lf 12013887651) (lf 12013887651)) (lf 68723839311901) (lf 53332287332377) (lf 508967238281003056))) (node (node (node (lf 1679493) (lf 140754468831420) (lf 1679493) (lf 1679493)) (node (lf 102815948431523) (lf 139650862661696) (lf 102815948431523) (lf 102815948431523)) (lf 5033730115) (lf 436900847076180000)) (node (node (lf 87421443301523) (lf 3350935) (lf 87421443301523) (lf 87421443301523)) (lf 3557187603) (lf 58829979623499) (lf 131407143297191)) (node (node (lf 12684894365) (lf 10200743943) (lf 12684894365) (lf 12684894365)) (lf 16711688377) (lf 1728595) (lf 68727060930637)) (node (node (lf 99517413499043) (lf 92369177608216) (lf 99517413499043) (lf 99517413499043)) (lf 139101174472877) (lf 121510733373595) (lf 1007667))) (node (node (node (lf 1695903) (lf 140203773386943) (lf 1695903) (lf 1695903)) (node (lf 11879686315) (lf 14362214486) (lf 11879686315) (lf 11879686315)) (lf 46734412128323) (lf 15772459235)) (node (node (lf 3246771085906328846344) (lf 3309923) (lf 3246771085906328846344) (lf 3246771085906328846344)) (lf 31339638464533) (lf 1053955576194228418) (lf 66528037642281)) (node (node (lf 12819112095) (lf 786439) (lf 12819112095) (lf 12819112095)) (lf 4501284810151336230954) (lf 3394597273064513765396) (lf 1135037413930401964)) (node (node (lf 96218610196643) (lf 102265856147496) (lf 96218610196643) (lf 96218610196643)) (lf 69823216705583) (lf 51133398294557) (lf 7852564565))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 8121147479) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15503532199) (lf 11275075624) (lf 15503532199) (lf 15503532199)) (lf 106115691405487) (lf 68725987057693)) (node (node (lf 270353) (lf 140203706269886) (lf 270353) (lf 270353)) (node (lf 12685025453) (lf 125358956118106) (lf 12685025453) (lf 12685025453)) (lf 13758931139) (lf 15504007331)) (node (node (lf 88520954929301) (lf 3252619) (lf 88520954929301) (lf 88520954929301)) (lf 4279914870218672078868) (lf 7315497035) (lf 16712016103)) (node (node (lf 12819095703) (lf 15436144742) (lf 12819095703) (lf 12819095703)) (lf 105016045559979) (lf 52232641470535) (lf 62129856929839))) (node (node (node (lf 1122437) (lf 140754200363192) (lf 1122437) (lf 1122437)) (node (lf 3837174995301750308872) (lf 128654940913716) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 1581121) (lf 53332690001951)) (node (node (lf 12013723795) (lf 3178761) (lf 12013723795) (lf 12013723795)) (node (lf 16040468655) (lf 15301738596) (lf 16040468655) (lf 16040468655)) (lf 15503909063) (lf 125909316706469)) (node (node (lf 50031738740763) (lf 12483338298) (lf 50031738740763) (lf 50031738740763)) (lf 12416508055) (lf 15906611405) (lf 131407546245323)) (node (node (lf 864779649745617040) (lf 12080783412) (lf 864779649745617040) (lf 864779649745617040)) (lf 35738222026797) (lf 972895731106496662) (lf 140203773452495))) (node (node (node (lf 6198790635083801870468) (lf 563017031416119388) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560118005452542083208) (lf 139650460008506) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197728433) (lf 1004422578034032798)) (node (node (lf 99516339658901) (lf 3277077) (lf 99516339658901) (lf 99516339658901)) (node (lf 97318524526761) (lf 138555109113976) (lf 97318524526761) (lf 97318524526761)) (lf 14564237449) (lf 4353900032388126785574)) (node (node (lf 981886983952621714) (lf 15704563818) (lf 981886983952621714) (lf 981886983952621714)) (lf 66524279119897) (lf 14966972615) (lf 68727060930667)) (node (node (lf 55528088969251) (lf 15436226662) (lf 55528088969251) (lf 55528088969251)) (lf 106115557187757) (lf 136903762043033) (lf 974965))) (node (node (node (lf 253969) (lf 69826975227999) (lf 253969) (lf 253969)) (node (lf 129205167055019) (lf 15435874388) (lf 129205167055019) (lf 129205167055019)) (lf 13356277955) (lf 6913040483)) (node (node (lf 14429659287) (lf 3211591) (lf 14429659287) (lf 14429659287)) (lf 12148170915) (lf 113813212455107) (lf 1071983720075411622)) (node (node (lf 8117414157133615939732) (lf 12080701492) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115288703129) (lf 6107619411) (lf 110016824881924623227781164)) (node (node (lf 125906229469349) (lf 117657945423896) (lf 125906229469349) (lf 125906229469349)) (lf 9298023808194401697964) (lf 999920078253867210) (lf 1859795)))) (node (node (node (node (lf 1204359) (lf 2039929) (lf 1204359) (lf 1204359)) (node (lf 15503581351) (lf 11275206696) (lf 15503581351) (lf 15503581351)) (lf 12953575583) (lf 139103053766813)) (node (node (lf 1319057) (lf 141304224751809) (lf 1319057) (lf 1319057)) (node (lf 15906349229) (lf 136354072559706) (lf 15906349229) (lf 15906349229)) (lf 1026932878448541828) (lf 1876069)) (node (node (lf 101715094462601) (lf 1089543) (lf 101715094462601) (lf 101715094462601)) (lf 103916265447589) (lf 6241755205) (lf 136904835899561)) (node (node (lf 1318945) (lf 1106032) (lf 1318945) (lf 1318945)) (lf 103916399583387) (lf 4353854988144777773078) (lf 69826572574799))) (node (node (node (lf 73735) (lf 1153058409375531192) (lf 73735) (lf 73735)) (node (lf 128104447402149) (lf 139650057355316) (lf 128104447402149) (lf 128104447402149)) (lf 292768064666533920) (lf 69825364451407)) (node (node (lf 7748434236364146507923) (lf 3178765) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819226791) (lf 128658296356966) (lf 12819226791) (lf 12819226791)) (lf 127008023109831) (lf 130307497435301)) (node (node (lf 120407194837147) (lf 1089620) (lf 120407194837147) (lf 120407194837147)) (lf 12819161239) (lf 6376005711) (lf 130307900137643)) (node (node (lf 11208532131) (lf 12886089792) (lf 11208532131) (lf 11208532131)) (lf 33539064504349) (lf 53332287348821) (lf 1076488969238724782))) (node (node (node (lf 630813) (lf 4612235521360850026556) (lf 630813) (lf 630813)) (node (lf 58827026571307) (lf 12885688384) (lf 58827026571307) (lf 58827026571307)) (lf 9445602264933595545776) (lf 53332690051161)) (node (node (lf 810733705035423876) (lf 3277083) (lf 810733705035423876) (lf 810733705035423876)) (lf 797232803100295312) (lf 1044953874766020804) (lf 128108608643271)) (node (node (lf 4093878293) (lf 16644087928) (lf 4093878293) (lf 4093878293)) (lf 66524279021593) (lf 1712209) (lf 59930565189709)) (node (node (lf 55528357437477) (lf 1187952) (lf 55528357437477) (lf 55528357437477)) (lf 103916399665309) (lf 52233044189259) (lf 958515))) (node (node (node (lf 1302673) (lf 572024230805094462) (lf 1302673) (lf 1302673)) (node (lf 1053944579064430763) (lf 16912449620) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 13624729795) (lf 7181492323)) (node (node (lf 14429708439) (lf 3244363) (lf 14429708439) (lf 14429708439)) (lf 1466515) (lf 129206375243971) (lf 57731273498665)) (node (node (lf 6375612447) (lf 12886007872) (lf 6375612447) (lf 6375612447)) (lf 136901614280857) (lf 14430134419) (lf 139104127639757)) (node (node (lf 8412526037914533249156) (lf 126454038577176) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 9298023808193998979228) (lf 999919527894007962) (lf 8389599349)))) (node (node (node (node (lf 1597587) (lf 4464643554372395663416) (lf 1597587) (lf 1597587)) (node (lf 22542605918217) (lf 102266661453876) (lf 22542605918217) (lf 22542605918217)) (lf 12819325103) (lf 138553297830044)) (node (node (lf 1812111379) (lf 141304157634752) (lf 1812111379) (lf 1812111379)) (node (lf 7449485359) (lf 15435874400) (lf 7449485359) (lf 7449485359)) (lf 56630687948871) (lf 4280113054993776934948)) (node (node (lf 6789122479188201341064) (lf 1187973) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 846777897163571364) (lf 13758980293) (lf 1925227)) (node (node (lf 53330676293661) (lf 16912539772) (lf 53330676293661) (lf 53330676293661)) (lf 102816351084699) (lf 119311441748167) (lf 69826438324271))) (node (node (node (lf 1122439) (lf 8389615675) (lf 1122439) (lf 1122439)) (node (lf 97318121808009) (lf 119859250413626) (lf 97318121808009) (lf 97318121808009)) (lf 106115691421873) (lf 122610245099727)) (node (node (lf 29139004497941) (lf 3293453) (lf 29139004497941) (lf 29139004497941)) (node (lf 1450033) (lf 139653412798566) (lf 1450033) (lf 1450033)) (lf 13356277897) (lf 1062975421309026468)) (node (node (lf 102815008776339) (lf 14630821978) (lf 102815008776339) (lf 102815008776339)) (lf 104465954029718) (lf 7449862223) (lf 129207851638955)) (node (node (lf 11476983971) (lf 14362484822) (lf 11476983971) (lf 11476983971)) (lf 35738221977645) (lf 53332287348761) (lf 62129856913489))) (node (node (node (lf 1679505) (lf 141304224522429) (lf 1679505) (lf 1679505)) (node (lf 10994736874783114616866) (lf 12885819456) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9445602263833815416992) (lf 53332287299617)) (node (node (lf 47830836371475) (lf 3277117) (lf 47830836371475) (lf 47830836371475)) (lf 1466419) (lf 1044953874766020744) (lf 128108608413863)) (node (node (lf 12684861595) (lf 17046741118) (lf 12684861595) (lf 12684861595)) (lf 16711622837) (lf 12396716465226540220432) (lf 68727060930661)) (node (node (lf 95119098552483) (lf 16912621692) (lf 95119098552483) (lf 95119098552483)) (lf 106115557138605) (lf 122610379350171) (lf 974899))) (node (node (node (lf 1433735) (lf 141304358887647) (lf 1433735) (lf 1433735)) (node (lf 4094009387) (lf 125358687682646) (lf 4094009387) (lf 4094009387)) (lf 15235375299) (lf 7181459491)) (node (node (lf 13745439023113) (lf 3244369) (lf 13745439023113) (lf 13745439023113)) (lf 31339638579221) (lf 129207314800843) (lf 66528037642341)) (node (node (lf 6375858207) (lf 14362402902) (lf 6375858207) (lf 6375858207)) (lf 136901614182553) (lf 51132995625029) (lf 1135037413930598604)) (node (node (lf 56627600613411) (lf 138548666662936) (lf 56627600613411) (lf 56627600613411)) (lf 69823350956091) (lf 53332555816989) (lf 8389566565)))) (node (node (node (node (lf 73733) (lf 141303956185273) (lf 73733) (lf 73733)) (node (lf 3837174995301750325284) (lf 119858847760436) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 140200551866527) (lf 69825498701915)) (node (node (lf 10403094675) (lf 3219847) (lf 10403094675) (lf 10403094675)) (node (lf 7449600047) (lf 16912449632) (lf 7449600047) (lf 7449600047)) (lf 14430036163) (lf 128108474425541)) (node (node (lf 7969822190145161576584) (lf 11275378728) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 846777897163456660) (lf 14832771277) (lf 4501501009324950700074)) (node (node (lf 106113677910169) (lf 10201735192) (lf 106113677910169) (lf 106113677910169)) (lf 846779546229620890) (lf 118211661586583) (lf 131407411994831))) (node (node (node (lf 1122313) (lf 8255266907) (lf 1122313) (lf 1122313)) (node (lf 128104984289417) (lf 128655343566906) (lf 128104984289417) (lf 128104984289417)) (lf 141300197744817) (lf 140202699612319)) (node (node (lf 83418980732527781374738436) (lf 3244303) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35737416605737) (lf 139653681234026) (lf 35737416605737) (lf 35737416605737)) (lf 14564253833) (lf 57731273482311)) (node (node (lf 837756402579759250) (lf 15301910628) (lf 837756402579759250) (lf 837756402579759250)) (lf 35737953542169) (lf 16040730831) (lf 1062978719843958954)) (node (node (lf 15235113123) (lf 1187936) (lf 15235113123) (lf 15235113123)) (lf 68723570810925) (lf 66526426865689) (lf 4169459615997977296944))) (node (node (node (lf 1417373) (lf 140754468700348) (lf 1417373) (lf 1417373)) (node (lf 129204227498147) (lf 14362001492) (lf 129204227498147) (lf 129204227498147)) (lf 6644342851) (lf 436900847076114464)) (node (node (lf 10268893331) (lf 3178821) (lf 10268893331) (lf 10268893331)) (lf 3959840803) (lf 58829979639883) (lf 1071984270166999238)) (node (node (lf 14832378013) (lf 10201653272) (lf 14832378013) (lf 14832378013)) (lf 12416524441) (lf 5839167571) (lf 68727060930605)) (node (node (lf 125905692565667) (lf 98966247473176) (lf 125905692565667) (lf 125905692565667)) (lf 139101174472861) (lf 122610245066955) (lf 811091))) (node (node (node (lf 1695919) (lf 140754603065566) (lf 1695919) (lf 1695919)) (node (lf 11611234469) (lf 136353804124246) (lf 11611234469) (lf 11611234469)) (lf 55531042021443) (lf 15369789635)) (node (node (lf 3246879176145877778452) (lf 3309929) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 2213861519564692815892) (lf 1053962173398221003) (lf 13282196226605860028456)) (node (node (lf 14966595743) (lf 1106016) (lf 14966595743) (lf 14966595743)) (lf 4501284810151336230938) (lf 4280059004650550607892) (lf 1135037413527748780)) (node (node (lf 11342766243) (lf 105564391079976) (lf 11342766243) (lf 11342766243)) (lf 69823216705567) (lf 53332555767885) (lf 7852564533))))))
set_option maxRecDepth 524288 in
private def p2476684 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d66293873896972cc45a0839716862d2c5988b41072e2d6439987ec96b32cc44df893b02b20e5458a8a9b1686099c3e887c912fe1ce43418b2d10ba221c54b8137111202043208b0e96832d645a085ef150a20ec5508b618836221a5acc97f137e2d0c5a085ef150a20ec5508b3b083e2d7a5a5c8610e5a1fb25a0cb431662099c134826116822a1441d883515422a7c5ac8b5d16962d8443d885e96c32d0c5afc2eb07352d76394887710b92d663f4872d10ba21ec1cd4b4b8e72214c44083910fd92d064df897f127617b45a98aa110622a7c5a0860f00c92d0e598826704d226fc4bf893b071e2d2c5508b43153e20d45428b3d0bde2d4e31f863d01012d0e5a58aa116620e1c1c583a304d209844df893b07aa0f2c1e88b4f00ca293c5108b5315362d5454b8b4311121fb4399888096ab1a0c3f64b4396862a725a9c7d1137e25fc49d87e715ee1ce459d8a9b16a6216c44185230312298c5ac8b5516b72b9454e4b5596aa28825acc33b06652d5e35b86b10e1e07aa5aac7dd0f920c0418181c301761adc4f58a950b9207444148377140d2d4e49d897f15ee29d44448ae29653001c0e98b2896972cc41c7826904c226fc4bf893b106220ec54f8a8507aa2d1e0328b418c1a17b459ec5730ae2006a598c9bf12762cc459e87e70fd20e7c5a08b47154220c441d8a9f150a0f541e985ed169318340324b4796822cc459e87e9073e0e843f389bf12fe24ec20f841d1676020439e8b4f153e20d4542863d0bdd2d065988b3d0fd20e7c1d089bf12fe24ec59f8aa1083e107404084eb09ee2d1a59ecb31137e25fc49d8b3d15422d4c59d874116820e7c1ce82f105e62d2c00d4b4192fe26fc59e8aa116a62cec3a0873b166224ec5a78b49153e20d454284f7010210745a083a096a72cf45508b31137e25fc49d841f073a0e843f582f105e6006c5a4873f169e2a7c41a8a850c7e17ba5a7c3d516292d264df893b09f213bc5a3ca85106a2a7c1ea83d300c92cf659889bf12fe24ec418883b153e2a1459e84f9167e0e7c5a0c2f105e6006a59fc831153e0f545a04b3d8e7e2c541ea860f073e1fac2f64b31937e25fc49d8b3d02ae2cc409d813d165a2cd459d8aa110622d0454f8b15167d2cd639d8741051e146c0324b31967a055c4df893b150a2cc441a8b34967b26fc4bf893b167a04f405282f3015a04c409b8a85073220ec41a8aa1153e10742058b150102293c59f85410a8616ac42e8a751637222458d4b3d937e25fc49d8b2d169e04ec09a8b3d00360bc41cc8b470e761d0458a84f7153e02044188b48969f24ec4bf8a8510762a845a7801b05e22c925a7cb4f127625fc59682eb07322d1c5a5874096a317142d34b4f950a20ec550841f16412cf64df897f127604ec09a8b2f09f22c543a08a9f10622cf25a6ca85028220ec41a815915422a7c444885e969726fc4bf84f909ea2a14040883b169310745504b47830626fc4bf893b056602043d1854515422cfc418883b153e2a1409a8b1496632a1441a8a9f10762a8459f89bf12fe24ec1c4815707960f4c1e88a4f00ca2884277851909d62cc409b818500361a2c39d879d15362a5c5a18a9d168b22244414b438fa21f241a086f110252cc65428835153e20ec55087d1137e25fc04087a50e7619f442d8a9511122a6c5988a9c968326fc49d883110762a7c54283d309e2019259fc9bf12fe24ec39f873d0d121a2c00d813d026e2a1441d8b3d95422cee3d287a301012cce45e889f80a2227c4584ae1871e055c4df893b027604f45998ae1154220e44188a99166b2c5454f4b338fa225fc49d8b3300362cbc59a4b33937e25fc59b81c116662a6439d873f0a8a0ac40404b338fa22cca59cc7830d852cde3e8868b166b2a64599c833153e0f2c1e88a4f14422cc61a08aea913322640034b2f8d1213e439f4ae1827a04ec1c781570d1e26fc4bf893b051e0194293851b0bce18f431c808114ea2b843bc87a50e822cb6344868b00352b8637b880f07960f445278a2106822b82595c0071653014444c8909115d2c9e37b8692963f20e45508135027a04ec4df897f12762c7c040863d0bce13cc274801b00ca0bc412e8b2588360e62591c88910fd2c7e41c8aa1026a26fc49d841d163e146c032828316430bac1cc4b1f90722a842f3863914ea217c58ec88b1112293c58dca9b15c72b8c54e4b1995c629d258bc5ad10212c563b8876f00c92c4e27b863d0bcd2c4617283c507352c3e54e8ad1161b1bc44084b0b8fd22bb2584c757160f0eec4244b05894e168a581c80d0d812c0624e8aff89e611e257ec06d113a242c45e4afb917a01b257cc46d08d21ce240dc35f023d206640d87c710312bde2b6856f00352bd610086e295e7039c2d34af18de220144094aef894e2bb610386e295d71fc437b881295c716144038ae315c92ba63f9881495c70cec1a5834d0682281c4f58a2115c62b4440886e90de21bdc54b8a95040e079c022824695cf076418d4ae595c62b4440a4ae38fe6298a570c807103216145684adf8de21bdc54b867b15292b7651286f114512b6e53386f114d52b6656b8aa915661bac5604ad795ae2a8c3788aa695af1bb437b8ab095ab29dc2da8a9495a32b44569cad314be16d45314ad38b7616c453a4ad194da29fc2d78a9c959f20443f887f314c92b3609f800900c9) (ReplayFast.packedGroup 6 0x18944384beb880a2faa619c2070dc130c65c0835703ea2f944134b4b85d62d2a617c2c5044d30b63208c2b8f4e21fa614c4a70dbd309e1038bb4984b0abc0404c2389221b02610c3571051307e298886c97cb008c00f8be4983b0da44144c1b8c3221b260cc92d182f18042be4be58dd21c4c5f24c15874610ba609c7930d95304649c85bd1259303e30c8870981b1c4c5d54c0b8042007c082458390e214dc437457d8afa1f342c14c098fea2052603c955107a2492602c2eb07960e6a601c6251803202c4384bff89f217b25fec7ef10292fee175833317f3110c1cd4bf787460bfa5fac78f10d92fce1ed835108a12fc641b8831124a106c4aa4bef87a20e6a5f6c2ff12412fae175833297d3201c40a4be78c5a21c25f2c22312392f8e012802117bd2f8638886b297bf157c2c04bdd85c60d5c1994bdb8756212a5ecc63709ee17ba5ebc77500c92f563848bd386e6209a5e8c4ad0b552f3e1ae890d003a0b8c5c08bc1055e2f361088015035e0c5c18d83d901912f2e1b488269793170c4124bc788162c425e2c61f10e12f0e0cc893897830b8c1a88332977f1fcc4964bbd8c7616aa5ddc1e7062d2ee627c85ee976f0f740324bb585c60d4c19a4bb3911e20a25d0c88d111e2e825d8c58112592ebe0118bad80420c125d5c36d10552ea61828920974f079c1214ba58c7216aa5d1c6670d2d2e864aa883112a12e7e17782ed00352e764478b9b86ba209a184c80106090bfe17f87cf06112e663eb8304972f244c4868419082e02025cac88b10b52e4e4478b9186ba20a25c7c70110492e363b4885c9717125c2c585370d812e26248858a970f129c3714b858046007c1134b8387b6115a5c0c2e306ae0cd25bfc88b07b621725bec4a70e0e170c37187e70b4d2dee16c83b106012de6291806496ef199c3494b758ac21f925b6c51916d92c1e2a48b0696e71ea42a4808096e309a43a04b6f8fe620425b1c6690e8a1c7a58fc2010e121b8a58cc80310dd2c1e159808095c71a1c00d4ae18ff62c1a053c0a7153220fc4198a85153e2d8c5708ae3163e029c54c883f150a20cc54f883915422d8c570885f1536222454e888b1632293a5b2c1f503812b8e0538a9910662a7c41c8aa115c62d8c570885f1536222454e888b149e20fc54285e9163315ac58c4ae195c62b845b180a7153220e45508833153e20fc54289bf12fe24ec1ea83d300ca2dbc2f584e916ca221a5b7c0a715322b8c570883915420e244434b1f963e21825a9c26307412b8e0538a9910662a7c41c8aa1137e20fc5428ae112fe2d4c20e8881153622244458a4f0c722b8c53a4b378f062a5a572c51b0bd92b865b180a7153220e45508833153e20fc54289bf12762b9443b885f07aa0f4c032885b0a362b843f5838d0bd92b860538a9910722a844bf89bf107e2a145728b5310fa0ab431c82b10c7e0e8409e8ae1153a2c3e19c833106c603c2570c0a7153220e45508ae5107e2a1443e897f137e2d4c15683a10bc21fb44198a9f16c621dc42f83d512760f4c032885b0ee62a541e88a9b15c22cdc0f84ae596c6029c54c8839154220cc54f883f150a26fc4bf8ae510f22d942a285eb0712217a572cb63014e2a6441c8aa110662a7c41f8a850fa21f2457287a70a8a2a5c2f38a9b0ad6220c4448b0e96db146c42d4b698fd60e342f44ae5814e2a6441c8aa110662a7c441888b149e222454e8b6907a228841a08a9b16c620fc54287d116da17a42b58ae496db029c54c8833153e0f44510834110722a8441f8a850f9226fc4bf813b01021ea45b5caf1152d2da60538a99107e2a144df897f16d20e641cd82ad027602025b4cb63014e2a644198a9f107e2a143f58861163e17a25b3c25907392d9620f841d01012d8e17580a7153220cc54f883f150a18344df893b0c1e01941e9883915421f443e4897f16c60e641cd828304b2176c09d85d7010221744448a9d1536221c3f687a70a922b7c54b8811161e16b42d14b63814e2a6441c841b15412d0e34387ec96771a043f64b318e8a1a4258ecaeb15392bf657e8006963702c42bf40a7963a2a845988b3b014e2c6c53a40a78e6a1cdc1338269137e25fc49d8af7167e02042a084f50a8616ac00d80a70fd92cfe20f8643110d2c765a18a9f16762cc4133826904c226fc4bf893b10762cfc54284f909ee13c459e801b0102019409e82f30c1e2d3258dcb43153e2cc459d873504ce26fc4bf8b1d0816107c52780810a862c6c43f4b1d96622cec5a18a9f0e6a2c744404b4396762cc4133826904c226fc4bf893b106220d45508a8509f213dc2788b3d003602040328b43027a0bcc20f816507352d361cd818b0bd12d0e59d8b3104ce09a44df897f127620c441a8aa1150a13e45a9801b168304f42f44b3b966209a44bf893b16862cec3f58b3d150a20ec5508b411697106c1cd4b41927625fc598826916762cf45428835153e1f9c5a58739153626fc58a883b15422bdc53a8b43072a02b40968881169a222c5a04b4b927625fc598826916762cf45428835153e20ec5508af714ea2d0c3948b1d10b92d065718a4e96772cc41338261137e25fc49d8b4116762a84418883b153e2a1409d813d026a02045968b1500ca1ce4306854b0bcd2cee5a08b3104ce09844df897f12762d2c54f8835150a04ec09e813516a62cec59680650bce)) (q (ReplayFast.packedGroup 6 0xd641204ceb8fe2024404688110dd233a61258ce786762052672c7f1012202344038ce3134620443748cb50495338e3f886fb10213386419874d1091337e17382e900351d3e334874f09021a4266ec745139d336e4ac8913010602cc05c8b2a99b3222442d4cd78fe2335633487450dee1a4244ec90b1139334e049808d0e16129c2694cd1833210ca667c19716672ccc0364ccd8c321972665c4910b213326048808d0e261c8e1b0824a8a0f1c8c38f850709c5331e048808f068232944d74cc5816e0c0a5efc0bb17bd330e4028816998307d43614cbf8ac232f62f9857a915f22bc0284ca78c32187c6534cbb8122023c19d8405089932e61d1884a996f0ec44254cb586762fa2659c5ad0b8617244db8cb1933e32be2af8cad817615fa655c70b069e268a654c34d1029329e2f389ba91370d1c40a489991362262652c41108a9328e05d830299431d1c4234bd98ad62f62646c7ed08ea32342ec885a96a3039c5a84c9f87ee21ca64ec7d70f8e326e05d81d106860c1264cc74d0d2123ae48488ea87d311a428b848e87cf0fa402f83e6864f06bc193831a992f0d6464ac20704912ede1ef8bb69927148428e86b09923082c3714c8f86b20cc2646cb6d09f5322e43f8883082a2c1a644c5c314e9321e291848e990b29dc3758a7898ff31ec3b9877518fd320e4a1893f190319ec35a4c7f9692019463ec3df10bd31ee42d885d07ba2d2263cc56b0bde179c2d580a50c1e04fa5a4c60f169131de208888298eb0f6c18c4c73894a1b7a638c34b103131be3f98be898db20ec4384c6b89121ad2634c7f506822fa2631c1af062d31860ff833498931fac1994c45907a21c2621c4a30b5130f63fa881298771ba44094c2f8f0221b260bc5ad1031304610683349817201c4094c078c3619725e7c5ab0db61fb25d8c28b00c92ea637d881291b31bf4409469b929a236434d833b0f922f3c5d8469b91b21f743e4802300422ea44a68c070d362ec64a688d90fb61f240128021105616b45d8491d8d061b7a34dc94d11b21f743e4869b1232008c010836f175123664a6891d11b20cec34d8919179b172441448d9923a25345e688d906761a6c48c80d11056171c4968939126220043fc892112a222244aa8c1118052f962e3882a979b253448e833b179e1a6c48c882b0b5a171c5e68930923b253448e892118c62f925f6c70d10552f964a68c0b179a2f942d68bec981725344988be50d3624642e38bed90562f3e374870d0e0e2f3a5f2c69b06c6246248ec69b12320dbc5f28c0b185e2fb449689290ffa24f4413870f0e0224744a48c171281302e5f287c71816034449689390ff2254444489550c4a30444384c3986de20aa618c1e7048d2fb64968bed12712f965f28bcd18152f9634d891906de03442d68be5105530be2d68c1f86de20a260bc023003e1bcc6174c1187e22f72605c9310d3624641b785c71056301e0688be5970207d45f248d9925a1ff4386893c880301b420088c1120a23625fbc3f710e12f0e5fb885e975b0f8442e4b998cfa1fb234dc69b129a30445d683470fea2efc011802117312efe1a38c08975b1a6c4a68bbf0d3625345e1892901a224845e0841112aa0b8c1a8833518222eb41a7891d040e25046248bf1900620425d6c69b129a2f0c49480d112422f042088bad12a92f0e34d894d069a31825d6cc111743200c40a4b978a5e307a5a3c6f110312bde165844c921b00940108c16918b0b941e28316914b01b445288c48d373044068869b121a2bdc4908b47067630e25a3cbad15ef24345ee8357186230ec4948beb0822301a486c7dd0f92008c0108ba112522434490833f060924365d089291226243400e8bdd17020b8c1ab8bf112a222244aa883d107620e44928935128a0f445cb84f706320c5c0d78b3d17861fb41a48b2d123a04f406281e3168d1a6e57b8c1101a21a6c61e833b004600846058921067e24a44478beb12a224943fd82d91889302e5ee893907e2310c4a888891815310e621892c9817300c4aa469b982203445e189290d3624846058c63900224b2605c35d17d6249416c8bae8d372bdc0688c1118162f0c494835d01e61a6a605c93918160664494888f111a0d744a8895517d6202c312892518d2318c4904c6980462dee3fd8b7a98cf1fa439d4c63911a25545e08c1987e221c257bc93101a22bdc60c4bcf92822e8c49e4af78b862bdc494833b105603cc3838713123a0d0c5e7892095ef244c486801d067e0d24490891d17ba2e0410181ff15ee169c2d285470316020260ccc11183224e44968c6312522fb601280210afa008c01085f10c02254442f83a307b62fb260ccc11004a00846308929111e24e460c895098ab202462a4c6586ae20aa631c021003e06640824c6198222f0e010801f1786041262fc3d110c1317609e83a098b71bd44094c5987b6217a62bc80310e131563cc886c98a72024628c78910d9313e0c58c4d855e1092625c62510e92eb649087dd00461f245d64ba3804a008c5d14c498de22522623c411178131161d8830698871fe45f14c3d987630f44944c418f12199c3604c3f8cce1b1a61ec33b01e61a6c4908c39868630e25e6cbe312591a6e1718b8117ba10344138713179a1c1c4a046958d2a1f2c34d4bcd921a007435d8bcc98770cec1a48c39923a30de3898826986b) (q (ReplayFast.packedGroup 6 0x35b600a80170d1935a63f68b550cf62b8c4e18699015e35ac4e1888b136626dc4df85af00ae01544e7877b10ba0f6c4d38d6913a6172c40386f70222331c40b4d699a02209c05d8375133d35064d78d411ad2274a6b5c6e91a4935a66b289be9acf11ec2bd4d65936626dc2d78d638b92267c6b0c1990cb9357e049808d1ab63576239846d09a5356e049808d00e6256c02b89170962123c2694d41935e26cc4db89bf0b5e0244046880718d22fa45b789a706760d2c37489a3049609240f382071a812b8e4ad89170d0a2b8a6acc08f011a0cec1a6811f133d35064e386ed138532c66ad89b3136e35044e985b10fe632c4039806f0c9a35644d78be90122023c19d8ca49ab316c440387f3011e02346ac4d5b936626dc6a089d30b62201c3f98cb1011e0234039806f00ae014c3268617111626bc6accca9133e339c08f4d5783a20c126aac2c50449354e24884d09a8332c44db85f100e601bc02b8053137e193430b88891a8230844d34d41936616bc047808d100235046a8c8011a9716bc6574cb1936e26cc30c85f100e601bc02b8053137e193430b85af1a96274c4448d51134e354c4008cb09a9726dc2d780d11a95354e047808d00a6245c06f8363019a04826a8c0d1136e30844e98d4f8b62352e2af8d4a9a9b015c02985d30c25352e403858e9a83267c6a081189a930e944d54d47816202ec18c89a69a7b16cc69e4d45815a05026a1c06f12b602a40784d41816233c269ec801195d34ee42d807300e2015469e8d3a9a7f01cc0388055110221fc42e885b1a760e1c69ec26b037a06fc64687389a7701cc02b873d0e76175423b84fa9a730b143de4d378abe15ea69ac1b50fd9349610a89cb0cd23492698c091011a0d8464a4d018b5a26cc69889bf13961a3c02b80550ef6340441989d71112216c699c5f119e1340667885f10c02275c680885a9a6326fc4e58d2f93b620e44058625139e34b63c2886c9a5715cc09f4d298cd2349e3a286929a4b33743494cfd86c20cd234cc699133e172434c899f19fa17144db4cfd93a61a644cf89b30abe1ff405881150d1e16b40498091011a256c02a89171a4a1ba437d86ed19fa268c4e38249035e07c4061801b0942134c23d85809a4b201c690c68f159d343630088468d33343434c8d2113ad348e1b688269a43272c4df88331a3618044d94d1b8fee211a678c55f0afd3336048808d0676325234cccf10d1e16b434c8d1b13a6333444589af139e0d3468fc6f7103133363478cf100ae01546664d1d8abe1f9268dc05700aa2224666c77b10b91a666788ccd0d32340c42f4d19841a1b9a68bc20d0dc5340e02b80530c251a66079807300de015c02989170192005c051809f09fa17bc32686991a0534563fe85610afd2c9e3f88b269a2717cc2bf4ccd99e21a3c02b805500a633343bd861310c1333667880f30d1e16b4039805700aa014c48b89bf0d32274c447877b135e21840cc85f10192005c051809f09fa33342f746998fe2203c68680f3042a272c33486930d321bec376847b1346271c66985ca9a1b33744e54cf389fa17ba5e2c3f7178933c64e585ad19e2274c686874d13ae344c18a831119fa33ca689ccf113a60e8c05882151a25343667889d3074602c410a8d0d1a27269c1a382fe9a1b1fc44e58669062a0c4467e869299e71fc41ed89af069a33cc40b4cfd8122023437486fb0496268a678ccf11396337467e4d058d1a1fb267ec9bf01e60e8c67e8d0d1a1e3412688c3f71805343e3fe89b29a1b272c0298917108226ac1e880ce9a0b0e8c67e80f31396340410a89cb0cd2341437486929a0b014c48b8d049a171e4c3604d05819e0c444134d019112273c4ed8785101633e267ec9cb19c2275a67cc62510d933863fb8ce099c7157c10dc6010afd08564e58ce313a633e410a8d010cd2070c67e89a303a2269c10d842b8b92267a10dc9af1346342c05881c30b5a0d2468382e301a20c5c1d1833307e234141a48105043610aa685c1c31a130b8c18d4d0199c6274c6808357134d341e2d680ff1a0b06644df4d038b86274a680c1d106c2268a10acce313a608541b98369134607444d3421599f2338c4e981c3139619a467e89a3042a33fe37c89ce842b272c0e1866919c6274c67c8cfd134607444d388c51356210410a8827111a26fc4ed89cf0f0a21b43128cf0842b272c0e1866919c6274c67c8cfd134607444d38091011e207422b83db13ae1c1c67c89cb139e271c3a689a30cd21e0c36182150f7933f6048808d0482092c0fa86e90e12273c59c89c699f3338c4e981c30122023c0468cf9135e33f44d381d113460dcc125881d0e1211544e388090822276a67ec36919e20244047880b13b61044446845499f3338c4e981c3139e33e439189a303a20b144d385c9137e267c0cc834908660e8c67dc35705c60c5a67cc5c30e0e26dc40689c68e470244046872299e3170c4db4ce98fe220146784ce38b5a338c4d787f1038633cc67489c719e31bb44084ce98fe233a4678881699d31fc4048808d0dd21bec67489a299e733cc67bc81919eb1bdc4e74cf3900a271c678c33b0696268c048808d040e0902677c453079626aa675c7930d8533961a8845699c7070c67289b719d6268c0e886fb19c6269c40189db188e039c4cf8ced869e2062675c091011a33ac40289c7040e) (ReplayFast.packedGroup 6 0x2132697c6251a5933763fc884699632f3c4df8825111234ba185cbcf1a06045418587e70fd2386c33d89c30d3232c466e89b30ffa340471689b3011e023442b8821022e351c4cf4cdd9396015c03981151a060c2c3f38ae31bae26ac42085f10cf6270c4eb89cb19ba346a658cd6b13650c2e02b8cb1179e26fc4e589cf061622244ed8e358c4a1e1441c880b10d90c2e5e78d03136635ac029891712b6209c71689c31c6a20044d3836f06161ad4359848910b238443f5857301920c7271acbcf1a0626cc6b58e2d1386209c48b895b1c6a38dc35a830b8616078459e87ec9c6f2f3c4d9855f0b5a17c46b34e358be226cc65989a69c5b209c4e787fd1a0238b44d380bb085538b61b689a30df234926b5c70113861ff46b54e258f061c7270ec199085d386e039805715c61a0c7144bcf936e2f3c4e985c3179e274c6638d03136e15ac08a85a51c36222444183251051386e68189b70ad604545e789d30b4612442d2891712b6276c0768e1b0fda199459689cb15c638744e3882510121e4c37486c09c3b245c4ad89b7022a2f3c4e98d030ad616940768cc70b46386c3f68b2d1396276c42b89cf1c3a0fc4192882b0d9e271c4048e249c37386c71a8b9e9c3b01bc029891712b601cc02b87e91c3a38b41cc813e9c6b11bc2f74e33911a20a2718c74d108d38b671687ec8e6f1cdc2f74e2f906236b2716cb2d08e633ca715c893105138760388055122e256c70e4bcf936e2f3c4e74e29802e02946794e2781ce267a712ce1f1c4720e44374e218e6e0e8270fc7890f0a271c34189ca9c3b06fc596826c9b1f01bc0298e18979f26fc4d98bcf138e361e4028d86979f340c4d9856b022a01cc02b8d8f01ce16ac2568b9f179e1fb42f7868309f92e7e48b895b173d2f3e073856b1c361fb45e78ae30cf60cd409e89c306760d6c1aa835f135626bc4d389a305b20e946c04e1b80de014c1758e1985de04fa6c7cd0313661fcc6c785ad0ad604542f8899f094e16ac0768ae30fda0cb417186e3134e1ba41a38cad0faa205a70bc67b1bc138563ce887e9c2720144084e11922e256c66f87ec9b1f363c6634de586e211326c7cd8f1a0615ac08a89bf136616ec6cb8819100616944ed8ddb01ce3792707c80910d936f6048808f07e236f2706c7071049310637588091881382e30f8c6c9c130fc41984e078d421fb2702c7891631363e049808d0dd21bc46c784d69c07159c30d85b50b15380619587ec9bff20ec6f74dfd901237ba6fdc2e50fd937e603880730cfa19ec3d74df78e061ac26fac2e90fd937ce41d886c9be3200c6f7c61f10d937b633d81e70e0a1ad26f5c3f710dd2e0e048808f06d22e0a6f4c015003215d2646c11510fe01c402a8073016202ec4d3835705c60c6418d882710b2078438086a1191a09ac39f87ae9bcf19a434948bf917e01b26f2c99f069a26ba6f1c5670b1d378617187ec9bbf1e4c4364ddd8fe21a4a666c34f199a268a6edc88b18ed37662b3861b0b1d375e00b813d19e537561dd87fb10a1374e3f78ca1906632826e8c5bb1029373e3f584f9165e0e5c2f74dcd9066212a6e5c1c30d25372641a884a9b8f1d5c4284dc5906a211a6e1c5ad1b831c344124dbf911a024404784111b7b0d7422a4dbb9b76268a65bc837196d36ee64b89c697b720dc5ed484f906e0ec44274db983a2088a6dbc07300de19326dac757108d36ce3d987389b630b941cd4daf880a26aa6d6c3bb1b571fec4254da990560d744494da7811e02340738da586c6047a6d1c2ed0fd936863c1866f0d81367e38989a2995317046544d9d9ada1fb26c9c7ff03a22dda08ac05700a604546c986390c25364e6c989ce99df33bc4d74d9b83a21a5a677c091011e21d443683f1107a33ba6ccc5c7183d365e2dd8b6e9b2b21b443a883d07e22d7c4d54d9380ae014c30985d5022a15ac4ed8cc70c3236544e988031b2e364c69689ca9b2f276c08a8cc7137e015c02986130ad617544d98d9513a6200c2dd89c30dee2dba696c8391a5936564ed861901260234039807100ae245c2e18d8d138e1ecc40487891b2a272c6c989c30dd6199c6cb848f184613426cbc07100aa006434487410fda0bac1354d958f12202441c886c9b2701c402a87690cfa1cfc3f682eb05da09aa6c8c7430d21363e25389c69b1b024c0468d8b894e1c1c2e184d69b13170c4154d878fe616ec5864d858b7a35826c1c0bb060936063fe8d7f83a20c026bec2c5085935ee0e886949af3199c3f24d77811e02346bac0e706b6047a6b8c7f31ae135ce34187389ae316fc40b4d6f81ce047a6b4c7f30b7e32a2663c0571963014c30b411580e601bc326805700a6185c4d989b7137e32c408a8d6905c6274c3f985af134e31a45f489af0676222c6634d698be235364d98d4d1abf0b8c4d34d4d900232ca08ac9b3022a1fcc40087fd13a6269c4e18d41911232d61ab8ca58e1a209a08acd4d0fda01bc03986470bae32c430c85f10122023c4ad89171a82222c6b48cb50cfe1a0400d8d5f0b96329408a8111015d357e1ae8d3b911602440478ca4996b222c6588091011e270c6af8cb513a635ac4118d3a996b26cc4db89bf0b5e357c4458cb10122023c40785cb196a1c541b88d3b88aa115c43e840b10b234ea65ac9c3136e222c047808d0d3235bc65a81169adf024404781111949)))) (q (q (ReplayFast.packedGroup 6 0x3bc61b98e9a9ddf1cbc2f64edb8b822efa45ec1e50d6522c64188edd0f2a01b445e890b11623b6c3aa875300a13bb624484789dd7123435c4ee98ed61ce428b86b09dcf05641cd4ee5830a0e6a771c7430f793b861308398917722ec0364edf850609b276ec6070782212a76dc849108e0f041df860500a13b663158870816f02dc1e08302916f014447d88b69daf18b42b3858a9dab20cc769c74710913b462fa8a609d9f187c6964ecd8e1e20aa765c83110913b263338a64913b227400348e191f62382763c5f51941319e63383989d8b099c1cc4ec387962172760c74514d120b638985c910593afe3898ea89d7b027c0aa80cc9d7706c40f84eb9808a045a75bc1b9036e0e6275ac26d07313ace02285c9023d3ac641a8eaf8bea211a756c1c306013aae1d188489d5317244154ea78a361df2752c7130b8620b2751c26907313a8617283989d3f1c4c4154e9d89121ac274cc49f0b453a5e31c88869d2b15ac3f64e8f82f2054c0d14e8995a2204273dc35905d60cc41038a671d1229b474a8e7b1d3629943758a6a9cf73a5c52f835905d60cc41038a67136625cc5f582031d1229b47478a71101239ea74ace9714be0bac1ac8beb1d1229b44d989730662080c7478a71040e299c74c8e9b1d2a29aa74dc70f104d3a56175835917d60cc40fa820714ce3a2453689b312e6080c7478e9514e13a6640483591cf53a5e1ac8e891d2629b274ace7d14c93a4e3898d889d1f22347474e8986b22fac4078e8915a2039c4f285c114c53a4627a84789d1f2204441854b03120202746c56714c13a261ac8e8905d60cc41038e8b94ce2b6c7094e8786b23a1a744c7f10fea299450d8e8783ce2312742c48d0d613a0e06883369d030e841cc8157166939fe03688bb114d1de63b4873a8eef1ddc03187789b3b02b46ce48e59212239273ec66710121e243614e7b911e22345358a6f14c629c44188e3f18061e241f88a671cf3081c1984e77900634b273ac6f91a7139ce55b880b14f139c610683389cdf018402f877a9cdb179c147815716da0192735c4a50dc539a631a88709a2f1a1c68b4e67940e2a6c5508a39058a0fdc2164d4585d61fb41cc839f08323512732c419160d398e156826c9cc31f4440a4e5f888610ec1984e5d80c2018c1f24e5b86c6039c72e811f0982396c4144e5d82b606940bf817d1892169272dc5a70b521fac199833510f6313a72cc18b0849395e2d78d369cab0c6c18b81610191394e20780e30665394633787e49c9f28fc1d58a549c9b00b435a4e4b8cde1b0a724c1db0d65391e3fe857a984b00ec6124e4590021ffc5324e438a3e216a720c4230c86220a6cac993010135960c385aa9ac7159c3f24d3b8bd217ac23a84fc9a0f199c3348aae9993074434948bb921222ea663c2d90fc932ce23484fc991b186c2c44bcf8b622dba59ec11513a6270c67a811513a626fc5e789b3119b201c6cb40d980da0364460890511992cb616c830088570cec69d430b81a2164210bc41b067104564d9842b13861ff44e7830b138e10ac10b8bcf1a06331c4df81150be2270c3758667136620340378053122e015c59689db1112220c6598b3d1aa61b0259ec48f07d2005c23685710bde1fb41c9813e965b157c2d786250b12359c6a94589901a162a215c217179e0c2c2c28093011a256c0398b3c842f2f3c66389b3137e16bc2f88b2d1112085c4d78b83134e2004657842a842f26fc2f88bcf136616bc6b18cc7137e2f3c08a830b165a22242f889b31c82157c2d782170af61ff440089c3134e1da433e870d10ba1acc1878826842f04545e7830b138e331c4df89cf1c822cb44448055122e11ec10b86e90de61bac41389a3138633240ed836d0ed219f45ab421788f6331c4df8115179e0c2c4e389b3139e2cb44448cb30b92267c0cc85af101a024c0468c8d092212542c484d30e1a1c4c4e189a30cce1ff424083491a0e1b0c08181f7042e336c677c75b0d25323608a830b138e273c66388891966220c5e789b30abe26fc2d7880d0be21b043e586670afe270c20d8c8c965b04545e7830b198e26fc720807100e6276c3d98cef10ae214c18589c7139e1e2468189bf179e1894406891712b621b46ca883d0bba26ac39c813d165933be18589c7139e276c3c48cc7137e2f3c312880d19de276c4df8bcf0c4a17c42c28d649c83273c4e3880d00e201cc4e587af0f062c8c4ed883919f138c64198e309c7f20c467c4e3d9062211a71dc2c50f8938de4d78dbf13b5354e049808d1aa53536375869099671e043c4887f13b52cf638684d909ae12242584b0f85d60ce2185c30b022a331c58788891c292c3e1858d030d06331c65987eb122e256c59e85d90bb635344d58573137e2f3c2c2806f13b6202c312883d10e20fc41068b0e9a9b09a439f8859073d32ce6818cc71c6e1c1c1858683022a17c43f68cb309f217bc6c78dcf10a635344124cb3938626cc3fe891700ae123c66f89a70126023465984d899bf245c4ad8cde9c6f38dc383830b0d06340c029891712b6015c4d9861710021da44d386b10d6607842448b3d1c2138de1858707137e1a0c5e785f11c6e275c3b489b31c731ac42af85af1acd38de02980571c5b211430b4e1b8ff236d21cbc3970fd90c2e383830a9ad716dc6b04cb185d61fb2185c9cb061632c46634d478756) (ReplayFast.packedGroup 6 0x2a745088aa9151e29fc5158a43180a296416c81d113a226447dc833b06b6360c4fa4ce79f1e200c7d28ad119ce3eba7ddc95d133a27ac0a589e89f1f2b245508a831f1e23345384faf95a23e9c7d78a6d153a28444c889d115522a3c5218a7f1456301452c8fb9901630142f981d110e20ffc1fe8fb79f6a0d0c0a5c5610be6196432e8b97116a23440cd814b0afd3ed632e818f08a23ece1d18b2c9f5f2e847d78a091f63200c40886f7141d3ebe4018345143628845118fad8df6365a7d5cfab06960d044fd4fab93fe0d1450c4fa9868a2052602c3a518093e9e41e883b146d3e967d28fa7150a18b453a4fa78c3e18945394fa595422a0c30d8a929f47096c39e4fa1953a17d45474f9f8c82190c0094f9d8a7a151c26b4f9b9efe11cc2d34f9984d23a027cbc94d153a26444e88ac113ea197432c819503223e562a9855116653e4e0c281409f232a842fa8a929f1f2ab437d8a149f1b05fc0d14f8b855a0ac40e04f8984161b9a670caa919c22aea7c3c07f0a863e163a0899304d53e0e41b8833147d3e062a3854308f13dfe01e80390b4d3df62a384b09ef720d44198a8a99d719bc4048cea9ef32a642fa8a8a9eeb3dd455f874d15593dde0c2813e9eeb2afc7b88aac8d331a644e14c999a0e32627b9c90911f63dc633486909eb33d6455c874d154d39360158e4c9edf152c3d98f6d80f619327b5c02b00520c6a7b4c68b0c930b9c3f646458c9201f43224f6780f201d43264f65906e20c45234f638d121fb27a4c18901e13d067a48f409ec31a1436f4b37966e2a627afc6f90dfa2aa27aec2e70fda06d418b4f5b86320c7c17381ec9eb31d1c3ab8aa49eaf04fc2f64d6b947228c44f08d6b14693d564a789d300c93d4e54a85c113d93d267a48a750b7227aa7a8c6890d16006a7a7c0ed06653d3641a8837146d3d2e167828904fa1cea7a4c5b50b82279a7a3c95f0b6a25ba7a2c8d50bea257a7a1c837196e211c3ab8a229e832a7453f85b713e93cfe01c803b066d3cf6030813e9e7700ac014831e9e7300f401d86e69e6f1ce44c9877e9e6b256c0db8330931706c44c54c0b8dfa302a798c36313bd3c8e0e88b7a9d770c6c18c828b03d9304e383882a980b0b644cdc33d1afd265e27c847893271ce41418740931f06641a48432931709fc0f54987839e2dda4c1c5af1e6125fe4048c1292f71fbc797401b9296006a4b7c93312dd25ae497896a92cf24ac4b3496392a6258a4afc93b12bd256e4a7895a9217255c4854909928e2422483c923120d241648d890491fb250c47e48fb927e23ea476c91f11d9237649388dc91ab24dc46a4977880a3012040c9170101234e48b88d2806f009c01b497380563aea488c2a11e45011e0138046808302140204043810a010a020c02f0081010e017804281032444040401380260202008c0110101003e00780808037263c00d496f92ee006a4b5c9730035259e4b7801a92c7265c00d495f92fe006a4adc9930035242e4cd801a9213262c00d490792ce006a482c95f003523f64c3801a91f7260c00d48ed92c6006a46ec96b003523564bd801a91a7256c00d407780ee006a03ac075003500f601e801a807700ec00d4037806e006a03cc079003500e601c801a80a32374028400791ba001a456c8dd115901b647d806c916b241445a48a3920a228a450c9071141232e48388d29193241c46548ab920e22aa461c90b11d9230648488d491732424464467991fa19e2036c8c300d922d6460806c80a322e402848b391660142451c8b500a1001e4518006914322840034b718d162dc2799c7571a353cc63fc8ce2971720345c54d9d81563672714c5731c5135c61a38d709baf15cc6eb4c8b807a322a584c7f7161102de3fd80b69dbb1fec76e4ee98cfa3ba271fc80b1c7d0c9e1768326993f20f464f4d3f911234fa5fdc41b17f5304e3378c129e5f200c409482d86ee20b273ec6eb1cf9399601e8e649ce30bb47384eb386ee3aca729c35b1ca532de3fd8cb697df0b945f74f2d8dde364a648c68719211d3e3fe874e98d316d46344b73807a2dca0cdc087033502fe01080be83ab008c0ea40db8062036a24cc0350931126e01a849a890b00942424483804a120a2aac08b0aa92c7e3438b1e8083007c02045578116155a021c01f00853cae4188ae09e531c346c44ebb84fe3aea761c88f1d853c9e1b488c49e4702447914b83911e2e0a6d3c5c71b4d34c63848d30990f00b464344b1807a12c22adc0930ab5032e01480ca819300a406440cd80520332167c091059d0b4e04882d285ab024416a41a7811e069a023c037008d06a604781a88347023c0d14b07807a2c1a078c03901e1033e01480ce85a3024416841f3805607ca0d2c08f0349084601d8210891f00b424741f1805607c20f6c02b03d907be01581ee83d700ac0f54e8f811e3a3a75ec0291d7932ce28b8cb287d300b41f44f2583b2078c1364f2384fa0b42790c2eb1cf13c7e33e876b0d653c760cc833f085d3c6e0b286171e33018c1f74f17808a047a78ac4f70bcd3c4e37b88109e2315642684f0f87e221ba786c4af0dcd3c2e27b87389e131fd45784f0787e23bea782c4f70d061e7c39c4f039806297a73dc4051cf53c0627b854c9dff16ac52f4efd90622c6277dc83110dd3be60af86129def01140904ef58e521aca779c62d10d9)) (q (ReplayFast.packedGroup 6 0x17cc2b08bc513fe4024414837513ba32b62de8caca01316b42e3857f01762772803cbf713fd40164e289851665400e0cc8102a003263c1b189f89fff0d144094ffd81ce16927fdc1f903ee2bf27fcc6b50d620a340f54ff586b63fce0738332985f0b144c740f98a6a3e9407c8c2f14de2a7c5168a8114262b2c2d7887107ee296c7e08fa9158d3f063868b9a985f30bc5688fc1159228547d48a2e9f8330bc5688fa50a6a3f047f58ff3144e34b45144ff38a6a3e946178ad11f823fac7f98d2d1fea2b027fbc54f0cb13fd67d48a0e9fe728347d48aba9f831ba44368fc10f02377c728881115753f0637487031f813fbe6968a6a9f8320445594e518cfa1da439c885b10ba2db47f44c2f8a6a30bc5418a71152628bc2af82d90e1a3fac55f8e51150629c42af8aa10be616bc55b88271f8232bc4fc4fc186760dd452e83a50af63fb45964c2f9f4a30bc3868feb1f8229ea617c70d1fd63e9429a8c2f0b5a38347f785af1532377c54b4fef94ce377c5344c2f9fd63e9429a8fef185e3fc643883f71736293a7f7cfaf15153fb623d81c3190130be7f58fa50a6a30bc6ef8b9b1a2229527f5c67d0ed2216c42e86b10a463fa60b28612985f3e9429a8c2f10e20fdc5cd8a529fcf157c2c54fe58e022b0c6288ab49fc72fdc5274fe1858a0cf42164c2f8ace162c2488c2f1fbf19ec38086de9fbb3eac40a4fdb8dfa2fc27ebc67b0d6103e6322837b01f13f561ff83fd16653f4e3f483329f8334b453e4faf9a5a2a327c7c82906ba0d8c4f14d6b81a20cca094c1291655339e04580870cc126ee33487e48a5b2c545db885c81f303e41f88ce70a5a28e451989fd142e28d452285af13763ea452149bb946e28e451a861b146617cc6ed8fcf1ad514b62968fbd1df226ec5688fc11fae3f5430d8a7f1f52280a77cca9514ee186c54349bb9f823be44dd8fd314e526ee4dd861b1f5e28124ddca07180a1044527452d8a5a210c4208a61150a281450f8a9114e62a2c2d78f8f16460acc3d184230d3726ec009800f00222352296c52d15a21a6c5548a091f52288a34dcad10d36280450d8fd99f5229b234dc69b14fe280c7d48a1c8d373f5434d89fb1f5a28aa34dc69b1faf28147c7cfa9151d1a6e16c855f0fca1a6c7c7887e8d373ea434d4fd5940e2a747d48a208a5b14b47ea8a65152a16bc53b4fd58b5a3be45008a6314be286c2db89e510520dd46028a489df316b477c8a750b7a20a41b189e69df316b42d785b31f9227aa296cef914ca2a545118a770a5a2a1a472c485000f001c471452d8abe0b642c587e50be619644c0893d08c7118c296857f0af602d428488e49df33be45308a5f143629bc2b382d916461f94333866914ce1e745344ef99df229cc50e8fd394ea15842f9857f0176279c7e7c5c91f930d8c4144ef99df2281450f8faf980a10445264ef99df23ebc2f9855f0b1e19742bf80f513be172479888289f5f203c34d4f8f8cce19a4505879d14193be62af8a9f14422c8c16c87e50cce19a47d74ce79f4a3be429a8ce710e23e3a77ccfa5148e3e9c4384ce79f4a14d4673887114e1339e29a8fa519ce21c45414ce78a6a339c4388a9299cf339c4388aac99cf339c2d78a071df22882673cce710e228ba673c80f10e21a6c55040f999ce220c7d280f9148e28ec51a8a33147216bc4058a370ac23e9c2f989a912d2162c2c786590cba21c4436852d02d60a7c45288e911f215ec7e484810f12155a7e4ca33146e158451c85f30af611fc24d40f981f23f3c7e88fc9145e202c50e4fd194e2202c52f4fc99f9216b47e88a83101238347394fd1901616bc5504fcf95263f364058a729f972ab44058a769f931f547e48a8314ea20242f98e730afe02ec7e389e69f93202c4068aa1156e17cc67880bb13f23f1e3838fc586c6209a07cc5351f4a03e45178a1f1436288450e85af0ac217cc2c7865d10e203440c783f71f8a286229ac83d10862a4a07ccfa501f229945008a6314be29bc6028a490a6a16b42db8cc713c924de42d885f07be2c5229aca610ace24bc4d9893681f33e9429a8a09152a2ab453b80f9150d239624288df11ca2264339849a8f730ff406c40f98b5e159c2f989c11302163c32e887101a2063c0b583fd07ee29440a5835d08aa0d0c07c8827066e0adc37481f5044914d67d285350f7228545038a030b5e17cc2b0858f0cba21c4068818f07ee27fc7e2c35d08aa209c19b833305461c1c7dbc2ed04211ee63dc85ad1df229d460285bd1496331c4f34ef98b5a16cc2d789eb180a293c663c37510511ee62b08fa5101e1ee434d8a9f127626fc6028a4f126f162c2c7849101a20d7419987e90fd60bb41778f3f126e2edc42f8ef908a124de5b684790a4a148c42d469b8ac217cc2c5858f0cb21a6c2968cc70cda19ac333803519e202d449b4cc78ac2331a49bc49b000e23a23dcc1d1150626d44ba8a75180a17cc525887107fe0ff41ae8fb68a6b3e945498a85140a2a44539853506760d0c5e689e88a6b3014526855f03a216bc4dd8937137225e42c5858f10e221b406883ff07fa14d41ae88a5104e0cdc47c86e903ea087c15b8455089e063c5db86610a021ee42ab4fc38bfe12042bd4ce79106339a7e0ca211f7f287c30d8a1c9f7b298c5308fb98c36297a7d7ca970f3a2a62673cad11f4a3e3c7d38ce714da) (q (ReplayFast.packedGroup 6 0x40ec8284d3390ba216c1ee900916910bf61a1833d03a20bf4828903d10b616bc699503586860cf481a886d0c4a369c81e81d12075410642c8b490512113a6d3c99f1b4e26da81ed0411f1d40ee3a18c7d20721a4c8048b151a0e1c1c5cd5009a012246a81ac85d10b60f7408a8b490012002c006891b198e33e44b7502f93c640262e48f8e9f67401c1bd903d201240bc81d86190c4a411c7d98115136e273c2b58e1f0bd2363c3f64fb385b20dec7d990351266331c6c1891aa06b31f46c18b15169218343c090570f0a29ec3068b49162a40d44f8504785b2411a81dd03b209f36f4438503ba0763ece7d9885ea077413c43883f10be2216481d85af06ba11440c7865ca07721c41f88427207540be817903ca0a71a0c39d502f86f6414c8039009205e413a82ac5c31c1940be59683a3074a40bc42f504f9f662172804c1c303a24024828885d10b60f7408a8b49005a24fc35c870112961e244a1500983a20dec82a86190c4a414c8279008a0a7014c02a811507ca217a827d053209e1da43ba8b491cda15ac53e878514f5413e8298a770ad639b4307904ea01307440e1837b10ba216c72e860f07ca416452890090d66295c33d905b8f12294a82cc86b0c4a186442e885b0c1e04541d1878105b20dec18180bb1afa415e02d89f3206a29f282ac2d910e20fdc5289009104e0d8c4f190550ed229546968a56a0ab21741d18ca2a01340243c48a56a0a3414c82889c30ed2273c3c289caa0a724fc3b489470f0a252a828cc7d18fe413e58a904d954e1e14552504994aa1e1452b503d90da1894824886f07e20fdc81e8dbd05b2411c81dc2d9165a0c141d180bb10be0d742278289169224cc81d891aa07b21bc1fb82d91496360c81e504990da189430c900705b2074443783f1209236f41ae8829208e412c42f83a3194641068208c7f1266171c48d504b98fa2164228844f05120b3c5a4807b1266171c0d1504990de0fdc16c892b135e2944525856b1cda2d243ba885d0746328c81e4c7d8c1e31f2823c85d10b60e8c1ee811506062d2405d90459266331c48d50438ad639b2820c9ed198e29da81fc3ad039a2cb281ec9e32077171c7c750398df21bbc4f98fc7156140de2e184d885771ef43dd82bb1f2940be3a1860f12562d2458a877514aa295c528866903a2409637c8692a00f268c48f90070c321894501856b1cda2d24307860d06f640943c0886b205e27fc1d290351e3a277281ac56b0b8e16942d180e501c204fc2f7854108de13f47bf8b1520671a2c12f873aa04b268c48f90070c321894501856b1cda2d243068deb13fe2edc42e828910de0fc4812500790da401c817c91f1346283c3c2902ea063157c2c7502f8a5a2832816c2d9075e408605e8302a03f407c41e8a70a03f407c810502b82fe114a814c013001e00ea813c67d0eda1ada810d02114d9408e2a987baa043404c500501f81f229bc53889b3125e280480f86190c4a297c2b58e6d0c1a2d24813902114ca1dd4811502786760d0c41485c713c940961ae844ea04724bc4d9885d07462edc52483f7085a0b145354e6d90be216c73685e8a043074449789b3165a0e8c42e885f0e86183c5358b150df2379c534501f925e26cc80f8a6518fe2fdc524501f925e26cc0e88c05149229ac37c8d2914d214b649b860d0c1e14b23cbcb1510b90e0e2a18cb281f314d407c8383145e286c4fd8a210f2e28ac7f8cd971f631bf451447979442287c30f887107ee28641ae862f8b8620a21c1c797070618bc54e4dc3940e204c37a8a97094e039c2d4462f940e0d1440985d18dfa2a6a1c1c79714c62a145038a9f154203e429a8ff11f62407c54a8fbb13d602ec6e185610afe0b6418183af0c6218bc2fc85d1137a24e44be82d9060a0c0c0e683a3113e2e3457d8a9907fa094c1c1501f940e07447f882d9060a301405d8a4f198e27aa7f8c33b068620a42e389ea9f633ec454a8ff110da4076380901b952e40563c48a9a9f63281c6028a4f0b0a0d7464488288f2f03e43cb8a1514e22a4c7d8901715913ec653885f30ac23eec65689f88f2f03e429a8fb1202a1e5a80cc6030bfe227a80acfb1068a374480a5017868a374280acfb120270d147d7c8131ca31bf45354c9b85de1fb23cbc5350f2e29bc5488ac70c3e21c41fb8fef14b6331c4fb47978a6a3ebc30f862b0c52298449a897913722a3c64d8a870f2e2bec45d8fbb13d2394465680bb0686180c2ff88af075a073417f4e518c3e158c2b28979126a22740e28fb48f2f0ff443787810f2e394454550118b4a403e06880fe9f6b0b647da4c9b8c3e0b6464d89e91f77171c7e44fb58686360a7d7c2d90a6a21c443683f70f023ed45308a8f149a0d747d788291516171c72889e919362a1a7dac53510e20fdc1fe83ff07e23ed4536894f1322274452c8fef13ea039c1ad8333066e1fac17682ef00763eec2d6814a9f77169c2d284ad0952192c03d82109f6b14d443883f707fa0ffc7da8fef1f1e16b42e38fba9fdf17cc2b08cac9f6b21b43c0887107ee26cc4978a4906ba20a42d685c713ca0d0c7f78a69126e17c47da8e5114c93ed643883f103a23ed2806c7011901402e2b185651131331e2e38cc6a01329443808a529f63284c5008a050c3e4024508886d0f023ec45048e51141a34b45074fb18b763ec2804ca051402) (ReplayFast.packedGroup 6 0x25c1c0833d068629244f28cc71e050e064b889b1125a3b7443882998c5218ac65b8605207e227c14c8afa812f29b41a2881512f6170456886f513ca15ac82c8a66800705c4500817106f603e47b2809700060d0c1fb8a4913ca331c1c08a5e8b071d5c5bb43818c4a26c4496897107fa0ffc1d88cb71dba21243028381113e2bec458886c87031d7c53540998f262aca04bc0f906f63d940b88003068a29b2001c3f70006025c2d68099172226b204cc003012e0fdc79180990b6e1c6a04bc9b1012d095e3128ce6812f0fdc1f885cd0132025c018802f006625b4081835d031e115441382b70dd2089204bc3b105b202dc81f8b2d175e0ff41ff8cb70c0a025c1c08baf016e181445788bb0c5223040e2858304ad1c6e5248a6514be02fe1ae8f28813317341d88b2d038a0b64181903f175e0ff41ff8cb71dba21243028097115e228c46088c7017e02643f283810e36095a458c78f14d519e64f2907714bd04ae073811c80070ff41ff82d9076232dc76e860513622ebc596903f06063c8c0e288b71146231c095864f14da170405f800501321f94001897b0dea19e42c1c8b110d904ae5fe8a6c812f0b6481f83031146025c467812a82e303e40b88fb515410b060b6865c82e303e41bd8f6505823ed42c1887105b20ec40b8837e8b07160c14cc86f05b20ec414c837c8b072d6c503897d127226f483d833d149e0ec44378583117632dc42486090c1622bc3b18a95203a2e6a83dc583117632dc304860b207e22ba5adca07153a0d1454e8a0712f62d6c40a5079817a0c1a83bc56b0b8e3ff2839c1c520cd3f762b280b50afd0b061bd80f91eca0ffc1fe83f71fba3ed4503907306860b0283ac1f51cf90b064f58a4f07620dec7b282c1152a21243ab8a9aa0e7293c16c83b120e6328c4f55073940e0b047918a94858326f449c897d1f762e6c53a86e9203a1c0454d8a97196e1824305906d117622bc3af82c10f7941b63198c549fbb3f747da8a06a0971864312903514053f767da8a9d068a2ff44bd8b5b96b616fc37a856b13d6416454b4fb58c0232da7d9c35b1f652e5e3148b969f5b22ec7da8afa853b16ec5fe40f981f20a745178a1b145a20f451089fb1f5a28ac7ee907320da412c50c5073907a21c441e8625143a41b450c8fbb13be066421882c5145141c65148789144941be5138785145141b64d389230a5a28a4513878510dd412e1a489df1f76300c50e504390be21743ba8b48a03f19ec3594fdd907a269c49183f107ee28641ae852d105228a4513878510da248c4d38c7b144218643128a1d2096410a7d6ca2d144227ec2dd8fad134e248c5118c7f1fb93ed6457847d1139370e4618afa853b03e414e8a9f14c6281c16c8fb5149e0e9419e8dc3180a0c0c54a80bb20be27aa6e1ca071f6a293c19e8b5b154220f45038fb5149e0fdc4388619074a0b6419e8a9d060602ec4f588150b5a370a7dac9bf127631fc54a81d118f614b454d874315321be46f34d3395361e1454c429da03e0a745098acb1a6627dc7da8a5b20d70fdc8304fb5a0723ed45635069a03232b4833c5630aca22727dacfb503a23f0455550658cfa1aca831c8bb15f622fc45088af203211f281cc5bd177d3f960db826a8f730ffc3dc4d33942634cc1a28ac706762f32699c83d1ba22b1c6998a5b07ee3eec6018a809a67284c6e88ac7107a34cc0e88aab198e2a043128fe5173534ce5968a131ba234cc5634f8f81a2163a699c3a3107a331c540862510e20dd421380f307e2113c22882b71f1e2e6c08686e9066e07d410f429da03e03e414e883d10822afc50a8d331592255c4ed852d14ba41745c687690cfa1c3442d86b305162d22699c83d202e285214ec29d142a405c5649039067a0d0c6998a5ca0c30e9478e505f8b92370282ecc05155941462af8a82a073285416c903913f202ec8288a5d074a0c0a828c9db12ae31fc6ab8aaca073285480b8fcf159134ce50a89db12ae31fc63e8c7b155a1d0c58a81d12072379c55f42fd85da0bbc485429d85fa0a746998a1120a23eaa82cc0e7208d415e3129030a0a3268c48f8c7f141216ec50786f7159d34ce14e833b05fa0d1419e834314b234cc4fa903b10e1413e2b59007041a16ac31b9028a08f1714820c4a70b4d40ee30c86252075401e10684af205134ce1f88d33200e21b281ed03114fd401e4e9894f18fa31ec5608b150f0a2aea7d9c94f0b5a2b442b580e7200d34ce4e9894f0c32189453f856b1cda410463d429d85fa3ecc6998dd105393d560428089044d0a7614e83f107fe0ff47aa50078666169c17682ef093e3cfa7aad007207a21b47aa878f15813d5680389d113223d5281ec9d1132218a47aac8bb13a2274c4a7894d05b240b481f8b2d060a22bc1d180bb0a0227d41ad8451089e06847aa828918f50a7680388711806186453f856b05b20c1405d902f13e90a5e14b829d043d401e0e88dd1129e274c63f8aa89f670bf48038fb288fb158c23e857aa00f0bf480386250c320fdc1d28f1d207a41162d68ad10b7615ac7fe89f4a07b0fdc1d28f1d207a20544fa503d902a40ee53f90358ad640be07390098b8a1692803c87107ee3ece6e88a58972f2e5c32c4d339ba2284217ed0071f660cf41a1902f206a34cc3128da7208a40f417e903b18f534ce8279007206a0d0c19e82fd1a66))))) (q (q (q (ReplayFast.packedGroup 6 0x28545508fad15910a662a985110f75052e14c80030296254c54f883d15363314437878515321e2454b86830f020ec441e88490e861d5c54a873b203a40b2662c00302960a644a98a9b153e281c5318cc51cce27ac30c83b1137a24e44be883d196e21242fd86090c161d7c5428fd520ee18cc53a4e6787620b648484cc58532052c0018953153e0ec4531897d127226f441e8cb710921824305908e988b17245f64953940e0dec4478a4f074a0cf4733429992a60a6481d46798dd23fe214cc953029633147da8299188a189430c81710cf1424e38686b2853320f41d882d910e242441a19093107a3b744968971053142461a18ca2998b424430c8625198a425465b46798cf2298284ac6010cf22302662d093198a3ed44b85093936218042de8fb2998b32dc31486050c0224b46625091907a3b741d88cb710921814300892d136225c4535908f8ebe2fd47ea45698ad2162a662ccc501f141ce0458f94978b1c0441549538296000c4a98a13111e27fc1fb8bc50c32187c3128a051406418483b89dc978b223c84289fe92a7052c0018bc514de254c52d83f720c227dc842861f20e62a42842c3f71889254e8428a910c3e254a842c953210a41cc4fb508d8e0e30a2842c0bb0686189454082d906ba3ca46ab8aaa92a72b0c41e887110da34b41f8835d0f021e2455e8ab50d06275c4a987070dbe1b8425084a5041a083c4b1903fa0520bbc0748332978b223c81f8bc521022924526861f107a21b47f7878913c6294c833c363182540fe81f9066982717246094da581ce171c6d25067a10a419c30c86252102278c83b8a4aa0cf20f416c906710e1421641e8a5713e60fdc4388c030c3241dc53e503fa10a40fa845c2ef05da259a844c739210f214c2f35085907a0b648338871180621bc30c878920c2292c52990838ad62c162e18b04a0cf20f41fb8a49125226b44b690830c3218a431280f9149615ac2e185a50b4603b424f896703560bb483387ed0cca1f92841c86d1a5a1e043c48a5514a61a0c38386e10dbe08342508faf12cd40fe8358a56998b0d0c662903f113d42061fb8fe1874a3f825e2c83d151a2f1452b507f89b21ac426a852120fb14ec2ad507b9eee17b2839c6190c4a41dc540504b916a179a81dcfb5140140e635b898b0e7d40b64c586b2a02f180c05e8cf09fb319943614faf8ae6326a7d6c3451f5216ec7d74f97957619a45544c4985da2ebe34587ec91a3061405748b5830a17b20cdc19b116a2342285c6610a161972463c20f0dcd226e1a288d88f73082419847b794f6247453c414b8296281c54e834520f62a6a327c70318510eb60738c491ff9052e41e83ad0c9e21c41ff83fd07ee1edc4d08961140a284450085bb1136052a3dbc7b7205a3fbc81c8a8e8f6f41f441e887107ee0ff41ff83f110da405c547899113a227d452c835b15821e24559814b118e2b42327c61f140a298480b8a8e875b3e5c32783ad142228042dd8603141e2efc41e886d134221c41fe83ff12c21e3c45a88d10b760fdc0cd8b6f0f6e19821d6c3ad0f7240b25adc76910c11ee61a1883d10e20ff41ff886d207225344c889d115821e3c81d43ada0fa20f4436887107ee0ff41ff83f105b2405c4a6899113a227d45ad8ac10f1e1e2457d8ab320323eb41d681cd14fe157c18380b50f71193e3278baf1422412c5df89dc975f193c5d78fd90686193c32980bb20e602140825073868618a4315883d207225344c8907310de2b043c8903ba0762bea839d039132225341a1862901f240ee81f9018975f193c5d75013874a0dfa7d6c9d3129e0fc41fb903b06b629627cbd0131f5a41cc8168343107a21c41fe9039207e16f40798f969f5b3eb4839ca112072280281ec7690d6d3eb67d6902d9db629b2662c2d9075e33127d6c3430c5218ac41e82d90b7a02ec7d9903d10de40e44a6899115821e447ee903f205a0c140e28faca07b02ec1a1862905b240e44a6899101f232b48398304a02720f480989a11346247c4b08a11140227742dd903d10e221b41f883f713fe0d6c507878f0f12282c81d8a030abe3f743dcc7b90b1d40f682589dca027404c81e907d94da0d14535907b8dfa3cba81ec83d10e20fdc1f88b5b19ce20f4436887107ee0fc47d4894f13a626444fa8a5906b62b043c7878915663f743dc903d207715ac0738333066e39c4177820f1e7e413c2568bbca02740ec8098a6ca07718648228bae9f67022c04386629e0715ac7fe4baf9f5240ec4fa4b5b8b7629647d989f481f30ffc1fe8afa8007000c07c837b1eca28bc5ad8a1a8ec71d8c4c34b5b94423c0c5158b5b175e21c2781ca211e0627ea7d8c56b20b13c0e2dd8fb1102138761d58e1c9da3269c00780130022241a5d7ca210c5218ac300884710960ed41d989a512ca24845d7889f15f621bc3c88a2896b70fdc50c835d07fa0ffc1f88601134a2594490884b108e0e8c1d983b508a2063c5ad85bd175e227c57d86290cb92ebe3ae8a2896b70fdc50c860113be331c50e86250b5e1972467c5b5150523063008ed08007000c07c88c1150a298c2fd8cb6918f039c62490589183000c07c8fb514c205c62fa8cb6800705c40018a70812f199c3778696800705c4531817101f2000c04b8a009163004c007871b802223b204bc37b1eca025a1c0c01112b5040e0688102812f) (ReplayFast.packedGroup 6 0xcfc40082d71aad446e02d8027005643fe123824b05460b426abc00d001600242e1911b0e1a1c4c6ab893e97930e1487f8bc88613074418450ff8012002c00683850b861c343898829127e23b40e890fea22f0b1410f50ff867624bc40082d7060a02ec1b1891a9aff24bc400800d001600246bf86e90e1a1c4c383893f11da23f400d81d10b0543de4188db49fef1e243de412b8052009c0954d7f870a35fc19d8d889aff1fa4726893f070a24bc40082d7001a002c00485c310563fdc05d8d7f12353fde497880105ae003400580091aae24bc40082d706e624ac1dd83029aff0dd41bb892b11da0eec6bf4d579aae23b279dc80106052c0e3378b029c5b074437c90d4959b048408e817b03490e1687f8933070a255c49d800900160034716896321ee17c44978acd128617c43f4800d001600246098707120a3934413893f10ae1ff479d8d4b120d2b3649d892f10162b347fb870d127e1ff433382eb222e20f449350ff92660024005800d1c5a258c87b90ff1042447640f911b805a009c02e911989aa41f426c50ff927624bc2af85f10fd20034005800906c6241487f88231c9a24fc3fe82e3195a241a88bc55f05ae1f9288ac2e312453fde49d85af0abe00b4013858909223fdc26950ff927624bc2d7855f159a00b4013800d00160024412870711fa16242488ff709a10e1617590f70012002c0068e2d12c60e14444805900ba43fc440854b222a1ea488b8080a22b0024005800d1c5a258c87b838500b2017488a91178c7e184a88ac933001a002400588fd101a43dc7168963070a222487f88810a96249c16b80810f4a251c49788410cde157c171890710021f9287fd0f70012002c0068e2d12c60e140c590ff0842020287fc05900ba18f430949178e0e1b821c2c38500b2017448b8612870b22244418b2305661fa402d802d00ba00ac20f8385010221743d190ff0ef52b363f5800d0016002430c86250c36255c46a88891646220c1598917083e0e4c8898080922f2c8c444888305661fac48b805b00b201742118081159a444e2a285ee9c5b43dc02c805d1c5944464468966a21f102c4468882a21b1e0471f50f7927600340058009125e43dc4b1860105c60bac4838cb7124d442e300884aa2131d5c00d51078ff244163008bdaa2070eec4285101890211fc59550ff8e1a1ad287ec7430eae1adc49f50f7927624cc87b895705d6249c41e90fd1a2224aa87ec92f0016002400682e3120e20041758927126643dc4ab880b111e2e6c389814aa1f71e7c7c250f98052009c0cf80e3022d43de02d80591112217c17182eb07ca376c1ae841117362e44440854b21ee43e4071810d01020a9c22a50f98052009c19b81170562067c04050f786ba016c02c80091e923e3419b84550e260ac416750f582fe0692879c36f179943c63f7834f17d12c0e3c18b029bcf074c6f350ef8eda1dac03250ed901a1642875c47121d314ec25850e7892a125c57e50e587c20f8c0324b7990ba216c1f083e316f12ec642e885b0d6605945d843b58abe16cc1da50e388ce12c2870c39b05020e8286fcdb1073e0aac76f50dd83ce1aca86dc7f707760cf40e890d4a1b31fb405082f10079435e37c8f70a1471ffc85150d58d261f8418050d386ae2e04198809d083203c2868c0a7108628e2867c1e70eda1dac18b831b02c20192866c8372197029c51c50c9937e0044007895ea18f19b416d87e49653072c5944e09901239f443781f51c11142633386eb10121e2428486c0a18b0d5c198450990621e24404886d0a6600d443790c502ee1bac33387570fee42743dd88bb114a23cc47486910a66116c28484990c4a1552862c29b1cf9430e40083b1060543061b388c4a17f190485ec7a7110d3b761038361048d02de76e87dd016d42ee38890b9808a135259cc66f167142de35586ad0a513e163f48f84a16b00440098038a167034481850b18dee28225dfc5bf177d42be3ab87c4a15b1e2484e50ab850e0b3a854c2bd0859429e19f8ca2a14b0a3c1f250a383a234a2850c86d1a5a1e24557509f9a5a28326dcc02f006636e44c0509d811602243e1503f907a0ff481f4bd78ee62f5a84dcf5503a2270284cc67d0ed200ac01686b6a0f300d40188590875f0b641d790789af712043ac8d7aa12f19a4598464f8cf6193a2fcc5f90af5417641e8bf714ad3fc61a2833d14b1254e1d28d7c876b02ec2c04003a0ba254c517883d134a25944908a211452000c31586291fe20ed481fc79110dd3fc6314862b107a26944b2892107fa0ed645d83b3076a22bc302875d108d0ed630383b510951ee617687b88007254c517905d1fe2000c4228893207e28a21d9c3b3212b1d7c424503f907a40fc43840f5a06203d4678503f907a0fc41ae886d134e248c3c087850f12289c51286830e0e1b8436f820d041e1284252903f0075423e5108d97143541764a98a2f1442000c5168ff1111e28641fb903b0c32187c3128a1f145227ec50e888f14320b1480e907713bd40ee8428a18a05b1c04359501d869206642184ff192a628ac5108a1b1fe227ea800c67303ee1b0a7eac6830ed21c0c7d6d02d0e7533167d5881292a7052c4a98aa11f6a29c24a9c14b00062b2c4a98aa1142a223c52e8cc520b9399e45588b2998b223c52e83a5142a2b14162898f200231144fc49538296)) (q (ReplayFast.packedGroup 6 0x1fb430c800d0012002c00d85c300ba24fc006800b001220ac2d184910d9e43e662088fca02300ac006800b0012197430c861f11aa15ac2e190109dbb453c3f18cac9c13106c4404c8d87f20fec5994be790762f9a4a1c02b00ba24fc1c2881919d21bec4a18e79123d01661c28059021a06940be8332805700340058009005625aa119c567191900ae19d805d127e0e14006800b001245cc4a78f6b120e08cc4ab802b120a0d0c19f891f12ce3b7447e801b1cfa1e240fa8e09066220f420288dc805708cc4ab9173129e0cec006800b001243e41f8802b080a249c49d883d180625bc095c5c7025500ae0058009001a0cec7b5890700b200a4013892b067a247c8c6802aa1f30cec1c2833301a2039c4999057127508ce0058009001a0cec8b9894f1ed6241c119892b067a247c38991888057016c013802b22ee0902119c33b22e6253c1c28411111a0ccc068823321f2039c4999187206220344a1912d110108ce19d838508220cc4199888d001600240068f6b120e01644828343123e4624119845502f6068a8c8c88d104d02062a58080a31f180469b518d865e045c0be81a4a317223c41351898676450441351878c32220a82bc80b20ad3dae1c28f6aa30b18047174edd804e00ac3848edca2e70cec02e893f00b6009c0158ce91286461c8b9891f040e090412382a50dd20b448c28b6ea2e7461c02e893f001a002c00486fb06962dbc4b3880322e5461e02e893f19d2250c19d8385001a002c0048e79066623b437d834f16de246c40380e712dd46161c288051006250c4ab84111cf1460e2af8590a303179c8bfc54b0e7105be3d1863d110d05b60b6816f10e145f619785aaa2ef0a9416851298762212288dc341102542661ad80e717d540362d88be899070ce41ad80f0928f01ec078405d92960034004800b1906253c80688fd00ba42644a3802d00561e0c8bb86b90e8645f4413888f1256446c894517d805600b48bb86b90e86017484c8947001a00240058c83129e403447e878306c20d7447690fd125545de641870d129d45c64048002a2df0abc108500d805a00ac806512991da43f616286f30f793d1e08681a280bb002c004800d1906253c8bb8907070a016c016805d0056258c3fd8f4712ae006c8b890fd0dd21c3c38088ed11fa20243c480031a7223744b3835d080a0cc40fa821100fe0ac41548fd90d6e1df45cc87410742179427d4f47929644a400680090016320c4a791710e0223f4374916f11da258c87e8385005a00ac7a386b70cfa251c3c18d3912ce0d74446833122f722048bcc2b1042145de1c2802900560d5c18d4f47a2e21c048b7838500b60174004869d0efa1fb47a3833106720d8c40f88830b3a3d227a3c00d00160174108807f05620aa44438f470e8145c602d802d00ba00ac35c86b50cfa1df28b7c3611d361c3c8a0c88d223544a6004800b001a258c87e838500b60164014802b0822106c49583eb124e0c7441b8ae1120d3d1e2ef84fa9907320c4a1802b005a1c0c6404c83801a002c0048c8311da3d1c8a088052251451e41b8848a2671fcc4b54f47870a0cec1a29132990700340058009228e23f48b78805120e1fd48b889671e8e006c6418810a2eb104444051738822255a89dc7830f793d1e1ac800d001600242d68f47025644ea7a3c00d001600247a3517180160024006916f120e1fd48a388fd06822bc400d516f870a00a4015835306350a6e14d82950859451e016802b228d40f633e903ca1fb0034005800921f945b61e8831ca1fb1d1c3ab90fd121219f449f4dc98ff217ec6e4516b8ac217ec2bf5169876e07341805167883a0e628b2c8371b59458e13383a0a2c31684268515f8a661b028aec6011b5944b63d3912ca2b70aa439d515984ce10741d05157877610b2810c801077240828aac7851c45454e384882aa2a320d46d6514f87761fec651514d855a0e82184c0bb0611355e6ab8846a2971fec4245141805a00ac37486f52281452646f88a7008202ec2415095855209b246bc3bf2129228e45188d6a28f1c14640514590023fba8a1c609108d44ee89d892e88bb117427142c18c4e0b02641c6e9005a00ac37b86f1190545066408942a1471be4851513f8176430a89ec7ef102544ee2df8904a27315743f6513787960e6289ac385005200ac1ed831ca2673dac49151278816220a88ac3c507310e1649d91270709393615382ce87ff20f41ff8ed8870b00340058009070a256c17189070fea393440c9115102144c63f98cf0829b10c40a6842c829f05440a78cf0a25f0e2c13546338c662fd2896c7a9010144560058009001a0b8c483838512b60d1448f8347123644544b3833b100620144038957128625bc208820701ce0cda895c203081a0cda726c00d0016002400d838512b61fa437486f71c9944a649787f3102543f6016802b21f94456006800b00120e144ad83412229449e006800b00120e144ad85bb12d54496133873aa2470d0414e896aa24320f46f54e4d9c9a24fa88fc7f5175144760c5818507392b3602c8029004e2b326bfc95b0b7624ea6abc60112750e161c291149793006c336c2c520390e161c2800d001600246bf89631792223c6ab891b0b8e447402c8029004e048408e80e5034919ae335866d1131355e004800b001a35fc4b18bc9070a24bc447892b0176) (q (ReplayFast.packedGroup 6 0x1a0c038826d167a0e8c02b91d913ae1dec43051d98fd20e8c1dd83b1135e26ac2028398a3af0244046820706be09228eac4d709b2119c24751d396de26ca8e8c4b108e611bc39c51cf8ed6122c39c854908f1473620291cb02aa2c428e5c35106314726382877ea38f0f7c58a4ea187a23a828e2c7450e39470e19a916f066547064048e22a37f005c06451bd84d21cfa8dac31b062e05848da51bb85ca0c5c8dcc3cd079e01928dbc2e70d020c6c18b86b30d6a058429291b5851e01928d9c6e9138e19f435986b520d22ac417382e909123b728d8c41d0f4a221a8d7c709175546b61b6836f008d46ae02384d2a3531a0435b51a78ae618ec09c85e8a34b149c0b28064a3472c541f1885ea343081437047638fee1d8a8cfc643233b1054441519b911646663d484131101465e4468bd48ca7194c2175195804a008c34a51938dc21b7c250820d007946362d7917aa31302a47a45187933e0044009800f120945ee0cb86030cb945ce3f58331066a061c07850eb89b243ac26a515b8146032a877c783144d439618d80a318fd2de61618b328ad3116c2b4400980122de286cc00921c942d600490b497af00245eb50cf801243ba3cbc0090f2d41a600490ce976300245d8504f80124362736c0091cd9410e00490428a5b00242964c7b801231ea803c009200d40a600490289f3700248274937801224da7ccc0091f3101de00480769ecf00247b34075801201d201cc00900713cfe0048f3e80f3002403c403b801200ea7bfc0091efd00f6004803c9e73002479c4e8180123e6a72ac0091d0131fe0048e54976f002463f4b5780122eda5a4c00916912d3e0048b5680cb00240324b3580122cd258ac00916292b360048b4e804f02ec0cc8027159a041483488a9008545060b2815907393bce41d8ef2a26b145c27d512f850244ba896c28705a13b7600487e9007600f437486f11db944960ab813ea02321f42d5500f84fe09aa76ec6e311f935fe004803b00720d44171833497a70f6c0af885e9653057c0d1494f82b2050248ac7690036245400482e30ed223ec49f895b0fe2234c58a83e3003600ec01e8bd310be253c4b38b2915e223f46abc6830f3a1b9a5e9c00905c61da447d801b127e256c37b88d3162a0f8c0b1896b12be0c642dd8b2b86762062594c33b069a0c640638904929f222c48a493f801200ec01c8b8092770c6418e836d03d92456004890b007600e448a8b8112b5245647d86f7100624544af491b8d061b9a48acd9712d50c1631a83fb10e90a5e240847f165109e6333814f0256073c13c427b8b2214cc2c7412b96ee261c09542799ff62bec10f8279113d073e0fc82970d85053e0e7812b838e2caa02ec55f0b020744013847f060a0bfc3f082dd029e1a4c450827b116500ae1ac84051e41009e0e582db06090076208800d86b20cda005c0ef0665002600e800d001600244a78d7f129e007449d800d001600242de85af123625bc1b1812a803b017449f800d001600240158027003a246c1b1835f1229248e34187a122490076013802b00ba24fc006800b00120074491835706a624525d0c79d110114c61628e751c76263c2988554803b0024006800b003a25aa4a5c18101e1247e3168d2c803b017449f8027005600340058009003a259c1ae8359122b256c476890f8df6206200ec0bb00ba24fc0158acd005602ec48f890f00ba24fc3ff801d0b01243e02e893f03a21ffc3f18304803b00ac05d805d127e247c0e887ff090211fc182805d127e1ffc48a801d0fc6243c2bf88af0c0624ea48fc91f001a002c004802706c2256c015805d127e206437b894a959b0edc0e982fe92af034419c494f801a002c004896a925f308c2d543858ffe301202dc0ef0671009e013800d0016002402d8957082224bc566800b070a1044198888d23221c1c8bd494385622202497c02700b6255c497894f0e2645045e9492f804e016c4ab84111285249e284801a80b7016c418805d127e1fdc006800b0012006c3ab8d57125d0206807821080b7009c015805d127e0034005800912c644d448387ff0102255c02d918b1742256a02dc0270102255c02e893f001600240069135120e1ffc493894f0e0e1c4c44788fd105220242e185c900063b7446e805b17d502061c284111bb602040c4833281030e142088ddb11160cc444082b10101403e158915a9ed7224422849338ace24ca02dc05b001203c4197807b02f60b3c22a4edd870a00241988335081e03c26a5c6011c35243e487801d05ba0b6c44c40278056017449f800d00160024013895b1a3e006a566c94312b524ce316858e9257066407f4927805601663748818804f24ec013891b0b922b32014c6011cad009e0138957001600240068f6b120e24bc495802b070a02ec0cc8029201e0cca016c6011db900a61f8841b20c2249a013c92f0052009c01689331a96246c5668059022e034482b4d4b805a24cc312892f001a002c004801b1ed6241c02e893f0ffa24ac01580bb0332352c301866101fe0034004800b1ed6241c015838501a2035419983f1202143e638384d2a0230664487801d1e3a10c41db82bd20e500b6495800d0012002c0958905033224bc7b589070176006c02e893f005a009c808912d0cc2153c2e184d909a21c1c24890f8a25b0e14004800b001a24bc2f988d50ad6) (ReplayFast.packedGroup 6 0x9a41d08ea10bca2dc43d98d31041a07cc0e0402d867e00b2915cdef0d35312e4df922b189548c617190c4a45f187c2de922d8be61972914c09500e201bc039883d245148ae04a807100de01cc4379121245320ec4d5869b244f15ac658522593a61fc434cc9bf102620442d685b50d31415e2d79056a44706bc0f6522186962ea290fc7ff000548763ad88aea4371e244e74ba98fe22ea290cc7851ce9485e34d92158fda484e2b9857111a54846048808d049606bc124520f849609240d781f09897312c4db4cab99563332906c7ef1021482e3a38d3897d32fa44cf52098f661cea5f4c34d17d1481e43881730b1d481637e89a2a407182c4255201906221c28ffc08f011a014c090811f013a03325bcc2bd16f147f63af82c30f793ede1998fb7066d47ee3fc8d36a3f31c0441351f78f022c628fac1b7074147ce2b887eca3e302ec17f51ed81aa18d42c751d986b239e26ddc091011a1ba437886fd1b752d062b98b409c4f15cc2b880c911a6387e0f0831c9b1f02542f487ed05ca363a29bc83707562122297c52f0a6e1eea6adc7852241356627c85e699ef1c145764cd388d61fb2571cc3313451a666ac834d1c4e26da04ac09523da271c02b8e1f23d6024c04684d90d9e134204ace1f23da271c34186991366270c047808d00e201bc0398cd3133e33dc5718117012a1f5c1af835513463b448ec8d80812b16b4669899f1c3e47b44e386830d3233dc4e1809513a61fc440a4ae3a3da271c06f8ae299ef47b44e38d5b15c5334e2d691ed138e015c70f91eb138602544e980f30b96334c4d1834f19ed47be18d809d18fd06460c8865ca3db26cc04a89d323da16ec4df51ed9c3e270c04a8ce913a547a605285e8a3cf11cc25851e58186045a8eec347102538de19c82350665387e04a89d31c3e1fcc4d94e1f812a274c33d89c7100a19f44e586650126023470f86e90d3e20442d68e3709a1387e04a89d30cf6271c402867d13961994049808d1c3e20442d684d71c6f12443608783139d387e33d89c7012a274c37889ce9bf304f41cf4db78b7626ca6adc08f011a0cec06f81169a4f079c388824a9a4b1d5c4e74cf599ea274a653c7e906b20cca351cd97136508563f78f12812b1f9c049808d00de01cc02b8115012a08544e1867b0cfa19fc34089cb09fa234c2e1870d136612c44df84d30d46273c6538db70c8e17b409e89ab108233644eb86011a15329e6538215138619ec4e3867d139619fc03980950b86273c3c18df9136e203408a87e7136626fc02b84fd00e201bc2f3869b107e17cc68589d7164621b44ed4d0b8e8e3372653c095137e170c4db805700e608544e1867d0cfe13f408a87e700e201bc30c861b23c923de2fd88468e4b1fe46864215939e1a3c04a80930122023402b82150dd21bac37c89c713461a0c6c685c9136e267c4d991eb0ffa134c68086db017609241b689a6842b23dc65389c7042a275c28489db136e1a3c049808d00ae47ac3928d5b08e6134a392c095136626fc30085c9133e16b408a87e700e201bc039881d0e4a186430d887f0d361ebc39885e68e4b19740cc91dc842b329c47b8215134e1a3c08a87e90fce01bc02a807300ae342c42d877b0e561c943458689122a34944ed8b2306ae191c41385ed014a1c4c8e14d25842a269c08a8d0b10be0f444d58b83135e23dc4db8ca7138e203470f91209a1723dc4db8ca7138e203408a8889137e276c3128d0a994f025434189b30ffa349247bc5c30129085604a86650ffe085434185c311ed3266410881d049508564e582151a4d23de34489c70d1e025408a8d5b0e2620744d18f2d0e861d5c298c85b13ad025604a89b2886b1d5c34843bd8fee326204ac9cf23ce015c65391eb138610d4049808d09b21344374881f0e261b3c24884731346271c8f489db111a22244d789d7137e38dc71d87830aa6272c34588d3012a268c4e187fd0fd219944ac808312261a4c3488f2d038e11fc4d388a102563aec47b83bd018614c44cf51eb88da123a8f4c093011a136426886cf092231044e34d0b9c3e34b443689cb107a342c4d551e7994e270c21a80570eae1d144eb89cb11121a0c34489db138e123c6a98c409a171a0c4e388090d161a2446987e90fce01c4037807310da21d441d83f10d3604f471085ec994f10d408a807300ae19f433f89cb09fa342c3e387f913ae22244e789bf13b634b43f38ca6a3cb179c34d4d0b9a16273a8f1c6011c79342e68589bea3c304f42f64d0b8cfa272c68589d723bf18046504e378cca1bcc36087bd10120b1471b51dd9b7e26ba685c4350e1a20ac33e89cb0cf6271c3328093011a22244ed880906c2268c37984d70922342a21ac8250e1a270c039807100de209441489cf022a47844eb885b0e8610d44ed8e1f00aa015c3bd868323be3b444e3871323b9478621a89db139e270c2848e0d138d10d64e788250e1a10d44eb89bf1052270c3ab91e1134e0da41b6836f135e268c4cf82c523be1e0444083f1203947864e1843513ae20943748d9f0eae1fdc3328cc8a3bf270c1b4836d135e39d44d1443590520d5c08a885f1052216c02a8057104a1a743bd8725110210d44d783f113861d0c1d189bf067601c403780731da21ffc71689a306ee3c744cf51dd9e5a268a8edc45508160fb26d7c2d91b5d476602a86870cf6)))) (q (q (ReplayFast.packedGroup 6 0x25470991391959384e6cf89d300e601c40378ed113661fe44df8601133e171c70991fe909f01cc038806f1da226cc3fc89bf0c02213a6cfc9b3137e1fe43008847137e26cc3e8829c9a4b20dc5e64d0f906e211a67ac9b30ff226fc3008847106e0bac4d54c058c5231525e6c7fb22511a8e1bb882a8d330bac5cc45318f1238fa0e3c6a319ea071c4cf8d2506de20ac6cf8d250d461a644ed8bcd111a26bc4e7888919ea071c4cf836f10561ba4047808d023e1a3c02a80570efe14c46028d0f012a024c0398e750f021c1c4e386670f061a444e5847b09a21fb42cf91d09a4b1a644ed86a3179a22244eb89bf1366180444689af0a62343c038806f00e6440c7684bcd979a275c3518cf500e601c40378d251da214c468781c7133e26fc4d991ff0c02384e1ba8db7a20626ba5e6c07300e201bc4e78d251da21a8c08a885f074614c46878db71346074437c8bcd067643525e6c6a3038e2f344cf4db78d46071c416899e9a4b1a8c0e390f3133d14c635181150e8636dc69285309b6f1a8c34c89db111234944eb4cf5838e267c2e486a2980b1a8c68781c7133e1a644ed868f0122023402a8dbf06c60b8c17682ef135e07c467a832d048230144d14cf5838e267c047808d00a6033408b46a393a6312c67a8b2b038e267c4e986a3100e26dc073808f011a171408f4d5f8b6a37626a4c2d705d6352418148a3836207b21e1c8a307851a8e67a89d30d4626fa6a9c0e7188d350e134873a974b15ac5d24cdb8122023c02a805323b6115a655c1ff0661326600a80cc967b36dc40c49a7881622020e3c9cf1956271c3338b3d13ae1d5c37587f70d2211ec2c181c3012a024c04681c719b6225c4d387ed1a86268c64c871309b13266048808d1931350e0e88d5e934f32ac4e386eb167a275c3ab87f70b06199c34881c719b6225c4d380731a8611c42584d439956271c3758b3d13ae1d5c3fb85830cce1a440e38cdb112e269c4db89af08f6070c049808d00e201bc0398d431da23cb44d1904f03ea134c406847b0cce20746a94d43901a02440468d4313460db41258241103a07d46a9cd530d8d350e4df81990126023416283491a86207c2694d438fd60c5c1d18432934f11ec0e180f3012a024c04685c309a2136424f881f0e26268c0e889a719be1fb42b78c7e99b7071c65589c7167a275c37587f7137e1a644ed888d19b5071e65589c7167a275c37587f7137e071c66dc9d30b82384a0e3ccab138e2cf44eb875700e201bc03992111956271c3338b3d13ae1d5c37587f70d22160c69f89a30ec6071c1ab87f7137e20a42d685c3136e26cc240847f0c02336c6784d3f86da30da59ec69913b61a3c59e8d3f13a6222442d8d430e8632ac4e3807100de01cc908ced11e5a268c8eac361186d413e048808d0e2609126a1c69913b6222465580f3012a0b8c1ab8c210fda209c6a18b810e263c4e8e18d31802a34c26a1c5991a85369e4458c589a7f32ac4e389bf199b17046744cab937e32ac4e98ccd0e16268c4e7834f1a5134c60d78c7e9a0315bc2b688d2999b32ac4e989bf199a369a655cd310d32276c789879d1a0202c469f89a70d1e32ac10682e306ae3aea789cd3f134e34c4383869913b6025436f84a119be1b84347805500a636fc106919306ae07b475d8827062e028c827888907d534fe78989d31a7e34c44d14d3f8d32276c8ea879d1e26274c4e78d3f13661ff41a181d10df2360c3f086929e273c4c4df51d5936602ec4df8d0113a63c4e1a38da69a0326cc3fe868f0126023402b8d8d0e0e26dc68091d49a7f1a644ed87431a4a34fc4eb4c0580e201bc03982e305d63b4460289aa9b7b10446474da79a52273a655cdbd13a632ac4df89cf1b4e36f604a869913b6273c6df8d310e0e26bc4d186e1058a1be43c0879d139636be3a287bc9b4f274c694c5c11a3d2b8e37b87f11a511a6634c89d3137e26cc2dd88030fe23c4c4e74699936626fc3fe869913ae34948f1469995c6271c34c89af111e2f544d1807300e201bc5c18ed10ffa2194048808f06ba115422b8daf07460f2c4d58003101636041a18da695c71a644d7835d0d3226bc57189d7111e36f490d88090122023c22b83cb13562bbe41e886e95c714244e7469995de484434c8ae3136e2bbc3c080952119475e410833295c726cc577869915c61e048eb9211a436271a8ebc55f101626fc31280950e0e2e2436f4cff901618947f34ae3937e2b8c2d789b295c726fc6d385bd13651a664e987f110062b8c4e386ed0d312b8e4e988030fe22bbc3c08ae30d31312e6db89be97d322a40204ae3812a1ba437d8ae295df26fc62586e915de26dc67f89d30fe21bec37685b51346271c8eb8be899ff312c9088d3119fe268a908cc4b138e1bac4e74aef8dd21a3c02a923715de274c91c89c70dde268c1b08723242207c291ccaef1b1a274a577c6e9012a1bec37689a315de271a91bc6e90122023491b89d30df61bb44d189c706a6325291bc6e924670d5c6c44c4b9896200c404880b13a648cc4e35235937e01c4037807305d60b8c4d5906b1da148ce6c689b6a44b07b418b4c4b98964892915c6670d85312e62583f713560fc434782eb012a1fb44df807100de01cc91989b7245215ac915523385d621944df809500e201bc02a80730c4a38fc43689d7107620e434d89cb2426) (ReplayFast.packedGroup 6 0x1c8e0d8900e8857014c008800f002623f217cc7570a6d0aee19e8f22838f1f5c3e3899a822b014c008800f0026259a04ac33d1b01024e639808c812302944a5408d80a6003c00980111e71020e5088207156501ce1b1835f1406201c508407180a63092037c0112051015e5378acb20ae2a02029c091084e01cc038806f00ae3b440e389c300a61c34388870313a63eac4e78f09138d01560f586b680a70244039807100de015c768805306820cfc4e98957133d014e048807300e201bc4df809500a6274c4ab899f0106276c02a89b71b1a48d474a9229138e1a6c90d8dfc8107014c4e9842b13ae222415d4055838e270c02989d31366157c2c2807300e201bc02b8ed112ae267c05d89bf0b7a200421589d7022a020c0488095012602342c08d831a920bfc23d82d90746015435a84d313562d6c00a8019036212c459287b123250aee21589d700a6274c039807100de015c76889b312ae267c05d811501062f0a029c9b3137e01cc038806f00ae3b443fa85bb00a61f5c40a405380e601c403780571da21fd40418301012201cc038806f00ae3b441d289ab05d60e8c15d809500a601540d882f91a8a3a544db4055812201cc038806f00ae3b441d289ab05d6025421589d70fda0e8c0e389c300aa014c9098d031a8a2d6c13642f980e601c403780571da226fc6348090810701cc038806f00ae3b440e189cf01061f5c17c8723109e274a391c9bf0122255c391899f185e268a15dc07300e201bc02b8ed1038e270c04a86b5136620044df809109122e7c2dd8c6923fd020e0e389c3012a070c35a8489173e26cc3598cdb1396273c3a1808313a6213c4038d01136d020e039807100de015c7688091204220044df81c312b2020c48989570e46267c4d185bd033202ec8b482c501fe041480e8173043a0aec71d87871f29213e039807100de015c76889b3100237444df442b909e1d0c4d98095038e270c35981c30856267c4df860100e601c403780571da21fec048895713a616ec7304957838e270c469c363188910ae048807300e201bc02b8ed107760cfc8f840918122274c4d7835d0855165e1e5885e8857071c4e1809113a61c344d7842b2316275a215c1c713863ca44db870d1c7102464d98597134626bc4df85bb0122275c4e788d30856276c6dd880316dd234e4d789bf139e16ec6dd8818812326fc2dd81c713861c44048808d11a60cec1248207138e361c4e748d397fa201465789c68b2f01cc038806f00ae3b441a289bf139e1bf459e408f8b76206202bc59712ae274c66f89a300ae0d2c4d74057838e270c04781e11706015a047c08f038e270c46984891a4e2e0e374895713a6337c4d18b83136e201c62591d29a4f071c4e180951a4e1ac2047c95713a6165c66f89a3069e267c19d808f011a037c8f24d2780ae255c4e98cdf13462e0c4db88071896071c4e186af1c22474a02bc59705c60cec0e389c3012a015402b83170d660f6c66d877c99bf165c19d81c7138602440468d269707255c4e98597069e267c2e28d7692af165c19d81c713861c3479489b712ae26bc5c18cde92af312c6c74597838e270c4ab89af0b2e2e0c386836913ae3ca471c89b68b2f312c4e980590b2d31be1a884110661165e4e98c4b0b2e31bc4db4cdf9c72275a2cbc1c7138602542cb848919be1fb42cb847b13661fcc62589bf00e201bc039855d0ad632f434d4597812a024c04685969c23071c4e180950d6a079c90289ce8b2f13642698597093e384271cce391365312e0e38c4b1385255e0e389c312ae312e2d68c4b13a60d5c5f649579b1e274c02c91da8b23255c2c851db9b1e274c4d987f305c6476c8ffc9b7102a340604a8805138e129c3f68d171a01476e6c789d318df31bc4d94d8f85c6071c4e189bf022a0d5c4d98f29188a26dc4cf81992272363a71cc1c7138626fc04a884f0ff218043a18e38a27300540f08c7e9b1f26fc04a807100de01cc6c7865d0be6485a894c2f10fd9333e0c98ccea09f223c42d4e61868239846d64fa98fea3b426c7c9bf00e201bc03986190c361a6c9098d8e9c4f11d427d4e138fea3ea266dc1c713861d0c3b48cda9b7f0bac20d83308b2718942c94db785c6039c1aa83349b3f20046c14cf585c631fc8f780152385336e42789d697eb200c3148bf499771fe48f1484f99b626fc4278cf513661fe43008053038e270c04a807100de01cc4238eb110a21f4434d83a31976367c4e9836f1c4e1fb26cfc29d137d32ee0e389c3012a32ea66dc9bf109e33d44d987f90c02071c4e1809500e201bc039833b1d62214434d83a319770c5c0f09214909f26cc3fc89bf0c0201c403780731da2213c6db8cbb067626cc3fc89bf0c02211471e89db111a336a65dc07300e201bc76889d3068226bc4df89b30ff2180465b885113560e8c65d4caf838e270c048808d0e0a325a427c84f0fa226cc3fc8d0d137d213e4d989bf109e16f42d78e13136d213e42789ab1b3e274c039807100de3b4467a89b30ff226fc3008095209e26dc6578cf11cae267c058847b22521fb44db89b3108a26fc047808d00aa014c9098363022e034482b89db1b7e106c1f78eb7066144a64db81c7138626fc04a808f011a01c403780730d363764068811702320ddc4118ff9220737a43f6504f80e601c40378ed119ea26cc3fc89bf0c02)) (q (ReplayFast.packedGroup 6 0x14c19a86e31c621b8293ec34d103149ee2a292798ad617bc5d285e724ef056488f4b0d900a2c32938c41d07320ab44434ee583163b926cdc6ef0cce1ffc6cd526d8386087a932c2ef002a2e041ab809d1d7549864048874a04b3a942b9857112c620c44854ea59d4a2b2c41a8a929d4b20c441d8a9091a32b0c4188ac48a6b014c8d188d10ed2216458a877102b2058c29a82e524c20e7c18e872d0e5209a40e181ed12760d941b5822b0476029c3b487431d4a1b8456c4ea58fb21f443e486931552294465489ec8a6b014c29a91a324c62344932876914762c540b188590e861f643e48ea505ce0c740e181d9204a27f2752c5352346498c7d38a4711a249943b48a3b24e201fc03d87a5110221fc15786471d4a1bac51e84a71aad3a9602985352346234458a8a3924c63e9c52392710f4a220403d807f10fe191c3b892690a4e156c519926d0ed2058c42c874324ee290c49d87e90e820fa492c8ea50b8646b426852778fa21f24408527180a614d48d188d1162a498c7d38a470ed228ec0b1877110b21d0c3ec9271110221fc0c592670a86271c7c2868312760c745218ad924e7070c6ee527180a614d48d188d1162a498c7d38a4702c621643d1879d24e2499a752ca3b0fb20c7c7ad81c31d4a377452152718846220c0c482e306720c7418c822b0421234602985352346498c2f887db0f9221741f090d907a214647d38a331472291c938926d24e649d43448883110223742a587a5001e2c6c46852758e7e1ce4156826aa4e7014c938853510ba0f448d192631f4e291c86c85190d161cfc39c82ad0f46499c4418f690c8637a2938c0530a6a21741e891a324c63e9c52383e121b2146493582b324df1e8c2119266a4db16b42dd85bd1486307c4f0526780a60044007801311b914d602991a324c60dec29a884324ce0f8486c88590a322984542926d151e49bc932926b0f3a361c544526b8e7249ac39e526f908614d45d08a8906f6361c932526d80a6468c93185351086499c1f0885921b2146493688831102152c3d2869b03122f72936c05306f649b439f8739055a49a43d18423002149b6029837b0d161a2446a92690e7a0acc3d18423001d49ae3459269855609aa933c0531086468c931879706f621749328163171a2a1c3a19266986f30dc7ad52678fb20b8c18e831903860d4c1ab8a05151e1bf46ee52659482210c546526380a6183430790d90f2d468e02991a310b5498602983d10f2e217c92fc16306314976029888f0a59496e3128c5091a31fa43f3818911a149662a0846f09f5495e00c84f504d9495638486e0970f1c2c5c3525381da0ce2928c1db1f15493e00b80f0a49b1ea4443524b8dda16ec5f8511f8302447a923c18b248d492638186e0a48f060c2f45245826a0e7a921c20d00f149062e08a20a47f108c2108ed0a47b2d8c0e1824d052148ee20a84131da148e630c80d10b3640c450e5237830e02ba91ac7431c7948a62f88e3ca4371cd42f75217827239c403a52158a1228a2909c203191d03d607a865ca423157c2d7858aa40b093438f51ff8402091a8f8c20f0dc133fe2d78cfea3db18044df51e585160e628edc5fb1c79474e1ae8330a39f20c443651c59942289a8e0c51909f946f67588a1ea2d716bc30d8658a2d3293c52b8a511492453e3008db4a27f28ec0e889fca26317bc2f38159027d44be02f8616a25729043ab8a3aa23f029409f50f180a6220c718887ea1df014c00790b4a1ab199c86a50e78cce353286bca2921de289286ac6c10dde1bac50748c19182298c2fd8a84a1a7098c1cc50c7a18617bc2f381590a3e185a861c5390a2a156a848c3e90bde179c822c1592053148c30b500f84060cc2495c0bb067e24aa806c1a5034e056c022811ca00b0d841d081b704213fee0c48de69fcb10847ca4fdd8c821e8c43f4f958f4a22027c4c2b30f5d3e1e1c28a129e9f014c0088013001e258a740c4d509ae14742474e6194ca29ac50d8b09149138e63a187391eb138c60c38b069c5b17cc4e74e11808a092a6fec6010eae37526f3c2b100df014c0374ddf993a27ca6ddc0530c863e7c008800f1b1f00ec01c83389b1b230442344638fbe118a6c1c7571e5935ee3ff8d7a9aef084c6bb430986860c226c0c74521ad052e17a814a93af202468044e78d12139a016c80100590ef638b83bc8b071bac2c147518ea2275a3d6c2ef1e9d1eae029815500c918563d5807f0f59184630880610c29118e3e584629af70cf47164d7790ca000a6a4c7570f79342e4198d0a829f1fdc21a40238046053a14bc023052d351601a90e69a4f0b6486140f58b6603d20a5c8650295340e2de90449a0320e46ef4cdf8b82358266dc0331ff5139e27391ce995f0b6489f4cad8ffe43521dac801076931ce17590d298970d1488f419b810e066a612c94120092f9e401886c978719a48e24b9f901647b25c1c33f229d235e3fd88d68b071fdc2c14b3d867a45a2592c7ff218d276e37c8d7a876720dc1d949d78ffe379a4e9c5b921e1273e4008cac9397200484849878dde261a4e3c54b1f0d270e3f38e808ec71bbc3b149bf8fee38c24dbc793238126ce2d89130935f202c5f349ab8ff245aa499c80b1265268e3f9900c933f20047ee499b8d0e3e224acc68b2379255e1ac912a92970bac592491385523f92427c1bd225d) (q (ReplayFast.packedGroup 6 0x1bf418d81e71415305640293451a3e27bc06882e307e210441928a9714a606641a685c1182a0c6405880fe982b294c1a68c14a6ab058c06453538bf632829a8ced3155d4d3e87784211bce221a9a6c249048e0a14168534b8f46221a9a4c2e306a6403a9a2d32301da4cbc9a293470dce12bc2d092ed21dd4d1e343868500714d1699180ed065e083c85f90b4a68731fc9a0c0c92677017c0f65323900a201c53c932f26461ba499d8a770cf61b841078092a6771bdc53e53239a3e201c9918a4b01e202a4402933b14f14cfe5ed8a34a67b180452f533b93ce0d3470b8a7714fa34a453a53239a3e201c4028a7913ce0b8c4079322a64b0a14167532388224764501834f263d4c8638586e4a63f3d0440c4d1f85c60d5498f93212646347c071932f266642d49928079267308343439337894a1b9a99ac1e106354c9668f80e326420b8c1aa931f26464ccc85a932f01ce1a1425593250dce02c41978887100e297c40787d50f8e18f453a8ad11a2629ca999c20f266310841985325a6461a1498f8d1f01c64cbc373820726494cbe3d387a921dd4c9699186851a3e4c7c373832f110e0d5498f93231a3e038c0738f610d0a1b9c1079321216a4c9431e85430a7a0b8c63a80190c224cb618d83191d7642dc1eb53258dd2201c5018a4b06964ca268fd32326424c7c1aa82e3066a0ccc986820f041a108c01d80710d0a1e9c68f9324a657225c43f5329901e355656888189a3f201c98f932306aa0b8c19a820f2642083401d8333084601c42559327188e292c9868a0306961a143d38d550b5a4b3c53e8d1f14ed355698f932305c60d54986833503ea083c19984232642083401d807109564c9c4038c471496355406381a5023d35564038a0306961a143d384ab0dbe1ba401f8d5514f94c9e7cf856d0b554c8e990835505c620144038a791b6e299c991856d007606bc18d80b1100a201c53c856b151220143ea87c7152e16ec6895323900a201c53c931f06aa0b8c7f98423084210ac320902ea6434c7c1aa82e3100a201c00a80df0186311c19a833308464c8c53c91c30ade02bc990822d06354c8e1aa82e301be0cd4199931f084601c421080c3002a081c3d393230fce4c969678ebaa647030c06f82e306aa0cd4103801505c6385c75d5321822e054c0d2531f86aa0b8c4028803100e2a0c55b8ff31b6e083465e931f007532f64018805156e083c4038a8301ce1f543e38685095a15b42d385ab14e216b40c58aa100e23e6c7c08a9308f632f298fc56f20b14c7655b8a15145e37b4556531b85d20b9c48553198abe202c3f2531785460b3a98ac527111e4c54229844f02be0dd403282831d1e0e7298ac527051201948a082a1059d4c4e1b9844f08a20b340af8064a6230d6c5f5530f818e0c62986c207066910a63f988310c02212c4d1842918054c2e6cb8a9487af0f641eb8064a61317a42f38135260f13c403253058fce1d044c98912a60715c42b988fca60316ec53352ff86c60d840234ee187a63b8297ec35305c646d297dc9f1069a295297cc841107e28da97bd17303fe00ea97ac3a3074a2d2c51e516b8be645aa979c2070822007464780e30fd22c2c5b98c32a5e3070418b92ef850209ba976c42124994bae383918aa5d3076c35a52e78fee2122972c76b0e023f7c3709259036e1d02971c1d9062d4b8653b838514054b7e02384d0a5bb099400852db8506217296cc7eb03ba0f8418e52d78f52220296ac3411e5d4b4e1cf818302814b461e483c700c94b3e3818092a59b2184965c3d507a60192964c85f10b60f545eb47798fce1de2963c4dd16654b1628d877ea5871f9c3d388870a8e1b9a960c3bb1da54afe2028330a57b280c1a58a4aa57709741cc52b98676204a95bc7f70ff6288a95ac88111060ab42a5800ea5670e5493452b1a562282437a8aa2a5631bb437d8a0aa38f2a742f98a8e80a7014c8e351a580a646928d6c053235946d602991b4a377014c8dd51ab80a646aa8dbc053236d00260298008a1b3014c86c50b580a642d25ebc05317ad433e02990ce8f2f014c3cb506980a641a25d8c053176139b60298e6ca087014c821452d80a614b263dc05318f5401e02990069f37014c7cd493780a624da7ccc0531f3100460298010801f014c007401380a6004a7cfc0531f3d396e0298e5a9ccb014c7324e5580a639525dbc053176d322e0298c8a96af014c5ab4b4980a62d225b9c05316e5011e0298046960f014c583406580a6019259ac05316692c560298b14959b014c56652af873e0e644a7c183129d316e4028c5aa55b129437252ab80a601bc0078013002200f437252a98cce1bb43484d6f86be35ba953c7f506822bc2952c15702814a8e1af8ff2a5431a1c342895aa53f19fc340895aa53b014c86c885d25370a3418e438180a6004c1c04d9580a618f431f8d94a52f014c94b86430c82003a94cc89d113e0b6c59e529780a6190c32080111f3e256a94ac8811bce0ce2949c05303ce437435a852523694a463fd814aa373014c8dc528f82ca0faa946c28f051a0c7a945c0c706ce3d6a944c6850d0e23b2943c0530e0e134c26785c9008d4a161f888869163014c440887f185a062c21088b0a507014c58a873aa503014c2b88065169213b42f3527f80a60f541e9838900ca2d2427885ea8e37014c009871a9c63) (ReplayFast.packedGroup 6 0x32f29c8c01309524c9a9c7d06113dd4e2e402807300b21f5c3e39389271623f417681ff003a0ce419a8a5308360d7c51e89ef271b0e94651538b900e20140398a7900b24e2c9c68a970846201c402807314f20bbc3ea92a313de273c2f885f3234e2a229c6c00f094632f29c5c2ef0842080c9295389900e201453c80590faa15b424f85a7174a171454489ef1c5a2a5a039c059100e081c3859011255a01cc3d48f2508464e2419c8e7105de2c2c250896ea71301644039011040e1c2c95680730f523c9421180d101c603a44f393470dc612844b782ed191e292c2df8807125629d29c3c7d1270d4e163a3914a80e70164103870b255a201c80882130dca1b8425087e90d0e25bc9c18f2508424ccc647833900e6292c06889e7270a29d29c3c74715c14e162df892aa707108c0748338a55b1e9c95650118e16081c2538b871a2e2c2c37287e71006347c808536188464d7e0718336a17b1f4437088810e0a222c53e8a771502352c53a5041817628c46938a5a9a5312b401e4d1f81de4cba65ed3690c82003a401c05b0672494c997934726ee00e202dc42300b5016640188071506201455b84a71006201455b8807150601649af820d0fd632f419a833b06721f9c37186e70dd24db468f4cbd9006201455b8807150601649af820d14e21f9c07f8a2f01ce167c4fc86e3170e1c0c9b08a1480b303fc4018a2f100a2adc4038a83197a29741a090bd2082039c07789f900b2083c803806f0b4634a45504059a082200c4028ab7100e2a0c07389f9094e01642df8a7080b3200c4038a83100a2adc07f8a2f197a297482080ed268e0d0402c50419006201455b88071506410485ec803100a2adc4038a83094e03fc4018a2f197a29744038a83217a034407389f90b5a200c538892b154142f607f8803145e201455b8807150616ac85e8aad0b8a27e45389383193a28529c1c70b27054db69b3936ca707081c68b86e516164db419c53819bce1b8a85ec803100a2adc67b8a150b5a03fc5178cbd14ba0d0485e4cf78cf633da9bfc7050dc54df62448ff8a6f3305c2d3536381de103c19c535b895e103c2069362997b200c5628805156e201c5418a7126f232f49ad905913f14d6e4018a7101fe28bc1a385bf26b64d7450a535b9006201c5418805156e1fa49bd4cbd9006201455b8807150632f4073934713f24d6c50a937b840e2e1a9adc6fd26b532f64018805156e201c5419375142a1bf49ad89f906b60cd465e8ff2a6b703fc4018a2f068a4d6a9bcc80301fe28bc4028ab7100e2a0c07682ef26ea28541a286fd20b24d6c4fc5377895a1b9a9bac35926194dce202839aa6e338c48ec5361993a2ab265eccbd26c14dbe3a28e749a53200c4028ab7100e2a0c2a5864f158a34a4556536d8316152c159936b801e004c48553678a96062c159801080b301643714d1f982e16a207fc0ff10062b149b386fd1a3e27e41a7935b14e14da6076856f0b554d9e07f8803100e2a0c4028ab7142a081c61380ed268e2e1a9b2c40f00e20b8c1a8840d21de0cd29b1c01117914d86106890aa6bf15bc2b6890aa17b4d745624ad78f421e7c87740ff81fe42f468f880515ad4d6e2df881895af0b8c21180ef06660d4c19d83390c86221c56b93518c8603bc211807b1ce21b7499385ab0ade01d2980d301152d42f607f8423100e201453c92431a3e201c4f38a03069e203c85e534589f249d2902d20507314c8e2118886a4870b8c1a98e78979312b4257800f00792eee106868700221e9c78640ff977610841f880ff1a3e20144038bc914f210ac3208c4714a62a5c4f78ab10cda282c5da81ff09464c9c2d5856f11f92f265dd83f101fe311c68f88071792279c5258a75184e280c3368a7c9e4b004c007801112dd2f265dd842101fe2f2443c887b0d9e12bc99385ab0fce15bc92186e68d9f4aac04686cf0fce16aa5e4c0ff188e2eec21083f11a3e3c945da932310fe2c1c3d393272192003c08a871b00222f248c3532381fe2eec62384211a3e186432086391f3e432400781150022461c34d8cdf0be625aa792cc2d00e12eee17180ff06660d4c19d83391a3e20144038bbb264627bc5058a97100a17047925323901e083c0378641140642f67a0935d14f92eee17180ff06660d4c19d83391a3e2eec10790bd00dd305610790070b552eee4028ad793de2a5c2e0935081ff347c402880f26464d144f78a970b82305407f8ad714a60d345dd835326a3282c792d35d15612eee07682e306622eec320863921de0aa41d092a512952eee171833111062d846f382b1112e4d2c75083d1062e06c4792821095af03b4171835116220f141988e8f07323adc22682a904fa00e485a826d1f3e4d2a07fc805268a305454b8d1f13de4c8c07682e301fe0cec1a6834f0662294c505935b26922ad485a864126be2ac207fd345100a347c07f8a5306a20b8c4f78a970b822ac49a8881915ae1bf45dd8a0aa6bf1f1c4438de70a9215149a59279155e3b1c5445351900a4d145588d1f182a03fc529835126b62ad44f78a970b820e8c9a88a0b26bb1bf440c5351900a4d145588c15264603b43e387d1269242d4320934b26a14d6e1ed8da711162ca422840ff900a4d1454b8d1f13de17040cc80d115620b8c07f881906a64d6637e8a0aa6af225c44140ff956203fc40c80b115ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38d455753db958a2ac46758ab8a4c31f7c20d82f100320fc423d86e9091e0fa4031851d12b212d438387130c2a4fec30c863728161f9ca0693db28123b0c62f886103e60e8c1c381c103ea503c930941128272a946758aa2a82339f45338a0b155e28944008d809ce72024739526195622ae43c99260a81f2b1450a8aad277228bc6bd8a5ca7b718649ed540d9a0e2a943378aa2a81718dc4ac85ed0712502aa01d3e32805502e30c91290cca21849ed940995862af45558a6f0e8a4eeaa03caa114e216bc54153dba7be4f8c1f893db280721c4a01540595962af46758ab4a807501454153df906220cc55f53dba8024f7a3efc7df08361ba49ed86370a8625649f793ff8e064ff29fcd40315814f6e3ef841b0dd24f6c9fc84b509861c0c9fd84f727fb2b449ff8acb158e29bc9fe8ab4a7ff2b449ef93ff28024834a015405954200a45385403957629b49ee8a9ca803203473953ff958a2ac45358ac127fb20245b753fb92b218542a653f98d024fde1788e94a7eb2aac5168a131897007462553d394fe189454e4d35859a0a42467caa1119e2b223efc41b003211ec24783e900c2018c4ac84c9096a34d43f3856b0fbe17842a593d327df218442d83cb11294f4e9f593e905e201fc00a86e91eb24f8c68c8715080a07fc16893d3073e06c458e824127de0d7c3ec87e11a0e45a45118b8313d94f4e1f7838705e207640ff81c08fbf11ec20d83e90032123c0318d350ad61f9c4ac82f10dd24f6c2f593d3072a0e2430a870b0daa07040e181f30fbe2b0c5638ae3957a2b8c55547dfa7be4f8c7ba880b0fbd4fce3128a949a6b25642f385ed0c6e0e541c4886127d60bc43748d3527d24f8c56882f127e606ec3f653f39eb20bc40e0866527ca1a4469b93f18c022a529f7c4050d2229445548aad14ee10a454a4b1d862e0c741b580c88fbf2b449f793e91eb24f8c58e87df0abe29fc6ee8a76963b16042bd80b10c020c6419d8b1ca7df2a9c6908ac0a7db1a1c89453eb95862b1c55e8cd715554fa65328a6914d6335c53653e78c024f9a58ecb1d15294f9e5b78d0b15754f9653f8a7714fa335c53d53e38fee1fe453253e1a7c24f8c4f285b714c54f8e2d785b313d54f8653a8a5f0b7a279a9efca7514be29f453d93dd8c02342a9edd3d909d24b329ecc5eb071221829ebcae1108e29249eac601149d4f4e247851d096a15329e8c7831a914f3e1ea8064a79b0cec19a53cb92d62efc8c34927924e23ea922d1b924894f260c3818107414f1e55a85fb15114f16030806307d9088e0e8833d0445374600e8dd0a78716ec5504d598ae235629e0c1e706ca0c7a14ec01d05394dae008936aa77f0b2c2068454a77b2d241ee860f12ee101409d844f08a60d6c0d1516d85ca45b29ddc7fd0d214ee63a18aad07d21ce455f87451589330e3f88cc2a76f4c6c18e4515890e134c28a8478a76b01941eb930ea3ff07648ff53b38f3a221a9d8c7ed05ce0ba401e53af8fd20c6a9bfc67b04024dfa9d6c56f01d616aa9d5c6830f3a30a29d4c1e3063d4e9e46d8402a74b1d5c75853a38cf61c143704129824a04a29cfc34b1af94c862539320a6530fa42694f9f8c863e7a993c6e7268e2e927cfc64100dd201e2fa8dac81ff19ec967405981be0de200ec059100e29f400e8a030dfa03fc50e834526513ab6176820d1ce20cc40718378900b061417583a11dca0a041364059900a007402c80ff0d9d22c675686b28ba3174450346cf8d9e190c32088b110f621dc60b8dbb0fd2023260bc6430c82305c1078f9f0fd20bb469486e69f3f083c19c88030b42266a60bc2ef001e083c92948b18d9e190432188b101da0bbc0078421252922c636786410c86305c44088b108361084208923f2712499c5dd808d022a19ec1c288fa982f1b3c32086430f5221f47cf8dbb17763b4438d801b0fd63b741a28c171efd1b3e99386cf273d4c9e00a9369264e10842118bc8a64f4da417788870dba494a367c6cf110e493468f8e711a5216ac99387eb274300ec19c46cf8842108c43c8bbb17921b3c03c868527220cbc37346cfa16a1b3a9cfcc2d18ee220c9c48fab07e2106c2108423247e499c5dd800f022a23b44a9801aa73b0bb403a539b811e0e829cccb9510be0f7c5eb539581ce0d6c19b4805900a03fc512801d14162ac454b86fd00e6299a047c2a9067101ce1a2808e803b201400e807314cd4e2e1018338a71310842118012a17b080c19b4d138e1612845854cbd86be4d8210dc70b255901ce02c801d00e6086c4038a5e8437081c10d805b197a1a1c5dd84210f5239c437385a1249932f6103821b00b6200c2108411179232f468986e70dca1f9c34293470dd2169c4b385ad06822062689c421179232f43d3801312d5086e10387e905de0bb469486e70f520bb417787e9040e1b9c68f932712d501ce07f8a1b003b016407f8805100e007450e90111449007602c880700e60cec1a083470436081c8088a4b13ce104400e8c8f26c21fa499790bc843701cc1a3834106760164402880714f2294c4f7841101ce1eb495182ed27123cfa039c059100a201c0398a792716039c4f785bf1a264e5455a8a97017616fc3ea87c70435344e05d87d50f8e18e454b8d1315114e5e1658240a72b20144038a7901ce27bc068880500b2376c52985bf12562a5a9c9d3690c86) (ReplayFast.packedGroup 6 0xe48e154cfa99e256aa59d4a707d251a41f894b2a99f242447d8cd7003552cea1693e308f61ba4a598619119a003c1c0801d290553361a5871aa9670fa43748b410bce15c42b594c512d6256c79294a9179d529e9f183e928d211ec37494c90026003c7a7890911f61d347b9532da09e0fa43ef94a10bda04f41c994a500ed413e1f494690fbe11eca53932d29661094a668f3d298a179c30c8637209e52dea5c83f1295252daa61c2e318e933560018a3f1476290c66a8a40a9670fa4a3494c91e7a52cc2f5532d87d251a426184b507e211ec37494a329861094a66944b1e7a53142f38637119a0d743838713297e5004a3182e3265953361f485ed0bd615c4a65c56b0ae63d9aa61c3e9299211ec79e94c2a99318f4a63c5e7298b15c42b98078a98750dc2f685eb0026003c0388f4f0fce21f448488fb0dce0ef2a60ccbb14713cf6009800f1e7a123aa5fcaab157a19a4a0448cd8c3218dca5488cca97b449443054bb8ffa1fcc55454b9a97220f441c8a3ea973291c4208abea96f21c45568abf158a335c56454a9803a52a456454b5803a2acc4048ac8a96721ec42d54a78fbe529aa58caab295f2af4a56cac3142652ae8518a2ca897027ca2554a7a942108403d807f07d2179ca53864ca953202c53f54a7898a0fa42f684b50b4e02941958039294b11b43f654a39f0629144208abca7f34fe456354a18ae215cc03b549f9eb22122a4ed2b90481526e2848ac0a93300745378d97153d525e5378bcf1501525600e8cc4a6174c2c532549380c2018c1f5549194a20eec511548f903e3d72a46ca311a7227f2a45d48b0fde1fec515548b958e1fd45165481858a294234bc6970d2a1fdca40547b8ffe1a5a83dcf5929022aaa3efc7df20f651ec34086ad290e522c008813b031617ac65982690e761c0c3d9548b85e20abca44c2630381521e20e841f002151ee83d87df08f60fa425a947b0316521620b8010a90750b44388f74a9032af43a28ac2a8ff1f9ca3ec861071217b2a33c01d28ce2ab26c0cac1155228446c08abaa8f7256417883f10dd24f642f585e727c604ec1ca87e7002201c4159841d0382266c0e18f75281a1a5c55189b7154951b65588d81155d3dd67ba8acaa85b4f7ca165467942a488452e507b80320054a3387e70d3e123c1f4806120f6179aa33c7df096a1314374946d0d5a1c0c3869467196651bc008818b28de00440c385a928ca2b44a1d83f1081e225442d942528ee51e67b2883d148951de438886f24c21e24a0a5475900229b2a39ca4314662efc4f0546f85660aac39d5467a8ce51bc0c5801100e20aac17681c0a8e31fbc3fc8a6ca8df17ac097801100e20aac0e087eb0bcd51b63ef8019091e0fa4a348061002a04fc2f594650bda15ac32653d1942a2b2c5568ab7157e297456282c527a150b6a168acaa8d74f0c538542ba8562b229f1d3e315561ff45374b3195562b0c5988abca8cf519ca34c18b030617aaa33c015002201c409f82ab0bda1fac0e0546588461084008521fa8c62914555921f1459518e95b8003148e28ec51e85091481512e0aa813e9b471a046d15403958e2914516801d172b1fd400148cf803a2042466c871119d1f7e3ef807f00fa1ba4a0186810d5a2334274854109ee15142a19093098a13243818711172a1094a1e944a972b50f45ca546194d229ac5338a0114de2924a2fc2c50f06516e3a387bc972b00541f88ad12656218486c8b9505da4bbc0e0832f0646516ca2ec11d023e056c066545ba84e290c52c8a9d13ea51668308a2aa71f2a5c51e8a53271e2892a2bca7f28ab29e452592a7143950ee00e943b14fd514e5208a5714522a6c83089f2a8a329ac2af8a7ca89f29a43378a66a89b29ac5148bdf13e54cae208932aa87b15ac2d148cda8061ab434090930fbe500c03e807f287a1c0c212868107e21ba446686370a961ce4246944ba7fa51265ab8860a88f0f5ca22c351062d510e51a855f14652336381807f00fa005437494410bd604fc02f815702a612d426187110a9a0b3c3c0886115a25004448942508ae233419d9443158e2d1c5615443a8023d9443754418ad650fe26284b50b4550f6a0186ad0d021f7c03f807d002a0fc4374863d286e179c09f87eb0ad6017c0aa815702a62184849831d098a132425a84c30e2215343d1826f03820cbc1918411023e50f45618a9f1426296c33689f6a87b2b44a1393f8a87700744068ab2a8071f7c03f807d003200541f8847b0dd2123c1f4806100c6131409f9437084a50ec38385eb0c3218dc2a5940124d62e44a06888f28123d94a0153f1a7e22992a1dc7df00fe01f41f480150032123c030813f286e109425a80630dd217ac2f686370a961f9c9358d1927fa50e6430843b10b550de31e85eaa86b2afc56583bd155950ce34b83bd144e07445065401a80239cc5415431902250be3f787f1155550b64188839157950ae55d89b71565233e5648acb119e50a600e920c8133026455d54279f562062a12cac916de29c2a11cfab134550865598b6f14cd348600e8d20919b2a5c5598a67119a29e2a0fc317063a50761aa80c8a5c70db4971541b86da0c5aa0ccaab156a284c6cd8a2ca82f2b2c5408625153d4fce9f98a76a82b2a5c3128a78a82328545568ab7281f360c5175261958a29f43128a9a8fbf1f7c3869260a817)) (q (ReplayFast.packedGroup 6 0x59456893f92876108499587af2a860c74a7d8810919b23341c3953b0baa413c0c58523190e47ac00c89c70025556600194631489555e5548ab30cce3802a6dc2e329b555561d883ab1431554e333814eaaa328ecaa7cbdb14a155361eb8318aa97224c6105549a23e17baaa3c4692a6555166ce813eaa870bb4177807895ab41eca5b8e0110221a4456a5541953e16d454054b7a85e2aa43fb8ac6a8ff51fc659800f2a6551fe03e8183196617ba700caa9158e053c56048cd870e148c23d83e9096a321c8f580170ae213143ef88cd0bde062ca3f94b71c02193403f8b930849380670085a6aa7f223c66354b7a8fe062c30c85712a7e004c31b94b6aa7f062c03f864d29073a5419585a6a8ff18f49c44bf794ca2dbc55448cd870e148c8f58c87096a0fa42f883f108f61ba49f194a328fe54ec0c5948300262fdc4665483a7c617c437494830e0e5034598907b29464f8c423546d9012282ca368aa2a9070abc159861927c60fc437486e7296a520aa9dc38707d254ec6434bf78e0e2fdaa9dc571002e54ce3ef85eeaa5729bc5408bcf158d547e83d8846a8ff528c9f180170fbe15c42f886e90bde062c43e863d00e21b9c5fbd40d20f6211c3488aaa8fbf05640c1813e870f2fdca95947f0d3e0e1c3ef4c0f8f6654ec39d438796b60f4c1ea838700ca145c39f47df97ee51fc34f946f2a561f7c1f895332a3e062ca8d87030e1a1224a5a8c0f1215547ea998bf728fe1a7ca3786ad2a561f7c3748d59168254d44b58079007200f484984c50e060e042d494b52a3d54ee1c88b98aa67106ca955531a3720c72607c9631062303aa08d411158951fea958bf70fbe0fc41f4946923c254c4a99953b10fa4db42a580132a7e51fc39f838710c154fe3c0807912c654f477e8380aa7b1c1c3d9553b8e721cf43f383950bd954ce1598af900ed54c62f385eb0fce0e5439f552b97ee54ac34f946f0fbe1ba4a99818b138e1234386953b1e9e216ca249530aa77062c0078381003a004c933861907e220dca9b9524aa7315aca6b5537801e0e0400e801312d618e45688b6eaa672fdca95869f28de1f7c3748d59098a12d4388848d0e1a54d478a896b0072256c2d4801d12de54cc2d88b5b28924364a134f158ae63c540075535830601d42b985e8aa6725ac4b1895b12de1fe42d88810aa572fdc3ef952aaa6321ec212552fa10a2962a96c7f50fe2288aa4dcaa915922b1ca4d8ab2aa570fa4a34904f29ce53142f389c70a9647ac031926aa9cf0fa479e80130bda123c3f3806324e9413e1598fa324d52fde8278bf729ce54a6430952787a60f542468064a9cf1f7c82794e717ed5496438890aaa47256ca90c96b2a3f2f3c4b7551d9682538c2f3551b801e150c8f054e78d3e0baca7387eca3c315cc8f0551996de25aaa1cc38123f73c945e7896a97ef2fdca1c91faaa2f52d4a3b5511909618045348ed314d553eea7d8a6f100228b2a7dc7fb0ff2286aa72ca47159628bca7f8d24a3f7413c3868bf723f653ec3ef86e929ca5434a8855158f620232a89ca43159235dc5085511a9522b44a87d3f9241a2dbc537550d881a1ba42b5863729ae003c7a783810b5a50a2a72d1fb17ee53ec82786ad0fbe53943f585710ad615cca8394a912b625ac01d8039120e0cd45df835b12095396827869f0fbe5392a85ca451596052c516506fa0de28baa84ca3d0f122902a83d44706a2145c684944b0bd554065228acb158e284c00e8d76a3f710445fb51238b5e18048fd4bf7a9f6413c34f87df2246109403f94a119662fdc43085ed1937055c64d813e97ef413c3868bf6a9ab28d49488a1c97ef540430c912329720fc45fb94d5295221c4a7954d5a2461f7ca7d8425294253548275503a9322b1aa6ac4c5096a1224a6a85a6a85700744094bf7a24654043ef94fb084a5284157904f0d5a540c5fb83551a12030c2448076a27b1fcc3f78a6e97ef1a7ca7d842505660abc25a86e729521864a5c86ad07e21ba4a82833b227a291452d8bf7159544f6a54913d2855540e6db95032a0b0b8c8f78334aa070c9426284b50b4d5406a7d9123084a01fc65987df2942179aa7fcabf0e8e2b12891d04f0e1a448aa73c5710ae6258c484896b12be4f7400d5123a9ce413c34f887d29f618f40388639096a1b9c659887b10b61f7c374943b15a253fc3f685ed0156540491f842127123d3c08a90c922463652a80c69f1bc153fe2b8857329fb25ac5b7895aa9f701f46599468a0270b6480954f9803a4fe2a7bc9a3150153d6a009476a9e729c452e8a83145e2b24a78c341134553be08c8325024153b64008002a9d72b2c4048ab4a9d352d440854e7a09e1ab434f87df084653943f585710ae600ec01b803929c60cd42f5944b027e055c0a99093063a1314388811906f153963f685e90bce02aca71ccb308d201e2a70c00329b34adca6c54dfa27e285aa6ed48b0005536e1a88ebaa9b32aac3ff8a2c97fb00745fe54d78c6e004c0078f7ea9ab03b403b54d39482349451454cb814a03c2a3ec7f70d214f665228f879556296c7c38a2ca65b0dac18c504fa09e0fa499693d910b621ec3ef94cb0ae251f2a65c3e9098a532ca59c5ed027a52967bf8f66a65b4cb482787df2949529e007801aa94b529ca5982eb29a615c4a5254d38e0e1a3465885732606258c493890aa9a3) (q (ReplayFast.packedGroup 6 0x582e3008a968d2b15ac3f586e90f3a1c2c34a95bf2ba357442f55609827e4b742a585eaabcb2994af28a6eac071ce4156873eabe33804af8870b098a12d484896032c0d249e0078f4f08560044493936aac0f321c24783e900c2018c2f6904b223e3ddc00a85a71ede1934b02c73d00fe09aab01d5f10e16131425a95890dd2580a21ac66708693e8e3d28fa2a553003c7a7842b002223ec00d87572551580ea1d847b15a2555ea189556ac032a045378a2d17be27daaffca4515862a0455a8a9f159620f492d55fd83ae0702afdc07b0f6557e6428884b106e44aaafbca41196e28a212dc7a504b61ceaafac13900e94e76177939cabe71d5c69255f19c023dd438a55e3abc64eca34ad4a9296e1a54a8055e38d063c145d0863f10ee355c39d82a901191a560018a3b29be44ac34a4f758d063c14643848f07d2018c39f904b25ba49d2700c47b1c0215ac3748f74a16b42d4a65c20306620ce41af94caab6b221caee85e69eeb2b44a7c8bf69c03528ca5b847b0dd256d4af184c51eea380425a801d0e1650346078ad510da1864a1e4f7195523dc455d55ef8dd250c2af6c50914ad57ae2f695e99b3a3ddaaf3cc0f10d95796535850914cd578e23d86e9096a131438595892bc35034a1d8ad4ab6b0e1cada55df85ce2d0aaeec545196556d638a8c87091e0fa403085ed2096447c70c95b4abb72b449fc94f9159d57661f4904aabaf0cec19b55d58d164b7439d55d38d16097c39f55c9825e04e4ae48064aba3060409c8339036e01d202cc3390662016401c55cf8006331452155cd8b4e1fb4076868b0071572e2f395b90bd957268198074aae72a7453686012ae5571ea25831cab8b0fa4a73873d0bda0aa4ae1d11f06715706030848eab7f1fac19c833106aa4622adeca7b1532569460155bb86660cc401c820921dd54bea978a42ab730614a2555b795a22b3aadac7ed0da20ce2ad9c20f067142d600790b500de0ce2ad8c6370c76169c3d690ef0f723dfaad7ca9d13ea16f453655ad87d2179aad5ca3b07ee2942ad4ca4507ee296aad3c7932241569651f83f714a9568e0e88a2cab43003c09f55458bda0184aa2559f84e20ad436887ecab3b554442589bf1c9d566e4378c0f981e1e243c28aae981f2ac43c98ab8919b0da418c4387919a565c60783870d3e1ab48494387990e0e1aac8c2e52b215136a268a7ca7cb17bc0ac8616a12f52a45688bf7a7d252ec9f28bf7179e2aec84b8ac09c032aa455d86691c015666130873e981f2334607959788da15c4658559599422b02ac9c69f0fd9564617881eeab1f3284563558b8c7a1e8c78055898c7250f2a98c2e52a61303e1c388cd0dd2321c34f84b509861c0cac48c0ea8bf51bc13094398e761cfc27b87b2a7fb517c5634c0f990e303c3f5856b0ae6176c2ec85d327fa51bc4ac873900f21eca9fed4b50c2a4ff42a68b4907a6410c1cf8895055609742049438981f562ca379585181e13dc39f83950bdd303ea378c0eab1b061c877558b880a489c44a93fd16920f4c821558988362332a2fcabb14222acc560945f14b155fe3c18d38a8b318e4a20504f90224fe2466c8cd0e1a0e1ca2c904f119a1a7ca3787032b0a55faa6acbcf29aa2a0aac2c5d50e72152c3d9557f8d5a148c37484c5096a1c0c38894b5287a558c17194472ade2254abf5459a09e233434f83872b0a1c34a2c5587911a3072ac2c5d510fa1ce2ac1ca43196e28aaac0c317063e0ba40645459870e413ca2c95338ae254caa2cd44115a2413c466869f28de0e1c2f8847b2b0215cc2ec87390f46108ca329458ab032b44a3785f108f65602aaed55d14d9560621187ed2a860bb417794599e4a0e04a2c896aaaff498c30b557d8fda3da41748074aa67005c27c9532a09f2334244904e976f223c5db550d942a28bc4e589f8a9db291c53894ed145d520e5508a71279728bc4e789f8a09f413c1c385d3119a1ab434f85230dd2131484984c9096a1c0c38893cb296a5434abd94832ac555ee004944711295436a5a818b0dd255eca7d95792a2654045e78811102651ac7d594d52a1a103431b8010aaf7174c6f0554794de157c540550f8ba6185cab794ef85ce0ba47bf53cb8316174c31c887b0c7a1fb4a87860f28fe002487a82ef28760334210946529de48fc9e58380aa1f18e4568943b2a1d54de03b9536a09f0e1c82780170ae2551aabcca3314e2052c50d5577996e47168e28a28aaeb29b469b8a7eaae729b44fa8a2b2ae302ec2be556f82c6059418e556d948e32dc517556b86a63422a79cca1147d4f061eb93c0a5b30acc43f504f919a1ab434f83870a460fc437484c52126132425a87030e22413ca5a92d9169250f4a798bb716ae10fc21e82912ac60c5c15582e704e5558e56895632ad329b4ab3d55d2a25558eab180032acb1fd43f98a1aaac72dbc51954f3a96a52e444a800928ee53caa23c2e3288d55860e08076a5b350f49fe504fa12650f4a1d92d9209d557e2be8a6caabb2004515547f91162eda96ccad10c1e2d242918423082210840d2947f0fd615cc96c80cd019243641aa8316a5b30fc4a7792d8a8b31fcc69b52d9aaba290c54e895b14b227d496c9458aabb2dbc5358a63140227943368a48a09f424ca1e904eaab7296c55a8ac3254e28b2a9dc3551a1151fea3f95430fd9413e291861702c6) (ReplayFast.packedGroup 6 0x55eaa2cc44900b2535438887030c1e2d242f886ad0d3e11ec374945928762b44b178a9d14da29fcb1b8a2b1002395ab1bc3e12c4d58bea3f963318e331c4b1254d588921c0ca6a5621ab121b4c74b4dd39ba62422a87ca9d1592300c53f54d5ac5e016429185f1089253545638a43296a1ab43888f3d2a262f6ca238a58a9ab58bc02c84490a461ab437487111e7a5354a8794b52c4158d67b2884b2aaa291c50b8e2f1461543e2b584c50a46543ca1f54d59e7a52d4a4b94d52c6a511cb19563590260d2cb12563394922f3c52554d5a9aa55e2b17d62f00b158c64259555142e36b45185557aaaa555c50b562f8be211ec3748f3d28b22b44a1d881114da2a7472b8a7eac5b2f6c52c562b81c643bab14c84b108e393c3a38a4117b6295ab13c2e31bc215cca0f562594062f3c5005623aaca58860019610aad3448452c4b95948e2e5451740739b2e29c202cc44900b201ccab48860ac3f1e24890561d907a421482d886caad31ba43818711091a52d486c8b572ad2586eab28cc4ac33448450c55a7952e28e4ad38a4eac2327f47ff8a16ab630b8c7f98cf4a78729c49e18b6e987b2b2450a8a2f068a30f29fec87127fa56929ffc06f21de0cda9fec7932be101ce039805908920e1c9ff856b0d5a1ba426284b50e061c44246943f2b623cf4a5a833b27fa511cb0853fda96a3cf49fe560d8ae65832b0bca41029628a2b0aca3f0296289ab09c0a5007158464099512a7ff016403984490dd24ffa5dec56b1779583e5228a390c0228caaf8ca3d07ee294aad6c1892b59573e9e98ac8ab5b06042f55051a0a229c27b5cac90fde2b2a11ecf6b047a114a8c0c4f723010b261648290aac34b74a2b552f9e7a3a228bfc4f722fd540651c8625146953a6a4594e8a31f28bc1a08a5ca0b7416c52b4c9b85c60d4c18b407380e6016422486ad0dd2131425a87030e22123479e94b51936511ca80952f231e558a64dd4b51e7a573c17183170676463ca5a8f3d15a2204456493d3193532e60ab8e1880e711243818cb900b21124a5a86e90e22123479e83d72af2000ca8989fd147201cc50b552f85fa0bb417788dd2522241aa2bc73b1bce55843d94cb988921c0c02c83e705c61ba426284b51972463e2b595cc99733cf4a5a8ad11022290c5638a9d14da20dc3008cb899372b44a5a88192a5d1a565248a5b149e463c525405988921a7c1c3869510c20164a2b95ad193657162f485ed0c7a32caa2bc05908921a54430885b0d3e2c4ca2b863f10ee1fb4aea873b109e0bbc03b545780b22c4c224869510c21a7c2f485e702ae145c032825b2b8a568202cc4490d2a216c430947f0d3e0e1c2b585732be2016489296090c3218f443b84b513362b4424690d928761574b0680d10b1e515c53e560d8fd60ce403794730075582644395dd0bd50166224947f0d5a1a7c1c3816f0e22123486c80590e72177c44340598fd64cf46f3801100b157c622486950ae651fc1c3863f2b5a01d4443856b10c20e8c34f838708f61ba4388848d21b2576439f85e52be2284453f8a6d1582296451582c5067a0ed44fa80e3031a063c21955f195a2509aab9c9e5140230bc524550394c629d45108bdf13d51a5622483872a0618fcad693b30d2a1fac2b5888328763cf422486ad08f61ba45688897091a511c72988112ae62b1aaecc73504be17ac0978064aba328d47008cb6ab8b4e743f655ad8c7e01ec03e88870e061ebaacfc00f0266096c0325557877628c2a9bc2ef2a330d6479f4c09803a30229fec81327f9540e1c386e90d2a15ac2b98ad12a0605bc25a95e3287654643d295d5294154661c080112a31540e2b58ad11e7a1ba4a3854738fd6082419c5471a7f253e4408533d8fd63e2ca5046959e7a112423d86e90d2a1c0ca81943b15a2204454e8a7f231e29b2673cce713793cf6a38913d158d380699e8a7499ab18f4a9b46958c7250fa224c695190e38043f3856b0ae6216c430848f07d2018426284c91e7a01f403d8cd50e72555ca5488950f660f6c22184490e160334090947300063914ab28a2aa8e751cc50b55579e7a38043f383e919aa1cfc64387eb070e18fcae84cd58d2a321c7008573091e01842628f3d00ea13242b5847b2aae216c430889507b6110c22480cd02424bdc430885b112a0f6ca548cd52af2391450d555780f601f41f483870c7e17ac44381811ce21ebaa40d48114113cf6700848f00c601841f485730fce321c79e87390e7e582493a54e786a656ea79ec6951c02321c2b9848f00c2131442d88610ad611ec79e889527d20f6c221844919aa033477b92f69e7b1a5470083e9190e15cc2478061027e17ac42d84b50ad61f9c23d86e90c7a21dc4cd940d1e7a2aa455d8a6d15821d14a5d86909e7b50ec56886e9159d266e046899b1e71380664395d91c020e1c79e84c5096a539aaa2c09d0071539e643848f07d201842f385ed1c3204fcb0380150c7a539c3d295c49eeb1fc45324f3d9eea38066438e01091e0fa4aa24e019c021a54643847b091e0fa425a93e900c2131438585ed223e169c66ad4a92976216c430889507b63352700c695190e56b41c3863d196617b425a848f1e7a0184031870b23361ea470c82d51336567a34ac38708f63804af887e70ae6321c24783e900c2018c39c873f24ea06dcb04856b0dd22b4434a943b2aad)))) (q (q (ReplayFast.packedGroup 6 0x256c01d803911f6006c00e93cca7cf0f4c430504f84ba07026cdc7ed19b30bc4a7c4cd58fda0bc466a402980b2053c23d8573209e1c1ca0e83e90e2600a44ac8cd880535074247814f209e1324262806107d215cc2b587eb00b20e1c0148ec310b6207c6cd95ad0665366e06681a5024203c41994cd9920e23ec9818d9b11d900a6374847b209e507401494bf285a15cc383963d20f6053ca6c848f00c61c4c0f984b507d2130c3f58059070e336409d8eab0735336675593fa8053413ca0e8713091e018c383814f070e11ec66c940d03e615cc2b587eb0fce1ba4a6c907b00524f9c4469620a83b1c3482753fb8fd61f9c1cd8eb70bc24feca4453e79106220431e8f8b0f5d413e02c941d10c2216c9f3904f07d215cc3f3958b0e721cfc9ed887729f9562e02c941d2b164fbaaf0c22f0569562e3f58573209e15ac9f3943b00b25074ac5871510c20fa43f383872c8a57840e0964d847636faaf0c1ff0e29568e53f83b513e9562e4ad803b007223ec00d93cda79a2baaa91d5a3142550769f3904f096a0fa426185730ad61f9c0a780590dd250749ed965aa83b53641f485730fce11eca0e89592c06562cb26895aa83b11ec2b595e0a7cf413c02c93e727de123c031814f0e1607cc25a83e90ae601641c395e3283a241c47d801b11da428c48453e7a09e0fa42b9856b00b21ba49f394a92cae2564a9156578dd215acb2d54f980ee01e403a9514a7cf413c0a7848f00c61c2c0f984b507d215cc2b58059070e1ba4af1941d15a2257c4b58963003653e49f3504f8e06413aa38cad128e15826abd8a6aa9fb0e3c2f5541d8fd61f9cb04941d1d6e4b0ca44541d8fd61f9cb2283a10382178436a888695ab1fac3f38ad4a09f016424692cd0d3e053c02c83870dd215aca1d857315a253f42b58ad12876522ca0e8959209d50762b58ad128761faca0e8f99209d50763f595dd0bca428613483a0829f01641728387029e148c64391b90d5a36c418e83172ade04f4a0e414f898a053a56ac01103fa52220a7c059070e053c8f08c5f08f61ba4850848f096a018456a87130e0e595cb1e95890051595e4ac9657078a5966a06907b27c658863489620acaf0b941cc81b128b1590e3008a68ac4341ec5518aa714122944abf8aa4ac1304ec31f960880534f8c4b5896312be00a44b74ad5a14212d402c8387029e478462f82e515aa5884b2b89592cb21ba4b2d856b0b4618dcb21565b95a24fe4a549430acb31a1c03e807b02761ec41d081b70dcd595e4ad896b11f6006c4b1895f2cab0074b29c5bb042958868508ad500b2317c25a83870dd25884af195daac870b943439642a9cf00746cb4ad5a142016462f93e3096a0e1c0a791e105ca11ec37487152c9e2564a069653296a2b542b585e7209618dca735653ab12576ab28c5e10741593e4ad807700f2593603a92a8a8cf519c5645645871e098cb0494372c89592e5588a67155e559c685564995961fe453856478ad63782a44d4890021591631f8010ac87004413183a10bc21fb2850c059070e053c8f090a0aa5f52d4a9753db92b201e49dc53bb981e50b443653b98e72580c3d950a18d5a0b9424691b91b6204d4a0f414f85ca145c1f491b90d5a0e646d89531027a1eac130825d29c5016602c962f029e321c42d8861111e428472e848ea143053cb178c8700b221841f190d90a2e0f8442d881f0d2e0e1c37487130e0e11245ee90c5223e07d491185eb0bda56c430c8f6f0fce500498294b9281a4f6c850847b155a29c49dc93baac83000cb0a9617147627f48518a16ac7f56b40784f6d80fe3db2b02c5e70bda412c7b78f770c9a0054b028d9cac7b01dc03c8075124d581e2848a3aabd3083c1985507aa8a470aa07d40f1429053eb17869700b211ec37493e30e261c1ca8395532ab21f4ca7588091562053c551550780b258bc3838713098a123c03084b507d2321c34b83870dd2541c3f385e70bda581caf4550780c6541caa55553955a2b2c55b95531589541e1b483e927c611ec5ee82e3218a56b491195072b620c5c7b783a30e72528ca4f94be9b67580c8c08db2ac730ec44e5469780b258e43838696ac730164444885b10ba321c5a4828b0d3e424aa6ac7310fd94f163ab87f70a6d3e1e17183571a121fb40da8eba9a93175444395dd0f4a1cd416982908d2f0e1c02c847b0dd258bc643848f07d212d40308063098a1c4cac48697111a30744418881278a18fc726844f08a60dd40d146978d2e35247c38a3b147228cc7238a349f0f4f8c7c38a6514de299caa98a6a9f0f58e47c38aab1502391e2af8e469f0f20dcb184d49a926018422480631a92018c3f6857329aa07b40d790c49c8f16bc7234697ac1e1a5c7c38a6514de299cb1dca6b1402360c50d4f87ac7218047c35639953e2a545038a210576293a34bd49300c2112403186971a931f9cae5831d036a24ea34bc06327c61fb42b994d5038607b40d8873f281a352434b8a649a935034abd8d490c022cc26a4ca9f152a281c5278b37058a3522b17c70d00b1588eab38a66ac173804540557b9586180454d5567ac162ad2a6ac06300c25164a49888d06d23074440831b18fe044c7268454a8b30c7418b836f019111263f585ed2096386202cc6e908921ab402c94d50e061c44a2c94b52c4629b4abd9566ac4752d4b11957b8a46) (ReplayFast.packedGroup 6 0x3ddea5486e9171a1c1444a94472ac510d6568863f295218641308b49284a473ca95438d8052174c02c8435190d08f6178825d074100a601480170ae211a4236838d047a179a431c3632c7d0e3643085ed20961fb41c69124847b00a4234846d029e08f42b88017070e11ec374886328ae571431f8f77224a017c0a984890e261c1ca529658a957503483d9620a94b2234229949d9c9a2202a33d4a32a222a64a5196291da65822a2bc619005211a4236814f047a11ec37484890e0e0ef2a1ac6e908f61224a5f80190e0e0844a00923128c550ce31b863b002550765228acb1502202c00154198a961ec2a04d64315314ff6a558aaaa7d75004af353e787320a8422742c9a5a20b2403253cd948a53ac00151d385d6474a11ec02908d215c411e85e6a5774494ae34ce199c22b1a954c379066508f601484690ae2005c431823d0bda412ca5e4fe382b63e3211ec02908da11a4374814f047a18e47f151b18dd23f8e24495da847b00a423485710bda218c236814f2946412c30c838708f61ba424494b720f64fac11e93e92cb6004c7f1870b2aa64f5c65d934914413f8ea5b94a328ce3f8c00e8d809fc73dc48d885bb1fc628e28d8c8111ee108f600b8f7702a6017c892846d08ce08f48d88714847b224411e51b19122114c72693170dcd44469fe886ca1a7286c0e88a009ee32aec5548ac10e8a3dc27b9d1b907313c261e382c984b20b22710c2a90dcd335612c95e10521218eacb8028872f2f3c538414f8ae2412c8c09603002500a6431802900b2053c1c3847b072e38841d18cd52a3a59145b48b4307a610d4a6c8713283256d4a16949e99ab38841cb8863005201641c3838323c217b41c68cd510b6222440e881f0fda52940dd833099ab01647108029072e0e0c2f6838d10c6053c66a8b432b263c2423d8713283220cc5138aaf154a28346c18ab89e1353641d1847b0e26527ca0c43bda85a50d4607886d29d6202455783bd154538861cb8863005201640a7838710c23884a8e964505e24aea710c47b070647848258e210c7a3c2417890d300213c263748909120e258c3fd801b0e8e3dcc484801b0e8e01dc37487010e1e23f43d788ed0f06220469c91109c430e0c825847b0dd250b466a82f11d6e0e6413181bf0022151c2a586e70e1a536483d940d0e265024423943327e133561c191e108f61ba4484890712c6006c3fd87471ee610d634f8cb0872f218c0148059070e0e5c21a8b410bce17a498493e716d204ec1c7828b19aa53544434cd589ee016466a868b279a558266ac4f700ee54f439d869f1e1110d61cb8863005201641c39457086a0f541e9885b00ca222440e8517296510d61c3805928ae0e5c431814f08f61ba466a941d255223f400d890712c61c343fd843511f533561c3805928ae00a466a8e2123c2597c784c6832c7938861c3805928ae218c01485431c421c1c1c587ec99ab0e1c02c945710c600a434f870123020e2c5cc4397805201641c38861072e4c241308b20872f0e1c02c8ea310c6053c1cb941d255223f400d890712c61c3447d87131b0623b21cbc38700b23a8c431802919aa3c248f085ed2c7a1a0c1cb873e9e13178c1cd870705e658f266ac70d10c7527466a802900b2053c1c386e923625984a2b88632c9e38848f0895b120e23f400d94fd1e11593e23d965f0a2e4b2ca2b948b24124aa4b27486399aa59841c38059293a46c4a2b814f08f6218c710886123c2522cb27486399aa59841c38059293a46c4a2b8029029e11ec8c0965d23c24ee439c895b120e21dc3fa88632c9d5976a4e8cd52cc20e1c02c91b128ae053c23d85e310c20e6ca4582f32c9d515e4ac85e3214138863f485e31c413a8e1788ea2a413597c2f190a123020e2c1d0826104ce01940b0920928ae546a904d4b5291659721c5c2f3071601dc9045663a91652d49dc85e307360bccb2ed65d12b53ffe7ff8906acc35274014869900b1597e2f69657871e1cfa850c2f12141515e0c480aea55318fc179813d22b2546a8d8d49d19aa00a402c814f070e11ec5a085e70bd24c249f384f702760984a45965723620e64178895b00ee4aa28d8c26102762d045b4828b2362515c345963ca363522c09d91b125520e02b2bc059293a00a49848261070e2c84a4e805900522da45cc55d7a31e204aa4ec05900520e1c0a78cd52cae575cb2f949d07061ba482593ef2cc108ee0ff833104760702b30c2f108f65364a1693eb293e0e8c1cc82630022596e31b965aa93b0bc4b22825d07320f4c143949b0e2a075c26494b50dd253643f681bb2939597e02c80292b8a04ecaeb82f12cae33541c38715098a12d4ac495b50c7a42d2b2ed4fd1025595e01480590d3e44a4aeb56458bce17a428b813500c9578e55d8ac11daa2b1aaebc059005254741c191e112b600741c3814f120e53f43fa8c3aa9fb00e401d95d699ab01641c38cd51e0a248ca7e82f104d20044ac5c13b074153f666a941d0d0600a402c814f0dd21c2ca67895b120e242c47687f5068a3cba9f3c02900b24f9c98454cf85e61fb2a0ec387096a578a9fdc5470a961b9a66ac703005201640a7847b0dd2123c1f484b500c61c2c8f0904b0bce07cc66a94cf27f60bc49e653fb8c6e4fbcb2d53cd8d0e5224105801099ab1ba431e93cd0fd233529e6d3cd0d0e522436a899aa79b)) (q (ReplayFast.packedGroup 6 0x52ac79e8f0f8be2211a6c7cc0f285a52d47878d8eaa4315c42b585732a41130e172813d09862d026c7c1e105ca55d42b885731b1d55d689e81e105ca535458081e92aea17a42f3813502760194276807704da0e6418793feaaeb0b94a6a94b50dd2130c2ee88110b5a2b4466b9563893e11e2a36c71128d9558694f8f0f29a9554e2b894ab8bd2179c09a84ed00c951b6a1694b5295651b43f387e9297e5354a95c6192bcd535609e8b41073617bc0b285190c2d52fe340867f0fd24e8611e93a0a8db51b4a55cc0f285a52d4787546da87e51b40f582f11316522ca168399074652ac5608ac71da62aeaa55d4b529161ba49138e88a8db262c607942d296a0a2ca3654a5880a2c82a36cf0f16412c065808078a87f00a435b53b586ce4ed29e1c18727850e060078380a84b15c42b98074a787058c057521b8fd60e828f2d1410c2d46c6a378ec4a25f47940f55097959252d49e14d49902220643f78a13069e27da366d3690d993356279807898b713cc0094bbd827a0e6a5a2c063225d1b3611e85aa899329646d68a2a898717bc28c91b9096b36c41cf82ab04d90e3694f87ed0d6e15c40f0895a870f0d2c62d42c785160fba11ec67f0d0200e2014c1190e0e00a202cd3f3155900a608c838d00520e1c16393b3249a220c44387a70d9a577402c8b4910ae222c11e8c87003215c4247870b04e61fb4169829105c607ba02cc38702320e3416393b3110e57743d386d3249a00a411e84b500b249e48d844b5990e123e2b88013027617ba163c11900520b1c29184b50e163dd4247805908ce183c2b8838d08d217bc88f8017027e2ef456894a902f22d242f8838708f61ba45fb9563165e002486c827d284912d601482c70232123c02c84670c1e15c41c684690bde447c00b813f177a52a437487051c2e558a247c029058e2d241c68523070e11ec3749441047a12d41f491eb2b3213142d19096858f352411ec70302330e341c3921b02322d1490d8119071a00a4291823d091e15c4a1f871307d217bc307801723d60e1ca0082c7223e04fc03e93b917ba51c2163c0290a4608f4247857123d632c208cc23d07d200a4291848f0ae20e3490d85ef1692183c00b84c9098a47ac25a847b0dd20b1cac4943b15a2130c88f813f02f21c5466a8b2f050209fc64d943b15a2033408c8acf14da568c5154cd5a8762fda261c6e92b322fda163c23d07d200a4291848f0ae20e3490d85ef0c1e005c26291eb096a11ec37494b5058e168c09f8ad100fa4ee45fb42c7847a0fa40148523091e15c41c6921b0bde2d2426191eb096a0e1c1e9959902761c5430a854d00260b1c66a521b847a35260148523091e15c41c6909095f329641dd8a2a847b08f4244962e8ba758b4521423d8e1a08f4356869f00520e1c57c8b4928fe0f4c38885d31a9256622e9c38700522be45a49441071a174c2ee921aa8831fac2ed90e0a43708f4244838d070e17bc09e959305e2221c03c91fb80ee1eba57cc23d071a00a429183870dd2131425a958915f2185c09a816522820e6c44387eb243508f6386823c859346e41729458847b1ab434f838d0052148c1c394b523f62d2430783d32086225416484b5098612241c58615294a12243748dd7288208f28fdd4b5071a00a429183870dd251b4032813502ca45041cd87eb05e20bcc2f794e309f213dc13384c51efe01d48fd54a58a9a17642ee85d2847b47ec09d823d00e947ee1c0801123f551b60148523225d3dcea9882e504fe3dca9f4c66f0d8d0e2eacc82610bba13dc11e90e107160e7266bc03d007216a22e9c5ef047a438417994e2886b29d451083b513d50ef6140873e871b0e3401485d70baa174c30c85230be20e1c23d86e9086a18e431b863b098a132425a870d0e261c1c2d391eb21de4ee466b83bd0c1e31ec74a90f505c651c46d287c70faa51b4a414cd799ae2d9c5a44cd78dd2185c0af8165228259641508cd69ee329ac51488012c2d360656187f7154d1a5e968839c886b0e3401485f1070e11ec21a8d8116922224004885d07a60a0434b8b2f29661c3426287131f924f84a558f71294a515c72293e8a95729ec53e8a77140629e450e87451e5952967b88d3728af28045348a652146286a7b8ca6b154e391c54d4d81886a18fc31e8387071a00a42ea852308f61ba430b805f02be0594a2b91eb27c6123c389870700265294b0194aa886b0e3401485d70ba60e1c6c08b49086a3db423694570e261c1ca0095851ee23784a38d4ed2c8250d67228a1b27d31ff45114c7b911e31ea7b8c2eb21c136061c680290a460e1ca2b8f6d091e47ac30b80190e261c1c02f958504da4504a1a4cd788a6207c22644358052175c1c38059047a43841798f66871b10d4a388639071a11ec37484891eea3dc43858d8127d2007466b4f71a7d23dd4a5a8f7119af365c54a8a9b19ae2a62710c2ad1c4152f644a8008a96718f431f92d7002551c61c6846708da51c4568843508f61ba4a2b8bf6a8e30074a1d94a91b2a1ea4463545789120e329e1c6e927852d9e1e98b669eef0b8ca0f4af99e7a51c221ac38d08da006401485d50a460e1c3748af9165e45fcb0187812866004c31f817f086a49d4391805f050209f430b93b91eee1c2c7ba8ad1295217c423d95630012509644a844d067650927bad4bb1eea29b2a12c8132ae9) (q (ReplayFast.packedGroup 6 0x2f641d096458c76099c0074f998d160bc47cc564392b23a8c27892d0ac830bcca6a562f8f32125c360562d84220cdab10c419082e0e02b0ccbdb1485558e34484f92ac5584684c8a16abc3010411355dd810e0224218471b801e1c6a9e7d2031dc24f3aaedd0d910c1575e4d885bb1379480e1cd8399026a480a865c83d219540d630c8a6313ca189481a8a5eab8f40d44f555a786a20b8c251849f26ca1eb4add49978d12265aad1c1f90f3648aa901c26100c91b1e01a80330d8d228e5a493088ec313c429445878782480a299c27f1145126624087610d211186299858708c21262ac9c0bd05ff0ee417f555d81da54ae24f803ca9cb4d941994cc5a5fa524c64d4c3d86960d344ee4c0b9492365c52745df8dd23312261c4f12891086610c84c329ca30f456494b50bbe1c445ca44c3987a2b2455b8219023229745628c0b0cfa1da426186b7260e54aa605c711187a2b1455b8abf0f0629743748a15058a55747718c0aaabb30f452e8ac515922adca95d2a7145d4c1ea959592987b086408c94b50bbe4c1c33e87690d6e30f45598ac114861e24aae81db03ca49d45a484f1289255a2aaeca432b4e568caae8002ab4f55a452155a387b6564e0f48b4916b554ae14587690cfa078486c84f124e95486ab29494a60f1c44983547580c25122983cc3d04324c1ca728a2b0bbe52d4a3a9512a60f30f42ef8a43181e52d4ab44c3d843230f498394e585c60d441ed83170d5607a498fcb4910c14c1e61e82e304321ba4983869d0ee61aac74a91b506760d5498f5307987a302e10c8c0b21b2183444a885aa22328cc812d121149130f63888c3c9e57586450b4c3d8bbe52d47b895651137000c50b889b13f9302e44a90428bbf08642618bd707aa04d42ef4813a2224484ad3862514950e5e1fb89b684331c444098f2b1ed62b24a5a86e9043230f433e964715061ba41cb4219942a2b2c5628ab70dd22afca7f94e50f0634e452e8351204a2a0c3c18e4b28b6086460548138232564cad1881305c60d4ca9548139026568c55994b502322b1c7958a4315821e24ac9948b1456571ca908a7f13a226444a6947910de41b407c930707623b2a983c67d0e861d7c3ae86b7113e076c0f28149260e49d2ae3c3592ad154862b595a32b2619f44098ab315821e247958a4328f20464a5a886f224221b41f88a590c321eb4ae395211e6a08eca8c55c78cfa13e46c78d592b6b17bc0ac90ceab47564c33e8813158e52d47958a43252228ac1718ab315821e24a3c886f22420fc452c83512a6e50e419855938e22204c5638f2b28f252d4ac9559781a63512ac9ca43252228ac5088ac115761d1c55987890dd234e452c8351204a55d69e995e6902744f43888812aa57079c33e90690d6d204ea9594b50dd22044409833b204a2b42ab0c0df0071556e17186b7063619fc3409506aa6f1aac3b591b4aa5f19c4360552b9e5652d4a45871100061ba43889610a8730204a558209287154962d584bd0b49548617695372115546e9148af0aa2f19f46f054e98ae637d2a5fc56b0cfa1adc3f6898b03660bbc597895aa95706dc0405229868a0d3c4ef502585c615ac6f0867f0d021a84a8393ae82331aa408c4f2b8dd2130c34e86ab29561dac867876d026a533491382eb296a52fc3a19229204a2b245638f2b14554096a5a94bf29164094aeb54cda5a24dca812d48b2ab604d43a194b51062533430c8eab073e1cbc81254cd826a17ac393872f1caa0fc4a8b5229a91653345649229158d533656894e8a97f04d417291b92ade0e7ca5f872f0c324092795cf2b14b140968f085ed0fd615c41cf839b04d20fc48129524a97f4c242f587eb0e5e0e7aa55c4c30d3a52d437492272a5e2aec5648ac127a634b2a0fc33906620d6cb1f537385d64dca1e6c05f21c20f3409e941ea90b13f48f05209aa362d0266accd529913ffe1c984f30bdd0e2e33e828b28be0e2c5ad4bbd93161cea2efd04312ee2252261c5df09864fbc5a483d32086225420287e9177a52fa2efc4c300521adc9048fff098600a435b85e313164fbc5a4828b03be410c59088950bbe256aa36c41929093ffe26180290d6e3ffc904c1e524114f0e2b987ec9fff130c01486b70dd23ffc0ef920996924fba7ffc6b70bc6262ca5a81eb0516410c59088952aca177c7ff88ec8bbf262c0f5828b164215c458085df0812101c0094df985e20e8415a813b00212c861798df88bc7317c0f48b488bbf07ac145898b1641130e01486e9098619f4a369209278645fc9dc84f10bc613e44ad82f32956177c8dc839aa95751bc0c58380a8db19f4178895904d230ec27884f70e76077c03287b3026a51bc85053c3a78615c42b9895aa787363c9e1895aa413130c33e94b500521ba4a3682e50d6e0784a908b988bbf45fc9dc84f90bc6177c2ea84f121424824b31546da91652d43748811098619f49138ad0a7870bcc09e94d5168217bca2f946f09e213dc03293c3001d363e27c84790e7215249dc4c3b92b209a40e084f70e760ac43d944c3a96a1ba42618ac91ed651ac40844c3a85a52d4a368d8f2a561f9c1728c0f2ac21a84340867f0fce44f461d833b118a46ec03184c300f201d403b89670e2253326c7d42d296a54aca3680290d6e07840f482e5285a363c5608ac715761d1ca558573071952ae56384c312b6) (ReplayFast.packedGroup 6 0x2acc560811f13ea49cc5158073296a1ba454e84bb162a423c0298a6d02921d0c3c489d1132251d452196330aca132e33384caac6704843dd8651139d51d609a9372a11f2b0444a8a592d6641d658a860f206b2b3442f44bba3ba2acc560878900e652d481a93ef148612ecb5a44cb96ee0a5c34844bba06a4ae403993ef28ea15ac014807320ea2d5c27887610bda12ec265908ea57347745608ab300e652d444a8a5925725ae4b595035823e47740148ab315821e24939807304321c54a5a860d1692183c067963316ae0b3481a966d14865a64b5ad3d302415a662b5956312b659ce2b582ef01da54942eb80aeac6747745608ab300e652d444a8a5922c25aca8eec11f24e652d4374963323b9598645688e2ac671ba4a5a811f19d2365eb028d9713c92d961268b649b2f365c4f556058b8216fc53151dd944a47744f755cb8ad617a4a9280a52249571e861855b0a7e1ce2abaca210b82277aa6bc2611641458630692cb10b935d65a48853059a113a605c5e709b62f0a08fcd75023e2aec41c8ab3296a55d42e28d010c323c0a08fcd7515662b043c48073181652d408f93d322c21dbc58a8121148604d4a66516184321c5403993d315662b043c494b50052048452193ef206b0f2c5a482cd2cc259cc3448d8e824320f4436411f84321c540398c0b06e201142b585c5024208642e2856b1aea1c540398c0b06e201149398029023e40d410c871500e649cc6058d750052218408fc56b2ac617141b880450c1a2d245ab82cd2cda256c070811d023e3af40cf8bd92237255c0074d75a96a35d48b041218ede2c5430781a10242047c0aa8bd92235458654b86e92d6940d61e58b5707be13c42f695cb223e04726bad4b51aea40d45688ce8a06b03cc37491611b2e29a481a8d00a2c32a6468086192b8d35d6a5a86e9162e08640398c0b1aea0f2c5ab83dd07be014c30684f1005214a425d855927721f9cb0285ed211f447c2d34d7584321c540398c0b06e201146ba908f0ede2c540d08ce90242047c0aa8ad117b215ac88dc55b0bda17a41f49160a11f35d483ac86100e535d610c871500e6302ca5a86e916921dc4166966d1d12086438a8c0b008a15ac6ba80e71e06067ca6b4c0ba96a41d46058abb1072423c2e29574a11f302c83a8abb156652d48478d010ad6573a847cc0b20ea2aec55994b51a0218647fe95ce981749cca5a86e9223652d493986e92d321ba484786e9254e302a83ac073296a41d45598ac114b258cc44a96b3159a5ae2b59c7892d655ae696596b78c1a216ab19c073112a4ae458a860f10bd4ae642e8072a0eb49cc03994b50dd258cc95c9075162a057488d82190e2a011493994b50dd233a4af585ad1add41d644a907510b601ca95cd273296a4ae2b57c4f1259558ce83a8073112a217a88dca5322362892af5d5eb254e58caaf5ca1b179e2872ac0cb1510c14ae63749698a0eb49cc03982190e2a52d43748b492b025abc1e982872572011483a8240a5ab294c1a08a24a0eb57ac96a907514a6448451e56af80e622543078796ad4315143d952d5a0b64b5483855ebad422a6aac0c073112a2d24307828b0f2d4cb62b5969ca4e749cc03982190e2a1ba499683db2d5e218464d87432b014cb610c871524e62acc560878900e652d43748a59265a57ac1e896b3a242290aaf5cac115761d1464d95819566199c6e5532d912a498a939c07304321c5437495eb265a50341ed96af10c249cc64d532d80e657ac10c8715296a1ba4744932d2b020d942b596b12d66199c54b96b59b2e299ab58c3db062e0c7c17396b0ad670f6cac0886124e71d0c93956b187b621843b78b150ee23bbc06295cb09f235fa777c1351dde4912ac0c36507b62d2430781e32b014cb61ed96af05c64cb2b57c60d16925ab60f19446abd7086437495eb296a56dab55cd5900c2576c1f18317063a08d40628155122a17ac345872f03814cb6430932d2d53031c58a55eb80e6225410c871524c615acb548e6d10b6217c73783d121b22db4af556a98c1a2d2486c96a783c6326ab52c55b09a1594e2b582e31ffa36dc7f986370c7601c2931d263234501ceb298aa10432526ca5a86e900e55a8e54f85c113ed5a866cb8a6aad3f142454d5397a87a127c1ac87ad195658f20fec1fd272d5a762b8857325ed5a6e13481c0aca70864a4d94b52d362ac45518ab514ce594c54b569bad362a9c54a8d8714c95a6e3749697293214246cb8a9aad33295c88d8a28a9df056c0ae83189d333a64a77561f93c2278cb0f89f2ad2f29ac2848a6ead2b29f42848a80ad273cb451756919e5a2852b47c1ed036a06c4b32504f85e2413ab46c2f1073d40ae0c5902aad170aac1cd5689805214a2b43c4db0bd534ae2f38d2b0bd55a1612c8398ad07004c8645681802a0322a67cd6d299d59fe2d68aceacfb4214525567b86b232ac3d69518acf328e416c8a2099570bb4655503ba076285aa6bc95729ad59de9689202aceb0b8c198567384c22c84b36895aace301e427e566f908e3494b07534580321a249a2566d83ae097c148566b947a2f6c529566989e22562b33c4f102c60192a6ac96b0c02257a91bc2f329aa48dc0075665a48a598e278873ea48b0b949228064acc31f9c2ec9598acbf436442f565daa4a0344073892b13e9596e1308b48ac9f15ac09e82f329aa))))) (q (q (q (ReplayFast.packedGroup 6 0xb4c2b587eb0fce3a2402985df047e046443f947519e62c5ca468bd70d561dcc42a8b2b063a17ac69d80c72186150496f548d8ae615c43f587e710c21adc0f0830f29a12c5e2b98571162d33ce5a4885303d21ada65cca3d148228fc3c1942685a73a2402985df047e0b4cb738cf31cda17a42f388790a8a379ca3a948d1972055cae1552d8bd2572ca46c2e3165551d60298e89047e51d4a3f801d0dd2586aa13d48d148133ce744860d1692177c16996e7047e33cc6f082e303d20f8433f831d2616512c2f74cf380a63a242ef823f05a651fca3a860d0c1e33cc56886e9284d33ce3748f0319e616b425e86cd2c8e509aa65ca491432367c4f1530b8a8a13f2595c86117ae1aac98542d3a8ea3a2416985e900a6177c11f8d9715a6179c374932324e6316ca658b3b0fda1a744309125014a2cac8e154cb9c32550c03084fca8eb1c4411f530b82aa0c72978ca99033227c2703c1e72ad50b4e74485df00a608fc08c871104e72d243ba860f0c1a51fc991927310fe51d41698857052209ccaa18e069b2f014c6cb930b0bce4bc4a92530b80a6365c3079525223e17bc978ce9724e603b41958c5b167600e211fc6e92b6e08fa93dc1d92dd547ee2b98571298a47ea58bd273162e00e401d8bb4962f0d4c3f587e703b207fc978423f8bbe08fcb7387151d12014c58b85e90bce15147c487af269249eca658cb92616386293dd52d0bce17a400e86e92a4a447c030927b09f92c5e11f85df1d12014c3748f752d86183c306801d0dd23c0c58b8cf2ae072a6c5358a57145224ac4f95701911621fab7fc3e12d4d59fe51994430afd08fe2ef8e8900a608fcb3f85e8adfb268c525567fa6463674892813f261739bc430423f9d12007402986e9047e214c985423f80a608fc939c421110d08fe744860f0c1a177c029823f264651d26cbd2731d2d08fe744860f047e0a4603e801709e604fc2f7423f8dd2177c38a8e8900a621fc42b807d0052183c5a4801d2a861fb46b6868d027e06fc0da85ef0522430c2a0823f2cfe13422efce891b2e1c543b4867d02321adc98395650bbd5bee5ad85e92dab0a2c0ab80648bbf3a246cb871500a651fc33e876902321adc98385de9b2f1c446cb55d989e234aa85ac56b06a65b54b4e423b8f4608ec58a87270bd604bc0ab90b510f2217a11dc7a50f46216c43088791cba38dc87780392bb208eab7cc6e928555b96abe87312dc903aea9296f901d643ba567c01d159d5be6ab180392a4955263f487312a9238dab7bc88b0a595bd6aed84f10e7156de00e856b2b6d5bce3f38b490bb2264a8eed2632de2221c5898421084601c48778bb49b2f00743748acf23ba365ab78cb4910ae5a9ab77c35501e14aee2b987eb0a8a53142f581e125755bb6a4984fcadd74aec99e85eb0a8a1ebab74c5490a8a11e403c56e780fa01ec3d756e58bde574cafa4f0b8f463c2a93dc49f162e5622781c54924f53a2600e86e91e7a3a2479e86e9003a20442d68f031b2d38a60528e290bde14642f452df8b964b7aa0fc67d0846220c44b96e50fd615c42b98e53096201d42e5804709a2430c2ad876b0a3e1adc0d7941eadcb19f43f6939d2dc735645a295b4adc309fc59755b589f23564ada9344adbf07948135577adb6014a780c56b2aee128c8638f00ab3f5754acf8076aaef014c2b5887f2aee225a712c66f1c495b0e00e8e88aaef3a5cb619524a9e755dca7995f6adbb13dc4c956dba656221a139d0270d6e09cc14856d7adae220a95cc88305664ae2b6cc4f71e6d4c2e9858aceadaf0acc2b592732a4a2c1c93d90eeadab4ffc07182e31c6d5b4e59a828107d55b46aa896cf908e212c89587570756295a884c00f0022442447d56cd86ca076418f554d86ca5532687cab1154628f4b1187571a1d2d662788b58ad971ebc4434cf3aa4a562488f849f19e55b261ac939d06615b1e20984151e9d5b16166844cabdf0074af756c3882649cc8775497803a525ab60c0610a4e34aab5fca6f150234f4516566b883e01d4b20c5732c81568653395672cd505e60bc81532b415af60ab83eaad7714642f7520d803a1ba490642738d0209cab5cc67d28de1cec39186b6ad6b3cb450856b394be29d48f68a80ad33004400988faab3b502455e5475ab42004c679533f88422202985c5ad15a256242b5863921e2169295cc4231e9d49ce31c81872a4947762d691dca47b528cace960f27e250243a68537149247b452751dd9e062b428a3c41d1f3201da84bd555228d053e34484f9029d1cde3f3813d0e6e2c822efc01d0bbd423e4288849106e583a73fc63910fd302e20a863f1109265e2b8899689772a04b05933f14950a5e46e8bdb12cd086620f94870026003c4b540e181c200e20bac87b256617ba08fc78d24560a543de405380a6425a039c0b5052d014e10c8f75296a08640298aa90dd24c2a029c6e9296a086438a807323ba2b049398a2b023e27d402984bb02ea2aec6058ab282eb2a7455d874510722acc3c4821302ea296442c886f07e20d646ba44bba3ba2b040298abb156601cc10c8715296a1ba495c84bb1817340441c87890c32573c2b58c0a897718345a48b57059a2aec3a28ab30cce1a4c55d883915661e2491e417583320cfc3c489d1132217c453680bb0b7a24ac082865d1cfa1ef45cb817500860a5473f4053a3ba) (ReplayFast.packedGroup 6 0x2d8eb079634962f0d5c7b482e31f0e1fb48e186892a891d46b498a148a730b8c67589b703ea0fc4862438da0ee33d2139c4e91a5508fe2d88a6a822321fc088888283af1dccb5b4123adce302a088cf031f1103ae11f811101d6048a0d5c5e724ee17ba091cac115762b1c3a38a4310823cf458b40eb81d61c4411f80eb00a651fc52c8111153a04645218ac11422048c0d596e703ae5b5c78195251c524a7c1398a2b19e654b2139c2c5074a039c4c789f483af5b9c536947f14b2290c55d8ac103ae3e246f3827314563784171929f1c520ce2139cab3108219bc09c41d79422290c03f85490a8a14fc2f385ef25be183c88f813f1c32005410891c306720d541f88fe1145506ae11f8a11024603ac029947f14b20444521811915824a146cb932304e6586c2f485e709e6550ca2585390a821fb496f86a11fc254ec5154123847e2b04075805328fe29640888a4302321f9c3f585730ae2256c5958123110e4a14939826f1fc228ac0f0838d03821dcc19191b4824703ac08c87e70ae208fc2b9895b16562d24536856b0fd6014ca3f8ab302222aec52188410cde5b9c09192bb145604e616c88010bbd048eb73811916562d243d78f8b0d5607844308e5d224a34ea088c0eb023208fc029867d02221da478586b7260e048c4c58b2f0e761cfc3d284f1297e0e042588423273a1fb42b995c712b64b7c0d780e30671048e33e87690d6e5b7c0ed8b49268a256c93a857309e25bea088c0eb023208fc02981110ad606acabb87a30f4a507c1c04111847e03ac08c80530222356458985e90bce13c409187a5070204e409781d68247014c08885e709e217a45898d59024608fc075867d2b3e433c0978751070108ee3009582822308fc075805302222b1c3d187a5070217c433e96e32afa560a088c12301d619f408c823f00a62d640d58f0104761d441c08f4b082a431c30b96e302ca057c0ac84b1089a063496f810f022213423a8c413110d0be6ac18ac6847713dc9f241ab8e2203aa091c0eb023208fc02981ab0f461e941c081231ab217a42f38139025e13c40ebc95b00ca077c81341ab847e296456380eb0cfa290c0298f3d0246356458985e90bce13c429b87432b3d048e79e823f158e17c42e940eb847e048c0758ac714da2d943008a9c81d703ac6ed8052824703ac02996f728e903ae5b18715047e2aa45218ac1156627444c8894d0dd229640758abb2dce572c54e823b0fce1fac2b5857323f629b4a1d8a7f15a206ac0eb812324f628aa091c745024636841f983f5092e351457d87512032267a0ebc5730ad61fac2ae87e716925c140eb933d03fe57f497792da847708fc0758ac114862aa455d874510822accb5580eb047e2b04521871514b2572c5a496ff047e290c52c80eb14560b645368f75153a2aa455d88411566199c681965d0bbd03ae11f8b630e2a014c3d187a505f203ac3f387eb0ae215ac2b9895b184608ec93188792169308e5a485d90ee2574a075c2f9047e2d8c02987a50f460e045598aa90cce03ac9318f692b1e214caa440eb81d608fc5b180530f4a1e8c1c08ab30e2a3a2461187a50f4640cc1c04c2394fe28ac55489d113221ba42f88a6d15a25722075c2f9047e2d8c02987a50f460e043c08ab31552199c37487430052404c7b480eb2876308cac7cd592bea17a2aa4c05300521e8c3d28f6901d650ec1c0878115661ba4611cb4918465b92809c23f16c6014c3d287a307020be45158e8915661c548098a4305b22aa43ff86670bbe29b2809c7a50f460e0480990339ab217a49238181273a38da809c7d115521d0c01486670c1e1e943d183810f021ba421195490fda4e74611cc23132d3a26077952485f308fc52c8aa914862b0456394b705f12d8e11f805320662d8cb808aa915822aec3a28a4310823a245634b6595822aeca5b958e96c708fc5548ac120662aec3a28ab30f06290c42086670e2a014c3748a592b964a14b7587e70aba1fac2b8856b0ae621fc568943b12b65c140918a2b03b21b0c5b28b62824721048098e2502465a1ab82ca6d1eea2aa45608abb0e8a27444c885f11692183c42b8bf703ae2c745158b770afe5bce05e8072add708fc5218ac120662aa455d874515662104b7596abad56179ab75c23f1582290c38a903314b2572c5a496ff047e28ac11f8ac1148640cc53682d915521ffc55d87451566210433380532dd6177c74b952506563a52b75cd6d110e1f7c2f796ab89b63892ae5caa915761d1456394b70a6d40ce38a823f00a651d4b7b90330fce1fac2b885732de6256cae596f503b25aac58a55cb910e0fc4b7b8a59153a290c515906113ea0114b0d87e700fe13dcb6e82d10e824c141af8723048140ce11f805320662c4cb0d55c99eea33c405a95caab3f5724acf8380ab973dd4ae5561ba64649cc1c05033a8ea2d243b8823f00a640ccb6e825b26460e02819d47516921dc4819860f047e014c38a8689110e256c1f891dcab9733c405e84caa3bb296454e8a4323ba4c8c9398a2b0702069483084f713ea17bc1af80df28963ae2ae1c7e70bb256de5ac8f36a91b104c20a8380a8eb08fc5548ac1158e1d5c52188371d1352dc58bca6d1a1a2a722efd43b05a7347453f423f9d12177c11f811905a61f9c58b96e723f62cac5a494752576078499e87ae96571dd40ef86b6962f)) (q (ReplayFast.packedGroup 6 0x17bc6609172a47f288c4fd8e7514314326441842305660fc493787a3247e4e2486481152d7f41848c34c8b871a14e4075888911062c8c63d8c8b18fa14b420a8f890a8a14fc9778b4910b20a24b5f882306ea011c26896cf990e15c414856bf9052115c2e481a2ad4b005c2b9930b0bdd5a4e1c6853901d622244418b2324c63e242a292ef0c1a585486c8c9b0a7203ac1c6888924c62c8c4418f890a8a4bbcb0a90f306ae33d2977c8891106216c73792eeac2b18345a490d9051a21721c6c0eb0e1a0e32aadc0ed2385534682181d721b14cd6387811906ae0b8cb4985730ae2534417181e122724cd4aad80c717ad0c265178a15061227e21c6c0eb0e260e32a92ca511476288c5568a9520d627b2a6fca25152e27bc529928dabe241826bacb490c1e18341b08c7b16ae0b346ba8457081e068a1c6d6a5071a03ac29c86e91a5e15aca9285c301da06ac2d1846f0a8200f41768e950d164a32697d4011c8a34bc6469427800628f2646cd2f2af2585492e95fb000653b449289a9146a510c4b489fd29be28e451887890c4a16bc1628589092e5afc64683a310c21d0ca134c8d858a0cf4b6786030bfe3232b67c2c5067a1894723918d09023236796842d0eb63232b5fc33d0c4a17c45a48e471aa2463413a8481116622acaf056159a5e585451796b7942a428c55f5615abf6000cb0a90a313f95a96075871315620e3429c80eb14822a9c5148a0f1e5a0e143a18c7b14ad391651d8a23155a39140a54d2f8ffe1ff450d438dad4a34bc55b80eb0a7228f4b4c8a5306ae0e3495d9415181e327ab55c83d18a134be07587131a5d1d863b095daad4b1c4c07552efa8d234aa946c4fd00c2183488f85e881430a3494680a1062d34be97780eb0a720e3469796a4871b0b8c07583570ad63a541c69525035606d423b93d09a5f50e4b4c94012d5628d45238a391a5e28fab55d4012d565adc8908a14ad6f5adc8908aacad6f4484b5b52198e8a4862b5bd36f157d5aaea0094b914ba204c52a56a581d614e4b4c92ef14822b1452b8809181e4482b4cc2e306ae31ec4478c590a4e46d41468b48a5df03ac29c92ef24c6207c95dd25d24c60b8c58b87e70ae615c495d89150ede2c5442a91b5063206bc0639172ad271c3c1ab869d1bc15a1e55a96871479028605080c8ad0f588c65b567f99762a5a29cc0eb0e1a14e4b2ecab514ce1fe4687453981d61c3429c520ba41629eab1cc02d13c149be441887f1fca49bab03ca21220a2862afecac510125722afdca1722e228baafac1ab066d572e6928a2ea8f33cb45004539a8f203ac29c914f18154f6600788faa12f10843dc4c0b8e264f6415dd4d918161c4ca6c86e905761d5c84b89fd1462436c50b42bb9482283c51482bb14ad425e3ab9096a8f303ac3899478ab535824afb554f8b564da401c540fa81e2024aa794eaa81f5364ae4950b202656a4a0755c99ee22b12ae1c4a3093e13f40d555a98a124a469488a22ab4f2b0c3c48acaab3f2a9c3c48aacaafb01f4afd5577948a2b2c54f89f714b628b4ad49060aaa3149c3bf554f958a503ea078aacaa935afc4fb5543945e54b65388a83297f34f44fc548f94fa29ac69e89f2a8f314e4a6c80eb2ab22024a008a71155a28545179077193a27e2324c6810c9151d601e80792d4950e66078783157d1a76350869d2ab514e6075870d0a7138660ac8e189e971c3c1ab8f4aa83f0044a534f4b85c6046433e95371bc2556c2b9857103c2534274cc2e7227114e607587130a722aac5618f4b1d322b2c3c494eb0ad603ac2e185a321ab124486a438d86ae0e3229ccf4b1d32404c29c8aa7155a20243c48e99155a15ac07585c32a4a168c89080ef2b4e294274cc0eb0e2615ac07585c32a4a168c74c81ab0946127c87887ed111a207c9e8868b2dda523a9e8d5451d7514e607587131e964bbc2b580eb0b86168ca9286e90a7203bcad393d0a5df15ac58b80eaa027404c52352bb85c650e45c090c5030e51bc2124f4b81d61ba47a5871314264bbc95d914f15862af43c1907b27cb34e452d52ef9e9603ac95d8b170fce15cc2b8896325b601f43d184f71e165b04b6c52db85c60d5ca328bdd218a56ec0d780e319e94aee540880d20672b0c565941728f231427a5d0331e9628fc5198a3b23da28e27a5c0eb1e9642d481993e3229e48f293dca7d14d6260c54d503381d61c4c8195277801e5a6285ad3e3216a2ab2819d3e301d649dc5208a35146628e4b0785af14760d5c2c190332cfd49de7a593e301d649dc55693f1229e554293bc0eb27c63d2c85a86e9162e453c93d85710ae61f9c41b93e325761d5c96d8a07149e49dc4af52db8c025b3a95dc83727c65824b67527b8ae215cc3f38a6b140229244b5875724ef34e43c088872b86108ca3284f72db20184695514f911a31da85ac837158a29c48a78aa0a067070c0588d089e9703ac37487131d123d2a809d60714813d2e29c8aa7154a2a5471a8a768a73142429c8ab89d13219474488931e032c5c1ab90f30ae615c467a9173035e58f2744c36910ca2c5c2b985712c7a3a2467a81af22e53a262b8857305c60da47298b6509ee3a245538a950a6229da744c2e310ca51e440496950a122a6ca3b8e3f07e21e0498290c49b2f20f43f24d0385b258e2679c1af0075302e51d93f12a9d2d9617193652b75) (q (ReplayFast.packedGroup 6 0x1bcc67552ef8be2170ca0094ed1e3a0e5ea00800329c620045128a19072e289a864d4710b865002184c30915590e3619480eb1112209c1ab8329111203ac6ed8fc521920ca444488831646108c58380eb104e4bfc1b08fc51bb620942e183f11f1214fc269847b25de0e342f8926f19165ca478eca331e3a28e2b94c88911060fc4b94972b1442277c50c866d13f55cae1da89e32d9f3f844ee52ef96461514977860f2d9d5ca644488832e4f0fc4b934c8b99162872b93ca631492286c83089e4ae4315c42f746c98de61b22b4fd7270355343ea7d8a6f2d3e28b2194d721065215ac68780eb0b8616942d184a3093e06acb93867d06421fb2b93ce29196613f411e9138abff57fc538572186523ca46874ea78d623a9c23c444783ce326c223824aabff29745178acb148e5bfc4fc51398a361ac2194c0eb065244e41b49191280257fc0758d0f22720ca41b496df2e42582c4698a7d0ff25c24a8b9725994229eab90c0eb1a1e44e4194972111a643161b491911eca5c24a8b8c0f2e4638fc54c8a9705c650041b4947707e22f0486291ef03ea079c59c86f3140d5c860758d0f22720ca4b6f836923223d94b71c8d30ff25c24a8b971cadbf0da48c88f652802299c531972114bd50260f38c9aa36f07848db531b83ce4a4c35a848926353b4e29186b0865344e40758b9b111a5004aff83292ba22872194cd0f11a644e40758b9b111a0ca45108a2f20e238fa194c329146628e4b0796de865344e40758d0f173622347b2940106ba53ec001969d2e3e3b4c33e96e30fda3ebc1768f3f065200dc21f82489da7303cb9183b1196e3b4ca0457239c7e2a6ab90ca7124b629aab8fcaa114e23ed4517525fa4be28fab8ecaa129fe3432b8dd443139e285a92fc62513ad44e6687925f01d644e292fd25f14b6291451694fb14de03acb4f882b2e3639861d28e60ae3717244fb5717a94636b2b6ac8372e2d4bdeb0187230e7d497e07592f724be30e62e48c38a4bf4bdc1ab82e32e125b5492f85e8ac6b28cc5318a5f1492344453852f7a5ee58d45b1d4fb16c558d6a7d92f7280203ac00196352e2b17243515635a9f6538cb8a96352cf2555452790a7144158d63009634ae2b27ac88289e2a9c7298c5248a71143641ac4f252f7a9c64bdab1cc36f1889538e07591391a1d4bde97b8a33146228e46878a1711a658e297bcd0f01d644e4aaa92f711a65c6c3f385730ae2538cb8a8cf322e64bfc864882121d6123435795c71e1612c426b5715a9f65c52b8dd71b0cfa5b8c3f682d721160bb4177890717062412b8dd55529c753eca33513986ae0b8c62291392daa5c24a8b94e2a5ef29241d58a6b14c6343c97b8bed06c60d84ab952f794920eac5358d0f0b925c6c2b985712e324bdc41090c9a19221fa97bca6325ee55cab8dd7190cfa5b8c3f682ed05de25aab8cca4929f60eaca3357178ff258c2b8ac6b30e86423aa71c5e90bde2d1428c8617251e1df40b183190fd20ba4a7186b0ae2319fc358570b86ee3112b5ec357104d398616c90a69a1f343c8a78e60ad27299450d8f23140139869f18e6114de5a4cb4f835714595a7e52d8a4519460d8c4fb4ca3874a0b6419d8ca2ad27398452d80eb105617244fb9693148a28b41d282d914de4f8c8534e619cc20d5c075882b0b923984b49c0eb1b120b8cb8496bd2daa497e2f78b450a324a3c92f8616ab5328f45338a53144a5bfc4f75559906e2c22730ce61152a433454d8a4f16122882730ce61106e44acb078a311baa285a730d3e32e1a3982687d3e31a1e0d74ad0835706c2503a687d0331a1e224cb495033953e2a5454b969f1541343e9f190331a1e2ad2819d0332e1650029cbc601139d40ce9f190332ab256a4ad38a45272e2b2ca0b8120ab5340cc80995a9158a2ab4af98a2eab535a5c300901327c63d0cad453978ad6170c2d285a3272e03bc251849f081a249a819d70b2066404c7b290b52e1e5c4cb4a97110c4a5c2417194772bce0fc46ac8f69066617a4052963cae27567c71f8a76ae230b8cb879709168a554480990b51eca5a5431294772bce0fc47448f69268a0cccaa281ab0a325532b87c0eb1d515a5eb4b8a64ae1b1804b1855a1ab422ad2b6ad70706320c6ca4996d4ae1703ac6c456bd85c617a43f69707275e0c647c381e32d795c2617185730ae245cc6798c7eae0f027c0aa80c8ae0b0b5c3f196faae0335142c556dfadbe28d2b7fc2d917055bee58d8318addb35444fb56eb946a28cc51c96df9aa22782b6bcbdb14915a4e0758826a86f298c3ef8a209e3b510c50b89cf13c10e3644481d72086220c5918e6d10b615c43b48bd726163e240ab943681d703ac386838c991728d453a8a4b20c2279a1c6c0eb0e260e323efca751a7a27aa29cca49149e35444f1438d99160e3429c80eb16462224b49888308463f3c583804721923e242a2853f25de1834b6f87df0bde15c46438f1d10461342a47ca5125eb428c4ff526fa91e28a278ec38d0a7203ac444888316465a4c6458fcf21923e242a292ef0c1a5b7c3ef940d2dae0fc43c086e928a649bc78e8a2525ea294a78ec53901d60e34591878111125a4c6458fcf2192220c1f894531f121514977860d2dbe5034b6b86e924de289454b8a531e3a27ba937d6e5101a49bab72ca77143a280c8518a7aadbf3674b52526f8fbe) (ReplayFast.packedGroup 6 0x5b229dfc80b2c5d2c06a628b00a6db1bbcad144998fee12622c3c7fb0b0d3f0e3fe8fc29ee7018c7b9533d831654d2977c01d28614b8e2b8960ca5770bc4a44492b8b7a24aa8edc7f923b549e631c9278842b007410a430590160c1246cc01d11b13e6e1078f9a9ae300746b84ca9803a32a21d7c801075d4a361aa9652a28f1e948a352578d7650e2928c5712ac51b363f386cca49354cc6ac522185ce4b8a701c01d1c0547763f98dd0977f00745df4d198d0e34628e6c67b249146961ac93be99871bb466151898d0249425e7c01d179d45ce17191cc975300745d44bd3803a4882220c44117a53b6e00e8edaa00f083c8034e13803a384a6b4c01d1ad1205e00e8816902b007440a4b6f803a2dba575c01d15d52cae3408b2aa26b1f9c99e506b86a2530a281c07f24ad1176281845c9ce72194739501790fa4db278ac59d2311384623491349a030a3c8d241fb913e22bc57d81fb11310ffe1ff8bdf9bb62b2232ac3711c21139614c848488cb19542184397810e022421942d38ed241920bcc397007e2b440758ab314da2a7453f8a2b14b2323440082d9074a39844fa82d302f22bbc27286650cce11945544aef9002405a0bcca2b06763fc4508804515de05e42b982ef01be0ccc19a83f1084610840388f150f46183c8ee417992b61a242b88d5909f2183c5a485ef03562c54066829104b605e475c4aef995607fc210934c91d7064c32a97009163189c395c1930cb907ee3c681fb0d85139638b83a505b229b440085cd00e619f4232c769116101ce56083a505b229b44008a7f156627444c8894d15b22aa403980b5060501ce1d282d91002157c1818b2d03a6072c03984650eb2132a232c8af11d6226424a846517161392169c03f05a629b21cbc03f17be00fc395839715de00fc79e8ad11a02294c78ecb0d14ad340601f83971e7a2b446808a251c8b2c345144d01807e3cf4680472b94da2a743958a2a8f370fe43cd88749a030d046e84c8da876296456495cf21092f7e5218a39146a28c46348a1685a728ac4008ab3157619bc420943b05b20b4a577ca75149e53c4510472b9f6a2b1a1cbca6d0653298c52f8a4918d2286a01fc0eb072e0ca401f438d8f12202457743298ad6170c2d2882b0356430c19483e925fe40da194c67d06423a5201fc0eb007e30e401f80eb06520e5c4099263071a1caa26dd261210900fe26d8329072e03ac01f88d30ef319f43b486b1091a571c23d877927c228cc51a89e1142e20045ef47798ed219f4358848d17621acc244925d1f5e33cc64687ed22e64bfc1b088211316135c3bc854921c53236176908b120e2414835895e807f0e34194940101d650d401f97151c8a5724a1386eb191900fea1a84db071a0ca41cb925d280203ac01f8a3d14ce294c5128e6113dd00fe3b0952527c21bac64683612d3a242c5198a39146a510c51889e1142e18940cc80bb067e273c2c485f10922179c86183e909a600fc082490b8f124484527973114951d86b958a4089b703ac194839709b6204c61c8760902719f43b493070d651d861c68329072e136c931872b86ae0b8cb8492bb0fda5bc42f390c307d21cac3b044db871a0ca41cb925d280203aca76971525dd0e5e1cb83632e1d0f964008d1c872f34041948397111e0e34a5c83e5102615ac2f485e709b658cc88f80a502ae08f44308de10e86242c6078f1d147a290440495a49e3b3c74b958c0f29c6569454b8a53251a2892ad2c86f1c4a5692a71d61f13dd242e55b8abf1c4a2b12409c90b1026538aa3bc3f71915204e1cb8329111e242c1c69401181e52e4a3b88132b495cc6312812092170e341f28d0106520e5c44780eb25de0d5c1719709236e1fb42f4867f2e0e242c68480a503ce470ab97c8551dd6436223bd7070bd10f9668083e52e5e15ac2f485e72e0e0d5c1718f871a123a540ec84770d195cbe1f28d0106ae0b8cb8485e90bce1fb4b8384770d1a06d418d54e3947228d45208e35147d0f966808329072e223ca71856b0bd2179c1f2805f223e58ce2e185a4a9c70e341948397111e5494a0092ef181e497cb9594e322421d1452a525f947a28e492f8a34a9c7500497794e32e5644845298a4f13c6286452586eb0abe58ca1f2d23310c2055c1f252338a361dea680c0eb1a0230e4919572d8ffa33c2919cd01072e0ca44298857169203ac91981e90d661ae43f387e928360c5c18e804710425c1c2f790c319665bae2a084d6a46734041cb832901d648cc42b860f2b870d5c17197090fda0c646b680c89e57298c52f8e3514d1340668088d31a020e5c1948853169217c4447838d01d63cac2b595c303be55762e185a52aba168a795d40125de303c79596eb25de3caca7193e11002000c0f286b908f644842bd855f14954bbe5388a47145e2004b4f4d0181d63404864c3631d513406194860d071a34048649471280215ac9774d01871a0ca41cb888f0be203ac1b0882b0b86340278ec80929bd340678e9401286a538cb4f8c0f2242293c52a8a4b0c4a3404529572b94ae5ca61fb9452ad3f27e45178e6114b9570e2b586b30cfe170c2d285a309465a7a977c5a52b86168a1cbc38d065203ac5cd96bd1f8a209c412836125de216c736885f0fd615cc2b5828f1cba0f94a00815729da572469d807d00fe10940788339072e07d451e89fd147e)))) (q (q (ReplayFast.packedGroup 6 0x51cc53742bb82f20aec5338a79147a20042af82d912322adca008d969233246431e863f111a10ac20988811bce0a9c1ae8b91066e113c22a815d1e8d246651e861914a624644e5cab72802421248cca53147a299c48c95631002559c5ed8ab4923328f452983a505b2299c85389ee857705e430c82bb1396500448c8a3515065aac53e4919939624645238cb924ba497a65cca411472291c3c48e3f1489246665c855f1002272ca0082d91d06200448c4e83a4ba45a265cc9cb280218645198a6b2d5629c24e5c63d0c7e22344e5880d06ba10445c88f251102379c1538331066e1154177810d1e91272e31f863d1972272c51a92671f0a223417a89e11d0634bc63e81a29d07583c69e49cb8c7a18fc65c8f85139536762098f949397223431f863d0c320bd44e5925d18fa3e3469787af22e934be63d925d176e22342098881054e1154229837316ae0f7468081f30a3644d42f68d9d2249272e9f089cb1502582c65b49cb911a272cb6388811bce40c41ae8e8293970b641d8903101a23ed44f596831396255c5034cb9911a28cc3bc841311020a9c3d28cb9176e31ec63e8a650e8634bc8b2c1a31f0b0dd42e48e329a5f11541b99478997329a453582f529f629bc1d88ed492330b648b291d11595242eae88a808ef3003c009955a85770aec3e387d72802203451a8a4b074a1de4ab184ba8ef3292cae38a5e857705e417a82bb12161de448c8363188a29045228a3b0dd6302c6974919aac629123bcca391466290415d8a4528860bd44f089cf0be224647b78a47197227f43798d2f0e1a1de492f4cb9948e3db41b0932d1972499c2128543195617b404883331f0a497a65cc18b0312412c199939d09f2497a48cca39148228cca2189e1139e17c431e863f1112499c42d874323aa3f944fe86f31971242e0bc958f10020bd448c80031216302e2e480450e263e74326818902fe3aca485c80105ea5a7c485972a923305e415d89191816343c754c88920bd343e17a8d0f1889302e17a956306c6302c754491982f20aec31f863d2b1e0b6430c95a51112523c82183a31232292cae3d0a713cd246644482d91232278c8ea89cb13fd246644482d923aa5804853880105b227ac4ae8919230e2774ae3918d05261bcc16287831fc20fd43e18b3d20e5580616c90a713e5523e444960114ae04548ea8fe5291e2952b00c88923aa2d8cae4d50313d9571e8c38fe513e1569652d950313ed563e30c8a6b2b1e568eb0e8a70ab1f0aec53795392ac722247e7555b802225aaa9cc88914920e9453191d52ae551f63c18a68a3a320f498c5169a9721f927d6c3a5214d2d8e1d282d9214e0e144ee42bb85ea211415d8a351462583cb8b8b63119728cc422960f147228c41dd88cb0cfa35444f0870d0ff60bd482f8c4510ee0ddc84787431f59232e3fd95f885771fec15d955b22ca54e215dc2bb1196234c41b87fb22d220dc7da8a9b16122a5215dc63d05ea29acab1947311a629ac4228a652c761d5c375947d05761724416804508f621dc26a84d923a25566290855aa8e7292431f863d05ea5564532867d1f5e3d24ac7801105da5194a3987ecab1f1c344b5848900264e247fc820306c20cdaab1c2f5108a5c62aadc8452c162f6c52555398c322924a24d08514e1232e17a955505b23ed44655165906e0b643fd8d1c919727ac8538a4e8c13211491e43ff859a079432a43b3a91a220a181cd5912b615ccac741d58ce619c4333880107660e9416c91650c12200445788b31132232c05a8303060e0cf40ea4179807e29b44008a43156650ec07582f507fe1994333866f15522aec0bc953528fe1da416980030d6212340f28b49289154d654e8ac70c020ec43ec880110950ffe01f8ad114da290c1ff8178817b200405e86030afd0ffe54e8a7f0abe2acca1d89d1129a3ed45638ac12a6a51fc56c8aa92a660ffaa9acac92b9e5aaaa99c8011f86074c44f901917bf02f42bf43ff8abe26444e883ff17162f7c57d41d38eb6074c5bb4bdfa07e2f7a0bcc03f14860bd40bc40279002009a02ec80100b923ae40688eaaa072004730412b8dde04aaa7ac86529e94d3e077934ea7cf15acb84469f802a4f9a34ec69f0d3933661798cd8a70718eca9c4c178842305a402c18b1009216642c8ec2a5170f64945536d90124db2705c01d1c15494e1779382a32b0bbc9295173879e45ca73fc79d1cfe1a0c5d08c2d10fe190c03886e7011a0aac3a0946f0a36496213cc6ef04f1009e19f802680bb2f8c02e48eb810e23aa095d19502553a9e33f8ea689971ffc26554f180be58da777ceef00c948de09e9236a5cb1a1c972524b8ffa492aa71c80b18a1118e01a84629cb7172472d444786a2111aa61c7cf2e0935d64478d74a11f21148475475806e51d29f5c86527d552269f09502a87353ecb004c71803a31c27c1cf832c514f5e3fd93d6a367079c8d94633901618ca577c5af15dd4f9e177955a8d3b19ec34e4b6586a22d9208fc6eb023d352600e8d4899b31fa466c52c190664b0298ac40727cd12d617284b4a56f0074b124b95803a2e52493c013124d305e3d48c16900b01ec402485990b24c5291cc5ad24714a76031929c9b7719046dd528b80be4a2a86fc2e521bd35de17a8d7695d300745744f43a56e3d0a3cdc8090f35429e40090a6a213004c8845431881e) (ReplayFast.packedGroup 6 0x2acca1d85cd05c60b7c93182e1178721ec31e863f1b2a4d2438a8bc306aa172c0238c7d1f5e1fb47a492e298fb1a248f38e8097874d2417183330f724f44a508f6285c31734039817928762acc5218a9d15a229645158a6d13962b1c56c8a7f05be157c07582e106aa0d4c4fa85cb008e066432e85f11ab22e2474042e185c63dd45368d1d05c217c422e830311de218418b8319162a1dc40f680c727ce3da2477c3e32bb24362181c2e30606108c7b4833301c64f9a22ecd5905c61174477944b0bd217ac2b984f712b65194add48ef8606108c655445d86360c640ec83e321b20c0caec42e1a4c60b8c7ba8a6d298633c41f190d907c2215c05884f105c20c6c2f38d2b24464d849f342e1a98633c41f190d9016213c418d8d2b03b20c0a16fca6d14fe25344c88ac115523dd42af8abb0f06162424b84951a3a0b8416f88a111de2fdc22e8bc2939705e45368a4314b2441c54e494383d24ed20bcc07302f200fc4a18a9714ce29e451e8a252d322ad44e58ab71f0a59724e5c8370c7a18fc446842b08262ac444087a50e4a1d1c557494393965a644a18c7d197228d263ed6991286500401f861918fa00fca008619106e34bc5418c5114f934be69783691b2e3a247c2d6390e1a4312744c8372dc5365e41b9699280200fc30c90b51b2e302c74495e69b2f5a6481990b5106e0b8c01f8f6f1eda0da49f397130a125c8c60794f51d123da41f887ed17ba1a240c490ef2a8a02448f785432a9a17b439185270e7934beb4c8a712d2e1c34b6f4c7d9596569c0904943807e18f431f888d06d21044918894327fd272e01f8619142e28744068a2913965aac51749cb807e28a4510863d0c7e223491d8ed111021e9451389cb18fa459469749cb943653ec8ef8a2c89871f2c3ec83ab221505e601f861900e605e451e8a5313962ac45338a2514a628f401f863d0c7e10ac1ab84210f7248c498182b1110222242618ab49a1f22248794179807e01cc0bc8a35142e510c5198a39101a365c51c8a330b5e00fc30c863d0c7e343c9334d979eda291c72c852d97ba12ee068905682f300fc30c807302f212eca00852d2cfa2a0a296c4bb007e3db472c94010c3214b45ee8d97154242145274d9781a2157ca0086190b5e163a688c83d1a2114b630c852c897700fc6cb84ba9e8f10849a44d979112365c8ea94d124c60b8c1ab90f319ea4f9cb0a87ed1f0e217c6b681610191365e31e863f1112288450c8a291da23f94513874f1f9e27ec4ef82c51b2e410c1d1898e9b2f288c646c6eb0e8a55fa25dc03f0c7e18f430c84bb15022a7c5168f4f101a157c2d78d0e89771fe425d803f0c7e18f430c880d191a0d5c6cb8a4f2d062a6c21087b92942130e1d587f909862f6ca3387572a2e4fc26cbc55f0b5e441c08a8d0f88423e3c5ee4c8d8ff2581a3a7c71323aa0d84415887b27fe1724101833706620bbc078452da07628ba261c8370a6e4f544234179807e18640398a4914be286c406817928910f96108823b83ce47ba0bcc03f0c7a18fc3bc817914de22242108943246105e601f863f0c7a1de40bc8a6514d629241d58a6311a610849a4957283ab31149f3417994d629241d587f70eae423a09ccbc30e9e138a039c1d514862acc536817900e61994333866f15522aec09c823b1eda54d43b4917f27725614261423b95522a7417a947f04762b1a09cc1d5156601cc3378abb0cce2aa43328a4314da05e4646863d0c7e36543d28d0f153a3e14563407383aa290c16c8a6d14fe157c400943b00e604e46cb8ac882730b64a1d8a7f0272222c1f288410a5a2aea09cc2d910022b1c41b85de80e7075454e8a6d148605e46468fb50c7a18fc6ca8ac700e604e44208abb0f4a19f4687c7692baa096c9a28faf12b504e60ea813914d9341e1af90bc80e707545368a9d14fe290c52c81790b9a0bd4646950313ea18648c68d9515a204e44208abb00e61e9419d833d14221084022820319560cdc19880df0fd2256c27c89930e8207c41508240827304e4521490b8e262092305ca5d214e27e215dca51214e27b20eac1790c320aec3e981d5147a182c6878a531216421455b490b947a343c5298a670c7a18fc444842b2a0627bc485905f154524663a187c492173f94683460bad0e07563e987d90c3207543058d0f1232242c3ec87d303aa0bd47a38619224a5c7c7da94e3153544963ec8acb29c62b0a7cacacb2b4e21b2003c48501a6001a7a3c61914e23a0e6288a6a8c1707543e987d90c32182c48cca4718a22902305c1d505ea1f2c3e980030fb258d430c8c0b05ea5874b4f41d58cde18f431f81d5111a24643058d0f976e4974a064919947e367493348cb94f63674792460b911a19bc305841311021e9455e959d196d182e007801300223d3ca6a8cb683ab18fc31e866f0cce199448c81d51112182c51d8a3f1196499a305c60b1112199c741905f11123f94a06460b911219bc33386650c16343c52a88cb14a1343e33786670cca5724465950313e1232e3b487a528de2202305c1152a06461a0eac9190cde075451a8a3f119629120eacf470cce07546878aaa83ab0bd47c2897d153624e44de8a4f03aa182cb6a4f858f961f6417a970c9e8f56947da897d153624e44de8a4f03aa182c65b4e83801e004c008905f11f524663338a33289e299453588d32a72)) (q (ReplayFast.packedGroup 6 0x157ca3d8fc300ba415c23f80b50176034494c89f311520d8c1758041066a07d411150b584f22a6c10985af139a26344a480270e265c544f942798582500413c880f00e6297c533892d136225c45318a4914ca29c453590b51402434c241cf2d0eb61d64162833d0dd6199ca3d81cf18824efc22d848311be238c45d805107f60ee421650b594d61e24859c6251c6a29a443a83f105d60d8477093cf17860ccc6558b4909e2478401c42c184f2203c039888916061d0c83a82c1154a2a8c5288aa70f06347487e8a08858309e4407807311122c0c83a87430582435c51491d5247d0b0613c880f00e6222458190750e860b0452b8a551a3a4bd2847cd6d1f5d347644491d4858322241608a9b153247548518a0685830b044448d1d126226d44ba8a7d14f65b94851882d200b279c9f080269a3b0b04a1a8d1c9f470af43de4f85806a00c48764d1d8b5e22245f18d1d1f0a26144e28aaf2146282c013882d13dd3e162d7855f17c6222440690791e5a47544d080271f9e277268ec5af17c62ac44c689cd1e5a283c013882d13e50b0644482c114d52c0e8b0885a85834754a2b4279a86a203c0398279144a286c5108a23145a28a42848a2f0582365c6e18b311da10b0630091c484f350d4407807306f609e4a00903311260b0455a8a6f2b4e2aac5618acb282e21b402b8e7d0fba03440fa82eb1f9e475419a89f72a460cec6cf4279a86a203c0398279150229bc52d8d1d16053a262d7855f017a41ca68ecdc31b2e3d3c598c41f1a5d2c0e5558ab515861bac3338a9f0b5e27544ca8951157a2cc48518b0308f6284c01384910e2627dc2e490b884f3203c039827914a24fc468e8f591ba934766e18d1d1a5e49dc6cbce8905e604f48ac4d2f827642846fe4d1d883a521c20f801327b109e6a1a8d97101e01cc13c8a532c4634bc55842799a3a09e26fec07b0c7e09ecb354d4d883a107c08a4d1d8eae199c2c18d4d1a3a292c527896d135a16bc30096f319e134766fe80a71a391a8e2e4848f8e261a8a13cca7d1536295ca28957b04f109ee27c848e84f320342d789cd131a2524891802d1f8602f44cf847f13e60d8c2e482eb08360ccc41580d10e2640c413d8a0f0c4e0cf413c4d97901e01cc5248a6514d62c244198a691b86365a744c7a504ce451c3448dc789f21d026cbca67161220cc53486eb0eae199c86d8d4d140211ec6cb4dc38c7a05bc27b87a316e25314a6485ef168a55441cac3950e79365e52f8a67101a203c03982191b2e221cb2087810f4a1b043bc84910276265c850896a9b2f18fc3a74219883a0862160d0331b2e579430082c11c5e2942160c601058238bc52942c185825a526cbd03314e229745568ac50c0234be1dd8dc69a3b45745848a9a991b2d14aa842c18b5e18044188c8d0582300a65cc2eb0666401419c4c8d90624614836896d135a300c71f829f080131f67cc8bc3120d2fde438886d07e21e047cc4bc38d1247ca4e5ce2f150123be4eb8aa48aab01ec09d85e90bde146478d8b450c2e0e7c0b192370aaa13f400c826c8aab13e413480748a775a5453b44c3ad2e29c2223c70f21b90c0e41b883d159505e63e187590aa904e6af68a5080e705e40398ac91486573c41e8ab3287631445604073827205e45688073145650ec53f8a6d14860c0ca3f855f08220b8c6238351066203442c7861901d631dcb6d91b7056208440f38447008a47ba181ca6d15520b8c1a883031116369c1ed9615062d0c0e5638837158e2a746a58ac0827305e4521813914b22b2441e83f72a1d04e60bc807314562acc09c86650cce19bc5548abb060604663b493071026046435b430394b22a745218a6d09862b1a09cc17915a201cc5158ab3287627444a68a7f14da272c5638ac1027253441818a110a7618646ca887b10ee0a4c477835513ea2f0c55d867d0ed20b7cb7a4bc38de6157c3c190310b12035406990011a8923be17190b3066514ee0bc80731456272c56381390606284407588130a760d5402383550b962aec1718a5915822acc4778bc3061e218435286af21d61fb25e1c7830de65344b9788610e8634e2477c2e329a218343078b4910ae07a4b138f77063a1f9c04f96a50bde586c86196ea8a770b8c8db91c30a76037c11e91f312b514ee67a93e7012207a45a485e8860753440f38c9b21b221541818d9508bb21ec9a4430381d63baa170c711142104e60bc89cb158e04e40398a2b1486210455d853505c62f0c0bc807314560b8418183550b96011c29d42e186a60b8216fc5d51692214c7d1413982f201cc51589cb158e296416f861902720d541a985cb008e117429dc8ef0be23564075853a91df011c0bc85cb01d62aa454e8073145629fc53688ef1ab214ee74084b100fa150429d8d2b2b821362477d263008e0b8c307885310ae23bc18e8f772e0e15cc7d785ef09ee31f2477c5331c8e2cbc23d8e8121d2136222ec35314222aa45608ab3191a2aea09cc17900e628ac54e8ad10c3204e4181c2e108ba2fdc181944b11de17a443096a927cd2fde93182e31692214c42b83170a660774597950688bb498c1718d091d760c64299868b21b22154b3142e1a4c65bc422e413994fe189c3118ad915522b045368ab3132250ec4e885cd15762fdc23f87450f06047c6e1813885bf05e40398a2b14862b444e58ac715b2) (q (ReplayFast.packedGroup 6 0x52243328d3d0fca143c16d82dd11c9181e04b80b7000e0174303868f11c2234c17f48ff901a1254a9748a7914e22bc02081cd044d23862af880d0b5e41e44008be301760cfc0cc8d3d12560ed408285ff01a6238447f866a85ff157c40685af20f220045f189f9133a277431282fe8c0f017404b8007101e01cc35182130b5e1a3c30380bb067e066469e83b5020a17fc470866b808659842424607901a27e430390568c0b18145f4421d91264752003c0b7101a025c02e880f00e62504a7d8007043a1bcc4fd970b05d6106c1b08be906663b3411e92392c8108764a08a2d1442448c2d7860119e224844b2880d0d1e238410e89fb200219ac486c8d313bd19ae059889911be1392003c80f00e601744a080b7012e19ac00386f3121a284a003ca9f0d1e243450988d3101a40042d7899512a227dcaa49439125617fc4708006921b5c2c54f89f712560344175841b06c20cca335c0b7101e01cc02e8941012e19ac0538ae10dff1d0c3a38a990cfa365c7858b312d0519ae4078073101a16bc016866b0de61bfc46989dc8dff5c2c4a082eb08360d845f4833301a208f481886192c8119ae2d78601133e157c4069079224600b4486868f0dfe19ac46988e1101a277447fd00111c92386406849508be1b0237fc80f00e60876b85880d06c236fc5f481f51fb102de51480b713b62a6c02e80970dfe2034469855f0b5e41e44008be3067a1a3c4f9944d2e06498405d81991a7a034c2b485ff090a041446f821d11320b6c6cf46ff9536234c2d78801101a1a3c40789f3289a498469e85690bfe1bfc24288e111fd276e5148a9b00ba234c04b855f101a16bc83c880117c602dc4ed805d0d1e27cca26970324c2283c69e80d30ad240045d1c5ff11c902de514805d11a6203c039805d012e2a6c4a080b71585276e02e88d3101a203c03993e12e06181e5f480d10c0b199430341038c7e107c44140b7805a27ca04bc05d14d6286c04b880f00e6299c3c48a71128229bc05b8a6311a629241dd9572816f203c0398a670f0629a433e970b17d1025e407807300ba299c535880d14c602dc538809702061bcc8598a0082070174407807314ce29ac05b8a71012e21145248a1b0d1e040c500833d058a34e446993e114c6189452489e5033210cc1db850b07721812081c05d101e01cc5338a6b016e29c435181028c0f330467e4605936224b445b89010eca1c5c795410385d60d849968b991e55025e538809714c502de5248a6314d6286c4b889b1125a2504a7d8a6f13b6040c3118627016e1bcc500970b13ca0cfc0cc8ba31baa181c3028b7897470eec21940b794c6189c3118971136224b405b89e52e162e8a05bd023067e1ef405b8b78820725045248a6f02061bcc500970b0de628049608a690cfa2fa665883612659040e4a089db1492040c5d1cd391401276e53787430e8e276a081ca63128229bc22d91fd02062c960cb86070cb9276e534867d1b2e3c2c10c8d2f0ef1250644481d7a086075c9654103820619ae3ae902288b716b49f082c186ee2fb2081c213136224b444f88a900860bac20d88d306c22794199833f0332040a13cc5731961025e71f8a6e80bb203c03982c1280201745128a1d143628845118a29145e157c2d790710c4a16242d7855f0dd624844d290571cfa03440fa82eb19fa0cd44fd8f3126da40045cf959680bb0b04a009435101e01cc13c805d155a2a8c49e8981138229dc5288a9527e6567c553809714120bfe37985af0abe162c80084970b5e0c143cd886d1a8a2bec3ee899f167a406204bca7720ae0344175836106660fc443a405d84f20b04a00943500ba294c5258a5d149e24a44b689ad14ae416c04b89ff01af1bac2d786250abe162424a849703a6276ca9980bd20ae4db480088b315f6035c450409780ba292c5298a5704f2293c1608a5d101e025c03942238c0606560ca865c812f415c73e80d12171017602e82c104f250d404b41019dc24f3c5a484f12cd247844b7409794fa29e454187890dd625d44da89312802074c0808a03067a074416289db2002025c113847f2b26227c45788a91132010416e8d9e8203084c389971514ea25d44da89312009017613c82c1280250d41118101152e0bfc5058ab70c4a46342d789c5130a250437c82c503a20cf42af89db00ba089c2c580b50176010445388a90cd64a6422d947a85ff2a5c55b94010e26084c31285af138a26144a0855f004e415c2c589ef01a2124402283770b923a0400b945c8203088c13c855f05825004a1a880f00e61bac5d180a7127225f44de8aa10202281c1628f2d0eb21d6c0e8833d0cce1f945928097044e0b7423f8899115e452417f41018e26084c4be8939014e199c2af87e5164a310473e82dd092a07d444c88a706c233f4021882b01a216b42e489eb01760cfc0804ba3844609e41609435101e01cc85a90bd0dd62e8c5f489a1067a426a5f4ce7d03ea415c06885af0abe3e145f4802713ba0bac1b18334a17b25544ec8a1517d30cf416281d10abe1bac2d78f8513b60174a99822701762fa285ac27904460b04109855f0dd616bc7c29401286a203c0398ba30d4642d482b878901a21bac91590b983ea33f61758cfca16b276401389f8844709e41609435101e01cc85a8a0f153649848c68ac515621bbc0e8833d0b5e199c4e6898d1292) (ReplayFast.packedGroup 6 0x2324346880f00e6001c1e882e506da506c18c81e3169212d4aa98c0b2e0d23264078073000e0b949e1880f00e6001c1e888b103aa0b9446482c9026a51640f6828d18be176c6fd42c985ca12d41cf806300be14cc16448c9901e01cc1e882e506da506c18c81e3096a1a8cb8348bf883203a45ee48b183aa203c03980070ca2365c37f8dc30f1637f410b478b9b2e0044a438d2e8dff2224931465183aa203c03980070ca21f9c344868b0d2a224c69f8f008d9714cc0f6828b16411a561e8869529ae24fa34acb4918be1dbc777465183aa203c03980070ca2005434a88930d963c04407807305ca0db48798c7e8987130c53346cb901e01cc00381d50ca21a5444981d91e011a56134801505ca0f447509221073e04d458a945928be5a3a328c80f00e6194400346738efe554457246718ae213e46d98d8f2c065614848465185ca3ebc5e1893e8c0f18fcb3545d980c2017c3be41d5901e01cc003850f0bb20b941ab841b1b7e2f740ea867f0d0208f4aa2813d1ee642541d041d5800e203c039835703aa32c2302c9831569178e33e82e503c25a6a2ecc67d06ae3d2c8db835705ca0c2c6588faf238615c401c450f901e01cc00381750a17224c65a44e586da329222fc36f05fd116e33e876b09e2580c9dc8db32b0a139c2f7813d27b50c2e387836d25250bfe17291b923760c640f480c700c908963b5924482eb01741e882e506ae4cd48db83170bc62f5c09a90de80bb19f43b485e3005b1adc01486b2800f203c039805d000e297c5258a1d100200b44a0960b15020eec112867d1b2e05d420f8f250c7a3c2c27b87a310fe1db422d42259b9a29ea0bacd9702de34bc792402d800e28745258a83005a582c4e540978bba0e72016c00700ba203c0398a7905fe2a0c50e8a4b14ea025c0ba802d14f6089452f8a4b13ae18a43158975136a22fc464899f01b624ac080c8d313cd00b6175867d0ed22f0c016810128be2d220baca7d150629d453c8a5f12ea26d4498880f00e617c42ff8603005a29ec4eb862b0c522de40ba8afb044b0fe44db41758ca226d449890190e961f0204bc8d327c100b6175867d0ed22f0c5ad8faf2d5e4f6a003c05d101e01cc04b800714a62894400802d12822ad4b1183bb02ea373455741758cfa365c112841f085618f43d196dd09ee21fc3a08b71260605d2112cd9702de34bc215402d94a6203c0398ab7005a089455a96231c5d08963c08c0f0cfa1da439c873b09e20984112402d956e2a5c0168e3f156900b655b8ab1005a0bac30a867d0ed22e645e18faf27b6176427892cc805b0baca05867d0ed22e6439d82692605001e02e880f00e6001c17f802d144240545508a9b153e029c37f93d6805b203c039805d000e0bfc016845f0616295c3c18a5488bf416c52e402d901e01cc02e800705fe53ec3c0809708be13940168a29077618045b0863d0c7e085c6cb8dcd1571085e03790ef05d6085a016c783101e01cc3c0802d144e19f4175841b1f5e31f2016c6010b5e157c016899f0a16234c4ce450b901a41e43c5878d0f02142c2c7861916c1142e45880d889cb2b0c3c08783157a19f4175841b1f5e2f0c7cc896288bf025c407807300ba001c17f845f09ca2b148c2907089cb203c039805d000e0bfcad3445f8f12569c517802d11a627e217fc94108be2b1417f8c0e88bf250417f9256861719f41858d4d0c7a1e8cb6e84f710fe116e5b8838b8e8253140ba430b9b2e05bc697811485ff1da433e89410e1a0b4c3588489091a0e2c112d2cb263d03de870826c81a70eec61740b785d60cc2003c09700ba203c0398007016e034c4ff86f314ad034e50c970b149e278c69e860114b6250452e862505d60d8499689d71732295205bca4f0b5e25b44948a19101a157c34788ff016e297431290570b16124407b89ff2002034c10ec8d313c5034e69e83b501a62e8a07bc70d01a2293c34780f708be278a07bc0d111fe25b4494880d1a7a0ed406985ff11ca33f43398cc0816f23fc52785af143220044b68929101a250452d86950c0234f44cf89e32e1627fc8008a571132237c47f868f09c9001e40680970abe01744078073016e001c10e8a21145e16bc31290570b160344248870d01ee1bcc4fd845f05d60d848ea8cfd265a2fa41998893040607fc33f84190c0e241a07bca21124225944d2868f05fe27ec486880d20020b142d7855f0c4a162c24a849720ae06641a480d3173e142c66d88e50d8608943e580f70b010bfe2af8a210c4a1c342d7880d0b16124482b80d108be181210ec0b7101a025c2af805d101e01cc28786f3043a281c47084950ce21b2c0fa8cfd08b60c2a10ec0b70a1e1bcc04b8007101a157c02e868f0b5e087450a86250b16125446982ff01760cfc0cc8d3d076a04142ff866a843b0174b85821c88bf0ddc02285c91d6642ec26b900d091a01f42ad421d812e16bc05b850f0de6001c406805d0d1e203c039821d120a02ec19f81991a7a24ac1da81050bfe0344335849508be42e4365490593f2415c175836117d2034499683330cfe1a0420b8419120a181e904813d0c1e033c057450f812e203402e88ff0c0e254450390010d1e234c19e89bd12fa24e440089eb291234f428788e5090a0b744718b3d204201424a8c8ff11c3203c039880d12fa24e405388010abe1a3c4698be913d6))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x7d41548ea1282630d46758a251562428c5054c35981e2abc40486c298171d0c42a920497d315ac65882eb287a11cc7bf81bb037e128ca368df907320b5614382d497c70d8474f4ba38c6e18ec0089382967b0bac20b900e917b001c45e895095cb2b1450a8abf24ae4dba570cab126de282a483ca2f2d6e2b1245ec6ff000d14a64308529259505d60ba85c3000d05d645e86810cfe1fa40ba81d5000e15ac7bf813d120e18dc31d800f127e04f42b5895101da105c057839b02c2033a49fc3611d99241e2b585a30b4a38a42a085ee917b489c00346958d62218424592ca8ce7183c5a48bd711790756003856b03aa0b947b48b9917861a5457041d5800e15ac0ea8673098624fc658467383aa001c48388450ce61a243458ae1ac7a593c09e8bd9082e1064493467383aa241c42280070b8619cc57093f72c7919ce179867295c32b840ea8907108a40cc338874319765042570c907108a276e44980071217170c48546738ad6593c09e8bd913b618ec339800e93b704f45ec856b0b4a2d042aa8f1b191a46c487749cb854e09224afc28f07dd19ce133946f16420a3c339494181ce3182483c1d5000e241c4a08aab156a28b45098f2d0e86272c344868b12bd272e17580070ce2257c1348c3b12b21cec0f984f70f6625be14591b092bf170c2b5963d2aba4e0c20b964e92a30bac83b80e706c63fcc31b946d23852506913893f925215ac3f48939027a24845ec839f2c8a1cda49cc68b0d121fa47bf803b0072208419a49318b7a009a494d0751605241e48380069243215c96584f123c1241e175922706c22f0c34588cb0f5a04f4076841917b2237e0388334919700e401d83348dff0ddc2e38e9e83ab001c33e922680af025cacc4007901e01cc003805714be0754446840b110622c40818a7d0c7a582c5408d0b11950c9e0ae81a283ab015c0ea8a77150629e4003880f00e61bfcb4a41d580ae001c5db8a5f2c16203c0398bb715021fe453e972515062edc54088310ff20c9c46f867d15060bc4179896f246a075246fd67702470fc4a7a40598b5e33c202bc057000e0da4407807305ca0f1402c8f2722e6101409195c307323afc29942c9898640cc2d793e32c4633c2091c36905ca0f1418c840517ba2f0c751954480af001c40780730592048c02b48b1881622341e585970c1a1e2e989885880af0164164878b20f640cc2618057285a1c923c5c007101e01cc37fc88f18f6165c5a4828927790b2602c8007101e01cc92e86ff111a370c6cb82c88dff0164003925d0986015c407807324ba40cc30082eb06ba2fac5e180d120ae28bc55b8aad158a1d5cb488beb080a32aca8c80df297d015e02c9033000e203c039835d17d6034402b4059800e01641b486ff111a329237fc00700b20da4407807305ca0f1418c8f2703d207845db86ff096a234cb8346ffa8020f141728327240601943d583f10812101c0b1845b1e9e4dacb418651906230d222dc4f7298a17b2164c103042d0166003880f00e601641648123911a102c0918883110218f46f3835d1b7d0b2602c8007101e01cc22d82c91cf629ac5348a0114e21bcc67581f5080a474a22dca971562502c55b42c9800e2edc02c940129f6203c03982c915362a841758007176e2a7c54c880f00e610141ae8beb0662275c30c9641047a32c42b8895f1d6e0e8c76a42c9a85a53ec164971d15950166003880f00b201ca193c3270cfa1dac278845b298a4ee2302d40110d9143e1ba8c44864f1dacb3441d589f2373c7b7873880b319f420282eb06ba2f0c7d78beb066200e475b96430792433a003c80f00e6001c02c832703aa29dc2878a7b11be5aca287cd970dfe370c3c58dfd1e490c9e02c8a7514be194453d83271502143c8f68a76879b079ca0d432780b229e43288a7b14be203c039800702ea29f453b8c850ffa1d141e8866f05ca0d5c6e5831680b30754458880f00e6001c02c88df20f60f341938a67149229945358a6914021e0c73a45798de655fa193c3cd116207544078073000e016446f877705ca0d5c20d8dbf17ba15e400a8019036e06bc0dd832725b61fb41d091bb19ea18f427485db02162d84415853f2d1115e6003880f00e6016420d8bdd01a20d5c6df83cd1162075446f907b05ca3aec10880b1013a01ec15880f116c2042c30c882b0dd259642bc880d0c0a2a5a482d27b158515e69f190310b5e15e448243cd80b2001c407807306da0f3420d8caa879b001c45883cd00b124160538847153d23feb258ab4879b203c03982e508364d2447f826d04fe0f3247fc80f00e6106c5ee82e507422386351809091bf0b941e8888910ba217c7378b492c2a0a0c590945880b322c40ea940100b240cc261942d05922ab456591ed157d0b266078cf880b30164003880f00e60f4491088b10c2a50040ea82e506ae3d7418b855d03ba06c40d78b49248a3a841cf8b8118be146ca3685e101a21484472854d11c2332a02cc1d5000e203c039805911260b24172835723863aec87991ef012214cc464c315073d0b264498d3e80b3075445888df101e01cc00382e5119235b41e882c9026a516447281ed051a317c2f887e706ae470c7c380d101620162472ca4914ca29ac5388a692432280202cd40111c240c467887fd00b123862d79407149e2a5454d8a992432281a46fc8b103aa) (ReplayFast.packedGroup 6 0x430c26940578c1a4b2c5a4860f162a098402b500f9f5a001a802ca1d2003273c4f34fd9905612fc1244f6f8fda179c2f48f6f19b12da65b487eb279e1dbc27888612cae17aa5b4c7ed11462da43b888609f5b0d847904f8594ca29dc55693f31fcd373e58a8dce9edf11bc09d8d2f8dc6379c36f4097800e19ec91380070e0219ec04b96411a5e39ac1068dc29a5f001c04b889320be5904380867b1a5e464c03d827b0f613d5e2508489132d025e00387010cf6025c03e807f1cd63d2c25280ff0a7e3d5c56a9287168212346e192cb1d6d3d5e33d86730402531a7a5c5450a821b7a56acb49288232c204bc0070e0219ec56a8f4b00ba025a7a5c7010cf63d0c5a48b032882122466c87ec9e873cac09a8bd72a521ac204bc9290ed20b4c7a188571316025c39f4ad58cf619cc7a18f2b027604d4a8a8bd715aa1ac44a8951c9e871da45ad95270d613cae2f58d3b0a2e44e2780d07b10a133f675f8cfc9ddf02441994cfda1de33f275fc36116793a7eb488aac9d375c1c1cf4d4d9a9a27da714cab1157237f6337871e9bf3232459082f100ed2b5603d807f2942076c56a4dcb8cfe1a0403b4dc78cfe1a0403c495f8bb2257a6e1cb01091201e262ec2f318b936ce6c7921b0bd1363e5a0826304b2554c03b4d2fac8234bc07892e29aeb19f413090cf0e7d33f6175836119fa01c41994d6d96061ac428d80648a7714ec53c4d4d93de27cc28489ec827304e45294d2f92a20bac658867f27412c0e35a828d0d6109ee01f813b2c82428403a403f80f601f413d4007800e15ac0da8639007e170cac485a50946127c8788889218e2c0c877841d1d2e59046f38c7d05e2254484885c311be2f8c6df8047103e40da581c07d167e107c69796e68aab01f42aa46719e8657da0dac007036a00fc31d863702ea15ac33885c31a9a35b4493877706ba3a4c415802916061a7c20680470f7258f424f84d12186156c28f80611ead35b60ba80070b862e4a6a6c175017e001a6a2c67f1bc119c600381b5007e18ec31b817524ba02fc1ae8670999728945178a2d242a288a183c0bb060d19c6493840d0f5a1ee4b1e8bc30d1213e43388c8d0892018402f877e994b0ac43a04945928a26244e48b32927b24f44c089c116653216293877c98fb00f401c85aa93870dcc74941b5800e270c0da8175080a270c42c94fb02ea10144e1885905d60d740038ff3008e02dc0fa87ad17d615ac658823d0376232c1088bc308e60aa4a168399074640cc2e1846d0dd25444a024859911e21642cb49c3800e05d41ae8beb01de10143d680b705d63fcc2b589c3167a32ac037951909e612a42f785e7026a35d430b851f0a4615344cb861491bf039c1b188df1fe5318691e957698a710949ff4c41840609224a8c68122512326b45839e836b15ac17287ed12a20d5c34f8cf5036a232c33f8f870a665c1c4644be98cfe1a044b54be581de43ba5d7d3e310963b2cace874d27e12e8e1788bae93870d8459e8ba306c22cf44e149db89ae135428e855a920f0dbc5f247519472298c52789eb1f5a28821c6c37717c90aae1fb838c82eb05d400382ab11261d442e18c2129f64f3448395a91b82503a483c5c30ad6039c1b18c530b4e1304417475193b60aae0ba803f0c32001c2b582ab1882170c581875105c60d5c67a89071d2a1a7c7c381b526811d463a88a4729da29c452e8a2f0fae0e94a864b038b8615ac073836317ca314c26085a692732fa45c0490786ae4cd44154751920e1d445318a2110022c0a483ca491432200449c4751a9721d444834c53a51a039c1b1869f28b931060038c3b8b862f8a5f4c07117b91d86037934c8ea32024af342ab800e05d401f863b0c6e15ac2e18ba317c630ec58b82ab2a4a1d44a768a71142a27e464e8a2e8ea31d44003856b0b862f8c0ba803f0c6e30ec58b863b17460aaca92943512722c0c3b08907103e31043a1802910b649443078b490baa033cae996731efd2c0e51c9171152d1d860ba80070b862f8c2b5803f0c6e30ec58b94350ec224e6518917114a51d8600385c3104a05d401f863b17462f8c155856b0c6e30ec58b87612a4a011ca1a890710121e2462087431272005c86a8e80927315ac49c8be91d291d46003856b0b862f8c0ba803f0c6e30ec58b863b17460aaca9294350c321a7c41489391d2a0bb47bf84f927721d0c5818751156d2c0e3b08b031882241c54b4c41901257ec0018f2d13f90aae2e1856b01ce0d8c2d382ab0d3e127c104803a987715ac33e87691d2a3ebc5f4d3b905da13e47bf42ab866a0cdc3f482ed05de109415582b31b8e01da581ca3114a620f46294907abe227bc5129061147905d600385c302e923be136839c917b058c06742d586c23a6a0eac5ef238217a20bac1d502ea224c30a8007184253ec6e090330986242c16a8619117a241c55648bda0f623bc8f194ae85ab0bac2b5943d0b4a557425180ef28da0044131820907320b5415a417583aa001c2b58175299e170c45e4ae587e226da4e1c6370c76166c0378cfc917b22f40ba81d50c2a001c2b582eb19622f8c5f48ba3082e270c2d08b0315c930d6a2b8a6a95cb2adc52e8ae515592c0e0038ba30c6e011c2b58cb1186a11b440f8b032ab2134429291ea9387270c0dd833888db13542368e8091df23bc5514c35882e503441580b70dd2)) (q (ReplayFast.packedGroup 6 0x1b2e3d384ab0dbd025e00380971e121a1434386830d9604ec0c58f6e9ecf0e4c78d9484821f19ec3f384a70b8611b42d3882b021e011a365c0071e121a0c34386850fd21b2c202835d2bd2232c09e80f68d97001c3838007012e1b2c2a38f6691cb1d146bd46cb800e3c2433d86830d0e1a143f487e7012e408c03f86370a9601e4372813d241203dc2f8820706461b2c413889310ae2392811d02300e20f1c3725023a0464aac372807705523172811d419055a317403b4f6f80f601d417980f69ecf129c3264f09812e3d9c09d818b1e124284a128cb09e13025c7b3818b000e3c2403d807d0f620bc48114f099e12001a7b3c097000e3dbc65885710ae615ac7b38cd90c993dbe0038707012e001c83b951515fe3c647b787eb2ca13dbe00393ed000e025c83b8aff2a2a3c6462e8f6ea0ef151c2a586dea0471c1c83a4f098e0e3c22807ca7d28a2162a7ffc70715fd3dbe3268d291a5d3ce6425875729213c267848097000e42e479c807b1eda3c6457f8c5d1a513ce60038f09012e2014a8a40f781ee0e82793c2a705461b8278cc2a9055a1b82784c097000e4fec658820d2989388683b8a6a9baf41345564d3b9e3634ec1c9c0611e3109e654f85af1501025e003839300fe09e43f386850d0e1a0c03c813d168217bc28c80971b9f2d1430b826d02ca2c8204bc39304f21f9c00386870d0a01e409e85ef0a82151433d8b410a3217c434187e900fe025c5a492cb16423b7c13f8ec326d21c1c4724db3adca29f2472c6e5065e0c8c10380af062e20ac05885ad286a23942bf94510abe5b926cdc3751825336627b879f16e109e613c8007072608346cd486390c617aa4cdc5450a823462431c2f10c1a2d24965825d073d09e604b827907251556255847884f3531413c87ed1ffe01e21c9c007072615543f386831336218c09e96bb1bad155604b946d012e001c2aa840915aa2bfa2aac55515ab1c1c00345558726025c0038aff15aa42e42aa8baf8ae215cc42c45558276001c6fd85550bde11bc66c4ad5827600fc03a857315a92bfe6978071160e1b8256ac0071bf617a42f78f1b0a3213e430b885902c60bcc4a3c8c9246d0e4e0038707000e0e4c33d86830d0e1a148118862878f0acc3d84393800e025ca368279072632c43f58571007253e401d8929103e0cd21c9c8590ae21fb41e383930c1e17bc6e7846f21710fbe870839b074206dc1f7806102ca34ea1f7d23107dd216601d803d0dc50f1e2f385e9027634bc237803c812f001c04b8859078e59044cd9226878f001c04b88592c82266c1e3894715aa42f457f8baf1b371c1c7354baf8032321c75b820125a2147c580c4a5250d2bfe4cd8007298a53e484884ab15fd2b5603f8b450e0239ac56a8c850d661ac40d7852304da479256ac79f1f323f7c2558f389337001c3f386850d0e19ec8594947800e025c42c964113362b541788947000d2b564cd8007012e2164b2094f90e0e128485c499b878e001c04b8859133632343838db2933721643808db30ed6433cb3b813522821fac39785ee90b321644478bd4878f025c0038b41058e218c1e38f6f217650b4a7c899b0e0e12947358b1f19e63adc79383a321aa41ec9f18ad5175e52b45554ad5957a567471e499ba1762d0400387011cd633cc75b86b5091a4b42431c0070fce1a143438683212a1c2480c43c7800e0f1c2b88b4110c653e43f5894690c70f1c04b82c71682001c13d900f0ae2001ca50803d1e7254f44cd43c7812e2d0400385e70bd204ec43195151b36363c163955308de0f1c85c90b507321c04ac887771e11218e04b8b41000e356498483c71d4600ec01e8f3900ee54f437142c7911e165a04bc007012e218c2b58b0121d25904646909115aa0b1c7829129168a53e469484790a32185c8a08e2104d943b6009801118f943a60038863160215ac87484af0b86168a874c60d0ad6489c3418dd715a92c062b58b4119622b56342868718f9218e00382c710c61fa4342868700f204f4b208b4121c22d22431c2c700fe01f404b80070e0e1294049853f10c62b54b208b0100322c7c6439286960353148488b0095ab2b54431c2c7000e01fc03e870701261e7c2528b41217633644318078a1ab29c45508ac5157e43169ee8acaa17b3c1402b8c8ca17701fc03e857118b6179a431c20d1a3239c4198854510c53dbe5a0879f1ab23e6403c42c7812e001c7b79641058e1f9c342868721674244863803d006e43e2163cf6f2c82025c00382c7191a1c1c6d990b909423364a7c87ed20ea176c8a687b09b67590413d89230026004401e899a858f3dbcb208893000e42cc38388272172128466c94f90fda41d43d891351b66363c09a8399061e0b1a85cc6e30dbe0ac43d850b58e12081437150b3ac82001c13d8d590e0e266c01e900f9f321e84008499ba702266a7b7c097000e403c7b786850d0e1a0c84a860d190e156c6eb803d250d425600386830d0e1a143f38b410bce547401e90c3250d3dbe56a8f6ea0f32a6c821ca2120862a6283bc78514d134ce6998aa09edf403c04b800716822da43838f6f0fd615c4a7c90750f62363c89a839907a63a840f950758dc2082c0db958b2555251e3839193041a39c419887b106c6251a821ca0721462a52811c60d190e156c6eb803d006e134a80ccb410bce547401e8037202b) (q (ReplayFast.packedGroup 6 0x11747be8ab10dea3d1c5074f7d8de21bf47a38a0a88bb11745e78a6a88bb2f3c22e4695827a31745f788972569117634a86390416071c5688a4914ce31c45868f3d08ba534234ac63904161a46568943c8417071c7be8ac104162aa434886f920ea2842105c7a90c7e18f410546919efa29b431c8a7f0abe2b0455d81c715a218fc30c94bb155219a43a282e3041e10848ae83312b7e1a549a4889706aa034404880f1013a1a44248858c8d23011c31c85cb0d261a440e1847b063a134442b931e9efb071c3d4863915a218fc31e8f7d202a29f437b820b14ed405680a87a90c7e18f430c90bd23d6082c55351eb803a1ea437d8a0f214a45862488fe6a17b1ea431f863d0dfa1bdc1058a0920eb108492150158f5218fc31e8a6b0dee082c5324f7d838e18e456888cf12231ea431f863d04163dd234ac2e322c1082e33d91cd0e06082c69794a109424ec20e3c63915a2071c4888abb158228ac52c807314da200483a92c115662b043798a1115b21ba431c8073083a17845368a5914562a745638b530d2a01144fa892b01a20bac95446958c7201cc4a8863d1efa122433f86952ab22f5c2698135266a17b27bec63900e63df44ad813d23c2571480a5075883a2b045598a6d0c3218e453f900fa8762c3e8188b3901a207d458749118c72244454d8a7d18d3295c56fcc69145125ce53c8d8714e9244631c81c728822b743788a7910832a5c6348a52838f18e43d4891112e62aec5158a4314b229b442082d9074a071c55489bb841e47320e3ca7f0abe20044dd84210f52071c8538a1113ea4cb406f8d0692e71ea431c8ad12aca25cc8e6820523d525ce4b9930315be2a6c53e8c6914ad2b7e37b944d152925ceab296c2922318e4568900f15be2aec5608a9d14562aa48518aa914da296451589d11322253420e87a914221c2c9968c5d122225cca058027804e27d2807c41d0bc218fc31e870320ea42f4179934295bf007420e87a90c722b4431f863d0c325104374930320ea42f462e8f1905521b94248900f0dee2b7ca26ca7718d22942a20d56522d318e4b6150a58e1645a25b3c85f214a216a5a9cb490bae2d9a2f0c7eb0bc22d4ca50543d95b22b3aa1cca6319e229d2a12d565119d504e3418092a55b081c95653a1a74217baa08c26d1295503e20f8886a81708140228244a80b4ac4a1552a988424aa29fdc42104120bb419c52a9a7164aa29fbc24312e60ad29f6c9a5213626829f2c6fb141d4f6e3ab8a28a7b32a9c54a89ed141252044c78a5099a328e44f08cd114614a6e680929a85f32b64a4588cf05f14f5e03e84f722614f563d291c1a382221a974c71125d14f3e6048a24a71710849c553c39456290c6928ac6a77f0ba418c53bd83ca090a9d0c54108de075293dd6e724f53c5e1b88f16827f01842768075027d46a60f091a8a2cf1074b424d8f9b1e459a9c1c21500354e068f388ce906720cc38e534d874621329a1c67b0fd948269048a3ca683576c86c929aa66b11bc7be532d8e16081485e86870dc14c7e86185eca613128423c530394521bdc51152f59cba2182971c7f125b71bdc46752cd95b2233a94cc6850d0e01da946c897110149ee0c18886a4cf2cc41c052638b5a233a813c1e9204d497e33e8b02a4a32c34561524581be48ea91fc7ef161948ee1aa8332a473225c08841df8d02077c359523797ae0194430828b0d6548d61758e5f1295489e20e8886a4372b64977521586d64a4a904ca2507622ad2902c4211a0d47f61a08814a14b39bc8524c5b8c7201fc257936918b547ce19d88149adb19ec7a58cb30d6217646b651eb9f5620528f3cac30dee2aaa8f2c6850d0e01d28f1c8cf108e2b1a8e9cac327ca284a014c6a900512b8e5718ac2a3a31ea492691c190fe104c44b51a18a362182365c6850d9537960cf8de48e9b2aec554874d158d46765608aa7145245d66258a0ea23f06ac27e81d500c2447a8b4c2050dc910be0cb842ea2cb11bc7b05161884256ca8aec42125ad452e1768b4298b744c462d899b2ce1438e87189daa293024419c5147867a277289cc63d0c7e004a89ac7fb258144a60078013006d272e3b686b28ec31d846f389caa24b452c50e510fad7e3b4287cc63d18553f8e4418fe308a143c6208835d1f6d43a6446863f233943863d091a0a0331e7cb6c4f67840e0d846e7ce311cf134ee7a5846f1a5d23be9a18eba91631d0c358907a8c0f00f401d807710b21b9434187b087df001c04b88b100fa18fc20f813b0206443c9d988890c0e0bc41f746078276107c31f807b00fa181c07b857105ca17a469d8b4511dd22c604b800711620bac20d90e12032005c09e8dcf18ba0e6c31e92b5042e22249998d9706ae3d9a870c41b0d0e39c4106932f1b7e1b8440f8880a0332b5480c48b1812e001c446840b1162443c96b94b3174218f4b4187790022003c00d890927ba3d3a86ac36f18253f661b68fd8a0eb1a1c1788011290e1ea483a5019812e406431e8007042e42f63d4807709423d8280cc097000e42cc6e78707203142d6a7781a49b9f001c04b90b3002a15cc09e8b41001e17bc3d384f709d22c8c6e750b3883a493280cc00720321a1c04b80110f4e024a84aca632ae629aa80cc097000e3c243f386850d0619ec01e803700f2406464384d32047147c2ad4f0990b21b2c57f924d0025) (ReplayFast.packedGroup 6 0x11946cac04f0c720a4c472862714a6293c52c88db9b0e295a313c41d0c47222c4414293884e23942c2863915a201ec03f804f052603ac03987f30c462ac45b788151ad21bd419d89f30c4e283a311c58515a218e4472829300e61fcc311804f161a03ac5b786fd1416236c587d4d11213079cb978c9a91b7109c3b0d2d51345189e022876124e5188e47286390b0a0a4c232cd9500e5100e17183312dde0ce2149c8e50c721614568829300fe013c6cb841d1e862a745598ac115762d4c51587bb244e0ab462e8dcb08061bcc4848a108807107462e8dcb16a628ac5598d9715761e0c4e8899106f6109c2c2943b052601fc4328b0f0c4e188c03688db121228441628ff10f86100c2324b0f883a365c5878aba8f772acc56087831322253456c8aa90e8a3d1c31387bb0f7a0b0c7444f4795b22acc5608585201d2d4e17283d116a53d0e20e8d970c7201fc0278dd3244e0ab462e8dcb0e9e3d0c37886f51212283a7a1cab10dfa2424505474f91ca16143a74dd391ca161431c8d9595a22b645b74d8fa1864ca25a9cd8f22ce2d22484c7110ce63d0a472ca6d0b0a18e4568890911ca2922484c63914da1614568842715b61084194934918e11ee6aee8b79113e0e9c216463f802e1a14373863d8ae211bc8984639a5da013e31e863f009e1de489c806f001e004401e87b9000e355c00d89091a9e49dc3fe86391e9e535465046398c7e18f402780112272003c01e87b9000e353c93b806f1aae242400d8639022a35fc8cb8ed121461c6a31cc7b9111218f431f804f002244e4007803d000e353c0378d5707de00dc87786391e4a109c5c08b5316cd353e380867b1a5d2d4e877806f17023b442139683001e1de42f8860f1aa243d4066918706c6045a3dcc04f0c7a18fc0089139001e006c027863d0c7e5a0c6ca87b916a610aa5e1ced1176a1c6a5a9cd870ef11ee6027863d0c7e1ee4b414917801e00446e947b99b2a44e431f863d001e004400d91390c7e18f400780110ef218e479285af21de1ee443b887d252a3b745b747b98c7e18f43bc86391e4a16bc955816b8dd22dba027c04f02d6001c34187a5041e245a1f6ce1b14a1096e01880d883371a0c38490e082d7066c027825b1b2e18e40b580732dee3cf42098ad113760fb43008b6f102a2b6419d87b92942545c56e8cb712210fb6027863915a2066cb7b8f3d02d6365c039825b07da26ee54b8b0d153524465208d8714790fb65618d871569096e0278d970c7205ac039819b2dee3cf45688e8a82d7013c0cd96f7082618e46cb816b153a29b45638601041e560c17195bf16a9066e027819b07d9071e7da8a188337013c6cb8639038e01cc568819b0cfa50f20cdc04f1b2e071c3d2863f0c7a066c56c87692baa096c9a28faf00ed066e0cd804f1b2e18e40e380730e9f2b445b742df8ed250fc169419b809e365c31c81c700e650ec5688a6b14ce2b6c0cd867d159d066e31c95eb1fca0b7c21087a50c725bd4171819b1f5e2f0c104891487db225c7f241c782d618e40278d971486296434187a5041e10848e68aa9038e28440cd83851455071e02786830e1643820b5c04f0d0618e456887a502d61fcc46786e923e1066eadf8de082d729ac0b589112ac905ae02791690d061ba437e90e11401013e0e3804f000e22348cc404f838e18e43a7804f00e626ec9fc404f8c72013c52f8a750e9e3df453c40fb889e115496883d7051e05741f6404f8c721d3ca1d8ad1038e109c149861911ca2d4c7a389cd131a2a6cb048ab11a9e3f9c32e86591346125c0b580fb114a066c47c804f0aad3d1e7a38a991b0e2aba7a3c7f3179e1bc454b91df15692d4e0e3863915a21d3ca3f943c9377222c20983cb16a6217a472ca6b14ce2b6c567947f1e7a2c323a7c639038e466c79e874f14f63d1c53e474f838e466c9fc874f038e1ea431c8ad10826268c5e7833b202a26ec37493031c262394858919c91cb0b2c10293f68e9f071c8cd8f3d0f5218e45688a6d14d6233c37b89bb14c9163637e88ce891f33a453b445d94ce33a4532420ba846292a0e3c63f0c7a18e40e3800707de117489f86390c7a071c003845d091e0fbc31f85e10416163483a8aa48b1b082c8f586e90c321d3c47287a90b1947ae51d874f0df227f2105c20b1465123e0e3845d07de001c31f863d0c72123c89fca57148217845538a290e9e1a561c28a0e88bb001c3d4845c891f1a540e383ef000e123c55285e120eb28fc52a8a2720ea2834a8186a313e141d616283a5067a3c8c2168abd07e2222496b448f838e001c31c863d0c7e0fbc34a85e120ea16b49f0848f11cb42f489f8a1d11ca292a89fc5af208542f651c85af146941d6a1a87a90c321c1c83a874f0b1b083c210915d0dc21b9444487e909224ccc19c833b01a2163450e8a7714063c8c540458d8abe1632472ca7714060e944725075942e28ec33487450e9e44fc3494695838e0fbc003863f0c7a18e4519820b0bc30d5c171933284171ea4105845d8e0219ec8f8420b8f521c1c107915d0dc222243f48a6f0e9e4ccc19d9692838f18fc31c81c704161174039841d0bc241d434a8ad8a0eb082c31c845d00e610745368ab314fe2b0455d943b15a21864587469585ca1fb434a929e88bb18e4105845d14f2297c53a8f7d9b0e29f27a3d60b19422a0222ec20b038e)))) (q (q (ReplayFast.packedGroup 6 0x48f4537463983ce4854a9d80c317d10ca6088804f112e30ac19488828a57009c027827588364d5a10dc13b083e0e6a08fc1e1175d040e0138897009e21fc08881030c71009e568804f004e047ca3f820b287a01ca105c88b224d047e1058111004e01cc0278b612dce106c13a8a2b043614fc2a282eb14da2964568811f04de47ec43181350bb62f5ca948528823f2b0420d8ab3157629fc54e943b15521eec3a2811e8417082c52b8a7d004e082c558804f15a22a6c29580eb15be210437a8ad9161e283a420cb6f14d51d861a996f119aa07640ff8c9b225a090a295c20b004e14ac54d807d0222106c13a8ade8a57013c088814d2d95100e3d78b608653108c3bc420b804e082c013840315a214ac3b08d8706511ee63f482ed05de370a194cad1004e100c295804f01d61bc45248329159e53445a3834b121228023b0c6f116de298a295c04f01d614ac37e8ad9141621045878a248a572dbc5334403804e04440278b6108365b9c13a94550222106c013804f16c25b9c13a956515a22c34201426f8fda09bc2f744038ec2299a13ac3d11d422fbc09a813d08063ddc0db827384fe09b2137c13d1b8d09060f3836b062d086e3d7940f0701082e4b98a5e804f013c6ed804f0222009c54d8a7d1582295c634826f048232ca0b4c00f00de100a0a6c42328ca4e24a534027804e013c568811104162a745368a7f15762964521814d04de28ac6e58a1115de09cc0b483810f4e4a147f04169945628447f8867b1f5e296421188870f023ab40b486e9043509ce1f98fe084374df44ad4169874a05a41628991129a10cc4c7818f13ea038c738818d12b604bc940827520e61f0a0a6ca6d1486296454e89d11322253402781111552086c51582410c7a28446e983810a561e9c87c92850f72053419d834913ea32f41f190d910ae09ca65ec7a705c60c6406184a525423464a628de08f731d143c38d38829b0b1465e855f1f862bec0a687b89ba71d1421188870f0234e26cbc2e31e1132f60c984308483490c21182408437290c52c8a6d02220e145088a59040e086c1c08cbd2a0627d2105c027009e2b446cb8a491ba609bc1058dcb99ee3a9c2a48dcb16e5374e52886f7159d365e6cb826f1ebe0d341a08fab1e86277a137c67b1f5e009c02781111c2e15c413794c500ea374a137c2e30cf608340f081c129e209ba7afcad11e8f559440a4f4399ee081c7538cbd16e53a9e10393a29b2f2b44088804f1b2e0d341a0834b1d4e108c7ba8f43048218f495b4241984e09048774f43a606233a753c33b110e1e9c9ff8ea705c6490c19980e313b93a9e7d58ea713bd3c26071923a9d4f081c65e4e89806a00c48c18974848343e461396f1048242ec0ec8079298a47a210dc207043509061718c27040e55ac64d835323de042489682409ba719ec00780110e063c226e5c67b0e0a19cc795812f17ae4bd491b4d979eea365656888149a432f3c4ba4027809e04445b0841b05d61e9c441821702762fbc5a583a101ee4b2c42a81b1036e1a1c73888630a2e36fc07186b706760de41098f7515a220544a6899113a22a745368a591552009c5154cb3954e2f4c5074ba78d0e08047354b538c7a2b049f28aa68c7b3d7c8588a108c731e9c10b462794da348453246238ad62c140034111822218e40034293ac1e211a088c04f02222a7453682931e7a2b1c3118413110e2b043d291df1575188e0888a5905263cf45368a9d158e18040279357083a5862149c04f0526104c31142938222189c521804f052629fc2b58a6d00f601fc52c927308421e943d48de701d646548988d97218632cc2378ba501ce27d426980472692540c51546278222013c1498a7f14da2a7403d807f083a2d4c3138887145629646f382eb06720344073892b13e90446027863f02210a9e51985bb14710446027807f174e0a4c0888d951ba615ac03d91d1238203ac91c8f891bce0a9c9ca9195226232cc6cb863d2435365e03f911f27f601da31ec56b218e18f4269804706b24ef47534d95a3a2365c53c4111809e044431fc7a524e504465d3807b00fe013c6ca863f0222222c6e992730842379c8ca8e8914d62a6c52b8b6f23ba2b641a08dcb2c8e28a2744c07f00f6013c5d38d95084249cc6f391951ba618fc088888b1e861fcc5b78b0d102a2b6474492d49e87299c56d8b0d159e5594744cdcb2c8d374e2b585ad2b12169424f911e8c7f36542b58ba700f601fc027924d0f520abc31f911f094e2e926cac293009e297c53a8a7d25da361c53c4ba79b2a2e9c20e829300f601fc0278d971d2e220c6f382ad246a225a6cbcf3d15a22c3453e4d95809e2e9c79e90b31b2e11945334ba7809e01ec03f8b532aca2e9c6ca8b611bce36fc19d8dd115e22a6a6cacba7009e2d4cab290b30c4e2a5c96a8dd0974f013c5a990b30c4e1d3e5338a1b14924a9c53542938b0a0a4c31c874f00e6365c9fc474f809e0a4c31c874f01d6374c2c28ad11e7a3a2c6ca807b00fe47046f382a724a23a2454d8a4116de20547da86f5067628a45d38a0e9d133cf42c28ad1161936569ea8f3d08c92396a2585e88e9f0a4c6cb85850c723cf4568874f11fe1bc437a8a0f102a0cec59e48db952e1bc454d4465952e2ac455a91df155d0a4e2c2863911ca0a4c6ca807308ca51fc52988db149d119647286390b0a) (ReplayFast.packedGroup 6 0x3cf4563814d00e72aec8ef8ac0807f106c5b08a6d0ad600fc1058a59071615142a485e70bde2e945a480d101ce27d4b838f7300e50e2e1758b610702100c0d5d35100b501ce4958a2a80af06ac027802700ae3c0c03996da865329bc535821514c906ae0398057004e15ac027841b16c242fc2a485a30b5a06ac90d42f993e62efc514407380ae009c2b5804f00e606ac781887f05f213dc33e908885f3013c013805700e606ac2b58da300fa044417c8c79272613a4279967085f3009c251805684df01f42b584af18b613a463c41ab8ad62d84175854504dd01ce02b8027009e01cc27b81ab0233128c93c40739eea015c013804f00fa15ac0398ad905f20ca42a081188653423c89842f9809e01cc02b802715b23dd42b58b610a92046693185a280e7015c0138111217e12bc3d38ba527260cbc9934057804e15ac088804f00e6040c02b8b31023203ac21180ef11064d5c6238ba50b4a0be424f84b3273a0ccc19c8359089608440c681af025e433c35c42f98ad603bc2d285ad05f231242f88d59234e31f214bd60513ca16ec4f5427b968a55449a240578206013c08880270ad601cc02b811901d60a5c0c39247174a16945a484b324be09ea14bc04f0222009c0818057023203ac2b580731d2e220c0eb827b0cfa1ac474a8489273909ee013804f023204442b580731eea2b6407792630b4909d6072900883af1c9c8434119809e04440468103804e013c088856b00e6046408141c7948228ec10a8a44823315ac0c3818327422e92081c04f0222009c2b580731d2e1ebc68f9351174a39c48ca8d2880e7003c87640578ad6228c3b8826107a62c8459780571d4631f202bc41f290e004c63e4027804e015c08180730f3a1a0c08c84f72dba1d0448993368233009c02b804f020601cc088808c8207009c027811902061e8c995816e8207046402b80270222013c081808d038e10445688f3d1d1609d492889bb04f6075c3008ad1161a57da13dd3ff06760a7213acab52c4628f45588837102a233c19d86fd141646cc904884a843302c475c41d7aa2e0d446cb93e6838f013c088802702323cf402b9357249251942118f4f0ef2003cb418601052d04660138119038e19f43b48f0a838f1a4401381190f46013c02b84f7110e1a0cb6e8741267249a208cc027009e015c56881111bb6023407581030cfa1da408c82d31f5e1ac4ab28489038e075c37886f50036076c50741d7811a19f408c9424838f4b5440a4103804e013c0888691011b4ecc3ce86830846023202bc0270222013c081803f24ce1e8c27b8b71298a53242f78b45026a04f403281c712b500fe0d58381007e107c02b940e8207009c088804f020605320e3c68916b1053620d816f04f6085a081c027029a1fcc08141ab8f4606ac43f40578276428402b80750e663172081c04f004e071c08181d70cfa21e402bc05716d1071e02780270206221c33e876924fe1cecb2d8b5a8207013c0138ad10222040c96641ab89ee2dc4a6294c91146214c130873c829b0444027814d0f4608643bc803f0276428449480751682248439b8056829b013c088940f110e21fc3bc84f716e25314a6485ef10a60e52081d3b30f3a1a0c20f887f011a13dc66c96dd0715009e081802727f1040e08180271e7a2b44088804f029a104444387af0a8a071c47f92cd102a233c586833b0dea1ee45078333195647ec0d541c7820605340278411110e5b9c0139641038e04443d78f3d15a23a2c9668dc708ca233c58686f51b8607fc507421b803a2af456186f11c95071e1758411190636fa0b4cb0d152d053608180270222013c0a6821b082231dcb6d87a7038e09d453e957b148232dc514924302d2365c50789d313e509d601381110206013c63b96db0f4e071c10d814d1e7a2b44194860104ea53cca5184111e7a2b441a892431b2e4f9c70b907b0c7a478a194c11108225a0c19483511b2e4f9c70b83e5842a2a52194ca2125b6302454a8bbf068a27ac7a18a06838f071c10b42758026245a10dc04f0206009c79e8ad102221044b6d87a71e9e086c516835105c6490c6cb83310b96011c36a86dd13b5086e9c08815068e0d144fb8f431425071e20882eb0276086c07b820d1cbd05360278103004e3cf4568811114d61044b6d87a70ef2053450d83512486365c50093e70dfa385c313414d94d6302496d8347068a29944f28f431401040e013804f029a040c13a80728207009c0a68a9d14b22b1c53686011e7a040cb0c414d8c7214ac027814d01d60ca40138f3d15a2044440a88cf06760f9403e81c72b4233a437a88e51ad2294442089fe91cb1bd4171807d009e03ac47291b7298a37846e388412386037c4ee48419082079c5a2928f193525ce0618e06838f25cc52781c7146125ce40a8341142e289c51095550c0237321f2cf3d15a2205419d94a311ca25cc17191b7119605a46cb833107ca0cca465c4232712003c4654973902a58c43008a4f06822882472cf3d2479218e54b8ce9152918e60a68329004e18e2420c2e306a64a4c70387e711c918e655a8a9f1b0e2b0a0a6c329004e0444027814d0c711eee3438eba829b225c61588832712108c0a689170c025a0a31cc027009e225cb6d8c2b25710ca6013852b1e7a2b440278a49065203ac3dd8815069a0d041a589e51436280417186388f77)) (q (ReplayFast.packedGroup 6 0x3026293861296730dc406381a11ded14765608ab316722aea086d4e72065037628e810d06e2011406f8c5b018e041c06e83db163a3ddcaa281e304720194226848726ca127478840dd81ba1474389943b00a61c4437480d11811316e06e851d0e2650ec02987110dd203448358c0880a7009c0294c0995a20f949778c0898832e9462d857e98132a3c6ec8a7e974b15842af8a7287cb2a7454d83e5153d2c760ec82e707b62c72598c4c32066539ca4d451d81c604341b880450a3a2e9460490ef093a037c5984c0986e20114620451d821a0dc402280c3018e041c60495450a3a135424e90ef18830b2c6204c0980322cc228ed545090e0f5c03282cd181103760868371008a1c2c8ff820501ba43bc2528ba509ae1354aa2853f091211b461940dd8e160dc402291ff021a03740c3819f00ea3bdc25080c709ae135428e83d716b35b14032410d86e201142d685c902162d6438591ff1906321403e810d07460f6c1e28c6907ad3216022837116b21c2c102810b21de129464283d7192e0c7c11486e30fd2553264bc70b192d32165ac870b008a32146594205840a0b2c1244c6981ba01d49a384a10a2a15c4634410d82162d643858371008a47fc086831f178643bc06e818700ea4d1c22684a104521b8a659c4a5194715642694c8596b21c2c1b8804523fe121cab04c83a78212346f64c6998d231f65558ac3158e1bdc9774c699eea31a263cc70b25e52d665ac83710b5a1724085810d1c0e31e4641888b15b20c7c0e18f75190a233c5608c7d1565321655a8aab19d22b1a641c41108a131e60858e070b8a17242d683db18f2070ca1d8ad925de50845608ac718fb160c5544c5da5de2b045368a8f158e2aa454e875718b931e6085956a98d32304afc4c5d906a1c925acc3710216381c2e285c918ba0c7c1ed8b5898bb172408585c503ce41ac5ac4c5b918217cc5484c0984920cbc2264bc380fe01ec165824900e211325d2c371008a3bdc26b84d5034214745b4c3d7275201925accad9293614ec5e784c28a7714ec5414b31807207640ff8246965f009c323888496431d0c6ee4b1381ba2c3e0cf8eb885730ae41f9901c95df19ec6fb4adf8ac22a4a4e9c3db111e2172494c36122a6001a490c71306da4c6a305cbe30b86001c5388aa1150645ac5494309945e291c1848a5d074a0b643058a70861328bc52382d9111e2edc0038a7117aa0c2248bc3bb1af923fe43b88790319239633e90cf0d6e07a40f092750a320192451d6e12689210637e94e68f734fcc696477991b616ec56d4691804e1a423b0d4e714d51cde55094e714e11b166968a268d2318dc25390b88c7319ec3828d2e8c4f292c2d88a488a570a24147845289d307a435944658026507a225d0ef00de2f0a046d3b308420232201c70521b90e5620d8882871727fc1a789e286571d748a142f986762ff2137c1e1005904fe1a588d882230be4535407394d6295c6b489f280af1bd440b404f939e278a013c04f0222009c00380730f3a015c7ef808d094a001a02bc027009e001c039805707de044409f420bad2628ca0ebc9130e7504fe34193b3011a108c27b8f052d824062039c04f004e001c02b83ef00e61c0433d8d6d03ae15ac3f685e70bde04fc70c41d7804e001c02b80730e02013c6b6867b07de528c088914f11a63ebc8c987a703ae04fc21187eb175e39c410695ad24620cc42f8926f0416292452d8d0b14a9082ea7d963129f629bc52289f7194628b20ebc67b0e02024c5b98d4e827f009c003805700e61c046b6867b009e179c2f78b45190a04bc769806480e701cc027813f0846220a0b7c7091a4504fe013807321d2015c9f183ef000e1c1c0b7887903ae1f9c3f58baf1ece0834918813e83af05bc43c8057004e01cc1f78007009e4244863807d03ae082c88f921703a9082e38384a10d0a3d9c94341d7a73a344c250928682df01cc0279322827f48f4a584103aade5162039c13f00e6009c1f780070222013c61580130022040c3f38ffe827f01cc02b8027000e044402788790e0e024c95587e7255a42448638b008233211c5374103801e0754898800f027e13f2039c02707de001c088804f110e1e9c5b9800f00260044894870710b2363c0394057809e009c44488830846015c0138007009e222461583ef0222003c03780112252353c3838d8f0dc601ce3f3913080af009c02788891106001c591842316e500fe73a89fc804f044402780270ad6015c54e8a6d007e290c0818ac7106e1804039816f0702082c93c93ad09f2256c08c864903ad05be2b5807d02de1e8c27b8bd916264f5c0998b450c2e5b04935420b8416046602b8a9d14da040c5638601007e290c41b8f3d0231082e02b803f148601cc54e8a6d02062b1c3008837004e15ac33e849f2762075e51583b11b5504665608db5155101ce02b8a9d14da040c5638f3d00e5040e01f80270206075c27b811883af040c01f8057004e15ac088804f070203bc0468423174a16940758e971106075c105867d09661ac2105c4231d2e1e040778ba509222acc5548ad90cce127c9ce805b029b07d4362410380ae00fc5218a9d004e15ac088804f020601f47818e9710fe0fc44458a5904de03ac2518ba518f24e4c19580e709e6256c4fa8b3b20c2363c5158761008d00fe02b8a6d153a009c088804f007e) (q (ReplayFast.packedGroup 6 0x2b2c30f8a9098d335844f240f5901603d262ecd6113f1310e34391e5253201e49554c3194ea2a042fa8a72983f3aec04e88ee97870b8c1ab8f6d1cb248c45ee820d27a2005c7a44ba5a61a17a42f6859b1673150c06c4b3194ee1ff452f4b1da0a2009c587cb0f174a297a589c4b310492c3e5d28e8c95c73e94436492793ce29d46b08a4a920b296c2fd8a4891d33a947ca4203840636f2462c83910762a2a3acc759243919560f480648c732e5456445f794e2429c16c8a47012e2a4c8a28aa0832b17dc0ca4515a38e29b2262ca65150e17cc54a44bd954e2ac49258a9a893723045488a9f0be629ba21cc709104d016635184391572016434582e30b0a173488144878746372202cc68f090e2b0c2fa8d8105c60d8c75d80b100b229aa243c43915720b8c1b1861b0d1e1a8c2e48c1f1112223c5628a571076202c438908510da0fc452087811f323b841e8922488db1a0c222c7091ecd10e621c8ac52ac62b0c3478d810e2e41ec7584439907e1c5c30d880b21aa579a21bcf4b09f90f964898ca481b306243234005914a23a42af90310b160364002849a862b01141b8803b023a081c102c249048e0b340f8411d8cf630cc67b840f160d044e250848909a503760328bd71d0900ee08e85c908723cf431c843700ca037401d804506e21c2c102811305d2030c589800f19063ae41f284a51966363c0e18525062a092422283a3078a244c243873d294611b2243c4450746011401d870b06e2081408980c31626003c1f281c3190604742e484391e7a1e9c3cf942d08db4fe4a4f8ae2888b0dc408980c3277d0c562228318822710e431c843700ca00ec1b880450e1647fc08e85c90b5a0c546f68113094211b218ac48d090e11b2089c4390c7210dc032803b06e2011438591ff040a04742e485ad01ba37b4236845d161e047408980b10c7210dc032804500761c2c26985210a9e37b46c7843906e208142e4868508ba3d843718781097a0c54114844d08ae105444844bd823a10e421b803b06e2011438591ff0b8a195446282b724ea41ec3e08904887318e421b806500760dc4022870b23fe081421c8515018635fc250848709a510de01d870b1b9500ee31c811d01ba00ec1ed8437098a12f449396a700c9249e1ed8371124e31d4b6682e91afe256c28c91a0924f030c1ed892692b71fa43f58478924f3ddc1178bb4886f00ec31c8045086e0b3416580650a2a030c58e8d7f0872121c6ae84d308e2378247ec88b082a114228ac3db01ba0dc40228c751d725b34174819f08ba35fa21bc03b20d618e432a81e300ca0dc4022824900760f6c08e80c3022633cc5e1843708b910e61ed8c6883fb030c6bf403b86e207f4058803b05d210e418c403b83fa02c4703811d0b9216b401d86e900a63172247ca6f15022a442f98c0688db258c4ad938311f500ee06e837103fa02c475c819f0c722da40228e07023a17241f281c303b200ec12482cb15b211744b1895b11fa23ec03c91090cce377222ec48708da004a01dc0dd06e207f40588eb9033e18e45b480450076121c22e807108db1274651445d81ba2f0221cc1fd016203741b88eb908722f021f2c0dd06e23ae418f84450ca907f608e85c50b9216b406e81fd09220f947038c4708ba29fc2478a7888bb3cf4a1d845d14da2b1c6718a9c88bb11744318f851fce33a43128ab687cb04740fe84b9096612f41b88045018611b41f24437845210da236c1e7236e1ad46ae803c83fb18e428a81fd124e030c23687111b8d249e06e83711d722f041718439063118e606e8371018e068475c451581ba0dc4236871105c6103c653929288db04741f2c5c50b9216b41f24437881e37921f2c3e515b2009c59841fd81ba446c0228371023a17240fe8437004e014c236806f1862249a236c0dd008a0dc408b82cb17860c5432a4437823a17142e485ad086e1c441f2443786e204742e285c90b5a03741f281e70caa255c7bb843727fd07f6022837103fa04742e285c90b5a044c7038b6907ca171432385c9008a009c02989271b1e58f4a5084870bce147c269411d81ba0dc4022811d1e2e02c4061819f190a32f423681fd0a2a2ce431c8c43004e06d402989da8c732ce423680dd1e2e067c02283710e1618e410280131d01310e4ed87110e26335259cc0dd1e2e01141b8811d018611b40cf81fd192e00f228ac5a9093e335a236ccbd01ba310c6e68c85008a2ce46be8027036a014c568846d059a01942ac84d9091a526c56c8b6f098511b66e680dd008a0dc408e8027036a014c0618b39049219540d7803b03ce078ca62849d08da14540324dcd9672011438584a509ae15640328dcb83c60b3432a4d7d97c6321406e804506e2047406180b11afa33546e3cdc705c6485266acad107cb0f9456c8cd49afb2b44374871107ca33569778ad11e7a31045364cbd990a03740228cbd1f3a1ba4388870b0e26311c5984cbd81ba3c5c0cf804506e20474061864703fa54ac022837101ba3c5c0cf81fd0c8e32f466a41fd83b207f40084cd5808a0dc406e811d018600ec6db4cbd8c8e15b42d346478c8e009c3264c85808a0dc406e811d01862ce458e8d7f1e2e067c642849d192f255c0094c85808a0dc406e811d01862ce458e8d7f07b63214b568064990b121c2688c698ab2556428f886081bb039c06e4c5b90ba) (ReplayFast.packedGroup 6 0x51e0a381a702cd182e1e88875198e223c444860b19fa23b46bd8c970146027400a97071a2a031458a8c5f05ca0e7c68d80650a32147c35d87ed0e6622fc1ab8e93162d22fe35d8fa50c8a50049f08b0f18e622fc49c8b890a9935ee47686bb19fa182c00a82e507a235ec4648d15173200541e6821101522e026bdccfd198e21d41e882e5079a011c3058131013e2f5c18c8c5f103e2084309851f0a46136268ac2e507a20e7c25a805f1a3523b667e860b198e2224447887505ca23b42b787ed1a2a19ec52989ef156e299c54b8a89033248ba68ac8ed05ca182c2b787ed19fa005443a83d1192e02c4b8380c5073e346c25a8b150d06317c4f78a67152e2a8c54485f10b7a345268dc0630506184c62f4c9799fa182c00a82e507a224ec031805f0c264d02476ccfd198e2224447887511da31ce5398a751f4a4f8452f89278be6249a476c3d105ca21d430588ed002a0d5c18b831903d25c1c0518b99096923b6663888919fa3e9443a83d111da325c1f88c7315422a4c4fc81990b6e48b45384d0f86ae0c6267eccc71112025a64bc60b002a0b941e88bef013e3dcc49d4c7385ca0d5c18c8c7305ca26bc5448357065e309c3dbc317063214cc74d460b998e222443a82e507a2343c62f83ef1a360d5c18b831901925c1c737839f1b621c5c396872904d21cbc29983f1192e106467e8cb10ada11c463986450a9a07d411782070a9e182c55b8a89135e1eda305cfa51af6182c6bf89af151935fe3c488729af729f45418e7d14ed346e66382e507a235ec18c88211a3535ee6878c5f0eea1da41e888752e0e12d41ab8e989a3721d41e882e5079a011c6878c5f198e0c648b6881f03c21abc3528c970fda11c426a4d0f998e222443a82e507a2214c04b92af020606c413f8c971a36058c68783190cfe207c669ccd30d61346e64b80c900ca0c6449d8523103e5c42663cd1b07de331a68dc3d110ba217c293871b05ca0054687879700ca437c04f929c9a1f017c0b1893a998f0f4442e885f0a4e1c6c17292af050601940818163036224ea64bc07900ee01d401e4b658e1a1ac243ac2e507a20dbc18c80c3018e0fbc18b8b650d46234c299487390ea1f444394b6585ca0f445b24c5394c22a1c53985af2e5923b6444888f149e297447683ef149a187c41d90d514a6416c7074b65a5a63a824b5c26d1d4123b61e8888f149e222452e88ed13c5258e7ce89da91db294417283ef149229342f987fd0b7a187c2b086590a9e15ec2bf847b01620c648d6881f1042136238dc2e507a2217442f8b8d17ae1dd40ac956f03c212d234dc88906d2274c1ed8da71a1e1a6c228888302be3e3234dc41508262ca422b8289059d13064468d9d1fba467c01e444b8fee4e921c0c9070b8e369407384c10b51045630f908480233b04532400f88961c6c01e838116ca004c008800f0d3604546bf8e131da11a6e225871b007a0e041a588ec8c0f181c225871b007a0e0437a869a88cb1da433e903888571c14215444b80260044007896b007a0e04232811504262d94225834115d123ee5eb87750ed20f5475a48ed8022004c007803d07022d94899881480df119443290ef00de23b462982eb066923b601e838116ca0cec1a98fa91029119601e83810c0e2d94232803d0702181c5b2881491ab15844e7469b96ca233a303c03d0702004c008800f0fea35fc768442b8cf61b8a10bc03d07022d94476403d80365a0a01bc83b192d006e0088013001e00f401b801b08561c1c10b401b8022004c007803d006e006c10bc21713b5006e00d82178c0e009c34d80110026003c4b585f30b92461c10b8f250ace43bc03788d48037004c008800f0e1a23ec389871b0d76181c01382170c8e331c4b1888916461ebc68d8c870022003c009801b10b6217c8d189370e860e8c7688d7b0229346e01e803728ea13443b78e42998f004c008800f11f61a6c7a288352212346a46ac9cf198d181e008800f0026006c9b5860708561e2400780110026181c46a842a8c0f1c1c30348d5842e3c949b5880b0c4a1aec43680130022003c41d800711a9331e5c08ed0842f170c10b48dd88220cda10bc0110026003c01e90ef00de3dfc2d487eb1d1a5a0c66381151b76085c5c088df07e2443c46e4cc78026003c0088f7f0ad61a6c4b58e8d2d0622346638c1d230e45147684e8d8026003c0088f7f0ad600f4877864b0b512d960088013001e25ac5b28f250b5e5a0a5b2c0130b5a003c0088b651efe1facb4185bd11be461a745c1d1043d2d961c080110026003c4b585bb2d0523b63f78bfd08ca3a2c08a4465919e23b42158b0d08c923b619d80130022003c8778b6511da006c76e930c96cb004c0078e1316ca3b42745cbfd06960d042254e8180be09849414e4b8fe62b6a70cc9db0a7e135a6fbca710c022b2a6f2c2e3252537762d081891a5d374e6d389d3181339bc6044dcd817215fa6e5c2e306d248c45e08dc7841a307a6d2c36f05c636947f9817d216935f65308a9109363a9470d4d5d894e362c846853f2171338e0f386af008e136242cccf7095a081c382867b1cd63a9c8ca885905da39c48c48be499af148cab7861299ab3ca48d69036997b0b8c9da4cb3816215fc53843bd9a020594344852308d20ef40324ca59372009c4ec4ca38f1237fa64bc62d29c532163418dfa9907))))) (q (q (q (ReplayFast.packedGroup 6 0x2bca627c38105c62a845388007152617cc2b0836311a632cc75d8de91f0d0e0617183631fe636dc6278380a3332a845db8a930be61614447870d0a1e2f2caa15197802a345c8c985490f6146568999342a3131c2c1b091879126209a8c1d5cb148d45a675291678936211a8b1c56114dd453e3f391438e76151439f4f0d8f3e3c3289fc7e70ada15ac89cc73b0e82146c27d47b785ca0d5c3db51338ade15b403a513186b22faa88fc41722c543be16286f9043d38661ba8bb296870c2423bc35727ce385c3058f87178611da0eaca2f0c1627e470c835705c63acc9f387ed1c2e2d0c7c386850d062f0c60f970703aa2f74806c07d00fe1092759ca5d033216f47d2865c9c3328bc184870721aa170c2538047021e386436f44b18be62a4a184ca7106c23acc2588007012e304c18444b19d262c747598a2f15422a4c7d285f309622974447882d2a593ace8ea8a71111e0db4749860b1d663e947ec81749d670db47498a83154216bc4478a5d2252001c54985f30d463172258c4272262001c7499401150643bc88f8f8f0b920114389945d1d66005c806807d0962276a877ca93154217cc877513198262a8489494830be62a4c04b8308a253182c7ecd0d50e260b8c6139243040e47bc0c381e3084a45dc1598fd90dc92c2e585930ca23f30eca0350c79112298c30f8a70814302845d650bb9b0a277a800d0c715251f7e61d83ef0c22475444490bb0c1617c47d28b0f0d464f84a41911d0fbe29246348a628fbf43d43ef900110163bcc4d783f1139e27cc1b08f210f1227ba88ed3e113be446e510910f9ac22862884d14515252d765ae911ca2070bc487dcde9168543e6737885ca1eb287c54289cf13d143be5498561290543b661690e521d3107c20e800ea1cb30b444192d721a7190c00750c7a28a27e285dc3ef0c220f2c761888f0a4e101498950b59d263e923c5d2d1111e1e2a5a0cd59168201d2858c3bb1b9123a64748ab4a14f0d5c8db81e7214a0b8c8e18c6501e216646f050a585c60d5c8e1807b030e0844918508fa36e0b8c68490892386042c8f750898cf6320435985252369421e98b8454a0eb53bc0d14bb98ae22ee2834c2692d19181e20a84130c0d174e2e98ac69bbb169c6ee85a2a0a327e43c289f0a07327cc2df8a6aa033153c3e14297852e56ba80acad70e72248c275800ea01f19ec3818fa8a0130a340f64fa9a0ee34ba7c6c7051f193e764fc89e91266279a7a7c7eb21c9355e341879d1af6355a114c229150d37d601d87091f3a48847d48df51e931a0c28d92591e9d37d601d8f9d24421a0c7a485251bea1fac174930900e937d63b5806300c24884341893b0192028c6fa4f4980763e74910830d06ca3d24804831720d21dfe146877ea0130ba403a80c900be1dfc2448dec9fff2b2cb2488469f531c245e5888d03361a0c04b8baf1bea1fb403a855509f2412c29393551e913e763848bcb1f2b10ec9214f898c3e298a7c2caad152a187c5434f5d906a21226becac3151a26ac5354c59950e35f454649158f3e13163d0800e88131024007430d8076056a0cecd290dce067403841fd8fd21a1434381fd18e9056e1ed836502b60c3426248538dc239ac3d844c5a0d6056c9aa8c58861b0ba463a8317018a0a34032852718b1056e385815a845b15cc0c1c57100e9056e116815b03060b8c1ed83651eba31d43f686852a8a4dd2118c4a70b55060e1b287e70fd615bc9498c751cde03220adc85307b60d943418b15030603140ad83170fda07642b6891482b72c54429818302b60314058868321c21da47be83db06ca1fac17382e5061a245469496b10aaa1b7c371807d0e4e11e423d819d089a08c44ed85ad098935967d3886c898b3dd426285152abd13165678ead0afa1604262856104531bdc546419d831635920c1c68321c22c541ed8365063e0c64b6682e505d2245469485550dc606741148182845b41ac171822c8aab1a0c0078d3b21f508b67c28b15018a1a0c2aa8f7d0b960f6c1b283170fda076448a846b08e21b7c371879f045a156c26c4f858aaa222c1ed83651f0a3e247c6c67b25253e266f684891efd3e1673780a10ef5155644585250a361dbc03b8f850fd21fac2aa8f7e9f0b01841b28c75019202749ba4f7f8fd20b9c17494f89efb1c247b9c88f179501e63c28ac080ef4d94921407580ea01e403b800e9ebf1fac3f48027111613fc7c0887e9e9f1c9c36f4f4985c655320c1c167030611327a2ca83134629c2792c12f0bd93c462fd8dac9e1718b45484f09804e29ca782cac7239e2b225cdc88d17353c0e54a86f9140d3bde54386f914093b765468a2915362b0c769c5f522a13b465098eb114093b0641592ff1f393ad63208643094e42940074ead94ca1bdc5354e9b84fa0b3a74bc3551fe53a367588a4e9c871fbca154db1949216ec5274da594ba009c5264d7f8842108c956800e92cf129c343868512ce1f9c2e180ed0b4d35ee48987409adf01147fe80e71ade05fc8064d1b9d4e21641038cf7160e061c19a84ad273934560138d150e761ce4934806324b13456013876b0eda4964934874099fb21b414f8870998f16d432e4c978e1e4642639c67d0ed22ec642d86b116c7148c5d849398846003a15dc2f5286a0e9418082bb16c6434a476c2f514a20744a6542bb8576299245fd47d14d5) (ReplayFast.packedGroup 6 0xf84aed831d0186027c04e89e51dfe392c5384eff804e184a725ca630be2337c30986190c4a4e8477f430d8022203c7ba913d2aca0f6c1868a6310ba2184535888b14e2392c03181e9288d392e0eb8a670f12380e008913d0f922d246f88a60861b0044ab2913d101e3dd43ba8773276a27940eb8e4b052e511c0f38ced1401075e008880f1eea44f4ab28a6b03ae29248e8830d0ee61dd450086fd1c0548d626984d52ab2172c29f8c289c07280465e8e02a3a300444078f7515de00444078f752aca44f40eb91d11491380e4078e02a3a319ec1ed88610a461c0c5b2806502c641aa0ebc011101e3dd43818011246a280453591d114e2009c530913d14c6203c7ba867b2aca48e437186e109221e0492381e124921d0c3588467276244cc0eb52498dfa34e2923c0270cf61acc640877317ae119c86c93b1248e129c2ba52398022203c7ba867b227a55940fa92390d6632043b98bd721b21224923820d00e9491e17480c5063948e6535923514020b14008834b0dfa49b291ac0112aca203c7ba913d0cf6100c90ec77324394746213801114c6203c7ba913d2aca1f1c43288950e365344519811514c1239638d876923462e34004816511c93e2606280749c070a5c67689e496cb1dd427441d79c06297a008ca6b1f1229c45b28a6d0022474491a94fb111220940eb90ed21ca171cb938a3283af3e24538923529f629b44448011286a19ec8e8802703ae48e491e839520ee2014323523d9bd2254291cca6d1f1229c491a94fb111250d4519923905aa280291ccb65149248d450d83a51f1229c453694fb111247441098fc5212948d60088a6d21aa29b491a8a330c164f8c17280110cf60c2c7c48a7116ca48e291dc5c30c9e129c3d389daa4730b9484a83a306ae2d2cb838318a46b3e24538802716ca29240088a6d03ae29a43e49025111229bc24d87471a8d4746008870714d93e265b28a4914da075c53487850f8e44846968a3307de3e245304b6596ca297c53681d714d247445388e3514c52d96536801116ca4f8c447905496cb29b45b294fb06d23ca2916c7c71a592d968e88a7114da298c0eb8a690f8e2edc5b251e3804e4f8c6e99434a3a329b400890c78e0e2e6a008ca6d03ae00448638a7123a2170c5cd84110e1a489c9f151d1911a561c412870d2869431e0eb91e296cb3b3c530401194da2d945008a6b14920b1453386f303ae22fc53490c714da29248e88a6716ca28040eb8889245a29ac5348579002237062e18dc0a45b22245318b65140229ac16281d7244e0fc47e7901d13c9489e444922591062204b7392218a96191a8e8ca6b14e2075c8e850c7a8b629ba5b2cb65286a431c69f51e394d647460038a6114d21f1c7678a62a18f4f8ca1a860b1466001c53087c71112223c8e84b6583ae29ac16a800714c229a43e38b651112431c6968a7096cb29ac00381d714d21f24a7d8a6f0936079c3a3934d1935111e30f89d683af2d940eb94fb27c619f48f183d7088e0e8cb1c9094888f111c90ec1e725f9485e1b68ecca3d3195418b51e3a3c6075c9f194fb23d20ba43869639242d47a60eb93e30e1a075ca7d8b6527c6478c0f4806523d20d5c18c80c5242f075c9f194fb03c201d40f380470cfa2d9490b521b80ea485e85391fb822612842ad853f1fbd47ae17282e924ea11a403a51e986de4c3a8f1c1d719f653ea849c45108ae0a9416741d783ae2d947a5943521b221748d187970ee2058c8494c3782c60da461b51df8b863082849d43523aa3d6e1ab8f5aa04b1c1cb5e4f4b8cfa1da45c6885b02ca0194145909283af2d94444888f14e229ac5248f4b0f021e2453386830e0e423437086df09424094a1a8fd505a61da40f28bbd03ad40965318a5f0c4a1f1c8f14f4b911e29244448a710f8e3d2c3b491e928692ef68fd867d07de4b2c27d8b5b0a8a1f7c5de4f4b911e29244448a7116ca1f1c8f594350cfa1c3416986b10912477c8fd90251e9613ec04b8a32a3f719f439f92f713164b2c3ef8b5aa3bf222453887c70f92001c8ef8a60a3d71f1c8f4c60b23cb448451951e38c16421451951dfa18e21b2742c03714d537ae3b7885b176b2db4291846496cb2d946f5800714c2299c74287e70cfa2994a1a8b1706ae2f8c69f8e9314d616b44448b3114e239f449981f501a22ed2742cdeb16ca01840318df9286a1dbc4e9860b1466001c53087c71d0a4bdc5b6888923a3431cad14e8596ca01840318df9286a3a141b686a31e9e3782742cdeb16ca01840318df9286a3a141ab8c650b9233d2742c76f0c16274c03080631bf21c4c58b8e851cb61c4c305806100c637e43b792f70a66488c2758b6d250648c4444946f2a793a1600c847524e9396e3898007162e0d5c6848cf50146396c2ba4df98e1a03725b2d3e30ed619f42468b649acb187c6b24deb8d0637ac9f1876b0e023a126f5c6830ede37e43808ee90d621acc3d085170a461cfc6f58861109e11b44c54df98ede1f1ca1a860b13a628cc5248deb09e22db45308889218e51226f5c76f13a629243058a330d061f1c3e487390f021e746f58a70837b37e446481bd05e70bcc03a51c78a8e062400751c186be4d7a8d9cd251595469e33e86b10d664bdc4c591a19c22151439d519f9d46055c8504cb38032005467986d50d650bf60fa836301ce0cd43f582fd093e)) (q (ReplayFast.packedGroup 6 0x2d245478a9d0f8e1f244458ac90c3e12d460c8bee896b0c3400887f3153a3cf44008a2b18be2d24547861f06fe1f1c3e4815900ca14644368d2d0f021ce455d408f83d20b941e881e10cfa4a7c25a80a5013e41ac44a894b0836023c136430d98b615d400887fd0d8a2944a1a93e30c1628ec3e38a95061a001c5438c1d022a2ab260ec889234634fc60e83a310ba1e5c3b881631eb50c3600887fd0aea50d49f1830d155a2224812430d802215d43fe94350e0e4f8c362860b18ca170c9f9830c98b715d400887fd0d8a2944a1a93e30c1628ec3e38c5b155a375c8904c5b8aea00443fe86c5286a4f8c01388891a7e2cc460e83a3186f316c42f4c1da1e64f62598c3e321f11b1600887fd0aea50d49f189d323c61b1455649d3911e0f6c49b89d30f2e1dc461b46c58aea00443fe943527c6223c1bf8aa5183a170c54a8e351661188e7ee8fe51c82003a2bac5750c4653ec4448dc118e1188e6388011100215d431189df0b8e28bc51086c51e622f12362c01110021f1c3e4800720e237bc50f462399a600444008575145e31c436286191442187c3118a1e99a715d400888010b7a2882362c011100215d451794fb0f8e1b1450f8097176e40ea362c011100215d436285f314411b1600888010aea28bca7d837f0f8e334c4478ef112121b12669c5750022200488d4c718aea53ec1bf80111002234c4ef8c7113f6288465a8cd71212223c4448cd3143e17cc88e4cd7802220042ba8a2119ae009c50f85f3196a1c3450e88d313be16cc5cd910e99af004440085751442289c50e837f1c6a28ba669ca2f012e2edc50b8a1919830b141fb901c996b28747df8625004e28ba638c2d5002220042ba8a1d29f61f1c3e4888f11122884517862518e241c44364c718cf61c3c3e38f6705d640ea484cdeb1e9515d6b1c89090aea00443fc89f70e1a2a042d98cb514b62a7c0cc96bd18e2224a65ac5750e1a0da48c880110ff22a0454f94170aea1c341b491912c921c342ba837f00221fe43e387c9180638d443683f1157a1e043c4923117ba19f455a820f232603a40494c71804e123a5f4c67b06da079c201824b0512079c87f45758aea24261ab8f288d3b170c3868d8b094e193c29f89da8aeb0d5c17196391d3215d4380870f0d3a42948e180f101521fb22bac3572c723a6417185752d7a3194484908f008e07a45f48df900c20f8c18c80c524352fa643287c70f9219ec33e8007181e2b8a5a1c48b00c91e4e06f823d19a601d22bac5751a822a0a2bac011100215d433d870106ae0b8c7b396bd2316222455088d303aa17c42f98b4315251a866f486488d37062c32345758aea1c3c48482d48aeb00442ba869b233115d60038011196a22245508a930be6139646984939d6627e21bfca9b00221fe456187fd154e200451487f315820dfc2728a8d0c3e186c2498ac514fa22246cc44e58c32009c003908324c1124e30f861b158a29f444484e506ae124a280c7012475124e74c88272266124a1bfc0110fe62b043fe8aa70e1a0dfa249c69d1bc10dfe00887f31582200451487f9158610ac3e3837e88572224b5e437f8c1629045628f7320b90c363e387c92b5621c2115c85b1fd221720ebc22b085504968998cb0820f0b9c174807480230044ab282e314c600440838a7103ae203c092805314c2187c53387c70f923a0a083c011101e04947ba8711024a075c008880f14d60c3489e805314ce3dd4ab2837f092629241a8906b0822222c6238fe3020e1142249ca01024a1ba41628ee3061a004489e8a6303ae203c092805314c21ba47ba956510c214042ba84931eed15d6008880f024a1ba47ba95650d4207846f0913315a231c2280c5f12ade04a435081e113ca37848998fb919bd0dfe3c088bf0ed219f45ad873b0e72378428c847509f6150c309807f16c21c8cab7430d802244f40eb8a67101e3dd4ab283d107c20f8c86c8bd7061a1e0445f867d25061ce44898517207a5ae41878330861b004489e956507b629244078f750746049437481d714ce1f2c3e3871114024254660834b101e36dc6aa4129818e04a2092c30d149200444078f75227a0494535876914d21d0c0eb8a6706fe15e4500437f8022203c7ba913d024a4874ab241258022203c7ba81250d620c341bf8011227a559440794bc86ff0c3452480112aca203c7ba812521ba280453581d70d6607843588a6306fe19b44f280271bc20d54899846b2386037c2ba437f802255944078f75024a009c0eb8a6721ba280437a86b303c21ac418683f11bc244cc235837f0ae904960eb801115b60044186880f1eea2fa41bf83f102490dfe0089565248a2924407837e89270044ab2880f09260dfe4f2829724f904961868e4b0f2629c40138a610022203c7ba867d14d244f4ab28cd707464364280812507a228ca092c7cf0f920dfc1be82510249335e008880f1eea29ac1868e4b0f2629c40138be9149244f4ab2886114c6368466b86b89b4300444078f752aca079c500866d13ca124e061812986aa0c62093ccd710c1049612982550022075c56d8a6b14ce24b44d889710f8e049c0928129115e22ec2498da08f27075c5338011101e3dd433e8a690f26292489e95650f8e380c62f91e49c07298c0eb8a6714d21e4c7014e4b8022203c7ba867d17d21f9c1868a49227a5594031805f03d2) (q (ReplayFast.packedGroup 6 0x27fa7baca19069227ea7adc01114e2299c40495789e974184b674f3d951a20fc55c4ee39dc627da798c83f15213bc6524804f149d36866d08a989dd729244f1904114313abe3a38eae9dc72a7c4e78a6e9d6744cc96e913e9d071e8c3d2800e9c9751942578d189c833d34b184e03952a2a643a28a9a98132d9c60488ac9b43368453444b1896229c26b5cd6b14cd335e66b8d6a9bd717cc32f4dd7a28a28a26e1c90b11120c226d0c9f1151645145134d6b93de2a2454b8e2d14492e1e1008b869acb22248764d558cf6129c7ef8b1f22661eaa5b1cb63146d35067cf941899c7451450c44df89be4b1a66fca5d1016292a47cc68317421e7470a818b0c8e271c2a38d1891eb20343f248cb801e038c2078fb6915b217472e822a8aaf519446542bf89020afc2ab916a857f0cf447a88f9113e22b415f95e099af2a242b08a6699a728142b08a0098e32a0c2b38a9295bf2b7c53b4c5b802255e260ec01100052fce2f98d5091db28644ff8a3105b223b25b1ca17146645144f04adf943a2b7c5014b51949a0fdc51b4adf946a0e1452540af815e01d24d3caa1200229c24b5c881031621fa074c9cf13dd00e60748038929f253c550880b14e9253e7e893cb101640123e6d2f9147e210c54547cb95be29c23e3cb6310b51eae2e18707094e2c142a58ddc8d8b22344d346ab91061054007467980ea003c07f84892dd114561718db701ce394c7cd431385c60ccc5f9817b20e90c36af48331041a09b206fca0713f60d1c4ee87f51f560cec00e830d0626009c00189fd05d63fcc50180df14260f2c4bb8135027a19e47708b490a2919e60138a15141e38d45064515962a3a8c0a794fc81bf281c19d8fab13f60d1c4ee8313004e00743fa830d000627f41758ff3140616d45078b0d141657a472993110662003c06f820d251208546e18a08862700744fd87f5061a0c4c7f987ad0fd60bb479f83a9893e2d42189c01d13f61fd41868a0f140e280c2da83a90fd20bac17782ed1e7e27f400183131426085450488cf091219e2189c01d0fea0c344458ddb1102152c323819f06250ea65038a05140600744fd87f5061a0ea225ac88b1bb6394c1fad22111010ea62da801d1ad637621d3c62d239d09f6175844d06fe09f41cc437f85d64c5c198431388aa114400e87f5061a0a1c72693170626220450a4313803a1fd4186814b016e27f2186c411080a2854170c14b13f9023e50789fd1ab62832008c01110021fcc1868f3d1456023c17082df87b60b8ca2241278ed219f481e82df024d0b86047830d00221fcc4008a2b1e7a3dd41d383e321b22f5c775830d00221fcc7ba8f3d100228ac1bf808f074e0f8c5eb90d906262a7452c83a313ea30bc1704313aa76030c94f8312874f00443f98801061a28ac171837f1eea3cf4084851514b2023c54e8991129a326c18e831714220cec1aa82c513ea0a5cb838199096a290c336843305720fd41d383a920e6198a25ac71b16962252189c48d0d6d042e17391ea8213009c44a94d0811f0c3479e84b500221fcc4008a2b06262dfc00887f310020c3451582e31eea042433d8a9d096a009c547808f14fe186c568851503d23cf452c870301ba0f8c085431380221fcc400830d14560b8c084808f1e7a3dd43b98bd721b204a42e581e7008e1abc355867b246a338c252955882130c3400887f3011e3cf44008a2b1eea079c171831302122f5c35286ab0d5e04a46f080470b9643aa189c0110fe60c340478a7f153a12d40138a8f100228ac7ba81e715a20b8c0f087c7061e470c0688dd882130c3400887f3011e2b4453f880114563dd40f38ab3153a12d40138a8f0c361f342c4849105c6145479e81e110ba21844458a590212184c085c1291ac227d2084c2e30a46147c96f83550632470c084810b09a1023e1868f3d096a009c0478f7500221fcc4008a2b03c2079c89986c505c637845cc929f0d4a1a7c076830f0626218405781590286190c93d46c5861a3dd400887f3100228ac0f091331c2d15d66f0863f226656fa25ac08f061a3dd400887f3100228ac0f081e91e7a0dfc56484b50f021e243c28ab3157619ec3b4930725ee1cec135807f1c222bba25ac30d00221fcc54e8ac9011e20045158f3d1eea1f1c25a8abb260e359454744b5861a00443f98ac9011e290c4008a2b0aea0b8c25a457580221fcc1868ac90f8e55a225ac30d00221fcc047880114563dd40f48f3d07b612d45478b4910c21a942ba8e9527a515d6916837e896b0c3400887f3153a1f1c2e68d64811f0c347ba80110fe6200451581e103d23cf41bf87cb0f921c6c1e882e5011e1da43b990df15761eac18c84b5112a2b2421e8785181512d618680110fe63dd404786a5100228ac6f0830d00221fcc79e880114563dd438d888b14b207a40f0808f0ed225ac1e890df17ae04c403a8abb0d561d0c0f38a1106fe11c47b085791565023e00887f310020c3451582e51e7a0f447ba871b03ce07840f48c5f1692023c25a88950aea056403285190d8a25ac60e80ad129e3e4c4434c1d861a00443f9880114563dd479e871b011e37824b5c2e507a221dc43c927112d51b168d8873f0e724acc3ce87a32956003c0c083388aeb0c3479e80110fe620045158f750e3612d444a83d1169512d600887f3061a3dd479e880114561c6c04781e918be) (ReplayFast.packedGroup 6 0x2b144058a7d0b860f1a100c01d15820f84558880d14fa170c5f1820105221d0c514958718ca30841ab870d11121a7c83d8f51162e15b421b95b10836396a21bc53319e61cec43c923087c30074560870707c22e6c52b84370b9229f40138a8d1536186c53585f313e606642d6865c886f007456087071736295c0138e0d18ca222476e43e1803a2b0438385c304020a449d59055105628a444491ad247641ea1e3c01d15822f8c0f84291803a2b043e88a6b052222244468ac32c120ba66d68a568523009c546801d15823eec4f991451535080600e8ac10b860804412890b0e1a283c5538a6b042607c45628201003a2b041488a7d101a2ac438396bd145232747e289f28523007456085c310520d5c1b18ddf1451080600e8ac10fa200444448ac32c12211a0f8c01d158220244058ab114fa078e383812f894e043c68b91330139040e55687f7159503261b98892812f001c04b8377182502763d58c28812f032404e80a5004e025c0088c608193270c0818373019215cc00a809d000e1c24052820705de4dd41219153012207c45a28ba482070dcc0038103087e04bc3f48e78825f0324003870905de3d9a081cbd5000d032606480071e7a1c242508aec8193001c79e8709004e01d45d38201163e1b843d883c700f6129c0788e70813b001c3848027235e0db404e8f3d019241dc85c84bf094247fc03a40c9813a0324013800703c617ac9aa9721025d03260038709004e310c0818061019204ba0f1c09d000e1c240139707025e040c0138007013a5c1c09785711e7a02948489308825f3dfc57380748207009c2768c42815729c455087251595027600380ab002a0ba4081893b013a309a081c0a5004e001c3848d231f2a224a055c36d000e1c246918027014a018c0f180ab05d2506c1eb88928157017c031802701922da444940a5814a2d2409780ab0a820f8408181e306da506c18f82e926a9040e0038707020502861f08823103a028208fc35705c6452c47787ed0da24992081c12f008e02945a480ab0a820f840818477000e009c04b811f05c61fb479e8f8717864994b8386db1b1e17ba055c12f014a18343078b49000e009c04b87010cf61dd435881df051e2ebc02387ed01561a742ad40ab975e009c0558467052242e2055cbaf086e01d405585ee8ab73db483b800f2172119c9ce45418a82156c01383088ab715041098477025e009c04b95250d22156c4d48a3313c228e449289691262285a2adc54108ee04bc01380970ab6001c462894f1876322c40583e88d23001c2a0870908ee029409785f11492278c5278a19165215ac4b3869116092ca66a88a4a929f0fc41fb83611cf2344c845455b94ae2b14b948a408a8302940978027012e17c4a3887d5023e253a23bc12f014a18345a48c7b111e2d5c144835d08ae113c0be8b2888931c045b241038fd615c42b9810303ba01d2147c67b0ce50296052812fa0ce001a08fc0070e0e15ac582810f0d2102960138449000e047c147812f002e3dfc05243e9a2aa56f2052c573002e0054013809706ae0fa460f80a50e122e945d543e9804e2f745c0933d189904be0978449023e15cc0038027012e0fa42f6904b0bce02ac052813308ed13f61b0915288ef009c38384771a56191c72c91d71d8111de7cd8b7c87d311240138097051e047c00b800707d2430c23b930b09fa15045808709040e1b9223bc51b25e90a3e08f828f000d04be08f8007025e0a3e33d8fae825f216c42f828f023e15cc7368449000e009c04b8b6724661dec0b7904b0a4a148482a812e8893047c2b98007004e31ec4478bd510be39b40238b5716da1494290904b1b162f54097cb010c99047e0038707173a001c79e8477004e025c74a8701025e2f5c224923710c21acc3f6811f1cb904be0038e950e023cf423b8f27025e0834735412f800e11dc74a8f3d1aaa011c030855b1b1611dc74a80071e4e1c0479e963f20023cac0978aff1ce1400623b80071e7a3a547938701004e3db48cb4f278e023cf403a8baf2096179c7d49077095a191a6aac0070e02009c6aa8f27175e412c2f390770c8d3c9e38081db174e080458f92e924aa12dc3d88f2704893a560038477004e025c74a8e6f10c2055c2f585ed1e2a15ac2b88f6d00ea39647384e95804e025c0038f3d08ee112474a87ed2c7e34ac2b880751ce251a42124f3d8d0a1a1c03a4d2b804e01ec7b68d2a88ef001c01380971e7a218463d8ad5188601842768e5d019201d47bf847715cf0db45734477804e001c56a8c4309da01d43438f3d10c2025c63d8e5d1efe3a5423b4f3d800e009c28d870718873cf48b28c43086d3dee2568f609e7b15143d8930b00f64a6469d48c5918a009c1f794b891f7295441c8a5c918b1f344628f3120023cf47bd902515163eb447d50258f9a3cc4305883f144e40944f880a7228a29a2812c8c51e6222247e390009ef71f3420d88c491f728143058a1f11f6428c54348fb9aca222430587010cf648f47fc82eb22ba106c47d87c69e633dec7988abca00323143e688891fd30bac20d83951102152cb7387af252a0ab44a583a107aa02940a048c5918a2afc41f8a929fc7112c5324fbf801e03942d44fb9918236b27c9c3a1254a0e627bbc13914b511163f587e7088935366a689f89eeb3dd44f1914713bd3dd67ba8343067e)))) (q (q (ReplayFast.packedGroup 6 0x4a4c3788a0a856f37dc5504293804e2acc5608531159103ee7ab807480df3ebc62480748037009c3b48183044a1d0c037801b158e290c5e68a2a80370adc00880fb004e1da40c1876d0cfa1c04348801b1f5e0a4ca0e95770ad610dc1ae914b1e7e34a4ada863b1a9d0a4e3a18769004e060c008822505261d0c01381830ed2460c3d58d250c99006e3b4802701f619f43b681830e021a443a187ab0336006c7ab87b08193454c0648b8e8f63081ca1891888f5728e45108d25153d0ade037801101f61da40c182b70e4b009c3928fc71b36224a392c0272a263ec4a54469189ee1e7c6bd8e6a856f01bc3b487430d220adc3518ac68d23009c348406f804e1da43a1806f0d2328bc5168a210c9b32ec50d406f804e1da440780fb030608943b6876b0cfa0adc5658a9f14de500c8e48cf7186643842a4806f0c9a2efc4fb464d840e0d7c68d8a8118060fc48e042b7804e1da40088183044a1d0cb3740fb804e1da40c1876b0e861934348880f291603ec14b8b0d13de28941a393ce81f71d0c07d8a67156a59fc55b40fb8de21cdc37f86f1101e522c448801d044a1d0c15b8e0507e203ec1b894dd29823d6a15bd557109103ee3a180fb056e3fda37fc6f129311a7e54b8edb13dd1a46a698ac28a632a742988a7e8c9b1da40c18743000e4f0a1cec7ad195601d21c8c33b07223794507439186960d3c52b8cbd13e50c0e5388bcf150504ce099807485e73e2418c422586063d94522416787ce059a0c1c3ef0305085e37e8a148307009c3a18183042e2a745648cbb14d9085e0c180270ed20894a4582f3219e1dac3a1867d0d3e1a44a458217003a186409a8027299a48048c74217826a0e8c8348027073a062c1c8845b0c9a085c2b58bff03790e460c583a3072223240078bd91b290e462ea8283072236543a082b328650e761d1839d0736099c14194331b291a7e867813507e21a7c1d18b5e8d3f08943b480272916060c3a1869190923b2c4288df7014d165e850936716e1060e112876905e6433c3b58a9f158e060c537455b85062e620c1ca2d026a156ca66818314b62f641a094f6830704d4175911f001e3b9420c816507421cbc79291e10305156e83492d114b60d048ee42f3a19e04d417990a120d205942f584bd89ee51b2179d0cf026a2ee4141876d0ed22d0417980751a02058c2b98946844b433c09a876d0ed646e411290690e5e12f42f78bb90ae601d225ed0cf026a1dac8dc906905ca232477284bd001d089633e82252cc912f617294c517310bce5a094c509ee17bc0ac813d00ca139c03a428385e20bca0fec00f0f3e024a0adca9b158229ac2dd84bd05ae0a0c51483db062e1f3ca7388150dd2056c0f481e7141e0d3c37a89f3156204a40fe80dc82b70f6c5608aa715b21bec507803b02b621822a0c34f102912f653582d7050628a463a85f101622b0454d830d8fc61f3c2dd857e85072b0454d82830be21f8c3e78a6b0b7615fc17b881485070b5c16c8a410a82222c5628405226e0f2c560886105061da45538c4b141e00ac25e8a6a85070a0c3a1824d05ae1f741868c0f1c51150620283cb0b2e217426dc52708a2113c0af828900c90afe2c2861b057e498225dc6831326355a19bcda70a4e217218ac7e9066a06ec8e142fb818e41aa0b8c17114d6004402c8ac10b6a539c40a86e906760bec01d82e307b6283c09483170df61bd45538ab10cf607a406e42fb9452016456085b51c26283c2c2817105f649845628011102a0cec53594e709762b14374805917d6255c18a8ab115b2275c55c867d05a61da439192f72d421cea18ac20726ea0cdc176831485f7004402c8ac1102a0cec44584111bb6220425a854b05c60bbc32380d91452067c70988fd141e0f7c0668eb882e329ac02c8ac10b6a007456182fb004e2a3430d903117fa034419d8c4717d605c451442fbac1212fc561858528a229ac0088059158216d4930889117fa0cec2bf884b198e02c417d83a3031e28a4672831f08a200ec152c2a5264912fe561883511a20afe0138a8c82e305c45204059a0ce136c15f83750b92419c4698aa70a8212fc5148fc90d460b8c54d805914fa039c6db8ff3238610ec631454186ea38ca25fc8d320ce1a8c17a85c9057e0dd45d98ac304022b1425f946317d6034454d8a7d20ae29aa25fc3751766039c5f5921e857f12fc51482bf14ae419c54d8ed309b512fe4698aa7097e0afc42290670a8229f40038a8d00b22a6a2a0c2eb06c6172474b841b1c5512fe83384bf09b7001c54644bf857e21144698d811482295c5ed85fb14d50afe56182bf14fa12fc5148d9910ea22241c044bf95860afc53e86ff20ce2ac417a8fcf111257f45618fcf153622245629067000e2a3430f883b057e29f410080e706c60bac60c8332857f2b0c7e79067097e28a40038a8d0b0a29ac52b8ab111122b1454d9261107641b48c685f30b9203cc4e6894906c62f8c469882b141e2a9c37481d1057e391a25fc58514ae080443a8a4121e6222426d8ac488ef0dd42e48707105d10fe4448824878f0d8c073819d0fd63044899419d86c6171c7fe8af3095e0f1c0c5819d0fd2237a1e3c7ad078d06762e38af3095e3ff40c588df160e0bb4177819c886f4d6c20786e31f520cbc60a43e18692400a1e3cd290b4239c2148c18b15fd080600e8ac10402) (ReplayFast.packedGroup 6 0x81c0a28338975f13bc93a4ba78b861c1c6324ba5a02629125c8cd6114612e3e37d88ce970710441ac844e96fb083401c4b6987f639a21fcc79107f221ba5b3c34115d52d7e89588469683112c52041918c560642594c11d23b12c7e01394b8960f0d7c2e28d6e95ff1bdca734aed8d0a1a1caa24ae783d212349da49c7958200447d08ca08d8f222444041fb8d8e07ea06bc7fd01ad270e4228f0091db3dd447649738fde547a4b3c7ff1991253e0138fe88577109c15d49478b6e19824a0c5bd2ae1155600c8554927721949dd41c7854e071a48fc0112a21245e06695cc92170cf448b4905830a49ea3a8d6790ea123f608393d091df00446c644bb8f3a12ea474c80b123d20de41b8d4691bf1e74a09432b8ff20caa400c2ed12810c1e400830690a304dc7b742238b7a088a0e9c6eb03a5070617381c082530b8c094478b8f160b1a3d6c80b1de505d601381748e9f44ccaae4649804e51aa321c2eb223d16661718e968b031e746b942ef984608b20a2cd13019904c692e80a4819b0bb40664075826201d209bc13700e903b607680748183030403a40c3818601d209ec13d00e902b605680748147028c03a409f813e01d2066c2ef00e902a60548074802f005c0664141802e050200ac015028903c600a8140804b005407840218042157c00880250b0108f6171811b0b32190c320807104791666171811b0b32192411ec3330f5a08f46f046798692445a324c42300e116661218e9905c6046c03e807f09461b349b4867918fe079c108456f920a2932121c2e302363a5c0738db7084610849c88f9f182a1924108897300e9046e3f5856f226615b4121833506664fec67994651f3e046c7a781a5894617142d4411ba2661fac121833506661664211856f082207fc79480cd034a1d3c2e2811a8e9f009c3a78a8f14da28ac54e914513e91d3e14b8f750dff004440a45998fd6090c199856f08360cd489993fb1f3e519420883f10ada33cc0ff80110b320c5c79484a30b5216b42e28f75102a1bfa2ccc7eb04860cd489993fb1f3e0ccca32841b08220fc42b7856d19e607fc10683a302c20c6c2cc8f290dff28ac5218a5909462a742d490610b8a27d22cccfab0022166437f8ab08b331664505939f14a516667d58af0848721442cc913301ce3a645f680ef01ce3c5489980110e9e221c655932f11be090c51292411c89090e00888df068e1cac12148df93de2774a8d89f28e9f44cc208842117761d3c4ef89e3068227948ee89ea8e9f1d3c5df8a19069a23468ee8a2090eb0d04533801115e229aa428c5992266039c74c8bed1e2a03bc008856d0ade1fac4fa8a6d1456214452180bb1cc229646ed8411158e32ac693834314212146013841b1e6a3e4a426d00d084a0acc7594243944a1a7c55941db83b61c44121481b8b52169c32186411d651cae57886ffa8561bd4507463f8be61caa1c6c769018a0e34563457380fe01ec323863e871b2b0c37f8ab4834f011440d4147952629c47888a5c823329cc8ed8a82818b1d0c3b480fb018a032c0a3849b00220e3408c85750ae62a4454281a7149915ce86888350ae628b22baca6f106a298208cc49b002215d408c464d95222a7c30d8a808aeb126c0088847145a2a7c2b9ca812e165bb21c6c49b00220dcc64b8ea5108e15ca0a3c0cb0e1e031407d8769071a051c5168a9114de2a7c8a289f6882b53ac64188e8828f1da407d849b018a1d0c32684c1028d0dfe5268b8313d10c86a00815390da5874a8440cb80221da406580c50eda433c3b5874306422b0c55a8a132b4e4f3437991d306ba1014a6692d102a60dfc22643e780b227ca190c7430ed203ec065864c828f00441908011028e3ac452641a79baa46f20b3c88d1b3a21fc44187a3082a00f2065c76901f6184406290cf0cfa032c469870d0b862e6c1f38ff9091201d417787ed22b602b405491c310423f94108833924a6106c0d381668197234c0654321950a43444234147828e375450f414780223ac2065c04701f6032c1f3814706410f9e6f48da286431c34062876d0cfa3fe4871807f0f46271c13588870e82345486184d6828f1c3406580c501f619f420d923d1ff2438c760934a819720bc06280fb219e1dac3b483212266234c065841b233d032e2b780cb0fd618443a183e7028e01f402d8e27260a1e042ba46a9953e296c0cc89f68aeb126c2ba8ac3156a284c87e8a5a8643031433e87ed18920bbc03a83210e1a3fe2190c6a908ce20ac19085a6905f22345c847b19dba295a2bacf4d2aae2132062c2e30189117e0088a811d6229ca1f2c011287107060f081c086173d3442340c58cfa03143f6830b0eda1dac1ab9537236a46dc85291c30152429c03a845f08ea1ec421083e50ae91ec6135803d0f461d023d5c6f31c751a460089166818b0b8c062464d802245a2062c7690eda433c3b5867d06ae54dc8da853107ae4ed418c80c5214d15ce5618acb15020a9655a803715210a4e9e38a66836b115c152845081f7009c14981b50526006c33e870129d215cc1b491b701f515ce00d82930e02009c3b4853191265af2149c01b0cfa0b8c1498e170ae615c403a81e1041a070439491cc8527006c33e964715a21da41498ac3158e2ad41c8c01116190a4e029801b0cfa591c56882e30eda1dac14987ef17fa233c19d83910dfa)) (q (ReplayFast.packedGroup 6 0x377c55e886501ea41bc828878f0f222314710959d0b7a06446d58d2507820efc3ae89449a4b476c6928c4d151503d6432905119ca37dc8248369105616b43c28ddf0b8629ec0088e212b3a189407a4df79bbe21946728427112637dcb5e906e9bef1e146fb8a0d1bbe034c55e4df790ca377c21388930f0a2af4607816f20de46147104ddf981e419c0528d811c42377c824878510ca414469992f1245d377e0528d8110ca33948c58f7306ea41bc8288e21228a34ca6ccd085004536065468785151533960508707181d25ae7378c3692a7295c52a878314a522fe3368a0a8d2b22fc53340a19b3236044448fcf01410c4e58d8eba8143360444491d501421c1c3868aa3154a1e0c55340a19b021e04363841b00462c8c444933f18aa10441f8896b0d1e1c1c189835718422cc40508cf503da488c0128b808627435c7ba8313157228344a98a5486271a543c18ce4836b0b8c18981b5081e41d25b4c80b16d1375ea6c8ed11bae4ff42fa8a872146287a6ebd4d919424ff26ead257156d374e65b90d69b532a942258a8a9b0336a43838c0f158a2a6c6d28027151a17d43868d8120f623144234da98e1a1c1c6d28c0f1ba62afc55280271b522a2a6e9c70d0e0e36946078783156e2a8c0138a891b53112c59b4da5956a2b0c3c18abc9b332b1492b8707156d364ead38ab49b1b50bca154d8b85d6039c7f991c3062a09a4a3681a526ce150c3a04d7b8e023f5a6b9c3a31a1d358637b8ac4969b2d3446485e90bda150c0074b4d82762d3264ac70b192906d61ed81b5062d355e30d86251b4913168508f9919b204ec262419d8e0e30a43f3819c9a1f0b8c687405580c61dcc02a4d55a08e1714072900f0b45107643f8881083a31526a7ca8d1bae0f9a6a3cdc9151534ae3ab80111c7934a68998f630185349e0aa87989a472a3473a8a4c9a2b0e140114d13815a3412679c2b32b191a5634a8a5699cb294c1c28a0a99ab2a348518a8a99a31fb475d8f4f01464cec8df42e785ce43ea667c7470af133262fd8bda921323944844293908a004455782931941331e53489f1144e340c5064cbd93d202ec5304beda9b231fc0118865283a32f4af98bed143932f64328fcb2521325e3848c3298ff0804b0b4c7b90ca286466f814a98eb44840114c638d0a03b2630c3fb1db1315632090d2989b0fbc0114c4390163b5a611cd1901da0cbc34286e6983318ec31b800e97ff4ac47214bed901653825eac35f17a92bd63f38af522652f560738b0b261a2ece25680cc973f039c1069133208d18d631a920696c71034207800e96bf0b8ca724969a6ca166246ac0d115022a7caa08dd8916b29c4456c29d15411e663cc818101e11e66b0981810281143632c865d0a1a333a179cc550f32457a0fbce31066100fe38280528047004445a803f004629145e18b5e8047008c83389e1146622d451c81f7146e0294456868305de2d5441682e32e3507de51c81f70046419c2e6835716c507de51c85cd0046419c4f087071056209c8c585c3111228c47d28a33116a361201fca33116a008c33d88d313c200fc51c82f3142e07dc46a8a3683ef00fc011867b0e0e07dc05282ef089100fe011870712d2291c5cd8a31004e2f0c5228a39007e31947dc8a16807f008c3838969148e2e6c5188027146e22d401f49699786234c4f08023146622d44d4896910ca28e42de88f90b8628d4a21880b0c4a19746018cfd173e2e5c5d948f98e0e36a470648a39cfe23e2224c0fb00de228c35942f391a61c0422482e306ae37946fc91b7008e01841f191fb05e52ece0cc84008d37150c34d4ba59e521a741b9804680df1a0c0374b9186ae0b8c106833117022d060c38024916b22d45194a3f835e07aa45ac5f1147217ccb078a37115b009c5238023014a1a0c4168a351016189485e8707115a08b48b08d16915b1a0c03784a11ab213e47b088b5244120b6383856b013919e60a2846c83ef008c3838131014a29045ad88131eae0e8c0fb80cd08d907de50b8a3113fa0b1419e88d319a1008e5198007146e2f540038a37147219e451881f713c2066451985bd0cba186c51a86630a9e008c386856100222d8c2bd847b19a919e60fb8007147219e41b48b628cf32904011870d000e28dc51e91911e52291c01b8a3483ef234c011ca33000e28dc0118a4703ee278433c8a390be6187c5c88007146e008c51e835d148e22b42e18a35006e290233cc1f713c228cc2de8a3883ef07dc0118a3d17662e945188a39070220b450b41f78046291c51e800717663e9c4048a37146a18b40a94023800e28dc51d802314722d04522403f8b5a17242e189e1146a06646034023800e28f44448a41004607dc01f8d3f181100fe5188a3f0f0628ec3a2803e83ef28e46e9892516c5008e51c8023142e07dc2608a350cf22784492c5c91c3119e6519800717e628da0fbca17000e28e4518882d16c5008e5198007146e28f451d8561147217cc52086eb1112004449289a912d2274c69f90f3146227f44f085bd1f8615fc2bd80b9016611fc011812b0cf21d6c0fb910097ab17cc51c4bb386ea1724456d01317662912416ca41147a109c0038a37105a2f54523482d85ea109c44488ad0e863aa451d882d13fa1bcc6c94bd59f4e2f3630f880902a52c7e2df8ae88f9b2c7c3e64bc3948a08940138f4c9777) (q (ReplayFast.packedGroup 6 0x43c1c0884d962e44cc6988b81246203bc4264c7198e22b2a081caad15422b1408789d31596040c3ab8eb1000e2a4a638c1d5154130e66988c1e966f0da42078c39249e2cda61cc2e306d22df67898334966f009447e4b138d061c92174c2e91ec923367c488cc95ab1f2c2bd4abf8162343a403cd7310951c961ab82e317223342304cb3520d1139639d873f0a8a13ea220cf8b0f650c8e1cc8419082e003a174c3ef1d49032600885c9101e001c1f790d501921c92149cc0314e5043e0878a7083ab112c549417d911e0da41ed844f08ae05f422081a2821f2afc0ea829305d20c241918aad173a2afc055810e86472a8425887cb06462a0c8cc84e48647170c63288d329050ba655090c515890a4e5508abf158a4f7440341d595aa2afc3868aad158a1d1455080ab118a23bc5658713155a2b143a28707156e3a7c5178357021e223c49281b4821f285456287451cea2972055c10f052603d4672878101562a0c0ea83231501075608780ab01ea0ba453a8a83004e29ec3a38d248157182407a81d5108a53fc46280aa8c1333941498609160b35fc1b081451cf12c06008891f91823282304c1d519ca1824580891f1a662e6c5274b01908a0a4c17480f519ca1e043a194ff0e8e41ec52a8fdf15de2234589495386ba4a1c58084a116c60334af4833106662df4007491f83aa211407a88c5123e009c055491f9a4a075236dc07f00f6191c8594609884e075442280f519ca18240138893104a5af41f785c92bfd18260ea8427108a043c07a8ce50c1231c47c88893104a5af42e494828c13075421382930f021b6c20d8421084603fc00886088db70a4c3c08ce520ce011c0ea810f1102221c48f87e70fd219ec34386db15da03647c3807f03aa2304087809105d2109c07b80232aae42546858cc68db71fa419c8fd30db620844b1491f884e1e0446286df0dc247c404991c7041a2f744028011118258c20eac10f052603d46728781100e07545cd832320ce1aa454f906713ee16dc24748bf9afe490a0eac0f5100e0a4c6728d3315960c245ce906713f229c42588d5103a9201e01380a51595171e59182910d8d168e06180ae86472c8c36388890842062c413800f0646151c37245018c3619821dfc6b5035e3fe20cec5471645043e0ce835d052633943c08c291d26043a0cecce51b120a4c3c0819d0fce42320cec2930f02193c28082930f02067475a8b04833b0efc28080270b4641ec0ce82e91bae410a2d1cba7052514061df819d05d203d45658011056e32821dfc29301ea33943c08dc3077d067607a8ce5157e29540138a8b153214041b785c7087e067455e450181ea2afc54c8a5505261e0446289f10a02289c2d18abd0d8e35941f890610045168e0138f7919fd14064f882e901ea2afc54c802714aa0a4c3c0836d235a2834162901d07e21b1c2808da915790a4e17480f50f0237541498da511122c8c2d18695a67e31522d1c2e90b461e0c53d82e90b461e0c40389f101ea37540138a8b052636946728889104e2cdc34a85f31aa20d5c86b480781ea0ba46ea829319ca36944448fc48b4703d41748dd5052636946728889104a172407a82e91baa0a4c6728da511121e0436383f1104e2cdc4f78b9d12a6168c1b688be8b4703d41748dd505263694444894f01ea0ba46ea878119ca0a4c6d28b9d0d8e0fc49c742938526247c17480f51baa009c2d18781118a1b144a9880705d21e0c6728d7d187227c26bec78101ea0ba46ea86c512a6009c59b85a3118a066401386950b7a198c3da88ee923f0ba43c18b371afa2314727891e9afb03d41748dd5004e168c67287810d8a19446e9802285270a4c1744d25918a23ba603c0111d8d0a4e07a8dd5004e0a4a403cdad21ad168e59b8f790bea1e0c54443c19b5a44d47bc419d918a201c1e0878121ae06744ef43c18bea33943c08c070782435c50c81990cba170c2538c290c321f9c2d143c185d223142fa83c119fd301e2d685bd180d33fe5138dad14a9301e67287810d2a30a425387e7021e3ad42d143c18ff63282174c0f519ca1e044628ac5004e2a3454d83c1158617d46038a2917360ba2603c0f5158a009c5468a9b0f0233941e08ac30bea0f9c3288a57033231942d68cff180e29f267fcce518ca03d45628a9b0ca21e041e08ac3004e2a342fa80111f062d8420d859b17b919461b4919087832224b5e8a9b004e2a3402c83c1082729ac2f9926e87831b1c1f88b231112016420e8c550826514a1dfc10f185103d667280f5077e2b0c5ce80a51b02219410083c10c16008c699861f20b90f06432906f01ea0efc56180a51b0238842b083e71c5a34ca1dfce2101ea0f9c43283bf20de02ec4228201181e1e041e08f7109fa3a9c2d680971af90f061e0835d1c4203d41f38865077e41bc05d83ef1b0219442d689aa8ca3339441543c19c4203d41f38865077e41bc82496ff077629041f78dc91b010efe6728c650b860efc672835705c603d41008059181e1e0453e8b9107821b941038c1f17ba0fc43288a9a878303d453e8e21092233fc54d43bf90ca33944228531181e1e04672867b23e20d5c8db82e32d7a03d44328d33077e0f04466843b178200e404943c1840255140518bc107e210dc3288a7c877f303c3c084a11fbd03d667283bf10560d8c07a43bf8b9203d63c28a990f0a) (ReplayFast.packedGroup 6 0x223c4e982e9966230da164c53b1f4a314416440cb817e0da46c4882b0b92032c1718b3703e348c461c8bdc81970da46c480cb017e07c2152cb631b9507c61b4882b0b92362458941d59d4a0fbc11240cb819202fc7b983690196366c1718bcb008e07540f886191722372ca6d8c1f16c610ecb838b81094a0c5c9118d8f168a17aa0f8c0c9019603d4064887307e2372a0eac0c9017e41ec008849b1c7a135a065c007002241ec29d849b1c7a0a9456140bf8192057400d88c5017e0da479481f10196057405f8147003607520f8c0bf02ba051c00d800703ab1c341718369211207a40ea8aef12a614843be40bf828e006c4698047118a004406480bf000e0fbc19080230006507463f880b143a29ec1d89384817f006c4698047019202fc1908fa510260ba47e681470036234c02380bf0642032426b80f505d21eb40f88a7b0e8e0462174c0f5118a2b8a05fc15d0036032405f82e8886b2a3430f8a9a85d32314065cfa527d5006e21a801b02ba032c33e81470e1a00441d38d9b06ba1124174941c886b006c0ae80cb0cfa051c008800707de20b4a0e401b82ba032c33e80110192124c00383ef0036366c416802315de11ec00187d510163f4450e89e7272e10d2249c15d0926032e33e870d06d246dc25880cb0d661ac40f4848d0912042c1eb88cd00c912c638682e306d242240f48bc503aa2bbc4a984b92ab21e7c7ef41d58e1a0da48db848d09120f5c0ea8064892719f40ae870d002203241d38d9b06ba112417480230006202c7e88a1d1406340c4f342e997d60ba4048876b299905760a3815d11263702224c09d094e345c89943a78e1a032c174415d91a6124c0a380110192057407a844907de12c426b83a71452287450f88e9144d135e5488ac3150223a455e43a789ae142c1d38a8c8a17142c2b785388a17142c53488e914c1142e1dd91351a8d135e52f8a4b216229ca258c80b03e2337c5408a1d270e29ea224c0c901ea008ca0e8c7f18f644844058a1d226a29ea0aec493028e1c3433e815d000e0fbc00d844915de08b468b84b311f105762498147002203240ae8023283a31fc63d83f70962316c0a58cc9143d12c64058a1d1216280a0aec1471d4a19f446984930e1a032465882eb1bd20ba47fc8743018a433c23d848900ea02a432181fd08320e841cd8729074605747ef818d09221864258880b224a2a02258c4d70962277c50e85b31fcd12c600884b089af00444248a6e8963212454083b513ed0ba633e82e88927051c28543218e1a19ec6ae426f8cfa03ec13782fc85d317dc35941478192051c1748321092612c44698dc11e52170c38687cb01ea2314023869d0a1a29ac5348a0109ae299a286c70d0f9603d42e180470d3a143449289fb140a334c71689dc924b1c343e588c501ea170c7948dc1008e1a742868da11a9e335c26bc2eb101219bc37986c10922258c2d486cd09ae276c192855925960e644c58c0b0d6514360238a9b1532281c5278a97058a2024379866f0d82124480c84d689630324386814705d21f2c07a88c51f4a234c258850d102617cc5398a8d1c6a2a2a409ca6b14d23f4469647cb8cfa0b4c3b485f793161ac48d0873e89633e9458784b10a1b2a143d68a74896321b440590051fa1124e3868b9c86431c345ce8011028e008c46980470192000c404880b06421a74a6f4321802251dc63d42e9828e00440648bb7000e0fbc33d882d004631ec00183f71016234c64541478e1a182c0a388130149051e064860b004620f438681470cf63dcc63285c3039f3e9419041478e1a2d946fc83e319f61c345b28df900c258e402381e1028e47ec1718c6506ae42948e185c3249d051e3868b6503c237e41f181d4820719f4169876925ee1ac4708848d091201fc39184e48193040c386810f0cfa073c35886b3091a1224064814703d2078486c8df903ab3e24687414782061c3408780c918e6223c33e81cf0d661ac4244848d177a469c0039067105a124a064c1030e1a043c33e81cf0d66070c3588489091a285456581d5145e262c06489f906862dec01183ef09c9032656582e90192143c0a341d58206043c33e870d039e1ac424486b3020e078417e88d303a90bf611687ec83ab040c0878a71154227e42de867d0e1a073c35882b708f6004456a41cf8206043c55087430ed203ec5658ea511dd040e0ea8aad142a040c51785f71596073c19e834314ba24944fc41cf942a2ab40818a2f03aa29c400387cb0bee2b2c562810f154212c455b86ef03a24f2c2e48363124a297416281cf28020bf410f41cf8f962a842588a71279628545178ab70cce1bbc0e887ff13b225544cc94ed1b162a0ca038fa51e5a074c0e78b8b0a1917de55080071526112c56241d5821e1a0c5628103145e28540ea8a5d067a1c1c55681d10bee129c37189a783ea43ba2fbc1d50206419c249ca5d145e27e424983ef00460e942fb4493963a2a84258948283ab2ab40818a2f0ffe07544928ac5189e2b2a0eac103145e27e40ea8131134d07565628a15020628bc1a18aad15422b2c791802307de0752081c103174e124a627c2e90eae0adc423449382064354589810e82070b8c0818a5d15420d5c66384931c56501c00384b10b923e9462e4493998e040c3058aa1002229c4a0380070962313c2494cc786ae040c2e18e2b0c16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6dc1df826126e613a43cf87291bce1ae409b812d168513a634186df09d2433c03a812d0956003a274c6b90e72119c28b813d24b10efe0db89cb04d5006e109806b00d2019c02680490096006c49e81ef035e273402e89d506061a0c044808b0eae1be429c86e085f726b41dd833d0865006e4e689a50426262c00d805d13aa0c0c341808901160bec4e88d7b077e1d0c37087810f81006e357805d13aa273417d89d1042613a4013801a89d31a0c39d873f0f3e384217dc7fb02630d1446c405d860604c44e08c7300ba26b4447810b93a2273437e89bd29ce26c202ec13113821a0c18187690d620b4c109842705de27441a582fb16ca042c02e843107a2317c29189b10c26268c0b189b509ae4d0a218c2d30206017602e930685f7084c181813113820bbc63987cb004e2252177cc7311120572098c30305de274409889ad05f60cec1a4882b0b92267217dc30305de274409889ad139a1be4044808705f6182c4d489bd08620e5c1fb83a3194a02240458919010e022c430885d0be2222406483098c3e197a17dc9cd0df21a3c10993ec8263462c0988f7306ea26c44de89b9134a45144ce42ef939a1be43f88309135a0bbca15834f068a26744d282fb07b61e5a177c309135a1a3c341821309d20cec1a78345133a269417d82e307b62c54ac087ed062e0bbc29986130a321cfa274c309135a222c4ec87f1139a1be47974309939a0d2c57543038aa2175c274833b0e061a0c109834b069e0d144d6899d134a0f6c835928b05c60c5c58a8e530a660c0c18486d32505175e3818551137a57bc2b7c5bb136113a627485518e0e274229cc7810f7d13a6025804d00ce01a403580490e062ea449e43098d061b9c56b833486071a0c36a820d041e030c00784f50e710b3e5488c4315010b0633e84e8856f0b8c8e542918ad60c0a087c4b1019303241848ac5021e032414882c1155a24a4638429193f20a44538810f1542032449491088523043c0648c0d145d0a3e449816e821f043c55680c906120adc0ea8acb002236d4562410f81920c24565828f145e043c33e8920851f21142e185c9056e54b2145c991129a2bf213fd0770521085e44090f10f4603620efc453059e393403f807b165d033e1b98ecc805b44cc82c402985c636dc8b78ff2802f17c401380291596005c01680c9021e19f407d90dd0bad014e1af8090807f079c1d18c9a805b00a40164017804e00a400b80530e021c145648f6b158a236450a4029804e2d24307802917ae2cac116803f00a619ec70b8d7b0e0a32c431c403f80522d24595860f004e00fc29c925f03d2079413f828b0fd219fc0528ac9172a04f41cf4053804e014c2a880c8805b009c5658ac914e222b400bc1df005a058c2b780cf0cf6005c1d840e18e0a085a067c0e103be00b40b1856f0676009c64c80071d7a033c5649017231e444c5b140e183be009c517828f1d4e0382067c0cf002e558406683328adf326411645518e1e014a070c0270aa100fe0148bd70d7100b6013802d01f600fc0878ac8807f00b43a1802703be28bc8c7834713f200fc3f387e90cfe1a04ab080af262204cc5238bd7236500fe01381df145e0a3c407803f01f61d0c339942d15961fd4787402d804e077c517828f0be215bc01681e516922b2c2eb80e11591175e01383ef2ad915be013867b0aa303840038ac8851f032450a83451591077e19d802701c22b24064870f104e001c33d8403051e043c6fa889281c3203c01384b08053148c0138aa1002229c42a887e90cf61a9c55b8007159216ec0708a2f00522a0c5e786f11589038686c91f3062d00a601385510cf6001c5648aa114e216ec23d85f10afa15440148b490eea077c0138a71016202ec07089f88aa300a429ccb49004e29c40088aa10ce62d940648a15145e2b241a28dd081c308b43f4867f01c2171405785d70b4914362a8861d0cb1135e3f58e1f226512c656284b115921bdc39b44b1955a2b140848ac914e22a84a738d870dd21bf455b8a15042f0514594413f8cf64dea084cac9158a2a840848f6b042e12c42868aad056e29c45658eb11ffe2a4c9ef8b6f0cfa03ec09f44b1a8d62b2210bc10915962b245628aa129fe085c2dd8a70842f2b2c3ab8aad0cfa1d0c7b58ac9154229c4467813f8dd21bf450a90dd0961042626b82f514ba22545648ac5154204242868aad002229c42dd853921b2597c30981631b0e2adc33d813f0ade2dbc2018216827f04fc98e456f8d5e12249db4539955a1dcc2468aef1b0e2ada286ca7115922b1437b94e71541142e310863e8213135c5648ac515420424272caad15fe29c226bcac91542463c53891dd159112e63888c728963463c8ee4499a06a216a249d5e92c560cca21aca05143e35dc51b43cf80321a2c27243b1819a1fb207ac0cb1126477c1d8849b0196075405f801101923e942988707206639cc07a82c90162201c20a43b18196001c0cac7070a6103d626180c91eee001c0ea801100b22a3456185fb17b6008c0ca878101ea1edc1e7835719ea2c5c29987e716690656064820110d9032e05f80c901961ba4383800706420754261903309360ec420a8435131a25244e68a0f154e0f9c5468ab10ec616f43338499032206549b68c05166510d66958aa310121e248e743b1a0663e1421a861f19061424544432187b6) (ReplayFast.packedGroup 6 0x8b409980ae86ef0b8c103924306a6309c7188aed06310c0e7a68843152108d665a8a20825b107c1cd83991d4604dc0968b151dca2174444826103024ecc4308b1500ca1a2428f85230fda44cc238830306720ccc2e592df046a133a184c26904c204dc09684ef00c90c0e19c833306be020217cd2591e6d06767858a8081173ce471e40878d061e7464b40858dbe06742e3404b80c6244a024c49b1b59010e175846c803f006c00f8e670085006e025899d0092274400d86a31341012e02589b5010e022c17c89bc8097012c02489d100362684184836d06ee26944ce8007137202144de404b8036268402489d10606454c2d689bd010e022c18489b500961982184c01b1342012474989d08607006c4d0804906c2274217cc04b128d0a960088af084af44cc035c4a71aa901a638881e7062e1fa4635810680cf01d403240538662014c19c404d828a373a024c9bd009247744d8404b8c3618946524049937a15bc4e682a5135a0d044d2834d133a006c4d0806b00d2019c026804900960c0c12b89b51b6e081c61286f105f1095e12b8303937a021c0458ca5060614044da4303854a26b41a089a5069a267400d89a100d601a4033804d0092012c6db82070722309217dc1e705bd0a964de89cd002226c42dd82a5119d0be684e8781003626843c2878913922714341870b18650a9600d89a10dee1bc44e080e11389042e3888de48037006c085422185d64afa044c2e318dd02160088fef1361006e04289d50442276465289bd010e022c00d87810cb62c8a00dc06700d2012c0358049009a006c6128089139908860338069009601ac024804d003630944e686f321590226379909c810b006c04289b5137a022400389b88113021c04585f50c36197a042c9cd00ce01a4025806b0092013400d8c250de6021485689d8810b26f44328ca50bea20d404289cd00ce01a4025806b009201347948f331279021604283571349021604289cd04422704386806700d2012c0358049009a006c61286f3054a070c4e6808901161f143e1874320ca02aa152c9cd04422704386806700d2012c0358049009a006c61286f31eaa0cec415422180ce01a4025806b0092013400d8d83184907be1728cfb246206bc108807f05520c8a042c9bd108a021c04585ad0a72198c013849a8037006c15289d105f2269404287e9009601ac02680690092019c4a28213010e022c4e690a305f627040d987011ff207ac357806300be07bc4ea80a5246e0c0c4dc85f113b20c244de41ef83de26b417c8220860722243e342fb877e0a960f782f9134a084c3fa89cd0dfa52520f7c9cd05f2269415289d10fea07bc46c42a585f226940f780850fd61fa4025806b009a01a402480670036251417d89cd0156426c38082a5013a26d2152c2a5111a223c4ec830313a90a96044808b05490bee1098d9b139a1be44e08ba50c7d0a9615287be85f30b8c04242a58e861d143a389c113aa1c045d841ef810a07bc04282a513a20cf44d682f9111e0bec4ea42f9810a0a944e8833b009601ac02680690092019c00d8945104e47e449e89cd01561d142fb42a5868a07be17189a4810b112404289d100960134033806900d6012449e86fb0fe2175a042c04b009a019c034806b0092112449e82f9038602140f78f5484430e5c4d24085809601ac02680690092019c00d8945089224f4044808b010a1ba44e680ab0e8a1efa042c04b009a019c034806b0092112449e808503df1be44e640858676112417c81c304260224042822103ea0a94343868503de23f45c042a5867611241098e6b182626741a18349134a0a944d644498c72112417c465b936218646f544498e0619ec0e182130116196c4e889b1017e112443289b5194a45ac4de465b939a1c0c33d86fd0112021437181f5044118e610984a5094e273431f863913a118fe4d889b5010e022c05f8865194a26f42f9861b0b5e196a31cc2f903861bf404480851eaa088419d834b03ea26b45b1833084af095c4de43039c7e26f217cc2f9134a0c0c4e889cd0fea04c22fbc08901161ba43df4551911202fa17dc343133a0f1c4da89bd136216bc17d439787760cf41cb44e98cf640b217cc2f9077f2744181c01b139a012c035804d00d2012403389450156022404587c1213a1d0c3a286e9203e270217cc04b009a019c034806b00920be449e830313aa1fbcaeb8b8e85f30c0c4ea95d7241a0be484443038606575c37f430386760d2c18b83db135901767ac8846803701744ea830300360efc274855113a21fbc2ebc9bd0ade233a2a8c3690ca220ac29cc5ad137a276467386250b8626d2274c53909d2274229cc6fd13990efe02e89d5135a0efc4e887ef069623644e643bf80ba2754044806b00d2019c02680490116012c4e684e9077e42bc49e43bf80ba275400d8213077e26f2274c05d13aa006c4e689bd04261be44e083bfa1aa2674023869d136a16dc4d882fb8c023eca00dc05d13aa0224035806900ce0134024808b0096273400d893d0eae1be43e2401b803601744ea89a50ff60c0c34182fb07461acc3a180fb1eba26e217dc2fb139a006c18186830112022c1df86b30f021d0c3e043bf80360c0c34186b301f63d243a042fb934a01744ea83030d06022404384e90dc20efc17d44e980360c0c3418ef4877f1a0c1818f190036)) (q (ReplayFast.packedGroup 6 0x28ac25d8ad9156629b454e89450c0e3f7449e4945804e2a3c2b084511566199c4b389cf14220dc44fa493d95a2267c26544bb911638545d0840b291a150c2a384ba9273222c42f879702c60ada498cde91ed10f8e0b183e3063124a65ab8d3484a7094c128802e924b4d3c918423993d2186c4f541b5ac3a008a0bec35705be223c0be82390369109621287a30a5d1a9e17686a692430e8415480f69203033407691c291e3008cad583f711e11d963c087890d8e0322212d57d08491d8e3b189010ec924663a28a50921f033419c490b8cfe558418a48f18ffe28623dbc41b22922d2a357c6830f3e1d0215fc2bf14f91956323800f25b2220a31ec655288d14be21089388a4b27dc2e08d488a0b19f497b86b689c73d4c40c42958326227213bc80f0c7a20620bbc68b0e7d054629286af288d0006378800110721e24404852f10d900064048d2d0de20a5448581770f6e23c43e287ef10721e247128dfd1d96211c0a882770a0a173c395800109c5242e41c8789101221ba14ac7890f7a0a546754079815601e2484c67f0d02030a483c7811d4e303a47ec07f06b22d8c57b48cd85d6233400748e98cfe1fb2466c41901ed01e603c8aba9177039c9029296916f1e347d14755845a04f42f647538eaa1d4c39448b3953a29fcae7861b004e2a3a457c1e1218110be1dc842e915b3fac3878908914f3b2453348a58ff61ca226fc7bf0e510a2e968844e8037006c145402f803600bc26f4401805e006c200475980361d62002c02f00360012450c02f0036418a12dc01b04b507ee00d81fa913f006c4534483803600bc24140d7805e006c06b489d805e006c5bc44cb803600bc2654899805e006c49843c380360f0a095c01b005e04aa416c02f201503e6017801b01f1205e0179072902700bc44e4807805e22823fdc02f11311f16017801b15f51efe00d802f11751ede017801b114901b6017801b00d91d8e00d88b680a3006c0284737803622ca395c01b113d1ca600d88ae8df3006c66d46e1941628242848a0e8da7293c6ab8a4a8d93275c06443cf92b214641e74673866a19cc19846a7866a2d04198469d830a4882339c4230049196e3a0854322710ba601383db11160ba231fd1bf2a8918e61b2806886070c0c5e145f78dfa175e37a8ab08b4b041c2d2403187b6424c0188bac8b6b203c6ca45a581860c62150c2a11d351656530861b14c5164e7a6884a847f08fc53e453f901e205c31e8a0f121e2a9a27ec80f15a21bfa22bca030dfa29f21f0c01107c2280c46c8a7c87c300444d1942b1ca22802019c7431d6100c622b8289212500be01889610066261401789810e0a13f2017c98d12e200bc4c883e112ba16fc9714539894e1c2c1ac937b1616345c631451586b2346a27ec033130a19ec4b8802f13220f844ae85bf006225840088bbf102a259419d8de487c300c44b089710066261401a83e0806300bc4c880310dfa263223bccb30dc50f860178991003a14e44ba403192e200bc4c88d21006226640178991006626141f0834f068a0d2c4ae896512da14542cc897907e2382c4be43e192e200440178991102e16ec4be403188ee25941f08961006225d44b8802f132200cc4c284fd12fa16ec280890f13011406253867b0c9e1c0c3d386e326a234ba27ec02f132216d41a5841112d911de1f0803112ea00bc4c88033130a0bd436743e180662614018901112e900d63858bd4806325c40178991003a14fa017c02f12da00cc4c2870712fa00c40138651111a25e44b28971228a11dc4ae403189fa25d44be89990c4a202c01a921112e100be4b884270066261438384fd12ea00bc018897d0b5e14044b290d506ae25741f08961160a44a4147450192e200cc4c280311256419c4ae44fd80662614097c5c30e0e13f409740338a0225d42ca80331b8200cc4c0859312c21bbc2d2833b06ae36e44b245a5806614044ba85950c5d164e2c98033802226444c6803312ba175c58640338066266428089750b4a25843958345069625946a9896c8b4b2634378850112ea1714019899928560cec0738661226616946b7895718a9015e1e282e5224e4c5462a40338c7214044ba85f701ce196c3f591330cc2258437a80570c7e0cec19a81a50a0225d4899803319d6150c2a5898916e24c12330c35f1001196e2fb850112ea1714579849f0946033431f896106be4a8c5b18d6e8c7f18e42fb850112ea015c19d834b1fe62d8c4b6463992fa16ec4b845f792ba175c586898c8baf17044be45b5869e16d22cac98d12fa16544c88d8712e116562eb8595130226644048033006a30fc28089750dd21bbc4b083611b11175e2ca8981004e22244bc899512fa112c4c645c7966a09a4b6945958b2a25942e38999004e22244468979132a25f4769896c8b8f20242c98961006600d42e345958b2a25f22e3c98d0f121b222dac59912b916564b8870d0b2625842808975005e00c4483895d0b7a16541b483e112d916562808f2912e9164e2808c3b12e915be11e95048a7f161429c400983ce002435c45018a0225e42b3880d006200d42ca861b12f914064068031006a009c4cc8501132225f42da85928a7316c474445018d76001a267c7030cf6129c61486e3099e32040d7853f22663772224c3570fd61f9c3928c1f23850efe52f85f314e90e5e87a8a608267) (q (ReplayFast.packedGroup 6 0x1122069c0d700ae2a44444885b0be20bd47e78623161e0e5a018c0d700ae2a4444480b3006224dc0b380d31a022d5c5b68581042d034e06b80310982015c5488889126e217461b877103bd00c60598a0500922a1c06b8057152200c466a8a1e806300c41744057951a035c0248a87108a1fdc3ab80d3093605f450f8057061505f6422849b14c22a340248a8702fa0c0c70d417d83c6035c0698a8d016628140248a870d8a1e746c18a8881a721145468a85016628140248a4d058a05f4181832113d2034c4c7901d143e0e8c1f882e507360e64299970706390c8654680b3140a0124543875706421e046914321908a126c0be83030fb229340f18a8d00922a1c3ab87f702e62a140598a0521b61a4c50f81c305ca0dbc8dd831b062e01840588c531a521a2c2e341e3918a05f65468049150e1d5c4778a8480af0da44468bc7224e015c34e86c482e702cc0248ef71519035e54280d714c100c6447836907b600c48d1815f186d035e06b804918b1054e2e1954a81af035c06481530c1605cca9f838082e7182c0118357151a05cc526817d231505ce4f480b3198228120a9c0c9151a01240598ef701ae2a1c3fe8a05126a287c2e18b93149a054c4f4817303c62a220b9c2c50f123cb43ad892b185e19b49b687c302e60ee440b41538b862e4c5268a8d019202cc5028049150e0f1c1b18a8910121e2421a936f1b162a2a06bcfa514e603240248a8706e62a2406b846f1521035e4058049150e1ff4059880f01ae0c84295843481af2a2454680b3140a0124543880b126a035c50f860b1f4e054a06bc7891016035a1b9c0c914e6202c0248a870ffa02cc502906713d211fc19d835d06ae293450f800306e6074401180d1151a0bac26a83f1134e0ce226ac0b3127111fe83389e90e0e0324539880b1f4a02cc5028049150e209c1b980d108fe2a345ce8a4d0692135430582eb143e0cd40e889a689ab3664526447f81660124449837f81922fac0658bec86e7032482b8a7281672a340598a8506e603241b086791d262a2c71a8a7286e702cc0fdc709160902ce54480b31a3a02cc54680c90f1220245428a610d4627a40fd8a4d00922a1c10989351132287c3058c7483f702cc1b98713231502ce24d80b314c107be4059084816702cc35189e881672a140f78a1f09aa2a44305836d016605bc7be80d591123f62059c1ef143e0db406a80b309aa2a440f78a1f0b0a3e944448d3e81672a245468049150e07bc50f837f06da02cc06ace9314e502ce37586670ffa24d42af880d1cae33c48188fc3171611fc05880b30172035468481fb038633ba26ac1ef143e0dfc0248a87181a170c5398a8d09aa2a2437587570ffa2ddc67881c3016255aa26ac4d500922a1c3fe8087118a017226ac049150e1ff406490f7151911be2848a8c86ff16b460641ef83de16f454241ef8e2607bc548837f06e6462a1bfca4d00922a1c109893511322a120f7c0bb00922a1c3fe8d3d0afe29cc3ed8e9306e636ac1dd8a4c80931a6c0248a4d111e298424d81ef06fe0dcc7438a1f0a1e3a4c4f48d3d14e50dfe34d8049149a223405f424b88de181a0f7c049149a07bc1b48f290d360124526888f152222340648a731f4a202c065870d0c72079c1eb91cf1e3e02aa0f7c0230d360124526888f09362a4465b8a1e820b2c0c35884d9020a324c3be41058d62136426a876b20f901261bf810501922a140248a1f2c7227a4530869b1112126c1258a05151a2a44617866d1b0a0e8c1d583f10c32008c9d981ee86ff04140648a610d36222424d8a8d1522342c545424b8092287c386810501922a1434d88891522109c606836d03ce170c5308a730496131c35a93af0162260a024c69b020a03244448a91084e01243ee8a6111a60dfa024c69b020a03244448049152119ae340867b121504160828865084e224c34d4293931644ba125c1e70e1e0db4123824b054644b467d4105884e2a14082860b1f4e2d44149842710ca0ed2082c865084e04141dacc3b02b904164328a1f084e0574539880b10ca3e94542868f042624fc46989e9067e06642d68a61197a35441da81050bfe15a4335469b85aa1a6c05f455b8152156a34dd05f13d21a6c44183f1151a2a147e08a4d05aa24e63368a048d371a6c33d870120ee09fc16a96bd1f8a287c4f490e514e603647388ff908f60ed4530478b8936212a34dca890d362a2c7e08a4d05aa28143c58023151a253c6678a908f17370416a8a051f822934546869b244a0fc438696bd1fc2287a34dcfc10cfa1dec06282d50c463f94212869b244221f40c4818517ba32e438691a6884b0e54212477b8cfa1c043bd8e148d37220434d8738842f13046ce8411042d1dee13f8ba08eeb000c011460789524ee2295ca8f058f3b0c1638527080a1e2a212cfe510fe109444144bb92b60a0a1d9c2e522290a2603f807b0c8d068e445885d10be068c8cd83b305122f5c3ba81df82be104426d835903bd0a2644584bb051100be3c3802e876730b494b83b28347222c42e885f0976068a144c0270511068e20881a2851325ac42e41a39116136c0d183511455068e44584db0a4e068c5548bd70eea057c22983592939068e55987430d1e39bc3bd82890a56181c0d183712d69181eb73902b110912ee445885f0be221743a18b8d0f2e2aa40a4815f1272) (ReplayFast.packedGroup 6 0xbf660d8ffc82eb151c19a818b00e1027610b83c10b860bf43868d89153e234c1ab89f7145a29bc1f2847b013a126c4a0409d8e1a15ac0ba867b01390f9610b83c10b860bf438688d30d52362497f8a9f099e40dc003854f0936320c32f43c187820d5c5168361042e234c4fb8acb1502202c0088a6f153e3544001849b07de29121e0c217078209bc38691868783085c5658a811016364ca0b830b83aa21b217ec0cf017d09ee70391c2842f085c0138b9b14b609ec86489f70c9a2a7c24d8d8514dd09ee13d8217004e36241b18357145a126c771427b804e458c01842178e0e1c4c13d888d06ba18bc0b3c2fd042e059a17ec411111a489213dc707156a1c3456187131426296c13d870706160bf440f8a5b0e26284c3868aab0ae60c6c5168d150ae6009c6df821106d337a4624431b804e0b8c58b83c119f60c6c1b48161083636fc5ee82110f3242821e0cb170fce14cc1cb923110f21d0439d851b0efd0e5e0d7821086d31f9c171802719f60c6c0b094932da60fac8da87a30502389c39f430b8616296c3838ab50e1a2b0c389827b14250c2e17e881f0e0e1c4c386830b162e44cc2b683690f4a21dc43c87a3124a3eda1b4c7130e0e1c3458b87e70642396c29981dd0e824b1439d432188363e62185ca5b0e26284c516833d0e1a2aaca9182fd103e2b0c68a89a71b7d0bf6389870d05fa170c610862329610bf67e78a81153e27dc2db80270d52123a13dcabd20f615e211cd0ab08a1078e03d841f01ed03ae33f856d1bf5021e0758fa507de08e4003870103c621146b680870c320d7413d8207088a0474afa427b81d602fc11c40eb850a00440f1827b01d508e60f180eb050a004411c80c904f7009c48f423983c608e49f941e38c32021c0b38fa5000e078c137c0e1017d078e043861902ce03247d283ef0046078c11a82852be64fca037c44500dd078e1428619010e059c7d28011019220c4422827b020e09bc9f987571d56078a13dc0070d060fbc0508bb91ab203ec38090450d6108e64328fa5189a08e443280eb101629d48f68fd0847321947d28097108a03d4a7041e3810e211430c81e3004e021c04b80ca83c7001c01383ef06d21a0c0508107062e0bf40ec80ca814309ec6ac40878142230404341a78cfa1c043ce93b31fbe3ba492c873913261d049728b6124d102ce21180fe810f078c190830b01421b4c04381a701660d24b1c82388167078c05080b306163e943698087034e0a141628397049210b21cbcfa50c320fc49d9934b110e1e9400786a12149078e05080310da620d40f143218da602840188835108a30c40f180a11f4a0a140438a7506161b4c0d38249058a263cb1c89e6861702841428031106a3be43fb8757108e028446040b381660a1615f8a9a816702844608011194203aa043c0a1006220d404381d701663be438780110616186c2b3880d064208d41b681e7242e0a142d680eb0cde1f9416b831b016223041f243218da60284018830b0c362a6c04380b31df200443878835127e0c841e0437382ae1e62190c5ad0cfa0314358847b118234dc2ca430b810e02840598ef90e1e00c441a86d3108a30c4185867d018a43740f1430b814200c453a8a7d00223b1c07542858cfa031435940b3814200c441a86d3108a02cc3d88b090469091e1238d0e84930e8c1d58d0f0046091e20d8b4b1a4e2f72059c2470386021c0eb80a1006202cc30d85831535091e1b680a1006220d436980b30c362a6c12383a307560c5c1728022848f1d5c97340b394ea021c34788450165021e05082470492021c77c424983ce0922043c0a100620a142e78fa5010e26fc0754285848e02847d2808701d602ac422830b03ce0a12185c24701423e9404380eb0156211412482859df241ec334883284931c245d58be9098e3202123c0a11f4a021c01888350da621143d883c10469028601380a1108a224a115d24f2a89078e6d6823483af2a5c0ef8a78834f281c0ef8a028143069c05086d30046004429b41a781420fbc30c8fa5110621fc20f86550f4603ac0d38b011535069e42281df08bd03ae54c81df14f5028605086190e86069c54d87470eae2a6454a867d104e209435986b101d619f40f18027000e057425981d683c7186411541a78da60afc3a381df034e078a115cfa510fe4bdc3d18e1083c7008c0088e0117b5077e312861b0192009c01841a78c3229ec075c3ef1f4a220c43f841f0f461952050c0a11f4a18640f1870701d5028636981a703be008c01380310bea186c30c82bf106e1d1c3ab8a7b1df21dec38788650dd2280c21280a12415069e0d381df03c70fbc7d241df8c320e520d3c6d30c32008c0d38fa501d61c0493093c51529069e01180110da629d40138031199216520bec4a91d2105ce1ac8145040e4dc2069c35f2ac20cd2059ca8114ee29f429d844b1e11015e07181a68093091c14282488063012454380b3140a05cc5468031149a0b1402b8a8b015636ba02bc0d700ae2a4444480d310be30dc0b1817d1a1e287a0bec0571522035c44480d310be30dc0ac885d0e8602cc5028031149a05cc0248a8703a20cf465683a51696008a069c0b3140a00c45268057152205cc0248a870746034c3a1876f21b2287c0e8833d1959034e05980d700ae2a44444804904562db42c080d3143e43cc58b86231bd2)))) (q (q (ReplayFast.packedGroup 6 0x21c0378247111a0f1c0138031106a033c30087f9108e5b4472087430e021a84171879317b9091e037808701160d8c0138031106a033c5d091f91eb223ba08cc3c706c621dc9108fc50daa4d8205fc08701160d8c03780cf0c021fe405f879d0f4e14bc24982e305d653ca082cf590a6e041205fc06f017e10445b08087019e18043fc8118817f221c037408b810e01bc05f81f1043a022c0ea888d110907c660b8c54811701bc04380bf03e2009c067821d16c2022a10ec7a70f52347c297800f1ce24d44899805b176616aa0f8c5e118aa07c429787a703a907c61ab82e318762f74918823d1b8d075629781a79c9612bc8998c230b5504763ce8b552766392c8994119804e00c441a8f83034e5b4205fc08700de009c0188835019e18043fc90c71b92211c1d18743017e178467d82470e463e0c3ce9052817f1fe4067860100de021c8638027006220d442387431b920e8c42287b1023a39042258361129652444c584e8810f07c40438119104201bc05f81d502ce009c0188835019e18043fc96d11b9204741d1824683e3021c08c882103aa02fc0378027006207c41718e991b920e8c18c83cd2386429411541f1810e0464410806f017e07540b380270062033c300811d804e1fe46e48e4107460bac20d8eef1695046603780bf03aa059c0138031106a033c30087f9108a047419d835706c2046416491c51b5a3bac20d922482330d5c03780bf02ce046208ec06f03e2108405f81d502ce033c30087f923aa209c386811905c633d408e8397138619cc10bc449162d07c603780bf03aa059c8ea88270e1a046417181f083ab17240434167911a47540b3408780de009c0188dc900de02fc41780270062033c4228087023a524422587b0823b009c01882490239021e037882f0746021c03780270062158406786010ff207548a283bb043907560ea85bd1b0a15fc55f8a1883ab04042d78cf10162343c48640218b5e3f9c010846322d502fe03785c3105e02fc0138031019e18043fc884517c604641ab8c21023a09244e18b170636425c899411980de009c01880cf0232047652b844b14a1046603780270062033c30087f9106a3ac44258dad27b65242082c60107da295a05fc8d300de009c01880cf017e1c347948b9b06ae338c4f140bf80de033c08280bf0b5a16f449f83e713de27741648ccf13e10416037802704f200c205fc0cf00de009c01885610c021fe442280bf1876011c38685c302321f9c6b38104823301bc20d82eb004e00c44a88cb10e9e19fc62a80ed06720aa4243894a817f033c213806f004e022e30087f91c8101be0678217010e09fc037808b017e0324739884503aa18043fc93eb10da031433e878120e2212c7da8dad0746008c82d8c6705d62e64751835d17d60984054846b169d02fe0648e73108a075430087f91996017443687810c021fe471e884b1f6a36b43a183a30046416c63382eb1d460d745f5822104ce0e6c47082108117032410b806f108a0754091406f80de211410b80cf0c02032413f811d0e022fb4045835d04421b4436a820d17d60fbc01887f9196202a423a8e391d61022e06780c90e02085c422860104fe04745f683ef03aa1fe4045406f819e1804064821704fe047442281d50ff2046405f806f0117022c3d84119908a033c064821704fe180408e835d105616b405f806f06fe00c4068893314fa04643ab8a76823b21141b082070872224c08e8145191d047601580230e120474338427f908a09fc179816f051e490c384843b06ed09fe42280f5042e03247398357010e0be4387827f1bc90be610b80cf108a14ec06481d529ea0fc42964217842e0d5c74982f3908a03d210bcc3b019e032442281d50c021fe4425821705e63eec4499099004645c49044217908a085a179c0cf108a001c01880bf199645146a642cf8c3e473a13fc8450cfa24ea0cec0691bda12341eb40cf833a09fc05f970b108a0b5406788928593009c1d3427f804e09fc510819d0e1a43345cd8fb9149d09fe0ce96390e1a211413f80f50a62033e07080ce84ff067438680270ca200c45278279849237220ceca95033a001c13c419d952a067413cc8c115361d5c8668cdc833b2114013819d042f170c47c419d908a009c03780c882f31b14446835d072a08845f5854b1ff5033e00380310bf6033c550888d0e1a37043289436819f2a5c432901b101202fc0678087239d033e2c28c89019d027610b809d0b862a7c47c80070829035e33382f326da21b4437863108021efc73a82c511e605e204ec0d7042e2b2c04e806f87de01bc07a8bec81af085c5658a8110162b0c0ea8a6f01ae067413f871304f200dc55a82cf09220284436427f842e2b2c540880b15860754537809d01ea28b413f89f701760b2410b8a6f04fe27dc54095470b662b2c0ce880b0b16124438380a11502085c565819d10160c2a13fc2f904fe085c561809d15962aac6cd83759cfa2ad217cc27f06ea085c07a8acb1502202c00881f50442542a13fc217159606745408a5b042e035c565880b03aa027484287ad10e229143c08d9301560fc433c82eb17ee1c1c34180f5014247c425082f901260e4c0cdc137073502863c0891d0155025e8df8d0480df0fbc0038361012e01bc1038709087211b4341819b01421554449818904fe00321e0c6831961) (ReplayFast.packedGroup 6 0x3b841cd82d1241e4b2c56684c7099a1564294803d09de00e22e4c5c90191171e1dd87df00860f341f78031019220ec1b082eb0b8d156643083d3259644b4907855909d6131c29445c9907653d22e3c12306650f36444849909b9010e1b083ef0062010c61d82071f5a36fc1f880c9135e16dc52f43bb813a01bc1dd8a6514d61d5c1f78031106a1a421ddc09d00de39ec52483ef006220d400882eb0f1601bc1d183bb079a286a2dfc361019216fc54b8a99216a275a2dfc0310192187c2df8a6913ae299a2dfc0c90062187c055860b107616ce70785b28b6f01bc04e82eb0c1600c42b0814720ce04bc9f085b706c24c3406889331f3a29d42deca1d077e273a2dbc0ab0f5a36ca0a3c2eb0cf61c047b381468b67158454b8a25155e17cc4e789ef11a62a5c2b085f3139e27bc5588aa321461a8c50544dd9112253a212c02314850fd60648ac887db138426e88a484f30b8c5be42298d16350a098c2eb19622d54343868510a203b460a8338806300c45478131149a0fd450f83ed06760d2c1a68a0513d216cc1718011026210940188a8f119e1ba41148279242908a60188229151d16ce0988a4d00622a3c1fa8a1f084a079c54387f10452233a2cac35505c6436409491e88b27083475d913317a2030a2a3c3f7003a194c84245038d0219ec484956106aa09ea236c5990a5e039c32081a486cb0b941aa841b02522d2c3cc8332862f128c007416b88164eca098c46d151a00c45478365143e1fd40b58131140905ae2818a89062e05ac53985411526151c2c9800d1515164e0188e77151d15068cd8c5482d70c5c2818a890b0a05ac32243178a062a240188a8f06ca287c2988a930a8229cc18b8345140a140c544802b1f4e2a142c1cc0307e2155e0a291d88aab0a8422645478a062a2430c85311f4a150618b850315120d9450f8031151e0cec1a28347140a27a410380e710024e54899935b0b550c5e0188a8f06ca287c3fa83168a63222c8cd8c2b0d55003634182071e1a2d8c8ec800d019a03bc56b93768a5b0f2c445840b224e22045ae92208a572b4c586451b91161da45c68b5716da1234282450394c200c45478a850a06539a288c88b273111b62368a908a1f2b4c284c011119d11fe17183510b322f0422680ef20e90d9623f8031151e0d9454485038de22a321b2c365151913a61a8967489ab44cc134914e8967055c07842e78a9655f432541e3830a078a0b5c031151e05ac0f88ad309660fb40b581f100622a3c19d82e7140a081c20a8a4d07ea0d3426a8a1f13d214bc43e82e30a8e13a468c80d2882b104444588dd03120be2173c031151e0d2c1a2834f149a287c4f4841111160be41718e5282d700c454782e7040e28141f6816b06962a446ed8a4c85cf2a340188a8f05ce29346ed80891522522c50f816b082a50aa173c031151e0fd450f82e307da0cec1a5834d09aa4bb419a8557140a27a407387a709d20b9c06944e98d0a4e2425586e687db2a1401883ed151d0c8e1718683190a44cc10682691e1a0c8a259c4b3152113661aa8bef2e0e45b226ac031151e0d2c1a08a052486287a267c2eb06460dce1b983a088130d6c175849286130acc0c5854b001d019e13382610612003c275850300cd101e203840888df1014237436580622a3c1b2822889835c1c9b9436580622a3c37e8a05033b0d940ce44b382d62ff2237cbc122e61e64588446d80622a3c0b587ef062f298440a8031151e16ec542417b86a20b8c5b1844d20ea05ec5af416b80622a3c542816b140a0c5c54386fb08dd112656988ce862f00c4547816b140a0d2c5268a8508da0c5c1d183c514c21fbc3008592862f11b40188a8f02d62814171834b149a0d3c4f48a8506761fbc422844906320c5c09480b11212078431e8a610b4a122c620848f8052039c4b4859926b644cc7c085aa82d711b42478a8703ce00c45478a8514c216ec422849b06760b8c2598a4d069a27a413c816b242912ce0f38c9b074600c454787ef1d0e164a247c031151e1a3c114847f80622a3c542846fa9ce2982236c46d143d015e0cf805688db00c4547834713d20d145028a6108de00c454787ef150a16eca7386e917aa11b4544446f94c200c45478345140a0d045268a8508de2a240158fb5146d11be5308031151e29cc2d887ef08db2c3454644638e22079c13c8de488bf2b4c5fe444980622a3c2dd8a60888b0e641d083d50f3110e617582ad0562190c1cc8373067110d61b98398882b00c454786fd082a2812212ca8500622a3c56985c1023e27a21fac3f5150910560188a8f0de208a45448f4314c22efc4f443f580622a3c1a083eda3ba29821f2c2bd00d9045e5438027155903061b880c1022d0e9e178969a8727129c89985aa87172a747578aba86ff1c0c33d84a7226603bc07684891a7611e218dd48b15f2578a036c06d274d0c2e1718b5485f30fd463b42f386763794147cc3d071509fe244810684f324249d742478f4a315208fcb070cc244ca08cc7f30b7e1502082c7f50295033e5c88449023d02fe69886a681171a1c34280c30f75021e288857a80df01bc0138031106a033c3fc808701160d8c05f81190836104443d802323f2228c0824119810e022c03780bf02320d8c0138031106a033c12382eb1b7e124c199820d0a8e150cab08fdf0d0a38e447742478116)) (q (ReplayFast.packedGroup 6 0x203c050842b07e9028605f870703be161440580b70142162a045c7e90115048e86a802706ae06549f3830b014902fe05f8357024600f4079875081af07c410e81d5110d02fe54d80d7017e032401e8023107a293c1fb8147140e054c54a9219153253d4341812301e60e143928a2082a702fc06480d7007a008c52783f7107a53d454d91f90e0202fc06480d714ea202c01e8023149e0fdc41e814711260bbc1f440d7807a008c52780bf0192035c54b880902a5035e01e8023149e02fc06483f70246051c5038349174e28841d2842d058a2a6a05fc03d0046051c503812301e6293c531806f013a222441380d70e1a1c1c54a838514420b8c13c80bf183d035e531806f01ae02720a9d01b2241051e0a38e93024603cc01e836d0ea1051e0a3815302bb347404e414782ba00f401180c9107a051c527415d83f629d4064880b007a008c52783f7107a2a6c33c83e8824727ac3518122828f0fdca7a41238246051c0ae41238246288450383e7149e00f401190810191048e4f590d502ba051c54b83e7149e00f4091802282bb02740a9c06f14c5051eab189ea826f0e94617412385560322074c35701af222431740c5836209ca049ca490be6293a048c0f70f32021602f8157282101d60db83731d6d010e33d8cb0807b0fbc01e809d00de021402180d71435010e062809107de024c03a836900860bac1ab90a504f2493c2ad8c1e81af0274018849b22a1031606b803d010a0fbc0218031084e0274037883514d603141ab8a1b1612057453240c58e0e109c8c3409186c6304c06b803d013a0fbc03a806f14be00c404e806f14ce3a14064408587de024c03a836901ae00f404e806f008629241ae822117d60214ab086890122020406284c281230fbc049807506d200f404e806f14920d745f580852ac20bac34487ed08e211d4729840501ae102456b8fdf0e723cdc29086450a99021601e809d00de29241ae8beb07de01d40188835002202449b983a30f1501d606b803d013a01bc03a8085149101d6213803d013a035c064806f07de126c03a803d02a6035e01e809d00de0fbc0bc849b149201bc0188835002236b442582491435024e01e809d00de29ac1f7806f14c629a46038030810b0d7404e806f025e3ca426140759c5e286a01ec03d00ea02ac462860b00860fbc1758085186a48f404983ef1f7a03240a38604810b00f403a80ab118a0fbc04284dd01923e94302408580ea00f41f782eb010a035c049c8890836220404981e32441035e2db80c8812722241ca408587de440a03ac3ef007a2c3c163860b008600c41bd80750246021404990c9026e1b1c0648fa52802035c53583e714522a6c5f98a7c81af035c074892d03e6299a074c5f31be641c43c480e881af20ec54a8f03140e2a5c80d80d6826f0fbc01883f1083603247d2940118d902de3d6892681270fbc04984170871024e021803d0f020fbc1b480850422024c1f8841b01923e94439409385d60ce41f784390086048c8648047010a00f41758091088a42841cd8733016e4b2c3f680a91e2a11ac22e90eb2afa20841ca408582460fbc01e8b0f0c1600c404280c920ce4f8404980d112663e7453a85bd14bd024e163812305d62d5434183ef007a37a419280850c8a419c049879f0086011c19983390dba276c4108499062a4b2c28f8523250d024e17591f10dbe024c250813701520e6c0c683d503510216341879d0109028624880a0864b1a0c0918419082e07f2091c70702450c567738c3685cf11c436b80a90671048e1f7803d161e182c021803102461a2c34482e71112207c0648315016e55841f889af14ea297c1df900485cf048c344868b0fce010c30583ef05d63f3c24c85f1117a0b9cb09832507360f541974325807a0fbc587860b00620fc420d8325019220a44d78c89200a297a197c49907de184c28f804302461f9c34586890c1601d47e788bd05ce03446438047007a4f8433286e9161e0b1c1758445016e1ccc411888109a250042488d6b2e061d9436042e789320bac0578159162a1e5c3098389071e2db419c873d08720842091c04307de00f401882eb0fda37a409191c3103e126417383f108361722173c2eb067202041088b1504ce4502091c3ef007a37a4054847108d6048c05b836310464bfc40f924f09a2126403e902282470fbc01e8de9015210640918fcf249d02de02183ef05d6111405b82670421048e1f780311112032441d803d024507ce5248a011436299452f81d1090501d601e860b00860fbc175923d115a1f2c5cc867d0ed2207c3808081066a02a423a846b08c900f6305804307de00f403a870d0f9501d603a8d6509b901d616383b5007b182c02183ef006204bc01e88c50156137406490790c3e16cc61a403d8b8604bc305804307de01d40f98cb117461a243a780ed122e128c01e807b083204dc65c403d807a192c4448fe483e713548998269045251b41e78439079a1eca03ac771159a07cc03a87e7226615b413483a71d4651b44a5832f094616a4173865a80eb2b3458a82eb19622e8c344872d00ea0e7a168c6891201010e1b08e93077621143ef804307de0f342df849917c6207417585c705a22e6491e838d0cfa3a7405442d187761a8c2e380910fbe010c1f783cd0b7e12645f1881d058e182c75f836100620bac2e483f11956) (q (ReplayFast.packedGroup 6 0x1bc52d9561195227da05fc027044a02fc134868b0c1102fe0038027044a02ac14185f10fb62b1c00e822d017e13dc5ec85ef150218640528f8f015d02fe01382250c86003a055c007004e089405580c918f902ae00380bf150215c427c8689004e08943ed8ac7003a2ee430c80ab03160bac1cd83bd171211e2055cbb90156191a05fc027044a02fc5dc8643183102fe0138225017e032609d81350ae213e434481831aea580c03284e7001d02fe0038c7c813b001c0138225027a2b1c0a780fb23ce4bbc5378007004e2b2c56385bb219501a6013822500d201bc116845b0bda101c27884f9050659da037ca6f004e08940378405000e009c1128ac7162228b45df956113ed01be01382250d1213e45dc80ab0312101c05f801280d3027403480b10be21f6c3e4857f14dd01a61168027044a01bc013822505d601a205fc2672c06149c34b4069804e089404e80ab080e2ee403483a104ce3062034c007013a08b45408027044a1f6c563801d015e2ee4055840707360ef403440ab97721a248bf80fb191902960038a6f158e2a0405889b2813b001c1168027044a1f2456385ed09e213e41418b4d25a246e452d91fd145901be14180ae80d308b430c85d50b1612444cb84bb015d016656992ee809f081c0a2867b03ed00f611c8454804715042984007800e013c1ae9191105e1c1c2e18166800f008c027870d01920d741378b9d1e52001c04e803100de297c7428a66804701640528023280201a4008803d0ee901a602780cb00b3008c0278713173a01a2011c04f06ba1c1c975802301ea0b8c5e58377040e397a011c04f06ba4bac04e806f14c602947e88a5f0192016401e80230b065382052c5c3009e2e4c0978069813a01bc2614059807a008c4078843107a0292027c059007a008c02780110156170c5f180690192000c63f8809144a294c50595f11fc101a603480ab000e01bc04e804f00b200f44448dc10c46302205bc69510fd02ae097804e814b00c401383f480d3013c02c80bf007a008c0348a6b1436292453383a5078e30ecab94069814a1aec407880907ea02ac100804f0b86016403440ab9876013a052c6bb009e016401e8a6b0b862f8c62d806994021bcc034843f11121c34311945680d3016450d8a4914020cf401e809d28c20b24105404f807a008c008813705b202940038031161e210c027806914be299c40688d3114e1f92034c04f014a01bc04e80692ac65002034c069009e03cc01e805902021a8c56f406980de027405280bf009e00f4011880f03be5874ab183f4809f00f401180a5000e013c06494011f4a5872027c0a5000e04dc027806905aa222405b4069814a001c0188b0f026e02fc03489e31492024c4e74069826e004401e802300d2279c52f833f02dd01a601e8023026e0294003803110862c3c16c801100d2299c45388f480d304dc052804f00de0572027c03d0046001c0188b0f00b202fc05585f3009e23b44e78068809f02ac037809d111200f40118007161e016401880bf0be6104c456922707e23d2c02740ab817e01640038031082629244f280e91401029605f803d00461c1c0918031004e03240a9806f013a029433c82ef0155054e5248d1114bd048e383803d004604dc05f880f20ce048c2f98093077e29ac1d28d1107ea2c14ab94123a0ce4f842e680bf024629247de8c688247419c091809d0b9a2c3c01e80231086016405f8153111203247d28179200a0fdc60041798b9a2c3c09b804f017d054e8338707026e47540a9416f85b2279c9c68a4a82a74f842e68b0f1de200f401180591eea0e9416c80110af60aec7f68300826f016450d806f013a04dc44480bf004e00c42f9823514323f3c85d413780b208d450e8a19007a008c0f780c881d302fc01e8137004502ae01e8059004602ac50e92e1149502ae01e8023019220f402c80bf03be202c00188f110e101a64ee838513d9016602c80688143009c0184069814202ac38680692d7a001c2a880b680d302ac38680a106da34fc03481e7000e5cbc05b40ab814203a44f78a53017e0d5c0558e93000e299c0eb8031020717cc6c240ab81422a8c0508103155e294c0558ae081d3028408188c5017e00f40b7803102a601bc04e835705c605e413c8c1f1a621a9c074818c82f30d5c037809d02062314050803d23aa3a4c0bc416f8142001a0a9c15302dd06365e680c882df040c5348a4914ca2804055936f14d5054e1ab85cd020647547498a69016e22247de86c8820700f401180a1000e00c44218059016e054c081816f23aa05e644481cf019105be0038931042d040e01e870d0205054e02c80a1000e0d5c05b82e3007a3a4c79480e91099048e008806f007a5b5c01140cf91fe3a0a02cc0cf004e00c41b780bf188a01648798889013a01bc7f140d5832e0a52067c0a1000e00c401e8381280202fc064861f007a06d205bc03d0046027424d806f024502865d390d5101e02841fa80b71112035406741478e3e094c38e40cf86ae5af48fc80ce8143028406a8a03028e43544f34147949602fc53e803d1982008a06ac0b7007a0db406a816e82470044b6b40b7974e02740378a5f014300f401180110246028404e849b00de5b5a050c585024600c405f803d00461c1c0508a492d7a22240648fd10229028609180310e0e161486a93e1161e) (ReplayFast.packedGroup 6 0x9c7a08bfd025f001c09b412385d6106c1d08025067204bc0998123120a379c3238b6082470bac20d8025066639c433d81230d6504de4e38aba8267106c175802700fa01fc07582110f4e19ec83b8b60825f0bac20d83a10672009c09980eb025e01fc85f821082670bac48281ab167d04be00382eb08360ccc065c0cb2529048e1878292822f0a245b0402588360bac013802506e60e62012c02508360bac01380e3055a2d8414480ed0b3a19fc65841019e822ff207dc67f08d61ada071c0f704da017c3cc402588360bac01380a704c60092053d3c901d5009600382eb004e106c03a8dbf067601c40128395014e039c44b846f2916038c07ac007052e2ff2071c00715763e84aca40a7800e0bac20d802700ea36fc038802516c20e5407180912876029a071c007265e225c0c08bf8814f0bac013841b00ea36fc19d80d117fa001c013803114fe22cc6f14091800e2b42012c00705d6009c20d80751b7e0cec009818918aa00941ad835508be3e842644071800e106c175802700622b1c00e80a701c62d8403880eb04c606dc62a88d5067101c620d82eb00e20ce449082eb083601c419c80e316c2029c55e802701220aa41cc8157028202b40038ac705d64e2c509841b0672083c55a86f503ea007414480f509224fa207ac00705d6106c199833b26f22b1a048c2eb083601c419980e31c1202441cc80ab88860272048c0e3014e0bac20d80711c12009c136805f01560504056934280e3106c17580270122106c013807f099e0aa46df833b00e1038e053841b05d6038c07a80fb229a03da07dc0270f32017c0ab8e63129503d60038781158e106c175833903ea379c3d3821b1569038e053841b05d6009c07581b701c60ce2075c39909660e82071c00705d6009c20d80751b7e029c9978ab5055a003c2a5839501c603ac012835b112d03ae0038ac715861bc40738525153d03a6003889681c7001c5638ac305d6009c20d80751b7e0cec1a9948b15e1029e20d82eb004e01f403d80a70312060426780e301de2d8495c88cd0736031403a8dbf1cbe5b9c89680e926fe1c14921824512be12dc35c40e9800e2b0c19d8ac7150227dc2dc935d1425029e20d82eb0672029c5b08805030a47d2053c2eb08360ce4b7386dd19ee06ac56180a71425032e2218896814f001c56386fd000e525c563401380263cc4013942c814b08bcb26406f85d6006420f80eb1bc2365c23586b703ce02046df830f0f6d005e141819a8027001c0098ea5002e1e740188835097e2ad456385751b0e434200bc013060601bc00b86890e76099c052401780263a94181801705064564052c007014e004c7528031106a2b1c62a8ad3014a1f249c04017800e004c0188835014a2aac0378017158e0c0c0648683156a1bb4a4c40c98e76019c39c40ab800e0ce41089131112d029e009830316c23a92052c01306063a945b080131d4a0c0c037867d0e76099c62a87390a86191c20f809d00260c0c752806f0cfa1cec00b873900ce099c20582eb16c238245fd8dbb167101be0098031106a0c0c752806f219e0e3405283c902d60bac0f885731dca03fa052c0131d4a0c0c20d809c80df004c1818ea508362d8404e800700263a9418182eb006220d456387d108de029c9fa820322623154068806e813b001c946406f800e2b1c5408ad31bb1005e009830306423a92009c027044a005c04e8283027a09a434580130e8212f472a4013800e009c0648017004e089404e813d050604ec09a801300de060c4ac85e5019501be00b8013004e089409d84bf0156027409e868b050604d42e687d900de029406587430e4e179c9b3854b098a11040e18b2681971a2cb34918100ca003c4b78f8a814b009c05280ab800e0fd44188ac6814b15ac2e6806f097e1bdc0528831292d02962e6806f004e12fc37b8290813b001c01384b11062005c0098019013901be5558831022d01a623c84ad0495005e0138069015620c41fa857109f217b400b8aad1ac219245b78a7080d3001c01382250506029403481bd07360e7c8348261045a2d34074800f17b22b44065806e81d308b40c581870bde599c05740cb804e0894141806920d208b45a680a710620fd400b8a71155a16ec6b092ee80d3001c0138069019320c42584069800e0294013822505062b1c0348a5b00e20d341a089f7145a0324065822d0b4501c60038ac714de01c45744069814a009c11292d109e22dc403880688197001c0138225014a03243218ac72ac200e407689f7001e2a0422d85b900dd03265b884bd2141029601382250506029427b87310e6a1c9c1d0946f0832003a052c027044a02942f785eb045a09a40bb8d0120d1029601382250506152c2cb822d0eaa17c418483a104ce306406c80af014a20c408740bf869a27e2055c4f90ae217b40558071800e2b1c54f85bb14dd004e01382250bba01c409e8689019256dc013822500e204f434485dd027602fc00982b32c06149c68082eb240502fe0038027044a01c409e80c9158e479c55586890bba04d43ec87c90a92265c23d852300ca3644acc40718bba009c112813b026a2b2c17882690d1605dc2938d0101f62b0c032920315560a3482781f500e233641ba406f8156009c112806f027a17745b8406f800e009c11280ab05061f2456380bf02ca058c8348a9f0266))))) (q (q (q (ReplayFast.packedGroup 6 0x205222ac01d1abd111689984d521d23a8a220ca29025e2884220845505761112220c12f15a604bc00888cf08821ba437e825305760cec22bc04f13f511560978a210a02094c222d4e71435110e44586230a5a146a220c6ff025d06f640a81bc811719ec04541f78d0e08340fb42af9b6e0abc2cc40218c360082037c67d00dd0de600c837884fb101413e436f83760dba114c7cd2b79032611480c880031d1c00043358cfe0cd2190c88b064110fe02f8d748873173432544358b9a184a00ac5cd002903c62e680f0828317340a0442b8b9a184220fc5cd1bd1104e2e684fe881b173427d41438b9a050a018c5ed006110262f38030880717a4018413d827a00c21ffc4f300610fbe307803087d317740184135826a00c209dc13b00610f9e2ed8030879f13b401843cd8c1a00c21e4c63b00610f1e27b8030877f18dc01843bd89f200c21ddc4f1006108b61168030876b15ac01843a7908a004c584405d908a01721c7c845002636b21c5cbeb26e6110c205913105d60ce41d081b7055208444bb8ba1004900862f980208713195c4754381970a227a0a3c83f028d0de61aa848e86ef21144b94375901618d21b9c4691ebd09f61ad827c86df53eca1342f988220be21b6c2eb0f6d0da61bd867086cb0d6c4654363882212d21b0c68320290ca61948132838f071c21240a7814e0242013c02706c904760f8811c86bb018c49440d3819a034a014c35500510d5e3fc8cc886931a7c08b41fd8d0607f21a0c91108490cdea4c814e85db103490940ad85da02b219ac1070a0505f6344817c865f1c2c45f41738e1605ca085c35302150c961a88b5e86430f6c19b431b9a02136a18ac2b11a810c3e3858d7e86130d4c6f243038e220ffa089c7030225074e3ff81d285e35a8c0a7426986d6118a033c26900cd0bbe22b813685831db416041c18d02070216ac687170d0b267568132858f19ec20142bba60604ba156c8db03010aae313816e854f0a9c2124297a3ce053a14ad575025d0a462e8818084e74bec0ab426f9ea60402131cadb0265094e56e812e81bf037c0c142498a6a004a122cfab067609141a0834713c609245298049808a0122125c5eb0061092612283411f560d1c4f1811f15a61fd478e42459f560cec50c834d13be091456980450022012472292d480931c2c024424594320d344ef811f1f5508e62f780308093081c0a28c95009245dc73c4235822e275c0ab422f8cfe1a04076422582aa045c0c186f303dd08860738d0681332b0c0a78b0d1569001e0038098843b001c5a9421b800e22ca0d1c0070345085e00388ba8213001c084401b800e006a105c0071f2d056e003815a8403001c2e941fb800e3c120f9c007052d07be003851c83c7001c9ab41df800e46720ebc0072c41075600385de839f001cb6d41bf800e2be20dec00727f106ee00394b4836b001ca4d41b1800e52a20cdc0072b0506560039512831b001ca1d418b800e4fba041c007010506260038ff0830f001c1bc4183800e28420c0c007153905e6003894c82df001c52c4167800e22520aec0070b95055e0038aba82ab001c5604153800e22420a7c007158d04de0038a7e8267001c536412f800e28aa091c00713e9045e0038ab28203001c55440eb800e1c52071c00715b1032e4ab840d1782000a056c0ef182102ae6308cfd0f7d026e6f1856701361f92053c007023e0a5a04fcc55226645f444340858946127c297890e80eb14dc7588a3880e3315443d8ec480bb004c4254025804a106c175802700e201ec02e833927f60aa410783990742344c0ab814080bb001c038807f004a52dc20d82eb004e004c26782a904c636fc03a880301ce021424d809f00ba001c01294b705d627dc54f8ca914b636f49fa409f800e0ceca5b8353280902160038025004e52dc0188ac70e9a3ac454e407580e2009c03f841b099e0ab408b407185d6106c056839b0746009404f82eb004e106c038808500ea36fc19d80a7037e1fb407180250156032c00740aba58602aa056c2eb004e106c038808500ea36fc19d80a7037e1fb407181b103021e6495d806102aa4b0ca988007004a52dc0138031233a501405640e3883632ac1af8f15072a0bac0138075191e03a2065c0ef1bd103168f38d8c813f001c670408581ee038c21a4071804a106c1758027067201c410381ff01ee24146898085028101c600382eb08360ccc19d8339004a52dc013803100e21fb40dd80f704221a1436c809f16c2315404e94db262246747a0853f015b001ca5b801307162b1a038c00705d6106c199833b0672009403882111d6e0e8c67080ab800e52dca02407185d6106c199833b004e39c489983e1000e04bc563402588360bac012833901563adc4a58b4b05523b7c0628071042219ec3f686b708d602b2038c007004a0bac20d833901563adc4a582a91dbe03145a58333067601c410383531c6e0d7c89889050d66027418d800f0fce152c2a485ab000e0402055c2eb0836009419c80ab036e0aa41c780f6815700440558743074601c400988488157009409180cb05d6106c19983390daa02ac70440cb800e0094175841b024638dc1d083330672009c48280eb042201fc065412385d6106c1d08157004a0ccc19d833900e2009c091938b040e0d7c89881ff120a02740a0800f0a96152405685ab000e) (ReplayFast.packedGroup 6 0xf4c08b82d702ae1fb422383b487a719ec38182570c9e129c23b40ab85ce023421180ab01e60f4c0ab4469876a4d0a1e9c3d308d106a638d81a9084911a63eb83f522aa05521e9c14f07ea05bc16b81010e860fc41fb92a3084a039c2cc833903ea059c0c5885d07a64b2c51f85230d721adc374867b19d6045a231c25b025d108e05587d705ae0b9c080825b025e0b64212841b01ce4a8c0d5827b867207d4112425b86aa090a055c7d70fc60b5c3e782e7020206043a18137043602ac12d812f08460fd405085f30afe15ec2c780b108f603448d48355009609ea211c0ab04b604bc17380f310ca053c0808423043605bc3eb90850849108e0b3871a84b7086c09b80f302de06040ab8179231a096c1b18154879f123457743638e961d24394425b843603cc0b781370302463416e82db05ce055c0bc87fb04b61d2c0aa425b843604dc3eb87cf030205e412d80a103260d8c289847c86c70144481876684b71f5c3f187cf0be615a42bd4193843634b41fa40ab843604dc079816f0302055c0bc8b250ea6441c21288450fae1f740ab802507ea38fc3ca80aa81e70b9c080842301e611cc21282d9025e0cd41ad813305ae06041ed906b05be165412080b103c216942458379026e024412d822d079e0f340c9425b8f9e17cc67840f38846055c84c821b01e602841fa87d708d103ce211909905ae0604079836307ea01e423140f3830204cc2f984232132024410d813701e61f5c3f187e10f9e1f7401283f5013640c467e8b9706ea096a211c42308e702340a744718436275a237ce171a8a2402235d3970265108e3a1842288d334b40aa44238846109416c812f06a20f6c43085f1026607cca61442382460b5c0c083cb080a25dc430885d07320564747888b07ea01e42318423079a2d642aa4423879621841a88423025d118e3eb87dd1bdd10ae09e83e711d1108e2f887e3139e04ca173c68f05cd10861e680648793050407880c2870b16b47fe8090863b0f447508bef2e0e0c6418e83530a650df630f81cf85c6073a1a1c3c9077e003a187c2e306aa16641578db701ce39642c942d185c60fc41fb92430b3205bc1a88bc11b8e13a2158d14502450aa619d83431fe6048a13bc85d10b60f345ab4265830205bc8308385024600d40c1425f8686048a118c83916e90826890816e83e3180c6e641cf8c32086c1da87ed2bbe1a140768230835305bc16c812f0fae060442e90d910b604541e64193881256e40184143832e064c26f411d85b20fdc41c88730e320df207fc9cf024503ae24a8fe6813f012c071874308820b8c07f82af023a01ec173809f05624cc419d8e0301d627cc5588aa70b82330a075c2e715d6138a04fc743023a01ec15784212692011c07582e3110e2204445809f0672166c2d08962813f0abc02380eb05c6082489987ed0d1a11cc04f85ad12c5027e173809f187a038c40c407b88424d2403d807f05c602843d295d51d661fb434480ed12020ce41548ea10e7a103403085190286218418880ae823b10849a4807b00fe1d0c83d87a50c465754074808906a20b4404040ff8096110462a80ff20f6188c07481cf188e03bc74140ff98aa1d0c00a811d0f5e03fc2a482e701c6039c2d485ad0a11047662a88870a5e047407381a4823b1d0c00a80fe812f0d4c171886119360c641f181d92266025a07fc2e701c6033e0f98508813f295c48c8a54802b188c62a8ddb05c6028404f87a31d0621e402d8d9701de0ccc1a983970422136400c868b036e1cfc206806103520054067409f98aa0b8c4438b610a5e027c3f3914f22661ce4391825f09d60194ab795da813f221c29782e318921fb434480ed094616aa025c04b023a14bc21084230f4e09940598ad3013e03fc55387f1061e069e10e88ce813f0474025852f0f4e108c210809f01fe09940598ad325c62a92059c52f0f4e07c40d3409f88820cbc3a284410096047413284110a5e1e9c1f880b314a2282454a834b0cda27b4045809f15a609da059c11d0a5e1e9c21080b284cb055c0aa852f0f4e108c210874501fe040208ec04b023a0994173c15702aa1d140804265823a110417181ab2486083e569821d0a11047608e84410e860b8c0d58e170122028420f801115de123423d846b2bb6436405185f106320cec27e81371a6e04ca0dec9eb08aa279a08ec04b08820b8c08e820f110622040d587a7244203646cb833327c20cec00881bc841f457429784230f4e03fc83d411d8096047483d842310f2108407f409f884214bc2578e4b013e1b9a045c6870d0a0b8c1aa9561261a022a08ec04b08820b8c0d5811d0cf641ea0d5c1f1217e221c92681ab001d0476220804b023a0834107874305c6028483d8e1704ca21dc07484630856311c05480d91e2a1b2c07d853d216e250a132c11d041a41ec70b88870f4e1b546f388b108d600e462380e8823b0b8c19883552486047450989f7029e0464537411d85c60cc419d924307c202360ab874702a9012e3a1844105c61a0c3ce873b009647c421088c704ca0b9c5aa404b8e8616043ce86830096382420d80c917de118a025c6830f3a1cec2c082e30142228c23187ed023a11d4234852f011a103402595be88d31a0c3ce873b0b02150c9a584eb133649a4aed805f1dfd118e07481cf188e315459c445d894e345c016445b848a)) (q (ReplayFast.packedGroup 6 0xbac05741438cba196428685530285020e220833b067a020c6df4495848a50aa239c1b108e5123e09a839a890700d4091413199621a1c65881310d0a105c20c80ed179216aa239c21b210901261af804888cf1ba410e835f03ed118e28b92ca88c3038ca154447843a0cbc071443d881a1d02215c99b0d5d108e3c087ad10da187c53a438380620e0c2014409947234cc89043fda10a4124436407b9ab628d200ac07b00290f4e90c81828787059c42f43bf94ba0d2c50a41ef831a07ba1cfc7eb03fe323a1aec181088e0fd21a2c3c708110c560d9812281cb067c07243118622450c15c43118fd21a2409e839e85cf376409b42b984c2566420383e90d2d0a662ff82990af909ee13387a50e7508c639c83bb00c908960a78013108d08662b385f30b5e40c42bf80d10431039607285c51e2d085e09a840284030eec20441eb87be03720ebc1350061071637986f1030506ae17a834501bd05360ab81550173086c69640b7827a100a055cd3d024501f64458ddb082202dc18a9394800f0b9c055800707ea02840ab883f00fa045c33781550e961d2408e8181011a053c3a1814d024607cc0e28ddb02de06ac310861d014204cc2f98561002202e42bf41c5826602840c0861903562dfc0d9d145025d06ae0c081330be606aa0a6c157022e05540c980e70b8a1e0c3378c55042e4fec0c191330de6169c248814d010906ae0c08d8502dd02e6091813302f202ec05c84630e52060c3df82b9078630ba0c9c5c501ce11dc0d293fb0f5e14bc4434159831a358c09b411d826600440ea40b386aa46dc01440af816606aa01cc67b0e0a03cc753820719ee1ac43d3846716e614bc0668039067101f61738101000e0fd4050874315de060423d8011026602bc65f400785ce04043a180070cf601f40978159023a078438186b282b301f4171812e823b0b9c099800700fa04bc08e8743020202bc00891950e86056423d8aee82b334dc09b411d90ca06043a185f10c02053c43083db038902be0f983d3012101f6057800702ae219417381010e8601f4212808d02aa053c0c5811d02b206c40c941598cf60ed4658411d85ea19ec38186b30d62262c3e3852310ae10d402f815903d606cc1cf407d85ea02bc1738101000e19ec099801110ca06043a1814b036201f42f886010be6053c1da886110b6368c1d8816716ae122c02a407d85ce0404003870310ca02bc008814b036204741da82e70202001c33d87430d6201f49a1411d800e0b9c0808703023906a66578122823b055c0c0861f023a05bc43280af0022052c1738101000e1d0c0d48cb7029d06a633d86b103621f1c03e9195035210f40fb407d83621fac06684671ef642e4371831500fa0cb460a41a9a32a4d0c68b859f1ce102be1738101000e19ec43287430e0a02340a786b1015e059c3e3411d874a0472057c2e7015e001a060c48901ba068406040f7840e214a057c0e10201001e05582e702021d0c0d48007015e11cc4328167058d02be3a182e7020202ac05781a9000e055c08b80f7079621841f783cd00ca07941ae825d15ca2f843f4842b073503de1738101015602bc0d48157022e11c41da800705d610141ac8333167a32ac11780ef01da0d0c07b800f07fe04d42548409205211e20e2c7430be2059c42d40f9829e18041004007884a02ac0d48157000e04cc08b8865037606040e285650ac6275c4db86290c5619bc41c83fd01f2006c46182550a0d07163378011044906a60ab81170cde21940dd8133002208c2057c11702ae0b9c0808181035210940e28471088e0ed41758cb112a219fc1178901027a02bc20183bf0686075c9cd40af876a2544658867f027a0bac11780af06c60c4413d8f1a86c70ed41758cb112a210ac46488cd0686128c36642c7a592217413dc3cd259507160d4818302ae045c43281bb002202ac173810104f6275c21281330aca05e40c086290ac618ac37c84712132048c20281c512fd0aa633f8eec838b18642b185650aba0bac0bc849108c21b344738dfb102604bc15481c51b3d09ee337822590721f920d4c1570156004409988650376001c1738101041221940dd800306a2045c3378865037620e417181d50fca157459d846e81e71a0472440ab8156048c079827b044a1f5c3e78133035204bc00183f5030205bc8c2814f084a1f8c3a182c6835308941fa80f305ce04043a1808d02ce06a40a7427b811a053c11280ab0fc61d0c13d812f05b20d8c212442187de10821b1c12f0266048c0c082c7939e17c40c5427b815607cc09982e7029e08941fa80f302de1f5c3f187cf02021d0c16381e7000e09ec16bd121084909ee62f916d0be22c6a112c4830142060413d861d0c42186421180ab024603cc173813303e60b5c0258117014217cc0c187e30f9e055c0bc8155044a07e43df8dcd06c508963eb822485af0b5c08082f505b2061c212811b1b7e2d849a18b3b22f1120e21180a1030202ac09182e702664514231c101025e079c1a9856e84f70284079816f030202ac13d812288470284055812301e605bc0c0821b04f7040c09940ab826603cc17381010e8602ac04883d308460244073811f08c61f5c16b82d9084a106c13d442387ea1d0c1738101015616b404883d3000e1f5c3ee8423183611de8998ffc88470b9c080868107ea1d0c05580910302) (q (ReplayFast.packedGroup 6 0x4240898df300f602540dd800502de042416b802902ce03b2089c113012a01ec0dd8005030205bc01481090c32187c1da9121084a045409883ef042d04c6965802902ce1e5a08ac3cd0401044e03d8095022e0404002813302aa06040b781790052059c0848011012204dc10d855f006e16241428497025e46340e983050f36120204ac02902ce02543818c72800b00a40b387810262001204ac07b022a04bc0148683000a05bc0b38109012a21cc64f83f1084a0bac0b2886d1076044c3d0879f001e04ec850839b074208b49658735079a00c20b2c13303021f540d880ed0be6273c09180e71ce200b204ac115005201ec080816f02ce042404a807b0302042430f816f0052059c1fb80ed084902560c0861f043604cc076812f084a4184091803501290456002807b030204240b38029050a187c0b787ad193e04dc1918424800b01ec08081150212059c014807b0f0205543c481170d06044c097816f002205940024113907620f40898424800b00a403d815502121e2408b86830f221e3c3c08133030205bc0e783f107ee0fec434842517ee0bac13285f3000a15844e7913320b2048a002c181026617cc04881370abe273c00242659d0208c41ea848e839f01ec0848133030221c43ea81b1039e17cc4e781230493129c68c802c839f01ec014816701da09942124165825e05543c481170302086c30f886710d603b4212819520c2120a08ac02900f604240c0816f02ce0a1430f824902aa1e2408b878106160b8c0b281b1083e21c408a83f1084a490c18e8ee109a20d540f6876f23690596899820d097d01ee0b3802900f631cc374801111ca1252098c76910b62e340b2867d0e761ce41408b6d00c901ee03d840881db12641f783cd25961e5a03dc02902ce004403d88e518e60914b7c407b80f603b422d8a4882273a0411883ef093103b603d8029003a04240e780ed22420a340898a3b064604c2089c07b039e2bfc089428d821203b403d81cf022600a40b38aff14ee1eb4142813081db01ec0e780290d061e0407694e6850b468c1f783cd21b21e5a0e7c2c914ca00a4341850f17a64dec500411380f629ac2dd802902260a3400e810914d6059c142886d049204c612291dc82271e04014868303be03b63748c33043901ee00e802902ce0424008807b0ed223945c68c7310b62884382814b14722ed4965407b952a298c5278d6917a627ac0248a068053059c084802902de055c03c807b0376045c076835d22420b1c21240ed821200a40b7807b01da05540998157030201e408080e3037620e40bc959b22421094198812f243212dc08f8899024503b60ab8471022d01ee03d8109005201e40ab800702aa06040b78e35026e0acc0c182c50f7a1f04374854f08ba13240238113019901ee014815502ae0604084807902de38d409b807b084a0fdc64f861f076a41640919061039e04ba03dc0290302055408481571c6a04dc080816f07a6129c38582d515ea4dec10386850dca04c40769419082e2eea014c07b078600a45248a571b0e294a014c07b078611a4257802904c61bc437e91dd14160024122402980f611a40088509285607cc0488245001200a2257c011078629ac55891dd070e09140048a0e878700445278a9b152e2c341c383c288d301ec204c0e30a1236c40718011285614241a583c329ce029c50043c3814e281a0efc761153501ee00e81df078601ec51881092092293c3e6801109b221b4159861f00060b8c234407b878619ec03d84091ad212bc8ee94e70676091437482f3236e095a257c3fd13d510260088a63195227941fec70308b901ee0ef807a8787077c1e18109097a12bc00e84090b760ff21e1c109097a0f0c257ca4f08b7295c57f8a5087fb2dbc6b4821d0dee413425d43c3821212f41148a9b0b760a365b78d690dd211744f94229803a136403dc01d02121024114828d1c6a01ea146c7cd050a0ff452041df82ce077c38d8245051a00441e1845b0b7607cc01a829129290f0e0088a6314d62924a158ca90dfa279401a8a0083bf0a340b383c309a2077a1e1c28d1cde077c1e882e50786149c21a8065076a4a6caef87ed095e1a1406141df821200440ef845b006a07ca146c16700222b4c146871b08b50a36569816700220a3422d84d187a22172146c4db1cde149c14642c7a5920b1c1f78bd6851b1344569801108b6019414682e5236a0cec57444db95a600441e1845a89b3042482488fb0da621b21e1c3d1078513460848a6914c629ac71a8a5e899f1bb44f644cd8ac217f45ef40298b2a00a43b9848d235103c633e92cb07aa123402a80f12141132638184a71a2e4652004c7111c0e079ca0481612e5e2f5c004404f86761c0c33d804f1f560a3c5b2859500c20372263c04907c113165788ac4897f129c48d404d8d061c2c103804c89031f143df872b0eb2120487344bd803a388488844bba24201244f041df843a077c25bd52102de055c1e9810086630fc41728330896b42040974095884a04bc1d282d9012a060a191c3d1064512ce2b084810bf108c658a8230896304d483442b38cf61c147538859056603da0c3d19510b208340c38e708663166418e41878662039c0c344afad025c1c86f40b7845a02da256c07910e512a6238815682b3045c33382d91086056224dc04902450fce1f990a8867b) (ReplayFast.packedGroup 6 0x86c10b404f858617cc286850b074a0b6479d83f3085a10cc05d80b507e2048c02781c91659013e161817900361164066804f026e039c9518339030607140fa81cd043d013e2b0838922d500be00880a1088204cc0c084cd0e2e17cc2b08179005e021c3b1402f802205bc0998181084a133416c8843022e17cc0aa8179009e062419f80df024600bc0a1811f0435013e0c085f302de142c1d282d902f23cec1f980bb102e050c09187ab0436047c0c1402f822e06040aa816f116e047c09b811d0d7e08ca010c0410cfa1da400282eb08363b8401083d501ba001402087690cfa008420d82eb1dc22e6401c804f00120284052829301e228fc02d841e80430bac5a5812d1d06032200ac0050142009c09981810be605540b7817900820024220801102ae008421282d9074a142c0178251002a143479d83f30f8a02d4036881303920c02036c0a102ae20fc003867509c21c82017c00500121104013816f004210940ab8007014204cc0c0815502f2010400880ed002a01b433b8255005d0056050883f02de11040c4833f01be048c7a181170cde047c00a406d8be614341d282d902f23cec1f980b51141008600280a1004e055c09981810be605540b780410d1e0024220886506f603ac285850d01aa027c161842d00da0a7c12780210142055c41f80070fa61c7a010c0a102ae20fc00380210e3d035620d82eb02de1104050833b0106062419f80df06661aec09192a301a2040c173409f813e004400280a100121104013816f026605540c080410a1617cc286868f01d603b407d8157000e05e406a410382ae001c08b818d0af24a8c0c140d58cee00bc0d68300813f004400280a100121104013816f026605540c0850b0be61434076899f02ae027c33a80d481f71f8416e82db01a903b626680a081ab055c00385f302f20352075c0a102ae001c0bc83a307720edc4a5824d0a1603ac3e9802e81d702840ab800702f200bc010c66f022e0cf4010402f907e1c7c017872081ab0fb404f847d107e1cac3e287870e39027e0ab800702f2201c00d8737057a1e1c2a987c08043008409b404f80820b4c81e867d0ed20014175841b0fda03ec0278ea308c62562027c0a9067238dc04040398082002400287690f3a00e47ea4041800a00240278041012207cc2d6810102de11040aa80d7022e038c08f80e7030606240e882c5043e02bc0fa80850137206c12385a88083013c04d8005014204cc0b7800908820044020833b03120cfc06f8123023e06042f98137031a086c1004041800a02840048441009e05bc08081810136055407181330be62194008850b0a1a027c0208197085e0ee4810843305b20f92020c18102aa02842f9850d02de142c08b84b302f222740e991450e6e048c4558041023e060c0e88226815f001c89d8156813f060405085f30a1a142c0bc8137031a086c0ac8d51231a37648b58425024603442a982eb08360ccc19c889d06be07d4745818281370014027816f0012110404d8189067e126c06f409b800a013c00484410142060409985f3020205bc06b8137043646346a8809b0246012410e409b830205542f9850d02de142c0bc8137043635448b5865d0246154c06a8049030607441138381043e01043df829b11520edc395404f800a00240088245004e024405386cf2809009e00480ec802b0b640ea4009801200140f9846d012100260028009004e0b8c057804f0ed20052027c04f000a0024013813103060b8c0578103022d009e00480050142013c099856102de05e417a8011020206042f982e3015e027c0b2815501c6045c212809b0c46005458a8855029204a40138123030606642f9850b0cc634e43c68987102d026e0508181022e199c0aa816f02f2055c3c180eb0136048c1578c55032503ae2858146813715840f8402786a60b8cb7d4009800a0284171809b001203ac095876911ca2e642b9841f0422009c09384308257013c08b80090306040e0b7800702ae15e40aa40eb800a013c09980a1030217cc04d85610cf6004409980090e062d9406e80610b2a0574023857b08f6446204dc0050142013c09981810be6086c09b816f02f200440808165084a210c0e7818d022e03ac333810303061bbc0aa916b22f6154c04d875b0f6a050c0fc86c28137199c04d812a8207013c0998137000a02840c0821b039e06340b783530206048c10bc005014204cc2f98011040319740c78218839f013c0028181043605bc19780a1026617cc17185610022040c09183550116378420f8312809f001402781cf08da07ca0e7c091009d049e0e786ad091a436409341cf85c62e6433e8505204e11d413580a90e7621e419c402787a2009c1b640a39c0e079c07d80a282630d4c0f3823d1b6e5412027c04f039e0b8c0988011102a2dbc19d86e9236e002414791c30b2a1dcc3c941cf809e04c40088a4914ce0e1c0048a00809f04c4008804f1029059e17183531f1904c600281138262044a0b2c2e3000a0f4420d8027063904c62238b6e82270b2428440ed848a1bfa05bc3b5205d025608a840307de019203dc3b51b460bac658867f045e04f403d80b70686105c9cd407b858e215c1b14029851e2052002c10902ce01ec0c08005012a06ec07680291bfe0b1a014c02902ce03b44728095037601ec00884b9032903b604a81bb000a)))) (q (q (ReplayFast.packedGroup 6 0xafc4eb406d80220442022c7690cfa00bc0228f7080af00440018015003a047444d80150006047402b8031000a0c0c070842100da241c3e68be70c32189405b8a5f1b0e5052036c0050ed209dc070802f0cfa2d6c0728b5707ba0f7c21d83bb046249d49dc957d24420e7c1a2405780ae0014018835b0022005400e806d153234b48aa861907e2038454b8b0d0b5a0eb404840578006005408e805680db004401880150ed219f4022806c805f1da4002802f08420f340574057803a28840828a388007005400e883b00062a6c5148a6b0c3e16ec02b80b51c26283a02bc003153629ac2dd8a29006200543b4867d1c2601145074003802200c400a801d00ae000c04d82a70229026e002835b0cd60f2c175827d00d206844c58bd703161adc246843480db00740018031052201b451c4057907600c400a80050182241c6f88a6301c20ab45b785ad0122015c330809b08ee128c21c40c1806200543b4867d008b00141818711008a03cc35880c109125582018c03113e6005400280fb05f6283c1a78a9b23ba29aa088c11d18fd03ee0888031802a001407d82fb20d60b7c1a8970703c207a408c822d0842385c23780310806150c06c828916c658b208cc00501f641acb838977002a0b7c0f481e106a20bec171801d1076040c08c861f10da1e147108841141904664f58a630232281a081c00507b61da433e8b5b24ea0f8c28c843481f707cc008810301f50476002897705d601a409a813b17ae062c21083e907ce096412e800f027a127415441159fb627f2081c1f3002a00140708103022a094c2844115822a2efc6c389ee822b3b6c4f2410383e600440b440678cfa001438882d303ca108403340fb804e2052075c9eb144235c453140e58cfa037c00283590ed224dc5ad8b5707ba10ec1ce8cab175d037e00283cb080a3a8c09240b5920e21b2057c67d05720f1c21f406783d62d6a032c1f3102900560028065154e2a6c3f88067002a29ac2dd803b034d00560328aa7145245d4002806500ce0d6c0ad8aa7002a02bc53e8ab90cd220e43f8931914d502be01a80e303bd0056032800500ce2a9c3f88a9b015e2b4c00a835b009902be002800d14d6038ca73406780ca2a9c3f89039034e001405782df20d6019481c8aa70fe2076403380df0029019e00280af05be0764032906b20722a9c3f88067002902be088806580ca02bc0728a9514ca02d410e94e681cb001403280af05be1bdc01d850f1b6e2e7c06e40af815e0874072826f01d627b2078c2a3264903960f980af0fe2069a057c0af000a019416f906b03b2039413780df01db004400a40e58fe21bdc22480af000a019483582df03b21bdc06f800505be50341ed81c31642025a06fc02b2486309c03b82070f9a0fc45769545095647dc37340af80ca037c057826f13da039410e80eb99da2822072c06501be02bc137800505be41ac0ec806707222a8a06fc00505be41ac17183db02522c54ac080b50a66037c0ee81770a324ed206fc533018607b434480630e7e10d41de40dd855e0e5c6db4095812a03565b18492816b00ec00240af8dee033a056c35105c602545b1817b2bd24c9204ac6830a66450c2159008810f02b448a408586860252034c005080a44da033d243184e0034207822a80cb0074002943500ce01940428069154a02bc51d8003010e038c46785bb14c9021e1ad9435040e021c3748145008a119c10240af803a42643dc406980ca019ca1a801d0dee01a441e8003010e303c224801d0cc244cc96d85ad05f901a637b8067286a00140578069142e06ac57540af8dee0194002806706b650d400e8087181e02bc3e6886d16321864a8083f10b8a0eb2057c6f700ce50d40364087803a00d45698810810b01940339435003a2a548658d331442312c50380850cc200d489982fd0b5a218a042c6f708910196002806706b650d400e8065152a021451d800314ca16ec0268014810b019ca1a8005010e038c015821c80cb019ca1a801d000a02140018065014b024404fc0e7013603944ab8316810b50d403386f7010a021ca738a32813719842e2913315e5021e002909915a62fc2042c6f700ce50d400e8005219601b451c800325b616b4048800d0cc244cc80d82fc80db0014034d0990891019e03489ed14462efc532405b800a0f2c202897705d63a8c770913704ce019c02d406983e60196a1a92da80b704ec09a813d045a003c58a80650d121ce42a58114809f27941a38a1a80830ed41de8068807300e4017c005079600bcac084b1045900e600283cb07de0f3458a806504c20b34b368310805f00141e588612b02075c1de83c70e5e0a0c2039136804f48a406f401581c6233a004c83b084e18b41ba89af19fa0fc420091d90295001600a85ad0082001405081f30122035c073811f00121da433e8026801300240b78155002a07cc048811f03060b1400280d7022e071405740278136127c04284a3010206dc0d78177207a008628b840c801300240028441048a00540488db101ae00842dd8874804300445b58a9a802b009c0b78155108a001400480410d1e005401c8181004200bc05081330882109408b8011009e062419f80df0246047c0138005001211040b78011014204cc0aa8181002a00e408b8021084a2114020868f005e013c19f81230312037c19d8137031a) (ReplayFast.packedGroup 6 0x5cc0a28207009a1a1c34291d901a60fc44fb89f913e6414477e401f843a50aa00ac003000a0604885814e8027180417b830c801b00142c34009a63200160098003800a000c0048067037606c417182df001a07848998b99005d0036001801d0012019c171800d000a0b7c2998069084a06c41fa81bb05a20f6c00a8031000600740048067095a0fd200ac003003a0604004806707ea0df40dd4009800600740978005026600240dd818d0142222c00a818100fa0ac2004c01f00120014011802c803f000c00481b1003e00be00181b10cf6193c25387032172345c2a5837f07250026001801d025e0024091802f0006007400281bb031a00e403e402f800600740048123001a0014017888b0046466c1ad841105f2067c01e402f80060074080812f02aa00340c1803703610026001801d0266000c00e812f001a060c64e8100800f16b40f9838515e6039c1ad81751fe9000e00181550302002403383f5005e055c7678003005e055c004806707ea001c00282df03c20d440068155045a11bc05c402f80060024003800505be07a40f0906b01620d4417183db0cfa2d6c2f88421002204cc081856101be02442bf4009800e000c0c0800d000a04bc00480a1111614440d181330be22d5c2b08b6d0a461194016807d01fd00b600285110006068c5ab85231bb6222c20888810a96003404d80d90cf639c402a4009800e000c0c0815507ea00bc0ab802d026e3b3c001800d00f60022016c00307ea00bc0168156805f000c003800d003e00bc004800307ea20ec003867d0ed200144bb8423019100be001800d005e00260088194800f000c0068183043a04040048067286a04bc0e88039000e082c3494039800a376c44584111102152c0508865030200347f28ba1002a0d9458e81331c5a048a004c003001a06040aa800507ea00241ed82df007201e40ab8e351c4604dc1f8847f01e213a201cc00307ea0024171800d000a0b7c2998069084a20f41a883db0302055401881170f1200e409b80dd04f2307c65183b5189100e667c81808013000c080800d030605540978009026e00de00f80368013000c0978101001a060c0aa8009006f428c0ab4009a86a000c006819500b6159c1fa8585000a0bac097818102aa00dc08b8091026617cc2868008806f016c41d925a801b003401b81b1008a063201bc003006e015c1fa40378006010408b800d09520034001813702aa010408b8789043600dc01c81210849019e001800507b6068a020c003001a015c1fa814d000a0d64026402d830238d40aa400d801a001402b802c8037477454a400d800a006c17d8003001a001400d83db03460fd40c081550076010408b8235194618641da906b2d4e025cb8392330471010629c8004801b000c002801b07b6068c0c083f502aa003408b803b19460ed4171906b2d4e0bb4b838084801b0034002401b80ae007c00d8041056606ea020c01b0006007c09780050266027c00181570566045c30a800506b20fd403c8181024601048a28711076a368c41c89d710de18641f8839d0cfe127c24487ed0b561ad423c8b0301de0cb486183ff04e2134c00782370569006e002802d0006055408083f5003e055c0c08133286a20e4003812f000a14e404f811701c6048c0f98041084a0b646bc85650ac6006c2654041800a0d641e5840512ee0bac59e8cab226e3a3cb62826c805b14e40dd401f8006001400f80670cfa037c0088195037600b4033867d000606040998769024601b41da83b109120102036c0030365019e00f8003030204bca1a813300ce06ec001818302020014036802d86b600b4043824880db000c0998c9d0245019e001812f000a065484c82b100b5007e0018181025e001400f809f000604cc091914500cd007e001815507ea001400681170f1206ec00881810202038c333806d076a016c212801f01ce032c1a1892e803f000c097818107ea00440998005001a06ec08b810100da016c21282d9107a038c0aa8789024607cc05d8d790aca158c14c801f0037180c1d782230322072c314903f0035007e1da8c4900060554002800d022e074c2b280bb00b6109416c866706b2084c2c2817909961d6400f8743117220b40e5947b060e11ec2bb83a30322218406d842101fa0b340c7844d11fa2d8c1a184a302fa553a036c00319460552001c06d000a000c04a832107b6369c44580a1086a017c0af909306760f8404a80050006222c6d38321014210d40b183db16fe005417484d7015e1fb413f80ac815f1fa4352956e815b0014001888b002a025419080a10fda041c24f847906e61514209409b800a222c20882f91102110cb73409580061104008806d035616d4002800311160054220806d0356004403e806480db000c02bc0051bb6222c20888810a96011402b96e70f5e488411082cb234a0c9c5c14057800a222c1ac84111bb622042a586231fca3a0c49b80d902fe0c6c1998ca708a2213c39f851916ad011600283591bb6008c1038414802b3f746ce8c550d55000e0018ac5002251ac00a858d142900c61a882e3012a02b200ac003158a0014550801501c22adc6c38a70802b000c55084e51589000e00280150062000c19a82fb20d60b7c2ca81e10ee6030c24586b106f21ba428740038062005400e80050006015c54d8045157201b4070809f1562)) (q (ReplayFast.packedGroup 6 0x237a028c1650305009e0048155025e02bc01380a100e21a3c048818d00a1024600480850302009c05085f5001e01c419d811b019a066a038c009030202140138125014100ce2258100802710448ec400f80f602840048085015e0604009800f003619ec03d879d013205ac381864f20ee036432381850715003e004807b014202140578181001e004e0468eb0801f006c004818100f6004c208818d010a02bc311867d006604cc04d8145074602e41758ea300e249c49a5821126c6003a019c0a1001202140c085f5082202bc04f93951fea06e40a580808027006c347800900f602840aa812f010a02bc0c085f50066004c028c091043604dc0998561010a06042fa8179224602f46e2875d0ebe01444718569090900ce04280af0149004e03d80a1001204cc0c0831500120214099809900f602840c0801b015e00cc2438012814b023401e409980f602840048085027a0602006c00d0f8901ee004812f010a060403d87d503620264212909908d6048a04cc18102be021203dc0270036021c004818107ea021405781330132065403d8137029a38fc20282eb00120214300867b025e1e0472a82a101560bac1ad93111ca6058c3b5836080f702bc004809900f5026e300805c813300240c0802700360fd404d8099026d026e013851500350266042910d1d4d009e004818107ea055404281170f12016405780090376009c03dc195025e04cc0c080850c02021c09383a301e1009e00483f502aa045c3c48181010a009c02cce3f026d009e004801b030204bc04281330c02027c0918cb7084a4514052402391b200da004c02700b201ec094802700f6002404c802318f206aa04cc00900360ff407083e080d73ac401e85fb14c5009e0138411088200240358557035501ae09d802701ae0022032c70304ae193c25385c519221e9c62a8fbe804f01ac51480650676009c5698009015e233c37482bb0dfa115a035c06500460022032c13b004f007404c8c1d00ca06acb08802680cb02bc03280090036007404c80af102a50ac148806b02060ed204cc5390011003604d80fd001a1caa004c0af001202b402d811f0131033634c802481730d6459e8025082203e462a934a815b002405780ad144a0a5472240ad801202b41a389f313de07cc91f40ad815a00241a480af15e102b60048a9b1db627ca052c40501f20ed4b3d83ff0cfe053a009c67d04f6102c2228c55110e09d474140098012004c22081ab015e16d400d841106b6046c7f983a90199004e004801d015e307400981ab144a28a450b90990a55004e00980af02d9004e0878009015e31fc57880de80130dc40578009014211042088cab013e004c01282eb167a4c4472995611d06003c34484f50e721d0c00d8e7b000a0e32009cad3015e004c02d8099961a019a009cad3015e26ec2fa850904c632dc1a04009815e00245128a29013e14aa004c099015e05d484c8ad3137602640ba909902d2043c569837b003a109c73d8601002614240048ab1282a02e405680a480132b4c0578b0d14fa38fc35e8008813302bc04f8ad3013105d604f8ad302ea0ab4284417595a614241318fb5068105b684c85b482d302bc04f85b482cb48a412f812e82c71014145415f9f6a04ca0adc1ff03b505662fa8a62826b04d402c4153870e00da003c0071029053e24f8eec82971d0c6e241498cf630cc67b835f1cca3c820a3cf4507e9002e20c800a828b04bc2128133035202120a1d3e11e8d015e4d18056827b17d40cd4015802a04ca09dc0af0b6904d68ee8068820751ac3278781059d02960818401014a1972098c0af025b029c40a412b946228f41c389fc82533b6c03640fb9fba1074874824701f5049608081550eae03142fa8124824f1014175909926e60e6474782a108a503e6175913105da2f92002c00511ed000e00180f8824b000c112409980060262090c00518ad047e00182f0804b000c012409d8006027208ec0051a9504660018da4822b00145b44111800a0fe2086c0031a99041e0018f76820b000c0fd4103800a33f207fc0030a7503f6002832a81f7000c0f140f3800a0dda078c0051b5503ae002959a81d3000c14b40e58006176206fc00306dd037600184c281b7000c81940d380063312065c0031a9103260018336818b000c9f140c1800606d205dc0032c1d02e600294f4816b000ca4940af800653ea056c00517e90296002816c8137001446b4097800a18ca04ac0051631021e0018152810b000c0a7407d8006296a03dc003145901e600180e880db000c4fb4069800629ba033c0031585016e0018ab480b3000c54f405780062a0202ac0030c2d013e00183ea808b000c555404180061dda01ec005108d00de0018a12806316d440a8035207100be0018d8c8037000c002801b0202053c0aa875702664f8c68681808037000c00d8a1b14ca29ac5b38a491896280419480a503e5006e00d80e3005e539c54a402f8036038c0178031006e09140d594e70a12029407540398006038c086401b8006006c50d82c90072013c0d5803500b100e600d8a6515d629aa00dc003000a00e455593f1144636b4528801b035600ac1b481c6807300bc01c82450356081c01181451b7900e6018803795d60a7454d403180060a5c19b402f800628b45109655145100b600180c48047000c19d81ab068e) (q (ReplayFast.packedGroup 6 0x1fe0238049001209a401cc03901b901dea7380da80af1bc49ac40478012001c03b8057008e024c19d808703e6009c31e807f0cf602440ae80cb0dd2123483f4091801219ec74c803122661c0c21b407f80ae07cc0038077013200440658b0d26b1015e03b805700ce00dc37e80c880af002417180070676015c06a807f1ca601dc00e810f0122029428786e905de0a4437e81fd0c4a427a052ca9b02e229f202bc00901260cd403b80070676043c02b8ad30137026c284809f80aa4d6204dcab114d62a6c02a94e680af00241718ff301ce25a41f88057034902664f9834f141d024e03b821d012607cc567409380ee08740498009021e001c19d82e31fe6039c4b483f1034a025e30c812081272b4c5674077812e043c004924307e201dc103870b094a024c372409780120b8c01d810f000e0cec00e809728121c440f3830907ae47bc78f8fd307e203aa04bc03b01c6036c08685c1159d024e3c08094812300241718ff31ca636dc07383f1041a048489986191829022e01b834f00d9015e30c805681074af42d882ab0696280203dc9ed069a294203ac0bf14b901c64f7834d14a5019603e834b006d018e4ff8a0708522802016c009000e0a3c15785991cb202dc031802d241a02ca016c02d00c700d43f782a717b636c2007c00f069a133c4f7405f94120d3c4f64057803a480201dc03b001100b63f792b1119d008e503834f13d5007e0048be50649001e0048007005a004400f806702ce008a016c01f005900d62fd8158803f015c0038035003e019407a405d80120284381867b0f3a0b0477491cd0dbe244c25284a10879007e02b8007006a007c00e864f0f022ff40878db122420a9a02bc3e1001200d413480f480830024381867b008208b410681e1239a3bd40e04035800e390c10e8057006a03d202bc7ef17fa50ac11f82c915d616c453b40418616002200fc057000e007c0048041033a1c0c33d80e502a218f464983e1094e11748d5401f8012015c00f876d0ed60b8c9da80f4803f001c34187ef02e6007a02bc0f50012001c171808b00ae00243818aef15ce1aca02bc00900760874721405380ea3a3201fc00906a208f40444007800e00fc02d8067023e2d1a01fc0f5000f001c02d80670de20322003c03f000e005422f403f97fe00243f7826908c1006e2368008802b096c004400780220054003807d00b604b40a9401580a6001c00a8a4714ba0eac6e48a70802b001c00a80530fde001c00d805d007e20541c380a71992280201fc0090036014c3f78a3300ae17ec01f405d80121fbc049897b0dea00fc4ff40578fde001c095405580121ba437a86f10612283a029c8b508be001c00a87ef00360ed4017897b0dd21bd40298055140227fc8828a0680ab00240f394091c0e09a406986b9016a0584b8380550705014e00487ef017627f401fc03f00b900563f78a3d002a294a003c00700b60a94033402f876a19f401240078fde001c2628ab6800f117c00d802f0fde001a028c5d7141d001e00483b505c6001a017c087005e0fc4018c00905c60d44013863d00c613a47fa8bc101de47bc83a81e7210d00be77e8e0b2035009e004835105c6017c1ec94ef2812424a012cde10011006e071802e802b0eac54b854717b5003e5298a51149e33344f1400d85ea0026004800f0d760054042812f02de05540068189067e060c09180350036020c1fa802500a1006e00a8009025e00340c48183001e05bc19f812302aa0214212801b1e86014200dc015025e002400681890306003c0b7833f024600d423983f4801b00540c08015001a0fd4050800902de04bc7698084801b002400a816f010a006c43281b102660554097813702f2045404b811100190096007867b002a04dc43281b10e0a30cc3c08025084a052409993e10abe009a012c009002a082200dc01502aa0214004816f025e006c0188183058a014c212915707e20092029c01502aa002425a816e8063003c004801502de021401a88590062048c1f884251c3a0602012c009001e0bac0c340158012091400a88d1143500560048245002a01a40128056804f0bac753820719ee39942488590804b00540338009001e091400d867b015e50ac37e937b006d005600a8009048a003c2638142802b0024122801b001e005401380250dfa014c01885011429014e00a8009048a009437e801b001e140404d4027802a0024122801b001e219401386fd013600c450083fd163e2772018cea719ee399442c40158062005403d40318012091403883e100620bac01386e900e20284007807b003619ec753820719ee399419c8053071e0e842f88f1901ee471c39a824a8063009c03880a10012091400e800f028e00c437e809900920024122814280e3028403d801b004e024437e809b00e2285450091850521026e00e809b0132285204dc00f027e006a04cc0af05c10246050807b158a29ac8c28a9a80630024122800f015e00c463f407b8012091452496fd0012003c52b802714921bf44ff8035177e278a038c3b50142003c1e082b280a30e9c0804015a16229aa007c00f010a00240df80af0029003e0048245026200241228135001e17dc013c009048a0096057942a801f282c5078a0714021bc42dd94288013003c004802700360384028802700f6035c00d87030132009436d82eb1ca6) (ReplayFast.packedGroup 6 0x3000e0034000800500224d4c099400581420014000800b07e9000e001800102ad0016001800700020232001c001000e0054008813300061d0c00240038006005400780090086004c20f8003001e248c004870315de07f424684890832018400b40158006010400440138006003c01d8009003a4652007c003001e0174004400f8002109400380010006021c00480410266003c1ab816e801f000c0048027011e433c1e74009800200340038101026604740c04003800e000400180a1002204cc2fd803d000e00040018013001e1d0c0468015084a00640044015800e0004007816f000602841ab81328007001c00083f5002206040078133000632ec0068001000e045c0c0878900261d0c046801900b1004e0038001001a0054060400f801a000408b801b009a003c027801f038a02240fa8013007e07ba00fc04b005a025402f4013801e02840268089003619f40098025023615cc20f8210803700340008007001e005605080330301004e0008007014a121c099400f801a000404380c1022e0fd43c481bb001e086c082400f800e3c1c018400d80020552005c1810002001c65d8132800f0214000c0070016006c3748001001a019c07486fd03e619ec01b805301261bfa006c00f001607cc00687ef003e00a2007c00d001607cc007828f17f9003e00680070002006c374800b007601345f581f700fd003600080ab001607cc0068bfd0036002c03d86f70046295a006c0070056000600d800100b61bc403340018036004c00080a1001a006c131800f00290006006801b0016001c000806d00b61bd401b805300fa35a40344015935602c403a400f8ef2006a000c00d0016043c0f9800117f900360108015001e2ff400d800d0dda4c02010c01b008a1bb402d400f8036002c00740098142033420f80cd083619f401d80090102027419c8e8300de02a200dc00b019d00060058021051e001c19d802d010601c434c827300360004011c34d13e5008619d800b00ca001c01d803500a6011c02a91bf2a8a027a00fc007006a002c02680550116019431f8bea803b0834035401b94a629540008a56803319f40178cb12266135400c80a70042256200ac007006a002c260808a801b3d4c005c0070076002c033801b01d2005437e800d006d006e00580c8802b038c04a801380ae0142006c01b0121002e00a800d00f2001c00e800b003e0424009802305221bf41778a57085229aa011c0150a1e002e011800d000e00ec0318ff301ce002c106900707e2106c89985ab012e042200ec015001a012200ac01515a6003403c8007003e007404c80950135007e20d83951c1201cc910401d801a042400a80dd01b603fc2148138802b00e400a800d000e00ec00e8023003e3fcc08483f11b16303c77d4039812a00560068079000e01dc01c80fb002901de07180a100ee0372004c0a3001102ae0b38008814f46a400440a5a8120022037c06f0011027e13c800881330cd4004409584d20022049c2f3001102467c68008811f18f4004408b856e0022044c0890011020e7a7800880ff307c00440759c0e0022039cd97001101ae2f1800880cb3a6400440639b6e0022030d1b90011017e8f7800880ab45cc00440539d0e0022027cc47001101361a8800880970b8c00440478632002201dc2e5001100d61e28008805b079c004402386aa002200dc36b001100567ac80c500d5004e0318a02801b002400382e5078a0d9c00982ff115e090418c8061018600340508bc7081605041d9819f0aa9004e003803b001a00241b383c501422f1c20583b30a660a8418f844d018e067c1e4400d8076001c043800906ce0f14202844f05425292003c009000e0cec009800d051e0b8c00d80150fde079c703940901a605841d1804f050e056c0518b9904e63b54039401b801a004c003807d069a01b200ac009005a004c00681f3000e01ec147832f19d201c2006c00d0012004c01680a1000e005400d8065066a1fbc03f8023013e012c02940238036001c19d8015002600b4048801f8486002200dc00904d20056004802d00362b4c08940138012001c19d802d003e022411e8009000e004c00a8023005a311c06880a108aa06f41a78a02803f001c009801500be022c04c81f304290056004801f066a00b41718e53188e001c19d801526664cbc96740158012007c19a8013002a015404f8ab0802b00b400f80150a1d007e004802d0026311c073820e80270024016800706760b8c623803b0476002401d801f27c200b4171801301d9007e004802d05c6004c071808903ea1044101801d18aa007c9a58035008a016c08c922a806b002401682e30406104400f8c552696028401a80f2805b024c0168007008e0134147807500fe0efc00e83fd01064af428486fd13fe0fdc04789af0081024e0268047000e28c41a589fc805b00240038047009a0a3c03a833500fe027c016809181061422016c007008e0134016806480eb00240038047009a0efc1478075061e001c023804d043a020c567407f94ae0d2c507407580ca041c1a586e0809b0024003804700fe013419d81e705c647bc03a810b0cfa3f4c48383f1012901360048007008e01fc0489243184e40346798207067601349908228812301d4083834d0219))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476684 : (runProg 6 (evenMask 217) (s2476684,get4 s2476684 0) p2476684).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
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
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  intro h64 h91 h100 h106 h112 h120 h122 h123 h125 h173
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u173 := posOk (f:=f) (i:=173) ((endpointIff z 44 (by decide)).mpr h173)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u205 := (R u173 Z3733 173)
  have u207 := (R u173 Z3735 173)
  have u210 := (R u173 Z3737 173)
  have u213 := (R u173 Z3739 173)
  have u214 := (R u213 Z3763 213)
  have u178 := (R Z3782 u214 214)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u140 := (R Z3432 u206 206)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u157 := (R Z3595 u214 214)
  have u160 := (R Z3614 u206 206)
  have u161 := (R Z3625 u209 209)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u176 := (R Z3758 u206 206)
  have good : Claims4 f s2476684 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R u57 Z2956 57),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z928,(R Z4037 u106 106),Z928,Z928⟩,(R Z1555 u27 27),Z2341⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R Z3259 u123 123) u125 125),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1091 70),Z4130,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1710,(R u121 Z2523 121)⟩,⟨⟨(R Z551 u140 140),Z3816,(R Z551 u140 140),(R Z551 u140 140)⟩,(R Z1291 u154 154),Z1905,Z2675⟩,⟨⟨(R u71 Z723 71),Z3965,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1453 u157 157),(R Z2141 u170 170),Z2806⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3097,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z974 u148 148),(R Z4055 u112 112),(R Z974 u148 148),(R Z974 u148 148)⟩,(R u91 Z1578 91),Z2386⟩,⟨⟨(R u65 Z402 65),Z3321,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1139 71),(R Z4146 u112 112),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1775 100),Z2571⟩,⟨⟨Z579,Z3907,Z579,Z579⟩,(R u91 Z1351 91),(R u70 Z1947 70),(R Z2725 u181 181)⟩,⟨⟨Z777,Z3981,Z777,Z777⟩,(R Z1480 u125 125),Z2214,Z2845⟩⟩,⟨⟨⟨(R Z163 u36 36),(R u57 Z3123 57),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z998,(R Z4086 u120 120),Z998,Z998⟩,Z1623,Z2425⟩,⟨⟨Z448,Z3386,Z448,Z448⟩,⟨Z1176,(R Z4162 u120 120),Z1176,Z1176⟩,(R u100 Z1835 100),(R Z2615 u179 179)⟩,⟨⟨(R Z628 u69 69),Z3927,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1388,(R u71 Z1997 71),(R Z2752 u125 125)⟩,⟨⟨Z840,Z4001,Z840,Z840⟩,Z1500,Z2242,(R (R Z2883 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3209 u122 122) u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1039,(R Z4114 u106 106),Z1039,Z1039⟩,(R u1 Z1655 1),(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z504,Z3639,Z504,Z504⟩,(R u57 Z1235 57),Z1869,(R Z2642 u123 123)⟩,⟨⟨(R u70 Z676 70),Z3945,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u91 Z1410 91),(R u57 Z2070 57),Z2770⟩,⟨⟨Z880,Z4018,Z880,Z880⟩,Z1525,Z2315,(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z3010 57),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z935 91),Z4041,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1563,Z2346⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3291,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1099 70),Z4134,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1722 100),(R u121 Z2531 121)⟩,⟨⟨Z555,Z3866,Z555,Z555⟩,(R Z1295 u154 154),(R u6 Z1918 6),Z2682⟩,⟨⟨(R u71 Z730 71),Z3969,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1457,Z2188,Z2811⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3101 u122 122) u123 123),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z978,(R Z4059 u120 120),Z978,Z978⟩,Z1588,Z2390⟩,⟨⟨(R u65 Z409 65),Z3352,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u71 Z1148 71),Z4150,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1783,Z2579⟩,⟨⟨Z599,Z3913,Z599,Z599⟩,(R u91 Z1359 91),Z1952,Z2730⟩,⟨⟨(R Z791 u112 112),Z3987,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1484,(R Z2221 u123 123),Z2850⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3180 u64 64) u190 190),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1002,(R Z4091 u106 106),Z1002,Z1002⟩,Z1629,(R Z2431 u112 112)⟩,⟨⟨(R Z469 u106 106),Z3422,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨Z1191,Z4166,Z1191,Z1191⟩,(R u100 Z1841 100),(R Z2619 u179 179)⟩,⟨⟨Z633,(R Z3931 u120 120),Z633,Z633⟩,Z1392,(R u71 Z2003 71),Z2756⟩,⟨⟨Z850,Z4005,Z850,Z850⟩,Z1510,(R u100 Z2269 100),(R u57 Z2915 57)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3229,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1048,(R Z4118 u106 106),Z1048,Z1048⟩,(R u65 Z1673 65),(R u57 Z2493 57)⟩,⟨⟨(R u91 Z512 91),Z3651,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u121 Z1252 121),Z1880,Z2647⟩,⟨⟨Z686,Z3951,Z686,Z686⟩,Z1414,(R u57 Z2078 57),Z2784⟩,⟨⟨Z889,Z4023,Z889,Z889⟩,Z1530,(R Z2325 u125 125),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3073 u64 64) u188 188),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z947,Z4045,Z947,Z947⟩,(R u91 Z1567 91),(R (R Z2376 u106 106) u112 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z3311 u112 112) u120 120),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1105,Z4138,Z1105,Z1105⟩,Z1746,(R Z2562 u178 178)⟩,⟨⟨Z563,Z3898,Z563,Z563⟩,Z1307,(R u6 Z1924 6),(R u100 Z2689 100)⟩,⟨⟨Z746,Z3973,Z746,Z746⟩,Z1465,(R Z2194 u171 171),Z2815⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z3106 57),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z983,Z4077,Z983,Z983⟩,(R (R Z1612 u64 64) u160 160),Z2398⟩,⟨⟨Z421,Z3373,Z421,Z421⟩,⟨(R u71 Z1155 71),(R Z4154 u120 120),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1798,(R Z2588 u122 122)⟩,⟨⟨Z612,Z3919,Z612,Z612⟩,(R (R u91 Z1370 91) u123 123),(R u7 Z1968 7),Z2738⟩,⟨⟨(R u65 Z824 65),(R Z3993 u106 106),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1488,Z2226,(R Z2856 u120 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3184 u64 64) u190 190),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1013,Z4095,Z1013,Z1013⟩,Z1636,Z2437⟩,⟨⟨Z474,Z3472,Z474,Z474⟩,(R Z1213 u120 120),(R u100 Z1847 100),Z2624⟩,⟨⟨(R u6 Z653 6),Z3935,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u91 Z1402 91),Z2019,Z2760⟩,⟨⟨Z860,Z4009,Z860,Z860⟩,Z1514,Z2280,(R u57 Z2919 57)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R (R Z3234 u64 64) u191 191),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1055 u69 69),(R Z4122 u106 106),(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u65 Z1681 65),(R u57 Z2502 57)⟩,⟨⟨Z522,Z3670,Z522,Z522⟩,(R u121 Z1260 121),Z1886,Z2652⟩,⟨⟨(R u7 Z701 7),(R Z3957 u106 106),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1418,(R u121 Z2107 121),Z2788⟩,⟨⟨Z896,Z4027,Z896,Z896⟩,Z1534,Z2329,(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3077 u64 64) u188 188),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z956,Z4050,Z956,Z956⟩,(R u91 Z1572 91),Z2382⟩,⟨⟨(R u1 Z377 1),Z3317,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1126 7),(R Z4142 u112 112),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1768 u36 36),(R Z2566 u178 178)⟩,⟨⟨Z575,Z3903,Z575,Z575⟩,(R Z1318 u122 122),(R u70 Z1940 70),Z2704⟩,⟨⟨Z758,Z3977,Z758,Z758⟩,(R Z1476 u125 125),Z2200,Z2823⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z3116 57),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z990,(R Z4082 u112 112),Z990,Z990⟩,Z1616,Z2420⟩,⟨⟨Z434,Z3380,Z434,Z434⟩,⟨Z1168,(R Z4158 u120 120),Z1168,Z1168⟩,(R u100 Z1830 100),(R Z2593 u122 122)⟩,⟨⟨Z619,(R Z3923 u112 112),Z619,Z619⟩,(R (R u91 Z1374 91) u123 123),(R u71 Z1988 71),(R Z2747 u125 125)⟩,⟨⟨(R u65 Z832 65),Z3997,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1493,Z2233,Z2869⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3204,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1032,Z4099,Z1032,Z1032⟩,Z1640,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R Z495 u27 27),Z3610,(R Z495 u27 27),(R Z495 u27 27)⟩,(R u57 Z1223 57),(R u100 Z1851 100),Z2633⟩,⟨⟨(R u70 Z668 70),Z3940,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u91 Z1406 91),(R u100 Z2038 100),Z2765⟩,⟨⟨Z873,Z4013,Z873,Z873⟩,Z1519,Z2307,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3246,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1073 6),Z4126,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1687,Z2511⟩,⟨⟨Z532,Z3696,Z532,Z532⟩,Z1274,Z1895,Z2660⟩,⟨⟨(R u71 Z714 71),Z3961,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1427,Z2128,(R Z2801 u120 120)⟩,⟨⟨Z905,Z4031,Z905,Z905⟩,Z1543,Z2334,(R u57 Z2952 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z3000 57),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z929 91),Z4038,(R u91 Z929 91),(R u91 Z929 91)⟩,(R Z1560 u27 27),Z2342⟩,⟨⟨Z315,(R (R Z3260 u123 123) u125 125),Z315,Z315⟩,⟨(R u70 Z1093 70),Z4131,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1715 u36 36),(R u121 Z2525 121)⟩,⟨⟨(R Z552 u140 140),Z3817,(R Z552 u140 140),(R Z552 u140 140)⟩,(R Z1292 u154 154),(R u6 Z1912 6),(R u100 Z2676 100)⟩,⟨⟨(R u71 Z726 71),Z3966,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1454 u157 157),(R Z2143 u170 170),Z2807⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3098,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z975 u148 148),Z4056,(R Z975 u148 148),(R Z975 u148 148)⟩,(R u91 Z1579 91),Z2387⟩,⟨⟨(R u65 Z403 65),Z3327,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1142 71),Z4147,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1777 100),Z2573⟩,⟨⟨Z580,Z3908,Z580,Z580⟩,(R u91 Z1353 91),(R u70 Z1949 70),(R Z2726 u181 181)⟩,⟨⟨(R Z787 u112 112),Z3982,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1481,(R Z2217 u123 123),Z2846⟩⟩,⟨⟨⟨(R Z164 u36 36),(R u57 Z3124 57),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z999,Z4087,Z999,Z999⟩,Z1626,Z2427⟩,⟨⟨Z450,Z3388,Z450,Z450⟩,⟨Z1178,(R Z4163 u120 120),Z1178,Z1178⟩,(R u100 Z1837 100),(R Z2616 u179 179)⟩,⟨⟨(R Z630 u69 69),Z3928,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1389,(R u71 Z1999 71),Z2753⟩,⟨⟨Z845,Z4002,Z845,Z845⟩,Z1506,(R u100 Z2257 100),(R (R Z2884 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3210 u122 122),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1041,(R (R Z4115 u106 106) u112 112),Z1041,Z1041⟩,(R u1 Z1656 1),(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R u91 Z506 91),Z3641,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u121 (R u91 Z1246 91) 121),(R Z1874 u5 5),(R Z2644 u123 123)⟩,⟨⟨(R u70 Z677 70),Z3946,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u91 Z1411 91),(R u57 Z2072 57),Z2771⟩,⟨⟨Z882,Z4019,Z882,Z882⟩,Z1526,Z2317,(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z3011 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z937,Z4042,Z937,Z937⟩,Z1564,Z2348⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3294,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1100 70),Z4135,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1725,(R u121 Z2532 121)⟩,⟨⟨Z557,Z3868,Z557,Z557⟩,Z1297,(R u6 Z1920 6),(R u100 Z2683 100)⟩,⟨⟨(R u71 Z732 71),Z3970,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1459,(R Z2191 u171 171),Z2812⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3102 u122 122) u123 123),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z979,Z4060,Z979,Z979⟩,(R Z1608 u160 160),Z2392⟩,⟨⟨(R u65 Z411 65),Z3353,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1150 71),Z4151,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1784,Z2580⟩,⟨⟨(R Z602 u5 5),Z3914,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u91 Z1360 91),Z1958,Z2732⟩,⟨⟨Z792,Z3988,Z792,Z792⟩,Z1485,(R Z2222 u123 123),(R Z2853 u120 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3181 u64 64) u190 190),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1003,Z4092,Z1003,Z1003⟩,Z1632,(R Z2432 u112 112)⟩,⟨⟨(R Z471 u106 106),Z3425,(R Z471 u106 106),(R Z471 u106 106)⟩,⟨Z1194,Z4167,Z1194,Z1194⟩,(R u100 Z1842 100),(R Z2620 u179 179)⟩,⟨⟨(R u6 Z644 6),(R Z3932 u120 120),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1393,(R u71 Z2004 71),Z2757⟩,⟨⟨Z854,Z4006,Z854,Z854⟩,Z1511,(R (R Z2272 u106 106) u112 112),(R u57 Z2916 57)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3231,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1051 u69 69),(R (R Z4119 u106 106) u120 120),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1675 65),(R u57 Z2496 57)⟩,⟨⟨Z513,Z3661,Z513,Z513⟩,(R u121 (R u91 Z1255 91) 121),Z1881,Z2648⟩,⟨⟨(R u7 Z691 7),Z3952,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1415,(R u121 Z2102 121),Z2785⟩,⟨⟨Z892,(R Z4024 u112 112),Z892,Z892⟩,Z1531,(R Z2326 u125 125),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3074 u64 64) u188 188),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z951,Z4046,Z951,Z951⟩,Z1569,(R (R Z2377 u106 106) u112 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R Z3314 u112 112) u120 120),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1110,Z4139,Z1110,Z1110⟩,Z1758,(R Z2563 u178 178)⟩,⟨⟨Z566,Z3900,Z566,Z566⟩,Z1309,(R u6 Z1925 6),(R u100 Z2693 100)⟩,⟨⟨Z749,Z3974,Z749,Z749⟩,Z1466,(R Z2195 u171 171),Z2817⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z3110 57),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z984,(R Z4079 u106 106),Z984,Z984⟩,(R (R Z1613 u64 64) u160 160),Z2399⟩,⟨⟨Z425,Z3375,Z425,Z425⟩,⟨(R u71 Z1156 71),Z4155,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z1827 100),(R Z2589 u122 122)⟩,⟨⟨Z613,Z3920,Z613,Z613⟩,(R (R u91 Z1371 91) u123 123),(R u7 Z1976 7),Z2739⟩,⟨⟨(R u65 Z826 65),(R Z3994 u106 106),(R u65 Z826 65),(R u65 Z826 65)⟩,Z1490,Z2227,(R Z2857 u120 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3198,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1019,Z4096,Z1019,Z1019⟩,Z1637,Z2439⟩,⟨⟨Z478,Z3491,Z478,Z478⟩,(R Z1214 u120 120),(R u100 Z1848 100),Z2626⟩,⟨⟨(R u70 Z661 70),Z3936,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u91 Z1403 91),Z2025,Z2761⟩,⟨⟨Z863,Z4010,Z863,Z863⟩,Z1516,Z2303,(R u57 Z2920 57)⟩⟩,⟨⟨⟨(R u71 Z303 71),(R (R Z3235 u64 64) u191 191),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1056 u69 69),Z4123,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1682 65),(R u57 Z2503 57)⟩,⟨⟨Z527,Z3689,Z527,Z527⟩,(R u121 Z1261 121),Z1889,Z2654⟩,⟨⟨(R u7 Z703 7),(R Z3958 u106 106),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1419,(R u121 Z2109 121),Z2796⟩,⟨⟨Z897,(R Z4028 u120 120),Z897,Z897⟩,Z1536,Z2330,(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3078 u64 64) u188 188),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z963,(R Z4052 u106 106),Z963,Z963⟩,(R u91 Z1573 91),Z2383⟩,⟨⟨(R u1 Z382 1),Z3318,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1127 7),(R (R Z4143 u112 112) u120 120),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1769 u36 36),(R Z2567 u178 178)⟩,⟨⟨Z576,Z3904,Z576,Z576⟩,(R Z1319 u122 122),(R u70 Z1941 70),Z2707⟩,⟨⟨Z760,Z3978,Z760,Z760⟩,(R Z1477 u125 125),Z2203,Z2824⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z3117 57),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z992,Z4083,Z992,Z992⟩,Z1617,Z2421⟩,⟨⟨Z437,Z3382,Z437,Z437⟩,⟨Z1170,Z4159,Z1170,Z1170⟩,(R u100 Z1831 100),Z2594⟩,⟨⟨Z622,(R Z3924 u112 112),Z622,Z622⟩,Z1375,(R u71 Z1991 71),(R Z2748 u125 125)⟩,⟨⟨(R u65 Z834 65),Z3998,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1494,Z2235,(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z3205 u122 122) u125 125),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1034,Z4100,Z1034,Z1034⟩,(R u1 Z1644 1),(R Z2457 u176 176)⟩,⟨⟨(R Z500 u27 27),Z3611,(R Z500 u27 27),(R Z500 u27 27)⟩,(R u57 Z1225 57),Z1852,Z2636⟩,⟨⟨(R u70 Z670 70),Z3942,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u91 Z1407 91),(R (R Z2061 u112 112) u120 120),Z2766⟩,⟨⟨Z875,Z4014,Z875,Z875⟩,Z1520,Z2309,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3247,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1077 6),Z4127,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1693,(R u121 Z2516 121)⟩,⟨⟨Z533,Z3756,Z533,Z533⟩,Z1281,(R Z1900 u69 69),Z2662⟩,⟨⟨(R u71 Z717 71),Z3962,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1428,(R Z2138 u170 170),(R Z2802 u120 120)⟩,⟨⟨Z911,Z4032,Z911,Z911⟩,Z1544,Z2335,(R u57 Z2953 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z3001 57),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z931,Z4039,Z931,Z931⟩,(R u91 Z1561 91),Z2343⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z3262 u123 123),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1095 70),(R Z4132 u112 112),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1716 u36 36),(R u121 Z2528 121)⟩,⟨⟨(R Z553 u140 140),Z3823,(R Z553 u140 140),(R Z553 u140 140)⟩,(R Z1293 u154 154),(R u6 Z1914 6),Z2677⟩,⟨⟨(R u71 Z727 71),Z3967,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1455,Z2170,Z2808⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3099 u122 122) u123 123),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z976 u148 148),Z4057,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1584,Z2388⟩,⟨⟨(R u65 Z405 65),Z3328,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1144 71),Z4148,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1778 100),Z2574⟩,⟨⟨Z590,Z3911,Z590,Z590⟩,(R u91 Z1354 91),(R u70 Z1950 70),Z2727⟩,⟨⟨(R Z789 u112 112),Z3983,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1482,(R Z2219 u123 123),Z2847⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3158,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1000,Z4088,Z1000,Z1000⟩,Z1627,(R Z2429 u112 112)⟩,⟨⟨Z453,Z3390,Z453,Z453⟩,⟨Z1181,(R Z4164 u120 120),Z1181,Z1181⟩,(R u100 Z1839 100),(R Z2617 u179 179)⟩,⟨⟨(R Z631 u69 69),Z3929,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1390,(R u71 Z2000 71),Z2754⟩,⟨⟨Z847,Z4003,Z847,Z847⟩,Z1508,(R u100 Z2258 100),(R (R Z2885 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3211,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1043,(R Z4116 u106 106),Z1043,Z1043⟩,(R Z1661 u161 161),Z2488⟩,⟨⟨Z507,Z3642,Z507,Z507⟩,(R u121 Z1249 121),(R Z1876 u5 5),(R Z2645 u123 123)⟩,⟨⟨(R u70 Z679 70),Z3947,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1412,(R u57 Z2074 57),Z2778⟩,⟨⟨Z884,(R Z4021 u106 106),Z884,Z884⟩,Z1528,Z2320,(R (R u57 Z2929 57) u185 185)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z3013 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z939 91),Z4043,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u91 Z1565 91),Z2363⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3297,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1102 70),(R Z4136 u120 120),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1731 100),Z2537⟩,⟨⟨Z560,Z3896,Z560,Z560⟩,Z1303,(R u6 Z1921 6),(R u100 Z2687 100)⟩,⟨⟨Z735,(R Z3971 u120 120),Z735,Z735⟩,Z1460,(R Z2192 u171 171),Z2813⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3103 u123 123),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z980,Z4061,Z980,Z980⟩,(R (R Z1609 u64 64) u160 160),Z2394⟩,⟨⟨(R u65 Z412 65),Z3359,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1152 71),Z4152,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1786,Z2583⟩,⟨⟨Z609,(R Z3917 u106 106),Z609,Z609⟩,(R u91 Z1362 91),(R u7 Z1965 7),Z2733⟩,⟨⟨(R u1 Z798 1),Z3989,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1486,Z2223,(R Z2854 u120 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3182 u64 64) u190 190),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1004,Z4093,Z1004,Z1004⟩,Z1634,(R Z2433 u112 112)⟩,⟨⟨(R Z472 u106 106),Z3427,(R Z472 u106 106),(R Z472 u106 106)⟩,Z1200,(R u100 Z1843 100),Z2621⟩,⟨⟨(R u6 Z647 6),Z3933,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1394,Z2005,Z2758⟩,⟨⟨Z856,(R Z4007 u120 120),Z856,Z856⟩,Z1512,Z2276,(R u57 Z2917 57)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z3232 u64 64) u191 191),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1053 u69 69),(R Z4120 u106 106),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1676 65),(R u57 Z2497 57)⟩,⟨⟨(R u91 Z516 91),Z3663,(R u91 Z516 91),(R u91 Z516 91)⟩,(R u121 (R u91 Z1257 91) 121),Z1883,Z2649⟩,⟨⟨(R u7 Z694 7),Z3953,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1416,(R u121 Z2104 121),Z2786⟩,⟨⟨Z894,Z4025,Z894,Z894⟩,Z1532,(R Z2327 u125 125),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3075 u64 64) u188 188),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z952,Z4047,Z952,Z952⟩,Z1570,(R (R Z2378 u106 106) u112 112)⟩,⟨⟨Z368,(R (R Z3315 u112 112) u120 120),Z368,Z368⟩,⟨(R u7 Z1116 7),(R Z4140 u112 112),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1760,(R Z2564 u178 178)⟩,⟨⟨Z569,Z3901,Z569,Z569⟩,Z1312,(R u70 Z1935 70),(R Z2695 u120 120)⟩,⟨⟨Z752,Z3975,Z752,Z752⟩,Z1468,(R Z2196 u171 171),Z2820⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z3111 57),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z986,Z4080,Z986,Z986⟩,Z1614,Z2401⟩,⟨⟨Z431,Z3376,Z431,Z431⟩,⟨Z1158,Z4156,Z1158,Z1158⟩,(R u100 Z1828 100),(R Z2591 u122 122)⟩,⟨⟨Z616,Z3921,Z616,Z616⟩,(R (R u91 Z1372 91) u123 123),(R u7 Z1977 7),Z2742⟩,⟨⟨(R u65 Z828 65),Z3995,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1491,Z2229,Z2862⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3199,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1022,Z4097,Z1022,Z1022⟩,Z1638,Z2444⟩,⟨⟨Z481,Z3517,Z481,Z481⟩,(R Z1215 u120 120),(R u100 Z1849 100),Z2627⟩,⟨⟨(R u70 Z664 70),Z3937,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u91 Z1404 91),(R Z2033 u36 36),Z2762⟩,⟨⟨Z868,Z4011,Z868,Z868⟩,Z1517,Z2304,(R u57 Z2921 57)⟩⟩,⟨⟨⟨(R u71 Z308 71),(R (R Z3236 u64 64) u191 191),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1057,(R Z4124 u112 112),Z1057,Z1057⟩,(R u65 Z1684 65),(R u57 Z2505 57)⟩,⟨⟨Z528,Z3690,Z528,Z528⟩,Z1269,Z1890,Z2656⟩,⟨⟨(R u7 Z704 7),Z3959,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1420,(R Z2112 u106 106),Z2797⟩,⟨⟨Z898,Z4029,Z898,Z898⟩,Z1537,Z2332,(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3095,Z35,Z35⟩,⟨Z967,Z4053,Z967,Z967⟩,Z1575,Z2384⟩,⟨⟨(R u65 Z396 65),Z3319,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1129 7),(R Z4144 u112 112),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1773 100),Z2568⟩,⟨⟨Z577,Z3905,Z577,Z577⟩,(R Z1320 u122 122),(R u70 Z1944 70),(R Z2721 u181 181)⟩,⟨⟨Z768,Z3979,Z768,Z768⟩,(R Z1478 u125 125),Z2209,Z2843⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z3118 57),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z995,Z4084,Z995,Z995⟩,Z1620,Z2422⟩,⟨⟨Z440,Z3384,Z440,Z440⟩,⟨Z1172,Z4160,Z1172,Z1172⟩,(R u100 Z1833 100),Z2595⟩,⟨⟨Z625,Z3925,Z625,Z625⟩,Z1386,(R u71 Z1993 71),(R Z2750 u125 125)⟩,⟨⟨(R u65 Z835 65),(R Z3999 u112 112),(R u65 Z835 65),(R u65 Z835 65)⟩,Z1497,Z2236,(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z3206 u122 122) u125 125),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1035,Z4101,Z1035,Z1035⟩,(R u1 Z1647 1),(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z501,Z3613,Z501,Z501⟩,(R u57 Z1226 57),Z1860,Z2639⟩,⟨⟨(R u70 Z673 70),Z3943,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u91 Z1408 91),Z2064,Z2767⟩,⟨⟨Z876,Z4015,Z876,Z876⟩,Z1522,Z2311,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3257,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1086 70),(R Z4128 u120 120),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1698,(R u121 Z2519 121)⟩,⟨⟨(R Z549 u140 140),Z3773,(R Z549 u140 140),(R Z549 u140 140)⟩,Z1283,(R Z1901 u69 69),Z2665⟩,⟨⟨(R u71 Z720 71),(R Z3963 u112 112),(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1450 u157 157),(R Z2139 u170 170),(R Z2803 u120 120)⟩,⟨⟨Z925,Z4034,Z925,Z925⟩,Z1549,Z2336,(R u57 Z2954 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z3002 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z933 91),(R Z4040 u112 112),(R u91 Z933 91),(R u91 Z933 91)⟩,Z1562,Z2345⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z3263 u123 123) u125 125),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1097 70),Z4133,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1720 100),(R u121 Z2529 121)⟩,⟨⟨Z554,Z3854,Z554,Z554⟩,(R Z1294 u154 154),(R u6 Z1915 6),(R u100 Z2681 100)⟩,⟨⟨(R u71 Z729 71),Z3968,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1456,Z2181,Z2810⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3100 u122 122) u123 123),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z977 u148 148),Z4058,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1587,Z2389⟩,⟨⟨(R u65 Z408 65),Z3351,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1146 71),(R Z4149 u120 120),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1780 100),Z2577⟩,⟨⟨Z596,Z3912,Z596,Z596⟩,(R u91 Z1356 91),(R u70 Z1951 70),Z2729⟩,⟨⟨(R Z790 u112 112),Z3984,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1483,(R Z2220 u123 123),Z2849⟩⟩,⟨⟨⟨Z188,(R (R Z3179 u64 64) u190 190),Z188,Z188⟩,⟨Z1001,Z4089,Z1001,Z1001⟩,Z1628,(R Z2430 u112 112)⟩,⟨⟨Z459,Z3417,Z459,Z459⟩,⟨Z1190,Z4165,Z1190,Z1190⟩,(R u100 Z1840 100),(R Z2618 u179 179)⟩,⟨⟨(R Z632 u69 69),Z3930,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1391,(R u71 Z2002 71),Z2755⟩,⟨⟨Z849,Z4004,Z849,Z849⟩,Z1509,Z2259,(R u57 Z2914 57)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3228,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1045,(R Z4117 u106 106),Z1045,Z1045⟩,(R u65 Z1670 65),(R u57 Z2490 57)⟩,⟨⟨(R u91 Z510 91),Z3644,(R u91 Z510 91),(R u91 Z510 91)⟩,(R u121 Z1251 121),Z1879,(R Z2646 u123 123)⟩,⟨⟨Z682,Z3948,Z682,Z682⟩,Z1413,(R u57 Z2076 57),Z2779⟩,⟨⟨Z886,Z4022,Z886,Z886⟩,Z1529,(R Z2323 u125 125),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3052,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z942 91),(R Z4044 u120 120),(R u91 Z942 91),(R u91 Z942 91)⟩,(R u91 Z1566 91),Z2365⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3303,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1103 70),Z4137,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1744 u106 106),Z2541⟩,⟨⟨Z561,Z3897,Z561,Z561⟩,Z1306,(R u6 Z1923 6),Z2688⟩,⟨⟨Z739,(R Z3972 u120 120),Z739,Z739⟩,Z1462,(R Z2193 u171 171),Z2814⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3104 u122 122),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z981,Z4062,Z981,Z981⟩,(R (R Z1610 u64 64) u160 160),Z2396⟩,⟨⟨Z417,Z3372,Z417,Z417⟩,⟨(R u71 Z1153 71),Z4153,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1789,Z2586⟩,⟨⟨Z610,(R Z3918 u106 106),Z610,Z610⟩,(R u91 Z1365 91),(R u7 Z1967 7),Z2736⟩,⟨⟨(R u65 Z821 65),Z3990,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1487,Z2224,(R Z2855 u120 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z3183 u190 190),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1008,(R Z4094 u112 112),Z1008,Z1008⟩,Z1635,Z2436⟩,⟨⟨(R Z473 u106 106),Z3446,(R Z473 u106 106),(R Z473 u106 106)⟩,(R Z1212 u120 120),(R u100 Z1846 100),Z2623⟩,⟨⟨(R u6 Z650 6),Z3934,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1395,Z2011,Z2759⟩,⟨⟨Z858,(R Z4008 u120 120),Z858,Z858⟩,Z1513,Z2278,(R u57 Z2918 57)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R (R Z3233 u64 64) u191 191),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1054 u69 69),(R Z4121 u106 106),(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u65 Z1679 65),(R u57 Z2499 57)⟩,⟨⟨(R u91 Z519 91),Z3665,(R u91 Z519 91),(R u91 Z519 91)⟩,(R u121 (R u91 Z1258 91) 121),Z1884,Z2651⟩,⟨⟨(R u7 Z695 7),Z3954,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1417,(R u121 Z2106 121),Z2787⟩,⟨⟨Z895,Z4026,Z895,Z895⟩,Z1533,(R Z2328 u125 125),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3076 u188 188),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z954,Z4049,Z954,Z954⟩,(R u91 Z1571 91),(R (R Z2381 u106 106) u112 112)⟩,⟨⟨(R u1 Z373 1),(R (R Z3316 u112 112) u120 120),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1120 7),(R Z4141 u112 112),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1763,(R Z2565 u178 178)⟩,⟨⟨Z574,Z3902,Z574,Z574⟩,(R Z1317 u122 122),(R u70 Z1938 70),Z2700⟩,⟨⟨Z755,Z3976,Z755,Z755⟩,Z1471,Z2198,Z2821⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z3112 57),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z989,Z4081,Z989,Z989⟩,Z1615,Z2419⟩,⟨⟨Z433,Z3378,Z433,Z433⟩,⟨Z1163,Z4157,Z1163,Z1163⟩,(R u100 Z1829 100),(R Z2592 u122 122)⟩,⟨⟨Z618,Z3922,Z618,Z618⟩,(R (R u91 Z1373 91) u123 123),(R u7 Z1978 7),Z2745⟩,⟨⟨(R u65 Z830 65),Z3996,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1492,Z2230,Z2865⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3200,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1027 u5 5),(R Z4098 u120 120),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1639,Z2453⟩,⟨⟨Z487,Z3602,Z487,Z487⟩,Z1216,(R u100 Z1850 100),Z2630⟩,⟨⟨(R u70 Z667 70),Z3938,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u91 Z1405 91),(R Z2034 u36 36),Z2764⟩,⟨⟨Z872,Z4012,Z872,Z872⟩,Z1518,Z2306,(R u57 Z2922 57)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3245,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1065 6),Z4125,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u65 Z1685 65),(R u57 Z2506 57)⟩,⟨⟨Z529,Z3691,Z529,Z529⟩,Z1272,Z1892,Z2658⟩,⟨⟨(R u7 Z706 7),Z3960,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1421,Z2122,(R Z2800 u120 120)⟩,⟨⟨Z902,Z4030,Z902,Z902⟩,Z1538,Z2333,(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3096,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z973 u148 148),Z4054,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1576,Z2385⟩,⟨⟨(R u65 Z399 65),Z3320,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1130 7),(R Z4145 u112 112),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1774 100),Z2570⟩,⟨⟨Z578,Z3906,Z578,Z578⟩,(R Z1321 u122 122),(R u70 Z1946 70),(R Z2722 u181 181)⟩,⟨⟨Z771,Z3980,Z771,Z771⟩,(R Z1479 u125 125),Z2211,Z2844⟩⟩,⟨⟨⟨Z141,(R u57 Z3122 57),Z141,Z141⟩,⟨Z996,Z4085,Z996,Z996⟩,Z1622,Z2424⟩,⟨⟨Z443,Z3385,Z443,Z443⟩,⟨Z1174,Z4161,Z1174,Z1174⟩,(R u100 Z1834 100),Z2597⟩,⟨⟨(R Z627 u69 69),Z3926,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1387,(R u71 Z1994 71),(R Z2751 u125 125)⟩,⟨⟨(R u65 Z837 65),(R Z4000 u112 112),(R u65 Z837 65),(R u65 Z837 65)⟩,Z1499,Z2239,(R Z2882 u184 184)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3207 u122 122) u125 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1037,(R Z4113 u106 106),Z1037,Z1037⟩,(R u1 Z1650 1),(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u91 Z503 91),Z3632,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u57 Z1234 57),Z1866,(R Z2641 u123 123)⟩,⟨⟨(R u70 Z674 70),Z3944,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u91 Z1409 91),(R u57 Z2067 57),Z2768⟩,⟨⟨Z878,Z4016,Z878,Z878⟩,Z1523,Z2313,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R Z3258 u123 123) u125 125),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1089 70),Z4129,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1701,(R u121 Z2522 121)⟩,⟨⟨(R Z550 u140 140),Z3799,(R Z550 u140 140),(R Z550 u140 140)⟩,(R Z1290 u154 154),(R Z1902 u69 69),(R Z2673 u36 36)⟩,⟨⟨(R u71 Z721 71),(R Z3964 u112 112),(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1451 u157 157),(R Z2140 u170 170),(R Z2805 u120 120)⟩,⟨⟨(R u91 Z926 91),Z4035,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1550,Z2340,(R u57 Z2955 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476684 ok2476684)
