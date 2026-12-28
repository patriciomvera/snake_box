import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s1825502 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3514795) (lf 286739) (lf 286739)) (lf 3288719399) (lf 14966989007) (lf 59930565189677)) (node (node (lf 1252017190694215698) (lf 126454038577176) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 12752044182) (lf 122609976631447) (lf 9372022478413690945710)) (node (node (lf 4228112407) (lf 2080894) (lf 4228112407) (lf 4228112407)) (lf 69823350956063) (lf 53332690034767) (lf 3195139)) (node (lf 25841275035683) (lf 125358554259650) (lf 15772442787) (lf 3227955))) (node (node (node (lf 385055) (lf 3441003) (lf 385055) (lf 385055)) (lf 16040452263) (lf 132506252353743) (lf 130307900350669)) (node (node (lf 10268893333) (lf 131952670539816) (lf 10268893333) (lf 10268893333)) (lf 105016045559963) (lf 122610379350219) (lf 958515)) (node (node (lf 53328528777241) (lf 138552827412566) (lf 53328528777241) (lf 53328528777241)) (lf 140200551866543) (lf 140202833862875) (lf 3195149)) (node (lf 22542605918217) (lf 58829979623499) (lf 130307497435301) (lf 3277119))) (node (node (node (lf 5570256915) (lf 3424627) (lf 5570256915) (lf 5570256915)) (lf 106114751766697) (lf 14430150867) (lf 62129856929895)) (node (node (lf 837756402579759250) (lf 105565599039546) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723570860077) (lf 53332555817037) (lf 8523800679)) (node (node (lf 3422871587) (lf 128658162139236) (lf 3422871587) (lf 3422871587)) (lf 106115624304800) (lf 53332690051153) (lf 3162391)) (node (lf 102815948431523) (lf 1679437) (lf 1974503) (lf 3162443))) (node (node (node (lf 46732801155093) (lf 3383707) (lf 46732801155093) (lf 46732801155093)) (lf 93091568025198314593337380) (lf 102762974726246480931749908) (lf 132507192090831)) (node (node (lf 10537361557) (lf 123158187999296) (lf 10537361557) (lf 10537361557)) (lf 139100906021021) (lf 121510733455565) (lf 2089087)) (node (lf 55528357437477) (lf 14161600707) (lf 6778806339) (lf 3178789)) (node (lf 7315234853) (lf 15906480325) (lf 131407546245323) (lf 3408215)))) (node (node (node (node (lf 1597587) (lf 3391845) (lf 1597587) (lf 1597587)) (lf 4228243499) (lf 16040714443) (lf 62129722662989)) (node (node (lf 14429659287) (lf 139648178307096) (lf 14429659287) (lf 14429659287)) (lf 35737953443865) (lf 15101255833) (lf 1657386792662171728)) (node (node (lf 10805829783) (lf 125358553464916) (lf 10805829783) (lf 10805829783)) (lf 12953575611) (lf 69825498701911) (lf 3293443)) (node (lf 1324083581899038754) (lf 56630687948871) (lf 13134604257418382426180) (lf 3424565))) (node (node (node (lf 1433759) (lf 3309933) (lf 1433759) (lf 1433759)) (lf 35737416622121) (lf 131956429430990) (lf 139104396091621)) (node (node (lf 1269787) (lf 105565196386356) (lf 1269787) (lf 1269787)) (lf 104466222637210) (lf 121510733373595) (lf 811091)) (node (node (lf 10625756950164884652056) (lf 126458467762266) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 9371810785588751483038) (lf 122610245099727) (lf 3326221)) (node (lf 10920724719606218129416) (lf 12175328513094859710530) (lf 61029808365607) (lf 3440961))) (node (node (node (lf 14161191059) (lf 3252619) (lf 14161191059) (lf 14161191059)) (lf 3959857203) (lf 14698602707) (lf 62129856897103)) (node (node (lf 2214830107) (lf 119859250413626) (lf 2214830107) (lf 2214830107)) (lf 68723839311925) (lf 51133398294557) (lf 1711436585663037532)) (node (node (lf 11208532131) (lf 128658296356966) (lf 11208532131) (lf 11208532131)) (lf 4765294659) (lf 1585320401457348688) (lf 3490073)) (node (lf 129204361715875) (lf 5436448837) (lf 1876137) (lf 3342667))) (node (node (node (lf 99516071190675) (lf 3506559) (lf 99516071190675) (lf 99516071190675)) (lf 93091568025198314593222676) (lf 121510330671253) (lf 140203773485287)) (node (node (lf 12684894365) (lf 131954281152576) (lf 12684894365) (lf 12684894365)) (lf 139101174472877) (lf 139103053766813) (lf 1720444884563509310)) (node (lf 95119098552483) (lf 8338874188302428700867) (lf 6913024035) (lf 3408169)) (node (lf 11611234469) (lf 5436465227) (lf 129207851638955) (lf 3539287)))) (node (node (node (node (lf 1245321) (lf 3539301) (lf 1245321) (lf 1245321)) (lf 11879702699) (lf 8781650092566125297862) (lf 68726792429645)) (node (node (lf 963857191877664914) (lf 1376296) (lf 963857191877664914) (lf 963857191877664914)) (lf 34638710399003) (lf 1843353) (lf 16175194289)) (node (node (lf 14966579355) (lf 138552693194836) (lf 14966579355) (lf 14966579355)) (lf 12953575599) (lf 69825364451415) (lf 3449251)) (node (lf 15503532199) (lf 127007486173379) (lf 13134604257418382180388) (lf 3178809))) (node (node (node (lf 1204243) (lf 3408241) (lf 1204243) (lf 1204243)) (lf 62125695672361) (lf 6107603027) (lf 139104127590573)) (node (node (lf 10404224882845128286226) (lf 119858847760436) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1548349) (lf 120410684874907) (lf 1859795)) (node (node (lf 864779649745649816) (lf 139652607492186) (lf 864779649745649816) (lf 864779649745649816)) (lf 11806208975238779568160) (lf 140202699612319) (lf 3260687)) (node (lf 1400875) (lf 120410282221763) (lf 13208400238163494748198) (lf 3547567))) (node (node (node (lf 945840594210685075) (lf 3375485) (lf 945840594210685075) (lf 945840594210685075)) (lf 3959840787) (lf 14698569875) (lf 69826438324327)) (node (node (lf 2214830101) (lf 128655343566906) (lf 2214830101) (lf 2214830101)) (lf 106115557187765) (lf 68725987057741) (lf 14020088509751603462204)) (node (node (lf 15235080355) (lf 131957099724906) (lf 15235080355) (lf 15235080355)) (lf 5033746499) (lf 1585320401323032608) (lf 3277083)) (node (lf 1053937981860438178) (lf 7315628109) (lf 59930565173291) (lf 3342673))) (node (node (node (lf 117110136348821) (lf 102264782405656) (lf 117110136348821) (lf 117110136348821)) (lf 12148048020) (lf 12617996332616565440534) (lf 140203773485231)) (node (node (lf 14832607389) (lf 1753174) (lf 14832607389) (lf 14832607389)) (lf 7084401006900703232156) (lf 139103053717661) (lf 140203773386943)) (node (lf 125906229436579) (lf 55531042086981) (lf 15504023779) (lf 3195179)) (node (lf 12685025453) (lf 5302214727) (lf 1062978719843958954) (lf 3490139)))) (node (node (node (node (lf 1417373) (lf 3457383) (lf 1417373) (lf 1417373)) (lf 11745452199) (lf 1513262256791076940) (lf 139104396091627)) (node (node (lf 31338296188951) (lf 123156577386536) (lf 31338296188951) (lf 31338296188951)) (lf 11584834534455804051498) (lf 51133398212635) (lf 1085498367919390896)) (node (node (lf 1318945) (lf 125358687682646) (lf 1318945) (lf 1318945)) (lf 140200686117023) (lf 69825364418639) (lf 3383707)) (node (lf 15503581351) (lf 126458200121538) (lf 125909316706469) (lf 3506491))) (node (node (node (lf 5570207763) (lf 3506545) (lf 5570207763) (lf 5570207763)) (lf 11216124835161333678124) (lf 5839151171) (lf 9298240007368015970476)) (node (node (lf 120409073885339) (lf 128654940913716) (lf 120409073885339) (lf 120409073885339)) (lf 68723839311931) (lf 990912328639266970) (lf 8389566517)) (node (node (lf 2617548835) (lf 131956428636256) (lf 2617548835) (lf 2617548835)) (lf 106115691421873) (lf 8265145767599913156766) (lf 3178773)) (node (lf 10994520702001000833058) (lf 129207314800843) (lf 15503777959) (lf 3342661))) (node (node (node (lf 46731190509587) (lf 3473789) (lf 46731190509587) (lf 46731190509587)) (lf 33538661834773) (lf 51132995510293) (lf 69826438324271)) (node (node (lf 6241361941) (lf 1572928) (lf 6241361941) (lf 6241361941)) (lf 103916399665325) (lf 123709890978005) (lf 16980476092)) (node (node (lf 29139809902627) (lf 139654083887216) (lf 29139809902627) (lf 29139809902627)) (lf 13624713411) (lf 1013431976714698912) (lf 3178785)) (node (lf 3020251173) (lf 14027432133) (lf 13355938164705535475786) (lf 3473749))) (node (node (node (lf 1237015) (lf 117657945423896) (lf 1237015) (lf 1237015)) (lf 1556646) (lf 14967038163) (lf 9372026984762366017710)) (node (node (lf 6375612447) (lf 1884262) (lf 6375612447) (lf 6375612447)) (lf 1564735) (lf 9298167940976811278492) (lf 140203706269886)) (node (lf 810742502202319010) (lf 125908377182403) (lf 15772475619) (lf 3440941)) (node (lf 15906349229) (lf 7449731143) (lf 68727060930667) (lf 3408225))))) (node (node (node (node (node (lf 548883) (lf 3539297) (lf 548883) (lf 548883)) (lf 4228259887) (lf 16040730831) (lf 68726792478797)) (node (node (lf 1252047977422446610) (lf 128653061865496) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 35737953542185) (lf 999917328870719638) (lf 1974385)) (node (node (lf 6375858207) (lf 117661971955796) (lf 6375858207) (lf 6375858207)) (lf 69823216705583) (lf 69825498701915) (lf 3219847)) (node (lf 56627600613411) (lf 1026937276964839618) (lf 8634112179769926238370) (lf 3277107))) (node (node (node (lf 647199) (lf 3457387) (lf 647199) (lf 647199)) (lf 16040583343) (lf 132506252353741) (lf 130307900350637)) (node (node (lf 10805780631) (lf 138549740404776) (lf 10805780631) (lf 10805780631)) (lf 103916399583387) (lf 122610379350171) (lf 974947)) (node (node (lf 53330676293661) (lf 139652339056726) (lf 53330676293661) (lf 53330676293661)) (lf 140200551866527) (lf 123710025195679) (lf 3244301)) (node (lf 89462576903014139050622984) (lf 58829979639883) (lf 1062975421309026468) (lf 3350935))) (node (node (node (lf 82814444134824463330082835) (lf 3473779) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 132504104607917) (lf 14698586323) (lf 69826572574827)) (node (node (lf 981871590655615122) (lf 1523770) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723570860061) (lf 68725987057755) (lf 8523800663)) (node (node (lf 3422904355) (lf 131956697071716) (lf 3422904355) (lf 3422904355)) (lf 869299194305052832) (lf 53332690051105) (lf 3211543)) (node (lf 129204227498147) (lf 5436448843) (lf 1892521) (lf 3195211))) (node (node (node (lf 46732801187861) (lf 3408255) (lf 46732801187861) (lf 46732801187861)) (lf 93091568025198314593337364) (lf 14295916693) (lf 132507192090799)) (node (node (lf 12684861595) (lf 125357211287616) (lf 12684861595) (lf 12684861595)) (lf 106115557138605) (lf 139103053766869) (lf 69826438225983)) (node (lf 55528894308389) (lf 15235342531) (lf 6778806307) (lf 3309861)) (node (lf 7315365933) (lf 15906611405) (lf 130307900334251) (lf 3424599)))) (node (node (node (node (lf 1597603) (lf 3424613) (lf 1597603) (lf 1597603)) (lf 7449468971) (lf 14966972615) (lf 62129722662957)) (node (node (lf 10671546515) (lf 98967321215016) (lf 10671546515) (lf 10671546515)) (lf 1405158271937216536) (lf 1761433) (lf 1657386792662171696)) (node (node (lf 12819112095) (lf 126458065109076) (lf 12819112095) (lf 12819112095)) (lf 106115691405487) (lf 53332690001951) (lf 3326211)) (node (lf 1324114368627269666) (lf 1468220762757849154) (lf 13134604257418382426148) (lf 3473717))) (node (node (node (lf 1695903) (lf 3342701) (lf 1695903) (lf 1695903)) (lf 62125695688745) (lf 131956429430988) (lf 139104396091597)) (node (node (lf 50031738724379) (lf 1474612) (lf 50031738724379) (lf 50031738724379)) (lf 855787295844155546) (lf 122610245066955) (lf 811059)) (node (node (lf 123708011454623) (lf 128657491050586) (lf 123708011454623) (lf 123708011454623)) (lf 1581121) (lf 140202699612375) (lf 3162383)) (node (lf 11342766245) (lf 113813212455107) (lf 13208400242012121219142) (lf 3473729))) (node (node (node (lf 10403111059) (lf 3449251) (lf 10403111059) (lf 10403111059)) (lf 3557187619) (lf 14430134467) (lf 62129856897071)) (node (node (lf 1946378261) (lf 123157785346106) (lf 1946378261) (lf 1946378261)) (lf 68723570810925) (lf 53332555767885) (lf 1711436585663037500)) (node (node (lf 11476967587) (lf 131956831289446) (lf 11476967587) (lf 11476967587)) (lf 5033730115) (lf 1585320401457348640) (lf 3162395)) (node (lf 129205167055019) (lf 6241787981) (lf 1974441) (lf 3457359))) (node (node (node (lf 117110136283283) (lf 3539327) (lf 117110136283283) (lf 117110136283283)) (lf 103915996881045) (lf 990909030104334484) (lf 131407411994831)) (node (node (lf 14832378013) (lf 138551351017536) (lf 14832378013) (lf 14832378013)) (lf 139101174472861) (lf 139103322218701) (lf 1720444884026638398)) (node (lf 99517145063587) (lf 1613893) (lf 7181459523) (lf 3424553)) (node (lf 12684992683) (lf 5436465223) (lf 1071986469458690250) (lf 3359067)))) (node (node (node (node (lf 1376393) (lf 3359079) (lf 1376393) (lf 1376393)) (lf 11879702695) (lf 1712209) (lf 68726792429613)) (node (node (lf 1253401) (lf 116559507521576) (lf 1253401) (lf 1253401)) (lf 33539064487979) (lf 123159665344664) (lf 16175177937)) (node (node (lf 12819095703) (lf 139652204838996) (lf 12819095703) (lf 12819095703)) (lf 12953575583) (lf 52232909938719) (lf 3482023)) (node (lf 11745419427) (lf 127008023109831) (lf 15906676963) (lf 3359035))) (node (node (node (lf 1543675923) (lf 3441009) (lf 1543675923) (lf 1543675923)) (lf 62126769446957) (lf 5704933443) (lf 9298240007368016167116)) (node (node (lf 10404368998033204142098) (lf 123157382692916) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35738222026805) (lf 999920078253867210) (lf 1851602)) (node (node (lf 1008894837821505688) (lf 125359358771296) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 11806208975238779502624) (lf 140202699579599) (lf 3293455)) (node (lf 58827831877675) (lf 129207314784459) (lf 16040911075) (lf 3178821))) (node (node (node (lf 1220629) (lf 3391869) (lf 1220629) (lf 1220629)) (lf 11289668610479358230546) (lf 8043744303020015894674) (lf 61030076833871)) (node (node (lf 4093911069) (lf 131953878499386) (lf 4093911069) (lf 4093911069)) (lf 106115557187757) (lf 68725987057693) (lf 14020088509751603462204)) (node (node (lf 15235113123) (lf 138554169589866) (lf 15235113123) (lf 15235113123)) (lf 5570617411) (lf 15101321425) (lf 3490077)) (node (lf 1053944579064430763) (lf 13758980293) (lf 59930564976683) (lf 3375445))) (node (node (node (lf 810733705035423890) (lf 105563317338136) (lf 810733705035423890) (lf 810733705035423890)) (lf 103366241058964) (lf 12618104422856248672278) (lf 140203773452495)) (node (node (lf 2214846491) (lf 1785946) (lf 2214846491) (lf 2214846491)) (lf 9298023808194401632412) (lf 9298167940976811344076) (lf 17114710238)) (node (lf 99517413531813) (lf 1459212463857246274) (lf 15772459235) (lf 3244331)) (node (lf 15906250925) (lf 6375989323) (lf 1071985919098699946) (lf 3318163)))) (node (node (node (node (lf 1679517) (lf 3506535) (lf 1679517) (lf 1679517)) (lf 12819226795) (lf 1513271052884099148) (lf 132507057873101)) (node (node (lf 18143619751945) (lf 125355600674856) (lf 18143619751945) (lf 18143619751945)) (lf 11584834534455804051482) (lf 52232909840411) (lf 974965)) (node (node (lf 35736342749209) (lf 126458199326806) (lf 35736342749209) (lf 35736342749209)) (lf 12819325103) (lf 69825364418591) (lf 3227913)) (node (lf 1035923583082487970) (lf 126458200178887) (lf 15906676933) (lf 3522875))) (node (node (node (lf 1812127763) (lf 3539313) (lf 1812127763) (lf 1812127763)) (lf 132503030849709) (lf 5839151123) (lf 9298226494919463764140)) (node (node (lf 102815008776339) (lf 131953475846196) (lf 102815008776339) (lf 102815008776339)) (lf 33539064504365) (lf 999919527894007962) (lf 7852564565)) (node (node (lf 2885984291) (lf 138553498501216) (lf 2885984291) (lf 2885984291)) (lf 106115691421857) (lf 9371954918371161194654) (lf 3195157)) (node (lf 10994736874783114616866) (lf 129207314768067) (lf 1071983720075411622) (lf 3162439))) (node (node (node (lf 46732801122323) (lf 3506557) (lf 46732801122323) (lf 46732801122323)) (lf 29140480991253) (lf 12544308438262509879364) (lf 69826438291535)) (node (node (lf 6241624093) (lf 116561118134336) (lf 6241624093) (lf 6241624093)) (lf 103916399665309) (lf 123709890977997) (lf 16980345020)) (node (node (lf 55528088969251) (lf 139654889193596) (lf 55528088969251) (lf 55528088969251)) (lf 14161584323) (lf 1859683) (lf 3211553)) (node (lf 7315234859) (lf 14832771277) (lf 13355938164705535475754) (lf 3490133))) (node (node (node (lf 47830433718291) (lf 119856968712216) (lf 47830433718291) (lf 47830433718291)) (lf 1556630) (lf 14430134423) (lf 8855513644349823500462)) (node (node (lf 2080595991) (lf 1917034) (lf 2080595991) (lf 2080595991)) (lf 35738356244511) (lf 9298167940976408625308) (lf 140203706269886)) (node (lf 1026915284316102818) (lf 125908377247941) (lf 15504007363) (lf 3457325)) (node (lf 8707709976289488486564) (lf 7449862223) (lf 62129722712109) (lf 3440993))))) (node (node (node (node (node (lf 141841429446674) (lf 3195235) (lf 141841429446674) (lf 141841429446674)) (lf 7449485359) (lf 13893198023) (lf 68726792478765)) (node (node (lf 10268893331) (lf 131951596797976) (lf 10268893331) (lf 10268893331)) (lf 35737953542169) (lf 1761493) (lf 62129856946257)) (node (node (lf 86441664369572614550798358) (lf 119860995244116) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 69823216705567) (lf 53332690034719) (lf 3227907)) (node (lf 56628003282983) (lf 125358554316997) (lf 1876069) (lf 3375413))) (node (node (node (lf 647215) (lf 3506539) (lf 647215) (lf 647215)) (lf 8781505959783715651750) (lf 123159329751244) (lf 139104127639757)) (node (node (lf 10805780629) (lf 139649252048936) (lf 10805780629) (lf 10805780629)) (lf 105015911211163) (lf 121510733439179) (lf 974931)) (node (node (lf 53330676293657) (lf 123159932829786) (lf 53330676293657) (lf 53330676293657)) (lf 17114325167) (lf 140202833862863) (lf 3260685)) (node (lf 10920724719606218145828) (lf 58829979607107) (lf 1892455) (lf 3375425))) (node (node (node (lf 10134659219) (lf 3506547) (lf 10134659219) (lf 10134659219)) (lf 864788446912544936) (lf 14295916739) (lf 62129856929839)) (node (node (lf 981886983818403986) (lf 116560715481146) (lf 981886983818403986) (lf 981886983818403986)) (lf 35738221977645) (lf 53332555816989) (lf 7986798679)) (node (node (lf 6644129827) (lf 138553766936676) (lf 6644129827) (lf 6644129827)) (lf 106115624206496) (lf 53332689952801) (lf 3277079)) (node (lf 129205167038635) (lf 5167996997) (lf 1974501) (lf 3244363))) (node (node (node (lf 10182836931263069331474) (lf 3441023) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 93091568007182266614972436) (lf 121510330785941) (lf 140203907735759)) (node (node (lf 14832345243) (lf 126456722931776) (lf 14832345243) (lf 14832345243)) (lf 106115557138589) (lf 121510733455517) (lf 1720444884563640414)) (node (lf 55528894341157) (lf 14161633475) (lf 7181492323) (lf 3211559)) (node (lf 90673421238059478307651620) (lf 8707854109071898132676) (lf 130307900137643) (lf 3473751)))) (node (node (node (node (lf 13020446866) (lf 3457381) (lf 13020446866) (lf 13020446866)) (lf 4228243495) (lf 16040714439) (lf 68727060930637)) (node (node (lf 14429642899) (lf 102265856147496) (lf 14429642899) (lf 14429642899)) (lf 1531963) (lf 1843413) (lf 16175194349)) (node (node (lf 10671579287) (lf 128657088397396) (lf 10671579287) (lf 10671579287)) (lf 106115691405471) (lf 69825498701903) (lf 3350935)) (node (lf 11342766243) (lf 1468229558850871362) (lf 13134568224772871192612) (lf 3506485))) (node (node (node (lf 1695919) (lf 3285391) (lf 1695919) (lf 1695919)) (lf 62126769446959) (lf 1728595) (lf 139104396091565)) (node (node (lf 50031738740763) (lf 116560312827956) (lf 50031738740763) (lf 50031738740763)) (lf 103366643761306) (lf 122610245066907) (lf 679987)) (node (node (lf 106113677893785) (lf 131956025983066) (lf 106113677893785) (lf 106113677893785)) (lf 35738356260897) (lf 122610245099679) (lf 3211535)) (node (lf 11879653541) (lf 120410416455883) (lf 13208400242012121219110) (lf 3506497))) (node (node (node (lf 14161207443) (lf 3187075) (lf 14161207443) (lf 14161207443)) (lf 3557187603) (lf 14430134419) (lf 69826572574799)) (node (node (lf 4093878299) (lf 125356808634426) (lf 4093878299) (lf 4093878299)) (lf 68723570810909) (lf 68725987057749) (lf 1711436585662906428)) (node (node (lf 15235063971) (lf 138553901154406) (lf 15235063971) (lf 15235063971)) (lf 5570601027) (lf 12986944728738600452128) (lf 3195163)) (node (lf 129205167022243) (lf 6241755205) (lf 131956832239784) (lf 3178833))) (node (node (node (lf 99516339658901) (lf 92369177608216) (lf 99516339658901) (lf 99516339658901)) (lf 12617949348) (lf 1761367) (lf 131407411994799)) (node (node (lf 12684861589) (lf 139650862661696) (lf 12684861589) (lf 12684861589)) (lf 139100905971885) (lf 139103322218653) (lf 14093884494345342271550)) (node (lf 99517413499043) (lf 46734412128323) (lf 7181459491) (lf 3457321)) (node (lf 15906218155) (lf 6376005711) (lf 1071986469458690218) (lf 3391835)))) (node (node (node (node (lf 368669) (lf 3408231) (lf 368669) (lf 368669)) (lf 12819243183) (lf 62128917192783) (lf 110016382146554406048989228)) (node (node (lf 18143619768341) (lf 117659019165736) (lf 18143619768341) (lf 18143619768341)) (lf 34638576115755) (lf 1794139) (lf 16175177905)) (node (node (lf 14966579351) (lf 119861129461846) (lf 14966579351) (lf 14966579351)) (lf 17114341567) (lf 69825364451407) (lf 3514795)) (node (lf 127005338427555) (lf 117661570228418) (lf 15369789637) (lf 3391803))) (node (node (node (lf 1812111379) (lf 3457393) (lf 1812111379) (lf 1812111379)) (lf 62126769446953) (lf 5704933395) (lf 9298240007368016167084)) (node (node (lf 120407194837147) (lf 125356405981236) (lf 120407194837147) (lf 120407194837147)) (lf 35738222026797) (lf 999920078253867162) (lf 8389566565)) (node (node (lf 1008911880453062808) (lf 126458870415456) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 11806208975238511067168) (lf 140202699579551) (lf 3326223)) (node (lf 58827831894059) (lf 120410416439491) (lf 15504007335) (lf 3195205))) (node (node (node (lf 29138736029715) (lf 3416479) (lf 29138736029715) (lf 29138736029715)) (lf 1482805) (lf 1744981) (lf 61030076833839)) (node (node (lf 6241394717) (lf 138550948364346) (lf 6241394717) (lf 6241394717)) (lf 106115557187741) (lf 68725718556749) (lf 139104127525053)) (node (node (lf 1017906985415508131) (lf 139653681234026) (lf 1017906985415508131) (lf 1017906985415508131)) (lf 6644359235) (lf 15101321377) (lf 3408159)) (node (lf 1417261) (lf 14832738507) (lf 61030076801099) (lf 3391829))) (node (node (node (lf 954848893111279762) (lf 1245208) (lf 954848893111279762) (lf 954848893111279762)) (lf 103366241058964) (lf 12618104419007622332438) (lf 140203773452463)) (node (node (lf 2214846487) (lf 1835104) (lf 2214846487) (lf 2214846487)) (lf 9298010295745849426076) (lf 8265136760400524181660) (lf 17114710206)) (node (lf 125906229469349) (lf 1459221259950268482) (lf 15369789635) (lf 3260715)) (node (lf 12684992677) (lf 7449731147) (lf 1941613) (lf 3342687)))) (node (node (node (node (lf 1679533) (lf 3359083) (lf 1679533) (lf 1679533)) (lf 16040452267) (lf 123709085573325) (lf 132507057873069)) (node (node (lf 10330428900450345598996) (lf 126455112319016) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11584825526706189451290) (lf 12765570287955625001034) (lf 958563)) (node (node (lf 53328528793625) (lf 128657222615126) (lf 53328528793625) (lf 53328528793625)) (lf 12819325087) (lf 105784551419033653416149022) (lf 3326217)) (node (lf 1384489) (lf 1663051) (lf 15906676901) (lf 3277117))) (node (node (node (lf 3422740499) (lf 3359091) (lf 3422740499) (lf 3422740499)) (lf 106114751783081) (lf 6107586627) (lf 9298240007367613317292)) (node (node (lf 120409073901723) (lf 138550545711156) (lf 120409073901723) (lf 120409073901723)) (lf 33539064504349) (lf 1810525) (lf 7852564533)) (node (node (lf 6644080675) (lf 139653010145376) (lf 6644080675) (lf 6644080675)) (lf 869299194305052832) (lf 9371954918370892693662) (lf 3227925)) (node (lf 102816082665643) (lf 981897982156300482) (lf 1892581) (lf 3227975))) (node (node (node (lf 29139004497941) (lf 3539325) (lf 29139004497941) (lf 29139004497941)) (lf 31339638464533) (lf 12544308438262509879316) (lf 69826438291503)) (node (node (lf 85837127663781805736280084) (lf 117660629778496) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 139100906021045) (lf 139103322218715) (lf 139104060407996)) (node (lf 55528894275619) (lf 15235326147) (lf 6913040483) (lf 3277089)) (node (lf 7315267629) (lf 15906513101) (lf 109411845445267746617638954) (lf 3539285))) (node (node (node (lf 47830836387863) (lf 123155503644696) (lf 47830836387863) (lf 47830836387863)) (lf 1360022) (lf 14967038103) (lf 9372026984762365821102)) (node (node (lf 4228112411) (lf 1966192) (lf 4228112411) (lf 4228112411)) (lf 69823350956091) (lf 1826911) (lf 3162371)) (node (lf 1026919682631073957) (lf 116561924366530) (lf 15504007331) (lf 3211569)) (node (lf 1433647) (lf 100949364644900102929465414) (lf 68726792478821) (lf 3473761))))) (node (node (node (node (node (lf 1335443) (lf 3375461) (lf 1335443) (lf 1335443)) (lf 3154468903) (lf 14966972619) (lf 68727060930661)) (node (node (lf 10671562903) (lf 138548666662936) (lf 10671562903) (lf 10671562903)) (lf 31339638497305) (lf 1843415) (lf 62129856946225)) (node (node (lf 10805829787) (lf 123159530176596) (lf 10805829787) (lf 10805829787)) (lf 11732417495893935505438) (lf 53332690001999) (lf 3260675)) (node (lf 56628003266595) (lf 56630687883331) (lf 59930162520133) (lf 3391797))) (node (node (node (lf 148439304618014) (lf 3539307) (lf 148439304618014) (lf 148439304618014)) (lf 1450033) (lf 131955422773452) (lf 139104127639725)) (node (node (lf 720660063086346376) (lf 102266661453876) (lf 720660063086346376) (lf 720660063086346376)) (lf 104466222637226) (lf 121510733439131) (lf 974899)) (node (node (lf 10625612834976808796184) (lf 125358956118106) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 17114325151) (lf 140202833862815) (lf 3293453)) (node (lf 10920724719606218145800) (lf 12175256455500821782594) (lf 61029808365639) (lf 3408193))) (node (node (node (lf 10403094675) (lf 3539315) (lf 10403094675) (lf 10403094675)) (lf 1080961229026328744) (lf 14295916691) (lf 69826572574823)) (node (node (lf 1286173) (lf 117660227125306) (lf 1286173) (lf 1286173)) (lf 35738221977629) (lf 68725718605909) (lf 2072701)) (node (node (lf 87650737709102135901454371) (lf 139653278580836) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115489988768) (lf 53332555735073) (lf 3424537)) (node (lf 102816082649251) (lf 7315497035) (lf 16175112361) (lf 3260747))) (node (node (node (lf 10182981046451145187346) (lf 3473791) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 93091568025196665124454420) (lf 14295802005) (lf 140203907735727)) (node (node (lf 10805813397) (lf 128655746220096) (lf 10805813397) (lf 10805813397)) (lf 139101174472885) (lf 139103053766861) (lf 1720444884563640382)) (node (lf 10773132750418941878306) (lf 15235375299) (lf 6913024067) (lf 3309863)) (node (lf 11879686315) (lf 1695823) (lf 131407411962027) (lf 3490135)))) (node (node (node (node (lf 17716936713) (lf 3506533) (lf 17716936713) (lf 17716936713)) (lf 7449600047) (lf 16040845519) (lf 68727060930605)) (node (node (lf 14429708439) (lf 105564391079976) (lf 14429708439) (lf 14429708439)) (lf 34638710399019) (lf 1745049) (lf 16175194321)) (node (node (lf 12819095707) (lf 131955623329876) (lf 12819095707) (lf 12819095707)) (lf 140200686117051) (lf 69825498701855) (lf 3416479)) (node (lf 11745435815) (lf 118211393151171) (lf 13134604253569890156580) (lf 3522869))) (node (node (node (lf 13825851550) (lf 3375473) (lf 13825851550) (lf 13825851550)) (lf 35737416605737) (lf 5839167571) (lf 139104127590605)) (node (node (lf 50031738707987) (lf 117659824472116) (lf 50031738707987) (lf 50031738707987)) (lf 104466155389082) (lf 122610245001371) (lf 13651122103079349665842)) (node (node (lf 123708011454621) (lf 138553095848026) (lf 123708011454621) (lf 123708011454621)) (lf 11806208975238779568176) (lf 140202699612367) (lf 3244303)) (node (lf 792726454291169416) (lf 129206509478091) (lf 13208364209366475784230) (lf 3522881))) (node (node (node (lf 14161240211) (lf 3219847) (lf 14161240211) (lf 14161240211)) (lf 3959840803) (lf 14698569923) (lf 69826572574767)) (node (node (lf 6241361947) (lf 126456320278586) (lf 6241361947) (lf 6241361947)) (lf 95507501207548606221221916) (lf 53332555767837) (lf 1711436585126035516)) (node (node (lf 11476983971) (lf 139653412798566) (lf 11476983971) (lf 11476983971)) (lf 6644342851) (lf 1585320401457250336) (lf 3244315)) (node (lf 837765199746654370) (lf 7315497029) (lf 1925227) (lf 3211601))) (node (node (node (lf 117110136316053) (lf 98966247473176) (lf 117110136316053) (lf 117110136316053)) (lf 12617949332) (lf 12618104422856248672326) (lf 140203773485263)) (node (node (lf 14832345237) (lf 1736788) (lf 14832345237) (lf 14832345237)) (lf 139100905971869) (lf 139103053717709) (lf 14093884494345342271550)) (node (lf 125905692565667) (lf 55531042021443) (lf 106993846205060452603936802) (lf 3162411)) (node (lf 11879686309) (lf 7449747535) (lf 1071986469458493610) (lf 3440987)))) (node (node (node (node (lf 147339658756124) (lf 3424615) (lf 147339658756124) (lf 147339658756124)) (lf 16040468655) (lf 62128917192781) (lf 132507057873125)) (node (node (lf 18143619768329) (lf 119858042454056) (lf 18143619768329) (lf 18143619768329)) (lf 34638576115739) (lf 52233044189259) (lf 16174948529)) (node (node (lf 14966841503) (lf 123159664394326) (lf 14966841503) (lf 14966841503)) (lf 140200686117039) (lf 69825364451359) (lf 3547567)) (node (lf 15503515811) (lf 126457663250626) (lf 15369789605) (lf 3440955))) (node (node (node (lf 3422724115) (lf 3482023) (lf 3422724115) (lf 3422724115)) (lf 11215908654132681343016) (lf 6107619411) (lf 8855504637150434525356)) (node (node (lf 102814874558611) (lf 126455917625396) (lf 102814874558611) (lf 102814874558611)) (lf 35738222026781) (lf 999920078253801626) (lf 8389566549)) (node (node (lf 1335331) (lf 128657893703776) (lf 1335331) (lf 1335331)) (lf 11806208974138999439392) (lf 9371954918371161194702) (lf 3490067)) (node (lf 58827831861283) (lf 129206509461699) (lf 16040911015) (lf 3227973))) (node (node (node (lf 46730922074131) (lf 3441021) (lf 46730922074131) (lf 46730922074131)) (lf 33538661834789) (lf 51132995624981) (lf 69826438324303)) (node (node (lf 4093878293) (lf 139650460008506) (lf 4093878293) (lf 4093878293)) (lf 139101174472891) (lf 68725718556701) (lf 16980476124)) (node (node (lf 1351717) (lf 138554572243056) (lf 1351717) (lf 1351717)) (lf 6644392003) (lf 15101304993) (lf 3522847)) (node (lf 3288703019) (lf 15906480331) (lf 61030076801067) (lf 3424597))) (node (node (node (lf 954862087519273109) (lf 116558433779736) (lf 954862087519273109) (lf 954862087519273109)) (lf 12819161239) (lf 12618104422856248573974) (lf 9372026984762366017742)) (node (node (lf 4228128799) (lf 1867876) (lf 4228128799) (lf 4228128799)) (lf 9298023808193998979228) (lf 9298167940976811344028) (lf 17114579134)) (node (lf 125906229502117) (lf 125907840311491) (lf 15369789603) (lf 3309867)) (node (lf 15906218149) (lf 6375989319) (lf 62129722712165) (lf 3375457)))) (node (node (node (node (lf 13691617436) (lf 3391851) (lf 13691617436) (lf 13691617436)) (lf 12819226791) (lf 132505178595533) (lf 139104127639781)) (node (node (lf 10330428900450345598984) (lf 128654135607336) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 11584834533905444192282) (lf 12765570287955625000986) (lf 958547)) (node (node (lf 53330676293663) (lf 131955757547606) (lf 53330676293663) (lf 53330676293663)) (lf 17114325179) (lf 123710025195727) (lf 3178765)) (node (lf 26940786663461) (lf 58829040083011) (lf 15369543845) (lf 3162431))) (node (node (node (lf 3422773267) (lf 3391859) (lf 3422773267) (lf 3422773267)) (lf 132504104607919) (lf 6107586579) (lf 1957999)) (node (node (lf 120409073868947) (lf 139650057355316) (lf 120409073868947) (lf 120409073868947)) (lf 68723570860085) (lf 53332555817045) (lf 7852433461)) (node (node (lf 2886000675) (lf 126459138850916) (lf 2886000675) (lf 2886000675)) (lf 106115624304816) (lf 1843297) (lf 3277077)) (node (lf 129204361732267) (lf 1053955576194228418) (lf 15504023721) (lf 3342663))) (node (node (node (lf 46731190542357) (lf 3359103) (lf 46731190542357) (lf 46731190542357)) (lf 93089501971846011145191444) (lf 12544308434414017740820) (lf 140203907735787)) (node (node (lf 10805813403) (lf 119859653066816) (lf 10805813403) (lf 10805813403)) (lf 139100906021037) (lf 123709890977949) (lf 139104060407996)) (node (lf 29140078370853) (lf 13624729795) (lf 7181475939) (lf 3457315)) (node (lf 4094009381) (lf 14832738501) (lf 13355938164155175485482) (lf 3359063))) (node (node (node (lf 47830836371475) (lf 125354526933016) (lf 47830836371475) (lf 47830836371475)) (lf 12752044182) (lf 14430036119) (lf 9372026984762097385646)) (node (node (lf 6375596059) (lf 2064508) (lf 6375596059) (lf 6375596059)) (lf 69823350956079) (lf 53332690034775) (lf 3187075)) (node (lf 1368103) (lf 125358017388738) (lf 15772442819) (lf 3309873)) (node (lf 3288719403) (lf 14027448523) (lf 59930565189709) (lf 3490145))))))
set_option maxRecDepth 524288 in
private def p1825502 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x110c27186db14b62c6e25981f901c626a400f40d390ae1fec26986cd01a6152a58cc899127224f4465823505fa0cba58bc21d03a12c5627884ef003d2c4e27584ed003d2c46283854f07d611ba587c01b003a0bc2586c11706512c2e138826d01da01d2584c313160f021c13d4b0591a20ae4473483f907e1aba581c66715f92c0633383210de92bfe57d8af70dee268c57ec327005d2bee3338af9864a1bd257bc5350a6600ba57ac535005d2bce35f86bd12112bc61ed869895df00bc19385350ded2b9e0b18ae7152d2bb625a84b706ca0efa575c55d0abe2522574c0e309711cae426872a95cf27741304ae586b20efa571c5ab14661622570c0ed14392a3e3578a8f08dd2b7e01380810e6220b43a24add8492098256dc45b101a163a563c6c5158d2b662fe86c895af1b2450b845a8faf212c3eb4ad58cd21bca569c7110b15202e425880a95a3263c359474790961d1a567c6070b222aac3644acd8bd20aba565c5710d652b2602582a8958f11bc2d58ac590321f92561c9e10f552b0654986e4957f0be413c4abd85921ae436649e1906e20d23edc7db13c2098a55dc2fd0dcd2ae62fb8ab688a7001c0058452956f157c2c5472f8e5e009a3ffc8010ffd2ad62fc86c894fb002405f8a7c936326c42ed4ab38c0e1622558c2b10d992abe15f86cc955b191c3724aab938e214242fc85f155321844174aa78cfe17aa552ca390d992a8e51c86e49543152c3668a9f90a61fe254ec2f90d162a6e31f86f495332a443594a978d7a058c4e1419f833e1a2a3dec7bd004d2a56092854a9527219440bc84b102d2a4600380090b052a3e3f08855107d2a3635f8a6c951708d43454a89885e116a543c6430dc92a1622880c09453157c2fb86431452162a541c42f08b92a060cb85ba94ff137436d4a7d877e12ea4f6c2fd13d91ebe2c186b28e2f1c5c3d74a7b8ca216aa53cc5090dc929de21784cd08ba29d650b86d08e231c444054a738ca216b2538c5fd0d95264e2af85ff06e21622380c84f0e011c0e381836f132525ee4bd802694df177c2ed83c7074d1c7e38f801694db10bc4f3c06108b91bfe4f385888dfb1bfc37e4a6b80c2098a4fac44913e929a60d981b7093e127405580af074a0e844b94a678d461a6c0b18a6114cb27742c54a6385fa1baa530c6a70d36297e0308163050e09923e0c84d0f8129761ac83d30705296e22184b493e329644f4862b13e1296636d86d909e228724f4c2eb13d1295e52b84eb0c5e1b5a52bc9f30dae1b6427689e894ab26a41de4a5387be0df2528c933090e2462527c8f5149b121c4784a49948a18bc3188a4894972914316862b1493262c00f8a4785d61b6a522c6d70db20ba44c5c4e91315290e18a86f694830b9c1374a0181d60f8c5004a3f83ee007a51ec1f5003d28ee3648a3993b6214232fc65f0de51c6638c885f142128de4e8846e946b212c3f147df90c21f7a519c9c7100d1e8601383070e6220b43d04a31883a0f92516c2ef05da28b2517c5730d65280e3a0884d0eb10fb61f68a02945b18ac00f473585a209b2386c0270e1a1cd2515c2bf053528a650f86e4944f0be413d47d58faa21543fc4a258d82196c3724a23817e0aba510c2e70db51dae425876a943f276c4034a1d8c56280250dc31504f528663888788942f1c443eb45918c8e15742d5458d8b1a1a742c84a15861209ea509c31f0551284628486c30dd1283e2998a0d8ce61bca505c9db0fed282610f802e940f1e1c3d34a058a9e280e1f786e48f0f21543c3480990aa2022500c62d003d1d2640087488e9721343a549ff8dd20fec37349fd804e02cc396874d909e1d324fdc46f07f21b924fcc2e706811db615c86cc8e271c4c3b649f78d5e1e14430883c93eb14a41dc84ba93e718c400f49f189de1b5a429c85510a51c3e38788530d9927be4ed878493db140c374478f8e2e1e3a4f5c667005d27a6174801e8e2b1c543ed49e788be203640688370fb1279613289e38fb62786400878c93bf21543ea49dd93321e2a4edc86110bd2766295848284d3130c366425f84be1a8413449d785321e4e38c879293ab187c36c49d3871211bc1fd85aa93a31f8c42588648f7b1cbc42487bc939f0c9c4e6c325005d272e3a88775905a1dd24e4c249057e09824e3c861102527161ef801e938715742c549c185c6007a4d4c3d5135126fe0ff81b8937b0d2c1e283a706ea26ee3e0884d0f6526e60e685f2936f157c2fb85da936b157c2fe85d89367157c2fe896b0bb226c6428881d90c220724d7c223005d25ae35c896a935b0f5c0f6801e9357071c15749a987ae1b5a4d3c323064200ba4d2c5770d65268e33286f2903320dc40c496792ce00124d0c05308b9267e15481170969267605f84b49337101c01749998e2620324cbc52f005d26562bc86b293271c040024971800a05944b849918972263e228898d889e00324c5c4e7003d2626170896e930f0b8416f801e930b17b42f981f907ae007a4c1c0b912dd26061d9801e92ff19c44bec66f005d25ee3968979802e1c0c39049778c8216b237ec6fd000925d62c0800c92e700144b8c0170dfa213438f496f8c4e189400f496d85a20aa24b5c2c90d9525a636285aa92cf009c380884f0e59259639680268e231c4442b496386ba0d642f5496188961134006495f82d609c24aec0e1003d) (q (ReplayFast.packedGroup 6 0xd041a287c10e5625e41a882b1044e0ea40da81e58c02079214bc931172a22fc456888b116622d445888af097e10c45cc89df0f2a116c24f849d06e20dbc05680ab015e1e8c237875f10d21ba43728303052e0fd44b2879b0ac61c023d1c80907e22e8c3cd824f0e0a2e3c3e28723075218043d14ba38aba158c5c74b99915a22cc4578431097e1f843fc886308e6152c37480f506060bf45cc8b78972b09244988b9512262424449890312222ddc46d8905086e2e8c3ca879b0aba15842b1855f121a2e9425e849f093a02b40578701171e11bc3af88690dd21b9418183f512c92e9636b86db05d625ba5d1c905086e1f845cfc473173701e413d4b95849224c45ca889b1266251c48c8927097e10dc5cd89df0f2a1e6c22d8a83093e12741a7806100b602b41e28b9f08de2e861f887bb86ea1ecc3dd86fd0ad20e325cfc75f0fbe21a43fb86e906060bf45bc4b9d86062b7a5cdc437097e1da43f087f910c611cc2a586e900f2046407a830305fa238c5bc8345050e025c13f822702fe069a5cac8f3172a22425ccc09309252e5e3cd8862972b24c447886af11e92e462fa86d68d5f10c412484bf17221f843fc846f08e615242a583eb01ea1abc14182871406127c3f787d7171a1d52501c0f5015602bc0938a0301011abe1f5816308621abc2b08563171a1f4c3ee87810f1e127c24e8add015602bc1e18b7c971b158c2b0855d1506016c5c646af82c610c412487550eae1abc3f787150f1e127c24e8a830fda2b7405583c300c20aec5c9c1270e161d725c8c4bf086209244ef87870f2a1e6c22d8a830fda127c24e855d0ac2158c2af837100c6018402d80ad171e11bc3ef87f70a92152c1f487c3824e0ea43e1875c971f0fc45c6c38d171700143df4b898492277c3c3879b04ca2b742b0856300c6016c15d86fd0e3e2e1e265837108b52e161d487050f892e0e45988b109fe22ba5c0c907120a13fc4814b7f90fa2de443d4b7d857625ca5bdc759024d2de621884bf0a92152c1f687250eba049c06480d1093e11743eb87ee96ef0bf43f689ef0dd12dd63a689648e77259439d806496e725943d883a896e310dc23947ed85661fb2498c93116e22494288891696e3140c2848914926324f449184ff126106fe0df85ee96df073431a4b6d882e10544bd4b6b80e20b941374b6986f6168a5b3c21d044205525b2c1950b752d3e01684070be61f2c0e74a738aca1b04539486192aa17f44a348558c821762427c1110181213657585fd0b11212e2af8588907f20fc4a885fd12852126014853c8a77160435945378a7600ac29b4847888a21162bf86b29087045404848418d660534136483f8bf2181c4a0483d888e1aca41bc08d04f520b615f86070fe62864365480580360302400c5eb0f9618f20bcc14b02f11fce0b189be8fe309c413781f502f51fb612487eb8506058c13047e787760da23e5c5eb03da17ca3e3c12505120cda0bcc1e902f11e8e0b089c2802f1e8c00b40058f46001238ec7a30e39009e3f980268e131fcc3844725905a1c92385c82d0e151c1e41687068f8720b43e3473390921cca382c8490e091cf6424873c8e37212438d456f909e15ba3d8c84f0f851dc642787708e77213c39d479f909a1e7a3b7c84d0edd1d0642687408eab212c3aa479b90aa20fa3cac8550fd91e0e42a87948ea721843a9478190c21faa082c7b102091dee3d8879a81bb200406e40439002010a3bcc8010fe11d7e40087e687fb20dc1fe41e5906e07920a3c837028d1abe42386ae8eaf2114357475590821aba3a9c83d0d5d1cde42186ae8adf20142b743fd8f960ff2129c78304a51cce3c0825283cb1dec0f247318ef207920a3c75f028d04163ab81048e531d5408240dd8ea60372021c7370085009e39980268e4b1cc401340178e52005a391c723002d1c2e3928016800b1c2c00247098e120012383c70700091c163828004937316044dc4ae78d7a2b9a56dc6bb15b52b8e2ae8ae294ef1adc53b49d38d8a274a53ec45114f9017635c805c955f1ae45a74a798d8629e22c8c6c10b2129c635a8a7093931ae455749938d76264a4dfc6b91391075e0eb89be95cb0f4c5724b63824a0a141984b6181e213ec5afc01d05ed2d761dc84b2940328041a34b5b90be1b9a5acc3b90af219ac2f54b4d931e12ca411c8371045207e2f284b88f13212c3c4472d90aa207a390c0df068118165a78657004e1cb44278721169a1814301801696af03941544b5582220aa204ec0550139280636c8a010db5187630d861d003d2d4e0e282a68e571cac0134b5183da07425a7c4d3059a1b325a6c6cb0d920b3416584d1002d017602e82cd04c5036606c82628e4f005c3f98726969717e43654835898624123fec835106e1ff25a4c0eb003d2d1e5438b4594722ad2380c70100091ede00b83730e4621243db47b5909e1ed25a1c2d70db11f8e42587e308e52d062fb890c967f053c1534b3d90be1a2a59dc4c30d912ce651c86ca966f07a41534b358ca21b92599c1cd054d2cc62fc890c965f05d439a4b2d88921aca554c10701be04ca409caa910252cae21b890496531a2c3658b2790a620c231ac2af054e038c4c246338c66007431a404f809e2a623ddc84d0f752c962ae86c10c8e16b20c8c19104f12c8e4a786c312352c860cb8280963f006c00c8636963b) (ReplayFast.packedGroup 6 0x2ec607884f496f322ac5bc88f2970b27443724b7991ea10dc12485c50b0a2e345bc8b8508dd2de63f0875f13be21a437486e505fa191c5bc890f00c212fc22e4b85886e23bc47e84bf0c8e1b9443288690fae1d543ff8b8496f31d7c3ef88690fee1ba437283050606191c5bc890e852f051c14b88fe975b28445b18b9f8e2e21aa14bc90111560a5c47a4b91846a0a0c1974b8d8b7a23e214bc93111e20a5c4794b8390ca218c43587890f061c5c131829b16c60cc4064803501e602cc033873d0e9d0a5e1248437052e2e3444782fd05662844432886310d628d43aa87830e2e11bc239829905362d8c1aa8145015a02bc5c14b8d8f46227c5c085bd11392e062b286510f362df643186e4852f10dc1248455052e0bf414182b314222194431886b0f1228d43aa87830e2e2b74131846f08e60a6c5b1815900660d540558bb2852f2df42de82970aca23e25becba911b10a5e21b82490f36218c37285bd052e17145be864712a21e8c4744b7d91ca1e8c4a44297950e19442e2894a828f23dc29b828d028e0a5a260c305060625ea0a3c931028e23c2238c6e5150e19440f2c91f0b82246a0a3c8f3086e23d423882f9028e22f4451895b0492058c50888650f1228d43aa84730ac2158c5c684c509822df42478886828f051c455418182c20ad411781b303c9051e17c843704922e043a987570f361cdc54788070fee1e143af877910c611cc37488a502c61fb45d88b91097a2c5424e854b093e29a40ea83a306a20e8407a80ab015e25e4391870512ca06040a34b9182c6123c444828715ba0ac436f85f50b152e065c08b9111492e062af85630ac2092417c8b8117621fb414182b30f0a1e1c3c987a705360a6419780af045208bc382877303752e060b185630ac20be421b8b77142221945c68789146a1314260847316fa2eb42af848f170111c621b8471117e22f45da8b9f14212ed617e88a90f4622e45da8b9f90ca28d45cf4bb58dca2a1c32888bb0b8222da5d7c0af12e511c621b824908e222944518b910f36218c37482fd111e1e8c44f89f1150e22825c8c55f113e1e8c44782fd05662844435871716c6123c4364471849210dc2388b91175e256c5088865171a1d525d7c249086e2ebc3a987570f361d543fb87850ef2218c3cb854b0fda1ba408c88ed176229a414c82b106812ebe21b855b0abe2ebc2788b8d0dd22ec44aa8b150fda25bc3c286d90f0207ac24e839d0be12e362b185610aba10dc4328863146a1e545c64b91849210dc5da87530f36201c43186e917212ed626084c5097a058c21b85610ac62ebc4ad8a1110ca123c3c48a35110e11cc5bec28700f62df456e4baf8abe2ebc5d889550fda0a0c15987870dae1e9c30c832f046a25625d7c5630ac2058c1248437142221944318789146a1e0c23986db0562099c56e829b00660a1c0568b838e021d0c0404b818f46220a238c163049210dc22a8b810ea61d5c3cd8737151e201c3fb87850ebe1de443187ed08e62e0c476847117232e444ad44718fda058c1248437093e12742a5829104ce02542384b9182c612f45c8858a9707040418186e507f21c94395873f0eba2ebc24f854b01562e0a5d7c249098a130438f82bb04ce2b74019828700cd2e0647f85630ac2058c124843708aa2e043c38795175e127c05580af0522099c56e82871767019c37e8738976325543d188ec975f12f43f6855f02c62ea436d82b115ba0a1c5d6c48f10e52ea63d188fa97070a44093828715b92e0621b87e108e611bc08088630ac2157448087bd86061b941fc87bd07191e8e5d284f109de1abe4b789e90db10a5e14b82f90f461abc461492b8f2a127c5d1849c8d5f1abc5c0892b1266246427f892692572e0c4788249085e23d427f892b112d2e3e3ff846f170b1eec2a446af8d5e242449988b51232249c37984bf049210bc5d489df0f2a1e6c22e845b093a0d5c02d83c5171e11bc3ef87f70a920fa45d68b85127d2eb633489410ada2eae1ba80050f712e3e25f845b078a117402d835707e22e3a5d4c42f049212fc3f087f908de11cc2a4854b01ea2ea43a987d308ba116c030805b06920f241ba87b30e8202025d4c4bf0a920fac1aa87bb0fa61e0424f849d015e0f0c5c7cb8f170b15a42b28b84971f0d5449f8669128215b45c747bb86aa0fac22e845b00b60f243dd46af91de23c421786af112e22c4124892b8de624ac3a987850fda0c5446f492b8aba157c494866912551abe47a88ab0d5e22423d1c7a311852e86124879a8f4724c43d189131212224c4828903115a24443748b77086e0924432886311b628d43aa87950aba15842b1855f121a2e9425e8b8d893e12740578b8f08dd1e8e49888f111e610bc3d18933116a251c25f82490dd2219443187d7146a1d543ca845b150611bc1aa849d078a016c5d047a3885e2e3445f888b11661ba425f886510c621a43eb8a350f2a1ffc22d8a8308de11cc24e854b06e20dbc06880330f452e365c686e9127a1abc4524b8d849210bc43288630fae28d43aa879508de23d425f849d07e22e3214bc6f7052d2e9e3c0881d14d2176a14bc29711852e8e2378473174603ec3cd80b104961c143a7429794060a5a5ccc9130d86240a5cac9470d862462501c8f10d862402238c0ab015a1f843fc85490a9604641e183e9024e280c3ac875b08e2))) (q (q (ReplayFast.packedGroup 6 0x30043c28a4516ea25bc5fb8b1b085a11243a9855f1239300656e82b117ea1b6a5f6c6e717d70bf446c4be590ca219c405878913c22f6c5f88add05620acc36d86d909d22fa45f688650f122b7415886d90bea0acc36d880b17d213a45f88bdb10ce27842c5855f0bea292c4b78beb12a12dfe5ee85090a1a143c27e889102c605640af8be50dce0be45bf8bfb948a2fdc5248b1b089224625fbc6d517eb0cfc0f9898a97df05fc5394b7f8dce0bf4181824911c62374397896508922dfc58d898b0c621b641588bf500c2098c3c6871513ce10cc21a870497cb22440af816317ba1424286850f09fa2194433878913c22f6c1148a4517da2dd62748a46845321943c48bdb10c61e0c405815f02b2092424a822906060bf446e872f12ca112458d8be90db20ac4131805b17ca2e0a114c8650f122f6c405849504522dd446e8be908922c6a114c8650f122f6c43187830492125436c82b104c60a6c02d806101661d345fb886b0e2e0cbc114896497bb224412486e510ca218c435880b0f121c5c5f88bef060a2f745fd8add04ca0ac403086db0db212f42fa8be917122e3c5ffca4917fb21fc24589189713162c3548b8897f70c143728be302c62fe652488f697c705640b1886b0e2e2f74432878917e22f6c12488690ffe218c3c1880b11c62fe45f4861f0c521b6c47388e905622f8c131829b00b603cc38287230996105c2a64bf990d61c5c5ee8bf384922fe25f8c2bb02be2b725f7c49511221b9443288630f0621ac38b87750f122f6c1248bf117f62fbc56e826505621b6c36c84bd09d22fca5f7c6e502c629145fe86db05d62fba5fec4e917dd2fee18184950dca2194431878310d61c5c3ba878917b6202c1248bfb15ba0ac436d8be90db12fee43389e102c6238c5fc85f50c5223a45b6868897f321943c486d90dae0ac425e8263171e01845fbc8dd17eb122c4394bf1892a2244372886510c61e0c43587170eea1e245ed824917e20ac4131829b00b6018405987510e961d6409388690ffe1c2c265854a97e3125444886e510ca218c3c1886b0e2e1dd43c48bdb0492202c36d86d9097a13a45f48bf104ca2fce03085f510d21ffc432880b17de16341b88b930a952fc6432878917b6058c5f7c86713c22fb62fa8a1d1492250c5f5c68b0d1208ac5b64be98bea13a44c5896f0c62239c471855f17cf058c2c547758f122f6c12482fd05660cbc56e826305360a64114822f02b2016c059874f0ea21dd40dd8be58e0a2f8e219856b0ea92f860308b63140e098a5efc42f08e52f76159811f06612f6e12482bd00c6098a5bac86b0e2e218c3c188650f12092417e82b305360a64131832f006a02cc0ff8b7497b3098c065829a97af176c1e385de97071d343b881bb053a00d40594b778ae6188c2d14b1d8c12105c3444a29828e23fc1468a2915d2244a514c249092a2c744498a2909fa143c28685091206112458d84e713162e0c5bb8909149218c446d82fd05662f645eb86e70f521e9c3c4878304c60a6c14c8035019627f610589fc97b30acc124886510c621ac3c487830e2e098c14d832f16c60cc401a80c90452019c39e872e97070a1c5c14b77945213f4284890308922c6c4c584e909ce2ddc3d4883310ca2f5c2fa81f912de28740f9890d121e190c3738a8b05f20cfc46d4bd78db20ac44f488db05fa2d8c5c1c48b10ed2c6e36d86d7163612d25bbc16310161e2456e82b10db21b6c2fa84e912de2adc4864a298492125451489091492236c17e82b305062e0c3744a2982c62ddc46d8a4b121e28a448686af974a139c27486ae97ab25bc36c4b1d851a2ba627186db0dae07e42218b1d15d2187c317801f01c603b425c846b17a7101c5724bd1978e0a6a574c4e30db61b5c0fc8443163a2ba4076801f135212e4023884e95d307e422184e308d60f841bf801f06b22ba20a3c8ab028e23d25e3c77b10d52ee60b18bb9049209945dac06117692ee61438bb5891621f2450c6e5052316f42e289350c8e24e20a3c9011772051c14888a096ff133c265897885232dfc488892f0a062f1c374829117692f1e25f843110ca1f5c4f38bb58916221a5bfcbc7178623cc372863f0dd20bf41818305049223bc21884bf17a20a44245887f16fe2ed43fd87f911061d543ca85d509390a4625f843104920a1c03089e70fa61f743c0878f093e0a441314bd182c6122c43a8bcf850e279603089e513cd2f1e5e388f2979b10cc21a86fc978f21943eb88ef086212fc4f38bc697970a1c43a4bc991c616f44724bc7891621d25e0c43111dd228645188970a06224c25f84310492228444f8bc10fa61e044ed8753093e127437486e5015e02b41ab83030c7e0fd45da872f1136158c3824bc189161174030886c914309245c0889d1142219443187550f061e545e0856d14d2127c24e80ab015e02b41d083a30e0a1c8c39782bb06060a62450ca870b8222825e2c6d90db613c44b74bc38a0623ca5e0c56b087a1e6a5dfc1850306259a5dec235065d2eee044827a977312140a34b79846a1f1a52ac61f14aa2c5436b4a558c6215cc36c81f503d6168c2f685f106f2102452a42978f821c7a0a3c147052e2de25c7c42f10ca21a43eb8a35171e1d525dbc7ff0a912ed62b9861f0bd61b5c36c89a917612de65bc890097671e5c3f78a6905312de6478893116f1) (ReplayFast.packedGroup 6 0x25e40ed829d0152296a5fec8770916240a5fac85717e9195e32b81ba834f194411c818b8316069a5fac8650f2e27242688aaf06060c1412482bf15ba2fc45da815912f21c9c14e89650eee14340dd86050dc92fb656e8bf102b225ca5f0c43b007611ca5dac24917e2098c38580350ea202ca22bc8650ff61d6c22b89648baf21943fd87510e961c943ac850d08af0fb4093854e828b0514480429181ee152a0a2c24902520afc5f08bf511320a440108457050e21f42458917085e146c0a286e888af092415f85d70dd221944318789146a214c3c1826313920a6c030845701f621f4239848b122d175e12482bf01fe146c14d89170f2e1e245da82628523226424a8249057e0a440fe8bed05060a1c470887d0916245c21785d70dce2194431875510a61e0c2ad86cb053217d42e881b1126e17b42f8840917f72c240174bed84920afc2eb8bed0dcd175e327865d1272170449a42919132125412482bf17f20a1c43e848b122e10bc148814590ca218c3aa88530f062724365829909aa135c2e8814503b61c9c3bb81ba85230afc37389ff0e4a009c39587510eee00544e486cb09aa135c38f8613052224ca00ac24910ae21443c487550f260a6c14c81450bae06ec00a815f0166016c1334bf984920afc5fb89ff17db2194431878910a61e0c5ed8bf113920a6c26a8bed0e961c7a5fbc249057e1c94395875117ee272436584d509ae1c7c4ebcbf103b6275c3c24bf78492215c42887890f262fb414d4bf5899a272442889db0dd2143428786e7057e09243c9829904160a6c42b87890fae12545f4872512ca1d44059806304ce117409d8bce97e7018c1334bed84922f6c131805b01652fa621a805b08b92f860948be111e92f8e0068193005d27ee28c89fa946f146451b8a2497c322445ee8287099a272415f887510a2276c42d87ff04ba215c51a87890fae09245f1816304ce016c5f08509085e2dfc2394be397c21424217854908de1eec3a94be1891623c25eec4cd1392216c3ff885113b6215c3c487d706060c1412482bf15ba2f6c5f8826302b2016c5ee43ef8a961b942a4811907de0d041a2872b03e21d6417a80c7024d2f761aa825d8a1a09721aac72b06aa2592094c12911552ee650e86d8963322ec32388b68feb22e432188ba8a3b0ac436d43fb8db61b64318898a86ab1c7c1aa87008453158c2b08700828f14245ef4129828e0a34114893b02522ba44834129927a226424a828d1772238417e82b3050603243f6893305221b9c43587170b8a2c62064c28305660bf412487850f1a1e1c3c989db0e2a1e9c14d82990dce1ba4198832f01fe082c1fd80c9045e1cac4b2870d0eb21c7c3a687f5025202cc28e806108762a0c1e6845e97730924524893302c6291435785f5126e157c2c5880710221d4c3c7842f1772245a114c22911fd2f3e21984350e012e7601d80829713053c0e74b7f860a2e72532c52914530c4401742299452051c11489008f7b0acc5f04629885e248a2d3c393005d11c605484b486db0d3c3cd435588660db422d425d87da1522114c249112208a4141828711b22dd412e83550a12292c5ee8a4486ab0924448825d050e29945228bed1396201c3ef89db0dd20c14238842f08de1d4c2d383550f7911c65ba8a4b12de18a4321847109162212532c16317e509765ba8287148a097427e850917fe058c4e5880713b61b9c17c896f0c52157c3a9842d17ee2c6a12eca450dca2194405825d13962fe212ec28702c6057c12e8a350fae2ffc541842f08de133c265875508be0d5400b87b906e9272e2fa8b750b16157c4b788fa8c532e2448e422991222dfc1148629139613f428486e3148a092453286db05622b743c28793053602a425b89a913d1299625e8bed0bea2dd45258bdd00c22f3c13286a914c92f764b78bfb0c8624744b78b898916220a4e5ca4517da29142fa89cb0db60ac456e878b13322e942c5855f11f5272e52289cb0daa1ba417c8bf4939717d4432886310162e22314c89116fe08a4124862909fa142437189cb17ba1e5c3d48be30db60ac414d80a9096a11244784be389d22f8c1598a1d17d1272e146863f04921b6436b82b1161e13a456e82f10f0a1e1c0f881eb0f261e9c14d80a9180e17144e588e316c62ff2603c63f17d223a4321864711ce23942bc85ec97d32d8c197823517f5272e34c85c1084a0ffc25d85ef085a2bac3a94629912208a44e5889117ba21943144be3943a25bc5f24bdd90161e2456e82b105662fa436d49cb8db20ac456e878513b618a65f586e88453058c5f9822902c62f8c27e85090a1e272c5ee861f0c6218a44c58b1b0892301648f8c038c8624725eec91908922c6c2748a1d17b9272e0b189cb1791300632388e493971b6415886e30a12058c4e587870f4e2d8c1978bfd046a17145fd49cb8db20ac40af815902c6092424a8bdb04c6016c0308bfd0b8a2fec11a86430c9e0cbc3d3878305360a6405989cb03752fee442848b123d2f8e37482fd1793238c5e485c50c8e23a2114c16317e608a4182850f17c52fce5228bed96ea29245258bdd92de1dd64a18643128108a624a877509fa143428482288eeb21ac38b88630f0621940b1877511c62f7430f862917cb239c32188e897bb058c5f94b7f91222f7427e850f0a122dfc5f286e705f22fb45fd8249148a)) (q (ReplayFast.packedGroup 6 0x1dc40dd409b84921ef204cc30506062592011c0231155020e17e8039857204941984023920200e409480230106226444b84c30a06062c4e4830506060bf442b885110b61f5c51a878113b61ffc04d8893091e21b4242854b112a02645b8409b8a061b9421889e7093a0fd439587910515020e011803902520a1c04d80f3124a21f42478083120e1ba426380d081e7062c43d80f3010601740a240d19472272204dc023050e00e41248129060a0c0c04d892510fa123c0418907098e10c44e4885710a21d543c089db093a127c37283f5015e259411488a11265026e0118287050600e4094809b01a103ce247887a81a30c0c18282f9051a1b1c02e89c910ae214442d878113b61ffc06885030dca03cc1f788da81e7140c3eb8305049210c43aa849d093e0fd42ea83570156116c2a5854907921f0a068c8df10f60fbc041c48b126101762668834804700e41248129057e008c44c88970986140c0c589c9060a0c0c42b885110b61e2451a878113b61ffc56e82630dca0174449848f10da12142a58895012a2dc202ec43100b61d5424e813d01e5008e47a8039025201740c581a7024e123c43d81a10dd2218c429802280bb01743c7885d1392130c479405d824e0bf4181830504920afc56e8bf104c6056404184c30a062724428885b0f02276c3ff80d100ba01540d140d19392216c3ff885113b609742a5872b01a22dea041c45517ea123c041887a8347140c12e854912ca25e438083c3087a1272093c249057e049c0c58905099a2724428879313b60a6437386e913fe082c2878bf68317130c2818145939228e4374412797ba241426185031392215c428878913b61fcc37289090b7a17144858647121d03ee093872b0eb103ce1fa835712cd00ee07d803b016500e601c8900813f03f45da403991ea051409480391122092415f88ef013e0a1c07986e910ca218c3c48a350f060a6c14c8853092a092415f89c9155e1b2c26881db03461c8c385873d0ea20792079c5090345027e24a8249057e069c011885710a21e243c989db04c60a6c37480350a1e02cc3a7873d0342019a011c1a704920afc4e486cb09a2027c0c586e910ca218c43487890f061ffc56e829b053205644bc8727176a1f3c3bb8021004603cc0dd85f90471062e0c581a784920afc0d342398836153a0f2cbe100ce02cc13380fb02b211dc23983530e09069e557885710a21e243c98bd880bb2abc50c805c834314342878249057e062c42b88510f121e4c4ed826305360a64373805513f9062e286850f04920afc4e486cb09a2027c4bc872712ca20a40c586e710ca218c3c48783176a0a6a0c5c249057e1964105864f053218543cb87890fe5027e12489d6807300e4448409790b61ffc2a54039828a04a401c8097050e026e2478874812f00e414388770916240c28482fd11b60c0c18282f904920afc363828d012e215c428885b0f1228d44ed87ff0dca0fbc26884d30136057c133809d00ce1ce43a0872b01020fe423b409d806610ec239409b92f2062c4b240978a120bf41818305057e272455786cb09a2025c4bc87430eb6115c4b28127146a026c43487ff0a9e2c441f5843b010211da04dc5d70dc9025e309860f12121714487404182be099a01cc495008200e4041c2bf04921e24131805500ba2b740ac8bf10ed60c0c182808310b2214442d88230f26276c3ff80970dca026c5da871f053a1dbc32b872a81371b9417e8303060a092415f84d104ba152c2a4802712ca026c5b687670efe069c5c1409786060c1412482bf0a1a1b8c39789650e0a25e45c1839f0c0615ac2ec4083857e09243c4826300aa01743f98bf115ba0c0c18289c90d9613445da871f0e4e2fb439588290a1a020c14e877b10d61b94302864d0c29020e3c4805d09a21c7c395850d0ede1c2c3a28159102e1d1c04b81bb0eaa18142fc85d308720d4c372808310ce0ff42a3809f034216bc477848503c900e63c482bf0492098c24a809d10b61ffc01c84d301a2152c2848bfd0347121424788788073027442d87ff10a2276c3c9878917e20bf418183050072062e286825d07da13445c9854e80730afc3c48add02b209241318bf10ed61c94013872f12ca1cfc3ae87670efe1c6c4bc8b8300ce049c26880390aa21d545b685650472003c0c5409d857e1e2456e81590492098c5f882fd06060c144e48aaf0d9613445da871f12f21c2c3b7875b0e7e049c03380390e561d542868097053a1e643bd87ff10d6281204bc5d10375010624a87970ff6215c4328bf50f161e143c687130e9216a44e484d1057e1b2c5578495013a1b943ef82bf0d9627242688aaf06060c1424a860500820fb451283f90c9a153c2eb82fd06060c1415f81a302be077424281e508ee025c0d441a384921c7c39387230e961dfc41482390c2a058c24281e508ee11bc03d8097087202cc0d18705027e0a72020c303060a1c944b287510081175e512864d1216150e2e0890e813b0c0c18282490a1a14242a1872512ca1d443a2897903b60a740598b9d013916a624a8bf50f161c4c3c288571392134425e82bf0d962abc432879705fa0c0c18285d717fe115c37280419392134415f86cb155e0c0c182824912f218140af81db0c26077414e80b30082000400187530ade16a40d24bff86060c1412482bf09fa1434284896517fa) (ReplayFast.packedGroup 6 0x27123bec2df05c22c5400f83e10dad1d1657484e30db61b5c16f82e107c2007a38dc1631149081e15481eb055d04fe103813f03711c4e15482ad04362d42371c6b505920a0c0b184d28caf157c32185890adf2a2c40488308a2b1af42af87970f85134e40587890b161aac1304427863e0a9a1b9c3c506e510663cb858887ef188c310826d04e203b400f43ed87aa007a1e1c56304961d5211bc15d12e1083635a82cb0c261b2a0cfc56304961e6a07fc6070d6a15743608647033e1b9c3728103041a03fc2d58ae3159e205440b83cd1012214c41989c30d961a2406d81df0e3e0fb439540ff8c8e1b040cf86e7041a1b942ae86070d6a08dc41988311016214c4e185890d921b2c1e680db03be03fa11bc6470d82067c37283f70dce0834081855d0c0e1ad4344872b0e1a1f343df82370b12266442c86c90796150420c423787ee0d241e4838b0a1210620cfc6470aba181c35a886510c6219c405881710a627844e18589164a067c36486cb0d16077c09c83cd0402036c4bc87270efa1d8c11b896b02cd03fe4bc80fe841b191c303820d04062c94409868a86ab1afc15f84c70607098c4f1845c82b315ec2be800c81ff0fdc081896481e70154126826281b32dac4e040cf8aca25da04fc51514490106218849e8077090c34c40279122005601380230a7e00ec47e809f092212342438bcb04920afc4778041019e215c42887890f26276c2a3829b0dce21e407f85110029033e15f82491392033c26384d509ae1e142a388790a361b8a067c9c9098e15ba04fc8fd007614fc248848d179623bc020809f0f1e2174213409f86060c1415f824917b626fc1318bf102b2016c1e18427142e0d52020c519149d00ee15f82490922123424388fd00821ba443288630f1228d4429878313921b2c32b8299053618342fc80cf0e161d4404f828710ee21e4263803a813f0afc06787270eee26fc0ac81bb00422ed426388ee80832f2c12482bf105a027c42b88510f12276c372864701b2151c020887881b324242de890a813f23bc4e484c7057e272436586570bf2036430683030786134c326809f178e1b9206cc303060a092406c80cf0f161e14389879313b60a74372864d0d0e03cc0ac813f03491b8e15f824917f22ed45e887908adf0afc124879313b60a6c3c889ff01fe2fda01dc03b17bd0106269842f0dca2a1c323864d0082109c02d885716fe1f8a213c9c90cae0f0a020c099057e0924020826702b2058c1e189c910ae1f5c3aa8461069e15ba1e1c4d709aa1302178c8510f021272013c027112103261428a6a804f0924011871b0e8a03244ab88eb05fa0acc1418026819313f4124828d01921244246848705e20f0c46e890310f20acc14186e3140e151a178c4dd0dae1b6c58781f905e2038c07484b70ab20ffc21346e385fa1b8a1e1c2490a36146428888df05fa0acc14186e30f521e9c3d287890f06276c56e826317e20a6c3c886e702b2032c1e140c9849214fc47482b3092212342438885121e247c2a3851101911fce0fc82f08e8b23fc124853f11fa124424684870e8a1fcc52888791206058c14380610eb6099448e878b13321f0a3f9c745091a124412485110fe60a1c43f887710f6058c3ad842f148a220c4e5855f0f2d1fce41488350f1626643f94835906a219440587f2906b190c37388f702c61f0c56e8807051e20744db48298eb623ea3a2c53f149e144452488f28e37008c3a2871a8ecf2f543a7c4ed0db51c6e3a788d905061c6a3a7c24911d20bf415982830dd221943c48263092212343b34745804623f447f82490e8a1d6c3a7886510161e24248848d0fe625044418a5f12191fce47b87c382c62ae23a7ca8711f51d163a282490b7a1f0c246848712061d3c48e891b08622e023e1c5bd0e8a092424688fb11f22e0421788ee8f7b1b94543864712911d6e5d284ed0eb5009e01386e28f2f266439b47918606193c373477f8c5e27ca3b3c88500c2243a3aec55f0ea51d6e5d28bd50eb30ba4589474f949224523a4c5650f351d1e00b87d08e8b27543a0c2eb14ad1c6e17e86e3173e1ba2013c7a90f4e1e943c4878313b62fc456e829b004e0a62371c2b3177919662d586a908dd020e14480828caf0b0430786ca812b28d43eb8bdf012a2a0a0cfcb250c0e067c4e143358512049419a46058c161a2a0c1c569030616b2301c3590baf0f4c1bf45d58e2e200a2e9c417079e1a222e8c55d129d16be3c48262813f1c9c3bb82bf0492027a269c2bf0f0a1e3c4ed885d0dca2724365864d09aa135c26945a98c1a1a22068c5730345009e4ff86e702b203fc10589650c86034200ac24910a21e4c14c820b0536215c3c480270e4a25943bb8751002a10d45e780b302b22fca2a7c37d0b45151e1438a6a887b2864131409f937e027c21e450d887211ba118c2310c1e1a2a269c60f0981115e4e48a9f0a9110f614e815903750ff62de88f681370a1404d43ef885e11ba1e1c643170625921cfc35311b10d5e3c087f686a70bf415ec2b317210aee17e86e88083092415d80408343068425941798b4605e42f8428b88a21aca0edc4c503b508e617e81e585662d8a0edc0ab093d069e2bc81a388861aca0d0c1110971062e2a783cb0a9505161ce85ea827b064c13c412981c2011c03940d984920af406c412787a225e2079c96501a3)))) (q (q (ReplayFast.packedGroup 6 0xaea65ac19904f132ce1ea83be996313fc2a44caf885e32b641686c8995723340b1888c9953006427d4ca791a6181c4664ca580960302606c8bb181a22da02ec05d120e131c4924ca394ba12ec25980e507be13ea4b4c12512d2279a0c7c18f04f1328607682f6993f0abc0a7819a993b04545f04c9b864a325264cc533192f19bc3794c958ce21bd2649c2230cf530e62fa85eb107d2f86110802e97030174364492b8d7a24aa3ddc6a90f750c1e164830689a71af42694015833a005232bc5f70cad009e370802694f7095461c484d8d822e021d5c57f0755098e35f82628fc7173c42647c38c021f8a33cc6bd0f8519de3608a7a89ef19dc016867889e713cc00d84f697472f845d1492b886e24aa3ddc69d0f750c1e1668306938b1aec4e244d38506134a00ac6e1002930b63038c2c98771ad461d49718d7e25c2013c255004d279635f89e498731b8401143ab875630e24fdc6c313f50d5612483548fb71afc3ed409b8d7e026a426c6b5109931fe3618c7e92c7157c4b14c4b8d86312a573c28315cd2f7635c8bdc97f31ad45fc415f8506057a1e1c6bd07851f8e35e87e2833f1af40cf49e78d7e279a2a3c6bf0a8d2d3e2078b4e94f7159453d4ad98d6a2b62619c65118652e4e3618b9284c31adc1304b9d8d862e725ecc6bd17b12fa635f8be896cb15f45b247ed8d7a1fb2617c581185d0dce1a58372971308645c44397880a0e5a648c5c111f92f2e0258bca991f24444ad81471241323616b86da99170ac4644c05304dd321e00381711615321622086b29907140c261854899030d941de4c7f8a122a1a63ec31f04f131ee4e88a1080e7001c0394c79961631140038b7a98ef1ae415f86ca98eb052c0bd4c7385ba1b724ecc44913b131c60c6827898df0c3c37a4c6d800e052458541398ac604e42c54c6b801201ca634ca930dd9319e55286e698cb13343644c638aba16b2630c17d02a9098e142826298bf12fc2a54c5d8d6a17f42af8a710b16316e158815704d931660a4817a98af182c38f4c5590ca28d45ef4b5b8c862d6c545439786be0e5a629c6190dad3146374810108e5135e26b86cc989f0dac230450d845a1432626c44f0d65312e03e851b08e527ee3ef89db13f52676228899c98930ae43654a9d877612ca197ca9d065d311e4ed86e8988b09c40228b0a8d0f04742a543338d0e0cca621c0bf055931062fe858a8e8f1d1c20d4c3b8c0e30ec2c44ad78bf21adc56b4c3f902e16aa1c1c35d070530f605f84b89877266442c86c8972f0d741bf4707886e2e5c5c942538e0e094a61cc62106ee17ac2068368986f0c2413780e112d930d616e82a692c717dc2ec45d792c6175a5bdc27d16f609ea619c6c10dcd30c60048074985f07342f8465984e209b40768658914309b416cc2d905b6007a32cc1f9003d11de4e387df0cb211bc23b865b0d5210e421d88a08cb3271c3ef8658985b1ad45944c2b8aee168a614c3e301e2007a392c7950d76127402086e907ea03f401a80cb041e1c9439789650ea21c1411480b1049e1e6a613cc2309da2c4c50e8c2585be1b62611c6db0dae0b8450e4c2192de0bbc36d479f84860cfa183c2bf05960c1c3cf871e983f00bc29a8c1d86321bda4ffc5750aee0032102c6e713fe03dc10289649837005c41586149053110c4148a5a8fab1afc0318c130faa2a0a60cc447088a003260bc04d1085305620b84cb17d9304e09184cf0a95304613c827d02260242607c0ed00e5303632088b8981709c40248b0a8a1b08cc4bd4349869214323dbc8530f361b24557834d09a213343db4c098a221b92603c0e301812ffe1768b1497f3181c4e14bf785ce03ac36d4bf581d604ca5f9c0e501852fc628d83010dd92fb6284854897bb0b24369423786e20dbc11b4bdb82c2056c4b94191861206425ecc15d049609924e5c5790cda272a5e8c6690de92f2e0868090978f0b140b2825e820b02b417d810495cf0acc1248ae68a3314645124ab7956e066a5dac21306892ade1108ab6973b10dc5ce4ba5862602425cec51108e5098e26682630d5a279a513c079144d2e4e28886e8972310dc27f84729707133454441478d86051a5bfc4b3081e17aa07cc66f0a5e1bea07bc0f701f21ba25bdc21f03352dc635c823505922ca25b1c8530f4d2c4618a86f495c70b741394acf8d6e131c36642618862131c22e415f858a057c1304ac5899a272255cc1cb055d2ade10c85ec953f072c19082ae94db0b241974a6b83a20ab2131c2c90d72018426682630f12215c55e47db80c21f6c5364a5f8c8626da528c21903a12816221846a93fb140c374849f05f202a415449f389aa1b223cec75517650f2e1a583a686ab10c41aa42918a160a42167c70b0f3a0b3a1aac06106a9085e10b8246847b0f241e58a88844b08f411249e38a421bda4ebc18f062209fa4e5c1cb0bd9271642986c913be1e6c2c3845a937f045c08882aa8ec32f343b081668ac315842b186fc92ef08d40d248138aca204a269c163046a134c3d4832e92e3049453689698faa152a46fc3950b7522862d8807d177d20d61b8836f12e520b63a988509053101c25c4135826a04c42aa810b0ded204e32089688fc7059455b47cd8c46188400f463b8036006431d44758d8a11d456285b08f4b0e1c1c489668f2f0bb4177801e8f231b6436b82ed05de) (q (ReplayFast.packedGroup 6 0xba6bac9530bee255a6b6c1d31ad935ce37486e71aae191c6ad4d718446086c2f64d4d9a9a251435d89109adb002c1c0837d0aee167c1e98d6d1adf045c08784b69adb00bc504821b02a9227e07080c083a7074c6b6889e9ad735542e48d6a9adb110c4d24d6b91fe22ac35c8a9c913f00ac44f81d30016001c1bf801b018220a26a7cd5519e6008c45388d71956359a0e9c00b1a9e15dc2cf81d3075a153a6b0c5650b59356646988e9117624e404d88849aa3243c217891e88bf24342b2890a83a7353c2cf8577113e00b4015800b000e0dac6a88d610a9e006c00e80c1096e13f4294851f081e17ac0e9815502fe1b5c2e485c511fe117c1368d55120235ac35b8a9d8046230a22fc8ff05f20ac454e8d1700a635546ac89010dd2219443187d710a635ac35b845f169610bc48e4d6b921a2b044854d6983ba09b26b0c59f0aee00b40058b59032e0df40aa801d03a535466a7859f0aee227c015800b000e350c060801b0a9d35266a889089a8714bc25b489f9ac2110c4d28d6110520a8436e84431a92002c17c836b0b820dfc1e98c2f1a8612cc27e85291aaa227c0ab890111fe359e6b38aeb101623dc35a858e913f110c259852909fa30bc41482a10dba227a6b3c8650dd1227e2e08d550b960be413689010dd2219440588f711fe2bac679858f0fc622e40b1889e9aab355459189229acb2504328893e9ac3352400585c50701350e2978d429a93352422189a51a92110c6a5882905421b7418f836b1ac213f42948407185e173447f8d090f7b2bac41f88fd12022c8c3de8865101633cc6b1c58911ed35866a48443001612cc1d6837e9abf256c49085091275356e49a85091235355e4ac891f0a1224e26a5c57d0d65352618f800b06d6353c2bb837d1a920f4c294851f185e1acc21686d709fa23fc2de82f91a96355c6ad89010dd2219451a84731abb01e413e4d5b82fe24045c68ac111f535664ac894b15822542591c6c116452bae57589410aca24fa6abc6a51a9635563628b229aa730bc27b84109a93354c2cf8577063e002c1be8d4907a630bc25b84f7054a16dc0aa4d538016112425983ad06f9287e50f85889aa313344994d4f80160e026a6c6b50d6e24226a5c9171206247c48e84cd15ad35262cf857700160df41e983d9096e104415283990b7205526a3c96b0d92236c6a2c4cd11c1350e259844307013506170801e9a7f17b430d861d19870b646614d3d822604341574a9d8036007417a4a57889e2a723a7c74f14ad34ee188834485d3262c1748309067d18b6176862d0db11bfe35d86fe9a73110c4148ae5097134de271844307f61b5c30f877f01c603b441484b915ca11aa69ac2510e0934ce12887529a6319a437d4baf81562eba697c9df08b52f9e351869b17cd15be33c85f70add2d5608882af16aa07ac0e842eb85d61dfa696c4bf13cd34ae050846a9a530c9c043827e9a4f0c6c18e802e8b4f0c4c18885a69a4b0c241544a678bee299a691c40f022e26ba690c08d089a120a514c3131451347e336866b005d2ca611a8b28833306642d3848288e312f42384d1d857200e43d3885304d1346e58580751a3300640bd41ef83de091a68bc17104e134560cc832504f12d260bb86590b4529b618f86fa9383084c1234981867e0d041208b4886632c0437a8665005d081636a826f00da28720eec2e51381049e25a84b30172260206ac2c90f52215c4328a6d066225ac55e81dd040a03540934b898d6217cc3e58b889a2711440064b5385be2d4a688cc111a1f06340064a2d94b228b4686c6d917fe1b5a685c1eb03a52b063288ac114e50cd611a83349a1305ac1364d078db628b436b49f78fda1af42ae89f69a0b2194431872d0eaa0a4c2ed41c9839200ba5b4c1ed0db119d633a86f488cb119417682ef16d111961398d0108ca1dfc36e4d03855a043c0614d0180e209ca169c2d505a6007a67fc6db0dae0b843bf4cfd874225ea5b4c6b1003e1dfc5b44cfb85be2c5267cc55f14e217f44d84cf7861209e267ac0c3003e043c16f81c1054d33ce35a86b9116933c63308663005d0b3e0f182ce97e70ab4153810f17e533be15382a9038a02e400f4ced89ca138400f4c418abe31023f5c6a70d361faa673c79719ce1b620afc70112f2092c0af4ceb8dea2f841404ce98d72009a673c1f704e93396036826e99c7047c285809699c30b8416f82a1003e262c1d984b698cb1adc6324cdf964e1a224ecc409089212ec4ec84b319bb03946524b55822e2d5266dc00704fa01143f84cd98dda2a4c6314c698d82191c6348b2499af138425c41cf8be217ac10e81ce8c0b08cc3024cd58bd617bc2c0821b039d334e27384e90f2e2f52610cc210dad3346077826e999f10141af83bc999b02341404ccb80120242664c6750df532960868ca4998f17e445c4cc5898e1b22661c0b90559330632888b88e8f1334284842f0d82219443188690fae28d442987ff15122a0c23786c90d9a2fb41b880d70712184c3a34cbf81fe22ea5e7c531005d07fe55d8a39189107663cd88630ddd03765518ad880b3133456c8859104626dc4da88510f02278442b880b10b617f42af8c3b1326162c344868b06de04ec0ec841503fe2db44b287710f622f3c38081d7074e02bc02c81db0586151406e4cbd8a4a00ba65dc51f005d32e66248cb79472) (ReplayFast.packedGroup 6 0x29c20c9c02f0326297270cc0bd0a4612da6bccdf315ad335e4ad894f12b22294476895514ca19045944a5d9af200ba2c6cc2f00190f4e2f58ab30cfd0e0e1e98a5d05b2167c15382a91b6202fc4ae81c10b19068e0d1838306fe180c00d8443037e09ec6528cd69c0f1ad447b4df99c0e0242424c02d10912a9e07f88fc909f37945bd43838702068e2ca81a30706294c36b43839b760e0a2d9cab316fe2a9a1c1c5bd0b8a167c2ca85b3037e153c529838307b2006c6cd8a530b2a213c6cd859f04e2378422880751ad709c4050827a909f1acc2e285bd09ee11242288d6b073237546f88be28b6706fc42785bd0702110c35985b30de9213e0df8df91c32110c301837f1bbe006c66b85310a5e213c0178c95009d386e13886b3029a1fc270ccdbb1bf30e040df85950b3e171435986f70dea14c42978dfd1bf219ea70bc8571c2223fa70acdf3121537ee6fd89209c27255c26689389be737cc4a64cb7996e1db2708c6cd1b6a229c55e88c0960b1b343648b050bf2234c3b688e89c1f2e7c55d4c01857630043724beb97d6230a6edc6e91bb619447044e0d88a23812705c04b0019331e66388ba9c13233c17e88e49c0f045408684b68c5318a44894df18a4612dc083855896ff0ee45bf4db7839236da600cc0111d10e0e6cd837d070617ac2f88ab30036001c6f8802b0cfd36de2f68be11b6d38160178e0100190a7643b889316f2236a104c29d053608240dd4e03918e37ec4e4472181c61c82700c193050137fe49b80cf126937f65b3898e9bf7245c26689029bf3366c6fbcab3005d37d60178b65001937ce26689349be303040e4840f096d379e4848de712212ace2f5821d0be117464a385d1156505a60b481549bdf00a433f4ded8c0e31da6f5c17304d937a607f88e89bcf243c07f890a9977148c65d4de5808a00326f1c581039217b20e1c581038617c24bac6b3011a25d26f0c4b31bc212e25f1cbe304f13786088889e9bbf180c1bf83df0965377646a82fd11d5376e46882fd11cd37660b188bc9baf375c32386431291375e4a5865112a106fe0df8d89889e36226eac51f082129ae18d8a6a9ba707142f84dd1882200ba559c94712b22acc4ad4dcf923a142449b4dcd9ae207142f685f1077219fa6c9cd931245128625085eb081e19fa6e5c8ef1186008c35f88aa9b93137c00f4ae59b862b943644dc7918a244c01388ac9b8b23bc35b88fe9b8727246e0c8bb156a22e26dfc0ef01e209ca6dec8ff08031ae445541bf837e10046ddc4431b2d36e611186f2837f294c0df4db782aa00326dac2bf057222a26d9c051001936be466876d11c52d761ef8b5d070910060df83df080236b65cb81a296bb110c301837f00122d726beca9116bb074c25d4401837e0f7c1c241d381ca043c06041bf83a610040df8daf0b2a35c45ae83791afa348c6d2800c96bb36b40df84011b362d726d8c2d904e536be0df8dad0802180c5ae4dad837e10040e98dab94ae348e4ce800c96bb348c2f585ef0d620a9425c41bf837e36ac1bc81d31afa10042ca8d711b5a35c45ae800c9b5710040df85951ae2074c6d581171b5b2d3c0174dab880206fc2ca81d314ae0e0a5aec45116ba00ba2ebc10f001a114425a43839b3636a41be41bf837e074c20083831afa36446d58009005e103c2eb4dab83a610041c18d7d0886180c25c80c1003600645cb81ce8baf175c6d5837e837f100411185d7037d0e0e52e8d6f037e00bc4c784b3169e103c1c18dab803a33526d4c01d039d06fe11181bf19a9369e61e800c95272a4c6194da5805e101c61ec4511879036606c826c9acf35442178d669b471b34266890d1696243a6d0cda112221afc45e4da18d721adc4564d9f885610426cec8d5004e22f23fac7f5117d366e1e9835906f93666467864711a510060e9898f0802365e2ca86b29b27231c67488ae9b171b2c47e85f911f5359e2fc891c9957311413e4677952619da572c8d10bf2234a532c9550bf2256246bc24905660a6a402c80511aa244445e86bf0045201640288ab19d2230a402c91311ae1adc01147bd92b61b044a64401900a10040e98d39017e110c6c5458d86b20032200c6d7100a364c5728401091a364427e8d7d05f20dac53284670b1a170c6aa88ff0f7a09c448081571acd16366ba8a0312021ba4432880b0b1a055c1388cab1b0f008c6a7ccf31b2d32ae65588a69983330445b440188021234402440195ca364c4028d7d05f20dac6c884fd08ce121429e840f0802172c2e08699067209bc6a78d871b2f251435e88bc95cb364c4028d7d06522b94246802d090a14f2572c805088600b457284b29b2b254c328894c9b27201469c810f1b2614bc4e644d38592134a6c9c8051b23110c30184b29b1f1b0c4784d8d817e0032402c80514ba074c4c784b9017e362e0068d8986ba1aca402ca5d1ade201452e84b9089e0e025a6c52f1699361e6aa80231a9e235244fc047113d361641f86ca9b071b0447c480587020e1400488049af70f641c24d6d8036007417941d39af6074c6b68d7d1b030c6c0174d7f91c60b2445a4d7b83a635b46be802f043628246bd85770b3e05526bec117021e296a2c7c6bd0b1d35d641f8d75128916362c688f698831ad46204d7b9af616046b84d7b805235b400580071a72030400d837e9af3071c0aa4d778646))) (q (q (ReplayFast.packedGroup 6 0x10344ec4e039c0622ba74ccab512913a5e0b8800c90ab159442a47cb87721f2a74ac6f71d27088c57e4e91960e00ba4c2c98503d60bca747cdaf194f1b243668ca70c0e0ae44744e3580360f8c5424d91801a296e2288e34913f296c502810f113d30fe61f885696bb2d746c84e8d8c3a38c2715c4a31c55387e70f89529d1723bc47888ab085e2efa581ce3d0de62c0c37b43978a56044c087839709753a261908e8796de0032742cdb50d95064e2bf83bb03250b0e00c82c29cbf23fc71f8e5e9d0714ac3794c63863214c437c44d7889e135a100c81913c2192c63182010d15016e02d82369d03138c22186db0dae0b743cb83e107ae2e2e6f08a0487172e2c1c54e7b8aba39ea73fc96f09d239f64c486da9cf7270c11b85889cf310bc5be4e77838a310a669c98b04820cfa5becba116f906be0c681ae9987139c4c581731ad1207e05c881f19851ede6698c2084af214c36582570f6d39d613c82f90dcd39ce07f89389a23113c2288d109ce3039c074826e9cdf243c07f89109a67247c07f8920979b2f3469986fc9cdb186c72d4e5982f605340a58e589cbb1a4c72e8a1c9cd7086c1544bbf84921d4a4e9c42f0aba202c51a88170eaa212c4e98c4b14e609441b78bbe950b12cc54284b69cd3014c5414d39837a0a9a629c4e314b2314c36b8a1d15c2038c69c8a049ccf001c03a4e65918e09244574e6391960924459467791e2142447a40db91f6194437280db0ced1f0e184842385a633ba1e5c42307951c463e187110419378e2c08e31005e198c6f14e61919e1db44724e5f91861db446c45e5817237242f28e5d81d2156272dc3b3185d396666183b30be1330e661801e9caf1ac42528dd29cab304c2a4897907d615363e7854c936b20844da4e53889202fc71a89f5055e14b40e5802e96df16045b74d41985e2ccc1d982d298eb196c1c485aa8a9b259420d811f0a992d4e1f585aa944b33bc5a98d408fcf1e5c36e47e3944a130437443cb8c36049c1e544d78afe1f9a0c2c1850cba318a1e5c61b07660b3626d83e4852f0b3426b41e983d231d20efc3f30795036e37288630e5a214c432880b01ba31043f18a71136a0f340ef80db07e20a5c1e54e519012214c62e4107820e38de06f81309c671cb44298ad91c6e26d2682c8631a0a38ca727c94b14e625425a4c01d169139360358a049c97208c43342c190a61cb41608b4a96530ae45944e3b810a0032427c5a304e215d42bb884e87ef16741fb427580da09d25ebc5670b550b0e22180711c750a6615f824905310b0616082c3051e2f5c2604e4988921acc2ba85770b2e213c138459b8b36049a723c2d31a49179625b85e50559391646c8e4392d622aa720cced14b538fe47f8d899b1223ba71ec52f1345373e16f898a988f276c6238d5b1866373a33fcc2f039a05541dc85ed044219fa51dca3b0dcd38ee676846a9c73113c25a84b301720ec400f4e37897a0e742594e35817e267410382a9097633b46e480f107aa13ea719c8531695372626d8dc8872f0e5c2414e31877219842f54e2b840e33b26d6c3b5005d32a600e8ca894d729ac1544385889e00bc05e84ba824f36b409383df1c560e12717c79704d938b625382069c57167c2ca8dad024e0f7c626854e9c53214c55a88fa9c4f22e455e88e69c4b358447d4dbb884237526d6c12707be36ec6d64e238b7a0e126fbc5c50709376e0f585f09bb3224c486890911b615bc45646e38dc622aa6d8c6c911fd235657988ad0d7622d2371c6bf11dd005645188d5117a280c00a43438dc6215a10bc343042e1bd2582cda3126e2c145a58db09ac72bac6b14db78a5214b40174d97833609e26c4c4cd11e9084616882109ac7202c6b14bd39aaa2cf2108c2a704220cfa093cd89024d2dfe6ed86e4837f37644a24193889e06845bf8df6824f064c0938d971bbd068e2fb88fc824f049c0df81a303262f4c3598d5382a209e2691c5fd11f52f4e5e98da6895f054c35941278326068c2578d23133a12cc25a8127017a07d41dc800d0b0236da691c1bf0346388c6d38603032628ba257c1a3037e2ccc69181bf03462ccc2578d53001912be0df81a31666389471381bf0346064c2ca85bd0b6612bc1544e27837e068c59985c5034638963018da69c4730bc2578466959b12bc5664d79854617c26a9c531017e2a7c6d24b3d9bae1b9259bc0bd055d29765438643167926c6205840f0b7506562be8a5d032a00ba22fc1c102a9064e221819307010e0e6eb8aa28327110c22881a31b36163436b86b10886167c2a783d9089238841cc8d9b0b8a068c1c181bf06d6344c71184f7088636842168193120223fc6eb88fb08be26c405e82a9055e0ac40d88d789363354c158842d088623fc4808dd70d62117c59b84ad11fa0abc0d889b09aa71ac41548b3f095a354c52e41938d6238646ea81929c4717142cf86b11c4535e647e89b18bf226c45a5445f88be15944a58d791299388e37b86f50a5e2d9c33d4e218b7a0e026eccdd9114536c6709890e9ad70b245a54b37896e354c05e819288cf07341574383834606fc1c1846707be11a46768a5385b22cdc6d844678706110c0d18d9708ce180c13886b3187a0534006438394a606fc1c08595165a167c1c18d6b09250e0e1c0859f034606fc1c18c3d09222c2a70fc8f5099a243270ec7e30e22) (ReplayFast.packedGroup 6 0x139c4c581731c5d223601d818911f920166b78a848f2707dc1364765807616c60c485cc88e3243448e8147126d10362fb8b5a87f3291451083e30cb207dc4c541898c5a262c683406f8b9207fc359403b91f223fc0c4840d00760fe452185c900de0344455847111a6223446088d088e322ac47e8891088611c417c86f688e31ae423887a7057a236221dcb311689103647f803b031217241fc8a4317de26bc1fcc3f9090a01bc1fc81890b9200ec24389010d8220121fcc8ff007601bc0c488ab0b9235544618ce912010b066aa8a9c831300ec0c4840d0581062647f88f712aa0b0401d85cd00de353c4788a4311861b14303855d033a3a1442b885910a2202c40b82010f262fe4455824902ba05943aa843908761c1438087730eca06242d885ad019e0fe40dd88d90e5e0bec14c4955807623f231ec6c511e1103620686f71936326457e459399d222d228cc9570c8e256a1d8c9430c8e251a1cbc02b1bdd0b0601d82c085870f8c31e42c191fe274c48040c19bae19044aa406f858201bc2cd85c9058607fc5a48ced003e1214726848f01820bcc136817116f600341d88df881832d24676848f1c9a1214161801f072e05c42d183d701810e5e5bd8519012107fe2cb8593109d01be1608443007607fc1cb86b3135e18cc548812705862b942c18151029a09f413c8271064e01bc0484ae58d662b941b389cf0d9e09ea035c06b001926be65386f68a3300a41898d9683ff146447f81ff11ed1466221853b01b2211c6ef800d1c9a01ac676817304e10b0647f82c1135e172401d8a430a322fbe47e88fb0c8217e447788c31122236435b8b288a33166c2b983f70d66213c228844f1d2d0b064d785c91c9223fc66f803b120235546eb88fd11de230c47888fb0d6e10bc2b285f91a0a1b9c28c82f9058209e440a8bee9afb24046eb88fd11f617e447a88ef11e229e451c8c64952709f413d817f05f22a4c0674cdf954e26ba62cc5730b4605c45684aa78ae6166c35983f708a2113c74b85a2935f23fc5538c59072f112401d86f7081a1bcc1cb8c99135d32ae6f287f083ff30cc0ff8958954f23fc553803b1956337c62ccc5911ed337e4f186f3192610242e684911a221acc6be84b2995723dc5538c5913c6329e3798c638ce219bc57e4c59807623f4619c0ff12012d7666f86c8968b224c59488da954f2a9c47f4b03939e09ec13c8be30292021c63c4aa791ee00ec5538b09148623c46a688ef11fa2c0c47a4b099a9a2c244a343198dee1bcc18b831912f92c0e2668ca710ae202c3eb8bf916062a0a584c959122618a449e8607099a1b2442b880b0fae2fe422e8b0382ae2afe0298270954f00ec4e9caa711ed25464a189411266352448c8459968a31fa0ffc0ff0f3e254201dc8f90076197c48088ff007607fc24684430d82197c2e585c5118603646c341ff8b8a23dc01d81ff090e17146a6845913a6230c2ae86c10b96224446c8e8b11561e143f649d38b8a172c01d81ff090e163a4dac75f0ead163e06c849108a2113c4da8c7888b3230c2ae848707961b042e585c513a622444778e8b1156201c428878504920afc0b189c904ce11642c749d381b235a42488451089e26d66088693829200320ffc6c10076197c2e585c51186361c0ff88c30b8a3534360869311b2362433b8cb68d2707fc01d85cb0b8a036424986b108a2113c5848399113e0ee43308e310d26104244fca2917c507fe2e28d4d0d8200ec32f85cb153a112406c410f8b8a23da06cc53b1c361acc5bd857f1bc900ee47c88ff160624042e2803b03fe23dc24a84850d8219dc06d40c1891e036427084b71bf20304087827a8f3f394440a886314e630cc149c17f157d07fe0ff88f88487122c63c41ff91fe171447b85c50b962c0c01d8d4d01ba07fc47d890111ea230c2fe86c118ca008c42b880b091631e40ab8c4083ff231448689091226337436080231ca220544318a7302fe39d206ecd5511f6240447b8d891d4219dc06e403b891a23e42e2803b1606121c47f8d551a9a23ec48088d9118623dc75085fd03fd00ee58185cb0b8a121c01d848d11e223e46aa8d4d11fe2bac44888fb120223bc46188f7085e090c124827b04f222ac2488c4518b20b8c3cf42438bfa1d4c3a48807102a310454b8a7302ae22ac0bf8491195500ee24388f111f217145818243145200ec31f8c63084200ac6a688ff090e35542e28aeb0b9623dc44888fb120223bc46185fd085e26d425e889f100e266440e875310b2176c14986d0913f17f46208a9702ae35a445542438b8a13645ae889e8077293447c8b030b8a12346a688ff08da3554210802b0b8a172c75088f7091a224447d890111de26d46e48243007607e42ab8346936b17f44618559092204bc43a8a8513a60e744da4ea191f619444804d659aca251a66ec90d0ca2244a631c02b0036136c1d68a84881b1bcc20686f68c5f18bc27386d696d32764631440d881a324a367c4b319ba12ea252c2b915162c9c3674169831a05a46858b688387262c25286270385016e22e806300b532be2668cae985b08b43258c2c9d3f18c40b785a29d3b10241df4e9b926e04944414ae5805600241da80c10975178636b896f0bc212dc07186da945722d42ae88b6918319042fc8b71118111c612488530f062b942388a2a93b300ac014867a881b)) (q (ReplayFast.packedGroup 6 0x178446389231206247c32386bf0dca2df4432886310ce10d4219880b102e214c4f08e031242292452289190bea2c942c8868902720fac1c545e1918623bc21786bf1c92355431e82490bc21abc3aa88651aaa13f459e89009c9314bc29883150dea32565f08278980f0c5c64a404f8972013c603463d9c9218f46aa4e499c92230a2f0c5e111fd392612a8a4b0c7a36844aa463d8a5e14c401783171c6d109631e84249c6f199c37a4425918600ec21288ef09fa38dc47886bf085e24044d08c009c6f00ec47784fd0a5e14c447886bf049210bc01783250dea2f8413f80790f361f845ef4e318c8224324f5ca070fd9109646188ef0d7e095421289558b96008a212c5c50076172c718852f0a6223fc47b895509ce13a44c58425143a1b640f889eb0d31255612a86d70bea2552718ce31118538d65f48d729c6323bc47882490d721b1c217875310a2397a700c02f139e3802717c6c71bf6248c65b88dc8bc310bc2f088f4887310e41c38a8e911b22345224e258d7e018c267845c99eb191c5be41658c1605944e1472588621c922a2c6c50a891d1e35a8746999f1b8467a424189ba090251bc18f1d21031600380c4935f1b1451b46d588921b522cac007135d07fe2ca81fe96ab045c5aa4c3785ca33920c2c6c10309030634180c085b70b6c61b4a559a6e295210dc6691d0615e45e88a0f0de614d410d474f8c5a2c4c68347418e821d3a10dca090b7600bc10d85f31ae20f5c6674ba38d7a2e8a12bc6b904ad2e3e35f8b8e88ef1b1423b46778d7e19da02cc6b700b1035635c80d49ae71af473d4a938d822a4a657c6b7195d207e40f801e988f2c8c6234cf59aaa35ca356c6a10d5901be565806e97a71b845e945e580321792062ccf50189351e35c8d468e0f1b0c3834a37871228da0ffc57103fd38363628e2496ab00a45aa4ac18d822b02673c01d19cd1f5626787d49bbf15a46ef46ed8d821bb26cec6c31b39032635f80c898eb1b0c63a42118616084214bc6b9052d2e1e35d8b8694a700745294d6788aa359a5c1c6b71705175e08b85d69c13113c7064cc58d6e3312658c4bf19612fc63618bf0966b1b0459a4dfd8ce23a2260ec527183903062d280c09b4b36944ce4d2d886234b2540c57d150137c62bb8e9e83bf0f140ef4c178d6237f2591c6e1164512062408c16985307e4614482d92f21c7c4b28ddf0df9178612486bf099a20b44e445d38ba60dd22a2c11f0a8a17826f7c50b023e152a6efc64b030f061c2d646ed85fe19743764d9d8a122cd26adc035041135664168e108137026c43a47658eca23da6a1c9ff0d65344619a888a9a0b1b3c25a4cdf87ae18da5dfc0a116f51e161598bbf0f0a0322669c95b0f7a3672661c5591c6e12da06ac2fd01a930ce034826e974308e45cf8a1081ab0ae412480d496ef354407f862896c718f447c4b45927624cc49a8e7312792c264ac8c33128d268e4e98b088b5f39bc48441699aaa05a206ac28500c216bc06a41699c2a05a24d0cba110c51b56228844f18221a4c58546cf808e038403a46ad8d5a268413745e18f4a11ba0b9c8af117a05cc45441d3942e098a01cc8cf129a253c49a88e51c1222047308b63007105ce2848cb682d3233c4a6894f1ab632dc472403b80762ba401d817302d217140e9862f07f61bdc3798b1b0dae113c30f877f1d3a324c0718d4283a705a42e2817300760fec2e4859b0dee1bcc4c586d503ea2ddc6158c93131e10243678b7a82d32d140b989a31986172c01d86f302d21b5c36d8b0f03f2178431b416980761bdc19385cb0de6088c273898b19a6324c5a4840903a612ec3588169131d334e111897c9987290c0b949a393461732653c919115e237444a856f12392ff645a85f711712d260278b4897df356448749a382e61bdc4d189ce96b7029c2494b498012114474e84ba968b05cc01d86f70de606243db8c9308122d142738aed1c5d2d1637b86d7163e2012576c4e713161e5c0fb86d882e700ec0b98b4509ba29fc31786d70c3e1dfc07180e915da12dc1ff8558968b00ec0b985c90b36234422483fb1636262c36a81f51856168c598c57515cb00344d7c08d16f523462e48d551182372a466c3fb0c5e1e5a460c5c90b3601bc228844f001a05c46438d17109e01b43bf488d94fe13745ba89e913520f746f88a8482e700ec44688c1111a23340b9803b11a211b4224848b1636090448089af119e242c45b893511022394704809a935f1b0432389af14f723d446188ab17d621d404d88d8935f2314456890711b62ff455d8b9f047109064c584e909ce27a41208cd3068e0c4c09948d191ee23340b988f91aaa24043b2c7650c8e22ac477855d0cef230c47886771cf1233644685cb11f9230626e848711a1223647c88cd02e6121c44689470d822302446c88d0d822402466c03b0b9a233453f84dd1cba1b5a466cd5502e623324aac89111562b9c46c48cd911a230646688b5128e2bcc53d488d953a1d9635e86bb115905ce0b988f88ec3137453f86d70f2e0f5c1ee8df11c690fe66618a2082e71d940ce803b03120fe40b9888d11821d8426e88d18922344458d476181822bac6aa825511ee23ec48088d9152601e446185f715762194431880b146a205c39688ef0b5a26dc35d81390366270c33b88f10ec211ca460c7b7007505ce01d84491636) (ReplayFast.packedGroup 6 0x26740068de3039a0c7459b454d942229e417c863f14b63a1a219c57f1899109621282c9086624dc2a68b348867133455e88510866276c3764555920e236c66e890d059229e42a6ca3914e1109621288e0886710bc2668509135e10cc125824d08ae109621288e688af1424266842f157a215c42d87d70ffe2e1c5c187030a9910ce3a9884d10a2389a212c7471b390c5e1dd81cd0019087e01981fd960238f45e78b011aee1bda0b9cd331231043e2d7891281bb28a406dc2790aaa2ed4017404f918622ac02788cd01b600ec2908d550a3e13f42e28c0110c6214c47788fd11fe236435b82b918922d2c2fa88fb18b215cc6cd83d281b700ec2908900809f22ac06d88e501ba013c4a640dd921624fc35d803b0a42253c6aa84fd1972181c2fe894b01ba252206dc8ab01b6013e26e86db0f2e26a4610803b0a46124436a804e81b700ec2908d5509fa353406d892311ba248448c8cb91a6617f448e80dd8b96163a06dc8ef1a9a00ec2908d550a3e148c27e80db021e23fc600886310a6219451a80dd027b37a447140dd805e0ae46c280dd043e09f403c8bde821f00ec2908b0912b5036e01d85211aaa13f424a85cb0b1e240447b80db11fd03760c7827b027a32ac4c788448067030401d84fd0066037434e86a30d521aac31e88ab021e24d4485891b1be625340b9894f03fa277c42989c51706319449f836b0bea171462c8e99129507f63f08863028e289c37441738a5e14c401783170dea19c45c68aea821f00cc06080dd0c7a23fc060803301ba22ac0b981fd018200cc06e855d021d05ce2b2803b0a5e14c422b40dd91f222ac0b4817301ba355401d84fd03fa24ec4ad85190dca219451a8817191e01e413e817f0b5907f60b4856902d2268a06ec17302d200ec212853d0b8a172c2498c3703fa037447f442580760fe608b811504f50e2e3eb845c83fb03643588e8c82e7392401d416994920fe42d84033807613f4060838b0d3a1a8c0b989351216246c46788e5116e05a44a580331092253c58689cd057500ce45b86a30d3a13f42978531005e07f430c893511ca37cc4a68e6110ae216c3eb8a350ffe2a0c5ef8c131bde15242a58033082a049439d416980760624112816882e7230c1c5855d0182109421981731032234447b49cd90ca28d45cd8146903300ec2ae86a30d3a13f447788190ad32a9c6be88fe82e71a8c456817311a228aa219c03b09fa14bc29884330ad218663db88cd15d515a601d84fd11e223bc46c88f511fe15a42b3855d0d461a7415c84cd0d9a215c42d87d7146a1ffc5c18a8317be1524019823d175510ce2b2855b115e22b445988a9145622e401781fd0c3210cc45e46198ad21aa4351869d05721334366885710b61f5c51a87ff15062f7c2378def00661e92212c55d0d461a7401d84fd084a18640c488ef0b8a20664a2894711c624cc2668cb68c331714515438b91f2230c06088ef11e218641c5803b10922c3413d8079085e355427e8473146a219460089008fc728d40a3438b8c3200ec3f1838a8fcb0c940c747e38a5e14c445587e3119a17323f1c493139a28da3b2c6bb11ed0e2e01d85310a5e186427e838b124222f401789570d8a10bc192813d031e09e413d898f02fe01e423987e51032033c4aa895287171864478803b0a6214bc27e86c50eca1f8c470802f12720c9409e8279131e05fc1c58857102e063c6ff8955945e03621c5c2b90d6e0e2c3b68b050c0e28bc6a447e3885e1adc266802f064a09ec03c84730fc21eee4ef88530f362ac435647398e7201923b2c42f0d8a1adc45988a9005e36d426681fd0d9a356442b885b04a2093c51a87ff08de37bc3d24097824a025a30cc03b084a355430c81890b8a23544aa461990922c3427e827b00f21864490893b12b6377463d8c8e8c3309ec03c8d550d6e38bc21784730fc213564298e5e82e722fc45988bd1b4213340b9442580760896298852f04490e2e6248d450d91089601789cf1c6d030601d838b0182230c290822511f10a5e2488880844b355434e855d021e24043b28026818323e4461803b071614846aa851f0a4613f41248297084a29243578a4b15e613dc47788f1085e23f439b879b01822064411886311f6240401788f70a2a26dc3778b25112206c417c817f0449109626e86db05621094477849109aa092449188dd123e21e432380c913de298a26ac6bf09a9109626e86d70bea09246aa85c50c322bcc21288f1085e1e6c43188d912023a8417e86ee884b236c4848ae70b96224a14bc03b071623fc12a852109fa23bc6d08d55084a0a5c26a89190b92364a26acd55085e23f467a8900852f09245bb87530f36214443189c9052e31dc10684d50c0e1f8c4ac442584aa23bc6d08d55021e23c4124842f0ea61e6c428886313920a5c10684d50fc624021c5c03b0716109447c47658b9223da2f0c64711f91096461842504aa1a7435185e1004615742e489470eca250a2f0c4250d461a7412a8954884b14bc29885e1084918f652486af15d517862b28457805e0c5c37a867111f51096298852f084a15942ad802f086a10cc47d44358aba23da219c61f0ce235c437a442591de13f446188f111fe157447a86a90d461a7412a84cd1c22115c42b87d7146a1eec237438b871623e21f5c86305750e2e01d84fd04aa109431e8e491aaa))))) (q (q (q (ReplayFast.packedGroup 6 0x15fc2c08317069f23fc1a4c9010667274c47c431785ba0c5c73b800c862f262c6398625103d05ae0508033004a087c18b816b0cfe043c2fa826d056209c40298332821f043c4854333968a29dc47f416b804a028410f816b0b990c5e0e682dd186a342415680b912de09b46e68e58843f1acc2198d12814300cc05081fd00660094050821f063e31f413d83170aea15dc4ff8de5017e294c52882ae862f009401980a1063e31f40bf821f11821724359828b15a2113c3498b031a2e2cfc297859b00a60ac4536884f0c7e17d418b833311dd0c5e49a831711c10cce199831711b10cce53b894c862f383440b883311fa0aae5458890843f230410f40a18b8a0282131c2d9114209bc0bb86cf14d5077e43181238d6e1eea050c123004a23042e481ff0b3601bc14588ff11fa2404249844f1bae02840ef88ee814324d449b800d1526028468b41df8d6e29e42668e2910c5048e5538024823f15cc31083b315660f4c2d984a1075612ec05f858c80db0b64450826f02ee01b400f410189520aaa012c8f1004a23e2031cbe9171e0d241a7402591ea00cc012806303be040408f81fd043e23a432088e6823f16145e488ec820300cc012806303be18fc477831711fe0404536852f0a6200bc58088fc82031904019863f020222e42b984248203133421781230fae098c5f486c5024628d4324864b0c7e040423984fd14d904061648adf023e37bc08087f91006214c38b833317b9048e324864b0ff6215c6f78bdd0d0a183c3068551024625ea212c31f051616ba18bc8ef006600940318425120218fc32d865d099e330458c85730c2e17ac2f6831708a228ba267c509099a2af44b8885710b61f5c51a87ff17d2051c6f78ade884b00cc012806303be171428c406380c6236210fc21f134e14bc64b421f884a03e410f44cb840e0742031c8ab00660094477806310ae1afc0ef88ff1c7e0b24366406380c623621fcc6c5070e2f5a031c8ab006600940ef88ff07f20094477806311e90d3e1258baa80c71f5c2668be90d8a2e0c40b85c900c60d3c2c28bab030622421a7c6c5070e0d3c2d54457863e09ea1fcc025074f171447e422d8d162b0c19b421f8ba200ba0efc3fb027f18bc4c340638c1a105c2688689164e2f72012c21f004a018c45b88af115a22cc45488b5117622fc58c8509027e1fec609854c80c723dc03188d8824304842a5406391e223e403188f4827f205c592817f146a35740a3406391de018c012813f1202142432387d50a9904fe51a88171202051c59280cf80f205fc13e4063843e23f2012c8f711560094019805b1cfe17d410f849511b223d447888ef15d60a3406787fb104220cc47e88f900c623ec09f8641037308b4345413f899e132c21786c511f619043458689046610542a0813e80c737bc47d86410d161a24119822d00c5033e40b88fd11f21b1447d80cf02fe31f202dc6d71b9e1b62012c21f11aa00cc01288b7115e22b445988a9116a22f445d80ff117e0b0c45d84cd117237046068ce300b1009610f88d500660a3401288ff168a355402d8de708ae133449f891911c60ec455e8a3914f1009601288fe827f2b1c3938017070e1ddc3e483a70bba06e409f80010b5a28cc6b94063882a19042ae86c5085e25945b687710f62018c3ea8e250dfe077c3e985dd138e04fc0674025843e2354019849511de0fe448c88e3126635244a1842f05920b0c41f894117ba2b5c42b802514ed0b0e1618554804b250c4a08d6b10b2216c41187ff1bde00922aac9a70ba200bc212c5b1017e2a7a012ca35127e1b1457584250eaa0094283824b0aa90fe610f88ef11f223f430383f910ae351a1fcc8f511e213343eb880b085e38945f483f88ba300a429880bd14b6119c006838587760e122d8c671039637f42bf83bb0be50b0e29780f9077219bc4dc898f169a12ec65482c3054a17ba2b4c46700191556362846f013a1e922a6c55d085e2b1c1c487fb1066219460a86ed17e21cac302871e88af23e407f84571a65016e5a2894f122618a4476894712b2133416486070da6215c40587d70ba2016c5fc44259286250441f89bd10a90fe63038d72878732a4161421f8066087c17fcc2309ce13a44c38bb8843f1a0c019821f07f20bfc45b88af115a22cc45a88bd117e1d1c5088a7905f233041dc83c3187a02fc5b082a885ff23fc478821f12020fe421288f707ce35543418033051a0bfc47a43c38772198421989b900190bfe21784cd08ae239455e885710a21f5c1e189db05fd115e26684570e8e284414881010fc61fea212c21f12020fe4019890b120e236c4848555077219844dc8433001a30f405f84bd16c22af4154885105f21c621fcc21f084a0fe429e4457885e15a44d78747142229e410787a0884b087c3418033084a22dc45788ad116622d445e88bf0e8e284453c82f90c7e16c4660442591fe23c42a6821f1202235447b842f1aaa1a0c0198425126a239470a8abd10ae21443eb83c313b627ec17fcbe914220bfc22b44258d06109447a46198dd21b9417c863f16dd10962ae8509084a1d1c5088a7905f218fc2d8ca5b0b5f2dbc219800c8ad31424266842f157a215c428885b0fae28d41e189db0ffe2fa437685490a8b15142a5454d843e240401989031216241c46d89090aaa10cc2a6886310a6351c55e85f5097a) (q (ReplayFast.packedGroup 6 0x12cc05c824109f60f6c1ef841109ae172c27b403980a208440c48025023e00ec27e85cb058617146a6848b04a600e448086c116fd00e6472889d11023854144803884a7353412942c3804a01442e58449154e0362108c2c3023e01442e58210859f39ac156411f804a0b3c08f84490d66122c2ca8c79029a00342ba8e1b03d21b3c1e9411f823e014417f88ef11b223fc0e9c8ab11ea21d426681d285d32af445541d383a62af2167c5cb00a10b2e0b58db685871714028425b9196241c470887d11660acc064425389aa218a121cd1110dd01460128051007614b4294847d042f09f4504827a8423240446a808d9b062a72028c051069e009459685750aee003404681fd8b922dea0efc4bb196612d20a9c953117a23ac4ab856f114503de046800c80a303dc028802508922a644808dd711f21b0424584f702a607f447c88f703be23620fec90f0756376417c82dd1c361b3c15441df9bae009447d88fd0d7617dc0ef8891106615bc40588ab1386055c12141df8bee0aaa0a9c4490d6605ac0ef8db702a5077e23f83631a1e09f20a9c16b08921acc241808f005e077c1d68367130e00340a982ad09522c6a0efc4b30822139c215418f9bb2243a0bec93f158225020b5c31b031d047e245802482031b741f2898680ef2ff445d4051823e15dc2ba88c101ee0094245800d00a2139c4c383fa80a302fc224899d187a14a423e83bf00a2006c03b40f7804a0404363811f0afe160400680f71ca505a60fa817c828f07dc0be411f965a0092087c1f905ed040647f8e7f00b503de05f808d063a27d4504827c814b278454540a18202374a01ec345067e03a40994025804a23c2019c43d0d990096052803303fa00f401280a5149635341958033051a355407b890b126a24fc4a7894d01420c245cd40f791de23d40198025061209ec03c80a5149603dc01e8d551a9a0cac146811f021e2404050c42f028e02843f089df170d043e4a0810f128d047e01280a5149623fa087c50902d503de0528033004a0c24211861b1cb609ec219800d010a124a052c0250066029439a82d101ee0c3c108833f035a07ba07bc0a5004a00cc168826f00a600f40b480f7021e2d146a6893f1296253470a86071506285c63240f7807a00940528169021e2d1401982d104de014c6a6873502ae0954195828d01ee133454187d30fb21f5c4ed899910ae047c5fc86c90c22355c42b84cd0d9a1b2406982ce823f251c1d88a7881ef0094052816911fd02960128033014a109401e80a515d623546aa80f71aea2d1408788ff195e0c2c26686c910ae214440589db023e22fc4a3825b0b1503de0128033191a29144c581f305d1029601e802500661abc161803d004a1abc08788ff1aaa235401986af168a1334217832b051a0c2450a82790866108c03c817f0782028445f894f128e25642ae860708ea0e1c1c480a5114a2a5c403880f1332271c3ef871510b22f7c7128be90da6142c165882c814b28541848c71001a02145648889056229d454640a1899a14240a387e1146a214c3fd886501a63194366854b14f2284416780f7041e0c1a01ec5c5004a00f401982d104de1cd40bb8b2f01420c3c10b80a5092502864778025149200cc01e873502e205dc168826f014223fc6aa80530d6e094c0ef830b8d6e133454187d30fae276c42b86c914ca047e2848b3c81430b440508cef003e2574186830b01de00bc1dc8990807b17140198025023e00f4212cb69061e1bd437b852f17c231f208fc03d004a29246d08253023e23ba129c9351296253c4a4894d1c2a116208fc025149200f46aa8da1023e077e49c893d004a292449d893700660c2450a827900f205fc0b584fd14b627fc359844f001a2cfc1588b4b155637fa0b5cc551669047e4808da10b0a375c28486e510ca218c3eb885311fe13346d18dc1150609645c7403d804a00f401940a18142263c08f40a18c42396a01ec573061210cc1458279001a2cfc6a082d50f9900964788033004a02840b58425031200f448589071212243448881fd122636740a1ce5110c500f6212803303fa0094212818902d63554217854d014235343418aeb00660a3401e8935129e253470a8142807b35540ef8495007a24f449b879f127500f66aa81df15d609542a0803d099a32bc36488570fae2e0c541836f00a600dc3f8813704a515362e584248287048c3f08863028e289c508403d9aaa10bc4ad8d5f12a636544268d9d10ca218c51a872d028e11bc2ed803d070e050c12945419aaa077c2a089370bfa24ea2a0cd5503be10bc57582550a8221842fe86110c26133428488e702461d1c3f087f90dda395423745419aaa10bc475895b1abe254c6ca89af0dca213430085ff10ca218c4348a350e5a1ffc0a3846f182600f41c387230e3e1ccc3e0814314dd077e2178aeb1266251c4a28d65099a077c53c44d1901a1172212c42511dd128618f8c70884b23d4019802502d6028421288f71c7e23f447c88ff11b223ec72886410ff237bc02c442585ba1b6c576826c87a709ac15643ab91b624244878913121a103444943179bae1b9a10fc40d113105ae019802502d6087c2c081cd062e34fc330802f017a0ab473682d8843f0094050821f0d6203642e5816a862f198c0e58d3e82d705ac012803301421edc161416b814200cc012816b0d62) (ReplayFast.packedGroup 6 0x3a8447c404f804a121c02740dd84da05b400640db8296221a060c5650bb501b64ad894512ae23ac451840d12a501466e483bf01b9013e012804f00a20c240368025184e0144060802d0052124406d40dd838e0a8c4c840db81b6285452d8090818301b401280510b96124450a82791796327a028c0dd05d20144098802501820874111822103790306098831b0181041e59c86e88183041c0128553020e04c4016839b00da009406e814d005200b4613849101822a6442182810432084c15382af021e1a620a6c1cb079637dc15780bf029906f6248828117960aba083c131063604c4016839b00da009461380dd14b6041c6bd814d00da009461380dd14b604c4014802d092223fc0488e09050205fc47c88f11d4223ec47b8e0d1c662052083c029020e37240de823b0d3230a4153414d96de135c006410f8172043a098c2e901ba04c4028c0250922163c36a8c790d6605340284131804a01b461380dd05d232ec098868d0d221a3c31f82ff05f235346aa8491058623fc01784090cc2330c25e84db1b922d24048827d16f605240a781fb05620c3a098c02500da03741748cbb004a309c24882c3005e10841858699048a07c400c81e702610c2e2108c2705861244188863b062e043c098c131055a156425484a71b761acc1b1839885ff00940368c2705d232ec52d830b0d1e0bfc0838dc91c5a12443598091050205440cd430b804a01b41748cbb0615041e2488106862f2d444d6800b005e0e646dd43118bca1872185c025184e296c24882c3061600bc04884210502041c34c819b18522cfa187cc6712010c3616488aa861709140f381f1054d0bfe01582f70d010ba62e5806c8483247446e88af123226cc4904173827e0aba083c559020e04c407482a8827f26740e381bd1c72003206ec5c500d903062408e0880db0094036804f818200ec027851f0a460372036c02500da147c29180db027d039e073834681b70c2406d413f804a01b428f813f094637246938206827f04fc03684fd1aaa05cc48082e91aea23fc59e824110ca218c405885311f6317447b42e982e601b401286db0dae12444c383d7187a210c27e8901004a148c28f82e909720a84140817f11f62b0447c4173804a01b428f84331a4e05cc56685811b4d098e46c88fb0bf20aaa120cb3d031b218c4298e44827f098c012806d0a46147c1748d43027e30f46cd806e827f0094036851f0a4604fc131818d0b9213f46aa8901167a23fc46c886310a622ac4b585f504810ba62408d271c1109062cd82410d62113c2288c110d26168a120c9a50d662dec2ba8bcb005e12e418d82cf077e081c12042638922009209fc13f0db506362b98173804a01b428f86b3051610cc256830c80db0094036805b069d01b60368309004a0c3c0368309062105be0b9891a8297220444280ff10fd01b6012805b00da353447f82ff1aaa052c27b8d751202375c0b7844f08a200340c682f906fa1b9c431885304c636120c6c2530962129c0c6425384a60aba0c6c44f073211443588dd7096e02e45f18dd50826107400f81c1054e0ac40fa8d8508be215c42c817f102e27843448e4e82df052c012805b00da24046eb8d751a9a23fc17f8d550d6605bc17c831b06fa1b9c43188531b0a1b2415884bd108212cc6d6858282df1acc0a5806d153205bc6a9800c82df00941b384bb04f612445e5414b804a016c0368d4d11fe3554219814b0d62114400681cd02de0be469383b90b1a17cc2fa863f12021b9c0c6886310a61b2c131c2b11a1217320c6c6e710c6214c455896b027b04f4472416f88a2003413c818d0b99052e219853b001a02fc52d84bb0772349a036c0250296372426d806d0d62113c253898f038205bc1568c290a9d01b61c182f9004a052c26d84bd00b60c2c6aa89a500da098c18b890084c7218c42988d905d223fa036c06d04c50e0e012814b061f372402d8a5b1c5a350a0a5c30b061e0c44012805b05f237144c7844f07321ac427b8d551a4e052c05c84b10542375420e801f02de09b42a785c90bea0df44768cd712b60b2445f437d9bae1b9c431885311b2390c47f414b80b612dc6cd83ff075a052c00c81c102de0ab42a788a1021d052e00f86390b4615640a580e905590c46187830b09ee0bfc2278399133a009418880b9096226345f18dd5083a007c1be81c102de0a9c0fc8c2a86230abc129898e861f26746a1430b804a016c2b9830b09be37243e68e571ba637344d283bb1b210c2e4ce8a5706160c3c05c84b10f9a1632187ca57133a12dc1dc830d9a4e15a2185ca57133a0c1e4d2800c85ff009402d82c285ef0b2c05e8a5b0ad10b2e014802b07090b0e05e831d055e081c52d8dc91c720034129c14f04f1090600d82f680b7137453f805b191a0b844c383dd1352156470c84910261009601280390a5600ec0c4c31f0ded01463f886b31522346a01cc039048200942458051007614b4294818884830094028803b0072094c296852908fa09042e6425380720094028803b0a5a14a422482530b2a227c2ba86b284a711f4120c9d7005d084645b88bf117a32fc45a4189805e00f611f83110079047e1c186c880a300e41848051004a2eec13c84490d6605440cd821304320abc554834480a3009401c8a15011e0c2441b8bbb08920b2c0b58c71005e00341da838f0976))) (q (q (ReplayFast.packedGroup 6 0x89615282250cf62f3c3794225854a2bf411286f6854b2be401482231929094e6768a048483110c2718e810db61d14607846a843f14bc50640338d7200ca0a9c04f02a6049a0f4cd1b0fe1071e33685f280b7013c028805b0a620c8c05e8d3104a602f40b9c323037d016e028804f00b602fe2978d15005d016e027805100b601b6506802e80b70c846644051809e016c036857d0af2014405e8117037d014602785c1009e01b42bc857d0af601441848cb5001a02fc0504051809e01b402d85b502b201442948d8119990146027806d00a2056402d88491b4a01b402785790ae2056405f857d00b6212405082f9097a170c2da8cdb04fa0214480836302e6070e43a806111550146027806d0b6a170c2b885790af6016c28f8159017e00bc16780bf005e336c0e1831b0346288c1038050838713744c381c1935230f20dfc029014106f655286e4832b07a4156406d809e1704036415387c2388a036c06d00b6013c359844f089212b456881530052045c1578467029e19f446f4153805e071c1578223028f0e545b240b98d9a181c6bf40a189960aba036c05b009e26c43598197131d016e02785c10142013c05c857d0af601b402d830e80db028402d804f017215e42b88d751a9a15f42bd86b1090e003405f8a5b133a12ec17c84bd073a170c2da8cdb00da054c0a386c9037d054e03687f5037a090438d414790a2276c42c89e11aea087a05cc04f0b82013c0508147032a016c568800b0386054c2de8e210c660c2415281c105a602e2152ce2d1b91054e0e18ad10016013c0508147032a016c2de8e210c660ba40a981c105b2040425b826d04de05b44ae41c1875a28c20a9c04f0142051c56881c305d216f42e18449032a016c0cb8101096e0b0c17c82a502aa055c036c1531242256c361806c82a735340a981bd0fea35d40e0895911da134c45241c19a9a054c3fa8d7503822f944b5885710160c5c17b415386be0d9c0a9894486cf35d41b3895911da22fc5b888a486cf1b0c373886510c6202c4298d851afe070462088b886bf329c48f41c19aea218c429896b11b102e615382a9038202e42588a31003d0ba66e484a703820ab40fa82e8869f215c3eb88f1151a21d218bc6a30b162e52187c00d0612296a120c1bd04821b0c60242419aea368403686c910ae214440589db05ee058c448421f8482087c47642418dce1b0c120421f92b22a2c4524195843e0ee433587cb131e37242594147809e17040e1844915a2002c0278395028e0c3c0ca80290cfa2a02187c1c308922b44005804f072a051c0a485bb06160b0a0e1c1c315a10bde37381bd0547310447d41bd8eea251a0a3c04f01422b4402d8d2705ee051a050c04f0b8202820d1c01b16bd0286027830f005a06f4358857b0afa15e400680bf133a12ec1ea80a1195213ec0e880f11885028618781bd0d62013c2be857b001a02fc25d8405073a15c44ce83d5097a15e42ad802d01420be44c38c4316a22d0c69085c30b6a336c13e80851202068c36182a3123d068e0b9836303461fd43ba806110e62214441840d10d9068e47b88fb03460bfa0b9c36302e6354421782a39806329a0b9c8d506c611740b987d2837b028418481bc843f0ee415141c39a96013a0dec1c315a20c3c05082f9009e04042e185bd1a9a1acc22482a31aea24041b188ff12a206f46fd8e131c3e1334361821f11c10a8e33589b883872b4435981c3191a129c18b41c381422b4402786b303862cb418782f9032e170c2de8101069e0a9415084a702aa1b740ab85f504fa01e4151835e86c72e641d54213842623ea1afc9011b1e0eac47b86bb0dce21944058a350b16157c238434f896e0c5e273898b130e0c460e082ac861f349c050430b844619f217fc5d91c961b9a0e1cce10386073436e89830559028605081fb8b82013a0dec6c910a205ce4ed813f91e223d447e8c7f11f5040620484051501028602780a1089204fc52d8100827f013c050813f0892139c4c381730726120c5648159037905ce2738b2d0af207ea09fc449133a04060ac86b28143013c050857b0afa003405f8a5b133a081c4c540a18202072c027813f014206f452d8d4d120223fc4a88173072200346a584a704a505ce0e581bd009e028447f8a5b005a00ac0b9844f1b5a328c1b44173801a1acc25382a9055e0ac40d8814f0b7618fc67c88fa81432d6405083c2827f04040b9813e85d3065c22f4173805a00ac2278dad096504fe4ce804f05860032080c04f0202296c0ac81cb020204fc1e18a5b02e60ba4626839485d3013c626800d0d660ba425389ab0cf905ce02782f7139600ba09fc13f072a0d7c22784b2827f10a408081cb05fe18cc52d8c4d009e00341c086b305d219f40b9813f182e02e425882a707ca28f217fca5b009e0bdc52b82fe828f051c5b742ff872a37d40a3c66d005d040602781010af2051c27381fb94fa05620a3c04f133a0562080c1bd009e07ec4ce81f1039610a4359844f072a0e0400682e90cfa05cc09f8c170962040461a814685d316ec6fa814f166d0b0e0cb8278854723ec11dc9010427190c47e40a189ce261c4c584e912de071405041fb944a18941d986dd1af212da0f8c5c3009d079e2fb88fa839716f402741bd931638b4359414d8b1623da027c025009e148401d831f13c504c60b5802e821f) (ReplayFast.packedGroup 6 0xf7e31286d713520f7c0bc41cf80160d940e744eb8a4e00ba17fc7790f310b1e34d869d05fd099659980e308cd097e35d8bc704ca2f6412f824d058e20d2178c2f10d91129e3248b530d11100e26188f487e31ac42f684090be10f8e18d8ab887a7261c2778c2283571b5456584fb1c36129c6824141805600b4194403f8aba0dbc1b8881708621b0459286470b221d54372814110c61e543968041093a00fc1f887050ee61f141d485f714ba26dc53481d6819f30841e98766808b170c2e4848d07c6013c29f88f70b86172c23684fb11ea23f447c88f3120212442888647008a2fac63480cf09a101161738a4104da06b40d5833f008a09f21f1c5cb026a149429387e5005d04d61f0849114861bcc37b8e930cde100c58f81350ab230a4275852c858b1fec3fc87d710a611d46458ace84b323f447f88f701fe23e211bc6471811082e2e588f500b613cc105848b11de154c1f184fb097a1582105c8f50b8623e402d840511de154c1f184f309f612f447e88f311b21b8c45588f10b921b1447b820b0ff61fe43fb87d7146a276c541845b17220dbc03c8259046e09ea105c7d512d21b146f78cb104161f4c3ec89db0fbe26645c8816500f22db413d86ed046f0c7c480420b996210546f784170a1a15745f4845b06de08dc16281651016082a162c6c512f220b43a1881b01021d7c5c8420b90661b140b2860b058a1cc4403868b04161f7c56f8b908ac321d445585610b1b25a446c456d9012277c71a456b88a6352a2b3ca0f0acd15a650789a70acf1bdc33a8af48aa713f40c485528ac310c4479455593ce21d22a9c90100b623cc28188f48aa334b445543e380b613cc5a183e305ae0c244c044e589ca013a1ffc7d711ea0ffc477454d998a150650b82608a7b2dec01481131b2d01be2458485190e16f463c8b7b0b3e11ec03745399ce204ca298c4c305e22cea0bdc1f702f512ce25988f48a5f251c4998503124d01160228ba48a5b1e4c31b40b5816a12e2295cb9313a22e72294cced17151486372820f0dd113b60178525192d10a6214877f09da0b8436d45079c62243a27dc2dd0db6141c27d80bf0a17138c028450785ba1b6436d83e3000e33445ea801f0e26011c67344fb85ba1b6436d83e317e607b4668801e89bf0b7426f44f788e623c227ac4bf11dd13a65918aad1235137e6818c3489b70b7436c86db13aa1dfc31880e51b7e05c453542758efe167413a44d7980e326460f44d58d6a181c59d443983ce23da1d5cb4112110bee3208a8a82f3187c2b98178823712fc21889e481e710a44c48438815f02b408d82fb0a2601f41d5872880ab092421b80af00f6015407980430f19134e12489f689a31b0c5ce85111709132e18a827e879f240445588d908aa14fc43a8a7b00a223cc21884bf0a0625a2125cb1f084104762e1811d11ed069602f845c823b12fc35d8431091621d448088910a0606942a585490242047409288d906b20be42d383cf10ca218c3eb885308ba014c12543cf8d761ba437586a30c7e193c3428a8116da1fc40b0805309a2162a1acc27904f60a4e0cb84a8834b12fc35d84310ff61fe440187d70ed6214c38b845b08ba2e1c1b7805300be015c5ed81a50496236212cc7250dc9092e520826f11fe0ac456741a5846a0a2419a82930349067e1d186530bb1035e61480f10afe168c1ef83591bb6007a01bc85313be10c456786c908b6078c06b83cf0e3e1c2c00b873f0f7220ac01b806504b2067c125879a806f000c01b89c506e9067e4ef845b079e2fa40cf86fc898b2edc43444bb803213e215ac2b7056912de2368a4e8967140c48044b192b6140c49744ad9d36239a04bc8e310fe025c6d744a98fe201140f444a790922c3413c827b032e128e65580091085065661182dd0db228746df80e5032911be31480bf080b11bc202890288eb098447f447180ea03bc36f446f880a2caa22fc879122e2a5446e4459840e3284154443d9bd6007a21dc60918ad10e636d8627162510be0bb801e82431314090442b9212249c25f893280bb0174497893b097e2442214c6d90dae0b7c589424b8ac215ac30a419f833e092c30a856d0f35109608a8422871b1c343df842f17be11bc56f80030719108e29c80bf0a7910861f184f487ff10141ff845c880b10c4217891487ff017425f892e87f705bc49143ed85ce1b621f0c6d90dae0f4e2758796879b09bc4508071147d0f2e2b987cd0b4605dc0b883ed039d0f0e2af85f7143e2a1a1dfc8d9165222421d8c3b1121d0a9633882a4870b17e44c9838510950ed630689f2876310ec488403380c200ca1d5c78311ad077e05e81de871f0e241c7439b846617ec345423d8d161a2411e850c871f141c1f742f5824a21d215ac2b512f103a619f834505a607740fc80e905e90e161b78bdb18810e0e49b8933116619e444c43238db60c8c36b438183a2109a1bec6070aba30fc3644321864234e21b4c3cd079215221b3c56708710d8e00980a686472c7c3f943178efa1b6a187c95711462a2c47542f78fda277433c421f8af61aca07cc8f7112219e445540bf81f2087c29880be843f03e410f8e950de50ba62da827c85872f2c14042a5864a1bea112c28310d903e61128c9b054a1bdc07c8bce854b326c19382a512fa1bca152c327132d0896112852f0dee0c7c112852f0075)) (q (ReplayFast.packedGroup 6 0x276c2e1850311f2360c2f086e4811b121c04d84410892003c02e808d1156097c470887d120e249449d8abd00c21502046c47b0b96121c04d844100d2240450a85c10119043e08786e4848b04f447540db81b62222112c24510e608944374245848a0a1c142888e848b22a4144888a848701a4489890b0d82371a04dc4870892110413a833105f2026c00789cf063e0bd4299815f0de617d431f824b0b9223645f78339055620cc41d87d70e2e091412181e583ca0af44364339916622644658a8b15860af2125c24b0645026e224844100ba10b413a833105f201a418f88ab1c2e1f5c19c88ef11ea026c461433991b6279c4394331889a112c37b85350a661204702428f851e159a14dc9cf07262a02147ca0f139d09fe45588f311de34b443a427588f2290a12fc3cf11dd091646488c510e234b44534223874633f2073c8ed0d862372047c57917a219a456a811708462d3c2058a80801f003c4f880e6801f003c04781a9890a23ba047c00f011e06a2102c6bd04921d5a0d4c00f04ea17042e585c511f223bc47886c5145a134a096c5c111f1039e00788ee811f0f4c477403d84f609e442180070335003e00782050db21b5c3ac800f040a1b5c22a8497025a122c01e856113520f6c073827b08fa023c23f802f17ea1044348834481cf171413a812d091606a42e58455001e17042ca80e71202125c1028b431b0601a417c8313044618fc6788aeb048a097c3ab8715045e23d212fcbc31cc5091622a806903b21bbc73188650fae08be43a855111e50816315869513d22802096c49708aa003c0d485370926081409680a3010e08fc017822f044618ac34a89e9068d08be007823f0b82172c1a0834513d21a5c4d484110732002c6cb412d840a04b4111827a825b003c22a8493143a04b434a800f08aa172c0098b5b15c20d1a111c00f08aa125c36c86d70ac20ce45784205801e11542498497035224c42e08d5500d209d42e580130b8a18fc346869107da2d0c36c86d7097a08145fd866115d62404111827b05f20cec3778b5b10ca014c1c5422388aa01a403c80a3068a0be40ec86ef18aa3992102c223044208fc051827e8353003c57f8a4316220a3c50d86650849057e36c8b0f0ac1003e0078aff08aa09d42e085cb0b8a23e447886c502be0654269862d1a0e124457f84970b962bec10282450ac20f6c34c866505363a4c583419583120c7c13d81150661057e2e288f70b8223e42ae800f15fe125c47988d90b96224422a827510ea0a240af8c27032a308c47a88ab097a058c696806115b61f743c7825e82bf170447c88f10d8a09d42e585c509a61d3c249400f892e170446c88f311f22404360800f10ea057c47a84b3097e04941e7854b09f61fdc46189db13d9057e2e589010b8223e436085c504ea309c3a784d2801f1244049849711e624042e088f90d82171447b855d11b2172c448845504ea1a0c47a84b3097e0ddc14681951156122c0b188f115b626bc3ea836f06e2003c20d8cb10ff61fe43eb8a3517d224aa007c28308aa01a43e787d112f21c74117800f03521da44ef878717d2057a1bbc8d911ea23e436088f70aba224403488c30576122c432886911e228d440b87550ffe0ddc0c28251049e151213ac497092a0fca073ca4101ce09d45854495890a125c24a88f089a723dc45588c31122236426988f8892f1704629804e87a70f4c52c4495886e23ca206c6bd11550fce5e088f28237058c08d436394f623ba16ec8991422225215ac6f5022e1bca14dc02f0846199c379408b811600320d8c3630925011e2fb8a8b081a1a6c418872d12c6195c1e286a7105e276c37583f3136e1e0c42984950a2e125c281849b15b2011c0da829b056a2592023c5f7151620cc405855f081a1a6c2c581570d8620c439689b70362131447f8047118e121c465404785ba2b8c156804701c2137a262c56f115500f6014803c821309ec4fc81090a710a3e57d828e88e3270413c423f847e34ea147ca43183a32f2116c235024a1a7432082fb045a20c441d872d0e2e176c147833488430b9c36f42b7856e02ac14d43e18db6108436c406991de1aec03488f687bf01e45494377898a0aea17acc9919362bba06bc3df01ad01a63718dc500d2122c64385c903fe01a44b086b284eb09ac23841cf8a960bd446c406980d2321c2de85c903fe14f45bd8091009a1aca034c5250dc20f842c784fb0d3e1a6c2de85c9009e24c40348d1716f601e41e584f680d313ec1f085250b1e16f42e4804f039e0bbc3bf879703fe09ac03485a306ee154c00641cf8dc224c40ff869f0d3609b4619827502ee05c40068b7b00f21acc0e784f796fe219451a84f68b1f0b9c52085c904da16f40b88bbf0925149647885bd0b920f8402784fb0b1e1a0c1e581ff1202153c35984db05f2114c15882ef16f61dfc03c86d7097a1a8434f869b118623d447988fb09fe2e4451a8bb287c30f8429282ef0efd16460ff86b28b1f23f42e2858e81cf0b9c50e869501ce09ba2c7c76511dd158636b8bb10db1156634e85fb0366176a26dc6d90db61dfc2ce8dbe8797136c30f8c2113aa1e4407883ca8a4b1b6436d8631162513ae29284ea8aa7114c4d2454f8dee1bd44ec852d881e108a293c49107c231e42ce85cc83eb10bc13640d78ae6187c4ea86d701e2007c0fa80d70a9d) (ReplayFast.packedGroup 6 0x123448088f91aaa194435a88f511e229e40a18074845723dc44888d9045622aa170c4370a2601f42394037898e00da07bca8101ee09dc2bd85ba85a7003c47f42c18a363142152cd2311ed0436152810d000d0a96705810d00110a5e28b83010dd10a461648ace811f086c047428b84f209f40898cca8507065c13242759a961acc2bd806a84cb09e413e825f8226024212dc53b00d5095e2ba806a846f2f145ff8c20807b2124586803c8333140c25f8431033221943eb803f08b508ae1a1896a843f11940b88c18842b143c343403793be00dc130420f8f1203220fec5b5032e07de60c86b283df1ad41c2411d88aa0472025c0bf009507a603483fe83af157425341c9801e153a023c643008d06fe36283668357398c12d419f80d22e020ccc6c1046d06362b2819e82db1adc1da40bb817606fa061c6c3181102de357801a801b02dc00640bb81760032024c04900190136026800c806300c400640098012030a003c007018502460038090820701a448588c50a0e0ec2044c089020614d42998a09106e350a081c10302da20dc4ff80890d6505d6448828912ed05b61938a08820700b42458c87020631140ba85bd0335040e245802b190e02240cc81fc81131104226844b011209f4349808d0916302a044c96108820224643808c81f72214439886d057a21c2074c02d0052108c152409f91ea13fc47940398b92027c246803881bf1b946008d988073037c30f816d013e075c01c83f70bea15cc24280e911fe355449886b3108e111c006818d0c31037e30b861f0c421f340b6809f07ee188c24680df01d3121447f84010581027e03481d70c3e00e40b683f70c461f3431086170bea15cc04f87bd129a24bc28c8cd30d66037c187882f13b63024373892105f209944b040df8612391c16980df08e20cf204fc06903ae187c01c83f70c42185c2fa809f117622c445b8b19111622b42638cc50d8228ec42c82f913c22a2c34588a9044e03a204fc8ef0c2e01a40eb861f007205b41fb87cd0bea15cc07d81c903d2131c662885910a227844ed88f90d8223f4323809f181206ac44a409f8c8e2dc4345822b052e1b0404f8ce914761b9408187a083d3124443d41c98bea00e4030854d11e503ee034805d0d92215c3eb80fb00c2098447940fb80d20174364887500ba031c47e885b0ffe21444ed848b1aaa333c49888f50dca083c27481c904ba133c14880fa83af05b448041c990b61ffc2a588f483570234359416d82da03bc1fb80390c46188430f86170bea06ac6038315048e03a20d5c8fd11b223d447f88f300d22cec42c885d13c21c5c44888ab046a0a0c164832e82db15cc642848f145e111c222800d035605b437986f5182202447008407063e2e220d5c6710cde273c01e86f682db00a4193803d0df5055654588d881df03bc64d832709d9051e0b8815481df1bdc37a867109d503461a38147068100e631180bf01a205b42de81ab0071029e07780a6835715cc22181ab107a0c1a00ac01512b5071e247804e8357110c1dd83790a5105b624681ca82d3148c28f84ab005e07240e340d181a2016a0acc27d02a22dea0a3c21503dd0506278877e81bb0b2455e8a190fd5005e3d987b90ede1cac37e801703ae141421f81da810b12340f840758bfa2bac53c886510c622ac4058d6310a6083412b8c4080a3006c2e182590439006e00d898b00a20bb46f5825f0036262c042805105da037403a804f1a9607a435985b519b5021612f81ca80a30874042801b09ba01d405f825f00a20d8a042c01b09ba01d427389e9131629140f98347067e042c5fa40758036139c4c5825f009e01d452289e903da07dc0f9834701460ba4359844f08a200340cb815480eb097c027801b131601d4176808481bb113c22880dc810b09b4619816d043d01d600d84dd001e097c02780bf00a2122c2de88ef11f624040348d8f00ea23a446989431aae354445d82bb0abe268203ac8f70c86157c33b88aa803701d412f801b0916003c02780bf00a21ac42278451001a065c13e8279010e0214080814113622dd44024085872a0c2c6fa40758036097c02786b302b20214174401b8036097c02780750ae20a2a03ac00f04be013c05f801b00ea014419185c308a21b5c36d81f919be378470d407580361144007825f009e02fc0288a49148a2c7c36d89e9135212e465282e90d65006e12f804f017e01440ac801b1492170c36d8a2102d22cb4359844f001a23c448086c31b961acc2278b2d111a32ec28f8b67028d006e12f804f0b7a003c12f80bf00a20c8c007825f009e006c03a81ab12be087a00dc01b163e1f9a0d5c25f009e06ac10fc00d089e087a0d5c25f009e09d405f80510afa2cb46fc81ab0ec2147c29182168357097c02780bf0afa2cb40d542758dae003c12f804f07ae16f431b81f90db5097e0e08ae88483003c47e421d817e24020e0c0bf0a16016c36d848f130e0704120409b99fe2c543188c2480970c7c0c486f5081e276433d8ceb043a109c15782e10096030a046c48b090e23d404d8901088223bc22488f3085a2584220809b011a22ac243825f097e140c198806910ea34b43e989db04ea1b045c6427591fa008c5438274866301a42aa87d30fb21f744ed89990f1e23f447b88751122298433c802304eb23ec30c88c284bf12fc21685550fa6)))) (q (q (q (ReplayFast.packedGroup 6 0x2abc134878304920574393870b0eee1d44104853b006202cc010830503760a620d3c853034e37b447e41a791ea069c19988fd057e1ae44298269060e2d2c4798443145e23ea0d3c8530d720afc183833904d216f449381a71b090c1e429830b009e0c1c1988313158a0ce62de893286270c2c027885306250cc6185804f10a60cc419d804e860f0c2c027830706720cee2de890886730c1c185804f10a60cc66f68542860f0c2c027885306260c2c02787870b7a0afc12482550b82170c44d8547060e122443f430b90a60c2c2de88f7062737b4648430b8f0e214c15f824906160c4c48289270662124443d85470b92225a198c6c7065f01744e4431391de214c15f8ace861723e442986b904921b042ae879b13920c3c20242f7869a0db2168c4150a02152203dc12100f620b2153c563049e1d4a13ac23b19f62f1211dce7d0dad02d64c780f101da02d41dd8db2845332d4748419f8c0e1b2442889db10ae1f5c37286e90a42193407e89650f62067c1e2836f0751067e61d8461006a08a207fcb450a5e067c28184b101fe24a20f7ca2906b1067e49685031271060651c8cc480c721a43ff8865146a1f5c5448c1500c505b65678c8b04c105863598847183207340b683f102c10126141804882db17b42f88409077905860d1815b9a4e0a9a099c07d00f6259a085c2e7067e0d1c0858bf70265042648c86bd115d04163eb88571b61025628486c317da152c342809510ae3192020c2130081017e62f88ee808318fc4808041056a1bd4379801b15f20c5418f8af7005e230c205805f11fa123c237816d150223cc478806d02da170c2de88f500d218fc37984fd11f6224447b88d911de191417b84bf11561fc4029845d0fa61f644ef878103021fe40ed849d1bde088a02fc05f0b8609d2077c07d0209017e02f83fd04e9017e31f85850de60ad457c802f08161bd418f88c315ee0c542e68a8100be306406988fb11fa224446c82f71155017e036849280af042413983130a71010602082130439010647d88ff04ea170c44882750b7a01042af88f6808318fc077823b18de230c03682750b7a170c47e88f311ea23dc26184d51876215c428880b0fae1e0433c8c411156056c0b0804110ea015c4778485033d015e130805700be07ba020c06d11ea123c24588ef11e20dc41b784ff175e01020cfc31514360a0c25186f881df23f40cf88fb0c8603ba0cfc8fb04ea16f46ba85c311fa067c11588fe833f09d42de85c311ea22446ba88ff11b208d40cf887511e623dc26a885710ba202c38b8c4118b61f1a0cfc48f033e215c40587d711de23cc47b8c4102ae2afc23a427591fa05b647c864111f5034e13a8e1a804b10cc22186b30a7636ac6c683e3097220a401785d71599001605f804f0b7e0c3c0018485000a216c3ff8487004a12dc24588fd0b7a240447b8875042a23bc47d864300b10016242805b11861b1c03486c90616370c0378d74800723cc25b830f090a121c24586c709e601a447e84b312020fcc4778875000600143fd87f90fae214c69682610d9a322c455400391de0fcc47e8ad7000500162a5812511b2152420a841708260dac06987d71a5a0984455805300ae09bc13882b105a207740ab8acf118621444ed8781093a0e741f285f5000a190c54386a3174d00161a580d310160cbc1d4858b0f92158c00240d38fde215c55a84d5065d000e03488fd096624041f988ef10ea116c3e989df0fae276c3c087f910ae034c020849d0a92085436686c902da0fa434281e30e3e1bac3a587c109820ea400180b0865f140c24e8c8306d20d2c1f48375064b26ec1d4430f890a121c6c4430b88921214243899500490bb62bc8b2c859f0bb416784b5133612e2176c0bd133d09ce17380d104d9019e09484588003019c0008d5a82ef2c54176817684af15dc12b4177962a05dc1398b1502ee13c43bf84690b4637c412b41359bae1baa070c0e1021903be036890080931acc3f88c0b00923464618406d81de0c2c192832709d601b2077c48711e20c3c461830b091a124418a80ef064a13ac197800f0662172409a832311de12f443a88d91156092415982850fb50cc6185832f001e03bc18a830f11861b84243848d08de01a4248852711de23e4362887511b223ec455856504921e12197c30b064a0c9c01780ef062a0c3c46182f9090e123424880bf065e0cc42e288ff11de0a94575806911e623e447b889111b2131c57388ab057231e4368815715a50cc646188ff00d20cc442988d90572362a198c7a71062236415c88fd0662220444e828917790cc644888fb05f717e417d432f87ce230c370846f017e172457585cb1aea0cc419788ff11b223f403488ef1892214447988f911f6131c3208ba6866335d446188ff10a601a462488d8865f35d440a88d911fe23e415c8aeb0dc211bc03480bf0d8a23f447788f311ee23ec6168513098e204c3208cf9195a1cbc1c381b71a69035e1e580d6861f0c7c185424791e622ac477835510e904ae0958341068a0b8c123430b8dea1bdc275822104f100566a788fd11861b8400a83071156181c0138c770d86215c44a880b17cd0c1e3708b950b2504062bc86b31396306461781cd0202349c0178d3d16410c06545885f018501d647b848d090a050c03a88fa8287286c5218b11081e109203ac5c1090a) (ReplayFast.packedGroup 6 0xbae431879510ca1f5c264845d0196127a076c27104da03b46058e6718621eba170c61d038a36342f783e3077200ba145c28b195500860108318859f05240cd41eb8d6202fc136827101da35b44c282f30cb219bc0f58c810be10b1e18f8b6e80ff0b1c44588a9116601fc59442c7806220c40aa425782ee1bea129c25704de09c4171859904a50ade2de803b0e6a165c35942b581c60432070c2b1057209bc461831f1426038413d426b8a1a0cda12fc04f0886255211cc02b058d08b628484ff120202fc479409f91ea027c480850911e1027e47880bf013d05560aa8890818b13bc58a84e3130e031418840c18c8221540608b1d0d16005c1b942238db22c7c1f041f38b8212342488c78824f285418481271a49079e27d8579020207dc3138197039a31820f2c00f05ce09cc61080eb07c106e664586cc835b049455040778312197c03b402189ae01b418a8020830f01b4007831514861bd42a78af708fa0884265407799361bcc03b86f681af295406b4177805a00a421141419ac2383448e412183b60d5c090410b836a06cc11141098c8e23e202bc00f02ba042c0d68056805700ac47f81091c0d01de6318076821301a408489a5005623fc20084631a2d04262e4806918321acc0ff8108822b0abc10c80a080d701ac29e8cca8213100401588fe815707340fb407f8d72130c66384a51151010e17e8900805701a4021823700560a6203bc3970651010e015800f0d8e0b3c034801b00fe010c17f81c905f2050417881870bea343436c86d7022a097c182826b021205dc03b82b1097a230c2fb85fb09fe24fc05588e2830f0504167804305fe07e41f3802b00fe072417c801b001e0a6427d88c311fa010416788f1013e23e434f869d0d362b1c47988f511b223ec43a8351074204940c3839b0d121a2c0dc81e510061fa409082e116d90796350877b01de0adc28641878d3e1a7434d8833106220e451a88170e5a1ffc23982e10ab201ea0a0c2cf00860bfc03f83150391045603486d919f61b5a056cba7105d010e034807f090a010a03fc48d00d1010e01580690086045414c848f03e5010e00d8901001e010401582cf11ee236435e88fd115613ec46181e712622f4c43288f711ea219c4f08b1d10c61cb43ca8783146a21a4350869f0d3a1a6c47988fb0d160e941d181db0736176c38f850d11e206dc37e80ad00fe0274021402b82820bfc0c3823900d21234498802b059e01a4480800f0b92026c46188ab11fa0794175811483cb1a6c06f886b0e2e0e7c448418780da23d4007806914aa026c4618187005607942fa85c9091e089416788f911fa236447d8891045a21d20fcc06d0392003c0fc8c930569079616788f90dae079417fc48500d1079617f82cf047201b40c3806914aa026c4618141056212f447d8b1503aa00ac00788af11ba072448a891f05f202ac24d88d70f061e9c2e4848f03c902ae350869f01550bfe167823900da061c0348a550136230c0a082b1097a23ec58a81d500561a8434f846d03920be447988ab11b213fc055cbb3102e02ac24f82ff11ad050603486d902821b6a0c3c069022a1dfc2788a4681570e841d2869d0d3602b45d780ab044619540c3430b983211aa180c64706010c1e00e84ba859f0b3c2de8298860b22e435e894083e7042c51081f316290b3e03485bd0b860b3c178c48f00d10b0e18f82c314250b3e16782ef81a60b4e1418c18859f01a4165c44101a50a7e70388fe84bf22ec35e825e84d722c435e892682ef24cc35e88b2816b2ebc24f402b80d205dc01580b4847334dc03441f9884600bc6dc86f681f7230c17e823901f5077e60c8aca834310bc6b4402b80d205dc3bf82ef0055045603486d70db213bc4f4407f87421a7c2ac8a69093201fa015c77f00d2087c038802a817b06d40db813280ff1a8438f84c1053e06d40db872b00fe1bf205ac0690fce0dec034821f02ee11ac12b85a304d61b7a015cd010b4211aa005c1150056002c5aa80bd01690456015844305960eec2bf81a119da07146e981f9137d02ee15286c8805702f401580b59c820c74103402b8056110c08b81151c5602d40d0402b817a00ac22181df022e0abc25780ba816b02f415482070766119c05a801e84d31b0413e827b02fe09a20dcc64b03710afe22182ce8533103447b40d78b92035a134c2f919b1099e16988fc84bf250c0078944843b09f413c849104bd083613e8279064e02420cfc4c70862181c17886c910a2276c3c08a87033e127a104c48b090a31e20f0c48d009d06ee1a587b50f620dd42fe83a8834f00ac0ad40b981721b220c9c4d511ed0576173826c824f1c8408640b38af2347c2dd40018002240405988530d8e01b419740b3817e00044804031800208744798001120201b420188531391008637a8a1b0cde1092000c307091a23d40d385c510a61ae415f86cd097a31dc1e885f5155e09a40d38683060e1e1c12482a50b9e00044938c1b03c2099c0298127140900064298c77054a173c35c82bf0d9a0f445578269034e0c1c10680210e4e1c2c3bb873f0002058c018400188aa1e0c3c382bf0d72092456e826700020a1c018c5cb112d00864298c77054a1ae415f86cd097a17d418387870492110c010826700a6049c235402190a631dc2fa86b9057e1b3425e8193060e110c10685cf07a2)) (q (ReplayFast.packedGroup 6 0x6479800500da240422a800111b2218c17e80d5172621e2040c455039501be184812704f609e416a810d08ce0f8c0cd405382e2345c6158053189d01961f483f516b900d64f08154803f170c2de804101762c9c2de806e800b001435b801f006a0c7c18a88c30b7a023c15285c10b8623f402083be806b001400f803500ca020437a408990a2157c5d34081891614b42db8d2880cb007c01a800500ca19cc4e7822880cb007c0028065141a273a037c2a502a9019637d8004806b007c002828f006900de68a8af700ca273c339803680cb170c13d827901120a4a01bc9cf05360e4c4b080f7090500d622a8492803f115400f8493000a00d4158803711b20c541a080a3143500de05f80e1061900d600f88f111f2024c01a809f000a02fc479843111ea133435b84550d8e00dc5678aa110ae216442887d7146a07a43c0845b17be0e3c04e849d078a0d2c07a808115be1d0c3da81bb04020dd201bc01f11e223e40498035013e001405f88f3086223d426686b708aa1b1c47e83a7032a23dc461855d0e1e1f841f783870d9a215c42881e90eaa1e04153809d0492076c5e68738806b2d8c00fc01f000a0bd41528aeb091602fc479843111ea133435b86c7006a041422e80bb1156014c42b82711016055c0a64035800a02fc479843111ea133435b86c7020a155200fc48b0b92115400f8005017e21d446c80c900de230c4558891050e091a00fc01f0b9221d41448890803f074c47a8005017e23cc35b8455011231f413c88c305f2347443a40059202007c360812d0009007e00288f51202115426686b7003e172c2e0804f11e6140c01a802301f900d647a890108aa001400f85c1009e23cc28184310b96171436384cd0d6e0b142a58119047e00d4167827905f21ba443288630fae214c091845b0d92161c47b403588aa00142e0804f11e6172c363826d04e208241588053159e07a442b401f800a1a0c48088f511b202c4479801f0b8a095428184cd0d6e00dc37486e50a420a5c31f80650ff2152c12e832d0e5e2b3c39e803480cb140c21884cd0d6e214c3ca81230d9202ec24e855b0bea051201bc4cd0d6e218c43487ff006d00d6218885710a2216c3eb87810ffe117424f8a95182600d4032401f915623d426689010d6e236405888f30a0632dc00f88c281630014054c45503f502564ed87810dd20254372401f8a0610c426686b70d8e2af4164885710a206f43eb89db0f021ba42908297093a127c4fe82f907ea02a40d1872b12ca081c3d9874d0f62007c06580c708c202c41a583c5049a0dd43ae83a881fb1154461805b11e610c435b832b024e0ac456781bd10a2276c3c086e9012b148424e849f01fa0fd43d04059850e046a002c8f51202133435b8005013e042404a8b230692161402c80b911f90166002809f012a016448040b991e2018c45540958b7a02e448080050212170c36380150612025205cc4551202001408485c30d8e16f400a805b11e6025450a807901720104079c4d111e102e6363800508aa23d448081090b8616f400a809519ee16e42da85b7032e285402d853711e61adc359804d06ca30e440085eb16760f7442b84110fae08a4117409591ea24042de8005013e115436384cd0212170c00a805b11e603cc20285a50d6e23f450180b911e21b94290885710a2216c4fd8a350ffe0b0404a838c8213042400288f5099a1adc0b4886510c61f5c42986c90d9a0ac4137805308ba10b44ca8d6682d3001422a86c70212027c47a89010926280c37486e505f218fc109827b04f208a42bc819715a238ec4798537076e0e442088413058a320a084c005013e2404084805980b223f2084c455009e23d436384cd0d6e219443181e910a606e202ccb2302121b92002c455000a013c00140058006122c22a88f51202133435b82ed0082001405d885b11fa1ffc47b887511f6085402c40cb806a032c05840cd83c6127c066849d078e1ba4372852101fa0fd44bd40f390c6214c0c988fc819f010455180ba806f152c0928036819331bc0c48cf7142a103c64e40a583562264052878a808f17340478322808b23fc02280f30192099c036890111860bf429f88ab019e006c47d88f3008e23e452783df0a55011e067801b00da23cc47d890111860bf42e18891008e0ff20aec98f0af205a2064c0f3008a23fc007815d11fa124424680c8804f24042e485bd1aaa009a064c06900da240446182b30492095417e800f0b9216f401382430d82220444e80c9140e0af20aec04501e623fc24688f700d201b448088c3001e121c477815d0b86363c013415d85660924036890105fa12440f088f311e21c1c5c9855d10ca083c44040f380da23fc0e088f3085203cc27d8045120214fc007804111fa23ec47b84c51122170c47c8a4f0a22134403c8268808b23fc02288d90133070416b8126808b23fc46c80450e8223da022c099090e1614248800f02ba23c402285cd04e60a0c2ab817b0841026624688c311de124443a806d016e23cc21880690b0a003c3ad8041120223f445588fb087209242af80991122299c28a40998862170c47c86c10e921cdc43188230bb2176c1d183a5074206d40db81b3052a1d4c3e9809912f213240d240998132259428b81d8852b094414a87010dde145c4b242f1903a1d4c2ec85db049e0e941d081b312e5) (ReplayFast.packedGroup 6 0x1b241878916816733cc59d885711fa202c07c88fa814f2cec36588b305922382043c0730096170c11540738022123c24285c305dd016e2468010809b004401c80ab03ee01240a3404b802217d408082a4806b21443664003800623fa008c0330d8e011447a88ef00e60044120800f0d8e011402084fb00b623cc03484bf006a012c48089311aaa1b9447c88f1033202e201ac01100e61b1c022805b009a00d418f86f50312024c2964035806a2402026c05b0ad5004e0cc88f88023016c03986c7008a003c00888f301aa26542bc8453002608ec07080b3063a0c6c18f802f120214dc335804d010e0f8407580a6816708ec2bc8279016616dc04340e180e61b1c022849281672d5c1f04087930e26244d485ea809b15e4026836106ca038404380b31a3e09dc2f582290c4a367a070c07911e22f2c66584d1022618fc15489890bd5035600780d50022173206ac07309f6004402d8553145e15cc30f85bd156e09f4026836506b605e2039c07309f600442de808d0d66269459840d18862140c455858d10e901ce06880110d8e011404c848b09f6003c02d88f30082035402589011b0601cc2818b3d10ca1f5c13f40d5801e010404c84fb0022016c06a40d189f602343598011132a034206ac569120200d40c740d18a7615fc572401180b600cc36380450416170c04e823b0021033632380f2813b08ec0254033802a23fa008c5c90d8e011447a800f013201a447989010a06004448488db121e243448583ab166a1b045608a5d078621944318867040208cc40587950e5a278409c8032802324044798503001e010427d88f90d821b9443287d70022122c1174073927223844998073116500d600088ff0b7a026427d804511e600442e1848b115621d4259800111fe003c479843111fa011402088d908aa00d421584bf00e723ec2b78898806b0004022858d11e9004600088ff001e010427d828d008a115403488f3086224c447886c30186219443182eb0fae28d43ca88f511fa12fc05c8a89093e12741b78ba31155002600d8011162a13c404e82df03ee1b642c181ed055a069c004401180361b1c022804b12623554007890101322cf4247804109f61b5c18b85f5163e090401a801105f201ca025c00f0095032e2e181e680e7170c0398c710615004643389e100821a2c11388651016240400888fb047200d42e18aeb00e623dc2c5846b02ae06bc60c4035806a219a039c07318d6160c0fb40c784fa31b45bd40c58a1a1a2a060c79719ca10f2058c79719ca07d2054c4170b51028e0b8814704da1cd4685409d89e20312049c11102e502460ad8085856a0aba040c02b0e5a177a030c30904f60b6c086896c809317c42f6839708122f82019c855031a0e94060403189162c8a014c029008900b600584430a7633c4012884709ca0b846764029891a0052013c03107d5005600088ee800b14442ae89c70fbe1e0423b818518ea312c24e838716e500060028491004e00040028455005200b42be801511e6021425482e8802b001403689010052009c0168579054a331400a821310a2276c0618a4c805b00a400a80808053172401480270ae215d42bb8ae511e100a622a80270ae2013c479800500da240400a85730426030c0168862804f0014036890108aa121c01485bd009e23cc013885710a228d44ed88f1173a289c5c9402788aa001401485bd009e23cc2438acf11e20ac422a8001000a121c01485bd009e23cc0368d551202144401387d719120982014c8f7000a121c00a806d12021adc01488f311fa23c43618511033d00a6019801500020014036890108aa00a410980488053013c2e1805b092200a413680d1025e09bc7338ad080530b8c0ee82e51b920ecc359815d150a00a46b7812a809311540008005009e170c0a98491002a1b1c319804910160a8c0ab826d03ba07bc1d6841d0599012622a8001000a013c2e18487092201b4480886506b20be46c786e68067001424388f1002a23f4002806d1202115401982f904f601e402488f300b62faa024c00500da24045ce802d0fc100ce01988f7000a01b448084550c0e018447981f100661154027800100920012030c1811725012624880488067001424885bd002a23f446c8455009e23cc016800108aa1724643800500da24043b4881510c623e436086470dce2aec17c88c304f205fc0cd8221043200cc5398635110500ce000845518f2055c0ba402d8002277c429816c802b171400a8005000212442e585c108aa121c0f982cf04fa08742544015800a121c014802d000a000424885cb08aa085c04884a8800322ac00088f3098e0014019801510ae1f5c43a8a8d1499005647984c713922af456788c30562049c46c400181520004002806d1202115436380610126016c24380148127000401988f311fa070c47b86070a990206002806d06910186000800500da240436385c304b100ce2488004804f131c218800500da240435b87ef10ae219406686c8800322ac002806d006617242e280810d6e009c4618001092221d2000c8f3098e10c4002806d12021adc049806111220a1c0008a1500f211743e987df173a23c2019c4870009000647984c7000a01b448080010d4e1b0c0738879059200ca000c8f3098e10c4002806d1202000404e887311ba144454680950fa50276263834f0521))) (q (q (ReplayFast.packedGroup 6 0x12fc21c88fb112223dc545855f015902662e18085005211b404a88f300d201b411680071186308404784bd12020aec29588ef10ca01e43eb8e6903610256042806d045a02fc48085c10d8602543db801a812b23f44808069000e230c47f80010b7a236c48486071971024e4ca801a810b123c042408b843e1aca042c5c308da01ee177828303bd01ce3f8806b16f501be13e820d05150046360801106a501b601488f480cf00a447a806191f223c405f88f300c213fc00388c311fa22ac43a800f0566049447f8dbd09862a82030c0bf11e613fc00388c300c223fc15c84c310ea36f40d640618d061b1405f88f3086e001c461889110ea134c06b804103f223ec1f388ab0aca049436284ff05662de405787a90f561eb451a881713c21ffc1fc839b1722062c03d405b89160892025c485017e00640148007091600cc17a8041009a17d405282ab1586012a026c029000e057a025c03911b2122c4558069017e23cc00388c304920acc14e8431097e01260e183028073006447e88d91122122c0128874805b12142e680c708f61642012c235000e230c19a87c705f20bf41588279120209b416782210de9006600788ff000206a200bc9ed11b100463238e0e801b003c019400b91b612fc4704009886e26d423940078022001c05f8443001624040048847004a265429d8a2f09c613642708ced005a363447f87c3038a04f45a2820707c60ab424782f9005e0ac416c80db13ea08445d683fa801300442428011000e110c359848d001200342ba85770ae205646f280bf1aaa006c47f848d013e240422185c50b3607fc6de846b11f612f45a388fc801b001c00d88ff013e002400884430d6602fc480800b001a15f42bd80d31b1a33cc00b82f906360c240178829097a02ec42889db05ba1ba436180e7172a03744574017996a0282006c009000e004422186b30016056400682f904f205442c1848f19950036003801b11fe02fc47b86b51aaa027c152801108861acc2ad8901188e041c40388510562162c2c480bb02ae0dac25e826d08d634ac09482be8013001c2e485cb00a1001e003831f001205ac250827b001a0284086801901c60e02006c007063e002413d80110942211c045897f0de90026003831f0022002400680170dea062458a8275081e024c16f8321005d005e008800d18320024003831f00da0c1c00b80f104f209ec08682af0432066c4ca80a0802f0c7c2138a1301ca04341408219033626540e84009800e0c7c00b8009058e07344bf8d3d04f500260088007002e002418f80c900da30640fb848f132a28bc06c8067090a11ac0748b970336068c1614017800e0c7c0368011001a07dc00b8485183200e47058bcb06ba34aa01cc2af040e028458b8256802f115c003400d800e0c7c13d8007063e31f40a78085167d002618f806d00221bd40c4809d04ea1214339852d084a2c845aa4007800e23fc0088009001a13ec2e188f3001e032c02089010132029c1af84d100f200440fe827c8013003400388ff0022121413a80090021003600388ff01360042003c00d002e012c2e28cf70072285467b83090022001c0fb85751c160452003c14f167e0abc69e82d5000d00e600880390ae607dc0e68048802f00340258011002e172c0378074802f00340308cf319ee05fc50a804b00b61b1c47989010022115407f8b450422130c0268073054a2bac020811f017623f40be809116ba1a94360885710b2214461d883110c6105420b85311292202c411878106960dcc345813514be1c4462082030276005a039c441108e25d2026ca1506120cac363890100220a346aa816f019e10dc423809510a21b341588b331c163492006c04b00b61b1c47989010022013400680ff048a2d14261848f02960494053816f0a961fec3fb8a3513b62e745138cce801b013402d804b0022003424280728123214c3ca809080e70a94479809f00e6218c429879511ea02462618b3b0d3e00ac24e4073813e35540878900801b0134025805b0d8e00444238091001a05842c08073034602cc30183d9090a14dc1cc80ab0552382c13d40ab863a0c6c05540b38d8e016c04880730346004400681610b021ac4423804b090a123c29b8399017211ac094806707c60ab418e802f0bd2179c05940b98022123c242884707b60f5405c8bcb01160f8c055ccf11ba101ce00880910d8e00340b085810d62211c02d8901009623cc0538d55013e02ac24780c308d612f427c80e501e236cc154807905f214ac3748073122d030e00888471bca02e62e58b7a81570044423804d06fd029e2428010801b01340488cf30022016c02588f30bea1874053885113b6121400888471202355404f86190dd207dc00682f90bc60aba048c04d002202ac048861b05b20f32055c011108e012c02d86b10b02096c06c848504de14dc1cc82d90156022c0988cf1075e02ce20f8410815709ec1508db28123004435980ab07e2349c048827a809b012c3638011016600e42b981610b8a0132059c05b009600442e285c911f2021e47d890111e6021c28186c1167a219c4f0889111b20bec47e40879272238449b8935113217e41808485122d01ce4328869146a1ffc5c8845e809716f402d88f312020044025807319e6021c0c88cf70b82065c60c8995008202cc49c8383100e26644ed88590186) (ReplayFast.packedGroup 6 0x236414c88f7002e0a140578121056606fc2ae86090c1610ec02a879b151e25e437e88150712377c4b24017886e1b14124887511b20a6447b8285024a02bc09082b30aba081420c8755151e1ffc1b487a9071209aa00ac901000e230c036887511b223c45f58ba0802700342e188f8801b123c0064011800622aa006c8d9000622ac0368011045a000c0068067001201b400388c3120235546008b9f01f5004600680090006001c461891b115e237444a891f0022019c480400d8b7a001c461800d120200a4004800311fa004c36182990045004e45788dd112a24644f58352801b123c16985bd132a01b400480030052001c0098047097a23c4116800c802700240208007118602fc4798003005223fc47e8d7500fd0036004804100da021447e40098b82003c0068009002600a4480800311fe121404f88ab000e230c01388d8802724042428b2280130034242848f0b96000c036806111b1000e001800f11fe006400a4003800601b400c804f11e613d400c80170006001c009800911fe000408140098006004c2e685850032013c4798069002e010400488fd00da00a400388c311f223bc47d83f30aca122c5b180b111e20f041168ac7070e006c48081c90aa6136c17c8b7b056201e43ce8bdf049e09443f08bab1a5d006e54980790199004e2e4806d002e002447e80190006013c479803315d601a40208007118623bc46c88fb07e610e4009848b03f223c41f3822d174e1fdc41787d31bde304c11e40138026002200cc48f001300242428019002e006c016805111e601b427a88ef00da006400b801b005a0144479800311b200ac282806915d6010400388c301da055c017843110ea23ec47b858b100e203c40e8715034a010a015c019003600b400b805100da23cc27a806d002e006c020802d0032000c02888ef11e62bac00388c3005600be21c88fc805710c443a88fb152a2e9c3fb400b890a002a00dc5cb0031002600c80170006001c461801b120235540128009001e23fc2e382a5053e32e446c4009802e000c00d8d55000e240400c802516fe219c4f08865102e01b402088d9005623cc01688f911fa23dc47882590872075c004402d8b920062015c5c900a10096014809e8037006400b806d005202fc47985cb11b2006c47f809f098617246ba80910ff22a5443a401b802e00642e58041000600a405f88f311b201b40e489cf0b920f9c2498d0d0bea23c447c800995d6067412a8007118608b421b86c5158e09041c3887511f623dc0928121001200ac4b18825104e1cb43ff80ef1062062c0624009886e002412782510e120bc43b18807105e162c1cd8166801310dc004875500fa20840214019802e006c47f8025005a1714152800300da02fc47984c30052006414f802f00e601bc0a4826d05621b4442887810e1e1fe4003827100e20bcc0ea8137013e230c22f854b012e152421b84ad1c3a0f2424e849f06962eba016c003002e006c0128019120200a46aa8007013e00c45bf4025803623fc00080170006001c0818485005a00a400d80250006001c47f8001002e040c043803d007500b600188f8804b02fc47988fd003623fc0368003002e010401288f100721eac4f08262804b006c47f846d0049006e00d8003001e17340ff808a8037003c0018029005a124a00bc017001a000c00b801b0052002c00fc2f50925002e02788f300da00a400388c31202007c28184bf0016242c43b82fd0d82049402f8a0b0dd1007e036804f11e62404281800711f21b0406f801f10d100be03480290002001c46188db0eda216c3ff806d10ee049404f854a802f08dc242801b0006001c00b802f006e171406c807300de05240f54037805e23fc05f88f3004b01b42618029013e000c47e887511b222440e785d5004900be47f806d017e23cc2618029013e001c2e485cb005d005e24280031202005c2e485cb04b1005e0018d551202001c461801b00da097c4798017006323fc0368901000e230c4358717112221d404188d8805f0a7c747885b003f1ffc0e7401b891e006c01980290916035c001800f0b9a001c03b801f0dea2c1c4bf401f82ee045c378802f080e030400e862519a9006e001806d0052001c46189010026123c01881cb00d223cc281801b091e23bc003806d00062404009848f0ae60fdc0e5800f07e600c4479850301be218c3ca88650fae01a425f8053093a0e746d480b0802701b44808003038e23cc2818029000e230c245848f1aaa01a4009800f003723fc02e80010035004e034806d120223f447888ef002623da00dccb711b5000e2de8003001e23f400f848b012a007c001809d003623cc04c80371201021604287fd039d026600f806d0dc2026204ec095003e0bb4479806d0436026608e88ee812b121400f408588720552021c5db0216176200fc04311e1000e02188f10b8616f42458003059600da001c5c10b7a0a7c47f800100061214187890f05da007a021c0850066003c2368085012a1014479806d045a00a400388c311fa010c36189010b8616f40478041013a2362021c8d908da16f42e180850052003c47e8095080a23cc036822d000e230c021805f0fee276c4f680a1011e2402021c46d0b7a170c00788fd010a025420288f300da00a400388c30232028404c808f0085028611680071186010404ec8ef0137)) (q (ReplayFast.packedGroup 5 0x23fc05b800f008a0b9c00588f9171a170c0f282228017000c00288ef000223fc173804511ea003c47e8009120202dc47984b3097e0fcc03486c10c8e1b94432886310ce21a43eb879513c21ffc22d86ad093a0b4401f82f7078a174c42683248013001447780010006011418a8a430dea103c004848b084a09ea004c003000a23bc00088ff062a011400f84930ace061a002c005090a23c2002c005091a23d2002c003045a14fc23680071186001400780b70f46123c5d4804111e621d402b84371156092400488f9030e1594563890107120e1c09f84d1109a218c05e80808013001c46188ab000602dc4798437001e23f42e185bd112223dc0178299050e19e42af8163100e20445d3878f097a147456e400591fe001400589010b861b0c004400b8006170447e822d000e230c05f88f3062a10dc26185bd15362f4447b88fb054a022426a4009800a123c47f85c108da001c4618ce900f622aa002c48f001622442368b6311f223fc001853f000e230c43a800d11ee0a7c004814300ea24042e78d8700e6097c132814911e635a4136843709860f0415880050069003623680030a7e171400683150042153a006c8ff0006171447e800b112211b45b188f90a7e001c46189010c8e33a453c88ab10ca218c43388170f2a27845b583f9030602a411881a1003a0dec00688f30886094c676825f140a0adc47d814102ee2a4c0bf80a300d500361168007118610dc26180b48017172c24788750b92002647f88fd08da2d8c47c822d0006001c46188f704b20a7c303855d120202fc4798315086e130c04884d50a622a6c656837d0fc221640328351049e2e441008132800700440368455002e013c47984bf001a000c004848b00b60054068890100962362004c00d0916004400088ff001a172422a8017009e00240018029000e004c0054017800622ac00680030022023400088ff002e024c47940178022003424585c300da12fc2188003044a001c46188d90492115403482b30091005600488fc8027013400f824a802306a4006c00d11de004c5b1801311f223c400088ff001a004c02788f300da12fc00488fd000e230c2028011049201a40018029045a236415987d5002a240402685f5002e035c47b855d0ada1cdc3fc8999040237bc658816516d9005e00388c3039223ec17c85650f39005625f8c010332018a009c00d11de003403480130b8624040018029000e230c6c780228027002447e806d0052001c46186e1017e23cc047846f0b8616f402088f111b208b404d400d800622ac00488fd091e001c4618013001a000c0368015017e23cc2e4802511e20924362843710ea) (ReplayFast.packedGroup 2 0xc00388c3000a01a4477800111fe011400780b711fa23cc1f98009120212cc00588ab001a23e4360864700462df42e48434801b001c461800b1156092400288ef0002011447a88ff0012240400180b711e601a42e1889100461b0c47885bd091623dc02c88748017000c00288ef0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1825502 : (runProg 6 (evenMask 217) (s1825502,get4 s1825502 0) p1825502).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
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
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h36 h60 h61 h64 h89 h91 h92 h100 h122 h123 h125 h128
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3915 u36 36) u100 100)
  have u66 := (R (R Z3916 u36 36) u100 100)
  have u3 := (R (R Z3955 u36 36) u100 100)
  have u67 := (R (R Z3956 u36 36) u100 100)
  have u8 := (R (R Z3991 u36 36) u100 100)
  have u72 := (R (R Z3992 u36 36) u100 100)
  have u124 := (R (R (R Z4110 u36 36) u60 60) u100 100)
  have u116 := (R (R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124) u128 128)
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have good : Claims4 f s1825502 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3763,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1116 7),(R u71 Z1993 71),Z2760⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z4026,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),Z2209,Z2858⟩,⟨⟨(R u7 Z703 7),(R (R Z4112 u36 36) u100 100),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1544,Z2384,Z3319⟩,⟨Z899,(R (R Z1743 u66 66) u100 100),(R u121 Z2532 121),Z3557⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3805,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1155 71),Z2045,Z2785⟩,⟨⟨(R u108 Z557 108),Z4044,(R u108 Z557 108),(R u108 Z557 108)⟩,Z1457,Z2304,(R u57 Z2918 57)⟩,⟨⟨Z752,Z4130,Z752,Z752⟩,Z1575,Z2411,Z3373⟩,⟨Z954,Z1860,Z2586,Z3610⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3837,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1200,(R u121 Z2093 121),Z2807⟩,⟨⟨(R Z627 u69 69),Z4077,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1490,Z2331,(R u57 Z3010 57)⟩,⟨⟨(R u1 Z806 1),Z4148,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R Z1636 u92 92) u128 128),Z2437,Z3422⟩,⟨Z1035,Z1905,(R u124 (R u116 Z2678 116) 124),Z3661⟩⟩,⟨⟨⟨Z437,Z3881,Z437,Z437⟩,Z1291,Z2142,Z2835⟩,⟨⟨(R u70 Z664 70),Z4094,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1517,Z2360,Z3211⟩,⟨Z858,(R u65 Z1681 65),(R u57 Z2496 57),Z3488⟩,⟨(R u6 Z1076 6),(R u70 Z1950 70),Z2729,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3776,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1124 7),(R u71 Z2000 71),Z2765⟩,⟨⟨(R u91 Z510 91),Z4031,(R u91 Z510 91),(R u91 Z510 91)⟩,Z1392,(R u108 Z2256 108),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u71 Z717 71),Z4116,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u91 Z1561 91),Z2388,Z3325⟩,⟨(R (R Z919 u3 3) u27 27),Z1763,(R Z2562 u52 52),Z3566⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3816,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1168,(R (R Z2062 u72 72) u100 100),Z2790⟩,⟨⟨Z580,Z4050,Z580,Z580⟩,(R (R Z1477 u89 89) u125 125),Z2311,(R u57 Z2926 57)⟩,⟨⟨(R Z761 u8 8),Z4134,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1584,Z2419,Z3380⟩,⟨(R Z977 u52 52),(R Z1875 u5 5),Z2607,Z3616⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3854,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u57 Z1223 57),(R u121 Z2102 121),Z2812⟩,⟨⟨(R u6 Z635 6),Z4081,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1494,Z2336,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨(R u65 Z821 65),Z4153,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u1 Z1644 1),(R (R Z2456 u44 44) u64 64),Z3437⟩,⟨Z1043,(R u6 Z1918 6),(R u124 (R u116 Z2688 116) 124),Z3670⟩⟩,⟨⟨⟨Z450,Z3885,Z450,Z450⟩,Z1295,Z2161,Z2843⟩,⟨⟨(R u70 Z673 70),Z4098,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1522,Z2365,(R (R Z3234 u61 61) u64 64)⟩,⟨Z872,Z1687,(R u57 Z2503 57),Z3509⟩,⟨(R u70 Z1089 70),(R u7 Z1962 7),Z2745,Z3724⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z3783,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,(R u71 Z1139 71),Z2005,Z2770⟩,⟨⟨(R Z522 u67 67),(R (R Z4036 u36 36) u100 100),(R Z522 u67 67),(R Z522 u67 67)⟩,Z1431,(R u124 (R u108 Z2268 108) 124),(R u116 Z2892 116)⟩,⟨⟨(R u71 Z727 71),Z4121,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u91 Z1565 91),Z2394,Z3333⟩,⟨(R u91 Z933 91),Z1784,(R Z2567 u52 52),Z3581⟩⟩,⟨⟨⟨Z368,Z3827,Z368,Z368⟩,Z1176,(R u57 Z2070 57),Z2797⟩,⟨⟨(R Z601 u5 5),Z4054,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1481,Z2320,(R u121 Z2942 121)⟩,⟨⟨(R Z786 u72 72),Z4139,(R Z786 u72 72),(R Z786 u72 72)⟩,(R Z1610 u64 64),Z2424,Z3386⟩,⟨Z1004,Z1883,(R Z2618 u52 52),Z3620⟩⟩,⟨⟨⟨(R Z417 u89 89),Z3873,(R Z417 u89 89),(R Z417 u89 89)⟩,(R u57 Z1235 57),(R u121 Z2109 121),Z2817⟩,⟨⟨(R u6 Z644 6),Z4085,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1508,Z2343,(R Z3183 u61 61)⟩,⟨⟨(R u65 Z834 65),Z4158,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u1 Z1653 1),(R (R Z2461 u44 44) u64 64),Z3446⟩,⟨(R Z1053 u69 69),(R u6 Z1925 6),Z2707,Z3696⟩⟩,⟨⟨⟨Z466,Z4018,Z466,Z466⟩,(R (R (R Z1319 u89 89) u92 92) u122 122),(R Z2192 u44 44),Z2847⟩,⟨⟨(R u70 Z679 70),(R (R Z4103 u36 36) u100 100),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1528,Z2374,Z3257⟩,⟨Z880,Z1710,(R u121 Z2516 121),Z3519⟩,⟨(R u70 Z1097 70),(R u7 Z1971 7),(R Z2751 u125 125),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3789,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1148 71),(R (R Z2033 u8 8) u36 36),Z2781⟩,⟨⟨Z533,Z4040,Z533,Z533⟩,(R Z1450 u61 61),Z2285,(R Z2909 u128 128)⟩,⟨⟨Z739,Z4125,Z739,Z739⟩,Z1570,Z2399,Z3341⟩,⟨(R u91 Z942 91),(R (R Z1796 u67 67) u100 100),Z2577,Z3595⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3831,(R u1 Z377 1),(R u1 Z377 1)⟩,(R Z1187 u8 8),(R u57 Z2078 57),Z2803⟩,⟨⟨Z616,Z4058,Z616,Z616⟩,Z1485,(R Z2327 u125 125),(R u57 Z2953 57)⟩,⟨⟨(R u1 Z795 1),Z4143,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1615,Z2430,Z3412⟩,⟨(R Z1025 u5 5),Z1892,(R u116 Z2630 116),Z3641⟩⟩,⟨⟨⟨Z428,Z3877,Z428,Z428⟩,Z1275,Z2135,Z2821⟩,⟨⟨(R u6 Z651 6),(R (R Z4090 u36 36) u100 100),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1512,Z2356,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z847,Z4164,Z847,Z847⟩,(R u65 Z1673 65),(R Z2485 u128 128),Z3469⟩,⟨(R u6 Z1063 6),(R u70 Z1944 70),(R Z2721 u61 61),Z3712⟩⟩,⟨⟨⟨Z474,Z4022,Z474,Z474⟩,(R (R (R u91 (R Z1370 u89 89) 91) u92 92) u123 123),(R u108 Z2197 108),Z2854⟩,⟨⟨(R u7 Z695 7),(R (R Z4107 u36 36) u100 100),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1534,Z2379,(R (R Z3262 u123 123) u128 128)⟩,⟨(R Z892 u66 66),Z1727,(R u121 Z2525 121),Z3530⟩,⟨(R u70 Z1103 70),(R u7 Z1977 7),Z2755,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3764,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1118 7),(R u71 Z1994 71),Z2761⟩,⟨⟨(R (R Z500 u3 3) u27 27),Z4027,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,Z1386,(R Z2222 u123 123),Z2859⟩,⟨⟨(R u7 Z706 7),Z4113,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1549,Z2385,Z3320⟩,⟨Z902,(R Z1744 u66 66),Z2537,Z3559⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3806,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1156 71),Z2051,Z2786⟩,⟨⟨(R u108 Z560 108),Z4046,(R u108 Z560 108),(R u108 Z560 108)⟩,Z1462,Z2306,(R u57 Z2920 57)⟩,⟨⟨Z755,Z4131,Z755,Z755⟩,Z1576,Z2412,Z3375⟩,⟨Z972,Z1866,(R Z2592 u122 122),Z3613⟩⟩,⟨⟨⟨Z391,Z3839,Z391,Z391⟩,Z1204,(R u121 Z2096 121),Z2808⟩,⟨⟨(R Z628 u69 69),(R (R Z4078 u36 36) u100 100),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1491,Z2332,(R u57 Z3011 57)⟩,⟨⟨(R u1 Z809 1),Z4149,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1637 u128 128),Z2439,Z3424⟩,⟨Z1037,(R u6 Z1909 6),(R u124 (R u116 Z2682 116) 124),Z3663⟩⟩,⟨⟨⟨Z440,Z3882,Z440,Z440⟩,Z1292,(R u108 Z2147 108),Z2836⟩,⟨⟨(R u70 Z667 70),Z4095,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1518,Z2361,Z3231⟩,⟨Z860,(R u65 Z1682 65),(R u57 Z2497 57),Z3495⟩,⟨(R u6 Z1077 6),(R u70 Z1951 70),Z2733,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3778,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1126 7),(R u71 Z2002 71),Z2766⟩,⟨⟨(R u91 Z512 91),Z4032,(R u91 Z512 91),(R u91 Z512 91)⟩,(R (R Z1400 u27 27) u60 60),(R u124 (R u108 Z2259 108) 124),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u71 Z720 71),Z4117,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1562,Z2389,Z3327⟩,⟨(R (R Z924 u3 3) u27 27),(R (R Z1768 u3 3) u36 36),(R Z2563 u52 52),Z3568⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3817,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1170,(R (R Z2063 u72 72) u100 100),Z2793⟩,⟨⟨Z590,(R (R Z4051 u36 36) u100 100),Z590,Z590⟩,(R Z1478 u125 125),Z2313,(R u57 Z2927 57)⟩,⟨⟨Z775,Z4135,Z775,Z775⟩,Z1587,Z2420,Z3382⟩,⟨(R u116 Z981 116),Z1879,(R Z2615 u52 52),Z3617⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3861,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1225 57),(R u121 Z2104 121),Z2813⟩,⟨⟨(R u6 Z638 6),Z4082,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1499,Z2340,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R u65 Z824 65),Z4154,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u1 Z1647 1),(R (R Z2458 u44 44) u64 64),Z3441⟩,⟨Z1045,(R u6 Z1920 6),(R u124 (R u116 Z2691 116) 124),Z3684⟩⟩,⟨⟨⟨Z457,Z3886,Z457,Z457⟩,Z1312,(R Z2168 u122 122),Z2844⟩,⟨⟨(R u70 Z674 70),Z4100,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1523,Z2369,(R (R Z3235 u61 61) u64 64)⟩,⟨Z873,Z1693,(R u57 Z2505 57),Z3510⟩,⟨(R u70 Z1091 70),(R u7 Z1965 7),(R Z2747 u125 125),Z3733⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z3784,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,(R u71 Z1142 71),Z2011,Z2771⟩,⟨⟨Z527,Z4037,Z527,Z527⟩,Z1433,(R u108 (R Z2271 u100 100) 108),(R u116 Z2897 116)⟩,⟨⟨(R u71 Z729 71),Z4122,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u91 Z1566 91),Z2395,Z3335⟩,⟨(R u91 Z935 91),Z1789,(R u116 Z2568 116),Z3589⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3828,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1178,(R u57 Z2072 57),Z2800⟩,⟨⟨(R Z602 u5 5),Z4055,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1482,(R Z2323 u125 125),(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R Z787 u72 72),Z4140,(R Z787 u72 72),(R Z787 u72 72)⟩,(R Z1611 u64 64),Z2425,Z3388⟩,⟨Z1013,Z1886,(R u116 Z2621 116),Z3632⟩⟩,⟨⟨⟨Z421,Z3874,Z421,Z421⟩,(R Z1237 u27 27),Z2112,Z2818⟩,⟨⟨(R u6 Z647 6),Z4086,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1509,Z2345,(R Z3184 u64 64)⟩,⟨⟨(R u65 Z837 65),Z4160,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u1 Z1655 1),(R u108 Z2466 108),Z3456⟩,⟨(R Z1054 u69 69),(R u70 Z1938 70),Z2710,Z3707⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4019,(R Z468 u66 66),(R Z468 u66 66)⟩,(R (R Z1320 u89 89) u122 122),(R Z2193 u44 44),Z2849⟩,⟨⟨(R u7 Z688 7),(R (R Z4104 u36 36) u100 100),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1531,Z2376,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨Z882,(R (R Z1715 u2 2) u36 36),(R u121 Z2519 121),Z3521⟩,⟨(R u70 Z1099 70),(R u7 Z1973 7),(R Z2752 u125 125),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3791,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1150 71),(R (R Z2034 u8 8) u36 36),Z2782⟩,⟨⟨Z538,Z4041,Z538,Z538⟩,(R Z1451 u61 61),Z2291,(R u57 Z2914 57)⟩,⟨⟨Z745,Z4126,Z745,Z745⟩,(R u91 Z1571 91),Z2401,Z3353⟩,⟨(R Z947 u67 67),(R (R Z1797 u67 67) u100 100),(R u116 Z2579 116),Z3596⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3832,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1193,(R u57 Z2080 57),Z2804⟩,⟨⟨Z618,Z4059,Z618,Z618⟩,Z1486,(R Z2328 u125 125),(R u57 Z2954 57)⟩,⟨⟨(R u1 Z798 1),Z4145,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1616,Z2431,Z3413⟩,⟨(R Z1027 u5 5),Z1895,(R Z2646 u123 123),Z3642⟩⟩,⟨⟨⟨Z431,Z3878,Z431,Z431⟩,Z1277,(R Z2138 u44 44),Z2823⟩,⟨⟨(R u6 Z653 6),Z4091,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1513,Z2357,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z849,Z4167,Z849,Z849⟩,(R u65 Z1675 65),Z2488,Z3470⟩,⟨(R u6 Z1067 6),(R u70 Z1946 70),(R Z2722 u61 61),Z3713⟩⟩,⟨⟨⟨Z478,Z4023,Z478,Z478⟩,(R (R (R u91 (R Z1371 u89 89) 91) u92 92) u123 123),(R u108 Z2200 108),Z2855⟩,⟨⟨(R u7 Z697 7),(R (R Z4108 u36 36) u100 100),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1537,Z2381,(R (R Z3263 u123 123) u125 125)⟩,⟨(R Z894 u66 66),Z1736,(R u121 Z2528 121),Z3531⟩,⟨Z1105,(R u7 Z1978 7),Z2757,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3767,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u7 Z1120 7),(R u71 Z1997 71),Z2762⟩,⟨⟨(R u91 Z503 91),Z4028,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1387,(R u124 (R u108 Z2252 108) 124),Z2862⟩,⟨⟨Z709,Z4114,Z709,Z709⟩,Z1550,Z2386,Z3321⟩,⟨Z905,(R (R Z1745 u66 66) u100 100),Z2541,Z3563⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3808,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1158,(R (R Z2059 u72 72) u100 100),Z2787⟩,⟨⟨(R u108 Z566 108),Z4047,(R u108 Z566 108),(R u108 Z566 108)⟩,Z1468,Z2307,(R u57 Z2921 57)⟩,⟨⟨Z758,Z4132,Z758,Z758⟩,(R u91 Z1578 91),Z2416,Z3376⟩,⟨(R Z973 u52 52),Z1869,Z2594,Z3614⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3840,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1210 u72 72),(R u121 Z2098 121),Z2810⟩,⟨⟨(R Z631 u69 69),Z4079,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1492,Z2333,(R u57 Z3013 57)⟩,⟨⟨(R u1 Z811 1),Z4151,(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R Z1638 u92 92) u128 128),Z2444,Z3427⟩,⟨Z1039,(R u6 Z1912 6),(R u124 (R u116 Z2684 116) 124),Z3665⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3883,(R Z442 u2 2),(R Z442 u2 2)⟩,Z1293,Z2150,Z2840⟩,⟨⟨(R u70 Z668 70),Z4096,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1519,Z2362,(R (R Z3232 u61 61) u64 64)⟩,⟨Z863,(R u65 Z1684 65),(R u57 Z2499 57),Z3500⟩,⟨Z1079,Z1952,Z2736,Z3721⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3780,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u7 Z1127 7),(R u71 Z2003 71),Z2767⟩,⟨⟨(R u91 Z516 91),Z4034,(R u91 Z516 91),(R u91 Z516 91)⟩,Z1428,(R u124 (R u108 Z2261 108) 124),(R u116 Z2886 116)⟩,⟨⟨(R u71 Z723 71),Z4118,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1563,Z2390,Z3328⟩,⟨(R u91 Z926 91),(R (R Z1769 u3 3) u36 36),(R Z2564 u52 52),Z3569⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3823,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1172,Z2064,Z2794⟩,⟨⟨Z596,Z4052,Z596,Z596⟩,(R (R Z1479 u89 89) u125 125),Z2315,(R u57 Z2928 57)⟩,⟨⟨Z777,Z4136,Z777,Z777⟩,Z1590,Z2421,Z3384⟩,⟨(R u116 Z990 116),Z1880,(R Z2616 u52 52),Z3618⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3866,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u57 Z1226 57),(R u121 Z2106 121),Z2814⟩,⟨⟨(R u6 Z641 6),Z4083,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1500,Z2341,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R u65 Z828 65),Z4156,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u1 Z1649 1),(R Z2459 u64 64),Z3443⟩,⟨Z1048,(R u6 Z1923 6),(R u116 (R Z2696 u100 100) 116),Z3689⟩⟩,⟨⟨⟨Z459,Z4015,Z459,Z459⟩,(R (R (R Z1317 u89 89) u92 92) u122 122),Z2170,Z2845⟩,⟨⟨(R u70 Z676 70),Z4101,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1525,Z2371,(R Z3236 u64 64)⟩,⟨Z876,Z1698,(R u57 Z2506 57),Z3512⟩,⟨(R u70 Z1093 70),(R u7 Z1967 7),(R Z2748 u125 125),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3786,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1144 71),Z2019,Z2776⟩,⟨⟨Z528,Z4038,Z528,Z528⟩,Z1439,Z2276,(R u116 Z2898 116)⟩,⟨⟨(R u71 Z730 71),Z4123,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u91 Z1567 91),Z2396,Z3337⟩,⟨Z937,(R (R Z1794 u67 67) u100 100),(R u116 Z2570 116),Z3591⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3829,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1181,(R u57 Z2074 57),Z2801⟩,⟨⟨Z610,Z4056,Z610,Z610⟩,Z1483,(R Z2325 u125 125),(R u57 Z2951 57)⟩,⟨⟨(R Z791 u72 72),Z4141,(R Z791 u72 72),(R Z791 u72 72)⟩,(R Z1612 u64 64),Z2427,Z3390⟩,⟨Z1019,Z1889,(R u116 Z2624 116),Z3633⟩⟩,⟨⟨⟨Z424,Z3875,Z424,Z424⟩,Z1269,Z2117,Z2819⟩,⟨⟨(R u6 Z648 6),Z4088,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1510,Z2346,Z3204⟩,⟨⟨(R Z840 u89 89),Z4161,(R Z840 u89 89),(R Z840 u89 89)⟩,(R u1 Z1656 1),(R u108 Z2468 108),Z3462⟩,⟨Z1057,(R u70 Z1940 70),Z2712,Z3708⟩⟩,⟨⟨⟨(R Z469 u66 66),(R (R Z4020 u36 36) u100 100),(R Z469 u66 66),(R Z469 u66 66)⟩,(R (R Z1321 u92 92) u122 122),(R Z2194 u44 44),Z2850⟩,⟨⟨(R u7 Z691 7),(R (R Z4105 u36 36) u100 100),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1532,Z2377,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨Z886,(R (R Z1716 u2 2) u36 36),(R u121 Z2522 121),Z3522⟩,⟨(R u70 Z1100 70),(R u7 Z1974 7),Z2753,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z3801,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1152 71),Z2039,Z2783⟩,⟨⟨(R Z550 u44 44),Z4042,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1453 u61 61),(R Z2297 u61 61),(R u57 Z2916 57)⟩,⟨⟨Z746,Z4127,Z746,Z746⟩,(R u91 Z1572 91),Z2404,Z3359⟩,⟨Z951,Z1852,(R u116 Z2580 116),Z3602⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3833,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1194,(R u57 Z2081 57),Z2805⟩,⟨⟨Z622,Z4061,Z622,Z622⟩,Z1487,Z2329,(R u57 Z2955 57)⟩,⟨⟨(R u1 Z802 1),Z4146,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1634 u92 92),Z2433,Z3415⟩,⟨Z1032,(R Z1900 u69 69),(R u124 (R u116 Z2675 116) 124),Z3645⟩⟩,⟨⟨⟨Z433,Z3879,Z433,Z433⟩,Z1283,(R Z2140 u44 44),Z2824⟩,⟨⟨Z656,Z4092,Z656,Z656⟩,Z1514,Z2358,(R (R Z3209 u122 122) u125 125)⟩,⟨Z854,(R u65 Z1676 65),(R u57 Z2490 57),Z3472⟩,⟨(R u6 Z1073 6),(R u70 Z1947 70),Z2723,Z3715⟩⟩,⟨⟨⟨Z481,Z4024,Z481,Z481⟩,(R (R (R u91 (R Z1372 u89 89) 91) u92 92) u123 123),(R u108 Z2203 108),Z2856⟩,⟨⟨(R u7 Z700 7),(R (R Z4109 u36 36) u100 100),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1538,Z2382,Z3317⟩,⟨(R Z897 u66 66),(R (R Z1741 u66 66) u100 100),(R u121 Z2529 121),Z3546⟩,⟨Z1110,Z1979,Z2758,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3775,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1122 7),(R u71 Z1999 71),Z2764⟩,⟨⟨(R u91 Z506 91),Z4030,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1389,(R u124 (R u108 Z2255 108) 124),Z2863⟩,⟨⟨(R u71 Z714 71),Z4115,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1555 u27 27),Z2387,Z3323⟩,⟨Z911,Z1760,Z2547,Z3564⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3809,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1163,(R (R Z2060 u72 72) u100 100),Z2788⟩,⟨⟨(R Z574 u92 92),Z4049,(R Z574 u92 92),(R Z574 u92 92)⟩,(R (R Z1476 u89 89) u125 125),Z2309,(R u57 Z2922 57)⟩,⟨⟨(R Z760 u8 8),Z4133,(R Z760 u8 8),(R Z760 u8 8)⟩,(R u91 Z1579 91),Z2418,Z3378⟩,⟨(R Z976 u52 52),(R Z1874 u5 5),Z2606,Z3615⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3841,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1212 u72 72),(R u121 Z2100 121),Z2811⟩,⟨⟨Z633,Z4080,Z633,Z633⟩,Z1493,Z2335,Z3158⟩,⟨⟨Z814,Z4152,Z814,Z814⟩,(R (R Z1639 u92 92) u128 128),Z2450,Z3434⟩,⟨Z1041,(R u6 Z1915 6),(R u116 Z2686 116),Z3666⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3884,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1294,(R u108 Z2158 108),Z2841⟩,⟨⟨(R u70 Z670 70),Z4097,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1520,Z2363,(R (R Z3233 u61 61) u64 64)⟩,⟨(R Z866 u2 2),(R u65 Z1685 65),(R u57 Z2502 57),Z3505⟩,⟨(R u70 Z1086 70),Z1958,Z2739,Z3722⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z3782,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,(R u7 Z1130 7),(R u71 Z2004 71),Z2768⟩,⟨⟨(R u91 Z519 91),Z4035,(R u91 Z519 91),(R u91 Z519 91)⟩,Z1430,(R u124 (R u108 Z2265 108) 124),(R u116 Z2891 116)⟩,⟨⟨(R u71 Z726 71),Z4119,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1564,Z2392,Z3331⟩,⟨(R u91 Z929 91),Z1783,(R Z2565 u52 52),Z3570⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3826,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1174,(R u57 Z2067 57),Z2796⟩,⟨⟨Z599,Z4053,Z599,Z599⟩,(R (R Z1480 u89 89) u125 125),Z2317,(R (R u57 Z2929 57) u61 61)⟩,⟨⟨Z781,Z4138,Z781,Z781⟩,(R Z1609 u64 64),Z2422,Z3385⟩,⟨(R Z998 u92 92),Z1881,(R Z2617 u52 52),Z3619⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3868,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u57 Z1234 57),(R u121 Z2107 121),Z2815⟩,⟨⟨(R u6 Z642 6),Z4084,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1502,Z2342,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u65 Z830 65),Z4157,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u1 Z1650 1),(R (R Z2460 u44 44) u64 64),Z3445⟩,⟨(R Z1051 u69 69),(R u6 Z1924 6),Z2700,Z3690⟩⟩,⟨⟨⟨Z463,Z4016,Z463,Z463⟩,(R (R (R Z1318 u89 89) u92 92) u122 122),(R Z2191 u44 44),Z2846⟩,⟨⟨(R u70 Z677 70),(R (R Z4102 u36 36) u100 100),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1526,Z2372,(R Z3237 u61 61)⟩,⟨Z878,Z1701,Z2511,Z3517⟩,⟨(R u70 Z1095 70),(R u7 Z1968 7),(R Z2750 u125 125),Z3737⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3787,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1146 71),Z2025,Z2780⟩,⟨⟨Z532,Z4039,Z532,Z532⟩,Z1440,Z2278,(R u116 Z2904 116)⟩,⟨⟨(R u71 Z732 71),Z4124,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1569,Z2398,Z3339⟩,⟨(R u91 Z939 91),(R (R Z1795 u67 67) u100 100),(R u116 Z2571 116),Z3593⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3830,(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1184 u8 8),(R u57 Z2076 57),Z2802⟩,⟨⟨Z612,Z4057,Z612,Z612⟩,Z1484,(R Z2326 u125 125),(R u57 Z2952 57)⟩,⟨⟨Z792,Z4142,Z792,Z792⟩,(R Z1613 u64 64),Z2429,Z3408⟩,⟨Z1022,Z1890,(R u116 Z2627 116),Z3635⟩⟩,⟨⟨⟨Z425,Z3876,Z425,Z425⟩,Z1274,Z2124,Z2820⟩,⟨⟨(R u6 Z650 6),Z4089,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1511,Z2348,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z845,Z4163,Z845,Z845⟩,(R u1 Z1659 1),(R u108 Z2474 108),Z3467⟩,⟨(R u6 Z1060 6),(R u70 Z1941 70),Z2713,Z3710⟩⟩,⟨⟨⟨(R Z473 u66 66),Z4021,(R Z473 u66 66),(R Z473 u66 66)⟩,(R u91 Z1365 91),(R Z2195 u44 44),Z2853⟩,⟨⟨(R u7 Z694 7),(R (R Z4106 u36 36) u100 100),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1533,Z2378,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨Z889,Z1725,(R u121 Z2523 121),Z3524⟩,⟨(R u70 Z1102 70),(R u7 Z1976 7),Z2754,Z3758⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3803,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1153 71),Z2040,Z2784⟩,⟨⟨(R Z552 u44 44),Z4043,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1454 u61 61),(R Z2299 u61 61),(R u57 Z2917 57)⟩,⟨⟨Z749,Z4128,Z749,Z749⟩,(R u91 Z1573 91),Z2410,Z3372⟩,⟨Z952,Z1858,(R u116 Z2583 116),Z3606⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3835,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1198,(R u57 Z2083 57),Z2806⟩,⟨⟨Z625,Z4062,Z625,Z625⟩,Z1488,Z2330,(R u57 Z2956 57)⟩,⟨⟨(R u1 Z804 1),Z4147,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1635 u92 92) u128 128),Z2435,Z3417⟩,⟨Z1034,(R Z1901 u69 69),(R u116 Z2677 116),Z3651⟩⟩,⟨⟨⟨Z434,Z3880,Z434,Z434⟩,Z1290,(R Z2141 u44 44),Z2834⟩,⟨⟨(R u70 Z661 70),Z4093,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1516,Z2359,(R (R Z3210 u122 122) u128 128)⟩,⟨Z856,(R u65 Z1679 65),(R u57 Z2493 57),Z3483⟩,⟨(R u6 Z1074 6),(R u70 Z1949 70),(R Z2726 u61 61),Z3716⟩⟩,⟨⟨⟨Z487,Z4025,Z487,Z487⟩,(R (R (R u91 Z1373 91) u92 92) u123 123),(R u108 Z2205 108),Z2857⟩,⟨⟨(R u7 Z701 7),(R (R Z4111 u36 36) u100 100),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1543,Z2383,Z3318⟩,⟨Z898,(R (R Z1742 u66 66) u100 100),(R u121 Z2531 121),Z3550⟩,⟨(R u7 Z1113 7),(R u71 Z1988 71),Z2759,Z3762⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1825502 ok1825502)
