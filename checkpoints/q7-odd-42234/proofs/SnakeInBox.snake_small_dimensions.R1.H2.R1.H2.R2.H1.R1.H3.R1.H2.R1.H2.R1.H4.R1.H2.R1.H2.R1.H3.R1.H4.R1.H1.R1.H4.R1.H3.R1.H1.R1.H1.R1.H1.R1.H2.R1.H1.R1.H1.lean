import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2398580 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 141303419314353) (lf 286739) (lf 286739)) (node (lf 101716168335525) (lf 3375481) (lf 101716168335525) (lf 101716168335525)) (lf 15235342531) (lf 122610245099727)) (node (node (lf 1237015) (lf 69826438225983) (lf 1237015) (lf 1237015)) (node (lf 8781505959783715651750) (lf 139650057355316) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14966989007) (lf 8634112179769926238370)) (node (node (lf 2214830101) (lf 3195157) (lf 2214830101) (lf 2214830101)) (node (lf 105015642742935) (lf 126459138850916) (lf 105015642742935) (lf 105015642742935)) (lf 9003002018649834291348) (lf 66527500754985)) (node (node (lf 11476967587) (lf 3260747) (lf 11476967587) (lf 11476967587)) (lf 1482909) (lf 121510733439179) (lf 131957302001836))) (node (node (node (lf 1409180) (lf 2056419) (lf 1409180) (lf 1409180)) (node (lf 1400875) (lf 3359103) (lf 1400875) (lf 1400875)) (lf 56630687883331) (lf 53332689952801)) (node (node (lf 118209782145171) (lf 1153061708313116862) (lf 118209782145171) (lf 118209782145171)) (node (lf 132503030833321) (lf 119859653066816) (lf 132503030833321) (lf 132503030833321)) (lf 16107839694) (lf 130307497681093)) (node (node (lf 4228128799) (lf 3359011) (lf 4228128799) (lf 4228128799)) (lf 66524279136281) (lf 122609976631495) (lf 1080992019110461608)) (node (node (lf 55528894308389) (lf 3178841) (lf 55528894308389) (lf 55528894308389)) (lf 12953575583) (lf 53332555816989) (lf 69826438291535))) (node (node (node (lf 3422773267) (lf 206716307046456) (lf 3422773267) (lf 3422773267)) (node (lf 7315267629) (lf 125354526933016) (lf 7315267629) (lf 7315267629)) (lf 58829979639883) (lf 141302345490593)) (node (node (lf 88520954929289) (lf 3162371) (lf 88520954929289) (lf 88520954929289)) (node (lf 12148170899) (lf 2031736) (lf 12148170899) (lf 12148170899)) (lf 14295916739) (lf 1892455)) (node (node (lf 8191210140627843104918) (lf 3211569) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115288719513) (lf 66526963769429) (lf 131407411962059)) (node (node (lf 1026919682631073957) (lf 3514795) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 35738356228129) (lf 123160135155924) (lf 131407411994799))) (node (node (node (lf 46732801187861) (lf 1153058410180837560) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449485359) (lf 128654135607336) (lf 7449485359) (lf 7449485359)) (lf 6241755205) (lf 6778806339)) (node (node (lf 1270031589472165906) (lf 3326217) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 12416622741) (lf 131955757547606) (lf 12416622741) (lf 12416622741)) (lf 12544200348022960848916) (lf 131407277777095)) (node (node (lf 123708011454621) (lf 3350935) (lf 123708011454621) (lf 123708011454621)) (lf 9150449853405299277976) (lf 1008925627905638552) (lf 7315742765)) (node (node (lf 127005875314855) (lf 3285391) (lf 127005875314855) (lf 127005875314855)) (lf 106115288670369) (lf 52232909938719) (lf 62129856716849)))) (node (node (node (node (lf 1597587) (lf 8892402629997261095088) (lf 1597587) (lf 1597587)) (node (lf 128105521160359) (lf 3473785) (lf 128105521160359) (lf 128105521160359)) (lf 1613893) (lf 140202699612319)) (node (node (lf 47832447000599) (lf 1720444884026638398) (lf 47832447000599) (lf 47832447000599)) (node (lf 62126769446959) (lf 117659958689846) (lf 62126769446959) (lf 62126769446959)) (lf 16040714443) (lf 59930162520101)) (node (node (lf 10537361557) (lf 3227927) (lf 10537361557) (lf 10537361557)) (node (lf 855785096552431766) (lf 139653278580836) (lf 855785096552431766) (lf 855785096552431766)) (lf 48934106488855) (lf 66528037642281)) (node (node (lf 12013854883) (lf 3342673) (lf 12013854883) (lf 12013854883)) (lf 1564735) (lf 122610245066907) (lf 62129856929871))) (node (node (node (lf 148439304618014) (lf 1859763) (lf 148439304618014) (lf 148439304618014)) (node (lf 129204361732267) (lf 3473791) (lf 129204361732267) (lf 129204361732267)) (lf 118211393151171) (lf 12986944728738600517664)) (node (node (lf 963870386017198226) (lf 141304358969537) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1080961229026328744) (lf 128655746220096) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 5839167571) (lf 130307766132901)) (node (node (lf 6375596055) (lf 3326245) (lf 6375596055) (lf 6375596055)) (lf 31339638497305) (lf 999917878962176198) (lf 1925227)) (node (node (lf 95119098552483) (lf 3490139) (lf 95119098552483) (lf 95119098552483)) (lf 140200686117047) (lf 53332555767885) (lf 110621361574202983892762670))) (node (node (node (lf 14161191059) (lf 141303956283625) (lf 14161191059) (lf 14161191059)) (node (lf 1417387) (lf 136349643374616) (lf 1417387) (lf 1417387)) (lf 120410416439491) (lf 141302345474257)) (node (node (lf 101715631349909) (lf 3227907) (lf 101715631349909) (lf 101715631349909)) (node (lf 1466531) (lf 123159530176596) (lf 1466531) (lf 1466531)) (lf 14430134419) (lf 61029942616103)) (node (node (lf 53330676293663) (lf 3391797) (lf 53330676293663) (lf 53330676293663)) (lf 136901614297241) (lf 12691792317210438565912) (lf 9224444023324234498250)) (node (node (lf 56628540153895) (lf 3424613) (lf 56628540153895) (lf 56628540153895)) (lf 11806208975238511067168) (lf 1826911) (lf 140203773452463))) (node (node (node (lf 99516071190675) (lf 17114816731) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468967) (lf 100067638165556) (lf 7449468967) (lf 7449468967)) (lf 5436465227) (lf 6913024035)) (node (node (lf 120407194837147) (lf 3260685) (lf 120407194837147) (lf 120407194837147)) (node (lf 1499191) (lf 125358956118106) (lf 1499191) (lf 1499191)) (lf 134705007239381) (lf 131407143297191)) (node (node (lf 1008911880453079196) (lf 3522881) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 1466539) (lf 1794139) (lf 7584194637)) (node (node (lf 127005875364007) (lf 3408241) (lf 127005875364007) (lf 127005875364007)) (lf 5033730115) (lf 69825364418591) (lf 13577312604388730732592)))) (node (node (node (node (lf 17717067785) (lf 811091) (lf 17717067785) (lf 17717067785)) (node (lf 128105521160357) (lf 3219847) (lf 128105521160357) (lf 128105521160357)) (lf 1459212463857246274) (lf 9371954918371161129118)) (node (node (lf 10256777031044749778962) (lf 141304358887647) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 11216124826914795126824) (lf 126456051843126) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 8781650092566125297862) (lf 59930162274341)) (node (node (lf 1319069) (lf 3490073) (lf 1319069) (lf 1319069)) (node (lf 31339772813353) (lf 139653412798566) (lf 31339772813353) (lf 31339772813353)) (lf 12617969311018801217558) (lf 136905372803303)) (node (node (lf 8338730055520019054755) (lf 3424597) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 69823350956079) (lf 8191345281055680184474) (lf 62129856897071))) (node (node (node (lf 13825851550) (lf 16712114389) (lf 13825851550) (lf 13825851550)) (node (lf 11745452195) (lf 98966247473176) (lf 11745452195) (lf 11745452195)) (lf 117661570228418) (lf 123710025212121)) (node (node (lf 18143619768341) (lf 141303956250849) (lf 18143619768341) (lf 18143619768341)) (node (lf 3691421747) (lf 1736788) (lf 3691421747) (lf 3691421747)) (lf 6107619411) (lf 134706081079493)) (node (node (lf 12819112095) (lf 3309863) (lf 12819112095) (lf 12819112095)) (lf 66524816023593) (lf 999917328870719638) (lf 13355938164705535475754)) (node (node (lf 125906229436579) (lf 3162463) (lf 125906229436579) (lf 125906229436579)) (lf 12819292319) (lf 6510321693) (lf 132507192090799))) (node (node (node (lf 12013756563) (lf 136905641238713) (lf 12013756563) (lf 12013756563)) (node (lf 15906250925) (lf 105564391079976) (lf 15906250925) (lf 15906250925)) (lf 119860593516738) (lf 8302034753247350751392)) (node (node (lf 7969714099905612644488) (lf 3416479) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 31339638579221) (lf 131955623329876) (lf 31339638579221) (lf 31339638579221)) (lf 1744981) (lf 13208364209916567371846)) (node (node (lf 53330676293657) (lf 3522869) (lf 53330676293657) (lf 53330676293657)) (lf 136901614280857) (lf 136904298930391) (lf 9224435015574619766954)) (node (node (lf 10846928735012546469922) (lf 3424615) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 17248559295) (lf 53332690034719) (lf 9372026984762365821102))) (node (node (node (lf 99516339658901) (lf 2056411) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819243183) (lf 117659824472116) (lf 12819243183) (lf 12819243183)) (lf 5302214727) (lf 15772459235)) (node (node (lf 120407194820755) (lf 3211535) (lf 120407194820755) (lf 120407194820755)) (node (lf 11437260579666835947542) (lf 136354072559706) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 121510330671253) (lf 1071984270166769830)) (node (node (lf 2885984291) (lf 3227973) (lf 2885984291) (lf 2885984291)) (lf 12819259547) (lf 12765570287955625001034) (lf 110016382146554406048989228)) (node (node (lf 1035927981531660455) (lf 3506545) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 6644359235) (lf 123710025195727) (lf 132507192107185)))) (node (node (node (node (lf 630813) (lf 2056437) (lf 630813) (lf 630813)) (node (lf 8560081976655523119240) (lf 3441021) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 15302435010) (lf 53332690051161)) (node (node (lf 118208171548823) (lf 140203773386943) (lf 118208171548823) (lf 118208171548823)) (node (lf 106114751783081) (lf 139650191573046) (lf 106114751783081) (lf 106114751783081)) (lf 1513262256791076940) (lf 13134568224772871192612)) (node (node (lf 1810589) (lf 3277083) (lf 1810589) (lf 1810589)) (node (lf 35737953558553) (lf 136355548954736) (lf 35737953558553) (lf 35737953558553)) (lf 119311441748167) (lf 132506789388457)) (node (node (lf 29140078338083) (lf 3408215) (lf 29140078338083) (lf 29140078338083)) (lf 11732417495893667069982) (lf 9224371956382669815962) (lf 61030076833871))) (node (node (node (lf 3422724115) (lf 16443416757) (lf 3422724115) (lf 3422724115)) (node (lf 1053937981860438178) (lf 116558433779736) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1035945575865442498) (lf 141302345490649)) (node (node (lf 84628054252200188107194376) (lf 1157564758855909568) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 3691405331) (lf 1867876) (lf 3691405331) (lf 3691405331)) (lf 6107586579) (lf 8707908163813707907236)) (node (node (lf 14966579355) (lf 3162411) (lf 14966579355) (lf 14966579355)) (lf 101717107974313) (lf 48934106603545) (lf 131407546245323)) (node (node (lf 125906229502117) (lf 3375457) (lf 125906229502117) (lf 125906229502117)) (lf 140200551833775) (lf 123709890978005) (lf 140203907735759))) (node (node (node (lf 29138736029715) (lf 141303956054201) (lf 29138736029715) (lf 29138736029715)) (node (lf 1433647) (lf 119858042454056) (lf 1433647) (lf 1433647)) (lf 5167996997) (lf 9445746396616225063072)) (node (node (lf 7969822190145161560200) (lf 3547567) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11363446580124630417428) (lf 123159664394326) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 51132995510293) (lf 13208364209366475784230)) (node (node (lf 123705863954585) (lf 3473719) (lf 123705863954585) (lf 123705863954585)) (lf 136901614182553) (lf 123709622493337) (lf 7584194667)) (node (node (lf 100616656707747) (lf 3457387) (lf 100616656707747) (lf 100616656707747)) (lf 141300197744801) (lf 69825498701903) (lf 62129856946257))) (node (node (node (lf 810733705035423890) (lf 25502253148) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 16040452267) (lf 126455917625396) (lf 16040452267) (lf 16040452267)) (lf 7449731143) (lf 15504007363)) (node (node (lf 1286173) (lf 3326223) (lf 1286173) (lf 1286173)) (node (lf 101717107957911) (lf 128657893703776) (lf 101717107957911) (lf 101717107957911)) (lf 8117540287063797563540) (lf 66527500755045)) (node (node (lf 3422871587) (lf 3227975) (lf 3422871587) (lf 3422871587)) (lf 1581237) (lf 122610379350227) (lf 132507057823917)) (node (node (lf 89464347826477860678582308) (lf 3473779) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 14161584323) (lf 140202833862871) (lf 141303419347177))))) (node (node (node (node (node (lf 548883) (lf 132506789224625) (lf 548883) (lf 548883)) (node (lf 128104447402149) (lf 3408249) (lf 128104447402149) (lf 128104447402149)) (lf 14161633475) (lf 140202699612375)) (node (node (lf 47830433718291) (lf 210015244632158) (lf 47830433718291) (lf 47830433718291)) (node (lf 1450033) (lf 105565330604086) (lf 1450033) (lf 1450033)) (lf 16040730831) (lf 1876069)) (node (node (lf 6241394717) (lf 3227925) (lf 6241394717) (lf 6241394717)) (node (lf 855785096552530086) (lf 128658162139236) (lf 855785096552530086) (lf 855785096552530086)) (lf 1761367) (lf 66528037642341)) (node (node (lf 12013838499) (lf 3342667) (lf 12013838499) (lf 12013838499)) (lf 12953493677) (lf 121510733439131) (lf 1957999))) (node (node (node (lf 385055) (lf 2056403) (lf 385055) (lf 385055)) (node (lf 1342097980676988962) (lf 3383707) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 56630687948871) (lf 53332555800609)) (node (node (lf 118209782210711) (lf 1148555359906676926) (lf 118209782210711) (lf 118209782210711)) (node (lf 132504104607917) (lf 123158187999296) (lf 132504104607917) (lf 132504104607917)) (lf 131956429430990) (lf 125909316706469)) (node (node (lf 6375612447) (lf 3178789) (lf 6375612447) (lf 6375612447)) (lf 35737953542185) (lf 122609976631447) (lf 1117020816129425576)) (node (node (lf 55528894341157) (lf 3359067) (lf 55528894341157) (lf 55528894341157)) (lf 17114341567) (lf 6241869909) (lf 69826438291503))) (node (node (node (lf 82814444134824463330082835) (lf 206716306915384) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7315234853) (lf 126454038577176) (lf 7315234853) (lf 7315234853)) (lf 58829979607107) (lf 123709890961617)) (node (node (lf 101715631349911) (lf 3187075) (lf 101715631349911) (lf 101715631349911)) (node (lf 1499315) (lf 2080894) (lf 1499315) (lf 1499315)) (lf 14295916691) (lf 61029942616163)) (node (node (lf 1318945) (lf 3244337) (lf 1318945) (lf 1318945)) (lf 136902151184567) (lf 53332287332377) (lf 131407411962027)) (node (node (lf 1368103) (lf 3539297) (lf 1368103) (lf 1368103)) (lf 1441187619047669808) (lf 123160135155868) (lf 140203773485263))) (node (node (node (lf 10182836931263069331474) (lf 1121530463204868280) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 3154468903) (lf 131952670539816) (lf 3154468903) (lf 3154468903)) (lf 7315497029) (lf 6778806307)) (node (node (lf 1270064574955225115) (lf 3178765) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 16443187381) (lf 136353804124246) (lf 16443187381) (lf 16443187381)) (lf 12544200349672429617172) (lf 131407277777063)) (node (node (lf 123708011454617) (lf 3375425) (lf 123708011454617) (lf 123708011454617)) (lf 1564851) (lf 1117012018962530456) (lf 7584194661)) (node (node (lf 100617059360931) (lf 3309935) (lf 100617059360931) (lf 100617059360931)) (lf 9445602264933327044768) (lf 69825364451407) (lf 13577312605488510992464)))) (node (node (node (node (lf 1597603) (lf 9445818464107209818288) (lf 1597603) (lf 1597603)) (node (lf 128104447402121) (lf 3506553) (lf 128104447402121) (lf 128104447402121)) (lf 46734412128323) (lf 140202699579599)) (node (node (lf 47832446984211) (lf 141304358985967) (lf 47832446984211) (lf 47832446984211)) (node (lf 62126769446957) (lf 119858981978166) (lf 62126769446957) (lf 62126769446957)) (lf 14966972615) (lf 55531981545509)) (node (node (lf 1286299) (lf 3277079) (lf 1286299) (lf 1286299)) (node (lf 855784546461073558) (lf 128658296356966) (lf 855784546461073558) (lf 855784546461073558)) (lf 47834326425623) (lf 132506789404901)) (node (node (lf 15235080355) (lf 3227987) (lf 15235080355) (lf 15235080355)) (lf 35738356211759) (lf 122610245001371) (lf 62129856929839))) (node (node (node (lf 1433759) (lf 1728691) (lf 1433759) (lf 1433759)) (node (lf 11611234467) (lf 3506559) (lf 11611234467) (lf 11611234467)) (lf 127007486173379) (lf 12986944728738600452128)) (node (node (lf 963870386419859607) (lf 141304358904033) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1080969475564880044) (lf 131954281152576) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 6107603027) (lf 134705812644037)) (node (node (lf 6375858207) (lf 3162407) (lf 6375858207) (lf 6375858207)) (lf 66524279119913) (lf 999917878962176150) (lf 59930565173323)) (node (node (lf 99517145063587) (lf 3178845) (lf 99517145063587) (lf 99517145063587)) (lf 140200686117039) (lf 6510321749) (lf 132507192090855))) (node (node (node (lf 10403111059) (lf 141303956283609) (lf 10403111059) (lf 10403111059)) (node (lf 15906218155) (lf 139648178307096) (lf 15906218155) (lf 15906218155)) (lf 129206509461699) (lf 141302345474209)) (node (node (lf 119307280490633) (lf 3260675) (lf 119307280490633) (lf 119307280490633)) (node (lf 1466515) (lf 125358553464916) (lf 1466515) (lf 1466515)) (lf 14698569923) (lf 57731273252903)) (node (node (lf 35736342732825) (lf 3424565) (lf 35736342732825) (lf 35736342732825)) (lf 136902151184565) (lf 123709622509781) (lf 9224444023324234498218)) (node (node (lf 56628003266595) (lf 3457381) (lf 56628003266595) (lf 56628003266595)) (lf 1441187618644951072) (lf 53332690034775) (lf 9372026984762366017742))) (node (node (node (lf 117108257235091) (lf 2089211) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449600047) (lf 105565196386356) (lf 7449600047) (lf 7449600047)) (lf 5436465223) (lf 7181459523)) (node (node (lf 10537361555) (lf 3293453) (lf 10537361555) (lf 10537361555)) (node (lf 34638307680279) (lf 126458467762266) (lf 34638307680279) (lf 34638307680279)) (lf 121510599237781) (lf 1071984270166999238)) (node (node (lf 1008911880453062808) (lf 3547567) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 1466523) (lf 52233044189267) (lf 7584194605)) (node (node (lf 819750800968704162) (lf 3441009) (lf 819750800968704162) (lf 819750800968704162)) (lf 5570601027) (lf 105784551419033653416149022) (lf 132507192107241)))) (node (node (node (node (lf 1245321) (lf 811059) (lf 1245321) (lf 1245321)) (node (lf 128104984289417) (lf 3375485) (lf 128104984289417) (lf 128104984289417)) (lf 1459221259950268482) (lf 9371954918370892693662)) (node (node (lf 100615582834835) (lf 141304358887615) (lf 100615582834835) (lf 100615582834835)) (node (lf 11216124835161333678124) (lf 128655075131446) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 1712209) (lf 13134568226422340206660)) (node (node (lf 14832378013) (lf 3522841) (lf 14832378013) (lf 14832378013)) (node (lf 31339772813337) (lf 131957099724906) (lf 31339772813337) (lf 31339772813337)) (lf 12617996333166656798742) (lf 132506789404841)) (node (node (lf 1351717) (lf 3490133) (lf 1351717) (lf 1351717)) (lf 69823350956063) (lf 9224371956933029675162) (lf 69826572574799))) (node (node (node (lf 1204243) (lf 16712114357) (lf 1204243) (lf 1204243)) (node (lf 129204361715875) (lf 100065759117336) (lf 129204361715875) (lf 129204361715875)) (lf 126457663250626) (lf 123710025212113)) (node (node (lf 48929945346069) (lf 141303956250817) (lf 48929945346069) (lf 48929945346069)) (node (lf 3557187619) (lf 1753174) (lf 3557187619) (lf 3557187619)) (lf 5839151171) (lf 134705543946405)) (node (node (lf 14966595743) (lf 3408169) (lf 14966595743) (lf 14966595743)) (lf 66524816023577) (lf 1777753) (lf 13355938164705535279146)) (node (node (lf 99517413531813) (lf 3211615) (lf 99517413531813) (lf 99517413531813)) (lf 17114325175) (lf 6241820749) (lf 140203907735783))) (node (node (node (lf 14161240211) (lf 136905641107641) (lf 14161240211) (lf 14161240211)) (node (lf 1417381) (lf 1376296) (lf 1417381) (lf 1417381)) (lf 128656686538946) (lf 9445746397716005191840)) (node (node (lf 7969822190145161576596) (lf 3449251) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 29140480991253) (lf 136353669906516) (lf 29140480991253) (lf 29140480991253)) (lf 48933972369429) (lf 13208364209916567371814)) (node (node (lf 10625612834976808796184) (lf 3359031) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 106115288604825) (lf 123709622509721) (lf 9224444022773874507946)) (node (node (lf 10847144907794660253730) (lf 3457383) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 106115691389089) (lf 53332690001999) (lf 9372026984762097385646))) (node (node (node (lf 117108525703317) (lf 25502253148) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040468655) (lf 119858847760436) (lf 16040468655) (lf 16040468655)) (lf 6375989323) (lf 15369789635)) (node (node (lf 14698143899) (lf 3244303) (lf 14698143899) (lf 14698143899)) (node (lf 11437233557518980268054) (lf 139652607492186) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 134705007206549) (lf 1071983720075411622)) (node (node (lf 3422855203) (lf 3342661) (lf 3422855203) (lf 3422855203)) (lf 12819194011) (lf 12765570287955625000986) (lf 132507057873125)) (node (node (lf 1035927981531652258) (lf 3359091) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 6644392003) (lf 140202833862875) (lf 141303419363561)))) (node (node (node (node (lf 630829) (lf 2007267) (lf 630829) (lf 630829)) (node (lf 8560118005452542083208) (lf 3473789) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 125358554259650) (lf 53332690051153)) (node (node (lf 118209782161559) (lf 1153061709118554334) (lf 118209782161559) (lf 118209782161559)) (node (lf 132503030849705) (lf 1572928) (lf 132503030849705) (lf 132503030849705)) (lf 1513271052884099148) (lf 13134568226422339960868)) (node (node (lf 1302559) (lf 3178785) (lf 1302559) (lf 1302559)) (node (lf 66524816023607) (lf 139654083887216) (lf 66524816023607) (lf 66524816023607)) (lf 119311441748119) (lf 136904835899561)) (node (node (lf 55528894275619) (lf 3424599) (lf 55528894275619) (lf 55528894275619)) (lf 11732696719070564040734) (lf 1810525) (lf 61030076833839))) (node (node (node (lf 5570207763) (lf 1117027413064843444) (lf 5570207763) (lf 5570207763)) (node (lf 1417261) (lf 117657945423896) (lf 1417261) (lf 1417261)) (lf 1663051) (lf 123710025179297)) (node (node (lf 88520954929301) (lf 1157564758855778496) (lf 88520954929301) (lf 88520954929301)) (node (lf 12282405043) (lf 1884262) (lf 12282405043) (lf 12282405043)) (lf 102157552558725185994768402) (lf 9003056068993060733092)) (node (node (lf 12819095703) (lf 3195179) (lf 12819095703) (lf 12819095703)) (lf 101717107974297) (lf 66526963769431) (lf 131407546245291)) (node (node (lf 810742502202319010) (lf 3408225) (lf 810742502202319010) (lf 810742502202319010)) (lf 140200551833759) (lf 123709890977949) (lf 140203907735727))) (node (node (node (lf 46732801122323) (lf 136904835801273) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288719403) (lf 123156577386536) (lf 3288719403) (lf 3288719403)) (lf 5436448837) (lf 1859683)) (node (node (lf 1269787) (lf 3383707) (lf 1269787) (lf 1269787)) (node (lf 1387137825643986964) (lf 125358687682646) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 12544200349672429731908) (lf 131407277777123)) (node (node (lf 123708011454623) (lf 3506487) (lf 123708011454623) (lf 123708011454623)) (lf 7084382990303170461848) (lf 136903762026649) (lf 7315742821)) (node (node (lf 127004935774371) (lf 3195245) (lf 127004935774371) (lf 127004935774371)) (lf 12953526449) (lf 69825498701855) (lf 62129856946225))) (node (node (node (lf 954848893111279762) (lf 25502253148) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12819226791) (lf 128654940913716) (lf 12819226791) (lf 12819226791)) (lf 7449862223) (lf 15504007331)) (node (node (lf 2214830107) (lf 3424531) (lf 2214830107) (lf 2214830107)) (node (lf 105015777091751) (lf 131956428636256) (lf 105015777091751) (lf 105015777091751)) (lf 9003002018649834406036) (lf 57731273498665)) (node (node (lf 6644097059) (lf 3342663) (lf 6644097059) (lf 6644097059)) (lf 1581229) (lf 122610379350219) (lf 131957302051044)) (node (node (lf 89464347826477860678582280) (lf 3506547) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 15235326147) (lf 123710025162911) (lf 132507057856721))))) (node (node (node (node (node (lf 141841429446674) (lf 9445818464107210014928) (lf 141841429446674) (lf 141841429446674)) (node (lf 101716705222823) (lf 3424633) (lf 101716705222823) (lf 101716705222823)) (lf 15235375299) (lf 122610245099679)) (node (node (lf 30238650343447) (lf 210015244632126) (lf 30238650343447) (lf 30238650343447)) (node (lf 35737416622121) (lf 1490998) (lf 35737416622121) (lf 35737416622121)) (lf 13893198023) (lf 59930430972003)) (node (node (lf 6241361941) (lf 3277077) (lf 6241361941) (lf 6241361941)) (node (lf 855785096552530070) (lf 131956697071716) (lf 855785096552530070) (lf 855785096552530070)) (lf 52232775721031) (lf 62129454227497)) (node (node (lf 15235063971) (lf 3178833) (lf 15235063971) (lf 15235063971)) (lf 12953493661) (lf 121510733373595) (lf 62129856929895))) (node (node (node (lf 647199) (lf 2056371) (lf 647199) (lf 647199)) (node (lf 1342130966160048171) (lf 3408255) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 1468220762757849154) (lf 53332287299617)) (node (node (lf 819742003801809042) (lf 141304358969585) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 132504104607913) (lf 125357211287616) (lf 132504104607913) (lf 132504104607913)) (lf 16107962577) (lf 134706081112293)) (node (node (lf 4228112411) (lf 3195173) (lf 4228112411) (lf 4228112411)) (lf 35737953542169) (lf 118211661586583) (lf 1117024664621465768)) (node (node (lf 10773132750418941878306) (lf 3391835) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 106115691372719) (lf 6241869901) (lf 110620845065368920025317422))) (node (node (node (lf 10134659219) (lf 1693419987324829752) (lf 10134659219) (lf 10134659219)) (node (lf 11879686315) (lf 128653061865496) (lf 11879686315) (lf 11879686315)) (lf 12175256455500821782594) (lf 141302345474265)) (node (node (lf 119307280507017) (lf 3195139) (lf 119307280507017) (lf 119307280507017)) (node (lf 12282388643) (lf 117661971955796) (lf 12282388643) (lf 12282388643)) (lf 14698602707) (lf 57731273482279)) (node (node (lf 35736342749209) (lf 3309873) (lf 35736342749209) (lf 35736342749209)) (lf 101717107875993) (lf 66526426865689) (lf 131407411765419)) (node (node (lf 56627600613411) (lf 3375461) (lf 56627600613411) (lf 56627600613411)) (lf 1441187619047669792) (lf 121510666338460) (lf 140203773485231))) (node (node (node (lf 10182981046451145187346) (lf 1153058409375531192) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 4228243499) (lf 136350717116456) (lf 4228243499) (lf 4228243499)) (lf 7315628109) (lf 7181492323)) (node (node (lf 87421711769747) (lf 3195149) (lf 87421711769747) (lf 87421711769747)) (node (lf 101716973625493) (lf 139652339056726) (lf 101716973625493) (lf 101716973625493)) (lf 119311307530437) (lf 128108608413863)) (node (node (lf 864779649745649816) (lf 3408193) (lf 864779649745649816) (lf 864779649745649816)) (lf 1564843) (lf 1117015867454570648) (lf 62129722662989)) (node (node (lf 127005338427555) (lf 3342703) (lf 127005338427555) (lf 127005338427555)) (lf 1597507) (lf 69825364451359) (lf 13577312605488510992432)))) (node (node (node (node (lf 13020446866) (lf 9445818464106941382832) (lf 13020446866) (lf 13020446866)) (node (lf 101716705222821) (lf 3539321) (lf 101716705222821) (lf 101716705222821)) (lf 55531042021443) (lf 140202699579551)) (node (node (lf 47832447049751) (lf 141304358985951) (lf 47832447049751) (lf 47832447049751)) (node (lf 62126769446953) (lf 123157516910646) (lf 62126769446953) (lf 62126769446953)) (lf 16040714439) (lf 59930430971941)) (node (node (lf 14832345243) (lf 3408153) (lf 14832345243) (lf 14832345243)) (node (lf 1515577) (lf 131956831289446) (lf 1515577) (lf 1515577)) (lf 12617996333166656897094) (lf 136904835916005)) (node (node (lf 12013887651) (lf 3375445) (lf 12013887651) (lf 12013887651)) (lf 35738356211743) (lf 120410684874907) (lf 69826572574823))) (node (node (node (lf 1695903) (lf 1126034062429536434) (lf 1695903) (lf 1695903)) (node (lf 129204227498147) (lf 3539327) (lf 129204227498147) (lf 129204227498147)) (lf 127008023044291) (lf 12986944728738332016672)) (node (node (lf 963870386419851410) (lf 141304358904001) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1080969475564863656) (lf 136352327729216) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 5704933443) (lf 134705812644005)) (node (node (lf 10805829787) (lf 3211559) (lf 10805829787) (lf 10805829787)) (lf 66524279119897) (lf 972895731106496662) (lf 61030076801099)) (node (node (lf 125905424130211) (lf 3195229) (lf 125905424130211) (lf 125905424130211)) (lf 140200686117023) (lf 53332555767837) (lf 140203907735787))) (node (node (node (lf 12013723795) (lf 141303956283577) (lf 12013723795) (lf 12013723795)) (node (lf 11879686309) (lf 98967321215016) (lf 11879686309) (lf 11879686309)) (lf 129207314800843) (lf 141302345441441)) (node (node (lf 119309428007061) (lf 3326211) (lf 119309428007061) (lf 119309428007061)) (node (lf 1482805) (lf 126458065109076) (lf 1482805) (lf 1482805)) (lf 14698569875) (lf 61029808365639)) (node (node (lf 53328528777241) (lf 3473717) (lf 53328528777241) (lf 53328528777241)) (lf 101716973658265) (lf 136903762043093) (lf 8781713157805590528170)) (node (node (lf 56628540137507) (lf 3359079) (lf 56628540137507) (lf 56628540137507)) (lf 12953575609) (lf 53332690034767) (lf 9372026984762366017710))) (node (node (node (lf 117108525670547) (lf 16846250203) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702699) (lf 1474612) (lf 11879702699) (lf 11879702699)) (lf 6376005711) (lf 7181459491)) (node (node (lf 14698127515) (lf 3326221) (lf 14698127515) (lf 14698127515)) (node (lf 30239992635415) (lf 128657491050586) (lf 30239992635415) (lf 30239992635415)) (lf 134704738771141) (lf 1071984270166999206)) (node (node (lf 1335331) (lf 3178821) (lf 1335331) (lf 1335331)) (lf 1400987) (lf 52233044189259) (lf 7315693645)) (node (node (lf 1035923583082487970) (lf 3457393) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 6644342851) (lf 105785658228184424664121374) (lf 141303419363565)))) (node (node (node (node (lf 1376393) (lf 679987) (lf 1376393) (lf 1376393)) (node (lf 6789194545579406164104) (lf 3391869) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 125908377182403) (lf 9371950412022486253726)) (node (node (lf 118207768879251) (lf 141304358756543) (lf 118207768879251) (lf 118207768879251)) (node (lf 97318524526761) (lf 131953610063926) (lf 97318524526761) (lf 97318524526761)) (lf 62128917192783) (lf 13134568226422340206628)) (node (node (lf 1286293) (lf 3162395) (lf 1286293) (lf 1286293)) (node (lf 66524279136309) (lf 136355146301546) (lf 66524279136309) (lf 66524279136309)) (lf 12617996332616565440534) (lf 136904835915945)) (node (node (lf 29139809902627) (lf 3539285) (lf 29139809902627) (lf 29139809902627)) (lf 69823216672815) (lf 9224371956933029609626) (lf 69826572574767))) (node (node (node (lf 1543675923) (lf 16443547861) (lf 1543675923) (lf 1543675923)) (node (lf 15772016811) (lf 105563317338136) (lf 15772016811) (lf 15772016811)) (lf 126458200121538) (lf 141302345490653)) (node (node (lf 48930482233365) (lf 141303956119745) (lf 48930482233365) (lf 48930482233365)) (node (lf 3557187603) (lf 1785946) (lf 3557187603) (lf 3557187603)) (lf 5839151123) (lf 9003074085041039229124)) (node (node (lf 10671579287) (lf 3424553) (lf 10671579287) (lf 10671579287)) (lf 66524279021593) (lf 53332287348821) (lf 13355929156955920744490)) (node (node (lf 125905692598437) (lf 3318163) (lf 125905692598437) (lf 125905692598437)) (lf 17114325167) (lf 6241820701) (lf 132507192058063))) (node (node (node (lf 7748434236364146507923) (lf 141303956185305) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15906218149) (lf 116559507521576) (lf 15906218149) (lf 15906218149)) (lf 128657491869899) (lf 9445746397716005126304)) (node (node (lf 7969822186296669536392) (lf 3482023) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1387139475112869924) (lf 139652204838996) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 51132995624981) (lf 13208337187768711561254)) (node (node (lf 10625756950164884652056) (lf 3408183) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 136902151184553) (lf 136903762043033) (lf 1941613)) (node (node (lf 10847144912193109418018) (lf 3359083) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 141300197744825) (lf 69825498701911) (lf 9372022478413690945710))) (node (node (node (lf 117110136316053) (lf 3113068) (lf 117110136316053) (lf 117110136316053)) (node (lf 11745452199) (lf 123157382692916) (lf 11745452199) (lf 11745452199)) (lf 7449731147) (lf 15369789603)) (node (node (lf 14698111123) (lf 3260687) (lf 14698111123) (lf 14698111123)) (node (lf 11437260579666835849238) (lf 125359358771296) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 134704470204565) (lf 1908841)) (node (node (lf 6644080675) (lf 3162439) (lf 6644080675) (lf 6644080675)) (lf 12013887643) (lf 12765570287955624935450) (lf 132507057873069)) (node (node (lf 1384489) (lf 3391859) (lf 1384489) (lf 1384489)) (lf 13356277955) (lf 123710025195679) (lf 132507192074449)))) (node (node (node (node (lf 147339658756124) (lf 2007251) (lf 147339658756124) (lf 147339658756124)) (node (lf 8560118009301034123400) (lf 3506557) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 15302557893) (lf 53332690051105)) (node (node (lf 100615985488019) (lf 1153061709118554302) (lf 100615985488019) (lf 100615985488019)) (node (lf 132504104607919) (lf 116561118134336) (lf 132504104607919) (lf 132504104607919)) (lf 132506252353743) (lf 130307766132963)) (node (node (lf 2214846491) (lf 3211553) (lf 2214846491) (lf 2214846491)) (node (lf 31339772715033) (lf 139654620758136) (lf 31339772715033) (lf 31339772715033)) (lf 122610110881991) (lf 136905372803241)) (node (node (lf 29140078370853) (lf 3473751) (lf 29140078370853) (lf 29140078370853)) (lf 12953575607) (lf 53332555817045) (lf 69826438324303))) (node (node (node (lf 1812127763) (lf 2039929) (lf 1812127763) (lf 1812127763)) (node (lf 3288703019) (lf 119856968712216) (lf 3288703019) (lf 3288703019)) (lf 58829979623499) (lf 141302345490641)) (node (node (lf 101715094462613) (lf 1157564758318907584) (lf 101715094462613) (lf 101715094462613)) (node (lf 1482931) (lf 1917034) (lf 1482931) (lf 1482931)) (lf 14430150867) (lf 9003074083391570215076)) (node (node (lf 14966579351) (lf 3309867) (lf 14966579351) (lf 14966579351)) (lf 136901614297269) (lf 53332287348761) (lf 130307900334251)) (node (node (lf 1026915284316102818) (lf 3440993) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 9371810785588483047582) (lf 121510733455517) (lf 140203773485287))) (node (node (node (lf 29139004497941) (lf 1153058410180968664) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288719399) (lf 125355600674856) (lf 3288719399) (lf 3288719399)) (lf 6241787981) (lf 6913040483)) (node (node (lf 50029725442067) (lf 3178761) (lf 50029725442067) (lf 50029725442067)) (node (lf 1387139475112755220) (lf 126458199326806) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 12544200349672429731860) (lf 128108608643271)) (node (node (lf 106113677893785) (lf 3211583) (lf 106113677893785) (lf 106113677893785)) (lf 9150449853405433594024) (lf 136904298930329) (lf 59930565189709)) (node (node (lf 100617059377319) (lf 3342701) (lf 100617059377319) (lf 100617059377319)) (lf 12953526433) (lf 52232909938767) (lf 62129856913489))) (node (node (node (lf 954862087519248530) (lf 25502253148) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 16040452263) (lf 131953475846196) (lf 16040452263) (lf 16040452263)) (lf 14027448523) (lf 15772442819)) (node (node (lf 1946378261) (lf 3522835) (lf 1946378261) (lf 1946378261)) (node (lf 105015777091735) (lf 136354475212896) (lf 105015777091735) (lf 105015777091735)) (lf 9002984002601856041108) (lf 66528037642343)) (node (node (lf 87650737709102135901454371) (lf 3162443) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1581213) (lf 138003676373211) (lf 131957302050988)) (node (node (lf 89464347826477860678565896) (lf 3539315) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 13624729795) (lf 140202833862863) (lf 141303419347153))))) (node (node (node (node (node (lf 1335443) (lf 9445818464107210014896) (lf 1335443) (lf 1335443)) (node (lf 101716168335497) (lf 3449251) (lf 101716168335497) (lf 101716168335497)) (lf 8338874188302428700867) (lf 140202699612367)) (node (node (lf 47830836387863) (lf 210015244501054) (lf 47830836387863) (lf 47830836387863)) (node (lf 62125695688745) (lf 116560447045686) (lf 62125695688745) (lf 62125695688745)) (lf 14966972619) (lf 57731139264549)) (node (node (lf 10805813403) (lf 3211543) (lf 10805813403) (lf 10805813403)) (node (lf 828762948696850582) (lf 136354743648356) (lf 828762948696850582) (lf 828762948696850582)) (lf 52232775720983) (lf 66527500738601)) (node (node (lf 11476983971) (lf 3211601) (lf 11476983971) (lf 11476983971)) (lf 105565197271196) (lf 122610245066955) (lf 69826572574827))) (node (node (node (lf 647215) (lf 1859795) (lf 647215) (lf 647215)) (node (lf 11745468587) (lf 3441023) (lf 11745468587) (lf 11745468587)) (lf 1468229558850871362) (lf 12986944728738600517712)) (node (node (lf 963857191877664914) (lf 141304358969569) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 864788446912544936) (lf 126456722931776) (lf 864788446912544936) (lf 864788446912544936)) (lf 1728595) (lf 130307766132933)) (node (node (lf 4228112407) (lf 3227941) (lf 4228112407) (lf 4228112407)) (lf 66524816023605) (lf 122609976533143) (lf 1117024664621449384)) (node (node (lf 10773348923201055662114) (lf 3440987) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 106115691372703) (lf 6241869853) (lf 110621361578709332567638062))) (node (node (node (lf 10403094675) (lf 1693419987324829752) (lf 10403094675) (lf 10403094675)) (node (lf 11611234469) (lf 131951596797976) (lf 11611234469) (lf 11611234469)) (lf 12175328513094859710530) (lf 123709890961569)) (node (node (lf 119309428007063) (lf 3219847) (lf 119309428007063) (lf 119309428007063)) (node (lf 12282388627) (lf 119860995244116) (lf 12282388627) (lf 12282388627)) (lf 14430134467) (lf 61029942616135)) (node (node (lf 53328528793625) (lf 3375413) (lf 53328528793625) (lf 53328528793625)) (lf 136901614297257) (lf 66526963769369) (lf 129207851638955)) (node (node (lf 56628003282983) (lf 3391845) (lf 56628003282983) (lf 56628003282983)) (lf 1441187619047604256) (lf 123160135106716) (lf 140203773452495))) (node (node (node (lf 86321931657363) (lf 17114816747) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228243495) (lf 139649252048936) (lf 4228243495) (lf 4228243495)) (lf 1695823) (lf 6913024067)) (node (node (lf 10671595675) (lf 3244301) (lf 10671595675) (lf 10671595675)) (node (lf 9002839869819446395028) (lf 123159932829786) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 121510599237829) (lf 131407143526567)) (node (node (lf 1008894837821505688) (lf 3440961) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 1564827) (lf 1117015867454554264) (lf 62129722662957)) (node (node (lf 127005875298467) (lf 3375473) (lf 127005875298467) (lf 127005875298467)) (lf 4765294659) (lf 69825364418639) (lf 13577312605488242360368)))) (node (node (node (node (lf 17716936713) (lf 9445818463007429755056) (lf 17716936713) (lf 17716936713)) (node (lf 128104984289445) (lf 3187075) (lf 128104984289445) (lf 128104984289445)) (lf 55531042086981) (lf 8265145767599913156766)) (node (node (lf 10256632915856673923090) (lf 141304358985919) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 11215908654132681343016) (lf 125356540198966) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 16040845519) (lf 57731139018789)) (node (node (lf 10805813397) (lf 3424537) (lf 10805813397) (lf 10805813397)) (node (lf 35737953558581) (lf 136354877866086) (lf 35737953558581) (lf 35737953558581)) (lf 12617996333166656897046) (lf 128108608659625)) (node (node (lf 15235113123) (lf 3391829) (lf 15235113123) (lf 15235113123)) (lf 69823350956087) (lf 9224371956933029675210) (lf 62129856897103))) (node (node (node (lf 1695919) (lf 16712114405) (lf 1695919) (lf 1695919)) (node (lf 15772000427) (lf 92369177608216) (lf 15772000427) (lf 15772000427)) (lf 127008023109831) (lf 12986944727638820388896)) (node (node (lf 1253401) (lf 141304358772929) (lf 1253401) (lf 1253401)) (node (lf 1466419) (lf 139650862661696) (lf 1466419) (lf 1466419)) (lf 5704933395) (lf 128108474179749)) (node (node (lf 10805829783) (lf 3227943) (lf 10805829783) (lf 10805829783)) (lf 35737953443865) (lf 999917878962077846) (lf 13355938164705535475786)) (node (node (lf 125905692565667) (lf 3277149) (lf 125905692565667) (lf 125905692565667)) (lf 12819292335) (lf 6510321741) (lf 132507192090831))) (node (node (node (lf 14161207443) (lf 136905641238745) (lf 14161207443) (lf 14161207443)) (node (lf 1450157) (lf 100066832859176) (lf 1450157) (lf 1450157)) (lf 129207314768067) (lf 9445746397716005191888)) (node (node (lf 6789122479188201341064) (lf 3350935) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 31339638579237) (lf 128657088397396) (lf 31339638579237) (lf 31339638579237)) (lf 8043744303020015894674) (lf 61029808365607)) (node (node (lf 53330676293661) (lf 3506485) (lf 53330676293661) (lf 53330676293661)) (lf 136901614280873) (lf 119311441764505) (lf 9224444023324234301610)) (node (node (lf 56628540203047) (lf 3408231) (lf 56628540203047) (lf 56628540203047)) (lf 12953575601) (lf 69825498701915) (lf 8855513644349823500462))) (node (node (node (lf 117110136283283) (lf 2056427) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702695) (lf 116560312827956) (lf 11879702695) (lf 11879702695)) (lf 7449747535) (lf 15504023779)) (node (node (lf 10671579283) (lf 3162383) (lf 10671579283) (lf 10671579283)) (node (lf 11437260579666835947558) (lf 131956025983066) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 134705007206597) (lf 1044962122311188646)) (node (node (lf 2617548835) (lf 3195205) (lf 2617548835) (lf 2617548835)) (lf 12819259563) (lf 52232909905995) (lf 7315693613)) (node (node (lf 1035927981128999074) (lf 3482023) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 5033746499) (lf 123710025195735) (lf 132507192107217)))) (node (node (node (node (lf 368669) (lf 203416228479026) (lf 368669) (lf 368669)) (node (lf 8560118009301034123428) (lf 3416479) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 14228693186) (lf 1843297)) (node (node (lf 100615985504407) (lf 140204578693311) (lf 100615985504407) (lf 100615985504407)) (node (lf 132503030849709) (lf 136351656640566) (lf 132503030849709) (lf 132503030849709)) (lf 62128917192781) (lf 13134550210374361710628)) (node (node (lf 14832345237) (lf 3195163) (lf 14832345237) (lf 14832345237)) (node (lf 35737953558569) (lf 139653681234026) (lf 35737953558569) (lf 35737953558569)) (lf 122610110882003) (lf 136905372803301)) (node (node (lf 55528088969251) (lf 3359063) (lf 55528088969251) (lf 55528088969251)) (lf 69823216672799) (lf 9224362949183415074970) (lf 69826438324327))) (node (node (node (lf 1812111379) (lf 16443547829) (lf 1812111379) (lf 1812111379)) (node (lf 15771984035) (lf 1245208) (lf 15771984035) (lf 15771984035)) (lf 126458200178887) (lf 123710025179345)) (node (node (lf 84628054252200188107210772) (lf 141303419248833) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 3691405347) (lf 1835104) (lf 3691405347) (lf 3691405347)) (lf 6107586627) (lf 9003074085041039229092)) (node (node (lf 12819095707) (lf 3457321) (lf 12819095707) (lf 12819095707)) (lf 106115288719541) (lf 66526426882133) (lf 13355938164155175485482)) (node (node (lf 125906229469349) (lf 3342687) (lf 125906229469349) (lf 125906229469349)) (lf 17114325151) (lf 105180088500219139439820828) (lf 132507192058031))) (node (node (node (lf 1220629) (lf 141303956185273) (lf 1220629) (lf 1220629)) (node (lf 1941677) (lf 117659019165736) (lf 1941677) (lf 1941677)) (lf 5436448843) (lf 9445746397715736690848)) (node (node (lf 7969822190145161576584) (lf 3514795) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1387139475112869908) (lf 119861129461846) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 46734814781461) (lf 13208364209916567142438)) (node (node (lf 123705863954589) (lf 3424567) (lf 123705863954589) (lf 123705863954589)) (lf 136902151184537) (lf 136904298930389) (lf 62129722712165)) (node (node (lf 96218610196643) (lf 3391851) (lf 96218610196643) (lf 96218610196643)) (lf 106115691323553) (lf 53332690001951) (lf 1974385))) (node (node (node (lf 117110136348821) (lf 3113052) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819226795) (lf 125356405981236) (lf 12819226795) (lf 12819226795)) (lf 6375989319) (lf 15772475619)) (node (node (lf 981871590655615122) (lf 3293455) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11437260579116744491030) (lf 126458870415456) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 9003002018649834406084) (lf 62129454243941)) (node (node (lf 2886000675) (lf 3211591) (lf 2886000675) (lf 2886000675)) (lf 1126004372394033306) (lf 12765570287405265141786) (lf 130307900350637)) (node (node (lf 26940786663461) (lf 3424627) (lf 26940786663461) (lf 26940786663461)) (lf 13624713411) (lf 123710025162959) (lf 141303419363537)))) (node (node (node (node (lf 1417373) (lf 2007219) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034107016) (lf 3539325) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1630279) (lf 53332690018337)) (node (node (lf 118208171532435) (lf 1153061709118423230) (lf 118208171532435) (lf 118208171532435)) (node (lf 106114751766697) (lf 117660629778496) (lf 106114751766697) (lf 106114751766697)) (lf 15034097870) (lf 128108474425541)) (node (node (lf 2214846487) (lf 3277089) (lf 2214846487) (lf 2214846487)) (lf 66524279136297) (lf 122610110881943) (lf 1117024664621465828)) (node (node (lf 55528357437477) (lf 3490135) (lf 55528357437477) (lf 55528357437477)) (lf 12953575599) (lf 6510321755) (lf 69826438324271))) (node (node (node (lf 5570224147) (lf 206716307046488) (lf 5570224147) (lf 5570224147)) (node (lf 3288703013) (lf 123155503644696) (lf 3288703013) (lf 3288703013)) (lf 50033081278531) (lf 123710025113761)) (node (node (lf 119307280507029) (lf 1157561459784024256) (lf 119307280507029) (lf 119307280507029)) (node (lf 12148170915) (lf 1966192) (lf 12148170915) (lf 12148170915)) (lf 14698586323) (lf 9003074085041038983332)) (node (node (lf 14966841503) (lf 3178801) (lf 14966841503) (lf 14966841503)) (lf 106115288719529) (lf 66526426882073) (lf 130307900137643)) (node (node (lf 1026919682631049378) (lf 3490145) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1581121) (lf 123709890928797) (lf 131407411994831))) (node (node (node (lf 46732801155093) (lf 1153058410180968632) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228259887) (lf 126455112319016) (lf 4228259887) (lf 4228259887)) (lf 7315529805) (lf 7181475939)) (node (node (lf 50029859659795) (lf 3211529) (lf 50029859659795) (lf 50029859659795)) (node (lf 12416622757) (lf 128657222615126) (lf 12416622757) (lf 12416622757)) (lf 12544182333624451366932) (lf 128108608643239)) (node (node (lf 123705863938201) (lf 3277119) (lf 123705863938201) (lf 123705863938201)) (lf 9150449853405433594008) (lf 1117015867454570708) (lf 7315742797)) (node (node (lf 127005338443943) (lf 3162479) (lf 127005338443943) (lf 127005338443943)) (lf 17248559289) (lf 69825364451415) (lf 62129856913457))) (node (node (node (lf 954862087519273109) (lf 2089087) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 16040583343) (lf 136351522422836) (lf 16040583343) (lf 16040583343)) (lf 14027448519) (lf 15772442787)) (node (node (lf 6241361947) (lf 3178773) (lf 6241361947) (lf 6241361947)) (node (lf 101717107859607) (lf 139653010145376) (lf 101717107859607) (lf 101717107859607)) (lf 9003002017000365523092) (lf 62129454243881)) (node (node (lf 11208532131) (lf 3195211) (lf 11208532131) (lf 11208532131)) (lf 1482925) (lf 122610379350171) (lf 130307833233580)) (node (node (lf 97318121824421) (lf 3252619) (lf 97318121824421) (lf 97318121824421)) (lf 14161600707) (lf 140202833862815) (lf 141303419314385))))))
set_option maxRecDepth 524288 in
private def p2398580 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1952694c4a91a4f017c26e4d25865a210a691c75b10e92d8e50188d191a2285443a48c391862d8a690ca031a3f234450a887a96932d244c84d1d9416300c26e4d1b90f6334e6698a149a330ea41f14d1780be0b5a68ac6931a272d244e44c4590da13146224d1180521e9447b89b513c525f6507897c88370fdc20d4d0f897e164a686c04d0149342e19f8d0983c20872683c4c5097a1712682c7b703ca1bb2681c33f060533262178cc899ff131c2168cff0dd614c43db87b51a03028c0184cff801610b467ec6eb0dde1edc0f54cfb956e33e62a88ab299ef2afc5298705157133d63db880c99e72b6c37b8adc99e319bc35d4cef95ca153456a4ced957633ae37d8a5299d310a42034ce7891211f44064ce58756338e3dd88a099c3058c06b4cdf8f661baa611c54f1845337615e82e699b70c9c4214cd9972a20fa66bca031665335646889bb0c51334e4688cd1940620fa667c1d9060d33365138ccb98b620fa664c7b50dd5331e3aa86b4998b079c1834cc38c82035a660cbff140532fe2cd8876997b0e3c4424cbb90660d4442f4cb98cee1baa469c9c911a628645a94cb790e632d65fb8a1299671eb45cf4cb1943221ca657c5d5195b0e3c4434cab97c21432654ca071335329e5bf850c994b288c4cb4c6d86a231b2651c029073223d44f0895e9943070c36b4c9f80de03d402a4beb90862fac501446f88da11ba64ec869113d26c650789b091f326dc467c029119e23e264dc0f50b3131862628c6099330fd42194c97943221da64ac33d10c5324e07a837699231e844414935940e24d2647cbf71389323664488769917282c4214c89968e252a643cb471321321632e86d09907197436a4c81873a312a63fc1e10dd931f62ea888698f7182c63cc7c7113530160f08c0498ef09ec0184c7591a626f2639c99310ee235c50e4b7796ee2882638c71110b931be19e8c6d90662182635cc6312c911be237888298d30df4633c37b00413196419834b10c1318e50b894898c317bc29549c7942e271a488c9c11221317e59e878d17f52f7e5ef888498bb1e5c36c495392a6288c4b14c5b91a6281248aca0f122931661e28a05140e259a62bca2111b6258c1e24c55910e11ec4424c53904614aa48bca11122d314628684791105313e3c98882989b236c510888698970b0c1824c499412274c3694c478952137a49bc2bb067a0c1246ac8d5126d31163008c43889a1662620c71506aa217a61fc94711b628844414c3d8f66227261dc843187321dc61bca03186b285c50a4c339406167c618c8d1142a21da617c551185b22d442e4c2b97ee251a614c8310a9a218a613c8310a9a2172612c34b10bd308e25e852c98432d644a34c1f91a2273a60ec5cf110d306e2e4852a98330aec19b8304982f12f42a58c158bf214aa609c6050a6130463c186ec981712fc6054c0f9442236c500884297df0d1c5f74c0d889e1662605c5b90b25254646c89509813280c4214c079406285c4a482d8980b0aec19c83069807235c4c94c0185b2264c4e0894e97ff285c4c74bfd90660d3c431494d939625325fdc88517f328045fbca2314412fd65e98a0097e7180c2984bf18b3e21da5f7c2c3060d24be4ff892e97db0d0c42f4beb91a2252416e4be9868621825f3c02911e2231c48b80e097cb1c3442e4be38846143423d86d097c3266c5efca07144d2f761a588b310bd2f6e2fd865692f327fc4bc45dd89621774211850c97272e4c4a44bd985760cf41834bd78e222f56458885c97a7288c4e64bd189f62f3e08c8020979b197434a4bcb8232170a5e4c8a70aba21825e3c06f09f52f1625e854d0a552f0e1588a21144e236c469894712c6255c16b83c501620bc25e0c25b04452efe1f48459088a104c5dec97d141e25b25ddc6b717731de40104bb7882e1aea5dac48d17412ece3e4848d00612ec611b8752975f197c3ab8730975b076c38a86ee97571eac3a94ba9906620b25d3c65f0eb61cba5d2c65f0eb621d43978ba39426275651189d4974309fc0184b9f914a226a5cec23106ed2e6e3c28af6973320ac1b58592972f19d44164b95938e2e4e50b8a02972302340458b8c971f28fc02f8a7493a727bc4e94b8d839a073c5a6cb4d00092e2e16a81930d792e261b288a2970f0edc30688a2970b03d42c949cb91aa272a5c1c08905e12e060e482ee96ff2ddc4cb4b7d8a6614a458f4b7b8cee20b25bcc8c500092dde46d898c96eb1af435a871b03752d7600281a316b92dce3a58b7184ae00825b7c27b03212db64788b6b803a2da646388e496cf1e143694b659186016c5b1c8c100092d8633e844f0ea12d7e0028b5d803a230450788e296b70bbc5008b599446254a5abc97d141e26125aac44d0c0e163a5a9c76310e92d462248406969f0dcc2c94b4d8052231450888f0969723c40144b4990e62d1e4698a18968b27cc5118a0096870fec1fb87489683076c3774b3f813614b259ec6fd10812cee0f086ee96730b0c4164b378e06210259ac07509f92cce18d884296631bf441f4b2f94f21bf453e4b2d864e2a0a595ca830662293a594cacd0dfa2b42593cab30a762ada592cb2315060c9c5344b23862a0c6c5354b2196422c1c58786f716312c865908b010dfa2c12590c6f90e062c3258fcb1f16422b1429d8ac89643150429b8ad8963f2b4c571853515f9) (ReplayFast.packedGroup 6 0x14a2460c65d0cce19a400281a71182283c4914ef9848a0aaa77bc2c31d113bd60a8832507893bce08c85c69de310bc3794eef94422212776c44d0e913bae4038483101d3ba650a8a249dcf113433b87bf0e913b963a98749045e1e026e8c7b31a9127be1aa8dd093b327bc4ec4ee396c6210a770c1b5043d275e16a894b940e252a478ca1713ad239673f879d005223c450888e510ea1d843af801c9dbf089c1404edd89622b1276dc77500413b66082887691df23bc0144ed78bf2227a76ac26b04d20bba769c3970bb6221a768ca15140523ae00e89b511d53b3e2ef8ecd89621432765c7550d793b263ac88749d8f167c5634ec591a22552761c2b101120c4c1798d870a253b0661a89989d7f359475eccb51bdd3aee74a87e2918b23140024b69851e250600e8b69128125c64ff89709d73015c16b4eb7902a35da4b7ca1112dd266e503899b0a1d3ad63ab8ace9d67107c2894eb1808e042403e4eaf830206fa756ca210fc93aae2cf88729d53022451c4ea796c620fa752c8d11449285650b8a1516a51afe0e686690da51ae635c881b0d7d3a8e3cb88829d43064c16a4e9f905e218a74ec60311453a6e417871b10bd3746417885e939b37444e64e9989622b1a74bc7e51d2b21d4749cc3513d13a461bb810b16e525d650789749d1f1a5434d866108213a36436874a9d1719743c686d29d13078418149d1940e27443694e878e0a35ba742c1e706153a0e09d813f17893a0650c8e7f8b6221da73ec3971cf717a44434d578cf6355a5efcbdf13a139e6218847f091a202273bc3b1176939d613c82389ce72e4c16a4e1587be3852738c8a510b939be29a8d6a9cdb1be44208bf50da939ae173811500f539a61d38097060927d64fa88169ccf06b435b4e658f76398e1da889c9cc30ff42294e5f8e2e1afa72ec4bd0a9a13ea72dc3bb0c1a227a4a6c1a1129a36a272cc13b0a61100e2c985950806114a72bc65d0cbe2c2a477ca0f11dd25364a682d49cab0fdc2294cd5902e33542864e539146226c1d188be93bf283c4ef4e518052023c47a89e11215393e2cc8371105939360588d5c9c970ac45c14e498eb621ca723c28d0fd1391637b86929c870b0c1854991940e2642720cb4909b538fe3f18e3d9a3e27a271dc53d1af538e65a386949393281c4e4490f940e243a71bc8a910c138d61b585989c670e3c7154e31916631c2717c35b10c531964598c649c5b0f144a982f09c570ac443b830f1c5328644ab82f08e8f1d1c1bb4e27801210b405285309293280c50b89490562345a712c2bb106e20b2711c1a105b138861358be6933b143436889d31339387e5fc88829c3b364c4414e1b83b61bb270ccc371081385e3c187489c2b0f441814e138ce23846437882c9c1f1c3437649ed93de27b2706c83f1c17330426d4ddf9bbe1432704c4510ea1381e25e85289c071d5c7014e0581120c646bb838f1b0e0bc2267c0070016133a701c65f0d2938061788b9105dd23ce47980289bff30e441f4cd399a637ba6fec0fd01c137ee6e188429bf30ecc44f4df78746227a6fac6f5107d37ce31789bf938226fa6f8c76310f937be3ac88729bdb002407a8d5297472e8c3984deb9056113c5b083750b3137a620a86b50dc2101a6f3c7630d25379664682d4932f143446dc8db132d378e1b487509bc30c6c61d4ddf994a26e26eec1c905e5376e3c688829bb32cdc3b18d209baf2f4c5094dd590ee06846e9ca1f12a20b52510ca211ba3288c4f34dcf8fa61d226e6cdbd1959372e03a80d89b9336f44434dc790e6371665a88829b87166c61c4dc19a4221026dfcc39108136f651088db91b635fa6ddc6291b7321dc6dbcc35137536d61a480d69b671e1433286d09b630ac416b4daf85620b526d6c3890fca1e0c44e4dab8136308a6d4c1a117991d0e3a183769b4f15546364da58a8220fa6d1c677167136863aa86929b3f15045984d9d8a8635ea6cdc05f05b136660e486d2983f072440b86d3183e27d26cbc38f195a0bbc6caca2712af281c4ab4d93944e364650389d09b1f08dc3a84d8d8a8a017c68e88449b1719dc3a44d898a8a0ccc4214d87933e27044ad4d85819a031c02a4d83800e00243404d818746227266ac999142e27d24c7ccd5131d31d6337882c940b31d45024d7f942621da653cca71ab935f60d082dc9327072414681fa929f02240a8850f132e236c4dc862891af264c46b894f05ad35ee0a886289af332945004d778112143a6bac98d0112236c4cb850e9acf359c16b4d73880a11426b8c2bd105935be14687e49adb1e0c4044d6b8952136a6b4c5cb0c4d359e65289469acb1e1c4414d6386d620b26b0c347060d357e1a7885e9abb12a426e4147828e18b266cccd90d29356e5ca8694968b205c5a288449ab3079c3794d5783ce1bba6aac4530b1d354e229859892d31a0441648d991b225a26a8c4530b2d353e3cb86d09a9b17544414d4b895216ac5a484dc9a9321ac44e4d479a462d1e5a389c89a8b054419783ca9a871be441f4d418f2e1b4a69fc1f7078534f625988c28ebb197c3ae840f0d2534ee1c78d3985de2f7c4ab4b798cbe1d5c3818692918b284446248c7918e10345bc4b6d96da00a269bc2b105e134d63cb8cbc9a6705241c683c89a63017416b4c4780be311a697c3b3113934b60e186d291c7238c00e4d2b8b92)) (q (ReplayFast.packedGroup 6 0x2d7a01ec4b5007a143a815c41509ed40a60908628a04f13142aa8fc2a04b12bc02d84dc98a3179c6284cab8bce32ac6484fff8bb23ffa80dc8ef20362d2a811c6770de5408653e878d14f1407e53d878714f940760a88a30a037238c20588c4a033198c33088c4a02f17547f750158cde19c457b90138f2e2be2808cafb0f0e2be2256cfd11a4e12b425788c4a01f102435d500d905e19bc7c9842d176d306e4aa8a2505e2221c0408c1aa01712a457248d791ae3572804c8f7138a1a52803c5551f09401616282c70019400e2178030a003098413481f8881712b420584da92130bc476a890901213ffe23786269ffb15044214ffb8f1a2a9a7fccaa51f961c5c3c68aaa9fef2c143c38b029feb197c56f4fd786ae3f5a7f9c71710bd3fc663582d6845b19fc1168e8c9fdf12a42874fed895223ea7f5c06105ad3f9633787731fc93fa633887770d793f9e3378fe58e161ada3b2c765092e1f8a7f1c1a10d353f86032890311e53f7e2438e549fbb094c0dd4d1d9a3a210a7edc6670cd22d327ecc7ab0dd53f5e2aa88609fab1c3438b8fd395ee1e3457d4fd18b5a16a45b544d785b2204426b86969803017c6008d269f9f11a42234fcd895a12bc4614fcb954a1c345534d278a86349a7e4c5c901022f127e3c4b911913f1625e854f1f87026c295466b8cd63f0625b89a29f7f071c0e28b4c9f7b153c27b4fbb9c3e21027dcc32b10853ede35d86b504aa06ea7dac28d07853ece04d83049f6325d44b64faf851a35127d6c1c91a813eae24484509f5325f44714f7f8a6a12a45138a2b132232a47bf88fa9f4f07ac7d2c00b02fe2eda7d1cab70a6a2ac27d0cbe111053e7e63e8ef51f3b23645164f9b8e1a2aea7ccc6650f2e268c7cbca2511053e5624684309f2719bc38686ea9f23130420a84069f1f19bc35a4f8d88fe127a7c5c065119624127c4c71110bd3e1e2ad8f85869221827c1c8310ab63df27c0caf515b6172c5744f7f937e14341f886269eef104c002897287e30fc423584dd09b6016c22d8f769efb0d5c4304f7b8692217a7bcc65d0cc63dca7bbc41312da25d44618669084d242648488f29eeb268c5124f718cc6198432e8d5d00b63dc27b9c4711ee3109c002897a9edf16a47b6c40f09b53dae53985cb14e13da65648ac70b962b127b3c4b10a1d3d967b28331064e29327b2ca51065629aa7b1cf63063e0cac5344f63949a0c545274f619ec23d8c57385df15b13d8e2e785d515ad3d8657f8ae50b962bca114c2290e9d3d7e27e83f50a593d7657e859f15e13d6e3058f598c1a00c27abca510e0a2aaa7aac2371d213d4e24b849516d93d4661b8d228a2702242894f4f95261d6c5474f4d827203da7a5c13302cd3d2613c827d03213d1e0f286f29e8b08dc76d874a9e873b6c3a44f418916121c2034f3f827a02aa79ec1510c5535063328d409e772be42cf8aec9e7302942964f319e623cde58b875b16113cd658b8b1b16223cce3c2872e9e632c5c7958b089e5f395c796c75b0d253cae32f86929e533c54589875b16093c9e24787d31e4b00ac3094f238cfe0afc4164f21898219f44164f1f827a029a713cac1156e151c51b4d4b9c4e352a78ec13d01593c6e33c86ea97372e6c57c4f198e0a1c245834f179e2e293c18c8a2e9e2f0cbc18b8a329e2b1d643b18b029e272bd42a38a409e232bd42cf8ae89e1f28f40448a8a9c4f389c56c853f147d3c36005818d1e1711443a94f098cfa19fc0064f079e0a170c27b4f0589fa045c27b4f0385823c06261882c9dff02841824ef9848a1d2a713c53b0a8e28ea6f6c3f71dc927fe41c8007058227fa6f4c76314ed352e57e8ae30a7a2922285c50b05e533fe35e89f5830227d2511c7091081285e518834914d1284637b8a5e941f2a3c1a48a40940f15ec2de89f7004127fe03789fd85ce094c0de49fb883213da4fcc44f080d27de3a4824b0ea527d612381ba92a7254c1e149f3833e2f324f0c8351bd1253637d894c93b719e467f49c18a6a352a4dac4c71c4d26b64388dec92c309b477c401d92c20072002c961000924a64b0892891c325844704029936a00a2474c9e111d123364f088cc91972784465498193c2260225dc9ff097523264ff88c8924f27fc493490993fe2422481c9ff120526a650889da934b28444d6497f942225fa49dca11127524965088924920328444804939941e24e2495ca0f125523ee50388fa8087281c02149a3942e27d24cfca17134923de51188f682fb288c0be496b9446268a476c96b11d9244e4b58912931727044d449219382267a40bc9fd102d23f64fd881691f727dc40b48f793e6205a47ac9f9102d12ee4c584ba82fb24840be404391f6010a476c8fd008500a647b802891d323d4014401d91da0072473c8e700392336474801c800b233400248cb91960012464c8c900092ec633f886f17612f0e1898bc29d2321bc7484de98cf237a25bac82f16e936361968d8c9bdb13346f64e6d8cba39b26f5c86d1bd531763328c5c9d171bdc74549ef8e3627ba742c2c51d09397e4178e5e9cd30d047344da98df636a2672c8ad19c9341633d8d0499b714ec66d4bab8cee2eaa5aac86d16a92eb633d8bac973320945cc4eaf90ce2dea72ec2471d5d32ce4338cb2978320c472e4b8790d62e1a11ec23d17812d864368b609dfb1c6c74f4efb903a) (ReplayFast.packedGroup 6 0x1bb28f4c23506ed479e49381a6a3cb11dc36851e3986225928f0c2750e95477e49781d2a3bb08d43a951db84fe0ef28ecc235076a0dda8ebc59b0ca547561c782b1061e289c516894b12ae236416a8d3f05dd37262d185df1b91474e158830f071a0234178502d833a40b262ccc59108547461ac91cf8e2a218a8e6c40d1191472e4438c55218d472661b8b3291fb199447e51c7978632b28e2c05f0b56323664682d6a3871c741ad51c190c2217438d835a9aeb12ac29c8d290bbe35d289ec1c9227946fe02f9170a37b07ac37951bb81e632fc2c951b9940630d48b751b78f3a23ba8dac4850de539ce18a82b11ce621028d9c39705e204a444351b18eda3f8c8d7c46110e5254642188179af21442347c8fd102e268c60189511406137c16c868f108946b625f84fea357197466a51a98b6621ca610cc2105ad43ee2ae90faa34f0fa422243d387a6194a8d2c8231135468e43588a2a343175c814519f811a143a8cec4330a61466e1d688af0bfe227a701c7051c05466647b8a009893072418f8c491445465e454919590d637da60fc7850cca307a8c9c2730551464646c83c2a31f0f1408181011ab9463614583c29dab0a2476a87e4a31717cc44f5189872a3b544425187846a1d2a8c2c38f05dd460e3aa8ee2a3030c9c61d4d5b8e0e06846ad8840a2ff198433188c2a2fb086c10f826f055545ee1ac8860a2f334340168432a2ef0a348bac78d1d2d45ce32a88550ca145c616b894b229145be3aa8874a2db16cc5af4d67895214e402f8d671aed45ae29c8e04a2d30684382828d2256259c1e1516781b203540978168a2cb14d40a8898f1a51458e21886f2a2c30e8c454889ea2bf103c2068b5ea2bb23dc5094b7f8a6a12a46bb8b7f1a4d456e0a18dbaa2b320944158169025a45542c95157890e165a8aac13302d142de2a590b6a2a71ddc01051518392199c179808b1191453e00f877ea29b10842118b4ca2830ddc1299140a15712a429c90aaa29703b42cb5149943221d28a3c4b111f5451629e85d30a25450e2cd887ca283042c1c3513f8112292a89ec9cf0da544ee1bb8249070d44e60d08a66a26f09241bb513585622532131c26302ee088a899c837036e1ada898c28d0e121f9a897c323034244aa879c65b104e43cc3494e29871e0ac47148874a25b3a1c85ec9c713d1380e32f90bd1c0544ae4e4894b0d2a44a640982d4a24f04cc0b2512588b21042891d0bd0d25448640e8819223f2f3c2c9511d8cc60acc47d4b5d83362d7288dc3bb014d3f6633b8fd8a2331dbc43a4e958cc60acc4d1445d8ec6197437b878d08ba1b4446889ce88bb1d8c74a845c9d170cf4181445d8f1a3ba44418477110a3a2c09586f70cba1d8c3f188ef119e26144bd91190d26272c50d887308ba186c24c511988ee0f9c22d84250baa126288bcb6b22113a2e3c686f70ec6099c12f8e8b139a1f9288ac60b0f8e228a889c8a91fad44464578ed6a21f04d4052510d8cf2442e33d800ca21311dc883c12b16954416178826705e5440e0f083470435440602c82b505ad40de4599036a1ff2c5c5888b678cca2d9a87ec707108143ee0b180d8a1f3178c64850f78f561bb287ac52d0916326281ac557206943ce20484f6a1e3178c44150ef8bbe2b6a876c3f5082d43ae2558572a1d3011403c50e78a8a017c6928b9397260b5a872c5371fdd438e3818a5c82eb05d40d350e180b6232286fc8b51f054376418882f1595436e45a8be8a1b31d8c3f150d7906a432a86aca1312d615c2869c65f11f5345e1928d16a1a312a452a50cf89fa43361fa8418a19712fc2dc84faa1931c1470150c791f217aa862c3fd090a10c2701c1a11c05430e4418d650f1a2c2a860c5fb0bee00c285fcb79191f323c6b250bd939623d285dc795110942e60878658a16f12f427d50b58cbe23da859c787110942c646e800ea15f19944d150ad944a3592855c05f09bd42a636888110a19429e3888862a0ab0b1482a50a58ed621d2726cca9132239347f75047932232a44df8d5d208e3fba6dbcdb710e5428e1218874a1431d8443a509f865e05441e44ca1883e328284ec669038a1b4a84dc4f721330fdc20c5097a0a213fa84ac49708c61f8a849c65d162142462a784faa11f097c0fd508d92960b5a845c7690fc5422661a8954a10f20bc20b86bca10b322416b5083897a12fc7b0508180ae129c27e507f8966143283ecc35183541ee37a8862a0f3153483bc70d1d3d41d6254850ca0e725dc2124db5813615546da5071a0a22f02837c54d097e20c45e084f720a20fd4687859110da1214229505ba0b6163a836c7730d6941ae4818064a0d327d43a850678cb61b4a832c4cd058e20b2831cb150cbe2c1a830c2c520bf19fc416505da0a2165a82dc1390b2d054e0a9905991d2247a82bc1e90de541560f18302a0a72b7c65c8adca0a304240238078a09f11945b5504d832a0b62825c4c51f8527ce3b789f2a093127c4025047816218a2822c53b15c93b1e2d58ec6a08732d44435041959a1e345684f8790623e1a81fc65d0df61a5a4d7c5b7119a26ba81eca1d137e18a2611c54f184540ee5a38874a07300d425a850ea06f20bc38b8bec9847026c1828c23103e0b1416384f707ea003281ac34310622182819c057178140c62a6855b147540be5698b07097e20d427d502d832a))) (q (q (ReplayFast.packedGroup 6 0x4ec60c481eaa75f142c6bb4f8391523e0a9d6c3b306094eae0c081bca7530c5417982d7006a01929d3c379117d4e9611b874a97e713145f953a3a25e45229d0c1d906054e7e5c98840a73b001c03e539b871a0f129ccc76322694e5e0a89395878a0f2c12f8290a7271eb443388ad1b014e461968ee2a71f0ac4179538d856228644ab82f2a55f198c0b786948f534abc3d4538b801610c29c4c3a91a054e1e1d98302a70b268c4cc4cd98e06197c66c53838f4622141339366a703002403c537f97d23f5c052537d9b7a22129bdc5ab10e54de60048418a6ef216418253759b6e18a29b9c5d5095216ac68f850ca6e309041e5462f88ca117c317536f9176202a9b6c0a100a94dae2ed93698726221a9b3c65d0da54d960e08190a4730c9491c53638692029a745c2bb1d154d862628b38a02f14d480b535f866243f29aec38f0cba1bec0e48bdf0da54d6e5138ca91fdd4d660d08e72a6af3a9444253558f0e3bbe7778e8693a307244e8535386ea20b29a8c59f196e4d3e2e78caca69b0ff4219534b899220b29a4c8bd10b94d1e08183c4a68b1d649084ded882a37b29a1c887024e143a9a0c30d1dc5347e68f8998a67f12a4706533d8b6a21da99dc5a31b794ce68ea8caca66f0d24431507f851241fa99ac76b05161f92625c3b318954cce1d4889ea6632644997ca1923f14cb6386885ea6570ef4994c18706ed4c9e265882ca64b0c6402f82b118424c42991c795072a2212990c76b1dc54c7e20988c90072137a043c0870bd2143a628cca517ee314298ec4cd01ea21c42c9531b8eb23b8a98cc3910f46221298bc7630e06346a98aca27144a264461a84db198f21cc2048cc6a62721dc23dcc8723ed11b6236847b0fc54c461c78b82a61f113c2c74b3b8e1e2cea6d6cdad07854c3614683caa617246c0aa4cd98eae3362984c2e7008a39aa983c40108654c163ed83c6a607100421c4209861608241825301907e2e5434b4145828a0f1297fcc391a854bf63ad8694a5f7210c97cca0325ef30d48fc52f5819a01fa979c5a510f93b666318c351db20b72978c79725df36f444152ed930e126a975c5a31bdd4ba62558e0ca5cf1d8c68a4e418eb23902972c5a310e54b8e19482dca5c3257c1e252df8b5637ba96ec0f50b2d4b6e4f492d9986a37ba96bd2d309ed4b5627f92d387f61062968c9a312aa2e0a967c4b11eea48c2966c0ad01a14136159904ca5972fdc62752c98b2e0db43a852c788621baa962c0d901ae011405652c3a2de2022960c83900ea13ea95fc2a5100d4af638e834710bd4976433925ca5771d5c397450b902a142a95cc30724260c1295bc117082e002403d4d8f90de363a5b8cb7105cd4ad61bf92b387020082958c837057e19d417386b716e304545b852af919e27925b7c67f0e7209545b78e90a55b0b24955c2cb00194aa61da87c5114542ee12f90baa54f1c545fe50a997a632948544d298a7234a2951c4bd25454a9641786750d794a8e418854d09ed4a86266929f899600327e3c4b71f8d388608380f697cf267c2b890eb110e11d4092803701fa388207fc5770ae2049407f8be6a53b1c4c94dc1df0dd94a661d6889ea52f1f2494ac3ab11394a4e4548c4098b319cc33a800c8c3b4a4c43b861d0c323162949ca19143e316c46c88430c3e0f12948c88518aa487c1308b4aa40f481c15b88c893bb00744ee8770a51f1a24894528d80de01dc07b5157897e455c6874981888e260448c528b809e3c7a8d5c2b123554a26158830f05dd4a1e24b85a924d54a160a785ad0c514a0e4158303060e04ec0535281822a01e293fc78514f549f644f8f1f061541fe1458b6c87cf0f9c83f527b8fb60f2a256c05f02a2499492a80b9095a237c008527992da104a89ac311226949de08a84faa4eb177c44152738f061bca938c7631799441e2369106a4df00a449e823ca4db17a41c98888a4d717543134b5d881e10345ae52698a2211dc2874d2b8a1e34ac05b4197833e065c5af5267867e0e7477b526583360acc16c4cc19982137a931c0a3060940d645a9034a4c31c744188bd4a4bf21bc33b87c1230d49763de889ca4b71c1c4235259826a029a3f7c7ef0ca9495e3898c7ea4ab068c16e52538b961432928c6050a55493e65f84fea49b169c43b524b80be0b72924c0a30615491e02e82dca48b179c64851e1a3c207b2921d1ff108d478613e91e0a47f12c491f52418f2e221291fc5df0a1d48f60a880b6a47316ac91c523b92ce3bd291cd1c5102a349a91bc3b31a9148d64188557114e2182919c39316d948c62ef8886a45f12c42e5850ea45b16ac6b5522b9032227a881c715220548a604d85530a59489e2c79225891e1d22911c7c30c0e228a910c2dd056607d40d3521f8242048c443521d84e20aaa90dd1ff1085486645187f3113d48361a0920ca42f026c2a98c60a42b14dc421521384f607b2908c28d1d2d257e61a89648737257c1cd520f96c62102905c8ad2415483604d8c80a4170ea444e520996c62cf28f9c267241105e60bc91f2a41309741e15207857212bc4d15205806a2d7a901cc3523d934ae0a18d2aa403229463851ff8b5630e28fec08905e947ee29c8d76a3f3168c43b51f78956168c26e51f5833a0b528f9c16f05a947c616a823f847e0f0a476c05b11d947be3d688bea3db16ac43b51eb8e26) (ReplayFast.packedGroup 6 0x2bdaa5ec4a10cad52ee2fc886b1dae226c1db8bb50a5214bc26480a4a973369450589bf14022fdc5018c350baa12a429d85ab1a9a39fc3148d8d1ffe221c90f826b02a552de2d58e48a07b05242eb903c8fdf1fb43f753fb860e1bbc9fd86eca96b52cc29584bd099201eaa59c045014952c641486ef1e3652be13e81ea982b154460a54ad8b7e0082a55c2c7000e2f6419e804513f952a618d8e00a94f1e346a654a5903a20642dd8592a94700842dd80e90b25528638a86eca93f0284185549d835a3d22a4dc2c900195266015802f0862525e00480a6a92b1f2445147fd8ca61ff43285493821e0592a48c75914f5523e38586eca91b1e5c53d548b916e4afaa44cc351d55521e4958922a90b058c32b54838b5637faa40cd2314f551fe2fe947d8f72226aa3dc1c326cd027e04f800ca8f300c4682800ca8ef04ec02a54758b5636f2a39c80d100e124c3aa8db79b6e189aa38c80528df11f424f546d826a04ec1bb546b909e212432754698942193aa33c3b7113d51964398cb51959518e22e8a7ca8c3207c09e813f0609517e3048030a8bb0914153545b90a60872a2cce6500615066a0c8598a8af1544294545583d21bb2937cdc51c91096e2d58e49143627645d789ed143227243ad865f0d2a1f8c3f28171092a096c9375453827e206c37686eb091631da730c4851cc151462f48887024e1452a27ca25289b30d4691544b889e03b407a802116de0032a24c89d076a00c2a23c5f1006151163cb935ca8872fdc4b58887110615c413584751a2151067948874a87f1f24018543d8f7600c2796c65f1e5950ee12b81bea8731574670c35719c150de3dd94358f7250ce1db8030a86320cc5364d698a6a35a2a17c65d0b561d8ca15c4a928534574439541f861e0c8c5274e17903a206477d852b27ee385c9a6941ea847007c2e353f7913e4fec44d4e1790623b1c77d841f105e206440d88771432508c70b93ff091a4fdaa11cefb284312141fe8450a7ef2074295882f1e52508401880990eaa0204418899127ee1d8ca118ad09c2f20c4a0f8ec7103a213442488a9083e20bc419881f1032206c43e8a19139226446c88e170ef64fdca109429006212343a98e5d12c229b455d8da9285650b637b8abea857197436a81c3042e294aa14c52b027604d4451873b06ed508640c881b0f8a228c13b8752a7ef20c4763881d0a560204454882f1066206453b8aa528423f0c04c8a8f1c560e2445193f7284b1f140184e17906622a4a0f88311d8e21f450c8991142620742958081105e206470b8b0121ba29dc5528ae9284212ac7e18099151e0ac471588f7071219949fb8b03255200c270bd41f10623b1c20f88191036385aa11cd91132220c476388a91066206440d9423284a197437b86d11b661e0c451874907124fe453d8aa91c562a4aa13d4251599391632e8e44a84b29e457b8aa72472290aa11ca7d15f62aac91c8a46a4ff29f493f8a78a84320bc4198af514ee2a94520923921b93b1e7638ac90b462b9aa0fc81d1062507a70bcabf15761d8c32e86f710fa28646c88db30da2385c55e541f9032506a251d41b08fa128aa0ec41b283716642c79419821a171aa0bc0990a55263e2a18151131e349aa0ac11102d1504e0ee8302a47b017c192923ca823207c40d82351d21503e117940d822a0e1aa05c19b05a950261a38377030e07b2a03c13d27e550161dc8d2aa807182ca00c7c3113534ae3e2889c92b709fc3e74911856212a4044805f0a720c4c5c1895512b62ffc488892109ba166c6954c2198422e0a9fec8a710324ff476b53ff8eaa1d2479453fd903a20642a885f90a56226c77d93fb82762ed29fcc3bb077200c29fbc8190c16227c451884b091a3bea9fad1c5145d4fce13e8030a7e3028c29553ef9506471451953ed9d8e21ca9f5c96b21d6036c1bb53119486471455343f190220fc260fc6ff183d439e19690e6a4e30c649884d678562359a806c70d20193c364128f0c9e5f1ca47974e4b8626392a77fc6f724e11f361638efe8f971f2c01787cca40f204c9035169864645a29f4c7631d2d31263808c489c9b14e472653e78666439a714c30f1c51356e1958d5a9acf0c4c6b34ded87f637b2786c8291e193d7e2608f5ea577197c95d51c5864a47128fac32323e9308e25e8c229ee70fbc7b94f7987e63de26a7c6651a9d281e2be8a0693c313044f053c390664f0a5eec83317b927ce37d89f2a53b1edc94e522390da488a8ecc86f23b13d1e33d8f469e0720e47814e6590d639926c7c67f1b1d3b9e4368ee6a0471ef48114be5905e2f92892c3e922493e463398f90a69b12149a646a18d424b4a887c04b221d49660259258a487150492153e5929636ba9f1c541187539be2d58e6e9b5f0c3c6d753e18b3e36ea9efc2c910594f7625e882ca7b7173c2cf8626a7b30b5416e82b500c94f5e02c82d89d730ac475c4ccb99961f8a9eac2cb10594f4e2aa835110c54f4621886eea79f216c06853cd8baa3592665cccb13d54e1e1619386a7970aec04d833b060d4f260038078a78f0aec7359309000e4ae29e2c5d9189d411e50c904714394f0e38b8bdca78316ac6908ffca7731c6c41a93b8a38f0e3c8e353bf8bb232425c9cb9310854ef603a834d05cd4eee03a8564a773156c1ac8862a76f21ac41653b5871e4a229d9c2c31c25)) (q (ReplayFast.packedGroup 6 0x587613f82770e95586e7b1884096b7299c58e8a810656299c5888b1d16b62a62adbd5b715a958664e289cb17ee282444388411639427e46c909e8b2b04fc09b85918b22208c2ca5617904a0642b0acb27158141be8378332ac271bcc0c4882c9983330441f561181aa035c087807cac1f1994369560d95a212a4570560b959e199456654bfa97e296ab04c4c50a51581e34988732ba35744565560590d2181c2ca560393922ae4b00d5e12bff1a5c7978a7b03422982afecb151e5a2c1a822cb1d208a20fcafdcb951e6157e65818797160157de455864ea6df0a9c9b755f595ee2c3c5668a7915ba52e61e094b8abe7072470e55f1abc23ca455f8ac32186289caf7c9c90d262ae2af6d5eb08ba574eae98adaabd72bdc2ea8adcabd3299c5848b1115024e6454c55e796362b842ea8afaabcb19ec41655e396362c3470e8b12abc3395c58186651601577e57f8ad50a6a2b92aeed5dd15c95726ae48b18abbb2bfc7378ad4ab932c5456995c915f9576e57185d515f957665898a63160a2c6453e95d78cbe356a822caff208a2c72aead1c51481574e2ea8af4aba316ac57a55cf95962b545678ad1217e2b4aae6d0c914a9572eae595cd147214f456455cd8a6a14e451f55cb95b22b142a18a3aab9316ac72055c790e2570cae2c36722ad570e005841691a33ca446855c184f60ef2adfc135009602b266fc5a315d51d3e410871119bd1d363a788210e9956f606c8efd00293d164378f44a90b22dca4255bb8df24d9c5fa8840ab730b2c1bb55b78a8214dc57f85ef15c94c3e43684cb261d2e162668b84ab6b209c337852d0a56122c98355b3838e1e6c36955b185320e961d283e2a75f26644aa93aeab5f12fc8ab8e550b2d2e4e27f84f700ae14cc5c955ad9016201413682450e320a9a6b5cd6b09b612ac56b55ab9c322d4a683c10d1a0d56663de9598ab531d6439755a7986a3b22ad2c66f0dd61bcc38781eaab4719bc38795a1835a2edaacfc5290a5610bcacec0990061566e4b58a008c4b18941e5559990ce228aacbc83900ea5372acac0950a61564e337870f0dd9564613d81eaab1f025402a558d8dd62e1c801558b915a2272ac4c09306c144b686487572259561e09c82c32b0b0ddc1248238aabf1834305958303d2561441482c52abd56160f4830b2ac2149c7a35583858e00c40f4949eab031fb435b557f8b3a349a0b3c16707c555f60ee9386aaf725149ca557982a22d4c9ca557783ba0c2aabac4fd1e0a01e2ab9cf5b2ae30774184556f89fe02fc27b556d8c7218d427b556b806210a4a8855698776559e04b8308a3d71ecc8f55565885a0032ab1c0a32a2d5586aad949f2a2e4434aafd54d001955762a28a36aab70eec924555985860c0aaabc345002a0342aaac3af0061554e2179551875e0ec4018554fa7e61bba59dc66f16754bd602a811525e9553621686f2aa9719642fb84a0aa93045403f554781424432aa2c27110152e86247813f1741550e05084c90a6155063e087bf006154fe3da87b7006154f6406880504a20a9aa9dc92711cd54e630680a3077600ac74286e92a2214c4264800caa6f1ecc5c35191a322287aa9ac11102c954ce0f490030a613a764348e9caa6322fc44f550b8f76542aa97c21d04360934155552d90ce1f0c451552b85760ce4a095529821e5492a93c111023254962508650aa472ae40decd23157901ee735807b003e06f2a90c47f0861547e1538e78aa3b1564a5684faaa3720dc0d882e6aa3307a41dc8302aa2f1f1ca1f5515823213faa89c83703722dc435e55119eb6131c298464d802a0354067864d0abd468e1d991a2a94717d4a514cd5895233528dbc79f236d543e1a08c80902f14dc254881729b15436732889d2a171ee4018550983c20c1a1e0c53b0b5621dc2d585d51432284c50e8c5b17ee26fc90a8c7d078218a2692c5451a490e161c283830041541e5e09487822a0082948c1f70b25481668781f781da00820e9d1f307860b548f881f703a6521c0d346cf871e1b3c3339204a09f259c50c8a2707860f1443a887704824a44081904ea3af259c50c83c510ee050c8eb4c6b878631ac16a43338a9a381a190c321146a0c6c519432186660c8454151278cb2449c3275505a50607640065205861e0ac44428a27144a28b44a58957186a236417782f110ee21d48f882d702f204142329204aa0734cc7a94e1d8f2e38746a055018e1a3e4c3769421030e1d4a84fc28d213d3e563768f950ddd53fe45a8860846708cc01854fd9046469444e94fb827e17f41d58030a9f31f2444e54f783ce076439247ff8ffe194aa7ac823104e1d2ca79c2570f0153c61d9938711460c2c1a28f1ea9df197c691875b174553b625e8ab2a9d7208c41387c71146122c37954e9913a227c13c94e7891e00c2a72c7af0f6200c2a71d4e314ba1c0458054e38df21c1c52f51998952466490a4b5b8e0207245ad8840a9c3197437c86928b8318d42e054df8b7a0082a6ec4bd0a9e13f2a6dc3271679536629b883ea5fb197c97e54d784a606fa60bc4bd058621ac60b85f90a96028405188a30a521234018827929ab0ddca69c10b01ed53461a28fb2a99f0c9488054cd8cf20032a65c86d0e915326303945ea98f23145b582b323e9531644e93f30615530e0db883716e244caa60cb1b071e2aaaa5fca8d0392) (ReplayFast.packedGroup 6 0x5c3e09a8590a017402c56a522790da489ab86c0732a39489e2269226a44b21b42269224ae172a041938aae9ff73fec555570990da11342f8858eacfb3a349f9967cae0f2a74551922d153d5c169f98308ae07004c1af8214ae032b746bb8a42adef00c4b7b800c84831f9c12087e29f5f28e452a8faf15395bfe5648ad914ea311c51f567bacf62b8c5698539149159eeb3d8ac50a7e28e2b7ecaa7261a297ab7dc7ad11415be61ae80ceadef20ac0f1830aadeb022451f56f395f22d9c57b56f190563d2495056ef9af23fba6eecacd150e377452a56ed95b216ac562562bac562972b75c0311e8e0032b74c1cf01164532b73cd6714915b965478a93152e42fc54a56e38b562bdab67d6cf1595424e3a482790ea1379e58490931bcd5b865478a77062a0b5ab6fc1a903215b7601587d2adb7566433b8ee724ba182444890231d1a09d401856d9806258f60ee830306160d14b1e56d78f92077c37956af903e5abab6ac5ef1c0d5b4e547845d15295b4622e8aaaad9f2b4422e8accad9b122472a56cb8a5a5b26022800cad8f19fc1198e8cab130c2c181958900195b16415830b06060cec94556c3860600340f18030ad5f07a418556a995fa29242a18ad2ad4f2c8c5968a689e632c2458b8f31168e3922b00ca8f15263d3c79554e78a963182921c29d10154116567924315f1106eb5784cb07f6106c35596a89c9f393c3c687871615393e58687971625106e43896af29ce132cafd83fb07ea0fdc822841b0812107427794df1672393cb538871167209fc13d86f310e20e2495a960106ce17242cc4e4f899621c4b5c8e4ead8317c424856a786f60ef2b22d64506655a1e38b8418a08b5abc82286ab10e2132c1fd96a6a08b5abca7383fb07ea106c2cd84090dea411420e85b909ce3ca438f96872c2a346cae154e787f60fdc26588710ea258745a183730b3204fca73568789965a1c29455c3960e2c5432f95c2ad730ed4b56c60700614116b5783fb07ee21c420d841d29be5afc20e841b2d6a106c20e96af07ee0fd42dc8871099657ecb5c800b00121bd4b5682c3208a5af2b56c8bb2d5a0ef2b5cc4cb10e20ed4b5c803109025af2b5fc22f0ea15af61b38598ad77124401856b9876a0edc01886070f7212426f3cb091bce2c6ab5bcadf0baa2be2b5ac37b29bd57ee09f95faad674ab44164ff59fea2b6ab58c69f10592d6e54c8a8105622d6ab57c41b082e13bc20c869f097e5aa2b56c02f093e5512b55c8290cfe59c2b54c8712d4f0d8c41656a58c0658245da889aad470d8c9db56098c065822b50c8712c3a08bcb4fce8d0ea211343e9569d9872586ab4dcf651b7d5a661b98598ad2f04ec018569595261d6454a56939bde2aaab48c7592d1f1e149084e0d89523832b46c57b2996123c3e9568b8ea2092401056898b760082b43c13f0c0231dc018827f0de55a0e567968315a95a1653e8def14f55a0e9208accad030ce4b25567f84fe226ab3ec191001959ee2a285371475383629b8e0cacf3299458c9345155959d619d964a866f0aec19b567180aa0032b37cf651e2e2ab2aa2c27f2a8958b60f086f2abf700b409b8e550b31570e58392e716314cfe565933f160d106eae195fb10da106c34f961d2cde1054b1696752cd20032b37d66f027e57ec436841b0d3e5874b2c94e72ce159beafd96592cdd106e20d95fb21322e84b385677952a298c55591d514f957a6af48b1a8837106cafd967590da59ce1b38d0eac430c6c420441babf621b420d962106ca1d42b38c86d29961d3441383730b2d59be436858f0b22209c1b98750ac9f04dc00684cd0b2558ee950882cabf7570cafd88712c9e59b4b34964d2c760032b36c871170a4a7cb35c871170a59342c755fb90e200bc9508e552bf559a6018848725b9599e00692dd90e2133496e536190e24d82b32c17903a5598e58e95fd10813336b0a8cccacc321dc2d58acf1d922b42b2fc5310a521554887565dac6e2ac2b2dc5371561407e80f8a8087a70f541e9565987ee105ab20c52b2c825822b2bcafb15ee2be4546963914b55956b1b8a9caca71d6456f5651962e1d6458d564f805a39542ca4ccd999a587aa23caa924822a9a822c871075e0ecca2384bf208a20c441683fb001941162e4838908125914b0a9044ac9b0fdc006564b85760b9ab21c54b2c855236a468a78abfb2a6418a8a80866f0cdc4fe5045abfa4112b24c75b1dc5591e4598be8ac8b180401855fd910e289c4e48c5b107e57f2b21c52b1c0e00c4b20c0a108520032b16c02d2c5958fe1fa8430ac7b012c053563b899657ea8dec715237958e60e48b66965b2cb454b830f15592cb65918b2cac6f53645595619ac323cc44438a2718b62104afe5635909220b2b19c6072542163ab14c4a91c05572658f8ad315c612a4ae455c7932248e2ae1d5c72b8658b401888712c52570c43883672b5d580637a96010e3a3ca446996319d4a221a469cb091636234c7985601a26a221c6c98a271392580289acb0915022a645338b111e6e44d2b17c51d086158b609f81371a1e16444368e54ac570a3455256179042585ab14c67f2c39589e164827b2c4b08c40c85623876a50cab10c871104e57ee1b38596a6bf2c24afd935e9b2729745808b03151e49046c98faca6bf299c9af8aae908f3d8c423561f910e2214af3878d2bd5)))) (q (q (q (ReplayFast.packedGroup 6 0x127c46983f50836102437a856924861eec8aa84bb0e26585437981c303d213b499f904509ea2b4c5718afd1a46321c91644f59ea220fa276c713002a0fdc26588710b2e0fec20486f506d64ad49db935906ba13d427680d92cde2b0441f8a031402271c5ac8f2d15b62a3c5208a7701124e3a25dc8d307f612ec1b592b5107620b225dc8d32bc2490c3dd83e508121bd426896150e46008414a823b044e0a0495a81c303ba5e5cbdb96a7107e280c50089c716b25804158939f271e00d41588c63186a3b8c43b89a308ca04144738903097602249d448d387f61aacbc040c1af060fdc1fd88712592132c2cb80c12bfe03b4be087270812172479483fb07ea1bd4634887511a6284c5fb88832ede1e0cb1657c3962a2c1c58c8c8f1e555f0643883fb09961bd435584150e1e2ce401092b52f822c74adb95fd2ca23b8abe0c5c92f8229fc58a8a65152e2c646b291d506f62ab2be0c5c92c3628045fb837b2edf221cbdd8d65298157fe060978307ee0fec43892c90b92102437a95f12f060fdc43884cb2f6a165a060d78307ee0fec43892c90996416c2cb841b018257fc389870b10021fcc1fb84cb10e2165c1b6905b0dea31a445d85f100620a040f4976f15815ee654b838f15595d565528cad151d57fe1b5836d2f724ad437a840910021fcc20d8c692eaa5e5c2e488bb2bfe5ef42f880312f7f077414057b990e2132cb5857b794ee351c53d40c1a56a0302bb7d61916572cac18d831f14a15866420935f9406308e61a952281830304bc184cb07ee21c482d86f50b2e03b41fd92c92f6e1c4c20d8c2300621edc1b6836b002a17242048021083a31a4127880b0502127c31b81e90bde20b4adf835d09ea0354560966f2c324d7cb91976e98475ee4127802081834ad4060978307ee132c438859720b60fec96497b701da1724005841b08121bd43918ac329ae5e5cbdf8031093e184c14d880b0f064fcc7dd830d042a004c204841d18d2308cbde57bfaf720a8401057b98902123c40540c1af060fdc26588710b2e416cbdb85c90be217bc018978307ee0fec43892c90996165c076800b0012106c20486f50e465ee4a6b97972eaa030463497bc81830a6c37a81dd05021e0c3fa8fbb061a0c2410a970f0182031432c57bdaeaa5e5cb5388412c323eec50097770f2e2fdcbddcaa9195a2a4abdcc22700415ede43884cb2f6b0dacb5857b3af222b02964c4cb25915ec653e8afb15c22b44bba8a9516fe291abd7c8a51cc95eb672788832f57234451256b18d565ac2bd4ca9315be359c5225353a6a61d42bd2c8711b1e162cbb84747905221c42c58746af4721c4bd2858b2ee24aac1bb822f046a008408a800d2f4659a2bd3c11500a95e9643892c8aee30b24bb857a3827a0152bd0c609059603d48ec9668af3f2e64709579d94be1e5c53057559612351c58b55ffaf36280c4e395e12bfe5d52bcdcf6510815e667278882a4871eec4569242adcf5b9c5715797962a351c58357959e52483a87fc2c90dea5c440e194f706f65d34b53977b1082578c5048a0113a62fdc86190feae9b5d3454b577bad4e21045018a091402316c61a89d317ee5dec72788852eee583cbc9ca93071e2aa2bbdcb11162e5decb0757919eca3eeaba6cb152e9a2c62bb9d7732cd63f7cb33578f81ea0032bc6c0f306ed5e0e20c97832ee61aacbc682c91c255e36bb997830d564aac709578b90e22e140065359962a2c0c53d8a6126b22a4abc1d78308313ab66b287871d595e26245848f0de55e1e164867b2c4a5e160f28030af075dcc43886ab0d3e105cad780f5293620b2bc0c36b276d5dfe1588a952192293abbec2b1183d2e8e3ac8ba31d915deebbd8ec916355dee3c388812ef3413c55554c1a9822a52bbbcaa7071e2a4269acabb153634d45425775ae6a2b42bb9c4bf082d5db641588272ed9319e0768c66a61b2c4c554930d14c15dc611b83769b272a3c552838f1b255dbe41f8a03138e5804771838f154a1d6c554576d8062075cb12576b9396286ca204f2f8b562b3a6a3cd471e5d411658a8aa914c20cc48225755960e297455295f92ea95da601896251e9209bc40557678062078cb12533f963e2b6cae8933eaecb2b7452b8a9f15be51145445763959a295454e8acf288a2a1a9afd35f16395d8607985f50b215d7e50c8d9116cd5d767648b0caeb72c4458d8a67155e5d6658b96512d1d5d5e3c38a94ac4b5894018575586623eeaafbc5f32bed5d4e6c7800caea3532cba7d0930fa55d367648a191b22316c5b38b0f2c422a9ab87d70f014d3c960178f24abdb2b0c55f95ed2be15d2e0f48302ae935b2495c5747957e3644ba2d73b15095d0e6eb8deeae83475465e5227949a36645344dcf90da424c9138dceae7f215c1a49126ae7b0aec19e964b105a06144fe573b957a58e452957399f462acab9bd6e315995cd62d58afaae670d24182518b90d2229c8c5573190820cc4b94572f953a383454f572dac123a742468432ae57025c018572994ae536452a5727898a17bc2c75725860602f41855723946e14fc559572182060f2ab8fcadf15f248b4567571d891610cab8dc7590fc95c66a498652ae2f393c7dd57159f76220c1938a27153e2a7462d94d8ae271334b7b404b80960032a48d49114f9304e2628c12ae1f04f4b87571184920642aedd5db1639) (ReplayFast.packedGroup 6 0x1bd443b8a191436284c62d89ed17ee598cbb78885298223e40188227052a0a040e1977b2e9923e6442812b08ce124424987e70bd642ec47c4f2d90e20be420d871724324ad46a380c110e2596417c84170996166408685c70d3e00841fa800b0e321aac2cd841b0dea5aec9b081ef18d23cb43c188771432284c62d8bf72f36598cbdc8884abc729540e48a869e5b21c4265859901e63cb4af18edf00615aee6a380c10e32166c20486f518d25aecb72cae31eca5b6e6df8ae2ad772b047068ab0abe32c547068aceabdb583c55e55e3893a5b02796c803052e5aea6a3c2f901823cb46a3886909de12fc84c92d31ac61662796cd4710d23cb26a3d5e305f20304b6d90cd066616e46a3841b08121bd4af694df2dca57c2b6dc0c129be12fc17c841b082a21c4b00960381ea003416496b09a8f21c4af182f901821c5c86683330e3a4b4c2dc84ef097e166c20486f52db62ce463492b51586364cbb296031a8e28642ea8e4915f15b6eaf187172132030496996bf29bd5a1e4349218acdf31a4a9855f190e257c2af1c0c109ce12fc17c97d72bc643342945607a69a14a2b00c5992f6a44dc165964cabe3537c11795f1105219fcbc79136abff166c37a8719256a31a443b8a1918b65e6c56055f190e2537c3a885852f6d578e4388f2d882a12fcbc14d158e1a1072319c71708390be617c8d150bde3bcc060457994c62c3454a81c92bc50be606084e70c6620c468a86050c0617bcaff857b0afa15e42e4859b08121bd4b4390cd08324b4cb00852d001220b479695f10e2a0be463488bc85f321849bf82f9014a0d4479897812edd57c637a85c92be13c9e52a8acf15962a748968a6e9a2b3c9c20d8633231603047798f270c0e58fc20d86332bfe03042be85790b36102437a88312d0e345438a96db25a620b479482bd1a263f8c55c4d15abfe5a1c06094df083615fc2bd857d0b3644dc41496bf08121bd479495e11a2a2ae2793c0c11e4e3bcc7938f25018257fc319857d0af2537cb03966f2bde5f12b37c0c129be5b94b03c0c10afe15f420d97b69e4f3c9c06085b908393c9eaff8633018215ec2be85790b921a7c386966f1e4e3c943a496872c0e105ab43c0c10afe15f420d84152f9159be319870d0d3e57fc060857b0afa15e420d85b90b7617c42fa84172ea200c438d966eabff18cc20d9687114a57fab43c0c10c661c5c20e94df0e3a4b4c388857f0afa15e420d84090dea5a1c41885c90b362ce489b82bd1e6231a46a35687818218cc38b841d29be5a1cb72c22f16c1573e13c90bf84ea1bca469c6070c1253e4018463391a6030477988d32fa61724060859b08121bd42f985ef0c665b94ae795c31e62383456f8ae1217e2b6ab72c0c10c665f4cbe68ac10be616ec010857f0afa172420d86f5226e31a41bf97c105865a9cb8b8ac28c67234c20e80c10b760084aea82970c6a18cc40587190f0617cc2e486f518d20dfcbd98ac29a370aec41648d381825f3420a85b929be139cbe983fb07ea15fc2be85c90b36106c20486f5226e0b0c4698f290e3e1c9c68d960915865b94a3296d798d22a6a68dc5c92c2a13b4b6b94c889db3ca45618d1b09d9234e20d80c10afa15fca6f913705860af42dc84e72f9a1054be983f50b92102437a97d72c1231a4bde88bb11a55f668978a18afaf03042dc859b0dea5f56b0a8dff15815f4ebe680c116c25f461178bceaf9f08bca6f57cd8182106c20b857f0afa5f26a6f97b7af6a4aac89b57b5859208ac1bb5783a55a5ac2060d7830016132c060966aae0f0d24b8756ff8c02181401856018c0a5912af7c48f0fa157562f892438bea00c2060d7b72f060fdc26588710b2e03b482d924307f64ea4060841b08121bd463491552f92181c30180312c025ed4aea87152bc23ca443a95ef14315756bda83fb07ea102479486f52e721c8400a87c929f21bcc42a88572c6a07a496282af057a29b443a8a19139226447f197072dfe575456557c998d25edcbc183f7099621c42cb92430b920fec9d480c12c025f2420e57cb84ea0c0abe4c3fb0dea1aac386871b16722b0cbb797c7944e28946c88c352cc2595ab03c3fb0d561c6c59c9606af8b0fec1fa800b08121bd420a8831167246f4af65747951a16ac5434f2f9e5e2be2b03c3fb07ea002c8de8ac308121bd4bcc8a27144a272461a97471e525784b0357478dea5d1c7cd57c395a22b8454a8d67148d5edebc184cb07ee21c41fd93a9083603048c585972486172420486f52c025edc38d87152be15ede26583f710e2416c2f880312316165c076966f08395e067948a27144a272461a8fe32f022c127f1cfe31e5629eabc0cec9160559be1fd800b0d561c3459c87cb03de0084b16c227049e0a02b00c3fb1062358a7f1cf2b1fc62982affc8690c0e1824a1e889ca75321b4964524381821c5c20e978307ee132c438859707f6490c060533faf5e00c2921c83110e2358a6a3cd932c06289c6a397baa45b2acc822c539146d3cb6436909281835e0c26580c1001659aa3ffc7ff0ca1234e1fd83f50c02181424f80310f6e202c13786f289db2c545838b190eae5f0a25dca7b159e2aa457c923d14890306bc183f707f621c4265859720b60fd406086070062234c25d871f2dae1c9a25dd783099621c41fb859701da0fec96480c10c0617cc82d86070062)) (q (ReplayFast.packedGroup 6 0x20fc5018c350ace1af440e91bb00615c5eb4492908acf27d4746878317f60e24018856701e64db641583768acf00c4079936d0b265c5c779441b8ce21c6406084c5083614ccbd9822f13ea4a4435e94df2d12159abd9c4c52bce2d842198528a94b1ec411a8e8c88371c6406094a508355e0e2a99484a94b19c4af388350d7a27d474687b122165c5a20dc6f5107e28045fb84c50ce21c640609783294a106c35e819314da39cc54257838ce2159cbc186bc8acf1314af39791006203cc2cc934d1df614c404c8566af235874aff5783898a579c4fa8e8d0f6200c4bbdc0f32e5f3bcc2c954a5898a579ca5283892c3a2214018878302761d24b94d34d0a61529640f95ff006203cca5296e3a26e0082affc7b12821579e22687af29954db612994a2a3ff2b0c8ff80c10dea4db4b71883715821724aff85c91576579c500965cadc74db48ff85c90e321bd4b0188351582030437a85c92c0657feb0d95ff1575586e25f8533164e16e427b56039582550c50095e71575550eb9488412c6e0cac537536da3fe172438c80c10dea13142f786010c0a586c15e95432b2e389cb718b0f14ca2c5470e81c9152e580c07a806f26d95b8e41f8a03186a20dc2628cbf09fe01bc98b55438dea47fc2e485ef2a85586eaa188352c362c3c5328b151c3a070c0e48a9705864d8462c9555293d586e55d95ff1c4e2af43cb97911f7648347b155ff907e2804af3cbf72e5e220aaa1cac12053520c41f8a031402282c61a8bf7137e220c443826b249e1e5c5668af711ca5b8c814524f959e47b457c51ff958657fc8ff88350e32030492792b52a854eee27b93bb09fd550e56086f52c2a12fc41f8a031402282c61a8bf7194a26fcaa18a5f161629e4af58add15ee0cac62688830f3e239409391a10a1e166c40a8b92aa8712fcaf3858f08762af441f8a0311e219943cb872f0ec2550aaf3c83f140630d42cd94df10e608ec55e9543907e28045fb8a0913a6280c61a87971a9e3504920875f156e220c1338e7f222d493e95a8ac123fe12fc41a841b0e32030437a8f632c36280c631954314f22a44158977b1a1e2e14af3924eaef7166cb4e55e7906a537402b82d90326579a927c6f52c36280c61a8835097e0304828924eaa8712fc41a841b2c3628244e98a53157a3eb4542441ba6c219cc33a841b2a863162bb2d13729bd5d36477893f05255c5e687825329bd57d658f95f515822af441f8a0117ee1e5cb8b8ab2ae635b8c43b417d832a0acc0e2817ca3ff31a48ff56db84a60082b2ac4490061520e5588541156d47fe56086f50e3257fc8ff9483057a0304b2a8b852c05595637a871923fe370cb2a5483963e5b6c56a8b1d29062bfab6dd5f52db62c54aed87972f655b6eafa8f652f3628045fb96db2e2e5cbe3cb8abcae2f353455b56dbadda5b6a8ffd5ff0e32030437a84c52e2e2e142c78593269a03b48ff88371c6a579e62c86bca3ff14c429485670136579c56a8aff23fe598ab8bd5ff1de5570e7b2979b1402316c5fb95c2abff31a4aff8b850e320304b0082bd2c055956b989654ac0720dc62c882d0d7a132c0d8800cac031bd4b0183892c020b0c56195e7abce2b02b01cac11eca5e6c5008c5b17ee570c561560195862b0437a979b1412274caf396010386326ab00c30306160d8406380c30ffd579ebcd8a0117ee34d455e55c3a09e511a98bcc59105938d60dc80209a2b11240064c9b9576350455e469f89da1af2277cb0f14ca2c545568a7f152e475492044ed84a60e1a20dd34d1936003217cc4c50b3203d41158227001a10a435540c190e21abc20d80c11a2a12fc277870d25a620b484c82f91c69106e20d86af05f213b4acc886911465b343e394950d56105c25f869ea21703cc01846ab89961a7e01880f30b3113b6438869f21321aac25f86af05f2030434f90cd09ce14a42dc94df0b3610242cc80f52c0213b41fd910a89db1bd4b5f95c31e62585427695e7262e574ab00c6ab097e0be435780c10d3e433427385290b7213bc95a859b0dea1c4c56192d32c2a2ce46348dff14ca2bf45568ae3152e29fc8ea8caeabe3574cbaa46ab883a1a7e17c80c108361a7c25f94df0d561614b0046ab8d3e105425f82f92c06166234fc6af0e161c3c34f86ab05f203042cd84090dea596420b84cb07ea166408685c70042132c2cc8b392d7e03cc6a38ac12e2e0de4b0d8a03186a57c46f78abeae2f5cbc61c97309a8f14a42a989b48d5f351c357841cadf304bca5e562d802a5be247cca5715ba2b7c54481c92c1d1abe357869f1a8e0be4060841b10e223e4b169087231659642659418ad7721c44158583226d58b647c88711a8e0be4060859b0836102437a9659082e132c1fa8599021a171c79692b518d25aeaaf8d5f115bd3cb676b86452c1123e679688710d5e1a7c3558d4705f2030420d88f90e36421cb2c84cb07ea2ce42cc810d01e60084b5f810d00421bd463487cb001607bcb8b84912c5a00c2b8bc59b09262afc43b8a1b142627b45fb8a9b2eb6393c44287e3071e1d6454948f981822f3c6a380c10b36102437a92b518d223e4b5dcac114da5cbc70cc877064e386247cc41b01820be46a3801f0b8e596420b8f2d0d3e21c4b5f84cb2c0203cc63483f5256a185c355859b0ad2140c9b087250dea21dc47c8a191c9e316cb3148f98f96) (ReplayFast.packedGroup 6 0x1b42bf6c6290c4e487c47789850936103c22f8692afd7093c15357e9930a126abf3d1ed15455f966348a9cafc74ad45355001986a46bc919425fa002221412f826703f127e633e89f8afc317642ed8b4b1cfe2daabefc1c70f464d9abeec22f00414d1e50688d9140630d49a38876a35f30d44e3876d235e5382bedc46310e5368600e8b6b13122d2c24d921f0c591abe37a84091b421aba9d5c247275548ce99e9232afaf103c3b68692afa7513c4414fa99f52469abdecf5110815ee690f83c4af4704b4083c10702c95b9e1318736adcb068497e56b791e230d472497bd174d106e438841aaabb5574558569f961a3504589569ba29a1b42b0dd483107d580e01685f5080558064ec8a2896e320dc5b855f5812600325b8c6a916e1570e33386d0966b12fc59a4ccda3c233340f1969ea8b304342cc509796b6537c84b508f90823c765368315150933360c391e0866b0cac19a8a308d4b071c847469d82962db2277c6a70d5d106e37a841b0d3a1a9c35284ef1e3a454c95a945918d24d84161811915822b0c45c8755199a172443a8a191426316c5fb883f110658dcb0d9040999b03b42c887390e7e11340888e91094219541c48ccca8b3106c277875528b22c3c58c8b1d0f1a31a458e8c9b26ad516637a8c690eaa5a9c907536f910e220ca60878d2eed3c7620d84ef169f095c3be44ef88361a94353869d0ee61c643bc8bb918d21bd45a792b50b921d5427793611e3940bea6f91569e3b2f3c08a91ad2c062b0a277c4ef19363d949074c9baf722c725a7d2b5169d2d6ea6f8d0e89df2d6cae184ee969f03b437a81190b26343c26296012bea2b0a356d2b50cea19cc38c86f50d5a0e241d983a32c46181c0068b850b365a6c5878a65155a29fc54b97a310ed1ab690c86070c12236c339882918b203d489b83870232193622992dc8abf1c6420d868319364dbc40e881f106a1ab441b855f076a0ecc1db81f12f8200c4b5b8607169e06422afc0c10dea486430386090c9a157c0188e65046222b41bb80ed070d157e30386090abe236e45694588abf17cc301855f2c2a181c2e4838701da045408883770b2e08e4229827500123c7418580812dca550c57e902f0b56236c7f756e5adda5b9278ec55f0b923c74b1696e6af9b162cbb4c407001919362f986030abe181c21b86090b9244dc24f80f51d62162c203800d06f65d9cbb4835d1e3a1934b73d54314fe2a5cb73902eaa87550cbe4ca03186a21dcbe2cab10b562adabe0d66917095ade68a8030a6df4ad406086bd19361c6420d86f513ea094c0dd800705924dbc45588ad09da03b408a8377112a0ecc1db882d1a1e0d7425384c5015a58543268ac1157a20fc5018bff284e42bca1a8a83150e29a45469239146550d61588a6ca6df06ec4fa936f076a0e8c1b39623054e58143dc847d10154dbe0bf82c906ee03b407984ed26de00c430396b6a6df1eec14e82809a2b3454b194c9b8836326c41a943526dd5e8e0e48a1912ae4a22b8ac60728f950d6a1185f31156486444d8e6528695ade3dc88a09937030435e8c9b04a65c5264dc2532d1131365fb8c4d2bd64904b5b4567a366242220dc0c10836326c33897a30acd489626594ca8acf48942b357a38ce20b246c7823723fe113474681af00421f4c076961d2ee1159e95094cb0ace0032b8ad4df1de5489691297152c3a5d4609f8030ae2b4894ba8844f0b0e15ecbd1563ba3fe00322b3c2cb01ea5edc5c285992d42587422680210ace00c2a65c44f080e532c2469750a3ff363c11b8191089a3a3413e87d2a053113c0064c9b99362b0a65bccb71109326e95a841b01821bd464d881b104e19cc33a91ff0b925e645138c5b158240a441f961b0a6656d4b6484fca3ff20a47278c592f6e2e1488fc3890b364df2884c6730019326e8ff841b1c9e030437a910919360e244428a27144a316c61a8ac1107e447cb1d86bd035a5c545c2929f2e2f4a44b8ad4df2d12520ab1dc81d106a5c5ca41511f907e14cc0da86bd103a20d455e83670b2616642cd934d1df658dc6f78ad0a2131724bcc8a2718b62b0441f90290a6612fc41a84f70d7a06d4a6f50298b92393c81485ef14da31a4b8a4c9ba3fe030464d881f0d7a06d4415836b223d326e64d8ac0a1ff132c9484ce9a212098a64dd1ff193606b4356963a9937326c06086bd03ee46ea64dd1ff0836030437a81b521fe44dc35e80f501e620741b6837b049e33a400681c31c9e5f040ee80310892163c2cd8c9b10ed33a672787cb0dea0a04be08209060600c40068345089233a405357c1ad4e21045018a01186a2fdc44294c11d925e4a64dca191b22326abdec59b0876163abdbc0f5170a44dca6f936fad123bca959c10b0041442649d9108a3ff1c9420dc41b158546ee40e881f0b2644dc5e7441b9582106c8ff86710e32030437a91bb0b9219c4a5295e7256608bc4fa82370d7a07b440f97b7027e17d409e830b1ec65294af38fbb0f0600841be849f26dd5edeaf397b3a94a00c2959cb610ea2162c018813f2ee24aac1bb441b88362b022b3c13b0acd106e8ff86710182106c8ddc8370d7a06e49594567822e015220dd1ff0ce25294af3871901821bd420d91bb164e159c40e881f106a550c01880f30b265a2411791371d1a2fee1c4878317f5159e33886bd2c36159caa151bb8ce2))) (q (q (ReplayFast.packedGroup 6 0x3b45ad55e790d21ab267fc6712bcd281e25f85f30c0621a433887ad0ee61d2c5038835140a33fabb2c1b929be2812a2cc869089a1fcca2c8b54ad4f1134c085687a56a29fa27ac4f515811fce76d95e689eb2ae40de87f309ea17cc1d1968689eb5a9c0de87f3115a60c437a84f4ad4f5e8455e565d87463522a86c3b32a191fce95a96a7037a1fccc1897a10dea2af455c8f512cb95a9e0de97a1304216e455e97650be61bd441f88410a665a9cafb87f5234513d6b0a84f4b0431bd40de87f33066585441f97a126bd5d967a88ab88fe74ad43f956198afe5d923f9c1bd2c32180c45597a10dea1fcc58f883f14065ef441f8a03186a348c41f8a032ba230c2bdecf2f18611fce0de9619112a180c30486070fe65e840de872330422af455c86f52d4e5ef2c10c4bf10d20b0cb6c913706ee00c4a6f82750b2e6084a785619a56a5862c1ac6d505da23dab0cc1bd0dea1fcc8d196a72f425862c18c869098a60c2c19c4bf10d260c630198252e2a48643dd80310c0621a4b94c13b026e5ca42cc57a1af421dd476d87fb0ff206f4c1885f317f560c6bd081bd0f5a1fe4c1287550dea5854753582d876a60aebfe800caf8308bcc1757a1af8212fc0de8869305a537c94897a125921824902800ca59319f422792c8af8306f43d697c11a9260a61da9828af831eb4434982b2f820084076982f046a5324b4357c1915621a41da83b7112a4814b988ef32f820032c17ce8d10520ddac16c1bd30571eb41178e8d0e9a1134b1188690e8e4862c14c3b7304f21a4b8a8030b04b21a4301889a93f3132c4fc5823812a0032b4cc869112a5a62c10c00908a509764e989ed0f224d9c12e87e4b03f24ac47791d303a1607602d8b5c98af315c920581b8cba2f345ae869291c323844b9581986360e347005817a0a256bac0ac5470a8a2b22c09c073219554162629504b02327dc70c422d897e03d4165822cb01f095ca6f580d88ba2beaa82c4cb099a541238fc3151a6d106e11b8190837b06f420d871eb0131da4c02c5af10e55fd633f8190af6f476c77257b388ba2b42bc8c45d15c100ee01d8064ae2f0dfca6f571190365e42b81c2c92e2106f60de8ac28b8f045c2e3561b856219740d083111f5a135c4e755bb92aa0bbaac7d5af235955ee2548a8689af271c63184d71345503e6c193d4a77724e413153a199d21f340064f1d9566175455b450582064e520dec505037a106c6d0cab915765f4c55e4ce9858a4e82282cac10836141455c4a0590724eea357d34d1df51416bfa8abb0a0a06f43eb86f5256a1abc55b8ce91406280461a91af17ee446473f8a0499d329b441f88412c2a389c18683271e3a026c6408a9a940b238c55b8c911106221c3d1838911de0e5c1c98a8515360b0c19f8ce9107e28146d04ce9ac2a3ecc71346af9576197437a90011082280c50089c7186a46bc5fb86af223233a2800ca6d064e5b5a674c5b90c2e29b426881f50fae15a46488883110e1e0c3d1838919d214cc2ac883f146e283419688d92af65b5a674c4bf09ee13e440d881f1d2231a4a074505958206f420d92b515762ae432e87d70dea33a4a41961b140628245008a0b138e274c5fb89bf270632442828ab099d31bd48008a03141228044e98bf7270632446748886aaf721dc1c989af211f00a4081957aa09731a45354ce999d22ac2800d8052cb933a661a911920025b5a282d7c52fda2ada0dec1bd158108b6035958e837b106c55c904b045a1bd40de883f0a0a12fc2e488712e2d141620d95e10dea20fc11d86f5157a51344e78a250a0a392450d89d915761d6c3cb8d411a9e49049c18ce90e6114162b486191576353c920938308ee141409590c6a097106c55c822d0dea412c11685c9037a21c437a883f2cba1314b8b504b8b920dfc82581bd940630d40de504b907e5974299955d2096423a902c67f2bce5eca8dcc67d089e27da116c5c90dea08b43fc87fb0eea3b6c70c8bfb290646e441f4bfbad12044432a422d883608b455c4b85822e0082116d7f517f62e1455d85c91c320dfc11792050cfe0b2411696df18d256ea902c5c91c320dfc15084bf2e6221b400680f505965edc2cc837b04a6113445d849f10165514a729477076201ac0f997029c3321b49024b85897e1724b98886d0b72302cb848b8501e65ecc0064bfb8dea5fd42e48bfb290620fc5018c351412274c70c8a0117ee5cc44368ef3170a4a44c04980b846e0032c04c82b104e21b474687510f061634442980787120ddaa3bc2cb2f6e51dc018573190da19f422795e7294a1aaaa3dc0ed0b3138664369423261e2e1470c973115993866117800d0cfe0b2411696df0f0651ea5fdcabb10da1724bfa86f5256a3864b448021261e2e1494880ed104e1314b2e800d046e5dc45fd874a9c3321b42e4822f16c231a470c8b85001a19fc0d482c9045a0644addc78303860764b5395baaf6719fcbd94e198b363862b1bc86d104e1604b5f4e19ac6e2a7470c8a6eac6f21dc50c8c5b2c6e6016847883f242e5572bfbc9872fed5f4e3cb97d2b00703ccc00d13716b55ffe43680f505965edc62283770c0a08d401857fd8cfe0b247aa57fb85965edabfcca19209e48ce1c89232828f00745b589891696126c0a357f79696126c0a4862aafeb106c39157f383425fc608282dca40b537c90257ef88d6) (ReplayFast.packedGroup 6 0x21c4a3b561f90fe587aa78c86b29e14d563ab9354ae7f216cb9f4c2185623082735c4c51cd561fe003987e9a8f131c6a3555f8772557aac3c13f2b0d2dbe1648b6eae232064b8850ff90e243fac6ec8712ff558e637f9638ad5719f4b5548ed856a23b2c36c7d730d94ea622793a8aa0f2f3ca83540590ce5012a4fc2c7293d12b619284acaaf30c94abc58bb8ce662eabb2c4bf2ec95dbe43f976ea8ef03d4a3b55018cf65402c6dc7072745254e1878952a6a721bc9a94bfb803e2feab9fc3432e7d5cf6419973c9ca721ac72952cb8bce4b2a8e0c82f238143ce40d90f29957108c655588b8a6a622a735c81d1cd561fe163987eb09b1bdcc26425d8dee09726a3c42d1a8d58f6015963cac834a84b205643897a590aaafc7c92abd584e33d9612a2d712a48b554f5846e53d2ac3c02b2b0d54a608b9528a8971cfca254e17a7fa385a5b7c23716dd586637c9382a50f14d4943550d90d65432aa1c6712a85516630394588afb15f4b0c57df8df65f7a796c8691e591aae43886aa91a721a4469564f827e593ab52c8692d495aae41396aaae27132cb895767858a5d9ab12c2c92c49568e00595a2ab671994ad9529190de4a42aabd55701a5636643694a2a47b150c91e54b1801652c26b4c59d1ad152ae41994aa982f0ecc60b48ed895e23b25e8c83517a1604e2ac9812a55321b4954582d8f8a60b2c36c6c130d946ee40c91ba966b20e459a53a98cfa4ea2b5fc86f2d7d34564348d1482fb19a40be563390d258cab6ac54b2da959a6b34931cad7304fcb5c54fd915e53f2a83c2572a0d635e255957e9ab319ec6ac55b1867e56c2a4ec6752939500e4339402a09b0cac82658d583d2400a7a2c67f1e8962961df98a4b13717bcc4d586b906261aabb8c86f2ee12cb61668b2cade3209cb78562f891658baa8dc2bf2a35634e41c8a6ca34f11648d352b789e24ada710c12d1c414a2e291928ab1a30fdc2284bcf84ae2f3a0e5cb6b11c62d2c0e588c2b19f4254209588b80c216b446b462182921884c4558cd8bae632e0a4862883971e440e586d2b1931e3c5a558c787221e8c444560f8f36073cb0758c58baa3a8a67fc77319fd630e26684cb318206b400658c1904e132c5db5701ae022a42c5fc55510c5586eb0d8af6b17b203c775849e9d533aa45624c5782a2315ab8ac8691136227cb8a87bb2e5162ee3be86b4b1732afcc5bc6ff14a562d655591c5148d34f625a8d3ca56306c495858b39152217a610c05f06263082c58c55d314d62be2108a88b13b06dc1a792b1043e086c14d81f2988f017c29c89911296311cc4e82dca66f157499b58ad832636bac55ca33061e413c4ab88fb0d9e4a22083c655020e1642c54c86d0ce21dcc834c6b50d6e596483458a786b22192c52d893063228c2c4fca4b148a627c82758a3849a203ac50c1b1176d627e33288fab13b064c807589b898a1544295945710d2229c9fb5899916a15741ab8864984b20cc61251d792ae475ac4bc833067a217a5c1c4a90cba268c4aa8b8315096256152821d043e05fca6b5893861e0c4c51a5891932229b454d9239146d5ca643484c52e5200c2c06caf515ee603457f57b3af662b2ac47c8fb209d6226192805f211b42348275283955e62245404e6b85761334265928330ba39aac46c6fb25f9622e8a6850cb11347145254c87990e48e2a22caf515fe296c5518af9288a2a32b0dcaf515922bfc53a8a5b15f22a3437d961ab10f2b6c5388a9f14ae44b456f588594ee29347438a6ab10721840678560b08f002426698470b31620619e93c6b0ff028495c50bd962e1d5c74390bd1799540ea818e46b0fb0c441948a32a68b2a7c9a28ade92a7254c944587b916a15740b18357297a00b49625879818213dac3bc4c50b26163c9a6965eb0eb619455c587384f607cac38cb050f1a2c22b6ec02d2db961be12b86bcb0db393c3c28b16b0d712fc2dc855709ed01c61a8855d00e2057cade586981560152c33cf1d2f8a371ac32cac330c7117455f533391524cca75ecb0516062bd4ae88adb1d7a4f32c30c55d1f09617e2dd807cb0bb05fc00650d1a1a2295ac2dc33d10663c8c15d973d105a4ae433e96c8b0b300240525857a91a2a02c2acabd0f2e2b0aafcd5f91611614e567879715a9614629b8ad0b09f0c74179581d89ba24a6030981c834b24a40d24581904e160477243ad875a00c2a15c5ab28553fb67f68ae2b09b0a243c893e8b0972a745358d9b1469612652a8a5b149a294491e8a2eb08f1224229584595f205445225843836e5a02c20cafb15a22aac53e923d148d60fe554831b152560f65468a8714d2349c519583b94ee197453c58398676029ac1bc48d09125da2c19c02d00561f3ac18c8af2665579e2a980a49ddb21a43e18eec9fd306d47f44f338cca3ccaaa1c8350b7a537c8a98fe9048e3a32954c44d13ed281e6eb93668d5b04c409d80d689eb13d4560455f90d25c5227ac4f50e3206f437a86ad0c0617cc2af92b52a85157e0de85f30c061c642778869097e20d450395e70abe1de45dc94df1e0a46b403985648d5b13d40de8869255260c435695e70abe1facb1188a0abcf579c0de5831837a13d443492a92e2a1ab60de88690ff21ab2954c8690ce21eb43b992a92e621d2c67f82370062608643483b730235fec00646ad8d5a157abd0c7791772)) (q (ReplayFast.packedGroup 6 0x16ac4c889c9095214d42d6902523555fb6438802b0c1203ccbfd9771001a5e4622786aaae6f21c43e28235305a19f4b99c44f0ea55b3e4388607244611343e18bb1254258cc2cc94230f020dcc3a6544f8dee197436886d30eca108cc0f896c9bcf143481c914c8ecb1bdc32e86d10eca10842084621b01a379cb6785ab0c422c04ae9987125dd188655d845d0c425e426f3d80d16222b5480595df16122c6c2d587630dee21f450c89c91322379cc0e8efea8132c145818f29177e3cca8d5c7630dee606a494c9291b5d4576158915c938b508c3c048c78c125dea3f9c7f3321a27144638a7114de29d45358a8128ea32bc6a68a69291a0b0c22691ab1379231e559990d15862714a048ab908ce1f5c4638ab6937b21c422687af264e2ec400648c7895216ac29a8621154e21dc50c8a13132244745fb88c68c4314d42d5862128ea31f48d0812731fa26f2a04c7f3321a2b0c4e28871159a2b2c32e944f2fda11343d782c317624c9c00691ab9de64b724e2d90d10e246ac3098f25027204f409f8f6f138a29a45388a6f14ea29acc8b8a80938b64348d58f250c2604e409e813f023617244e252f1859644dca0680549edf0b0c18294090615271656189c52dda2b1456c8a9f10ee2864509899117ee48e46568a3b15120b0cb9949c58fae4bc455c84a92e6e12a432e8f6f2ee21884551926f311e2a32310c4a90b5614d43108cab28ea31f46a6826b138a328a978cacd1596197497897712fda623e161830506160d1c0f657ed953a2b24543990f056232bc1c7926f178616c451384b3096a252c7c551abb21a1fcc43891ab14e229bc53a8a6b150251d46578c7d1a9a29a41c48783291a0b0cc6e96e9affa4c9c0065205861e255c65491d325120bc4b74850ca35746ac559403f85620e3c187926f1da60bc44428c55007e24228d5d2050fe664345618ab909521f5c8d5973795ee2a9cb9b853510ee28645098991223a2fdc62888c7a04a31f41c888c6a3571f5c8d58ab6abbb221c44183890f065ff2937c2b1071e0c3cc4751ab8cba21c42d585d51ede1884a3a8c7d1a9a0e243c189c531ba5ff4541800d05864c9a4e2cc7d0baa12a429a8cab0cba0ac48d588fb11ee1b1c1ca89bd138a5fb2310c5d50a6a16ac25488771432284c50e8991195244745fb89bf204a631c31386210c5148163f9990d158621c45628acd15922b2c32e944f24de0b0c99395dd144a30d443a88770eaa166c98e800d240a08dc1d8978cabbb31f46a683890f066374c1553278cfa4c9a937cac51592175454e8a87321e0ac4657838f0b36289cb18931d261e23ec3aa800d094e5dec902524f95aa577c57f85ab15ca235c4c8894b2bba24a416a47f3956650c4c869911249e2b0c24385c908ce207440d87d710e249bc3f980ed2fa73bcc2cb526fabc24bc45668af7154e2c04b9b8b0b095249ba978d2f1289e3dbe7b799152fa62be2c8ac5ab10ee284cc8c8bf7318d513e5649853159e513c6a6591195666434927881d103651ec56187d72bc2119ca18881d10e2646c25499112bd62bdc5538b012e6e2c2c937d26f10ee1d6c3cf992114316446438881d323664447b7cf6f15456446a1892f110e22074c8d95e1322221dc5098c4d0722646455b59118b363cbc2c7879708762e92a3dc871089a51ec3f957d995aa2bfc8058a991e6e16ac1589428a49f643440f881d10e2493c3098f25027204f409f8ef306ee44dc2cb8387022a0154c88524fb21a50c440f881d0fae21c4bbd924f322a00c412c83af2be246ecb6c991f2dda2b7454f8adb15be295c43b875b0df65f62c8fd5e1323612a4c8f95eb15ee2a9c5809737161621dc937875b14321e74c90d42b223a0ad4463591fabc2647c978d5d32ba24bc4581591fb2322a8c57c8a5b0eb61bec9d15919895216ac29a8cab323a0acc15a88c71edf646455448c78baa14d42d584a910ee286450e8991137e3dbc73788c72fed647647b8d7eb2372b345648acb30a62b3c6a696b71449645640e881f2ef62c4456a8ae515fe00c48058b090b560ebcaf8865d23762c5c79b887713825b64a148a1905a6299c4e4988ca49f2074bbd9431322a00c4af88ab1156612a492782b115222a345499919a8ea6312af8c81d2e221dd47799290a49f578447b89a31426289443a95f10eb6493ac8bd475195d6456c868ac2b2272abc54c830f05622c245888a67226a25343aa9710aef721c4bbd5911b016114c0058238b017113cc05590f958a2b2454e8a8715aa36f4657590d90e2642ebd788a50abe517c45297af321350cc44f5907af222b6abd9d7b315a964162ae92c4b2075b445524cc78b562ffc61a8cc71cdd64060db92b131ff087c10d826f03e541b6338906cb1fb32a480b58fb94a258e454158f987726392c7bc6f71d0e27346cc4445a5761d742225571868a55c2c7ac875267a21dc85282db88ca0b6ac79c65d157163c632092c48d9f1b3c8c258a78e3a629ac4ac355312963be5528d1714812f3614d8bccb1db127c4064d2b875634aac75cd29149563a65258d771531639e1d598e5914a1eec44e58e389aa0b5ac70c3251465637e1ac8e9a9f170c3c6d782d703363e2a5e6c71d100d0b6e47188e71186249c02d82d705b60c8c0d345ad80c216b426e47678ece068c5e64be789562f9a472c79f11c945463349150a8ef) (ReplayFast.packedGroup 6 0x2afa463cb9f0c43468c54a43c98f061a0c43887850c42231c53d867123b253248ec88711146226c1db8031089a0f22463c78f0f2216ac3c18c971322255c654853523a639bc15885ab061e235c02d988b11e625c446385c911460e2494481cd20361dac8c6895f10f9231e29a83e70826118c6db46218f0a1e0c41788710c4229ec53486710d970b0c1d990652dd118862d585350952325c4c89239204a325c654878f0f221e0c310850f0b92468c54246219ca20524c6681271376270c61a88d9260a21f22d4cab104b600445618783105e21c43d087a30086523481086710ee661c43a4874b1686602c95684cd1c25010e2ea85ab0a6a21dc8b28a19142628744c88ca917ee26fc8129017195a633472840119562096c0088a19144e010c55185ab1a9a2abc26c8aa9321a5a4a26cc8710ce20a24b1186070f86113444d83c997621d4c9509698851347640fed2232079010e0088a2714322ac412d804310e207f457f88751dda623a0fec82f10e249b44418885248a17241c4838f07222a345a582c32ff621dc43a933d0b3611943aa8b6b04761d8487f8af9001a384c6c7858d2ee1038e1ad885e81730e2c14483c881075cd443b40439562004450c91ec80232a6c5368ab7118e004437f8a53156212a465485351322231c00886f51a2e096c417868310e2020c1ac80431586175480b850d0102108454282c317de0c14c6181dd03b20e241d88b391c2631343398abd137200347cc9287006659a4159859b1eee136a021c53509520ac418780431585020e5588d171969010e65489570baa4614365850c80232adc55888c71a2e096c2b484d90d0600442548535132216b46c881fb126a010c529808306460a3484e85a90172038c5b284de83f71084ae140e391ba238c007819d03f902e66c8894b0d06361420998fd12e60ad48fa801c81073644529909d051a0c8c2548ca90a6a264449a868309b640946c28df31186232c0a488dd1216003c04781fb24d23efa021c4a90a6a26442d68d9112ae1a0c15891d30d7e020c2d4804309be016cc8882b101c6299a041c4a90a6a26446c884db204a3614c7e8497212a64444f88a67137e49aa008c53513223644487805f064a0544694923d215602e42d480831b0a631c00844d984b62ac425488c70fae345c470862081c717541c792048087364435f84a91b0a13642098f7712da022c021891501c5238638d8957105e22f47bd8ac30d9e2a12310c1f50a6a36444878991105e1a0c310805f064a054469490ab017216a46c280118022238420946218a6a364465489570952292c2ea90170a1a020421184210c4228cc69691aa9a2f345c5364df3918625b47bb98cf092e37cc4f84d17918e096c5588d17156d3bb63aa87591dda2be268bc7d7132214d42d58e6f0812345c37a98b9095220bc438991506b2642c833591599522644254882f321660f416183b3068e46ac182808118b23fbc2e498dcb217252c1588daf03261aec32d88fa9a2f14d44c885ab204a39bc6c88d171c023614c7ec6831eee427452958c7a13a3dda6c2c42107da1b4268bc4090a6a264481284a9105e21c438d8d8506b2345c833ca8505860eccc6183051672024c62c4d858e3636444c8882f1a2e60f41a393872356070c8334d179b2232a44ab894b23a636bc0c986bb0cb61b443698be308422e32463d8c7118e2ac412d88712e6e345c6c2988fb2162bea6c2c9912e6e48e47378409311e62e437a882f1b09623e438990b148d5cde4389736918f2adc55888c7311d61c6417871720d9231e438973704b661c46c88ab1105e231cc7e8afb0e2e22947bd98a9297e57b2c7ec9911cde1024c7e8abeb223364484e89570392474c36b928907164532c7ec82f0e2e361673888a50abe217cc7e8827105219cc33a800d01ea3612c7ec8710d761ad47db89f51772588c164969b81da0dda463c25b30e22ac441795cb2d362bec51f87172f5e2294192855f188e00c441388c6ad3736444c8882f0b5648e47379025148e28bc20487172f5e229484e906d0abe291401886652b66046cb4d5871b0e2631e558988f156d1b3e158830f0d9e49bac47c5ab10ee284c5fb8d4d158532d64c88cb49a5b196c6964cb58b5648e465a8a4ab0e32ac412d88711a2e5cdec858a7ca8cf1824a334d179a2e637c4528abe9a2f252c417973715f628fc4528d17257a0ac454657378e362644254882f0b5648e47378a470812229483692bd148a60f43329505856223ea8d5c871235549fe52a8323150e578c15891849a5b34b45f751ab96720d1ca824db7892e16bc6db4eed8ce2476477689c0a07b5fb40184e018ed2125c2d78e3e829b053431447f39ea6053c1e5462185620e3c1878e00895b2644487894b0959096e3f9862114f229c45378a7514d629dc53e845d15025cdc12d49c19bce00c212dca7914fa1bdc2d5853514f65a1493f903d04b518863f989c10c4132d643b8cb51a99379e1db97ec93831fcc2b48ab123562b6c5528af52ba22c1425485352e6e3ca4581887d1c8228646f389c0ae6f5b3ca044de7960a2c0c7648a1b143a27644df98cd1bcd5026b1197ed00624766b9b82cb01ea47626f3cca916025784a0488fb004e174c1598de6a3571fcc55891ab1575607e8978a5ea3572afc3b191ab2291607601586092f2260828d5cab71566))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f4e41993d289a7134c16b5661953a28e418c8a86a6231c6c1a79900a60b62e455d4247848e5cdc9888ac3260a17249b78a25186a5984bd2cafb1d922be2982c0112e6e4c4498256e9986a5982988c2c300225ba42aa88bd048e131441793610ce619d400680f50142015474d92b9067a4c4408b807e9d370d1c74d56e9add25cda941c2b125055ba6b748247117a20bc42e86f50e362b0cbd285c92f8e2222bd2c01110e2131429496932ecf4d34a0c56e980225ba4b9bd87515755ba641793610ce619d4ada968d81420032793cf2715a142f65888aaf16122c6c5338b1730da1bdc89690bd1502064cc40541385860ebca094bdf96022c0c5ef8d4eabe72c3452f87571d0d570e18783171499517e5338b1730da44b2a25ca6915262a0c54a912d149d34de1878d36a6234c7496e860108a54a1e0da86b8a47b03d426292050142570a62bc38f18ad3ce65348a83151a48f4519488991125ddc4448ea32f2530ae5348a93152228cc7518c2b1b3533365538a512be62aa22d4ca9315062a542d48a4e91bb443c2cc4247a56a091c4708247002260342d58f3911ba19f433f800d2ffe03d462295512bd25a348d548dd9e72091cc0688710022131494388dd2dd20034164882d10a6333430086050062517c3aa89c526225544b614ccd859221c4008944b23fe33340e0942330ed512e43884c5138a164c2c780f3089a512c0184ccd846e21c46668d8f0e965564226827f0fa55ba600882471e7260342d597ff01ea3114aa895e929965a362e490e0a60b21c4a335287848e3ce4c06887100225a3494393050eaa271498896930c021814bb3969984aa0702b49c4c50a524d342c7531190e257a49889876ad1b091c46e8010a6231724988545f90e25874bd251ab9de64c7279cc8bd048e603400884c51e72206c414867d0cfe46ac00680f528be1554a65851f2b87552402a54cb90e20044a33cef330ed517e8bd935ba3da624450c50e19b7a4dba79cc247301a21c400884c521c2004c46e945f059220b479c8853109e519c9ad82370592001c43891ff1b1e1d2cc2e844d0fa652fe139821ca8cf4e840ec83af2a5d3ce600388710022131498289c528ce61dc300860508663ce2a33c237059213141a393a103b25544b6f86012521517e43884c5001a4a1cbff82cb01ea20b46228853109e5544a6b98fe91bb21c4262844f11ba27142cb93f581da4fbe12b8386a50f21c4262800d2ffe03d462284330a52181401894f32c39438645e8247301a21c4008855506b245ec40f928721c2333c982935b8eaa2714c3b85c915864c469bd8a1317ee4dba982c23710e213146c7874b089a4d343e9827f2f4a14a2667c09b199d4a1e43884c5089e23744e2930f0b2e416c758941501a6149c20e89f8a1c31314870800ca39b4734813522584a60702902c2c3204e0d248e6cfb30c0255428d5c87105864d841a393270cfe00343e680f501420ec4622916598ee0c1a870c09501ea14b462284329f331554262902701364d8430093070a59091e00884c5105e19c47099361055e22f41238acd153a29bc5688ad5150e1e341c7830f1a722214af18bc331be28e2123c82f117a00443389361098a384c1578f9915ee29d45518aff151a091c1c79889061e34e451f98df297d3e6641788bd0022131470982af0ce24d847cc90e12506459453c8a6b149a29f453498a523554596c5a93ef3126459498891ab8f1a07248338d38a2cb4fd452850e1898a20bc70982cb059219c44388555002a217400684ef089e101c9128dcf22a6044c07681170b32149c0684f99905e22f400884c51c260abcc6f92831f322a9c53c91c514853e66536867126c262d49f78f9920cf0e3c54d4f998f1a16ac9be4dcf8ce221c46e78f990b2d40f62269015a542165a7fcc85d06ae15827ead35b1d453efe4c88d28802331a40084f9981da454a756cdb7006137ce4c888fb09b60ae415b91cc9b6f21c4a334d85a40e239a696ce87289a27a268bc28d12bf257c6a24cff955261149864cb596022a9452e8b03194f1bfcb474b65876633a21e4c3c9162127c654e8acb15a22b54567935514a927969aa8a5a93872c045828b0914ba1bfc6c948899c9e2222485c4a9194d2386bd98acc91bb132c2278dcf2996424cb46941c91af1824c1048c78dfe4842366c01f0ef91b2e33882bd0362106a2d4c28d1d590f265578b1b162e2a64533965130da1bfcb1c89cd1add004695a801084b71c6c1a794c280232acc55d8ab104b620bc43880110f060f2453a824715fe16a457d97af114a2e7c2af945e8b532a8c3c188711dda1e443c78b9b10ea19c450c8a131296255c2d486cb151916a625482b1061e474c47b82d711e6199c33490e0848f1e0c41788710f1a3f543cb901515f62be43b98cff0d6e52943a4874b0062091c079980b00421334165977b027a5e9a1e4c25b00222ac41e48a6b0b52643426c8aab0f0a2aa22d4c5350f0612a4417868310e22abc2ea87a30f2e3fec7fc8aa90ce21dcc67f9871294a1d243a58cc7006210244cc811b301639bc2868033131a1b348a682b311ed0f2612d80110f062ac425485a910fe16ac1e49737118e0ac446e88d70ba6175c46789e50f4e1994c8e48dd84c209ac134895291af0ac42d585350952325c654850d0d9a23ea463c871118e181c30480312f5e) (ReplayFast.packedGroup 6 0x113cbcfd8dd0019098698e930f2f3e0984076858d22a65d4a130c0112f3e20ac9878417263a19c403488710c2e164422684a12f2262441c495c123b60ef411a961d254206443aa9153035a0444328855d15862a6c13088751e2e284c50f8bf711b25ee2c48c67110e25dc495a913706ee1cfc5ba5791aaa25e42c40c2470019385e35d82550d6901a60088cb51c2e5b4c03497c19586510465eca1317ee2a6c2c0ce4f197901a670b802d00561f4c00888712ec6609403497c10b0216ec256800d28ee4ad403f57c1aec603cc438859329ea593a034c011304a5d8c70b8cb52da600b401587d310e21574a92859b0b0212b4006947700d2015cb875525826200b4a92570f95363fa453656d395325b4c5484fe985620c3c6464e17802232d407988712e1e385c7f4988107122b0c72797c0b10303cc43898dd01520504323c6472c053fa60088cb52e1e00b401587d30236185cbb184171fd207c4c12838904c2003426682cb1c25098654d8f17158619c44388569059208dc95a874b03221d540c986a910ea28645098a1f12962fdc46c936f110a31541e1902104c236bc8638a87188e28cac12d76301e66374bc8d77100193fa6bb186710e362edc7f481ad2d125e2abb1c02b005a5e4270bc0112e1e03cc4388e171586393cbb183892f8322145128c35197e580abb1ccb501e621c4c6e8c59015205040ab976310565b8abb1c8710b2620b432582bd23815ca607988712c05385e016802b0fa603cc4388e1702ae04c48a997c100415c3e01680110aba056470b9467002a5c3c356813b06a20344a9489ad00f95c3e008855d005a0564a5e80f310e2637462c970f2e2b20ac89b96892c055c3e2ae9467002a21c42c98599105a091c2dd9659057a01f47db885701b1519e1ac8efc9c2f00b401587d301e621c433884a10ca216ecb449153045e5a84c174cb581e600ac43882c307623dbc1bb913731ba025cb44970f3016580a008c01128cd00fe7948cb516090046008803f0c06385c45297149c2f21a43018e172fda212cc12889f076a0ecc5da97632e5161de2cc83671d39582654e8e2b14dd519e008803f0c0621a4b049466afdb00b45c383b72fda60cab04c011007e180c43484c523462ce4bbd960930a71224a0d56098c0621a41d9889f23464fcc983938710b25822bb1c4890b8d518e53c8a8128c629dab30c01f0f01586ec298acca5eb0b2c07a92f4a7bf1554294535b9bae353a9a9c3131b3548161aa88b30e3a217a01fcc69007d459604d834922ca3eca643c1c914a1315e38e97a6848f19d49ef403f807e091c00884c518ae50c4419882f190e4814b0d8ac326a659842aa935aa6a75d8c86e5205a6a617243008605240a57c6c898030a40b6274af89890990f315c00892051536321ca185767875e57fa643cab1156e5f146435339901e201413982a6a47b101420085c69b9b373455c4c57a56a315a6e6cabb30aa294c9ae8a8498af315c5614c87990e28da62bcc5715622a6c5368ab730ee28da62bca9b1562373400892050aaa131491e8af7151a29d457c866518ad48f66e68011240a16ac91e85c91b7a5f1a91ec011240a5d9a6e6d3391562004491e988110e237342e49466a47b21c400882c3264e1314256923cb0ef16ac643523d858648f40065339802200fc90298770b9262746e68a9d14aa2a1c99c8a6eb16b0254296589d95462a3452d933914e9373654d85ab1b9a2a12c3bc0112ecf155443884c530ee5d9c2945845abfe5c448e6c389308900fe56192b5007d417e43b88751e5e1d6cae845c7898a597c2cc403fa39a171c123871d0022131482f803f0aaa0d64c5f94312cc22a745658acf150e348cc36c38f05620c3c83e5661abc22a1454d8c5785620e3c1878c1b186a318c4d198e310ed00fec40803f159a2a9c5488a4330da29e201fd881007e2a745678a39150e598462b403fb102622c0fa803f0021417e008905f26a617243008605313a624654e9891150d6276af88aa3151a6246018838f2e2261163aa9630abe316ac43b8a1317ee221c01883892bfd4d4e40d95f13121417e38e80112f4e611455880110e3a5e9cc40988b03ea00fe28185ab1b7a00fc54d44ad8592417a01fd2830cba12b401f4c87990e21da01fca31146621dc844803ea5072a3c520986d14ed4736558801126a620cc8e685c703ea2adcc459282b1231314a3d977b00614d4e95a8ab70022091c38e834710c6171c29991cd03ea2ac4941ca9b146e12b62d58a6d157212b464b51cd868e0b0c8e645c7848e1c74008882f0b8e5e9c9a98ad515fe2a64941801331394a0e9418a80af8f5f1cbbb8886b11f28e45e18a6ea6a70044123871d105e5e9c2e38013313a4d4cc22cacd154e5ddc5488a4330ea29e29a9c011048e1c7441797a70b8e004cc4e9353144e289451688d93089622e5588543146d611661a98453101532e262988aa6a7091c00893532995622e294852b269a23729a9c82f10e2131433898710ee65964a5293532dfe1662c40cac915462a3451f8a75071e61d61589888b08b21dcc2285ab153961164c89845071e16ac51c8ef514dd532ea6597c6b0db0ac48e25845950e28cc91c8a68af8f3a8cbdd54cb8b92532abd9cbb90d695e9e1ac98be8b8f20bc26282c3068e4d84a0986730cea003407a80a10f9a01541d885c72cd1)) (q (ReplayFast.packedGroup 6 0x62c400993110062529414d85c91ace46fc8ed95c1179a087410c8755061a064c6158813102a3f528dfc069002218c4b8788b10e2e62c400993110bea17c401894a52ea603b443891c10eaa46fa7eacfd5153a2a1c9378a6e9fab2a141588a3114f229c453d80890a723f528dfc5c9116262c46b380310536217442f8637061a203413c93f306ee086415781931855359e56a8ae515322a046b38a4a985730ac54e8a87071e623c6564c2b98565cc453891bf14755cc6b988a351ace29aab98c4a9071e45acc4f8a42a3830a6c45887173162203c31b91c0a94b1dcc33894a4ae1f01a438b801111625c3cb98849d2f8262a42dd96891772093c77558a9aa6a1952b98c01100d25c3c3189731256a62a2c61d31d0462089c87f800cb1535f04be1c7171162038abe0c7172f5322c42ae885caf2313b45dd573180225cc438b8871116262c400980312ea616ec0768402aea70a6c38b8bb900422f340da93f304315cc6c3887732e62105ab87c717002222c4016802b10ba5c3cb9487d50b76190c5dc8804ae1f61c4bb184168c6301a438b80111162618474d989710ba62a4b8785f10bea18c401883af2e125cee9459712ae1321c4b848b38ae1f004403488b11d36618438b8cb52e1e00bc24e953d0912041c2dd96891772203c1268e5f17760fec20b570f802201a465a88b130c2555443898dd2212029cb8948f986ae058cc82406998d201a231dc8b521b60e741a1863b07c65564137803080d3004403485f10b9221c447c859b0afe5a2456190e10586554489b57018ce208bc8a98750a0ab15748bd872110b923e603485c911f2415456192b52d875b4c470936f23fe289c51284a9186a29b415888fb31e62c04b60cb531619415647c80690b924154bd68ac2a0ab0b0c00880690be221c499395512d821d1c33f96669b9f308452548f9802201a42fa85c920aa004cb618dcf15622b0c7279799144e32a46c8970f26224c142bc88f9208a12a4542973b2e015c3e5619799144a30d4558970f29225f0c76497a8ae1f3a94bcc4dcf90e2373ab61d055002201a42fa85f12d864a2caa89712ad875b0c0088069058617c4438882d2e1319cc22992dd22115b0e33896c0a0ab004403485f50b921574b619467002a4c1482a8ac3111215e454d970918da0d44c785709944a30d453688751d925a548ea8a60a0ab15742fa85f110e23e141a4864101ae024c62c803116720ebc82a92a0ad87004403485f510e219c4b608dcfad86384c2568dcf059640a2b61c4cb099a16242c3800d1762476cbb856c1802201a42f8887105862ce483293270b125e42abdd57b151147fec838adc997b290c523845d148101a6634806896df385c010458d90e24c742c7970925221f2c0188b6f04a647fa21ad6892521096e227930f2d122f3cb5f406980d2096c21a96d32f825b4c65e84cb099a00342c691db29e9163626684cb2ee25ff42c687832ea61d54b4fcac310ea284c5fb88851cd75ddca60838f1cd532f643884ad0f960b2c07a97fb263a0e242cd92b52e1e015c02a8081158621dc50c8a1312ae2fdc5368d371ff622123e5c00d0cfa113c20e8ee513f260dc21b44358022096c0348cbd0f963ca45618e4f3186132c266800d31fa1334438969f0b1a160c21a569f85860ddc11881871ede4d8caac4435899610d426688271c9e164407696c32d82124c010825328825c0c50c8a1b038607646c889ed260a1f8cb4f58c3997a096c5618e4f318663f61c498e3af562212c61c871167232f412d940f15861f2c161806931c600340c7818b06ee0c2cc619558b1c7393c7948011080210142cc858f0b362afc4398a1b13da2a6cc7193051ade2ae4c318a5eb1c70d1cb6c83052d8249643249860997b0b0c12d8871264e098441384cd001a08dc65e83892aa21134ba987530eaa1e0c9ab8ac2b123640c5534e6b88ba2a9265ec4cd001a0044bb880ed0b1a5d4c9f78e8b067a07647358721266d098643882c3264e12b400680f52ff61664226955084b732f41c4825b0b3609846de8ac32eb7393c4424cbd8022096cb44859b04c221c4c6e96bb048e442400686732eb61c6c0da86b70eaa2b0c4398cbd15095d6e1e493051c9e5d6ca60979314a61d649088a9aaeb7631cb4a8cbd10ed4d6ebbb94c12f264d6c6f7425b84c201a4c488827094e096c1c492a12eb60ef4b1381b1035a2b0c72798c7110a59dcb4a8a270eb2255c5858aa90d9e29eabadc0112542132c413955106ce5d6ac63ce4f26ad5d6e2c8965908fa5d6c00f81af210e627695a93eeaeb700843be86b5022245ca12dd891099620ac98e826100d2627400698c701da132c413825b09da4fbc843425b9056209c12d81b1260a630427792a50eaa5d6cc8098e3161a2a44c7e8b0ab2032aac5418aa931fb32f476458e3a60a638c65e8874b1c72a548bb8a4eb18f21c42c8913706ee59640c0877d25496276265931d313a03b494f8021082e06bc12b92a4ad8720acb6196f731870d2492c589d90564c7443880110b220ddc95082310302061c0188f6f3182556423e80a7018645cac48d31d10e2442443882472cd6164c076858f263a01a400880ad001a19cc22490ff105a128470b82bd0e3645cc758801502ca157406a88570c9d442612391091671098600888710ce209842dd968922a658dcb5f96a1048e) (ReplayFast.packedGroup 6 0x21c4b0e96a131b20ef2b89cfe914f95b465888b1b155e2a645408a67051a07244a956c79b7a5d6ab4dd6311acd58de015802f254206b4bb65603ada22a9a7bac2b11ee956e67278e6b26f932d62fa8cb4aa8b1ad470b877ca7eb2a7c5418a3523f712a48fd51d7aeba2c2a8b7c6cd27dd45ae2fa98248c635a24229863099270b2c6494ced8592589443889f507af5a6c27642a3893a17c440682a307ae5a2432a464799da2ae2319c221050118c6438823106da40521f0c8b105465a2432a83e110bd01a6634806883672014151877e81c722c438e98953162004a034d2b501c606cc03480110c6221c445886330f6209e413f827d23ae4a42319c0e3036618c432385c90c660e241d782771586221c5138a2512ae30d48b78a8522d63734746865b2ec145ae5668a9d24fe29ba319c64701c600bc21b81b300d2004431888b122d618dc42e86f50c664a4431885c901c600ac0178069002221c445882c330c25ceca078f1f0616070c5618abd1c3a2aea8b5c64701c600bc21b81b300d2004431888b12b7218cc948802b005e21c445882c330c25ceca078f1f061609d4137837727ea202a319c871046a5514319982f01ea45aaadcc80d100a09b414b877f2a8b21c476d841d01da56e48b551d7858661841859173a4b20dda323c0e3036601a400886311162191c8b98389075e09dc5619545083a1fec5428dcd005e10dc015887100225b1c4fc874b001a196c98e864310c20c34bb08acd153a29bc8eb927eaa8b0ebc56197532a8945ce32386f501c600bc21b81b30c62637420e916b22e64a466e68ac2a2e701a4008863131ba038c015802f10e222c41619861014e5c4c18581c30fab2aecc2a8abd157257b4b5b89ce8c8f038c0178437036601a400886311162191c561841d0faa09c413d88071b9a3b6c3ba91730b7613349485173805600bc4fc8775001a070433f96248fab00443ea88b122e6190c42e5173a6da03b40108297185545aebfe89f900191f5601588b1101a0a5cb4497c08c8f00ac43888b1058661841d798dd014e0c2c13a826f06ee4fd440340e3a56a004403495d501c621c4458864722d61fd43f59603077a00b409887d522e6195cbb185bb2d12157403f9637095a51dc0065603802201a4aea80e322d61fd43c18647071222c4c308cb52e6200c28b5c647002201a431881b32baa038c8b583bd0262580c8b997a9049e5a22b01c1b30c6201a400895d501c645ac5618647077a04ec07988710ff6580c2cd96891b9a08bc3a5865b2d56015c5429761153a3fa4537576195662a6c53684a924dd580e0798871263a5d84b0185933016209c3a557a995860044458880b2ea75ea46e64647802201a431881b32baa038c43888b131ba5d4c3fa86472f825a24b5d9889158600c43d78dccb1130b0cc308b39014e0c2c0c581ecaea701a431881b32ea65fac0089889093a00c2c44c0112baa22c440597a92f87453c9f757c1b152157432757a997f63b6aba9c1b30c6201a400895d522d660948dfd1351b9b373454d516b802222c4c308cb52fd600c424e98a9179e202a071d2b5036601a400888b122d6038c0348011036645ac4588cb5237e0e24018849d2a7a1e0cb98c489020e166cb94d37d158546fe65a8871116263740538f6f006203b424e93ef070e093c407516b80d25ea40084b83893a3bac5e7864e8c8f00b4c1287d4836701a400888b10e3a62c400981b30be217d4018829b0c8e0d3c432821d0c6e09f4406464780d2004445892bd0e3a62c40d985c90be217d401880130c62191c1c491db179a1d546b38b83153a2a1c5378ea91c512e0e54291bf286a2a6c254916b148662ac5184647853617d42f8871d1162217431b880d101e4fcca518219059250ea0d9c01100d222c438e98b100264af4323802b05362e0c1a7821d043e57040eb81b331ba0034b87d68921fd2e0e0348647053600ac00888b10e3a62c400992bd0c622e0c1c491db2b822f3410c821d04aa0c34b44877f2e1e4a425c1c0690c8e0044458871d3162004c95e863110ba217c186972901da4fbc5c14ba5811228d25c1c29b005600bc00888b10e3a62c40098871179a203c3c187b127e6528c321821910560abc2c7819308762b0caf0973117062b3c5d28acaae632b7c5d28ada97072a1425488f7128e612c1c78b82ae535ca45e7936d90e2630c9b68592ae530a6c38e88b1179a203ca5186431731528e015802f10e209e49f98377043203b42764647a56a004403488b10e3a62c43238031093a62a42dd968905424fbc775464780d2004401686470faa1c7445897290b765a241508c2ba7de201a323c01100d2191c1c488b10e3a62c495e863110e25cc43ba94a3094e217c1868c2aae63004403486472ec6004403488b10e3a62c495e863110e2217442f830d2e620a8410682052d12528c98e97612c9e209c415980b03215cc6008838901e621c4458880f0c86164cb87c4a7185730ac6e7cad515ca2a646e78a8098572a146158acd153a2b2c53794a58cba49ba615cc2b237f2a7c5389875147530aea1a8b8397062a9c53c988914852e0e55c8b83146d191e07988b10e3a62c495e887131ba609405481410c8e2172318c01100d218c461591bf256a5f0a8e0c271101946fe00897c100d13f560058fb6985701a400886312e1e17d42f888b10e2e))) (q (q (ReplayFast.packedGroup 6 0x2c24ae98a8f1c0a2902754cb99105938e61a38ef69b431bbc9f986ea985710c45d6800c8b8f21c4008882f0cde1c3461584c526c2091c41682cb001a559437786eb0b8e52c40ef8489089e1f42615c0110e1a19bc6d08bdf196a20bc008870d1de630aa6d0c8bd31ba21c45e64d63a56a0d6a5e6c82f00221c3442f8be50cde15841a898df1ef6339c00584cb1f6e2f344164ce78cde10c40348bb6996b122424286ea985721c498e858f09966174c604bdf8dda12343774bcd882e58fca584069b0ba1bba008c069020e207443480110be6229c44d918b2c46098624496bc820f01a4c86801100d217cc1308869114e462c8b0989b20aa4ad408349f793d628646b78def14c1161679495e110fa38e401f4107876621a42f9889b076e0e24b1187c30912120c79481070b3616ec53681650cae21f42998a19132216141b38599094e13742c6c05f146d16165438ea92c110dc6c5298e084c30044034918b114e4ad4c14801100d217cc8c583b710d24584453889b04c21574b1187c30912120c083968905f2132c9508417035e45bc95242f98b3203d41b8931684c317cc8c583b3076a21a4453889b10ba1c6c27781f12c46120c327968904c2209c95081af2e05098624482470b3203d462c983680d331a4034425b81e604ec8dd406984c201a440e80110bde515c20f8551105e20cc40c9693269a166c2dd96890b320be407985852996096c67690bd0b19096e40c881d0b3203cc40d95b92f6e096a2c2c0691032004413085ef103a515c9a6859901e61544b49968905f216ec2cd841f105e409c0b28585116242f432b849d10a6163632395e110ee28646c88abb17061b422c2c0691032004413085ef103a515c9a6859901e61544b49968905f2166c20f852b105e50c440f881b0b0a0e24aa88bb5060259044fb81912dbe578479481930c8e16344398e4f1c722f7a2c2c8190bde2074a2b934d0b3203cc2a896930b3620bc419943104b63ca443c8a190b0a191c2c6803f2c061f568978a528b0b0d1c4298429274109866348c2b002216142fa85f10b920984034882f106650c43ea95d52be261146e647d5985600442c285f50be2172413088b100d220bc419871d19da004c018829b196a1f54ae091db04322f3412a877e8fab0a6c38e882f1066207ca5187d5229e2f3265ad5ff2e220e243aa969a985701a400885850b920984aea9767158620bc6d048538f9600c22c2c069105e20cc6b18585237e1614008806904c222c4419871d19da004c42983891b9e32d42cd85bb2d120a849be8783185532d6676871d1162207440c859301e65e8c1de95c10ca60a6ca2d485399da1c744588833103e46ec07980ed2f461f54018849d2f82195cb4488530542087c12a8eea8fab0a6ca518c2a8b0b004403482611ac6339c2c287d507123e642cd8cb515853e6624e802f1162207440c858f28d61224a9e4cb5a6fa2e0ec2a8aba8fab00440348261105e161440c8ce7005e5fac5c195590386358c323881d0fa92e0e458885110a62e0a2c2c069103e20bc0088cb500620ebcc6e91bb04c222c440e881b086e447c7cc97a324b2214c329830b0b0a078c20e9768a23f339c6b18011196a00c41d783492ab2070c034882f0c8e207440c87d499cf00440348cb504c222c4417881d10361c743e58ced0062127467380f52f46496432a8bef2d12076420e82a1306e2032673c81d1032164c2cc96890542339a7ccc81f237649641824d6384c201a440e881910360044a3d8435045e1dd4b888e8d0f062b0c01880f3304a447c2c94ced91621c74c5847cb868e504a2c6cb1116362abca2f8b0884b7207c40d91bb31ba03b412d93ef09da58ea130c069105e20cc00882610b9217c42fa8ac300625b0cbd683af103e504411a93f319260c2c18183491e3d0986034882f04c22b0caf08f291c9e631c54d8389071e21d48dd98dd2da628640798d910f960d1c2c69559083e070c36c8aba8f9700fcc318aba8b1b01a4417881f103a206c1a396d919d20034224841d080d09860088069105e20cc40f881d1032206c6b18f99247a63748b587cb0b1a5ff413093f319d93e667cc923da9e65a827ccd8dd22d61f2c2c682372ffa5a2413093f32dbd358e0088069105e20cc40f881d1032206c65a858d0b765a2411782612aa263749f784ed04b659f2130d689045e16ec22693ef0ea101a600880690bde15444388261116a3f5c86d94ca84c300440348d63256a09826b1c8710bde13142a8852b28ae22c4430934d0b323e64a6580c30cae12749838d629f3321c42f784c528ae4d342cc88b10aa24d847cc93072f46127432b50bda9ca3b6c3a64261802201a42f7935b10e21544b49859b04c242f41c496c72d3d42f603480110bde1314a2b935b10e21544b49859b04c256e47cc8f29269a166407a9463247a42f4982803f2c0621cc50c9865303d56e6b6995b92d3f2c44c328b08a47b4d841a38ce908020032130c01100d217bc43884c528ae4d342cc80f50aa25a4cb4482f926b612b4130800d2da648f45b087530eaa1e0cb4f535b898a21c412385ef28ae107c2a89693269a166c2dd96892e02166407a800d18b20fd49b08e170dea1c6c1e4935b2d8d324e4388c92aebb04c432b51c1a3b647041de575388ba4d7453145818b02580ab9dc6650e615cc637f8d6ead43) (ReplayFast.packedGroup 6 0x1246248963b27de4f3a248c3b122d50f3e0088d550022124438885831e3a002c682861f005a1ed46648bdf0dd6079ca9083bd11660f3c406461f8b06124400887112c7603cc30f8cb190e23bcc201461f9e3a124400887110b060e2443892b50f5608dc7a284a30dda1d2c00f80ed2c7655440e181db0eaa1dcc1d096a12242129c262861f15aa2bfc5578a8115322c24ae182b10b56493c658461fa6ca643ca098533214e0c3443996311432287c4ab88d9259a175430f83c5153d504e43996311432574c4c8894b12ae137426d92cd0baa2a245388929153d4b3655192cd15194d96b7688752c625d1c50c89570baa2a8c966d28914e93dd68ea88849e3b0044248871110e24a8478e87b5196a1bac2cc842b2f1d3c76248858300221c44bbd963a9dcf2a0458b8b090cbe5f6275ec71119e21ad410087ed10bd124600884911aab19e433d89e5a3560032248cd550b060e240088f1d13ca0e7424884c509463af438694129d7b004425184c5094e2f7c0bf83791dce2b0c4f897751e5e5d1c75e865f0f0e22147ba8a6c9dcf2074c6044a3889a517a248c58313ca0e7478e82c91aaa0e2443880112bca128c773882f1e524b344278ac3092210ec24285291d7a27c4bba8f2f0cbe1e1cadc449180221c5443882c92bca20bc9b286e50dc61242966c011196a163c2cc859b13e210bcb2f49f19e524b3456149e59e3a3554017802d0b060e2400883bd03ce506c5ef87150e1a4d94262945f1e522b0c4f88ebd259a5cd479785ab13ca2a8a966d2cd10e5517e3df8bb0a6cb0b24438945b0b1e1664a11837326c9506e24484851ab13c766aa802f0b06004478e839d2836122465a84852379506e950887128353b9e4388011089a3b9c41782f89e3b160c6aa8871254200bc01683bd167220bc8d594b09dcf3b9c22689c50b1d35560088d550cee26b4a2f4d558022580438687150b0659041c496bd1e522b0c6aa84c51e3a58c26aac00b10e20044a2d977b2f0e0704a118d54ad7b0044b00870d0e2a590416482372d4253d4371819104a64ad40e056a190e20044a2d977b00625e1cb4c925eac03160cb20800b002258ecbbd84c52c025a7e218936c9f6b2abc7da8a66ac030044b1d83a12aa20e2445e8011103a217c18684c500164ad467394f50f0610c43778bad038658044428a27144a255c61a969bacfa50d4177567dae8e21da673c00b000e339ab20d2a10b060d9c438972eac77368463b8bb50dd958a613f87d0ac032c6c5578a81153216a453355ffaeae512a2e3c5c7152556e63979601110939e613d86f28b0721c400885830e22637473c84c5221a3324adc82c91a0a579401880f3237539e62c198dd00221c44438910d2bfe00bc3da8bdf0dd610ac00682c92ffa076c0f3818706ee03b4634841f0e225fac73c875517722b0cb9c905f14262fdcb148ab726e74dcc5595629958a2b2454e8caf150d5826b9c97c509b957fe008871110e256e400582c91a0a00c40798377030e4f42af8c0a902d60502adcd8dd00221c4400684cb1de6553e438858f0b2603cc6d083fd001952c6a2f947b80224a84006941d16a310ac5a8545fa21a0042a09d4131585516e15e8ba8a827417c966ca1317ee45665598ab7157e4f3455e458398d2160a5cec1af0041160e00885831de61314438931d0b1e164c5ce842f28261224b2f8d5900192e7643884c5263a164c8868b9d106603b4079915909da5e1cab28529109e4db28acc4c510e2164c07680f3263a4c3c0068e0589da5e1a5cec82d16720b24ab2965e8b0721c400885830cf219ecc084953b14a34ea2e3ca7b15522c4cbc98a610b530a344a945839de6160c0168b9d237603b40b488331d62637440f881d0b8e21c400891592826163c2d4800d090a32d440a8bad247a213c702801525992e76779858310e2504c956882d094e4ad42d4c5c70022160c8ac8ac310e2504c98e800d255a16a4242859101da0084276905f2e06284c0f38bf7173916a65618ebd1e5200445d6923d19ee16a4a2d901f056221d450c88fb0cbe2af2a2dcf2930cd504e017802d099659542c745a995122a342ea85a8a6c329dc1588a8ea47b079c6ac8e8506061224b835159a63a1efc987982a8b073bcc2c1881f103a20ccbbd91bb01da05a4c6e94311036171c4388011247a163c7948ac300623af443a8a1909da2724bc3800d07fa4db49b0884f10a20054ba592c51c0a5dfc55e45838022637488685c722b227142cd98dd10e2504c7948ac310e6284c5fb858328b610c22c1cac31e52166c4398a1317ee21c4008858328b7132c59c8b9d9e3a5dba2c1c871255a003441690bd0b062e743e8541380224f3ec1293a1a4be00c29b6c6ef0dd609f43e8515990e2456421883fd0996163a8acc5c7247a637445e887100224d6c26590ff167220b42c9801f055e0af48ac80f32b7e3ac40189361002a52c470293cf31054d8638a81df0ddd4d6e4388011255a003441690bd0fa24db4b7880ed2db548f6c6e8011304a4c3c91e5317a23e5ff2952d54f2dd548f621891bfadd6447e3e08030a023404457f50d390e21bb40f281872f1a00c285ec8710de65bac0c3978c9c0b38147cccabd1dd72b0c3c38abe9c0b3c9c54d8abd1c0a2bec56c8a7514b658a457a4e05957a5ce45618abf310e2a142548caf1c0a434c5134e0595b6)) (q (ReplayFast.packedGroup 6 0x201412896890b1e19543278591103a15741f097a2849331a41244b1795b62a3c7258a40942b2b945408a991c96292a30fd6bb2d11092695a8011079e085c016802f1856285458b861f0e1a1c5437a84c5059209245cc81e7283616440768ce707120dcc0c881931e3b3f8c610901f1e523c7458d8aaf22d2299a78ecf292f5621d450c89c91e393f8e79498e316362abc9088a669f53621c5704ce783ce0b240039559247a11fcb9f4b9980220f3c10b802d005e30ac50a8b170492187c38687150592119c1de85c7244a06441b68591090a122437945c7859221c42b481c3030e0ddc07685c6962f5a24b5d83bd04a6079cb81461f942a207461582c900220f3c10b8249005e00b4438856917be070c0ed81e702fe061c1de837701da187c95a916f0d6d187e23392b50b8f33dc794887514262fdc50c8957070e08ec2e394c10c3e339c43a8a1b13b227b450c89c91e4e2c5c74b85b50b6658ac7d48fe28c3f21d45098bf719ce33dc30f94c1173258aca259067158528566348a14a17b26445598f759a5228da50ac87118560b2400895e5042e0f3c7ba8a150b1e11f4a354a15842e00447ba8715079e35544388c2b05925794417943128b609242cd9689045628549128190942b070c0f38a149eeb00441e782171aaa21c461582c92bca20bca18945b04922f7c65a81c303b6079c2c7859b142935562179456942b3ca450a88731432284c4ab8bf719ce171a615cc69002221c410b92a1079e0924615870d0ef603045a8800d2d66004438687150dea50c443897fb263a0e242cd8d5515863a1e6108f2910e6286450989c917ee3c746e7c1a114a5355679488731436284c4f68bf7101f22144078aae985700444388217254232d42cc80f5001a10ac203836b105a20bc20e480f9636299c7438b088c872b54c758ae4879b2b2c9b098ee849321c4251844d0f7e4aa495096890b1d085e1e788710022085c38888b11aaa0924003800b0592341401880f31aa62074262885f10ba157461584310dde355c0c38377079a358a124c011042e1c4495083cf1aaa26b4aa7859b001a5c3c124887128b622c41278bcf100e203c3c187b70c8600c4355885d01e60ff48dd86ef07120ec40f58ced26fa373a6aac71110e21eac7ec8491086a5c3c2628430892308bc3ba874a842f0f3c0088491042e002c6aa881d098a3dd445a8c412d3e1c3421890bd2f0e0de491250bd8592002c003802b07421f4485e4f759aaa131410b800b00223dd421884910e1a3ca438a82c9000e45acbc3802b0fa242f43798d590712070c43a8a1912ae4ad42e3c61f203e30842e38ac2a2d7355426282170016004421883cf09222074003817f04a61bccb44962926b53dd66aa8011098a085c00584912d3d171e2e387872bfe4a245554d55842e0b2400583cf092221c4008945b2bca20bc6a980f32f0e355438a92249e3b22146108e05a5fa2af26aac8710016354c079803103ca5e1c16495e5105e516cb1d90d304e63554129989903820d54009821c9aab002c43884530b1e16642dd80f31c09085e95083cf092200444d6800d0492085c1bd970e84935594a2b42178492085a5ccc873143627b43f28d5515850926008887128b612443868f290e2a1bd412482c306d62e642cc859b087621dc50d89ed13b23e6458bc61f29821f94b158ba72f262c5a124c011079e21c4a2d84a109221c3438a882d2c6a50c4427885128d652f4b4482491e3a21c47ba83772e96442a7bac3af026200c210bc491079e21c400892a126da26b4ab2800d2a9e0fd41fe96890d561664015963b1eea3fdc1bd83cf0b764a8400886ed0f0621c4a2d836b09da20b4a188217142a0c2c18183492931085e13994a3042e0d640094ff7905e385a7bad45b03d2077c2c1837b06d620b4a188f1d9f322852701cabf1aab1e1c55e4ce795862204bb74c219fee2c2250accf71e523c9c30f94c1310e3a5c254962b28960ac455e8e0314a5160e4178fb689230f3c0088491000e002c2c18a15098a10c48df8011079e12442c18a15098a1c346aa95510016001c1d094f50f064ad46104a159aaa0b2443884352bca58d442794bd026200c4bc3825524bd160e00883cf092235542c184c52c760ec41d08f1d0f06339c95a80112c76002c0038c208c3f187c5408a1514ed187e7ba8a1516362abc30f8a66942b22145128a152ced3dd65528b09151e3dd452e4c21826204ec1c4801118560054610855d2a4a617c0684c219b9e22145129677186a21d43b18acb15b629dc5478c211481339e00884c5103a339a78ec4c500164b1a6aad825262d160e248823705920f3c4388011086a579400f9431105e160c1c4963b074203cc2c9859b16e6094c3c1819103b635522c1d825279e0954bc34491a5420044248870d079e21c425085831e3a4c740188bcf24bd3c7688f800d089e3b922c1c435003e21c4a2d802b2ec645ac006947702620b2c03f96350aba195a248c3cf10e20044950843528b6007c2c1802b2ec645ac006947702760e8403f84910aaa31822c1c8712c7663749e7800d0eee113c01887c11dc9124600883cf254221c4a2d8435003e1244117976322d60034b2783890596166c4168b730f06160c9e84d55a6fa2c6c5578a671612187e3b191688b0720bca1881c326fa2c6c5578a9916121d8c944908910f9) (ReplayFast.packedGroup 6 0x18c61f0918b10e200442f988a70b1331e4b1143e190e2004410b83e10cf219ec33b858901e604fc5cc458987c2206c00885890e2218c44f88bdd91662fb24f8c9f10c621624008871107c219ec33c821717ba18048868031075e560a5eec6131e4a00342458481091e59a4378942303c20a9c5e6cbcf101127c631880110b121c441f08679042e17bc2f895d508621edc0f486f08c6300442c4871107c2209c40d82170c6227c44598bdd10be21741ab910d0ac2147c97a49f18c6200441f086770cf619e44148871221a03d4610802f0c773bcc326463198d2004410b85890e220f8440d85c7116217c48e086310062324c1368cf48c63004488683e08b1318c400883e10cde19dc10b85c91586417c5098bf70b122af2318c63100220f8441488271036085c2f785f1116a18ec620801511f202ac88680f500aa0de4aa4463180220f8410b8bcd0dbe44345f786310c025554a4f463180220f84318910d042e3c94b3483e1002219dc337859b13e130ae4ab8d3698430ef4ac2463180220f8433b86791052085c2f88bef221a21c407a8031075e324c89b863097df085c00883e10cde19dc5f74bcd87c2206c10b8c21179a122c309851d26912f36610801107c219dc33d86791052206c10b8871179a00bc247800d0de203d4ac283bd05f622f442f4c2180220f8433b867b0cf2085c2f785f108622f365e68c772c521bc25e6cbcd00621bc4006827519252f36af78279192600325ccc02b1acd27e668280308b13359455f43e198d2092610b85c910e20044124871107ae0f8400582c91a0a00c42fa860501e604fc09e83772ee2434c7428181030e1e0c377841f0b12207425392b513f22b545728aff2bbe3b9c66389990a1927e64418a25186a417c43a87551fcd16264388ef31aa10f86008821704921c441eb88712542516c1f087ab0922008407685890bea3c724e2ca892af614322c4d63b185600c21f0c01110e20924950945b042e0f842fa80f31c9600342c483fd1d0d16264388011042e09241f0802b01e604fcac2881f0c0a561c38892a128b617d42e486eb0dde3bcc3c181eb0b2e3f7c75e8ee71106289461a905e87c321c438892a128b60f5cb1d83e1001a00c41e78c9287c31c441eb8da1001200c41fa8fe3253a1edc31b88b10b065f0c40343d78916123c37542a395c2583428642498492085c4388011054620ac26584c50b120f5c1f0802b027e0ddcbb881870fa2458a1f0c03104620ddc13f84311e8d0f5e95082a38492085c2e488710022516c15182c92bca20bc1eb885107c203cc09f94612ee22e621f0c011042e0924438945b05460b24af2882f07ae1c54912978687af0b241eb802b01e604fcbb887d121a50f5e16488712c7600c4bc3823107ad0a8e008887128b6092410b82a30e1a2f341f08e79006203cc725800d089e416c4e2874901821b844fc43e1979a0044151870d10e2085c2e48f290ef603041f0958717310f860088715002a21c4a2d8249042e184c01883e10a3a559421685272d660b2c07a805510a2505408a80d700fd0f8600888710492085c2e495cf1842324c00684070b160f825e6c01105461c341248217179a490c73cd4f324bd2f3610b85f500220a8c3868871049217240188bcd0dca2e6459c8851075e55625e6c2a300221c343bd80c110e2092410b85c92b9e308464997cd17993086b148e78979b3ca41f0c37705860f8443a42a38492085c4388011054622f4610882f105a0b2c7f1860517993f8e30995651b4130861518249042e00446108fe30c263684b1d97ff2ac93f8e61082a310e2516c10b80f31e3b392c006844f1d0f3bcc82d4e4b827a04fc9784c218546092410b801126da30840158f25079e58ec6499564984321c4a2d8249042e1724018860501e6561c09f8ee72ede289461a8c211acf4ab4ac24c219e520ff48a1905a85470044438945b0492085c2f785f51b4258ec9218c2b079e3084649882f221200341fa8fb70d6a1d541514ce78aba519a151c5c919ce15741514ce7a8ce0a8a615c8710f8208d43a98c93205130860088249042e17d4b1d85ef10e200c41e78c9318420b0c59c974b26c65aba610c21717df17245ccc3e1288118de139826f0dd9171e31b863d10b90f865098bf72ede2b0a1e7c27504f21bb2151cd671d4a5dba124c21700225e24124802f005a21c441592a10b12079c99542498022085c247848b0dd61c547c9978908ce00bc016887128b6092425181e7077a171a124c01110e2085c245848f1f261bac2438ee50be200bc016877b01822d440068ef32cd1085e00883cf042e19e433d867704921c4445883e10546203e4d6800c854721c400687b505465fea1f0c8b110361c4442f86770cf619e41f088b10e2221c4016802f001a1ed424e97fb2a7a0ef417d82fd17dd09261e78011042e19dc33d86791052209c40d8249116a31041f08871002200b46aa800d01ea5fec98e839d0b760de400a987b00fe61a2124c011042e19dc12483e1935a4432124c3cf0022085c33b866f1e5219ec33c8827103621c4016802f001a03d4bfd931d0b320e241de859b0912121412486f50e2a1b7ca55880f07c221ca407cf1d203e3084743913887c3284c5fb8a1b13da3ca440742498de20bec42f864510c5085e1e788710022085c124871111621ed424e8cb5101a)))) (q (q (q (ReplayFast.packedGroup 6 0x2dc55b91d9150a629451b8ab314da05440fe4c43a3b221a446b800d006203d4621490db03a00c20fec089056238b41c481fc816f20c425f82bd06fe0d3c41694df2a5e215464984f680bb2aec13088a51e52229c54280b7314a29b455f8ab7056228dc5598abd1572054404487850dee38b48b88e0127d23aec1c6805d092a41fa05bc261114e22945428289157e2adc1bf94df069e22947948013106212fc51b8ab3157a2ae40a883190a7a02243c286f7289a24344e789e9016e2d9c3f2805703860a0c27d885504390a2613088a5114e3c5c55f92b51cc62a148b48a4315ee2b7453c828902a2022415883891c5945a65298a6d27322ae28b0c6072811450e4a68a529cc709844528abb1e522afc55e87851cc5434e38292e6a13f1bdc973502980624fcca5f4b358ab612fc960980f0ab620c41a88b350182218a7f1ca19186a32a49d785129e1320c4784426184c20a244348fe32d72226a7f1c7c32c453d2e2ad835a8d4342643a683d3a1321a843a94261897e21a41e98607113e098444d4f098ab645ea731d5e1157e2a1455c98f714a50f4e7568e6507a5324e35080c087a721a4731886904fe227c3018c930ab60f4c035883110ba45ec25f8f09105a12fc21b872109de13dc2bd8f9129353c2662c872087a720c442e84bf09fa0f4c89c4c9390d220c425f8f09105a00ac3c1827f27e609cc13c8c93113e180c21b82c31e953e0e41884150b06216caba4f4b802621a441884bf105a227c7a582bd059200347c1877b1fc60304aba885b29ae08527f1c0131f5f535c10c4f8390621c6c20a8ff731753d2e25f82bd059240a40068f91082a15ec7a54f0990d200ac3c1827f27e609e46498c590ef6059c44f8603105249f47848831002615f495a827304fe528c94080c123593d2e94084fe9e13316495a902887a720c425f885d09de13f20b3c8a902ce0f4c612c8690c0e31e21e9c8691152059c94b914282cf21a486981671f5e22a44348031075653a4649416790d2434c7848f4b07a63f8c7c188a910d2427c8b083ab053222743c18167001a19d43908c2482cf3d2c45488691f063ebc7f18f09213e45841d5889f0c064c0c44e82730f060f4c14c867302ce30966129028a2c322a43e78d809e133c247a543d38b72155c2f9918b07a648d28a1cfaf00613d2e41884bf10d220b416484bf1e9621a441893d4a2731dec0604c438c0e310a7a5c8691e96434e30391609e9721a47d78f831152427c7a58d2b0061427e7d788a910d24ccc1d483430c06227478f97049e973ebc7c18869213e0d5491a803105330d5445483ab0532227c1f181111e95427e4348fe31f5e3e0c4548031075600348c5889f113a180c3c18273086e059c6129029082a160a814d3052bc22ae47948a5315762a146cc8a6d139e271c6d44167906212fc3908f9109de15ec27f84f7022a216c0b34fe39f5e22a4434855f31ce00c27d7c8a910d2182494c4f478f824a6a792c4311b41357e4198d5e9e3b105c2c14c9590663252743c1e1068e4fec7444e4b996a0ff46d04d51885a4f7c4da407b80f627f2658d3f5153918c63e08752819f00441f080cf0c120edcacc918b094703cc304802d1961033e1f080cf114a5ebcc1340cf87c200442518631019e3a1c6a880092356181c7254e87876619ec0f39517270e1bb442b8d489aa30f8425180cf07660b0c43880111aa23a1c30380312a32215ca7c4d518946033c1f080111aa2181c01887c9001a07a473cc6790dd9128e1f08871002222a41d1916129f25ab2067c3e1002218c425186030c0e3b9c73c80ce9dcf002c01884310f923d1a067c3e10946180c0568011019e1c5400a870d0dea181c2e4863110e200c41da91d925420034a7c867910aa215ca2d96112f622af47648a191392252c77383cd879a29da773ce0514a6068453640cf87c2128c3038631002238bc0678e798012392e01891d90c7538be33d82c90062588c3e490d2819f0f84251860710e20044067866f001a4a846d0945b00622ecc1fa86ed03be160a5d4c3b529f1033e31883e10946180cb9c80ad0c0e1724438801100621f241da91d92542003478d8d490cf2107c1fe86ed28b6070c0ef80151c96033c7178ba928622b145438ec31471392e43897d2819f03b47588e4b22aa033a5d4cf291c5e50c443a8a192f8a42f2251c63107c221c40088d6723562ea438a870d1d0e19ec16480310f8e31e425188a310aa215cb1a8389098a02b495a8f29002a584455f97c51cf13a1e008870d0c6246ac88686312356004443883e11ace00c4438947a9acf0ed4a4a4ba98022354433d83e110e200c43e38bdf196a228c0bf8ba9105e630417c4ba98c62354401880110cf60f843e386eb085e21c4451838917be05fc0ed84a3196a0b246b388331752129c1b385910b363a1c1a882e700ae2ac47948b492c113a1e7948e869d7b2b247d78ad09d0f2afc73cc873143e2adc54d8a53213e28da6b3cd510062004433d83e10f8e1bac21780ad17be076c00a887111460e242518cb518f218c46b38e2f1cf203b47588e4b02d2033e42c80ce9cf33bcc2c84e4b81da3ac40b480d09c5f15847174d679e52005440e9431109621342c796110b362afc55e8873143227244ab8b17217a57326a8c3e110e200448868bef801a27c4b1d9495006127c63e3842b0dd5) (ReplayFast.packedGroup 6 0x537c10093b909fe47ac366807882cf016441886db2402059c84c805910d244e44698d6708321aae33c89f10d55234e0b380590c0e1824b1f92d30ef603046d046db90d201640288859184a36dc0b8d43f2891059e02c886902ce22942af87b31b6e51220b3c869097e20c402c8f8300a205c40b386db1ace234c27b84fd1e52166c02b8bef166a0d640358f1f03d6215c54d88d713ee1e0c73c800c97df12fc41886db11a613dc27e80570b36059c7948051061a05c402c886917de0d3c5cb41fd951a07f453a4b97972e2a125f7c35b28b601bc88648d380b221a46b3805110b238f236dc4bf1062016402881710db613dc27e805717de2cd479f96b911a53cfe2cd8f2900a20c3444a857d055e21f450c894b05ae29b25f7c4bf106213dca6f805902ce2fbc38a834f10ba55d444a8d83859615f25f7c37f06b51b6e304860710d2016442c94490f925322028c059106212fc43486db17de19bc3869077082a20b427395af00a200340c48bdf2c7e1bba5f7c4bf0db64264434883100b21f546c184e71f0659acb19963f17dd360e89c886297df21a425f883100b23e0c84c84e725ba53243e483b5001a234c42a8f1a93ff19e421847d5914a3e2236dc059106212fc4348f830db619bc3869077105a516c7fb885f0ab60b2c2c194df0faa2244ac98d150c12077c01846db97de181c304933f0db62fbc842883100b2181c3048d8310d212fc7c192351e7e516c4ff94cc9e7f05c479f86090c0e059c25f886920ba0b2c07a803100aa0ed4036913aa0bb21a425f883100b23e0c29986090b92059ca6483b529f2003442a86791c96425c82e84fea12f3ca42cd887d143228744e489bf157a425c5558afb1af6291a84bcab914a643245365085906212fc43084f7112a15f416582bd2ae9360e38a91cf10be224401881df29421bc433c962e993f1ecc5cf4bef82e21b6c0098c9f17de21a425f8059246a360ca2d8da393fe44326c1c869097e20c402c8f8302e2059c3ea8da31b051b6e91a817100b2059c41884bf0ab61b6c8e78f050c1200548aa92c49f070b24af24d83803e360ca6696a29b0721a46b388a30f8e360c0184f1f80b221a46b38e3d984a3ab25f7c05910d2359c91a8167106212fc38a885f114a54bc0ed8da3001a2fbc33c89f10b7a553a6d1c4bf00120b2c07a982101564c74275805497df21a4006867917de0edc6c1c0f32be1327e36d80591062429c8e792b5106212fc27e805709ee166c0b38f2902e22a6c5428f17172f29b40fec2b103f91b6e91a817100b2059c41884bf10d2156c59a90a7239e13dc27e8f29002a166c02b86db0d5a228c3c18b9711ae2aaa5cbca9b13ef33dc4fb89c91c7a2e5a36dce01258905c602c8831097e21a46d18869097e20c402c8c4302e20d241a3833d0db619bc8328f8300191b6e0b886db10d212fc41892d316711b6e19e834900b220c443483b305861b6c42c8c251b6e327c01846db897e13dcaba857d31b905c643484bf106201640b886da993f0ee4a7c417180b2156c83b817098870b14af24b9799ee2af43f298852c56432452946db87662ce4161867b060a546492c958482e3016441884bf0ab6429c431877b018213dc02c8831097e21a41d98b39058615f436d88a280b305c430183330a9a016441884bf10d20ecc59c84012e590986161857c82e3016441884bf04c205c2486c3b91145098643483b323b212b4911890c82e309840b84b8d864628ba3eac4bf212d13661628b9684c3016441884bf10d20ecc161910931ba181c2be970882e309844528059106212fc794877b02e2156c1a488630dea1c8406084f709fa166c035887d1432364426c91a3270e1e0c0e195ed157513663038609112a15ec21b803119d2077400683031052101a0b8c16704c2229454d8059106212fc434817114da13641a387d523460ecc161940f3066029c18247d58c0e182444a803103ba0c2418182c71e3d1366794803f10ea4c143ea8a1882e3016441884bf10d20aec19e882d1b0605c40c5800d080a13640ee94c92e2e163a26cc1ed04fa484c95c8f1f114505c619e82bb17b2446c181405980b2180c13088a52fda13642a68167106212fc43494cb2d262cd4116859b02e2091ca338c59001a20b420a82af29ba015c54d8a6d283e323246bd713152905c61998831219a537402b817089b320c425f886923b212b462141719e522a6c5428a6d00bb21f4158830f2109016602e84d91576098445288a700ba235c536816715362a1464f93b9157e43cc5598ab7157a0ac418786650f0a3b248b88ba3143228dc02c894b12ae32a447d808905aa474c88284b302e245340449145171a4e3a64fc261114a059c54d9305157e327c879c7591579327e529968f1579235e25f883110d2091c15e8b35105a19cc46b8c590156327a05bc4bf10d202da83fc9cd2e613aee4e48efe9cc7271c61a90f30b36392202ec16700ba2a6a05bc6070f861134b5385990cfa5e3a02ec26100ba059c45280b7051321a441884bf095a0a248ec8c43897e21a462180310cfa181c3e196a69c0305a4087811309f50a26016981c816f2aec59a8a6d150a0c3c158877b1e52156c41884bf016e0d6443180c109ee13f42cd805703fb421443e40b79e52450c01f405d84c222944538167106212fc4348013051201748ec84ad03e6)) (q (ReplayFast.packedGroup 6 0x385a625c3b31895360e02884bf10d222fc72997ed113e0ecc4ad8bb52d4a1224298854f11b935b62498d6c99972a6c1938a6c936b1b6ca6f837b136926b607a89ad308e166423e8c67849e20224dac0512c2a1b6ca6f859b136a319c1d98b9498cf032c6258b95a56a2e52625c8690586468c89b87bb0f72442a5cacb25187526d6028816709a222fc5ca8389076a0edc1d992b51536585459289b5150a210c5018a01141a30d46318b5911b25e9453691d7078a0ac469b8031039e0b5c77a8101029200d42338fe0972b032c64e4a058cea06bc35b46db8db612fc43480cb0b2603cca85836714092dbe37c8ab8940b21a406588a28db712fc43480cb0b26319c02888bf0db621a425f80cb0b1e164c079803109120d9c45049b5950a210c5008b59251229b2393c6fd15751b6e06586db10d212fc63385928db7059c43484bf0196163c9a685930db61eec39396930a62153c74e83b9221d1c9e36d816700a213d443484bf0196163c0178e550b2628143dd802f01da1c9a36dc051117e21a4065857f876a227a065c0cb02ce014427a857f299217cc30387bb0db5236e5ca94e08aff01442bf8ac090033d446a1457f8196182430388db097e21a42bf8fdf2b5e4b744008835082a6202400c4bf10d2200441c82bd25a620b2400c0ed0196059c02884f50be6182430388012a1a00c44488727893e1c9c01048018196059c02884f50c0617ccb0a86090c0e2c944218a03186a50f424f802129920a5c961457f8196059c02884f50be6180c25f8a050afe20d48d684f70aca01cc3bfcbb909da1ae22bfc77f0afd1c9e14b87268eff207c2f9860300a212fc50280cb02ce13d43038609287a127c3bf801f0e4e0a5c018477f90d200843bf80ed1012201444a837704da5322393d3ef101115fe2f9860300a212fc50291ad09ee1594ab780cd18965854592834da6be210a14ac2a1043e095440440cb819615fca6f860710d20a54b1197b4852b059c3018607086e2004065857b1f2218243938030842b0d34a6140cb900220d40b38869019613bc7ef84152b5e4b740768021001a06bc33a837b313a1ada065c801299212fc41a91ad0c0601442f984f70aca01ac0658073019a059c3038609076a31646348b6f117e00843928d49036a0a549f98214900301440b38b210c0617ccb0a8f291d4e2b020b3c80102ce1ecc0288603097e21a46b38e79170e00c421785310a52153c4da910f014a164c5ad80070b3638bc95a86f50e265a745604bcd81e2354a400c167179a20025f7c0511ca52f36301886929ce302cb6a8135085e2eccb118e9c9003014443481670c06200472987c7179927fe3378cb51caa5512190c3211085203e35380c090031f24a4a889b075622fa2c5c9ff0de10a263ab8cca82cf21a40b386770f7a4764a6496a7286656620b3c05110d20a2437a81670f66162c90c889b115659cc2cd97d48c9b19e45a880308b170a240b384bf0c0e1824773858b29be15ec32694c90e4f0ed46c1800c8c9b1ecc33c96b92992374411382970ff20a0406086e5080d162e30486071dce162c326800c8b17059c2f982890e261c2c3d98051097e21a433c96b92992374445688010ff20304393881f101e162c1fe90bf06ed203e0608679080e165c37280ed1dbe0082393c4bf140a19e4b0a86f5167220b48d682af00ae203c46b8f63107e4d645c98a03289a29da0b3c05110d2059c6b38727106a19bc5f785b91ca61f1c0288bcc97df21a425f8ea88e4f0a2489c828900a21c9c0b388691ace12fc5f785b91816163c98e80f3221a3c7eb2a800d1dce076c3e391b497df01444348167097e2fbc72987c7135a354c0798ee700192fbe43481671ace014425f867916a22f360188db70d5731a445f4289897e21a41448b170d56181c304963f25a6368258bc8350cde105412392ab10591aae4348d6708324264355428980a212fc43482891ace39e45e687b31136228c45588ad076e00c44f88bef29be2c5c7178835048d2fbe434858f263a2fba58bc0312c2a0e2425f859b0b7a537c0b48e2f000e19ec16480ad105a1bb4279883914da076cb168b2d1582210c5018a01186a2d6458b88d31c924d62717c00d01ea166423e84850de207ac1508257101127c633c89f0979b0a247178bcc9cf321a46b391a307660b0c3e39803006138be4348d67097e16e4605858f263a03ccb2a845317df32d433d8d14979b0a240288bcd097e394c3e388691ace5ad48858592979b014472987c710d2359c45f8eac908f5adc501428980a212fc43486070c1217cc717828902ce1ecca248031115a225436d8a05179a46b427b88470aca0b0c0f49724979b206c40f83cf0c6e0ddc07693ef13ef127c4044847897e2814b0a91ad09ee015c2b2806b001a19e4416929d055e203c42388d7962a1d6c583480f901e2ab45528aa914d6575c528480f901e211e59288431406318cb70884711a71c1c5294847908e4e7c5018c352901203e54b8a7f2b8645c236dd4df052e127c5e642898be618243038051106a19bc70b86bb1b425d940dd94c9176605c60ef959282cf31a402886070c1217cc43488bf02e101660d08a7e80a3014402c8603066610b42178831097e21a47c18289101d0146144805102ce21a441884bf00b219bc416870d1f06516c165800d082a3fdc35d86b50b06) (ReplayFast.packedGroup 6 0x481ca544d8583f642546c294a8993b180c64e48db907e280c61a91451dd90a2646d8ac8834b2c7c41f8a0913a6280c61a87d7051206948a29142834b0694567513b8fae31e643488bf0c0631e40418eac8ba71b641778421240d108e21185d2a2372bdc5468a750cca442e1589198834b1f5c5908acd153a2a1c56581a50f0a073c9b3428985122b22871c1e12b253c6647788c3011649a22e9c5d320e933464d18cd09b071c245294c318cf6076c5ef4be3933a2c646c18b04933b3c648718a64908f2afc230c4611581020e02880cf01062b02303c66f291d11863818ab88107020c301805110d20ed423087bb19ca243474e8a9f163e2a24b768de08baf21a45908b05108e20fa230c603076a21a4b3744459ace2aea041c2590c06014443485692216020c58791d9076a446c58a8ad315fa140c58c899d2b924b7c3ac85d30bae286c46789d91306469c79940838c0621a41da911b22764764281910b00a22c7c04184450dfa1c04b9a8a6308c22aac6188379140629f44218315061a55f454a44618ad221a40288603221647641da97fb227645840418503163e316422286fd0e02298cb1b97350dea0efc8c088bf14fa228441b82bd226606dca4e8bcf2cd61aea222cb0d0c0e2c2a120caf70dfa2bea041c56900a2442c8ec83b5227645843418503163e096441f8a03088a45a4230883f140630d48b18083095220fc5008ca51412274c3328be30f0a36cc0fd8240a2d330d48b4444590d2180c1da83bf2a610906254883f140232945018a0913a627b412084450a1d45a657d8eed9dda21d28b1caf7161a4b7c58551618a062c7c7948b21107e280c61a828922c23cbc43e5161907e280c61a9145296e2c128a2c83f140630d496f51439e5e2c4c6f88b0285130a2457d513b90d2180c1da91d90a06442c0288b1f1592236c88dc7bb11453f465dd81b5004138364a882ed0da933662eb919e91b72b345688b312dd2280a144c83f1402329450489d3140623c44e395e115ea0a2457c461b85760c0cc1c830a8483175c4678b4b12e6633c706861b04823f420d2cacd159e2b443c28ad316520efc5648503163e2b2c41f81a519b21d5c5048a01225a066c46d89ed13a62d64a27510b8c0644264348d669eef19bc8b14e438e1a19bc6d04d7181963dda301c6032991336e29a8de08c0747643014bbf8cee1c547a340b18b56280c5008a0b18b62ffc65289bf1d02357483a90e50c4e18a423580b0933b2c545698ae315fa2c7c58c95c90eb24b7c50c8a1b186a32a44ec899d20ea3ccc37b8423177d180e6348602888b30d425492df088918264da8b308c0f181c5988aba8c0f280c61a97c51bdd065e2068705032e4bf2301c60700a221a430487bb0c060044c7288a50e2209c4c7640b1823e02c40a94801959e2b344008aca8c772b24567960b153a2b34537832719b63b8c5018a01141a316c3b0875f18c6329446c8e81119a23ac4718905128a18ec47b850d056a0acc604c421118518ee40a84b51a7a0b5416b8195272e0192301d2b5158201443018b1f0c0e302431d8d70981329c454f8e43064e30226b8c0510c12180c5588b1f0f76442477092151ae22c92884c0512f91432650190bfa4062ada721d6ed186135c616181dd29e12e4641b8d7096f32b4c5679649159518ee00480510c752d5e5698acf153a2b2c53783272c91182602880cf256a18223b2d6ed1bdd069641f8a0913a627b450189c715922b3c54e8ad1159a2b2c3ab8cd916f21e145b387651ade1f949578973051606924cec785095219944ce8421084626644e78fef16ce02040e18b911c862a5a222c08115ee5bcc33284230842268c0e18b91055e0c2c546428989522de4206875d15ee2e6c5f1844505122d5c24c508595f22bd453a90c914b5182630486070c06172402883b5210a1f249f98b1f14da2ac45608a9b217e0c9c161830b1566210c04096eea17f2c7c5368ab115822a6c54282b116662acc50184a9186a475c8578abca12f312c55d5085876a22fc6a4505d9592357456c4fe1805600bcacc86772c753d8e03684fe9ea3538c4204f3f90d2228a5aacb550b313b9e1db88a29dc33d944214edf8772078c162830a9d530a6cbdf4ea790724ef26c1c70714c535165828af514822974b158d451549236e46d883e99c72cb45928a7e98cf0ee4abb4c07907241425aac48507fa354a09bd833026e228a36dcc07108111866348aa888b72c3c3328785174507de33793b682cf44945de91a68197118422d8626816f29ec7648a7c80a3014406585b9097e2d54a0440518db6059c02884f5019607dc3d68e19016e1dd424f8c66981736645314bef8ce2385a05bc7c3089a2ec405b49c1897e164c82891ac8db71b6c0658bef0f8627025f7c1f717dd1b6e8ec80ca83ef4584065c6db0196302c0fb4c4b8dfa2afa605c8af10d237da0fbc0511582032c36d8ce318960dfc06586db10d207dc6054ce390d2302c07984bf0b72163c4558d83093a114cb2a83b519c5360e4558869181616e4afb86550ab25e8a625cabd02ce2aec55f8a9b14da536c4dacc371d911b6e0288ac1256a1b6a4d6c29f1dc11b6e4d696b50db526b602886db136a537c2cd80cb02ce21a46c184f518962c944d688771cf3286462d8e2f908237465b78aba935b12fc41a97a1048e26b40068673082a))) (q (q (ReplayFast.packedGroup 6 0x22ac028812305b617cc43483b9292a24343c1827d270e0c34a4f9217098a22bc3018acf15522c2c37e8b3d1406282461a8c6313da4cd4522933d061a21d4a2087630ed231644738e25124e29ec1b0861ba1ce017c910460380a21d64222d55d1dc50b6e09184c500a2020c45788ab005617cc43483b51ace5fec74e878308da107c2228acf16262a4c554983f16162cf437e8a031412180c61a8c6313da196c40995e11cae199c334933d266a2e4453d887705b621d2222c083115622bc2f988691ace00ac09183b52ff611b420f8e9d0f0611145558b0d152a199462586038da22fd4b104445810617cc434802b02460ed4bfd846d083e111437e8db32b4e273a222c0830be621a4222446d898a020c2f98bf32bce14a2091c869010617cc236890d04fa09e43c183b90c0622bc455802b05865fec9c3830b06ee186c186808101b603b4b1e83870476048c58a8b0f16322ab45328759118d048e0918ae115ba295c37e93448247014431d82590a6e12a490a8951140628245008a0d186a274c65288d9016e475c7f788ed08422344589930d14c21bf4091909d2299234661a90af10ee4cf4159916c8c772b3c5668a9d16522b44b488a5488db180c2368b0f162a020c4558b190cca2a5c0288ad31d9228647f682b12d0d11b63018083115e22ac2368ae115be2a7c5448add0dfa18ea236c8db10d2020c2f983b52ff6180c02888af1156200429b88d118b22d5c5928843140630d42368a931d922a52236c051010622ac4578603100214dc43488db0be61e0c46883b52ff631645ab8b25108628046528a0316b228244e989ed18c630d4254825923ae30c45898aa914f61bf415891d3273e3fac0fd86bf266a016c464840b229a23cc3b4846d215130c629b8b251086280c61a91d7095242bc77182b129212d5e5c892a103625bc2468cb210a6e20fc4688a0293cb12a429b91990cce19a420580253031236e04183b510d217cc4514801959e2a1c54e8b2915a218ee3ac831b241d180e04185f32211020e02880cf010513d69f28a1888c30ff42184449aa72556a041c08315810be60798d52834b1de4404408380a2236c0d284c50c0621a40419853234502fe5678b2919a62b42041c05111b60694262860310d2020c1d198531d39020e0d28603098a02fc04185290a662fcc04088db10d20be474e889f0f7222fa17cc05107120be441b8a6d164a210c5018a01186a2d6438f967c85f31314301886905f2091c22489e4830b19bc38586ea8107236c0d284c50106180c0288869091a1214217842908fe3a74729858f0b320e8c27a9423082e03b44f28bb90d7220240d682a6817f236c0d28051017e1f0c2268c4524465b3c5d880ed01ea0dcc0068edb16c102fe46d81a5098a180c0288c31187214a429980bf07463a7440087b908c102fe02880bf256a20ea05fc1a50c06131461c852917e6236c0168c3110d2503c05280bf018e14cc0288c79059220b40c282e716ae2c944218a03186a47b431d4c7980a221a40068d150892506261cc8db034a13143018869091a1214c3b4c3190d201440d284c50c06507446d802d0106445421787c70c9a2794b09883b06fe0d9c89049e58c0601444f248db810600c46f388da96f3605451c8541147d26f60ed91ea88c32afc230883f140630d455b92df15791d9645191ef113d1aae45696fa8c3b061c0f541a5834a180c434861d0f8611347298bb1254251642cc881b105203d44de461d8c3a0edc04180308c3b21a430181a51146227c3d686aa89470c5488541a598d20692205c8e711c6232478c808b220906960d28ac0851320dcc2141a5834a0144041860310d2468c1d9889f117e1ee425141a580a22c7c0d296ed1512378454f41a580a22c7c0d28c9d150506960288b1f034a0a24205861d0eca2a8c2d58b79256a2c925bccc3924291d9618d92151406480c57c92b5223518ee3b28af88c3b01443018a9d150e0c6c46d8b79071230c454e8ac9059a187431d4c31a56a29ba5bcc7b91e7d236e02880830947128c018440b95a22bec5708aab152a5cd466d428980a22c7c041860310d231e43d988a3076e0a245628ad92dda2a2454f8adf00622ccc5019181186a29c4a5b8adb0e162de2144c8690c0631e43d988a3076e014458f80830512236c37a803113e230c4303840b03862c9490a8a0314022d6461a83892d3530c655e8a9b0f6601446188c9dae8e460495a8a689863020c434860311460edc0188b33140630d48f686f50c062bd472487070b36296c98e8c311a29236e0288b1f18f220fc50188db2f792de64f8840a91b70a2441f8a03186a5f9c028883f14022d645018c35051221a430187b311460edc1c4808311b61c2c303803113e2070c2058a6d251259f2205c66f00a221a420548db907e280c61a91ed0ecb30d46918af4851321a430187b311460e240288a9d150e588c18d8b3314022d6414487b300a221a4385866f0c0e27c40e1928914de102e41b8b91176e06c4950428980a22de20d2c051163e44ec0d287d70dfa2ca45538a912392458a0d2c051163e20fc5018c35034a1d9456f41a580a22c7c41f8a0d11b2282c4df8a01194a2d6450489d313da280c61a8bff22761f5c45f8569034a0a248b188db15f23cbc5548a93307e5c7c21198cd193a0e248c7918d1b0a1e444798b6d0816) (ReplayFast.packedGroup 6 0x167c9518aa121323be643885969c7b15344188863061a0d5402b8e531c7a3b9c776ce9d05ad3b9e5358a3114ea29a40a8838f0789394e02b896712c6252c5fb8e3d1ca629ac756ccad14d1394e7298e9d85622a12729c0571fe138f65408db1153136ce25e852d0a5204f46d94e0d9b6e52ca6fdca7515462a341c78d369bef166c9514de7a19a0cca6f0c54d097a43d45e24db7805a04f464c83329b674de40524d85897a20c427e9575008a002469fcbc52e3a14b268ac0890a7a48ba66dd14715e5334e04d961087b336d41ec8fb2993b2a6458881c9271d31e60bf8f9498970684382876322551686268855b227e33ba0a6c5a1029930e657d8af71bb62bfa618d88b156d309644a957297eb207440f8fc3060e0c142fd85f718ed19b633689a297e71c5442f4385870a22f25cac81f10362d9e38a8e8696af0ff434eccb508a50a161e183c5050a1a72467c13d0c1d000e467897b09523fbc2868e510006109a309c21d04360a7c0df460f8c1e01443094b2b96322c3c5b38b1493cb35e487241bd80a206f24dbc9b51d8e13724dac4ab09522b5a0ffc1ff0ddd26c65778afb245e2b82486d1ff15c923b641288211d1207849fd48dd865a0ad49eb48db8906123c32b48d18982130c00648698b3e4dd203bc07706a2156c08880d8900362f4017827320911e6e2558af28eeb5674295475d87c20d3c5408ad5068e2a641ac8a4b00be0d545578af30b463fa231dc6170a062bcc7b0859f129d137e5ae84de8c3f2a0450a8a4b12ae48ea304c82b103e40aa2f9c28d23c60f0a2f6c38f10ee413c50f894b12ae236416a8d3f2309175e192838f24e2174e4ab904e8abf22444498140886b14a4296860b0c1a013400680310f8a3c32201c7c30f7a10ca175c121023e0bc2041ca9f0a6e2a72028c051019e020a07ac7751df2201a041c0f505d611343e180830be621a45d892a1086a16648dc978e85db1f1448642eba81203d216dc70f22650a8e85795ba832f1d643ae81971e5503d607a8ac0824706d45dd40f581ea048c04185f310d236dc6fc82a3098a3b5c44d8031176a5a942448bf30aa62372151c0f5010617cc43482a305b637dc55442db854603d40918db7006230940288acf15be14dc43480830be637e4549831b0abe2c4c9908b0b162601445678adf0dfa14dc5998a01194a2d6450489d3140630d418d864508050a8e151812301ea0b6c175855f18d22aaa175c0f502463ab2151c12300a203d416d8e3d10d2020c2f98df91b6e185c43f85690062119c2af8ad115c22a5429b8b331406282450089d316b2329461a8ae12c1a2c3454a8537215e199418d85d3240e10841518951136e023417588cf0f360bb22e9d33d1dc611b63af876111cd0bb629b84a9240e174c21082ed12a10b6e71e8869010617cc6fc805105b631a43eb8801153e2a9c29b860885b7014404185f31c7a21a46fc89b5077e1f5c400821506362a2429b88d0842b485459e8adc81eb2af410a808302460b6c079803101ea17b42eb88ab08da2afa2f6c0830be621a430f446d810621a4236841f090a5c9c2cd8def1432364455d86fd1b65175e434842f222a0ecc2364215842a2af2201cc35267a14dc25488e713ca481c40984211c19085631d8083115e22ac10a85d715ba2a7c57086fd0eb24824186831b08062a222ebc083115e22ac0288537159a2b4459488010eb248241868403a70e070cbaf8ec8842b18ec04188ab042a2b743048ae0842b18ec04188af115608545558609154d085631d8083115617cc434821508060c34193831b066229f454a8a630766468c5b297fb0f064a8400685d70ce62e42201c63b010622ac10a8b0d0cca014430b840308ce236c254802d024621fc2b488432332280c5008bff186a329499e8dfb2cd234540b68c3b0b665134771876111ce238c4b889b10546108498f42a38546254409485ec842b014404188ab080618ec46d802d0be621a498d830d064e0c6c19888d107660b0c18297fb014e3b2450c8c5b29b22cc437a8b21165e297c62c821491a31d644688a9091b72b343048ad091a32d8c598463b8c762acc028965a8c7718ec55e46458ed246a231dc403010617cc3e391a3115e18ec2cd8b948c77020c2f984030f8e468c457863b164a2cac091802d2cd2345433d82c90f8e21a404185f31146076c0d581911e3e0dccb02463b810622ac98d8abe8807020c45581230be621a420187cf1dce00c2201c0510afe100a30dcacf0a6e2b7a2bfd65b1565100e091803110d2020c2f983b72ff6443407991bb08065c5459c4403824600c404188af0afe2a242018a9e8aff048c0188abd00a2020c45588af076e03cc2bf863b08062a547648a1918b6536437a87030c362a3a31dc083076e03cc45788ab15563b2450c8c5b29b21bd4381861b1549100e5998a03186a32fc07980830be621a4201457f959e2b4454e857f150d187e1d991a30912123479697268c37020c2f991bb115621a420189ff0c3e1662301d67f1dad15fe3ac831b1dc5048e09180830be621a42bf42db898a020c2f988690b262d54322852882472b0416d83b9024621a404185f3121a09f4a4f8783292a485c2628051115e22ac9c3830d0c062b445898aab148e36242a28ee31406175c3ad875f0ec230d46318c59267a38944738a7d06c2249c30d46038106)) (q (ReplayFast.packedGroup 6 0x290c47e8a44a9572a545868b1311fb0ac447e54a98b9e371aa51c5bd0021527e2ab802109f640ac036c06d00194d4e1589352a93b4c3cbc5549b9d62394aa4cc9912e7226dc558548f83e2106a606c4cb181952062cf90d51d553a3674694210e993f063338fc0a8ff22ac411947ea47b54bc0159028835306a491e96dea8f7291c29f8ae083cb00c40f282330f820a02a3cc67b03ca3d2437654778cf210b4a35c5290bee517e2968c190a515166b918ac0a89f04bc3284e35907238d435b544b948e15145685449aee21f425bccb792d5150fe01881eb2f1150f61eb8da0a867557456054098cee5084a04542384aa1e02a0ec5cf1591506655b85cf1585505e5848af50b9e2ba2a0ad2ef15c9083e8fb85a3169107fe10781fea827168c56b4e59aaca1bcc72c8c76a81f1bb45ef87d09cb304fc72c540d8f0e2c62a04c7390dd5500627c84ff097a15929fad46f0e914fa643680e90b2d4f960f0871321ed4f862ae8bd6a7bf2b4c2d18af0a7af430429845019032562a27cc4f9103a140287bc67721ed4f560288ad6a7a31c4c0f553cfa5de2c729dec8a917d9345e87f8a3b14ae345c43b42a995de2b845238afb0a7a172c0a893e0848b091415453b79046505a9d7c33b1f654e664108cc91046381c2958095013227e4ab24c3b8b3e30ea9cbc2b70572232422180fea6f30024aba50b9a172449a8d3d1a70c9d4dd60bf81eaa6cf4be441f5365895650a29b1d23117c248fa9afcaaf00a22a829adca9d1e5a12ac86a92e4a6b325ac50943e1885a401203cc71b1dfa0d3c186916d28ce01e4535881f262e28d4157882905960b241f0800d15424d241fa8a9d0d6a1aec3aa819325ca32246cd40799dfa0d3c535871b103e4c5c5578a8328ce28d4186807926b23fec54f8089155e28d416582c907c2003455093491f4214e454e53599056515c29685fb1a194d26415881f082a55d21f0c2c9059600341f085b90c1101e6541887f059a0abc415881f1052473c38a8bad06b2217437786eb146a22f40e1878326924e3c69c89570596289c00688830b9214a454f92751fda0f84b8790cb003e01e29a4c0810a5a022454f5345903e218299fc88304d6221a995c82f0e3662ca98fc0310bfa500298ec5fb01494c6e54c927515114c5e453885ca60714fc42152f594c20d1c54952f18e9a2dcc4058405093a1142963c02f0779253e29e894ea58712c42b952ab9bb62b72954cf9507fe1bba94dc7631d554a0641897a68c0717e43014eb59d6a2b2a93ec5b324e31d7c43951518c8a2daa858cc910f4211dc36b46a58f0a5cc218fd15111e5022e5008b5903920c7c50489d30e021b4c40982f305de049c33386d7213a2354044808b229a230c85886a4a4431c3c910526984a20aaa4d5c9ab08ca238c2db82432495493e25885df01fe14341f78446a4870c9c827523d848a086291dcfff02a618a291ac59f1b7d488e2ce84ab1801488633786ee93a307244428d39144e204c4e84fa1a47e177c7d05217a5ee26622ebc2b10bad3ade2ea8eb6a427172c4a7520985626472846c38f061e0ac48465207834244aa2d4c1c9071e16a2901c07302be0342900c4f70af6101a8f7d5412e6547ae43088630e3a22f25e3c13d1072029c9458bc693cb279490a51e3823217128ecc5ab15a9475e15d94c2a3a7127ca9e51c981320254a3c51c18dd6209caca910ca37f29b42688617146e0d2c0288ab52f8a31ccc6b4c6b893e33d260cc527027a36824c7c38f056231aa1a5cac314da2a6c2688a3707c22ad4255859d0b9e263a022c2bb069620cc7458c1903ce01125f3cbe7110546ee1a882bb1b6a3ecc0989414980b1c5415d8c052a8e3a1a8dac66f1f2646aea5786ee9c3f2cec21681e10e1e19bc5ef90e3293e00341628e85293a3402598c78d1c3e2cc28d4c64f0cae469e0898164a33f34846d2518ba9da13ea8b6c3471df91cbe22087990e5d45ae5e781190cfa0fdcb455169898220d420a84ff179e1af2815c8352055458e2ea85cb1532014454551618b862f028a3c80f30d5451625e855b00ee2cd42e192c0a25744ac8a451439f2610b4337870d201a05fc1008f1ca27f155c865513b946629a4543853900be47dc0678a8a9b17219c6c54eb78a7a3ada899c01f0b854486375911b8f064bba885cd15148118ee258863aa1ff2b642cf8ad680f743fc56c404593fa011403d50ff8b36167c56b90ff2f153ade6578a2712ae32a475b4cfd8cf233f275bceb724e144262cf8af31fda58c2882caa3151a2bfc87ac38f2c6133f61fa8cfca1cb2b642548ac8a153255c48450958bbe41d2805d00b00a226d27afc4312a4200bc7af4e9983d61bc24dace99136a2b12824cf0f15ad3fc62d18cb69fdb2a2c1c78aa09fd7309c5db4f5f8f6a54f274cc9b51d313cfe51d8ad91af62a7a796c5a3153933d631b8cf49e5722c42a8885c9e3f17ec2a8852a9e331c745fe4ee79bc2326401694b29ca744dca064c2b995a0e3c6158a269c7b21c46874947951a173c54549418a9a12f4418894109fa106400483f51ebe029409e85289283153425e8831128217241998bc5008a4334aba49419c7a252c50c894717ee15344188863061a0d547298ac320a21534418886306aa0c340fa8ee72eaa3c6488c8cad10ea21dc5198a8d0eda16c44a095789e332a8c43b84bd0b36) (q (ReplayFast.packedGroup 6 0x21dc01a88fb143e230446c823ea32f2a745518d271469382637a98b9285a568455c4bb380d212f42628823094e2ecc704860b113e54b44538ec7244e26448cb983ca44f3b1c64b51979576264481486652a0a29b2814d22715f138265d98069053212f426284c9098e53cc4158823094e209c2199197113e228c4528e090a5e029488797713065382645388a50026216442a90290f9e4ddc91e985d030e087c9348e08a6ef07c454d8ec714da4ddc0c9841aa6ef21dc50c8991129636bcc1e502990aa216445388a5002600ac3e29029157629b488891bf1561465e5d985f9097a0a642628ec714da2ac48df8aa3147e2a3402f8fe8a2232a3452d8af92efa2bea119d4f3104608cca854bb38992131c5d9860d0c164a2cb7b4bb380d20a6425e84c51056208c44f88a3114a229c7638bb306160c0caad8081068e444472ec7c328492ece411889f114a12f414c8069098a229c76388a329e620ac0ec8bb30f86123472e8305010244469828abb18622a6c43b8a19121e12ecc2096913091397642c82ff0a5d2ece263882b08664fcc05193770a5d01a6a79882b10464444a579115232e5254018806903ce556a034c823222252bc88a91971766229c4528299097a131426484c7103a209c1ad8e5d0e1a41dc5db851900d1465e26484c70a42183444896ea9cbb33dc76388a32b321e0c5298f2910e62a6c50d89ed1ade2afa5d9c823222252bc25e88a50532004ca79882b103a209c38a95a3175a076c0d48521294252545d982ab0432397401080e706ed4446a7991111126465c999d3f9085e35628cbd1111126465c44a84c92c460edc8cdc42f014a14ba8cbc82710aa14643755111904652c214cc823115250148889333115212f426294f31056208c253881d104e0a648cb85c90a2e1834305885d1c6e00c437a830d06aa34ac1d598e7113a1e0c13c8f4903262ad48cd8acf148a29ec54992238562488a8cdca6d23362a1c15895eca33716749f5957f307a1994158919aa7d74fac4c65415b1ae28da913d5d5159d466e4d188f7139e26346cc9227145e635c52c511191521324411881d233644442a885f929fa4dfca0a4299a66622a441184a715ee29d454682b1232e3d6c69598e705322be457d8c1f14b54cce4548823103a2fa428b9332aa97552c32955ed95a229545678acd183e2a1a1a5c34b1561579e2448450ab4319d4ad055dfb14a624c53555d78e365e9c0099310abab291457698d714f555fe5218aeb15ee55fc53c55cd959a5cec56755c99eb657baaddc2bb058255948d555a790de5acaa0eca37156a635c5364ac7a83a2b1aacecab509562ac26d9c52d1b6604f4a5984fcab2b12c455a558b951212c4545558395ca12c45794e4b8cf2392a04ec09d00191e6e3cd8ad4aafb2b742ef8aeaa1df43bc574557984fa09bc4034801900262f26bdca751af629aa6c0c86b115236028d2cc15114e17e48d286e10a5d55ce146919123f151a6a5e811328d1501694b8c7b075a52ba9e5d51911393d966348f64874b0a741d251aba3561baa8bec1c91a71396ea0194051cb600c27b5c38f14d50b6e5388f6b0baa014454041b78cde0d3c0db82db043e09448be53af8aa24c5a74fce9f10be154445e4b71affa53ca1ecc5551b4e0d4438d870d057636d404d93cb07b24ebc5b892b9030e46ec3568c770c821224295517d836e45f26afc71b1abd559e12682a6aa9f0a9c4045549857e0b04006480190025faa744c5fd1d1146d63378583236a3c74215963eaa8f133c12355318cde53cc26398a0aa4b0d442ae9076aa33123c3075415976a14ba9a4c7152f4d3a262ff8030852b122c09e8030812707843898e892a1204ec9fd953f221a19ec37880a1012654840098295037e086a8a5c3452acd3ed6005867b1f290b2e58482cb105e0b3496384bf11a23ed41868c691d893ed611b86710d6a1224c688d8e9d8b1d543b99153163621d450f88d91f6a33be1c4863b82165dc2165c86f059a0c34584867109a220bc9dc834706aa292c54c8aaf1d8a12b470982cb001a10549a486b50aae33bc8a98aff0c7616f4227914a9d8b2a64338882b097a23445728237035a022435b81910eaa070c762938ea58f21bc33884ad1c263edc1659151882a0032884cb171f6d18ee579853d0c753f565ef86ef1f2a58fc7ea5105826204bc18550d5a1aa21ca3f1c6f70f1e5fbc3f14f0fa67a454266dc02d258d1ebe7878aa11c522a2a1c0c7731db61ec43d787ab0e721eb41c080308b2b0d640098218870304c409f87830eaa2f3c2ca87ef076244241c08c690712336c7639104a2130e241c088751432284c62d8bf7110a2c2458e8b110df2598a882d37d16122a045888a9915e62b5432e82b126c9336e1c48e831ec24414884937d10fa50545848a8116222a6450c865d0562336a244c823104e1d2c24487509de31efc778550b904e131c2628f0aa9eb20bc70954f38992131c00654f1913622747329750a9d30cfc64051e990de0ebc8f454e780e6046427d54e18ab60d4403a80d4a9af10bc1eb8332a99b537c95154cb89562ad29a5c2cb269553261bc8a6ca9872afc55c845d157552fe3c692749bbf14d422c83e911c625f4223849508e2377c6b44981b19a189c0708469130152de54f8a6b15062dfc51a54b198f6588ca57cc7b113e53e47ac48fd9466) (ReplayFast.packedGroup 6 0x208c5668aa719be2c442f985f9114e0e2444f501f903a4f8455d4feb897a13145778aab15a22c3454a8f6b0b463a8458d4cd38aaa12f4264834919a53dae40e93e10aaa208c63dd3170bf2229c5e491a518f6030ca5e4ea18562390e19185ec9a4f1f4405b8555097a1314263881d104e29d457b8a5b15460c8c6938349151a0ac47638e4315f631c445285ed15fd390e19188c110ee2bd450c870d12963a845db4d7b99b6542a693ca75154602dc2aa881d214e41dc57d8af511830c8c5a98c4b14311f4605b881d1fae22d455b41d786aa230205bc0b703ae12f45648c310fa229d20ebc069158612f455881d71803131455a41d7a9e6075c53685cf146e635c4c68bf7157e3594aee8abc975b2aec4418b678f1a2afa460d4f3103a2eb428c91ce873f1c6cad0434b816e01a425e84c5073e12f4034834b097a02dc5648c310fa328fc02f84c515ce11ee763931283af02dc03484bd098a3b1c0eb839f069628fc5648ae710ee017c618847a873f3b1c5188a7314ea29bc54085430b9e36e46bd41d7816e131425e8ec700d2132426394f3094e207441388b3073e14cc28c81d70e2e3facc2e86ef0fa229cc53a8a6f150229e42e793151d46577453d47d1898a12f403480b703ae40dc40e88b3098e209c38b8feb0326217c18687d1073e1464264985d0dde14cc76394f3094e2ac455b9315118228f452185cf1d46577452248c1a62a30041588a91128e3a8caee8a928fa32bfc56a8af31496488c54c41d794da131425e8ab5016e129c0348ac3073e146476384c9098e53cc4158823104e075c55d871119923f6495286ef0742061c1bb80db156e173c82f8525a6b215ca0ebc4c5097a2ad405b8ec700d253cc2538ab70d82075c561439f903a22cc05b84c5097a3b1c03494f3094e31c45618ab514da2adc0ebc5cf03ae289c4c88ab10533349c51b41d7958657740b0cb83110502de26284c9098e53cc4158823103a154405b8c2f116a0a64388816108660e7c2fd81d6873f22d440e8c2f0aa212f426284c90a5e4dfc09791e30ffd058625e84c50bee127432b864f02c2171214cc551016e22d4290881d10c2436c26284c929e620ac411839f0532132426294f31056208c29281d68a4300b40ad85fb29790e7e26484c7014a0e7c297843308fe0f761ee8656873f131426494f31056208c14cc5f703af00c40d4c231073e535205bc5510992131c40e88270352148494585fb0bee02dc795943d10c63dac25e84c729e62074ad083470fa102de0d485f70bf600c494594f3105602dc38a871b0e3a075c6b087d0816f06a42fb85fb2516154426484c7103a02dc4588b67238502de0d485f70bf602dc0d485f70bf600c494585210992131ca798e432dd62e843e08e85118102de034928b0b9212f426284c9098e20ac4138721053202dc7b5c35b16cf5544b7b4299898a1324a7982331742534cbb840b7a03e617418383c92f8e2ad45138a2512ae30d41e490e123f202dc796927f159906a62a88069097a132426394f31056208c40e8827053206a45b38f6b06b621844588721234e14bc9a68433005e123466d81f11762466c8a08190a34f0294887813b28da5dc48cdc9f5203f45bc8434f6b96ce06a414c871b0e3a1f4603487d115852d9e03482990352154425e84c729e62074795886306b656843ae87d1a8c62eccb699891071e2f0c370d4f31056208c413975b110a08dc3c1950b19b63a420d4c2990aa201a426494f31056207441385250dc23cac431835b03b652840d487d116ce51e20d4d4f3053220742a886e110c60d6c0ed88271056004c0d48f2b099214945df82ab04322d9ea9384ec8dc313242a882990a4a53cc41187110e1a1c545b386e1118208dca8548c180d22b0c17e86f51e52294c55c8a85203e469c4608f6aa03f481c80f4b6780d21c44264852529e620ac41188270a5e0294887802b0276512499486f28a4b00b48cd429980d253cc413829903ce1dac5b387110e1a14941c49551085e3bc46ac8783234f2b0c7948a53118229ec5358a7d26aa29da460c6f5153651049088a19225e2c12292c71129e6079c2a8882b1d0a0c0c29280a310ae35644608ecb91b6120c8d34e979182355e09894bc96cf0a64a798d570a4a554c742476b9056209c5b342998aa201a414c88b10ed645b4b9b4bb3997a292a3b5c069260a1dac51a8a471486292c517878d051a3a5c3aa8759171a29123b5c06905fa1daa5c6c4c5098e2e34a79476ba60a1314a7984bd098e1dac5688a9d15aa2b3452a878d24221d543ac8b8d159d1dae54d84c529e629b498284c7094e2074413876b0b46337c5778af314b21e3490887550eb22bb45c6c2372bce363a3b5c05f260a21dc50c899112961384925840903262aec55f8ac314a61e34a618ecb24210ca63b5917485fb0bf451a8b8d14610bf617e8329064a294217eca6b065e293214cc551098e0a6429780a305f92306a5e946902c90bf62a882fd2a6a194a17ec4bd098a478a14cc43308fe00b48d44069897a131441184a7103a0a640348bb3118208fc2a885f9113652ec9fc848d0a5e0bf443051c390ba470c43052278c1651f211fc29900d22ecc1d984bd098a2aec1c484a7047e489a460c8a7244e229c55d8389076608fe4c88ec7307a577c5368957129626447639197056234dc5c08daf05ae))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x8415586ed1f2a1bbca9f83fd10e2416a155d10d25a63d8a106c20d287662f2139cfb500263ebc12782ab005e09cc2c5863692a71c545f989531179187e38a8347183d168607880cf1ba6070c0f085570a9a014454285a114d6388454045a180a215342ab85331df2187c54285a1155e2aa451a8aa3153e17540448fe3271e23944ab8a271cf9168602885a112aa255c61a8f371e9b0e3c82745a185624e3c8c285a09df3577c5198a69064a2a0a4a9c21d04363ed415081be8c3f01442ab854d0c3e3d3c7048feb10e9187e2a680510aae187c69c89531e6e16849c649538562254c51a8aa3153e02246a68ec59b2a4e3a69cca6b071e2a0230fc61f1a720ac45358e21946229c475b8a748c3f2abc30f8afe9c132a348b18a8881e3033c6e987151062014495391cf10ba0d547048e21104203c445e913f30d616e4c0b40f18f6e1ed40784e219c121e0c06788310e2a21748e7834706aa0c349538dd3097e014477c88bd0f6a54fc7628f4d0dde38847ca4f4d80a212fc0e18f6b0b9204e47f588770b363d3279bcf3710e93fae5098bf71106292c5728a9915fe14f47f14f6b83b603cc43884cd897e13342cc964d2ae90be643882f89e9b13dc43895ae9df338240678831254e374c25f913f30d616e482896cd1df103c607880309c131c540678ec51c1200bc0ef858b29413b1641891cf068e4a9c6e9871500a225042f785b920dd382606788310e2a473c1a38355254e374c25f80511c122084414867901e20ef420c84fd1d33414472940f1a21a19ec414882101e2133409f95849c1312fc37686eb03b6382401684311c4358fc9bc4e0980a200c4ae083d708565e7a6e9c8310ab6474269dc715005e077ca5086f1103619e49a484309a0f13142aa809924a130ae4768c430026307e8818d09049a06fa5e6c6ed040a2032266c4cd001200b45e6437190ea0dc46e94bdb868e2e548e74bc9805e3a6215fc2bf2b75263e1a391ce8fa310b478d4603811230aa2c4c35917e5159e2c4889e854729ac158898e835309ec0f840b7971a02dc2aa84bd098a132426394f31056208c253881d104e159c36082a31fae0d5c88988b5116662fcc068a75073e00548889611013206a411b803103e2064435484888547159c05b8555097a131ca7984a7103a1f4460f82a318ae45ec1cf8afb14fa2aac4538b05294a2c6a151c567183e1f4405b8555097a13142638823094e207455b860314fa2bbc5558ad114c60ac418785a31d42072458d85f9114e2f2476b889b071238841518b128c071b045c680b70aaa129c40e8f2b11621c5c430860317b6299c5268a51294a29725edca9b098a1b0430184c729e62f6c5408a7726ba1e0ca4697fd1762336c2284bdb8d82180c18684a70562341c69d94e50fea05645ed4d3b894e0c3436086030562341c2638d3b086608cc04c85fb0a5d34ee253830d0d82180c1588d0729e6336cbfe4d0783921b04af089a312aa461489a4603898e208ca3f85f90c0610cc01880990a5d334e38b8e70983f2a145c6c0b729e620ac1a48cd3199e00523e8c5670d8202dc3eb87d1183e00546698a8d149e2a0c1468a690646131454584bd150e208c2d185f307122e344538ed6971b12f440e94f3098e1f5c7048a9922ea1d545c69694983f155425e84c729e620ac40e917b073e0d646678a8d114e5b4a4c7ca51183e2aa24adc78d1a751f462b38ab70fae1b0405b8555097a131ca798823094e20743e88ec510c20c344c785f9113e226c710895b11b612346834e218bf2500c20194bd1a0f030c297498f903a53cc26384bd0fae382436084c50992129c4e882b1131e1e3463d8a510392307c69c8aa907125dc4710810b1a0e3d3432949d18d8229ac5268a8120422742762c81d094e53cc26384bd016e15543e887d71c121b044538ec514d6293454090212b8627461c789d09d8b1314453881d094e53cc26384bd016e15543e887d70d82209c158898f0f1a31ec52881c90622307c69c8aa907125dc408584ed27de421cc484c7b85620ba4a0f838f1a72578c0e4937d0b4629624c7c2e90fae53cc5338aaf07920c444608b091d8a2e323e8c7d70d8205b48bd839f114e518c4708ac305621f5c36098910f1a0e3c4428a27144a252c47d8c350cba199cc7a4567816e155405784bd098a131ca79882b103a140c2b38c5722f60e7c9a48359160229e457b8aeb159a2c345e48ccf116a2c445488aa719be43845a9838f211a0ac4187937d0bc6179450c805b2151159e05b801519a6349c3e88555097a1314411881d0ace29a45358a7314f2293418b93e114fa0a3463d8a6f0b4629ac5348a8110ee259e1c791908acf02dc00a8cd3015e12f4262881d0a06259c5278a5114aa296452f82b1283e168c9f08f6b14c6299c8fc8c8d071e2864509805b26fa255c5fb87930acd259e05b801519a612f426284c729e620ac411881d104e407c7f58967150e2a0c5458a910b460c8c46085f3151e0e243868bb709da0604085837692cf02dc00a8cd3203e3fac25e84c5206e259c5668aa719be3a824b3ca9b016e02bc25e838f051a0c441588503118247541e1898f18aa22144b381930f06252c4ab900d05ae46cc484805b159540de18884bd098a131c40e8827206e3dac56a8af3155e168c4608877161228643868bb7129662b281bc4bd098a) (ReplayFast.packedGroup 6 0x219c417805522a619c41b793dd097a15347828de1082a01340068435031a5084201875286df1dcc8a98055105e4ad46d2836f115244d42ad8073002a451480a80d910ae56fc96384c309820034056813b2ee145160889152a26b419468bcae115b2345c54f5065ab2a417655b8ab5146e2a1454d859f207b14f4909436f9b4a219c8a986a706de227c44e87c30e761ce4a8c843702723e449568376a02b01cc2ad80d09e032a142878089146d0dbe433882f0ce2588c3e1889b090e122c5d887531f2200341b78f009f7320bc2df949e9e2f3c5c51a8a51063a2a0a781cb4920b91b2e33881b10d965ff4b1381f09b4b219c4538d9f076e0ed498f4d9f914e219c44f889d0f8a3a22692cf031e42003266fc5df15120e3c54f46558ca2216432a473f95222a9c5668cdf2afa5192353c82f0a9a12f461386a71e09161e66f8acc898b1e34abe446b90da4194830800c848311ac36b4217905e136202ac055226a033a02ac2170b924ad48a980ed00a21ddc3b98671048217bcb4485f50be200c411a84c50b0e113c39c92ad1d2247a408a8c770e7e2c6c58e8a8115ca57f454c8d9f001a015404080ab13ca349456a4d9fac4a064c0d68e730e12299a39fc2170482454c07687772d1213142e4873e9a4b156486b44c590da450480a424180a2085c2e491530eaa44d41208afd163a2b4c9bd8a1317ee34942e480ed10da57742628119207934960288b1d110e31a464d4241a26a01443b992b5042e17243aa9145048258c443a8b1b2b6e2bfc8ec8a19233e316c37e870910862c4453395fd24ce5c2a120c773256a085c2e48051226a45143aa88751432284c50e8c5b17ee26fc1208a7d150229d42d585411b4a456444142418ee6454c95a82170b92014489a914501f21d54692824116362bfc6cf8b10848321d45098bf711063ee442093c104813ee61938c691ff534961c485c91f7221d45098a1d17ee26fc6924fb980a256dc4218fb9061a57f477b8a669a4b3494441933f22c62becbba8541230218a47ff921f02a5458e55b85ab0a8236948acc7dd0c4d45163aa8a6f18d22a7419394831dc54506bb88ba117611cfe4368755089e1cfc9568377227b0e24b185135a2a603b44368777106a12fca6f8597089e2fee9568e12898b03b443682c323d200c41d8811906ee1cfc9f492dd253d085e95a915301da21b402887770eaa2d6c10b91352ee20e2463481190b261644262844d2aa244f48a980ed02321644226886d00a21dcc3bb8b5b042e31a445c84a117f544f658f913d163a57f457f884323b2348289ed6312bb638245918ee2a26b2f3ca4e5111895214dc6284e0b8a6e12a47059214a21b20542a084dc92eb25d421350a990520c1c0c592b8816314ec50080b117ee4cfa6a8cd511635425604d8349002a61fc8dd961097eb026c5fa5087a42e4252708c2bd1c2141be4ab86ce9b97194c32c85fd0941369e03985bd09f535460288aee858301d41a8855b1062005403b8dcb29c204bc6a880ad05825b6c1734d51897a35446d3505f80ea59d281dc86f167140de2cf94a8a06737b420c49338df607244998955139e28940fc91b32fbe42c4ba6501f895623ec9974e6986ae38dc45483a91032207c181889f113a39a424793f29287250c9ca501380a2229c577859f15f5375618b8dd4a0135dd443b4feb8ba64a2272cc317056239626cac86b270e0ecc453889f1a9217fc2fe93f28f4b36545c04023804600943d24fe3856206848044faf97ca637c417870d0cde156c65d8fa5a36a3e947ea4f6b905e4cb26eac2b11ba93d8e43594b0812b02548864d5186a2155496091450c96372a116c55506ae20c44318f3520ee1f34683822d10e23e0cb5995651aa2591490095cf018247bc3bd4f35a21a1b74c5a4e598342275e4eb904e8493092443894d72d6610b4a2f4cc590ee42342cd9032976b064c6f247cd8692026c3e6882b198a53ca3e6c3490aaa3f0c59f842f0f9a04fc5da882922c91f363e68f34976b155459f842f1f8604fc8b28bb5058a0b1c72c4f4fac762f7c1eb83012a653cd6ab285271d093b1609f963a9cfb4a8c78285c29cd721acc2d423d92da24e411e4e21802220c4431805110c2451c38b88bd002220c425f880f09ee5ad40084c1f82ce1c825fec07522cd2fcea26913c8d371a6c57b4953819e155c93081668d37404c57f46138a9a3c621c1cea30706353a155ce6b2c61059e06781670aae1decc3580c1106244fc028820d1e52015c5fe886328c60c341a3917105625b4a0b3c051041a1dec79480cf09a215a4c0682ab10ea284c5fb81670a9a16840608d8525463c24a6f837b117916862a68831184e218c1aa88bc82cf3ca4af0890d02ce168458442ab80a20834c06877b1e52578406784d10ad20aac4868ab902cf21d450c8a1b142627246c889ed13b22fdc2d08b1b16223cd472287e302cd16862ea97988707172420f833285570d3c41880510a9a2ff48f580c107065332106d2b5041909ce81d869a841b033c6e980f10026153438a820d06aa09cc0f08715019e03c42a68dd3002608341aa8273038620c49028051158615342ab8a6d146e2acc54291590626022476242739f6a184a106c0cf1ba603c400985570a9a1c5441880510b423ed44a9885904e6083415582728b1754fc37842ab8026086415094df097e)) (q (ReplayFast.packedGroup 6 0x8dc3e18e9103222ec41c481c308760a1c43a8a1912ae4a24542428795422a8c2cf8b8c84d7010c38d882f0ce2130c260800d035a1aec2728efd06aa45b49dc84bd256a01543b987550d0609ac1658a8084d701345388a8915c22a7c1c7818c809b01342ef87af14e50136752936e808701343b991530c76010c41786710aae16fc43782c316723c84261800d022209ac32884a108fa120c5d8426b82165dc48a084872aa10136634877322a6013431d80430f36015441787550ce222f43538f6110de0b0c59c8f21098600340aecea52bb9010e3cd8055256a1dcc3aa804314fa29cc53c9021149a29bc9728a1b13da5cc482540438f361dcc3aa930500862b445668a550f1a4844bf240438ee64c1400a879b0c76015402692b5105e454c3aa86710086057413585a325ca286c50989ed17ee2aec55f878d050e49d41638a56850f1e3417492110fca0a1c43e8aa71486157486d487da1f232dc44187778256328a135caef14b22bac51e878d0aba484486d8aa082bb1d543b9915300aa013431d879b002a4c14021882f00be05741078aef14b22bac3c6921118d22a820aed3050a66436c55f8abb14a645dc54d40439d8e21cc50c8991008602bc02f8c3123ee2ad2021cec710e628dc55a8a1913223b1c41780f90692010c7c288bd02ba36d406c973900ae47da021cabf143a26fc5098bf70a661554b0f8f61156e220c13592ab0eee3ffc02191a102a51e6e0268ac28f1f29cc8108ff114dd1dde5098a1d17ee26fc3148c388d5355fc566463b98d217b2312cabb156a1e3481b45ed809a2b0c02687550ee6015495a930500d2131431294c0898b5b442628ffb154e29ac5288a8305620c448be44c5957e5b442628a4f22ee2a42262d5c3031a274453c418d90ea38a450980812c622fdc2e48885178a1312034d305157e0634034863b0bda2a2c5348a4f150e507cab945ed8c76570c35490210f1a0ac452f85870bd91aa631d95c3196e161c63d89d08c773fec5508f2d196d06360c68625aeee0a0454d43f99a7229a218fc035271d0a063c6838f118e293a0c6cb1115022bcc5338a99155e1e6c56a85a30dfe0ac47f4838d24220e2ca14805b0f1e3f6a034caf314ce2a645578ad50b46570c2f9404d831a01546d2804d256a20bc8a980f90ee61d5433882810d5201a469583f9055e4ab41f2831e86df2a842558a9c863f1bd47638abf063e0dbc5298a9b10fa286c50f89ed11b22a14ae1828d0c4a391a1b7ca7515ee2a3452d8aa315920dbc188805d0be61e3c3c88de500b60e340ca8b4c863f2afc37a831f14ea2bdc5468a5b15462b241b78873062201742f9878f0f2228646f2805b071a26440ca819d20350c7e55f86f5063d0fe6433882d098e0fe218fca9b10fa286450d8a1f1296255c4f688d9150a570c76a8a6d14a647d4146950283fb29d451f805f03f901a61408069031a01346d2887f256a01548a980f90ee61d54394900b18d23b1c18f88570eee18ecb9c8ebc8eef5ce475e8d16863f3b1c54d882f10c20c3455f831f15662ad454d87770b963b1c558890f21aa29b4529819d1bbd0c7e53a8af7151a296c56c887705621bfc2f99211143250a41c6838b0f1e255c18f4b8d953e172c86a43f990ce20b49a594f3305a523a073c007001660b4018962301cd0a063388867105e0a0441692b5031a01a442e88a900aa36940268ec70eaa0fe40059547176e02dc0c98b8d09eb29cc5458aa109ea21f25c6ca9b121f3aac50c894b150a36bc53643f99e3a0fe42c14281a56a01a402a8da5009a1d54338882b05924ab42c183f508120a040f78777ae723b1c5588b491ad507be7ad852880d306346d2804d10ce4ad441787730ce214cc9828b8d0aaa01a44168abb156207bc42a8281255a1ddc686956a8eef19c4433882f00d220b41408f5b1a560154763875505924ab45c3858307ea1e0c2048531010221f450c8991121e364426d98491e7220446cc428190ce0154338802f0f8a3c3478e858307ee47720f7c773256a2e342aa8d2b031a1ddc156867110ce20bc034882d28060b240f78d2f076a1f1411a82809a5f3d6cc844d2b90ce22a469583ad28063d625c6c04d1b4a219c95a80550ee61d543388c69105e551c69743ad90ce22a4695889b113e1f0c1d6418da56a20bc338818d058f2e3481d418d831a01346d28867256a20bc02a87730eaa19c41638c691a5f2afc9828a9b156e3b1c55a85331d56286450d8a1f132227b446c8a53156229b414683231ad636b420488550b05063602a8da5009a4ad441787730eaa45640c697391a5e0d2475ecab3157e3b1c54d8ebd15ce29d452d8ac910e611ec1468323143e015c46c95bd02860f2a75ec015156a3aac50c8ca9293248bc02b808101a934be6d2804d031a1dcc417915900aa3b1c95a87551a2e18ee536887d1432287c4c888d91eea3af2163c4cf09b106368a98f5529e60ecc31d404d809a219c8a982c722a2130c26084e5001a44d40c688551a5d0636006882f00aa19c435d8181031945460268f55905e4eca163c04d10ce20bc8a986711eaa20b48308f05058e45427aac04d22a619c441584c30982003489a83b31ea945664548be8a28b520455a51358f8a1f0c9fc803101cf039cbb844039ade2a6a154c2a915550dbe57d8a5b24222a8a0c6c8670ea6114424391a2809b) (ReplayFast.packedGroup 6 0x37da909c0af06b20d4452793a3142d480654291538ab620c48b183492c8e218c37a871d002a454c8facab914a62a6c9d18a6ca3df11ccb738c5c8093013c02480d4a3d30acc0d346d58bf64fc2134c6d504d21b428f2c3932f7147769708876a3af2294bd7886b1a5f489c69751d18a9a0d2419e8d8498af0304c354941986a32fc951461390621c743098c57128131962a68c64a3931d847519241222e353a8e2c8310ab631c28ddc35b1f1146d6452886b0ace1204a7851a98f66469e455886b1cca3a2444d51a18b4e36fa8cfc5b11b7d242e2d1890aa337557c7ad51919ab25a3418086790de545f638981e10de114ee29d8c0f1a992fe69818bf924e945eea9f8c770de145e6bf58808932f12c42cf89969aa7033c43884bf1aa52d0641292488cdb0adc3364095968214b42948099012a50f25a0c827168253ca8bbc42d085e47228b3c5e92685458e55e875b1571454e03a855b1f0e01dc4589166a2a322b43d9965ca28b451409a8006a28b012c09a80f69a3322bc68c513b8a9610bc2944c9199221e848f25135a7f60c0a870c70f037930de41f8c372679425618a82b1236541961c79242a09717949b4504780be11ea81ed1431c1d40ae418855717ad11ae33b846a985b20c42ab8c2ca03712c481e4feb867a0aec0f38fea9fe30aec4188c43105a19e40064feb86062f6409d80a69fb763541854f239e460032627c55b2701179e2f38c4e9f731bfc6cccb81102636625bbcd2916ee52fa7c2c41f0dad30e62aa8c3897ab20bc38b8bd49eeb5a346f04289a3ae0a249588f598ce600327aacde109f93ce61a391ea9e5b172c2d1904725353c3645390549dcf20c42ad88629dab128401684812e313b460cd84d71d293af690a8a03186a16ccbed8e0a9d374cf493e88e3246646dc4424e7ba35e58645b64e2d872639ea712c7951bd70e444424ddf864e2cde7688b369b9b17242939273110536b62ed921f0c510b6615a805b05b1135e408881509ad369e744889e9b174ff49d74d178cf219ecb644d0d81ca59c267ec55909f633be077806a999f10cc6d54c7b894211fc2fb8e0698b3154c7e14c478dbe079c197c8d110590a16197828498731f3484a4c1f861e3faa1b8c2cd06e1305e43f90e0936f13444db4b99856238b25c6c87f1b992d4680295888fc719743f14a3d8cba63da487d4f327ad17ce19185f2918f002c67e4137827204da0f7c4c703dd21f64688fb88f5f307c0de439f80160e7a3cdc00b2b411e3e192924a8e5f199439744238a6a108a162c2c5199d1d9e03e8b988ebb1bdc3b3473fa9e65b2a370c4bf1b4d193626394768997132c32646a789962d42321c051182d16766f592ac89930b0c8f4425b8f7a362a077c4c1205501be09e825a801b01bc00640eb81d60032072c0e5001901f6077800c80cf019c006406b80d60032029c05300190126024800c808f011c006404f809e0032019c03300190026004807c81ef002407b40a9801202a2003c00701ed029600380a4814f001c05340ad800e02b21ddc3bb18ed0286264859d014231644358e248c7729642d18a548c4b3cb4550459d85764eb2264c82b09924eb2244d15309111326a7984c91056208c02880a307664e1c0c394d489cb2cf4420870114c5130e2fc88be886b1674c65434b882a2fea165c5bf216e043caa541fda0562fea03cc867005e00ac30782ec809b01548a980f90ee61d543388729256a010c073807903fa0a1c38d882f009a2afcc4c933715861cfc3c682cb10ea284c5fb8885071e4c6c7f642cb95422a7c79685df1b8d0b1e89d8a88809b1c6c0268e9b22da22d42998ab1105e28dc16389b50696168c1658873150228644c88642869729cc5508875064a311c50c42cb8b46177c107931500be4084441404d956248b4561804d058f2b5c51d820f00be29c2026cc6900990a1e3aa877322a603e402a804301ce1ca403c8da503fb2ac40fe8ab3156e172c55a41fd9d8e21cc0fe8ec7156e26d450c89912e72137426d8a1d137e284c4b58ca901962a6c5598ab520720f9c8a289810ae507f61aa932b050d01e695a882f0ce20b1c02a80e700f2010c417871b2f4e4ad43b987550ce20b2c4338d2b105e0d2c41682af15623be476381fd14da10d47558a19146e571c54d44359542471451e42cb9d8e20bc38d97a710e628644c88ab105962a045798a4b31ae2bfa165cc31146e2ad48fb805f204209ae81b8a7480f3010c417871b01ce454c3b98755275e30bc2a88e9f22da1d7403c94f319de3a94370407980861c6c2a880e7105e4ebc3b98c2f1d3e1d748b680552f4e4ad43aa867104d61aec0c982cb29ea45b4157837100f10b2e1fc878e84d7154420b800907ea515c98e852c81cf010c38d92b5105e01548a987730ce2039c13592810a9a36148b684151bc20b2c2d085bf216e3b9ca5985fb06650b2e43393dd22f210d2135c0432772039c417915304d616fc2ab9276850f2afc7b08ab7156a3aac5098bf71576376c561426b84d6039c7aa426b80aa09ac8328ab284d72adc02a804306aa4cac7b0826b0a661d5455a8eab143232a41438ae52b0663a2143c0550ee61d543128abe84d7039c41791531e0a105495694f481cf010c38d92b5105e01548a987550ce212f426184c1001a06b435d84e522da3bf41aa826b262e29b441584a701ce))) (q (q (ReplayFast.packedGroup 6 0x32667b845d03ca29ac53c8a4d07f203240fed35514f507960838183240e29420c1c2b1030506361868b09141e2a949b08183871e41f443a41079e520324a3196d30ec657a45528a5d0b522c02064c86f0c9a19dcb5940698c2e02dc55f855128ce032442e933700d219bca35864d085e1284083818d0c6a52b429580990306608a0c6c55110c619bc3268617016e51ac2178bc1031a01cc03585fb0042060e0d79786820f03242a88863157e519c99b80690cde193430b80b728d610bc250810710ba30bc00a8f1d176e06bc0bf82ad1c1e060c0c686410a4e034408a939c831b154429580c30ca9060e3378bb7030620b40d785c1082e14ac9db86b5182a07943be41078aa217bc63080c3017a195486b9689082e3fda034c551185e185c05b816500d217bc43896930b72041a034d305031a01a43aa85fd0ce221bc834418da58e0f242fe84c52eee3fb4bc9828131f62a0c66682a3139e15ac96c40c98aa2519c00a8617016e2afc06488b510ae17b4040809b0cae541c38686f50c2e02dc2a881650cae1a7c0c683c9155e2a643388bfb29ea507c1588609082a07f20c6c1650dea1c348a3869f0d0615440c68ffb1f96294454181c906220ac42ff418da83e06345278a91059e2a4c3388bfb29ea182420a82af03fb166c5da86bc831b0e3c0c68e330bfa166c0fe469f94d629e453495c313a1195e0b2870d0d06185c05b801100d217f45fd94f507ca0abc32b869f1501195e0b280110cae2abc5338af315aa507c2d188772112327232bc7690cad1a7e5358a79149a29a4ae181c912b5195e00886571506293c5458a87283e168c6468de500c2016c816465782ca004437a86571ff63f2c52881c9062217fe17985ff12b217244e98f8528ad195e1c78e2b0c7616a42c345fd87925244b4a875914c22c2c2d48aa88bdb330c29540c98e1a1544a3380150c2e02dc0b288611fae61842fe8c610a5614b4ada85f7193210cc00584a10bda0324a6e86570d7a094c5ba46578eaa01a22f6d8610e1a034432c81170d3e17b48b745fd8aa2218430b80b7018617f42e494bd0cae11fca2b45fd8aa2218418698611fae1c3437a946702ca17f453c89d114d117f60b28fd7157e1544a33870d30c2020443080bd061a185c05b85fd05622b0c2ffd36f144e255c17982f1071e321cbbb45fd8e1a1bd43418a83149e2a4454c878d059e4dbc5498c17144e2894a7a8bfb0b36252c4ab8d91186a0abc1f28bc11bba4274c7a416598d23694453891102ca2f9455d8a9b02ca244441793170e36294c0b2891117aa2af455f82cf8eb2329a108c791319105965d48165114e24444198861069e4c5c67c87210f761ee43fa8e890062195c098926082cb21ac67c8911114e05943d987c90f8e4154744887b0061059667c8211106250c41678e890f8a57848b1914910fe059480588fb056217f454242cf90fe05941088831201650c467c8ab91222229c44f827f0bfe21ec01887c311b6120caf091630286193c2cd8abf059e465454d42cf87122d4c50c8a1f2852272446c82b1078a0b3c1d98eff152121ee0168d568bff50dc67c421199f2244445393170422227c13f85ff0f721fd4bae80308bff229c4888861262e33e4786872106aa3a5c0168eca8423229c4888861262e059467c85ff1d1222643e287bb04fa09e4786872106aa21ec6c58a6d114e244443093170e420d1c786816504222ac451b8ab30a7223f2108c8a71222218498b872104220d1caf086f515723ca46ca840909ee209c4158d5e9b2b3a748914d8b80a2129c4da84fb2926372a43dccf91d121eec7868165114e244443093170e420d1c3e295e1061a1bd455c859b1e52362c43d8a191392252c3498a6d08123a7447d908105ad362e5588abf14da2d4c629d0bd143125a60298968982b09fcb4b4165914e244467c8d8b18a617e40b287c90f8e4694b7c803082cb229c4888cf91b16314c9fe88610bf2185c390834f016e3054a2b848d27ee0594433983298a717e43dd87b90fea00c432b8131025e314c76b4cf9914e33e26afc19111a133e64358d4911360ed474445fd914e21ac1d98d951bf2352476b83490bfe3a242fe827922e5244667c83b7076a00c4453886b1d12226c3dc8da50aae014448889cf186a2afc55e8ab125d62ad2488ccf9076e0ed401888a710d63a2444d87b9157e15442ab8ab115662ea42a88cf907460edc1da8031114e21ac744889b1b4a2a6c24183b3071221fc2ab900b0aba14cc0288abd156a2aec51b8a850eb2168c33289112c720c644398e41285229b45298a19143e0ae415b8d5f1322236455c918f231a457a67cc87f0aa2155c805855d0a66229c6cf8cf910d62ea46a49261113e60cc2e48e890bfa09e48b98f01133249de61a9273957a3b2455f48fd90d6227c2e4887f20163c044cc8bff12422ac40288a6d11fa34a4934c5a3156945ce43582c322e6531218ed87d14620c745344fa79f4e3f5282ac8a720a94986453886b2f5e369a82ad4f91b4d05964538861262e1c8482a9469297a0d540b24ba9914e21ac2b38ba91d1149462a890daa4971c5463f4d6f8cee20c4161903b10de497c4688d8f046e506caa8803128da3a12510cd6f144249d2924ca19144e3b4c472523d8b3e12c4a40872d285148b65098874a4470e74aac4df7938e30d434988730812) (ReplayFast.packedGroup 6 0x18ac3c18b87033e1f443f08a0f0de21bac0c58af31eb64704199941514712bce9568a1312d621ac2818d67076a09d42e4837701b6012c875852d20622ac2507c783033e2e1c3f0862b10d610bc0188a0f103619bc7948a3726922732507c19f0f061f44b5986ed105e077c4e8cf29139b33dc8fa47e1904e53cc37586ed085e5e12315ca6d157e21ac2cf89cd1bde286450e8a1f132226fc46c98d70c561f8454e462b864a18aa4e6ca7b155221dc1928a1d143e26fc46c862a8fc3067c614830d157e21ac6f78a1d143e26fc46c8a9b0c571e0c0a883c507960e243f088a30b9218aa31dc2bd10d620cc31d8c7492cf5b9453140879c5a2f84043495b8ed221d23ecc5d524d618a43ec8e4d14324dea4accabf156a2af45298ab915663c545428a6d11b712c446d475795ce296c57c8af5151a29d4258875711b7197c7f1478789620c4c15892d0833f067c70188da833f2af43c1819f1b023baa0cfcabf033e2af43c387f382ca2b0a0cfcabd12221c3479487150dea2afc8fa89110e1a1c5437a878b156e01de5298f2915360a3403b8a37156a2ae44af929a80ef20cc00a835100ee4fb450c8a1b143e27244c889ed11b22ac455a8ab925fa064c0cf87f323ee015c66e47f3851a391cb9c87cd150a0c5c69987f280ef0d442ad807717f9244655f88fd95761e1455e48e190d62e4246dc0511585229e7f8973c8e8f21b441882c3264e1d1a43dcaa715225ddc72c4747906212fc436903b20c25274bc784c90b2e455c018964f0e8d1fd62a884c728ae14b42fd98588f831c347c74791956a1f043c8854d0aa215542998abf28322b0cace8ab1146e21ec6dc862902a22a6c3fa899131ae53223fac9a7143237bc94d87f490f756745588c7309b51fd62e7857127b6032c1f4846908262ef422347d39432264455894cb09b91f062818cfa8f2315342a880cf1d8d1b963c392ba8d97428c89446a5915e4a5c6d34145872605122ffd04b11de46dc87841b98bfe06e45e845ff906a17fc173469f8b9617549af465790e2033c25f88311059192e3c985e31f7519067db86bb0d6a05fc3f68e0e8c771c3441784bd2a61182695681f68bff20a48b495488bfb19d47ac45ed882a1af22e9c86b06ed170643883768b5330d4763887681ab035408791548b0f21acb5945818aaa2f5c034456b913622741da8f5a89ab3a24c8444c5885a4ab2244d1d714f90f6653c8a4d10fe29f437f869e87a70ad41598b4c878f06d410c4107897a01c42a892b5020e0f1c31a85bf178a0ccc87490ce878f4a8c8668071256a42dc2a8811507910a0622e88c114bd06365578b09031a2c6a083c071078e0a0425e83c728ae17ec2fb80310aa214b461386f510c24ad4038816524a20d1c17f8721020e166c2df83c909fa102496990570f825e046e68f3087934e049e4873e820f01c42a890b72926041a1e3c55110c2309c25e807107920f1c92883470daa1c84a49842f085a1b94a5e8031200a149c1d7830a879312f42a890ce878f43342a88861184e4ad40388d850e2a31a41ad4281897a1544a2b852d0bf652ccc2c841909f907962c08df7144903261bf94ac80e315440648c6d06a201c425e92c12b2e01d432586352b7a379a038c0c90aa20794140946700e20054a9280110aa2519c9e986f5157e05941e4809b126e36d41ec838902860f1c5578a672eb22c421e3ce4f2eb64df4516863b0c4a236414683c68793004415682bd0ce253d4a7981b1046e1b2c7a484890fa50ab61e48e4f054618ec3128587051a0ab42d1960b150e578c567838f1c3a1d642b695b8855b2a2c576971b139a3eb2151c2a31506293c5488a932d2a4b6c35242a385465ddc1c797932e8663ea151ce4f2eb632dc513875912ae36445548b0b14c20c5c7dc428182ca2b0c0fe87cd01924f4c38a81e5157e0a043b182a3153a2954543828d062e259c43a42a38ec6059406782ad0c7618942d18fed26aa2bb415187831ddd0ab63b18a9b150a21cc5098bf702ca0e3c65b90b30f060a8c530828d062e259a151c86f0cee516ca7982371af65ff2140c0cf154a58ac52e8a8f15962ba418b896723f107f60b29736820f31ec32c40c982ca2b0c034816501920794083871528c6185c05b82812da60ac42a89891061e0e3c60d81e500d2032408387153122059430b80b705025b4c1c79463061e15440fe852b0102174c69b41fdb1220594b698c35157e17249b78a2712ae2d4c0fe8b008503154436a8c590bee214a0fec8770d9e331484684d511c1079645a8fd6820f032403487210f9a185c05b85511e6a005437a8abf0502041c43085ed01320a8c0fe8aa514a229ac3b1831103c907f62a895c3071e0ab4794818303fa29da156c86f2b4e5504b1a842d1a8e1bcc15785c90386365a151ca8f1506293c53487632745041e03480c90e421f3414086f5157e041c5478a830ec6484a140c16500d22afc5578b09150206364608a66820f0c340b285510c2e02dc03480c90e423cd43e686f5157e02bc0838f29031a07941c7818303fb07f452641e594a2481c5354107861a1f342a8886f2b4e12b4416842d055e14a429685c90bde17eca1f80bd2a82573c92f87530de61d541e9843b038653746cb935b154103260b28551015e185c05b8069185e218c99b8abf2f4e041c0c68cf7061a2b0c06492131505)) (q (ReplayFast.packedGroup 6 0x3f2c8e785331fda374c51f85131aee107c25386ef28b6070c53a83130a153fb65128c35019e2b2476389b510e64c543b18af49fc714cc33b886f0e2a1bac376841f0386076c83a8fe31591075e1aa871531662b0c8e785330fae220c3c1901110de577433b86eb0dda107c0e18fe31592075c0678ad9210e2b9a0ebc6770e2a075c3e895a69fc714cc6e9854d11a228fc56c945b1d8629d27e5caa3240a2bea7b6c5b31ed92e661878b989f73209c40e94f302fe1ada7d8c81b0cf633ea7d5c8272551135643588ab234e39943dc84d48bfb17f435d4da5860636941854f999eb65462753cea7035623426dac4bd0ab63f146da81331c013e3e4598f889f0b10b43fa4f6b865643f2632c7730cee31927acc6771c213d2657f854115a93cd61b287529e6319f422793a92d7e5a2278ad4df1abd3c3643b85a70b4a23aa68ec54500be347243ec8310d6e06b40da887c9dff22c438e885c9ddf155c5ea4b3590624b0459a94e70b853bae41a8bb90ef25c3276bc40909f13b2eb4696709cb3219c45787bd1cb13b1656585a315d13aee32e8ada9d2f12c454f4637900a201c37686eb093a18dc746d38b03d5396644e94fb1135391e43386710f5a1d2a70ec719257d379e24398d10d793776121953b02e937361eb8ec49b970b3418e8a4f062628ba344c713257d05d634481749aaf355c43b4db3803e17121f6c3ed0ae241d422c8f7908e2104c7d884269b4f21c4a6f857d226e443c5e24da5868a49626cfc7091635365e3378b388247537c2de81229b2b13440674d8b80fe0024afa90050609173695088712cda3f7c2cb4495892a17343134d7b9e0a00826afd05b0c1e163a6abc59b09f110d62e884349a8f109423884770ae12e2e41482af171534ce9508119022a4fa422796709a13026c1858e8503d234240184d27ae965cac1824d0d90e216e407985f51a1d34262a994f30da933ee03584fc941f002c33f8a0e99f31d7c8e44cdf84a6521a658d005105927be54f89ef1961329e4418ca7110933768778a41151e47ec56d4ccda1de1174abe4cc58ec621cc5098bf7143226444418887267e1e4c0928b4b12fe331422c840d088d331686984e1006e4062661d80d282e330c2e7845d15d5330e57785cf15f5329e66f8fec95db2bb42d18ace993b5d3c3a44c87813e3432636cc6d25350b861708bc098db3aec50c4c658f563a347ec41b980ea06e2630c6772b4d30669518bc1017a37825fec67720752f9683b92b51c620d6a5f0c54d106238c46328d84977b12f42a688311b660cca5dac06b09f52ea6437903b05863c844688237141d21f643e802096eb20c40834b4d81323c7a579c23716e5283e3a58fab0ea127be2ef8aa09223168c434c5df25dd1e9643f82e914f229c453983f9149a1e9491847df8eb21f761c793568f1722d44f7434f869e3bf20c6c18d00ed1e2645485812525065e435802f0056183c6b3407780ee2acc55b878b0f122afc48880771f32065c02886c1157a2a1455a87590b9648f43ee82b12e72374c1608a6c8fbb172c755923d2902286415c82b719523dcc286478b8f1207dc7cc819700a241723c4c0771f320144aca8ab28f0f2b645468ae714ea1e1c51f41978f06067c488807703ee21a40628e0320163e640288abf156e065c54d40c597b6492c0f087df0ac220a40628d60832f3b1cb9c8abd15622acc5298ab50f161e2472085cb0eb24b7c86a8a1914262874221843d139226444b589bf1aba15cc6b49285086a00dc3ee88ef032e49e2434cf9900a207dc03b8abf033e1fcc55b8abd153628dc5598ab50a7a05442e5875910d127f63ac8eaa8fe70d2477347dfa206492c0f083471a1220a4181824d2439161e45485811ff262ca2c0c819113a514c44d45198d7605fc2c1423f86ae3b9a03bc07703ef380c3c18d811585063670187f281ab0d5cc5f4077922201dc06a90770aa2067c41787831ed606343e88609117903560cf80771852035440d88630aa23e640288ec71e52344c0cf891100ee30a406a881b317e218c2a88f9900a23ca455f851914da14cc55b8abd1d8e2ac45a4867b1052206c54d94cb09ba21cc02b8a1f13fa0b9c46c8c0503262a1451b8ab90632054497e87df079503567018ac300ee067c0fb891110c650c440c87830dd610bc376818d185201440b2823f1eb630640ef80150a32035406b45199d8e3ca4507423f8dd610bc29588a3027658ea0fbc9110f06067c37587d11c0658bc0fb88191096226c56141f79222067c3c18077031a1f442c38f98831b209c40e86eb0a32218a03bc911157e067c3c18abd0f1606347cc805102ca16040fb882729e61bb40ed817f047e403403b41f78b0224440cf878303ee2bcc33791430dd92bce0fb8f9902ca01442c08ec7031a3ca45368a0f96922adc55894cb053107de7cc8911033e1e0c50787d12a9220cc0fb4a0f869e3e640b28051157e2af43c5891100ef2adc67b80768b033e64488819f0f061f446138581104220a4337867b0c56011cb64800d178a2254729462b897a153441892d309f916064188f99097a24440cf87830fa2161a0c6c55506a20d644888e030c562a040c6882f0b021f8645e8be48c572a6c0b2835106b21e0c488819f0fa21b0455f862b1a4e29d452d88c115ea20bc304462b80a20d444888ab514da167c43b8a191322) (ReplayFast.packedGroup 6 0x177c55a450995ba2b843c685089d430c3c837904e9c870e3c044932526c629ca6ccc3171b3121ee43d8b009c6b42345384e118cba4b3a575d777154e297c57591d5246137c652f845d14b914260e48883144e255c6548d910da61b5c4088813156607247808a370a12613a577c90d0bbe33345774d87b01a62444868eb7176535de75b8a309acb458c4398cc514262fdcbe395eb0baa511234fcaa30d3e2a7a689ca9b1d6e28da683c5711317262c50e887699cb1c5c5dc8e34998b29c452b8a9f1d422a225dfca6d176f294c54d8ea115092e6653b8a8f26c22a947218a5c90f729e443d8a5e972b458c6e088d391a62ae25c7ca65160e2c3cc468b1496e321bc5074af394ca2c1c58a88d7161e344cc464ae7a95a42da56bc753090e3c2a550cb711c212a2e778911e8f1322b49138788848b09b412249efb0a22b824cec83d108a2674531925b1609271699f8e812475242e57785a315a1213652b870915c11f563ea8a5714462b823ead215108229543848ad08fa7168c255876321aa21cc5098bf712d6359466285728f133394018475ba2c63aaa312c4b112a1180e81992a289eb17dc62c42c5868a0b121e6d68d075e55da1b7c82715e653ca17bc6750ce633ea163c3e912de25fc209875b088d0a0e16d8a74821f0c2c182834523c1039676394cb05322ada03fcc69103a19dc38a807f0dd61efc087945f0aa21554072410f8cee1c5403f86eb0f062e540eb88311fb22afc5618313144a30d427a407f83ae20c45ca8833286220bc40f8ac30cee1c5420f82f700fe043c87b81c30cae26d414182c7146a2a7c54e8aa10c4a35d2163c2b11df24ed44aa8c3518c6268c43a928f07990a0e5448a33150e2a2c02f85390bbe242a087cac3157e043c3c186ed0386195c1978a191322255c65489ef276a0b1a087c59d157d01fe17b881d177e1c54216842f0062004c03f80e50bf6154478f809f025e076ca5e884d2a5d03964189431019e30c476388770fa61634558407f977e00c45ca88310e2a43dc0ed80cf103a027c78f87ab0cee20cc77c88312862207c40c8ec70c0614ac425807f01ca3d0c76d947080ff63b4141967100fe043c24f8141100a0e243aa88751432287c4c888d907860dbc8cb4603906220cc40f881d1032514c09c949b2ce10bde20f8b95103e207440c81d70cee2efc38a835905ee1bb40e181db0c0633b43c487d12006155468380990a5604e4b38806728423d0a3c4c83115865ce454d883128621e244aa8999276a38244e247899062207c61a88770cae3b1a301d43115862afc27a8a1912ae2a149da8a9a89eb20c441784f485ef20c44178ac30f061eac3df8abf00620bdc2cec313144a30d427ac0cf065f21dc5a98ec48627033c65342f7903a155404c88651e3e22f20ebc3130e2a1ef41ac850b157e2efc3c4867724960cbc6e9805102ca3b1c37582f70b3a4ad4a10825b0eaa16a40c981d709e916a635d83f5176d075e38a867700a205943de878924962efc19783131ba63b1c17b83592e72142c55f859d256a1baca10825b0eaa16a443f900b083e21cc50c894b1952494c5518a8d03ae29d46d78eaf03260ffc5db45a995b22a7c5448ad7158a29c4755830f056228646f289910326403c6b5459d956621fc80597390cee1ef4375841f10ce014428985c92b320edc0188cb51e69144e2868999156e30d455a8373a5362ae217bc3130e2a1ef41ac850b157e374c33b8bbf0f12492c37681db065e059440e881f105e50c4b9c8ab310fe402c0288ec70cee1ef437681c30dd6107c43385130b9238247c0959905621d8c1c483b7006232d44f8875306e6167402b9671010214446c382f68b3b017434f8f028a2714344cc8c35156247e46f88ae88a1722942c087d4862728dc0b287150f7a1e2433b924b0dd6107c37681c3177e0cbc028831315422b9c56b90491516142c95a8a728a1705442858b990b920e24acc4313946e059438a87bd0f1219dc9258bbf065e0144189958b1c122a0c5468a890b3e054429e8629137630d44cf857108763aac3aa825a862728dc38a86770f7a2efc3c486ed065e070c375841f02ca0c4c5518a9f0a265f8a189c1650e2a1ef433b86ed177e076c197805110ce167456c84b10b520c4c0eb82548b531c545df87bd0cee1bb40ed832f02ca2b6451b80890dd6107c02888670a2226640eb82550b51167651b8715177e0cbc2cf901b1565144e2e5850b8a7a3b0a197c6770f7a5632189cac90e2a1ef43c48aa3177e14cc9538a751d8e3fa45c78359239e2074b9c829f9eb6567a12ac831065d075e33b8bbf0e2a207c41582af057a4ab453a81d71586014494987bd13e22b9c55186eb0fa200c4187841f07ea0ff456c83b704b612c4acc87550b9221d48b88a1900ae32a42868fe309fa3e8a0ebc2bd14ea4ab4157881f0e2a21fc0eb8ad926921f4451f87ab0b42033c5648b8f06263b1c64641d784aa0d540eb42558cee2a8c12a8aa3053e2b9c174838f195a289c4ab850b2dea374c6e48ac88a174d8c6fd8533254d0a7e06786571ba60af41618a3f14ea180c54642558cee140c43f8f61019e195c6e982bd058628fc53a85d71519075e38a86770a0621fc0eb85c91ec2033c32b8e190b3a0a7c12a821f1ba6004a0ebd267151a0efc7e581d70cee21bc5138ca912ae1c5428183bf06aa)))) (q (q (q (ReplayFast.packedGroup 6 0x31e63378c790d6d31963858c64874b0e940184e3d9f1a54f2706c355265523b61a3871511d9304e6098a369c1338346f041dfa9ae076c0ef90c10062027c5e243c980620ebc08a8825079243a47ed8432870b0e1463749eb8aae22c463749e793d6279c6c88bf7070537ee802968d257136de6db8de09b0f43345de4d77914a2e7c8e984812a7935965e584fa9a670af411b82549a1b29ac5108a70995f04bc0888387000e5c0c18097b48373156c1a881b8982714f47804217842e10548e84217897a474410b8f74982312f48484c0d805e1ee4aa74bdf83565a025adc00d09f506e603a81b92a362342453c8a71fd623425aac02f00563c92596c02f105a4ec45ef4b1d95d2442c5474a7394ea1c163828a6a942331d42be92ac8e831054956470594d235dc538469f947e2b6454680891bf5190632087051421190653186fb1619173646884bd03ce3eaa2bec42d1f2113ce26688d089e33adc4a78a810b3e014453944579e7a115c2348b6b2fed13ae295952921d10f1e6568a5085130a24988425184a20f1a266c1db1f690bfe80282ff2ce110de00f81a5049a2eea202c66f0c810a2638c833905110be63808a52840f3324a9f9455006106f63c68a09140227b45fb90bb0fc905ae294842f297904c60c684cc81e30b0c103803081530674739406f948214fc56d405590e200ac07981bd00160be402a82bd2b0a04fc1bf8b5a80ab0be4634806f037a002c02a80f3005612fc43881310152172409f95872b0a20a4078816b144a30d420285cd09ed10162cd845282d70144561816b2f8d03c643881bd00160be4079802b015204fcac2882900a204c41d095870b922b0c6348055005a12fc2ad80f120b6166c2738453080e284c21b8bf702d70834bb7888303d61c4460840f185f201bc0de802d097e15ec72a84ff1fe2007c9c040a990e200ac07982f902620e840288ac318d2343402a806f037a002c01684bf1c7a16645aa859b0b7a39542028b3904aa02a48b18453142603c42ad816b02820e2465b8c4d0f0601dc3888f1a81e301442298a1317ee458c56184bf09fa015c0788e090d3e38d4657805d14e903c60288ac32f8e5dbc0788711235502a656180a90ab602f48f59345117a429c6b243a1897e5bfc5aa833282630be4098805518d203cc25f887100565bfc5aa8e3d0b3601bc0de8599080a2ce401596ff00a2304c7038081013214cc1d0832109d3280c61a845287432a5c5568a7f193638aa17cc1bd097e21c4227867d20b6537c12b96be826306f400580f3005621c409882c3040f0ec4ac2413180a2343402a8c6922c604c467196151dc504c658e8af111ae326cb1840bd818e02f427e40d3a9c63702037c1bd001603cc0158871103e01bc06983a109e25612069c0511a1a20c40378839103e206c0de800b00aa03cc25f887102620e2409f83b131a638f46068b55165a166c27480d30a52081c17c8453a2c621ca17cca13189a2b0a103c6ef0dea2b048b18dc081a703cc0de800b103e20e40378131027e38f427484bf10e230345aa83b10a52034a098c0f3005621c489b95851a660e1a069c1bd106201440e18d0d00de20e402a80f310e20e2409f81311c7a30342cd84f309d2034c6a5916310e62864509895718b62fdc50a92cd064231f457141bd81e621c402892ad05f2114c71e8b5b0b3644dc1178389179e06f440d874b0f065ca2069c0d301a2081c1ae41bd81e6114c71e8d0d10e24ab45ad9137074201442be88bb05f2093c5e783b1027612fc2cc8055095a20b4b3886770e8213ac03581bd100e14ac5618d872da515f607984531c7a21c45ad8051255a44dc1d082f906fe34341d8813b0712166c25f8ac31d0612b4b38805710ee284c5fb88871c121a7c71a8fe9195e29d2229c2f9255a04fc09e84f085f312fc43892ad005a0be409f857d08a6416a266d40d162913166918b0680ab03cc01684bf10e213342628055255a44dca6f8b5b20b604f422984f190e203cc89b97711a66008202ac87109e201545b097cf259113c620a867300161334262883501e600ac4389585057a3fc470b90e109e13fc625f94df09fe04546348386899b20d407984bf099a537c5f7948709fd2fbe41a84bf10e210545fd95ae899b20d407984bf10e2133420a92ad17f657ec89b44cd906a12fc438824701e6133489b8829057a3fdc38d84f19fba61ba266c051158620d468680f3097e0e2409f8e831c7a2fbc2cd870d0e2e5b74aa18c4d1afd131643880f3027e2d6c41a84bf099a13c45f781bd097e20d409f887101e62d6c26684f117de438427e83b107424ad409d81311a1a1314b16856489e321c4079813f16b604ec41a84bf101e57ec20a8055255a2814b3844c590e2304c2628c74899b03cc1d883a1027e38f44388b5b256a20d425f84eb09e22fbc26690e1002a0d7435644cd897e20d443880f31c7a13ac2de93c927022fec2664bef805a385c5f7867305f13fb611b97f492f725ec4bb875d0336007406e88c4990f20944118c869fc7027cb384fcb8ec21d7c4714af195fa2b8caed85cb00a22bc27d1d8230a553d0ec1a85109e6b4bdc56249c58ab628da1cbc4b1259e268c47d8397133226ec5128d1513893c0e97b8acc9a27344c55948cb91962462762ca71096229ca75dcebb15b93b0e7618ab2848b0f8c12283769d87) (ReplayFast.packedGroup 6 0x25fc0108b6701f2138407083e908b20ad420990b5088d0f462e78bf712d6221c99f93bf0ae60494651415389a2033c55a84ab05d20efc8fc92ef14262fdc4b58887008b4cfc2b88573024a11d46514003956e000c8f68a1312d62b0c2688819105e51d440d85ab019e2ad425585cf0ae210ec6e288830f063b92001cab70b5636f4022901b00062eb4561400382a60e242688ab70b562b0c06a804520360e7445e80031ef65ce443b8a13143a2fdc4df8c7d1e7d0dce7d08ab282a7054c001cab715861c34022901b09a203542d580cf156a0dcc4da97390d820ba455f88771566220c99f8a19142628746288ca9137e459c3ec800282a7134455b85ab15860354022901b07a222f47bd9739019e2ad44da8abf10ee28645098a1d13222fdc4b589bf136e35ac2b885730c52125479f80cb07d203f401b811d279a2604726933f02a50f4655b85ab1586011480d83d10cee19bc6e243d181aa134455b8ac3008a16ac80d83432ab2079c43185610586543c69395f5085644821c2c08117ce405a022c0d509a21aa402280110f220e12022c0d50d52134460287cd1b2a1e442138c6f117a0f4402246a981aa2adc26886a9143226443f087cd019e50722c6c58d14d91f863548a1317ee28644c880d5156e2b0c2688011156a2afc25585cf0fc2376cabf47e1a00e483445e46a9a3da2ada213d0b90fc1035626890d301aa42fc51240d5956e2b0c2e784ab0ad2109c41784d10b5625e406a88831bfa136c204906f30e25f1c9e18ff306ae1aa47519028a0df2b0c4418783105e4dbcbcc8671009a21bc35a86bd0e961c6c1bc89f49bfb1344b9c988b22062aec7eb878d11662afa06acab7084e25e456184ab105e1a0c26885ab0e1a37f43aa87c10812136cb9c988b01aa440a6fecac30b9e4cfc4418887095616ac7559481142611d44b58573024a23bc5a5896d122e2d9c27083e908b2104a5b3c0371bf925e62d58c72884f44246ca8ab5084e2a1455b85ab1b7a2b0c55b85cf110616ac5b38979192d2d9e5b38aba92f32adc2d58ac311662ae476985cf267e12ac2688abb0cba4efc47d88f3056237cca1897391fae622a213cab71586365455a85cf095644242d586c1084e1f5c4bc8a1914262fdc4b58571087641bc8b18a851da640dc443933f288611d439688f3272e23ea837c8b30e2219dc83787ab1fb243dc7c68cf5176207aa4bcc8b30e2221cc229875520de1eac87b88052af251bc0f581870e99109e8f68ac30b9e0dcc99f8883110e16ac6e283790d8212ac50c8a13132225ac55f85730f2604945428ab914da23cc3e9876305620a644bc8a5328520d5c38a807f239e5e9c3308533084e4dca1b9ca25186a0dcc55f4dc5831a37142295109956e134486994751586440e542934f153543f68fc8ab4a1e33cb453b50ef946229c45348cc7133247ea738caf715f6296c37f8af9031a1d648084581914a1ecc2c08e709fe720bc4598ff2a1c3360445483432066488c640848f280d435e268847b1569334e4178cd2a1a7033c55a50b9905e1c341a193bd20ee033c3c840a1867a02823b5c25b22c5187e3b588ed0c3d3b5676a90b8a19f154451d49d58f161c346168fa48dcb275447b856f0dc92f9e4cc8ca917fe289c5f384dca19b412c99f8b4a9fdb07647f65059a0b205525f0cd8717c142f676d822f2f1e1d34264844d006142ce23790b28d2f45fc34b50b391de5fa24c4c499003a2622851c13f18ed42466b79073acc24fba6bbc0eb2ce1092e0d78a050496585a642c6f7139e27a464286bf0fc6231483948f58dee19744d188f52246273c4f489d918e31afc10e461d84ea1872173c051057631c4173811507664e1c49b81ed228a5dc2638ce6b104e219c9d58c711d16224ca11874a98e305fc0f64b9f87665ff2306c1650f66327c7a18d768a3b22940b287110f6616042858c710e9e42444108b9f244e183428e917aa12333243768c6b31da08148e9474f914a1c443d9858118e230f4450851d0e9d4226417886b048d421e005842b2b49116e58a845b163142067a188a2a0ff21ac01583b72b09131e33984c711c141f64188f830cde1c34884504990e220a4824506f80fe4812474c67110ce1c343de8fe11c1e54048d181ea873723a41cd506992762d2a82dc59f156d41560859144a09319ccbc79800a06721ac6fc501b956e2acc2ea85cb158640660288ab4a0232bdc57d8a5b20fe595a807cf610acf21ac2b344038806294a17bc82705ed1b6e19586da9ff3206c41384fa9fef2b6c570890d25364f5236dc70703421b6a6abc12d026a035a17bc83505ed08f616e912900ae1a5c2048d56843b1e14799973b0fca08f4892421b8436093410e4ff1a2ae183a7f5d3711dc5257e4af8874929b042c264493383420ac418882d5129a318c3b7893298871e4c5a5461f9886187a704d2a31c122f02615c71510620d1c3b58c2a9fb70d647734e7d906212f42a68e7c993b0ff464e4fb58ce220bc38d81d701ce1adc35a81ad082a4ab412a4db5905e15548b680151b6a30e27c8c67101ce2ea2658c82f0cde1c5c2e68cb11f2231e40f394d7040e55445a04f91a56a20bc7bbcfdd1fcd010e417867100862ea27bac3b331f2543409e81391edd32762148c9c9e8700bc015860e925f23cc49781d09e4b20545e98ca51e853ade01787c91eed)) (q (ReplayFast.packedGroup 6 0x80c452811d111a072c80d834900a22ad42558ab70b56005416193871a4e0c140f3848b090e57d47c98f1b0cf24ffc42a93ed143228744c889bf09ba18a402b814301b1080e001803d011e04746a481cb8f9a0d2444888992a320ee47bd86e32ad1047601e808f0692000c08e87c727f20b0c693411da346000a050d1630805023e01e8003011e466c001803d011e468c3e387c92ac64fe40188e852a7253ccaad83e10a61023e0018051156a47e42688003011e15841d4408f956e16ac50e89bf09a2572c80d8f3f0c5228647268a36807b1344050803d0ac2028401e8ab3157602bc299901b05d2000c0288ab509562adc2d584d1023a47e46dd8a191436284c4c88ca9293225ac26d8fef084640e42b8845907d2047c0478e51120e25bc163825d0825047600180d5157d040625585ab23f236ec50c8a13143a26444b589bf09ba136c2b8857301960fa408e8413053225b201ec00301420ea480d8051156a12ac55b85ab09a247e450c8a13143a2644654896b137e15cc01e810111ee01040e58a6d067a5ce4a4c8a9b1b76015c6ce81432b7a28da0e5c68320362adc1598ab30a6a39bc1f38d70820300f434180030142014455a91f9143a26fc55b901b0b5628646548991020229b455981538a6a41d41f88d688203000c0288ab5156e16ac050901b09560ea48fc8a1312d615c41f98a1d137e15cc50c899109a232547cd973929322a6c55986651b76136c06580370202260201ecab70b56028480d81530006014455a91f9157e2864654899107a600f40e5983b2bc23aec15d833d192a31bc03c85351fde3574173808100ae5a041018d608397000c0288ab50142406c2558ab70b56054c1d491f9142625ac2b988f7008200f41e982e909a2072c19e9739095616ac8fc8a1312d615cc50c89911b76137408e80572c96064c1c2806311fe0a6648a8b66839747e450e89bf143232a42d58a7114d629dc53c85351fde3cb4c66984d0846394201ec00300a22ad4050901b09562adc2d58153075247e4509896b0ae615c450e89bf143232a44c882cd157e00f447b82af07660a640e5403d9d7614d483a8d69007a3de41f843d382a6000c050901b00a22ad455b881f105e50c455f83d30766072e25585ab23f2284c4b585730ae228646c889c9060a0c0c04081c3039614d475d8add15b633cc64197d718da0fbc4bd8d46839712ac2d591f91b7628645098a1d139226446548d9112d626fc26d90250b5a48bc2b88573092a032c1f48ebb15ba2b6c679811d0eba072a1e9c82f1066000c05083a902a60a661a4834705310ea61d48343115245641dcd22b103251849e540a180060354050438595562a946368aa68533000c0288ab5156e0a645558aa5154e29ac52881a118d90a6617e8ab70b5621dc50c8a1f1322236455f8299247235146258a2e853328c45268a77051a1d8c4af40a187a6000c28b838500a22ad42558ab70b561344c4580a1077229b4998829887730d1c431800300a22ad42558ab70b5647e450c899109ba015cb408bdf04062f64745968d27f20ee421481ee81430f4c001851722b20e140508721192a109a28bc3d3070a02840018ab70b5613442a188a511522164161869519ee109c9e381930b0a219c73582e70a2e0bb2213ca6d0006014455a84ab156e16ac14c8427157e26543b188d91a891a5600183b30a86216400188a507a60e140508ab70b56134418283030146147c0ee80312a5a458c2298427143229b44e4930903262ae455d942d1c09150e001886b0142000c72d91632bc214cc1e9838500a22ad42558ab70b56109c5a484dd08a629b402b8a19067a592cc4b89c903261bd434a8ab8884f000c0288ab509562adc2d58b4905310f4e1c283d287770eec00143d3800650c41ddc051156a13448fc8a19132203921c2c0030692155404d8385103a207c7e18fb3060e182c1dd438580061554734809b069213448038c39058a53cc6128fc28143000c41780a1222636d2050c4d1014230c41c240a18142000a1c2c00300a22ad42688a6d208e28da0a9c00301ab22944358f752065000e354800301aa2adc56184d10b560e145ee871100222ad42e78152870b1aa406a84d115862adc3c88d95156a0e141e985330a863ce451b8c392e710f4e16685cf0b564cec99f904b23f2287403189bf11fe3ffc4774063895628645098a1d132225ac4df84dd0ae63674942803700c50e16536838501aa2adc2d58ac30f22365455a85cf0586109c977886f17050e1606a8ab70b562b0c3c88d95156a173c16184ab00061f5c36087d90fc251d4443933f20960e241c28877084e284c437896b2886458c2b8872d088611041e9942892f30acc46243858fb21b0406a8ab70b562b0c6ca8ab50b9e0b0c25580030fae29dc1c28d9d137626e461a8e4928850e162e784ab05d213445188a171f660c14538973907091f8656185cf0b564bba3ecc0030e22035455b85ab1586365455a85cf058619bc743911b0cde000c38886a901aa13440c2860703ce14641fa8f1c8f2313448698ab71586173c25580d505d216ac0228d7e8d53035455b8ac309a216ac40c881f2862033c55a85cf02a6109c54d404597ee25ac44380451105109e2e784ab0b5621dc50c8a1325de26445fb896b110e4cfc82585710ae60e2423a80db11de2d2c89b896d122e) (ReplayFast.packedGroup 6 0x4ad40728049203600dc01e800300a22ad455b84d10ac2160442e97b110360624a18411da56a039401b84d10092572c80d803d0006014455a8ab70b561c44bd88ab3150a28dc5bf90f081cb1a0c01b84d10092572c80d800300a22ad40808ab6814300dc26880492b96406c01e800300a22ad42558ab70b561c540508683105e19bc95a90ef208e21dc5198a3b143228741588991195226fc062c15311f5028695a800303ae00dc26880492b96406c01e8051156a12ac55b85ab014252dc9418453143228744c8894b137e137426d983d1b3a24a451840a18006075c8b18049006e00f40288ab509562adc2d584d1252650c49f68a19132260f481498d7056228ec0508a408093012401b8ab709a2000c0eb80c522c601442d58b4901ca4ad453640c58092000c706866f105e075c38a803700a22ad42558ab70b561344c4580130a3a0e7c0db89ff29e618243e8842d080e1f24204951109b602044ca899112262864c2092df097501260018049017322a47b1404980062adc28e8049031a0b1c0e54049800600f401b851d0d82014455a887f156e01243868abf0e523c5c268988b0b5633dc54d8a8523f2286c50e8a1f13da26fc46c80c5092a10d43d480b902a228da024c0030f7a219c15f803d0a3a080c26880490fa21bac425962f023a5662163c003006e2adc31d91be857f3d8c0014049806e2adc0248833237d0126024842d085e000c01e80370a3a080c028886306b60afc16388670f7a3c2c75786ed030e53ca163c003007a00dc28e886306b62adc0c6863b039716ac0e540498006147410186eb0f7a1f24ae48efb00922172101cab70b5619dc337818d0397458c67b845314362afc047c9ed0805012601e803710c60d6c00186eb0dde46ac15f87c71122222c9f9818728da14ba01bc049000613440478037157e22943d987110e9e0aec2c48587114220841eb8f4323a500de001886b006d028632f942a806f2adc3eb808f009200f40018051156a12ac2d582c7115200dc37a870d0e2a215c42a80a1002a1ef433b959923f21724509896b0ae210ec12d93ff2cc247d48aa8aa12ffa065c06b8295237900de0018049007a014401b81d70f7a19dcacc86eb0dda0f5c0e587d11eb60f3c56b41cba1023a3201bc003058e22a455b808f0d8200f40288ab5095616ac26880372f4e133480d97390396080c95a8ab3198e26645428a6d157a21dc23d82b10eb239045099039285625ac1f6420389a25ce436084ab00a216ac8b1845304062a6c0c4948100c611c41f7897511fd00de3eb8003058e22a4047804909a20b9c01b93d3317e2744337903c806f00f400184d1210200dc3378f931c1e4dd42d442e780060b1c4548ab70b5613443e387c9112200c41738143025e04b41a8901b2e7236ea1a8c7d7011e012400184d10aaa4f4c14f852f104e20ac1a885a913a10d464fa85d285cf000c3e487c70062005416384d105ce15549e9809901a23ac42af42e780061f2416388a9011e00f426880370cde3e9c1a892b103d63eac470403789a25ce480d87d70006014455a84ab22c633dc1018ab3006e2a6a163cab70fae023c024803d000601442d5925d113a1624a57889f2a3204cc16380a11f5e32ec67b8958858f0d5c1f1824f2325023e024803d0006014455a8ab710362064419882f2862023c80d82bb157e062437a8715109249744ac42bb914a30f20c4c4d12e7212ac02885ab04062acc542841f05621bac3de916308a65204a158a19143a11c44c88ca9137e3dc40a9408f905e20cc40e88191036012400180510aaa52bc88a829f0e9e22a442487c91a760f3c67b87d11e1605a2024c00300a22adc2d580491036206440e808f0aaa0a7c017802b0f920eac13d82772c761474aa68f0b01422afa047c049105e206c0018051156a12ac80d808f114a224c4248abf0dd6107c101408f8092206c00181890e2a023a0c4c4d12e72406c024803d00062adc2d580150312214442786ad22b64b120c4c81b011f37342b340498006023c4528abf112600f40288ab509562adc268804903125e9c26681d720365ce40e586eb083e080c5598cc71332494a101c4d12e72144c55941cb89a25ce436084ab0cb619e4337803322c62a1455994812856144c15b8f7283130124001808f114a2afc44a8893111e22a401e8ab70b56134408e818d03121bb43378cf708a63a4c06241898006023c45284d1007a223c44988950092047445480512b2209ec9ba81892bca133c80693d313a105a68b191f4823b014433b8fe10dd61bb4ac893b12bca133c0c3842f2a150126001808f114a2afc44a8893111e22a401e8ab70b561c3438a885710aa005435680a11ace00c4024966102d24b141b7829e809319dc12d874b089608dc02495a6818b100c3b18ab881431c54386818d08a63a4c050408f8006023c2b340a18dea1c34050408f8b12000c44b808f0e2216047c4855506ae1832047c0031132360455f813f0b92162401e800300a22ad425584d1076a3d8c0188faf2e72121c67b8a9b1566144c01b87550ed500de55b800300a22ad425585ab09a24fb4a408a191436284c50e83ef132227b44b589bf09ba136c2018573250a00dc22c80770e52260201ec0030766000c10188a9114a00f4047811d03961f3426882bb0e2a031215dc03d011e1f3426897390006))) (q (q (ReplayFast.packedGroup 6 0x255c0e58a6d1572204c5fb84ab02ca2b0c3eb865f150a197452991b315760684a218bd726a6177c86741cb895623eca1a8a848313365487e40a189a2000c0b28ac303960284458825d238615440c48ab5002221b433b87111f121eac7ec835b01ea2f34b4485c7261e548212ec003014222c42688165158615749f098a70022080e55a81b78b462efa050ca6d009a1344001816515862afc0db855d00e2033c55a832f0142284c1ac8bf7239e2bbc9b741b789a22afc06784d1000605945618617156a0cbc0c48c35036d072e0e5804d09a2000c0b28ac3040601c455f8e030b39080e00181cb0aba01340b28ac311624f84c538b8c8397134400181651586072c0c490d2839713440e585a321a5072e536800302ca2b0c43b8c350c2e06de05b8551153600f4542419f9162470a026c00302ca2b0c6ca8ab50b46067c0e5855117aa01c4101878b1df206dc0268e0310ee284c5fb975b05720fe2026c1b7033e072c001855117aa01c430b80b7009906de00181cb0aa22f540b2819f09a2080c3c58efd073e1c6c0388617016e365455a8ac30cde1934a3581b70b521e0c374819304ba2a2c04f8f1e84bb3be42d184d110ee09745348299146509765098bf71432252c77c8885071e0fe4158984a8407072c001855117aa01c40cf820303ae0d6c83b42038006185c0e580b70aa2059456184d11b2a2ad40cf8bd500e2013470182030b924c142d18abf055a22d412e88611c7e124c1ee425da1e62afa101d3050b465e642bc8a25186a37bc55e404d8aa22f540b28671009a21bcad38c9d0fe9072e0cf8d95156a12ac00181651586072c5ea85330aba2acc2ef92171e01072e268819f1b2a2ad4163820303964c1412e42c780060594561878b19ce06220e5c2c705ce067c6ca84d10406072a173c19f1b2a2ad42d1800302ca2b0c299885d10c622d40c48359177d0b1e0cf8d95156a168c001816515861bd4386871b04ba072c2999045177e0d5ca7f425d956a168c00181651586295c66288b504ba0afe2ae8f7c84bb2a24761850883972afc00a8ab50b46000c0b28ac314da2aec3c68b771f4228dc5df80812871067e00181650396067c38b8d95156a2b0c55f91f914262fdc55994bf1f35067e0e5871b0e2e365455a80030c2e02dc928807105fa097454d8717157e47e450d89ed0e361c5c37a800302ca2b0c1618e13033e0afc146971b15790afe14c8a2e84bb072c38b800324a2185c05b871b0dea365455a85a3149a29ac15f8a7c8397365455a80030c2e097405b81cb14d90afe14693b314fa000c0b28ac31c0629ecb428e932e35072e0018f2b0396059474f830d266e2b0c1618e131c060ae651b82998b4612ac02f8a9b23f232349be92ef1432286c40982b505660e441c985e3132227645a584e1118a0fa455f95a91579097600193371b2a29b455a85a318a647e2101c66f0e1a3e920ebc66f0e1a30bc4ea81cb916a2fb20dbc66f0e1a564c7c982010b5106262b4818914d629c45188a690a72390a0c4c189147628d4519838f1b9106262d1805f031247e47f48a191f7e2a220c4ca9f1aea2a0a0b9c00302ca2ad42d18ac3157e05cc50c88730ec62b6c5478d75148105ce4a58ca919ba05cc2ef8a3b14ae2a240d0935282e7168c3b18873142612ac3e9804514ae35d4517411d8006059456184d1019e2ad42d184ab10ee284c5fb896b01ca177c93a8dc50ae21e0c4378677087641cc3a440e594e22b6c52b88c1153d02862d1887714262fdc6628b990bbe1f4c1e38a4e807b0ac41c7830f183500de0c68a0708a5003e23484751c7d000e95a8002800b0d943a6400394da001441780a1006e00f40018051156a12ac55b80e5001e444c6958e0d023a28dc98298d7131a300c5e997452955003e050800323ae039400280a1006e000c0288ab5156e0eec0578555157e519c9828173001e0c3c1888a50801f2fc415884ab143224d447d86670cd22a6c2d58fe900b6231446f8a53001e264a0b9c03d1509054e175939a800b0474002803d0006014455a8ab701ca2ae432e815314324a6c55f415389563a7447d411f92d643aa08ec00323ae0282080c86b018b399469740058142140c01b803d0006014455a8ab714d229e4c1d8a77091212ac2d5929b0ec61bdc6368a19143630d4a1492e702e636444f6825d057210342078005118a1f8c642898316961e142e884472901028601b803d0006014455a84ab156e16ac80d80c502021f5c08e8535014229a453c983b14ee4a6c3b1942f0dee286450d8a13290232a46f9825d1e4a11c466c88f2814314d425585ab014228645098a1d132232a44b589bf09ba39bc812922f0ae215cc31483e702a6047c47d8b670566232a0a9c53520ea40947bc815281434a6c050411d951229c47fb8ebb22b90406b6b80c5007a00dc0018051156a12ac55b85ab02022adc29a901b0006014455a84ab0b5621dc86b89971432284c50e8dbb132225ac4df81491cde15c42b98d69019611c424d8299130904065448a711d764822062c0c51565039601b8aba818b29b480d8ab70d0600f40018051156a12ac2d58a85056221dc97b8a19133226ec4c880c4814314d40804049963a2b6a01bc03d0006014455a8ab70b56134401b80492036572c05080e5256a047453694b72506411c5198dd5145d047600188a9023a) (ReplayFast.packedGroup 6 0x2ad40b28ac322c621d45098bf71c0649d45ba890c807b059456180b70aae3bbc01e81f5277245b477e80e71c0606dc0d48b0d0fbe2a42073c71b01ce19c443e41a982ca02dc2ab803d22da4ee47778ac30396291c54a94c10351072e0b28ac3016e3bbc01e81f52772155c8b68efd036e199470182cd1df21d6476487df1432286c5098a1f1466252c4ec8bf711b2533c0a281731e6622247128ab5088611042b7856d169625e4a1441b7a5ea5e4c52281a997865d6a01ec0b71dde05945618617059a00f40d48173156a010c70181b7041e072c5308323051a1bfc03f91750ed209145128a29145a30d44cf89ed11b221dc3f3930d0786169c1c98391119a239c5b68919123e178c2348155144e252c6c8909d1f8e15dca6780e0848b412c87c92751c4a220c5b68adf0b9203e45e08fc521d22f120e5cec9059e28645098d9117ee49d40e58a56841f02dc7778abe84072864513887710ea035c2d38fca836f05945618eef1c0605cc55a85570b3652b443b937d25de08ec50c8a1b1426287c1c983910b92177c2f18d9113da27645fb88d901ae2d2c49d81b715c22c4c0e5d305070506de0db8a5714c2381c3ac86652e76107c13186d8836f0c8c14682cf2e620f2c56f87691f8a238c0a58a44835300f405b8eef02ca2b0c5868a5f02e6010c7018b0b0eb24c14908403d816e3bbc0b28ac3106205cc01e8b0d14be5ddc548908d0be62bac02b859b216e2b720b9c557106216e4c358871097e2fbc07782472f1d00f60b28ac3016e3bbc2ab82cd156a05cc2cd85bf295a21dc60b8c350b92177c66284bd1c0e00f4a108a9505460646437970082e72b0c41880ef255a047454a8a4f0f1a1bfc167921115261d54338886f04aa05ae11b8a0e823b0e3c8468ea100ae129c27d40e3871e307a06bd04b21f223ba05bc0031561028665a846080ff0a2c1944071806a0bc2026c8270a5a14ac2fb9306801308d4c034003a56a1344001804d1036206440e882f00e2157403f8015014222c400480b701ae1c444328349023a18dc37686eb01c609d47af83fd0ea65f0a08ec00302ca002403880a11162157406b871110ca0d24268804d10362074417807f002a02dc56187830f560c4c8b18a25186a4b9486940e38dda1bac0f5800b1ebd035e2688003009a206c40e882f00e201fc00a80a1001202dc458855d103e20640b28ac300222ad40db834910ca035c08e80e329ca00bc24e81691db6057c06c81170cb105a63a5945d1015038e06b86150062038c0af87b11db65874be5874a823b191c0b440e381b21ffc6d98b8481af056404b80d6816f22c42ae989902c60d5c06b80b701c61ab409e83e310065212071c35702c622c41d288f8816f15740b1835701ae43ec458802d093a23e4a428659090e122c20e8117080e4e74afa400980060284458807f002a01c4026882f103e207440d84d102ca2b0c5a680b700222ad4071809b036e0d5c87d8009006212742fb97828013058c04d829d07c6489408a81a904ee0644004982281c7134405b8011156a000c026881d00e22d3403f80150aba207c0b28ac30a5617dc8b28ce1036d02de001804d103a01c45a680a1116201fc00a855d103e206440d84d10e223324c4c946b2c7600c48bb8cf50a5618fca4d80d0814301fc0018071009a50c4417881d1032206c0b28ac3157e028405b80e3169a0624018811d06ae21441e7817302d506262fb8d5482e71d548b187630e9629745528a8f0f065d020b5c04d105e01fc4e6411d89a2000c026881b1032207440f807100fe0284071811d016e059456180cf0405047600a855d116a058c29090fb02d6035c75885f70a4e00c4ae78377182a31dc37940e3816e02840388abf00fe0054001855d009a20bc40f8819023a23e445a816306ae1ab46ab8244816f02840388abf00fe0054001855d009a20bc268834917ea0474911839d21f6079c1be8d8a8143013441781fd000501fe0018071009a20bc0b28ac319da530c0018165158601340388ced157e157403f8bdb0e2a380cc4c8abd150a1f7c54d4071809a20bc55c84d1009a20bc03880cf156a168ca18800302ca2b0c2c68a3701424b941078a130a6602dc55f94c300fe2f6c7018abd150a371c32f82b10dc902de268804d105e033c55a8003041e14cc2d194311162038c38e8a9b10ca0c941a38b9681431344026882f019e2ad42d184ab2862000c3b18189143226444a584e1157e1a44071878f153501c6026943100e236540508a1921f902864a58a53034228dc02f92e280e301344178ab8809b013455c8a6d1b2a2ad42d180b70142000c45892bd00e243f450c89911296294c0d08a371a521e3c5599251153502de26880cf009a02dc67b80710142000c55a8abf0b1a2ae43b191f5041e22d42998be8816f01c400980a1009a000c0b28ac30c3e530a038c0a1009a000c0b28ac30aba61844588071131e530a038c003014261844588071157e157486d9337009a047439040a18006028445a82bf0006028445a804d02ca2b0c0e580b71882530a05bc1cb0006028445a83bf009a13440b28ac30c2e33dc53680cf156a05cc2d18551016e30bc55f87211f0a31848b18dc51c0638fc2e484931aaa51a42e2864e83970284026800301c6072c18e8dcb1499072e6ca8ab50b46013400180a101c6062450c8a131296)) (q (ReplayFast.packedGroup 6 0x2b0c4188a9f0bbe065441388d103ce0664535913d1d1506660f38a510d0602dc1668199155235bcb4c82c8857702dc81a855710622184637885d061a0d1c53586f514a205ac0d0902b15561d8c8954199991e5b920cac76305862ce45bd8aa91cc642b206ac3b30576035206ecebf10ee0c8c50992ef17ee25ac3ce81990ae615c407e90cd01ba110c0ca88c481e300b401580f08ac34abc10e455f95f62a8c57a8a7515f244b452d455d8016130412a83fb09ee313c27f45558ad23d840c68ac324ea5e64c438dd3031a2b0c7b097991856621a047c08f1451154637a885f068e33da2a1c443087a2d7a29ccb6b25d914d692f874928de05a224ac3272302210c77185b10b5e280462d876117ee413c5b5936b07221252290c7730ce21d2c3a4946f2b59147633f93a4881b453415a840c819b026c1618fc30a6210b4aa98fb306163a1406682ff00fa635228bd7e100e318bcc024039807201c2289c8110d163302284c67b1379138633985ec897700bc11a874d1ae61d2a24dc2b51191125624a85d91695125e0d0825e892b280c5008c3517ee239444144258da61b5c33384248913099c651447b8e9251bc4044471892e422a234cd3d1245118e45684631eb61eec94a4463915a4a643c444618b3613dc7634459885e162a22bd7710272112e0858006888304e483f443587be22fa131c26318b10036035800d06c1109e0d0823c884708d43388e90883b201c31e880888370b0c209d05506ed103e60f82b12cc9103625a89a287e70ac48c443f18e0256cc3328c911f5a49043bb8ea287db040c4d74085810a23ba1f0c8391a490f7674488be87a7477c47942b990d60ecc16187b92a32233c09c82b8878f19a446443bb8a6e16cc1938e0b1086118c69043b995d2014458443ab811a0bc409589e48753210c5008c511d7a2db21d2c2b1108628045ac8bf72312280c6318c3513461b2c99e82f1074a28ec75e8951222e27921d2c94910850b26164841a873f53cc298439d95a6460454e438b9432284c4ab8bf7110e28521c2ccb508a90e0ea9f860686fb2c9c77142cb8a960b2a1b7d23114e10d463d58808865f04f4a27432991a220e45ad425d941626fc12e8fff19450c7641c8f58863720d43a08b8a862719746418269125d0b9661484bd0a9a361427e82e50bf90b9e58b86a725590b1e29e8dba81fb21dc64480fc819f4bbc3ce80ce81fb379416e8815056615cc2b892ef01fa11d406742bf8e3a3f6a15cd58726520c2a156ca5900a2299a0e7c1cf07160bba0a9ca0d11b228045ac815284231f6c108812182420f0a155d3350da6239c0b791e685471c04420429da8262b1214cd2691561048609083ca851705541e5428186360ac45018c6305ae283446c8a0116b247c438f8ef511ce00d4835427b8f8a3d6a131c2c529e5097650589bf14022fdc6d64011802248042ad83491c4106668668901122e21dc50e89bf142625ac50c894b110e0e4c99f80cf00020acc07082d705aa15d4032819908ad033e43b8a1312d6221c1c9933f219a23cc48b8fc70ae62d9c06741239d323592067cc8d056a038200dcac302d62a6c166800300363ce40918827104620ac12e8255097a12fc8418ab5019e289c5128957186a2fc434f40cfabba5f1a00dc1f5000620c486e80cf15922b3451c845d1d8e2b1c0a8832510ee4bbc8ee8a13143a287c3d187a107262fdc4df88d900523cf41e589452166006c1484123958605ac54d82cd000647ac79c830d04ba098c2e4901b1c0e14ac6c28e0907ea02042cd8e330832251c38d81230b41098e001816b15362b0c12e8263144e28944a58c3510ee166c27d80571dd9098e54d8ac3195a2a1212ec01114722a1c56391c6848b184429594b31ac9083e2d792708397273c5128382836f0b0c02a8871097e20c425694e50e8e3c84a5190bd29bd048e20a84bf0e3a3f6c00988311c12378443892ad17f6048ca6f910f1b4e1a8c15083a104f608620b5c03d1535039e437816a807b02dc2ab883102ca2b0c166803d03962c04073887b15223bfc8468b0d00ae1d8c8658e29055602042e48bc52af9039e05b803d01ce06dc55a81cb160205945618557106221bc1618f21041e3bfc1a38b0d16ea1d8c5a98ccd23fe28645099631096232a488e8bf712d60e241c895dd11060c140198793010203fc866851507de2312107c0b7007a039c0db81cb160205945618831059a297c140864727462c343aa8245104e2ea20e5c0e7007a02dc2ab8831059a072c458885d10c2083c0db886f05863c84122882711a22ea411b8edb0fd61fec56b85bf02221952122c86f10620b0c79081b7116261842ab903b13f616fca5692d31db608bc27e905106ee0ec412794e525e1083e10781cb016e20c42ab88b110c2059456182cd033e09145db859b1831091605b80e703960b344188557033e091455a820f007a05945618a8505620e3c12e859b17323844662425d82ca2b0c2ab8831023909162ab88311162217462b98131db5083e05b88310aae3bfc0e5c165158600f4a6141b78b721d1a073c03d016e155c418916310ea284c5fb80e71dfe06a64a9816515865e645ba8aee81cf039c01e916310ea28644e48ab91b52294a073c03d22c621d450c8b0101ce297c323912e81cf00f405b855710620b3407388b119da4af40cf40e792a6) (q (ReplayFast.packedGroup 6 0x3d9c79f4077816e06a44688077007a0ecc870816510d620c41619133023206ac7458937228a174c13a81ed16f656120d4c077007a43840b29133035206ae08c8386835300f41d982c31d16065449b4077807a0ecc870886b058601dc0d48b9f2ee208dc72e810b28da24dc073d3ef01cd06a605b8831007a21ac16180771e420ecc87088d104aa05847578e1330b63a6496a4077807a21ac1d98165016e20c4161807704aa06a40d5968d07f64a8a0d5c8d10356012c92c83fb2add06ae43585d3226e561473a9080835300f443580b70586095446883b321c205944188937060a0d2474c8123178213fc42c83fb1bf222743b3951880ef00f443580d5076601dc0d48edf1ede042c09b8006835300f443580d50766438405b82c3032a4e1c74583491d3206a45e080a6835360cc09e91a2832b061c82a85d280ef00f443580d502ca01dc55a90e1076602dc41882c31d0a19ec0f38f8327ba4e1c74594eb157e233c1868349083640cc110818110ae45bc35b91630abe5104a448a1b12ca276467f8baf1a89058646888310ab62ed20a6c67f05910396aee9798807b31a401e40cf821204345e04043897a0b0c4378f21095a5a3201ec043007a2ad456180b7019e03946619891301a22f42cf8f87197a05440a682c723fd053605b8831007a010c06780e5117a15346138f390e410396067803d1586010c55a80b7106203940a6854d1e7206542e78ab51586458ca448a2502c10656af0916315ea2be457b8a5b03131bec0e5414da2c63a9480d81611585039605b883101ca2ea433f8827007a010c0a68f070312156c0098195179613fa0cac0b7106221bc1618f2100da5b2401092b905421c7466f821e831302dc4188f07068e216c42c8800829b02dc418886f05863c84067841881cb033c05b883110de0b0c790803d0eaa3b6c43a8a1317ee039420c8e7c81cb02dc418886f05863c84561901b2bba221c12a80eb07121cf41bb40cf808602dc4188f91007a033c55b40dd944e28ac65489bf245e3cfa067c04315862ad42e7859f1b7a0582021c03d156a2b0c05b88310586010c386866f0fe6173474394f5019e037495a80e520363f540f38519082a32c43aa8bb900da03ac55b82ff2ce2167c85380810a6621e450c8a1d195226fc91f8f3e81cb0b0c05b870d0b9a53d433783851d0e15f4a838cb081bb2b0c55a88bd184e2afc82d8198819f0b0c05b870d0b9a53d4561883106863e3c64081f720f241dc040853306e5010e01e8ab5016e20c495a804324ce0d0c9118f8f03ce23445fe808f808a2becbb59084808b023c5614043816e0b0c0218711008a21bc87b867703ce0952022cab5158600f40ca92b510ea28744df8a1312d62fdc50c894b139202dc02187110fe630ac17e84d105d2039480d8883008a29d457a8a5b154628fc56c8af90342440425892310f3a197c3cf80fd0d32491c86680ff0b4a0fa4a63404592d62fdc17e859f019e2a7c2588044819f167c0678a311c7629c2067c59f01fa033c52e8adb160612c406e40cf8b3e06840cd8a61145e295c067853d0299039605b87110fe620c416184bd0a9a062409180e5104254fc3da8b410dd2517a0c4c711016e30a41d883af05f6116401840e58e221f4420c80e4826329d457a8a5b27462a8a072ce7d016d010e01e8ac3256a2ad405b8831117a3e1c6158043097a2ff403b855f011f167c2e78dc4808702dc95a803d117a3e1c61588310aa22b0c0ca8ab5157e039403b808f0aa900f65618ab5016e20c441e8557206a00f40218bdb20560624552819514ba2c140d4833d1b4641ec0838adb14421e0c098886f1ade34ccb308b7283532c145ed819510ea286c4f681a901cb065405b8831058621bc5bd84bd01c906a65828a5d154a0a34581818d19ee5c6a0c4c0b7206a40ac2ab8bdb158620c4386866f192a1734963818d03123f540f38519082a06a427d859b033221a457041999566066455e41a9a2de01b427686b68333177c75f4189816e155c3868c9517b6173483e87f30cde20c416186d503121934a358f4f07926354573830b04965a32021c0b7206a155c5618ab502d606648b68bd5260a4ad45358a79204229f45268043051a524453d87e513ce34320ccc0b7206a05ac01e8a7713d65cda01ec0b70aae2ad44188683007a21bc8b1819903563bfc75281a8835700f443780b7156a066481a816b035627ac53641cb9bee072a0d5c0b7206a21bc0cc816b0d06155ca318721192906663419035158623b481580750356066454f41ab831a1a0c8b182ba83330634341916315c2295c6968ade80eb40ac5ba403d816e01d401e902b157d065605b87551ade458a01ec195016e40d401e8a6d00ea02dc4f58abe80eb066456181950d0602dc81a855710621f5c22e876300ea2f6c01e957d28c60dfca5681ab1d4a430a0d5c2c31e420ca40d58fec80eb1d8c561845d0fae06640ca8683016e40d455a883d00ea2b746f8803d0c8255f451094630262616c4688ee92bb901d63b18683016e40d42ab883101ca325445386f520be01d41bf819304e652b476b40e58fae2ad405b883d01ca0aec848813085773a9493a41998d0602dc41884bd16722dd42ab883113d640ac458986125a636120cac683016e40d42ab8ac3156a0aec4588aab2c062f6c7ab8b75016e155c5ed8763206a) (ReplayFast.packedGroup 6 0x85c32d88d11c262a1403d96711e46394c1df8d81158602ac06e8a7123fe2b7456d87d7240a08a206ec089138902ae2ab854d20362ad4008853301ba2a1203dc5570a9a406c418803d2ffa010c0fb8ab510de095433b80110a663c8411b81610cb62344709822f150a0204055813d114601ec1bc80dd8436167c87f8a750562087a03dcac300222a1403d906726c501ee54f807b15b203746564237afa2010a10dcac32036004455a8831150a0efc1bc821b0fae481411b8a711d8a266c64b42378562087c56e8adb045324cc52b421f89624e14287421bb01a2434a3182b1072d085e1b6804283ef08d4117886f00aa3864a6f8031090e455cb338375264d010e01e97fd106221bc021807710525ccc956407790de3c84bc785c0808700f4bfe883110de010c03b81cb9e42011c1bb407780ee010c01e97fd11a220c44378829057a4ab43a983f7035313dc2ad8115270101de021803d0232008412b97fd10de1d2c95a8c69105219f40238e52808701dc08c8c69008501de01e97fd11a220c443784ff06961a82021c03d2ffa2344418886f0042010cad384911bda13fc27e85570b85010e01e886f256a5ff446880110cfa19dc33880430b86059409d404390621a8427f403d86ce21bc01e8077046e283c6348042826340dcc06404380ee1d54418886f095a12f411b867f00164ad401e838927de04c402196230f862b5c6599661050e3ed44744043a036010a098c077256a4fbc088803d033e08dc33f800b10de00440b28cdb08a23c2c8a08381094204c20cfc237179e2dc203bc83110de01dc1b18f2080ef31a446892b5007a2ad41c4883100224ab45fd95a70cb619dc03b81a9033e05941db8451090e32cc0e5859b0b3e05843c341a98a9a234403b803d033e0ed47ad94210a5101de03b883111a2569c33b865b17f64ab463492b5007a2ad41c4886f0022067c0b283b70352229444a81cb0b36167c0b086030f0d072e0b2865b150a072c02b96c900d606dc5e2878714d629c41418ec509e228c20e5c65b11a220c45429671010218ac55f80ab0ab633ec20481cb14f2427c53b41cb9c562a6a0d4c19f00ee21bc2b581a8836f3fa454d41a9833e0edc03b92ad18d2234495a801106ca1d349f78bcf00da05840559670833f31a40088cdb10622344ad386770cb62fec95a803d071204ec0cf81a90a9a3a0c12241a9956a406c3c3838b17e1067e0b09133035504ee46888310aae05aca31819f083233ea03bc83111a2569c33b865b18d24ad401e838900221e0c03b8e83076e04ecb5596dd158601ac0d48557033d06a655a87870b3e4df2098c5570ca101de72e91da807b31a495a883110de12fc256805500a20e240088cdb077a476c01e8d0f0b2e113c5fd95a702c219dc03b855702d6067ca31407780aa0044704860e807b0144561883110de12fc2cd85b929be46e4ad38677179e21dc1148a130af62fdc443901b0a9a581a008c2c3016e20c401e805110e212fc02a8ac300223c843a3846b20c2384c2dc94df036e5e3c63488bd3122603489b84c91f0e0e2401892b517663114a318f9f1219004601e8871016e20c41618077067a0d0c1a481cb1d32004489b94df2b1d004601e82c310e202dc41884bf105a06a403b834306920cf40e58e990c5644fc80d805122c6004456180ed24b20c2c0c5978f0cf20fec2ae864703da13f42cd813104de09f4299885910b651cc6e241cb80ee0cf401e81a906920b0c43880b7106212fc4168051158601541c483af0062072c0769051227e18ac80d81f70aba10648d641cb80a22b0c1d091570b3616e480d81ca835301dc01e82c310e202dc41884bf105a05cc3378217035219cc33a978f10e256147a19048835300f402880b702e60b0c4388831097e20b43378077042e19cc33a978f158601541c483af189a00c45098cbf22ad01de00882c3007a21c405b8831097e20b403b854d1852324c95184fd1e0a537c0d484010dba4c1c2458dfb204e0dfc9e441a9816e00f402a964506660ebc1304077816e00f41618871106212fc41681a9002201dc33a866f0ce642a471096c90436217c10f84e72ee5087e01e80b7106212fc02884ff0b7a31a495a88bd177213b472f421b8ce619d433790a92d9201440d4901b158612fc4188717101e13fc55e859b1d7e2afa0d4c8310aae61ac649886280ef00f480d82c310e202dc41884bf105a0144561805500ee19ec33c978f03520e241d7803122ae07de2cd81cba086114a0d4c2c32e96561203bc011007a0b0c43880b7106212fc4168055215201dc1c4955903161a04a4b87f322a61eba03bc03d00a2406c8b18043ac622b0a008c03d00a22b0c05b805510e220c4161834710a600441c480430fe6218c61480130aae01dca848c4d142632fc00880b7007a21c402a95c510a501de1809259043640ba021c71b0e3a1c543d740118f960d1c01e82c310e202dc41884bf105a01541748e3919d20c14ac2978f0ce610040b396450022496201ec2c3007a21ac1d98077068e1f2c5b283050086035682a958480872ad401e886b01aa43841d982c300ee0d1c1828081016e2d944688e3902ca20c47908fb50086012cafa809d2d92406c2e980131cba25846a48bcb09fe13ec204853310aa087c0c981a90b3e404c7888af70ec61bdc13941a990ee286450e8ca9137e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10c047410794fa2c4c5708b0511b6298a03ac1070cde01d2083c107156a00440b28ac3007a02dc8158557256a010c41880750e1a075c83b835b00d22afc7ea81990a32166c20a816122de31e203ac107007a02dc81592b50086004403a815d0dea25620aec107156a0594561803d016e40ac0c692b5008630b415d8fa8820f02dc8158165106200f443884bf0b7261ac0b98f832cda5dcc3bd85f10cf20fd4060936c80bb2a7c68a8a3480874ad438a80b71ba620c401e8043185a0d5490292931852473c561801309e6017433789ff135a041c438865705ce3c52083c03d203606344418a25186a2ad40838adf15c243fc6f741078a66004410d8a8480bb02dc41880430e2a0d54614801125262b0c01e8c2d203648140c68883144a30d48e78533150a08342298ab5043643fa021c04302ba02dc38a8dd3106200f4008801303e640ac0838f850cde077c02e887c83e702dc38a8c270a9a12f44188011117a184c3378cc904924a747838031082a2c5c7e881a903b606b4ac09592835301b4643415d816e1c540218c27097a374c0088ef9007a2a140b2807b02ba458c43a8a19129629b475c80498a9a12f44188d8709f9010e38a80b71ba620c401e8011150a012442e8557203606a4106804303e506a605b8dd300222a1438a8831009221742ab901b0a663be40d4807b158607dc539801100f62b0c80d80b71ba600f454282b10452289cbdd8883195a4924551422992ae32a412281c32b264884a9f841f00aa3b3c55a41f794e22a7c8e38a3a835302dc38a8831009221742ab901b09e6374c01e8011150a27fc0fb81a9158507de05b8831007a21ac58b916f0f8106a633780131df25dbc51389570d3e1c1415882450386564c7ca89e100bb09443be4049816e374c0088ef90e2a00f4542804902ca40ac561818d00ba329c5138957035219bc43e80130d9a008412881c3048a0ac45388a311a7247f20d4c01100920594561803d016e40ac0c6805d194e308c512405d816e00f40b9820c809302dc01e804900a221c425f8055041a22f458b866f253a195c26592ac809302dc6e98011150a00f455a81a922c621d450c8ca9008629d45388d151461010e0088a85016e374c01e8ab522c621d402e81c3143a26fc50c8ca920361c541588043096223ec32d86ef083e012428a4043807a02dc6e98011150a2ad48b188751432252c77c82b1143e236402e8a1d137e255c80d871515b243fc56d8a9f1fea28ec79f8f3d285236bc9a88d310a66560c8f98043034616047a982a880bb00f40088a8522c621d450e89bf1432406c77c805d03e72ad45358ec514ea29c4518859f129d01764ab938f00930124b7a8ad880930ac46549163156a167c024813b153e28ec79f80b300b904ee654813a837f28644ab80111df22a14561838b048a0ac41fc41a9816e374c0088a850e2a13cc0ae88a51586067e6898ab682bb19bc38a80b7106200f445e886b162e551209dc4b11a2a23ec32f8a4481cf1724807407d8eae2b6203dc86b0e221ecc64f88a52f5e53c48da953d0a16203424582050de101de33b886f046a497ca048630807b00f405b404385d60e348ee403d81ce00f403d88d12ee212fc06d8457156a129c03b804320364ad403e83ad1586057409d8d8e82bb1d540ae413b9586406c3c1843b0aee267c7cb40e7807a01ec4689771097e042c003812d033e115c2ab8653116a4ad403ed7710216039a03dc043106221bc00884ad00f606a45fd95a701d65e3c03e86771cba06fc2e194ad06f64ad409d41bf906221bc256807b0352011c5fd841909fd06a603d883110de0dac790407b906221bc2568043007a00440e58f21057a01ec39d873904ae2f3c0d48415004231a43c081bf022a2eac3d887ed0fe21fac27d81f310be16547a541a9906206a427f407b906221bc01e804303963c842568229049601ec27e84ff0aae07da03dc07b004107de41881f70b85092e418886f095a00f402181cb03ee08a479082bd00ae4e042ad824b2fba19f4437875117960fdc27b41f783ee2d82125c83110de3c8415e807700861e0c0088a8502ca3cc486f8ac301562ad40b28ac30bbe30fc0b2855b057a20c40088a8504960984ae1830f1dfe374c1394261956a059456190df0ab60af4157883100222a146d882610f4a3bfc139d46728c509860b28ac32056374c55f907d1bd20aea125d0df057a0abc0088a8514d605ac6e9907d14a22a941888e22845304541144245a30a0bcc5d28a9e846f123c2418650845320c401e8043039608a41fb9514845320c4437803d0086072c790867d1bc5086e06e8fa080ef010c01e883110de004425e84ad2a0e01dc10d80eb0395086e41884bd0a9a3c1400f867d082a0fdc1fa8bbd212614b429486e100e654740f78099091e18420e5c86f039501de03b802083974ab43a195a680ef541c418886f097a12b42a6803d045e01dc27b8bc1039601ee41492ad07ee5afa03bc03d097a1534a83822f106221bc0088077226e20a495696bf16c245ac1fe85c30a5a14a43fa80bd0c6a218203bc03d097a0dec1bf822f106221bc256804300220dac7908e1300ee318403e85c31cba04ea021c04306d201ea10bcb431af502ae71a8a9e80f720c401e97fd11a221bc12a8e13046e4b5c2a68831007a5ff402181f710de095433b80111e42) (ReplayFast.packedGroup 6 0x114634801b008600f400395e100222a140b28ac31386458c024c64103c90116634803d031a006c003804300222a140018ad1159a29545658a9d1d6a28f200dc007007a02dc418854d00f601140b38ab500360d5471b807c8037001c05b807b156e001c05b807b0036153425e8049166a29b2024c0b7008a001c01e8167156a063400d916309a2010c0088a851d56286450d89c91b2227b44ec804914f629dc53c8a7d1c8a1bdc6384049943e236450d89d9000e02dc021807b008a00f40b38ab500fa21ac0c691632bc2004454282bd1536012455e8731146e088418c8151078a0e242e98137251901f601e818d22c6010c04740458036010c00380b700f600f48b1854d097a20c4af08011150a481415f8f1923ae3be453d9857158634e40228cb72b722ad42cd843b10e241c42cb401b816e1534418804300fa481415f91d7003501f605b8043000e01ec01e91630a9a20c40c68167156a01f41aa8e37011f04c4561407d800e00f40b38ab5031a02dc0088a8505620b34021807b22c6153425e88312bc22a6c43a830f143601148b889d900ae13f427d85c30226012420c92811e120d641fa80d9157a381c0f7820b04261cc444888950c6501ee2a688311dfe2dd203ac0111ac501a64fe8dd72c710156c1195b4800f000c558882f097a1534003800b0ce610540778f0509fa015c02a81b92772160c38b8069277206e42cd80430b8601445618e2106ae01d202ac54d000e03bc41784bd082a13f4782867300224e045c884c710e20154a5a8f410192184202ac007082a20bc0218673097a153478284fd27022e44172887101de015478f85c280ab00b45c88871105e3c1467282bd025e04f42e194ad297a215ca894007905e010c008800700aa575c160807b014a00b409e8433066501ee2a684bd1a7d0156003854d0086004402a8d851bc236dc0524055800e19d402a81af2e0612f4417824710e242242a6804300224ee40f8802f005610cc12b8e070d6e184438b806880ab015401040758086004454281b707b1015625e882f000e010c008854d1e0a37846db94e70149011602180111586153425e803d150a01140c18a9a808b615c13540078a9a12f441780452d9213ec08c92b5008a5b24003804322c231a40b58a6c800f0114c1184bd2d92004c2a6882f09f613f400392ad008600f4008887109de38846d383a104aa4ad4613987307aa09c4351821906b501162a684bd008634fa003c54d097a20bc0218007008e012c7aa4007819e12f4417824710e2451400381391789010e022803d22c601143aa92b5008602dc418866f0e1a1f0435b841519be094c0dd8c6918f206ac5e04045807a01d4022807b156a01540c6807d10d62b0c81b8ab680fb31a4022870d016e20c495a804320fa12f426088d118f201ec02a803d22dd01ee95a8043016e21c425f907c80ab01ec02180b7008a0054386866f00ea4ad4418801118d202e42028415255a015425e854d18ea535c5f2945f22ee4e643088133202a5e4202ac0b7008a1c344188043256a004463480b9080a105403d80150cde01d47ea8b55038607ac9ba8c7917761fb47c98431005a02b402a81112029015680d81bf10e90116008804500f61c4403a8043016e20c401e807d156a21c425f80551f06023c06080dd1852183c073978f1aa5039e05b8011008a01ec03e8ab500aa01d401e883100861c4425f88711f06023c06080dd1852183c80d8ee72a7e4ad433c88c70dda27040e1859b037e21ca06ec011016e010c95a804500ea023c05c84bf00f62b0c388883110b2037446384f70b362efa06ec0110086023c95a835b016e02e442c8831097e21c47c192ad19f64b4c32b40c190e200bc59688290cf25e3c61040b9906247148dd408f816e0154a9f8871106212fc7c1871100860044459808f101a63b423f8bc8811f02dc41883db1f1d01f6047804500fa21cc50c807b15861c4403a80c1077e02e455b40c192ae4ad402180b7007a0044542835b14da2e6461482b10d3e04ec662407ba2a201ea05cc03d008a01f44398a1d137e1c4405b88310b9e40dc3c180b9116638c429993db28e6124c0d940b980222a1495a8045206e173c047807d0e22010c05b803d06b629b45548c29056248f4662408fa56a011403e8711008602dc008855b047e16045df8ac280fb15a4022871100ea4ad402180b700222a14788859f14ea296c15881a1062201f42ad823f0b022a8c561838f13ad01f62b48075008a3c4495a859f14ea010c52d81a100222a14158803d1e76197c38880b710620dc455188b31c62309c073853321fe037410f4045a56a023c01e8043002233dc022805112b101160218cf7011e01d480d803d0ef64ad40c68011150a2b0c6e288830b36289c51489c913da057405c8ab5020e011403e40b9a56a010c05b8831007a004443884bf00aa3e0c05c80c109fe27048288ff0818321c4bb99099018219e45968d5e817312fc418855b30f208fa047c03d031a010c0478ab519ee058405c89c713d2100c55f4161816e12f441888711f0600f402a854d002208b402494b30a5a0dec21694df2ee613da05cc08f156a014403a803d256a063402180b7117a057461389e922722502047c03d031a4ad4021808f017221d450c8a1b139227b40aeccf708062af453e89671609023e01e8075256a)) (q (ReplayFast.packedGroup 6 0x59ec4218a03140230d465288770a1e0a72007c003061a09641748051156a21fc05c95f5067619cc077900b017e2c5422d8b1914ca29fc55693df016e1bb43ac85f30dea43540078125073502fe3ea8a03186a0a6443b40b980060c34015808100a22ad4a4b83611d6e0ca422d967b0faa280c5008c35194a21dc7b3829c8097000c028886b05860ecc03480a504f2468c1368275005e2ad4025867308aa02e47a1919b0a46149c04d8067105a101c7638b790d66102435896b1093e004c404821915824c1497480be817301a40289145021a012c06d886b05860ecc0528275270e0c3413c92372346172455a887f09aa18e42fc80ef2c7a402c05b87d51406267c14c8572816f000c0288ab5162a2c649ef85251d9102b6001967916290296ac28239003e4512034c3b3058621ac028808f046201a2047d46d00e901a695a886b0442023c7449831234608ac1618051076606549c380a5012e030c063806900610296110808f09aa21ac744983123460b0c02883b3032a4e1c18680ad3066029432180a6815b000c1618051076606549c383610016545c3e3844908624882052c0030f06116caae80511086280c0528aed1552460453d40a591e230d40288ab510ee168c48587592b99023e00182c300a20ecc0ca9387011e468c81980a5014600c43dc8434814b023c8d180a500830b0c02883b3032a4e1c186816d010201044218a03140230d44788ca5015a43fc43b40ad8f0602040288ab51ece48bc57c88770ada1cdc39986650eb22bdc3d989b08083000c0288ab5162a2b8c7ae8af115fa12c47b389991952267ca4485730ae21d8439589a31d0201042a140a580065852047c003058601441d98195270e0c340408ab50b9204f47ad80a706820cec03e8ae31eba21dc50c8ca92c2a3d9a03ec051156a2c9c4218a01194a3d9c54f8a7121fe460203ac44b06ed01a60d5823680cf20d49ee40498d721ad441b8fdc808b019cb384043a006569201ec423006f000c6a483dd11450046001925d07ba5662003c235075e3aa2001cc69153602dc00180071565000e01b8045057e001c021901b007a000c3419163002201245618051156a12c443a8ab71d82304a024c0070086406c01e80030d06458c00890f5150901160038043203600f4001868322c601241df8011150a0114003901b007a1a0c8b1801100a22ad42588ceb156e47d4a4482c11332304a021c0371062000c34183bf008600f400881650aae3bfc948403780061a0c02181fd000e01f456c803d15be000c024868300d2059c55f86f700ea2ad426880431cae3fdc87f94891432286c01b92e713d227244ec856080fb000c0248683007a01a40b38abf00ea2ad40c684d10086395c0088007150a12c480d807d057a48b46528ab71826156c7538b3480fb12c437b88751432286c4e48d9111f627b44ec8e450d7e0ac410e8a7a80f741a4111407580061a0c01e8f2880d300f40c6804900061a0c0088a8500ea3ca4034407582ca5d4c56140698086000c320803d031a00448088abf0092134401e80430006395c0088007150a28f452b8a6108ba0ab4258929b2912167c47a8a1b13d24b9c15b89d9043901260218aba808b43d4561400380862aec55c8045000e0efc0018ac302ca406c05b8051156a010c008803d150a334c299855b002601242588f01133230d4034828910ee3cec2cf90af056229d2034ccd30ab620c4452871700ea217a024c007077e059480d805121fe36e479f4045800e2acc0018ac300a22ad40b280b71572004402293b909620efc82e4045957e294c01e82cf1579000e0088a85071e0efc00190dd008a289c5128a2d1296255c61a88d9009202dc034807b056221dc18791d5251236bc8f8840f0b362f0c0e686cf034e0474234903080f700f48b18011150a0e3c1df8007008629e4a488eef14ea1c149dc8a4d2b8650d45c04069877e0044542838f008a289c02480b7007a458c0dc8043000e004c988807b031a4c14034819e80f7004401e804922c60efc54280b70372001c777819e80d3155c6c8895700222a141c78043069e2aec6cc8a5280930efc0088a85071e3a94022c00310fe010c0088007007a5d6c44296832f8e57e4777901a80374eec62e4007808600f40088a85000e006c02291d71586458c03484bd0a9a012403d8aa52bf2364c52e838f062e1bd465b81831852166c1708a7680f7006c02291d71586010c008804900f6001c95a887a80f7006c01e804523ae2b0c021807b2f3a0124034800722c60044af08a850f2e072437d8aa92f2637dc18b8955144a0bd47e497ba80f70124034803d000e01148b191d71586006c02195e100f601f4554818914a101f6022803d000e458c00891d715861f74542407b808a0124034854d097a00f40039163008600448eb8ac3003621ecbbb8cb70b364b04704404980d20114459804880d300f400380450006010c00891d700365784542961b159e2b3452a8acb0df62fca024c0451062001c0088fd717c1011603d8c69007a006c003804300222a140248051156a01f40228b03160a29740348b0080fb010c01e80111ce22a8a022c03d0086001caf08045003619048b18df713d2273c634818d00222a1432091632bc22a6c2018abd181657ca024c03d000e458c0228c690036010caf08011150a2b0c02489c280f7) (ReplayFast.packedGroup 6 0x11c027800f00a221ac1d9841b04f2468c7a184d51e52016445786390c6a09d49c3830d058601a4b1e83451ca613ec037d67b1dc501a6001886b0586011c027882d00a20ecc20d827923463d0c26a8059115e09d49c3830d04622d441b083fb017a02fa027c003001e014443583b3083609e48d18f4309aa3ca402c88af04ea4e1c1868231156a209c02788d107fe4a2cb629057068a576447e806880b300ac01783b3058621ac0289237298a09e420d4047808e016491b9033027a3a247cc405980060b0c43583b3008e014406a808f031e20b40608221032a003c0378b0711ae299406488750f0628648d189c91d123d6c4679789171e5b1402c406f858601441d9804710d603540ca9387061a023c0c7882d0442003c063833b2516468c3c180d90062028c03784ce81b300b43dc80a71e5212f422240c780060b0c02883b3008e21ac06a8195270e039c1ef830d011e063c41680c1094e08840c0822b0102003c72981ab06c2025c04d80c72c4a133c8c594eb1ea2036450091a3194a17247448b270a1d039e00182c300a20ecc023886b01aa06549c3830d011e063c41680c1044206041158081001e2ad409a9145021a58948a7810929d64ad406c91a3246e17247448f5b251612042678341018e22fc27c8c0d08121bd406e8f51164e53b45008ca51ecd0376001979681b3000c00787830f723ca422d80cfabc23d4450188f10e6229845818d5b14f503061d98ce9068a4a2c81991a30f060ce418682c300a20654681886b011e063c11081810456003c65781ab0182028c26780c900df53b48b18ee300de14fca778a448193000c58a94ef160d030e01684a1065d03060019625014e146c3dc8237117d011e00783b3058621ac028830b008e07840ec9585009604dc029c969021603da025c86b05860ecc0078305067253a418581d92f86081410484d500a6561c7ad82b90096183a029d4e909aa0b0c1d98305068a0c2c0f0830d001e0ba48d187830f7200c408d916310ea286462d8053016f210c4208f130df22aea029c00300a22ad443f8b15160e235c5878aad15fa3d74524887529de054450d91dd13b20994397839a808f0b0c1d9830b001e21ac02880470ef6014c0c3807506ee04e48d187ed2065014e00780470ef6453c16183b3061607b48a8989c808f000c16183b3060a0c34185800f10d6014455a8053105a062cac281ed0dbe19e43738767008e468c0188e891eb6120405b8f2917c600dc19b950f2bb2352c05c899d1406271ca4490848173000c58a8b0714ca2bf453f89fd168e5b9205bd15122f1014e00182c307660c14186830b0386003c4358051156a014c0f6818700ea0ddc09b813909aa468c3c180a5162a2c1c5878a65098a1bec50c89c92dca5a1a052d5e11ea2538c5018a09186a274c369875b15ed014e16183b310d63a14ac288d100a64acc00183b31d0a0b0c182830d001e21ac0288ab5003e03dc22091a30f061ecc95a80690d4a3b1c5ca8ac080d33ca40018be31e4e02b42d18dc080971204404400f85860ecc007830b10d6012c0c3827506da5612025c04b169e012c0078069014a0b0c1d98305061621ac37181e9246e0f7c01b40a58006003c02582c3076601a4104872480d3000c02582c3076621ac1bb810b001e0c14186830b00a201a463381e1068a53a40ec8137006e03dc018848f091a014c298945900062b044219277140501a6001804b05860ecc43583770216036c0078305061a0c2c0288069014a030409b807501ee4fcca6280b9008e468c1ef85c90c1e18d431c80b71ff202fc58a8b1914ca2ab41678b0e816f0b0c1d9800f060a0c34028887f0d6e20d480580bf016d030600182c30766003c18580a5009601a44358377060a0c34028887f1d0a19bc0f480b900921adc0188409106a1104096900b20660f7c25091e3117e02fc3288b1516324f7c56985331c8102961d982c310d60144016802f00ea07b43e3866f07ae468a034c2c3076621ac1bb830b00a2029403a8069005e44540f640a5858621ac09b8449170d01a600182c307660c14185886b27e653148d183df0985012e16183b310d60ddc085800f061601445dc804b00d203040528f5b00163a1403a9219005a3ee48ce40c190d6118c007804b02162ee426a80db05860ecc182830b00a200bc0158edf04fa09bc0f480f729e6468c2e489f70dea10cc2968533256a000c0288ab506c236ac76388771bfe284c08f8ad281730b7c7ee406989aa0b0c1d9830b00d2029413e8f43234501a600184d505860ecc435837701b60c2c028800b0cea3a140bf8075005a04e421c92190d721adc204881d106a2df403440a590d607b43d981852346122cac380308097000c0858bb909aa036c16183b3060a0c2c435805118ce078419c8209068a53a40ec82010d7210240258d4b00d2234441a8565024501a60288ab510fe3b1c80588771432284c4c8896b09b63da42b9404b9eb653cc8d185310f723262007c3b3058621ac0288413000601a41d982c310d60144052802f04f209d413691a3246e4e1c70a800f234e3d0cb4684c70a46149c04d867316720d8422a8719080e1ac44fb400f80060b0c028886b076601a40528279246e09d40258e15270e0c348d185c9044e0884040887f117e18d431c85f9001e54ac0b883451ca6116c9458bd12016))) (q (q (ReplayFast.packedGroup 6 0x2ec4375841f009e2c9c76d875500fa0efc4338ab5091627c48d192ad01d602b476390ff0b3e23441f0806d151a59c459180810c4902b659388731432316c5998a84814f1eb443387130ff248dc44d94f1113a04fc2438bb1287d01de03b8cc9006102960018a97096e12e42558815077e29fc6718dd51b5e3e2c0cd81a302a23f1c4a1408fa34625347ad407da7262a6a03ac59f25fd01be13487a6808f1984331840a8083135443386710f5a1dcc3a4843b00a22ad443f804f008e2c9c28e807500de010440f8835106e402c763807d1146172424388cf0ae250844d3818518b6043c592884280fb000c0288ec7164e2ad41d98a6d164a4bec1ce404180820d943d6877310ce1474338807d20da1af438c92b51fb901f643387ad0ee619c43a4805131a2121ca9640758f5a1dcc433851d0ce21d2402883a3115a38741bc86ab0a023f746f3406f80061eb43b988670a3a19c42488047009e1d24037807511a2159410b8bfa80eb219c3d686710ee61d24027804700de01045c4886700a23b1c43f80472016013c59386710f5a1dcc3a4843b156a1724243857131a2269c8368c5b1be901be593843b00a22ad443f8835106e402c763806f0b92341a037c00300a23b1c55a91a3064229b450192f707390166028905b1569011e3d6886700822e24023804080a71d2421d80510097012c7ae898a809f000c560404b8006014455a8ae309622bc47ae8570808f08d47ad40418ee6391a01fc00300a230d426a8f5d10ed00de001804f058601441d9803f10d6012c06a8195270e0c3400780411e52014c01b938900b2576201bc00300a6003c023804f1076014443582c3076600fc02580d5011e08840ca938704560104794803700de0d1403a98330f9e029c2478643117e40ca03ac003270e0c34a8b813d206606ac45f8ee30a66030a037c0030f060c341b080cf012e545a02cc00300a22ad49c4805917c621046e08a030b3e271c84240538006013c028886b05860ecc01f804b01aa023c11081950082003c55a8b1520c62c64029938900b22f8c05c40599d1260c2029c003163221ac01b87831745013e1618051076600fc435804b01aa06549c382e3008d012e01f8047076621ac028841b04ea4e1c171800300b20144435803f0766106c13c91a300963d0c45786390c6a09d4118800f008e206c41d805309f201bcafa83f520ae013a037c003001e011c41d805900a221ac01f83b3083609e48d1804b1e8618e431a8275115e014c27c802b292e1062029c2c32e4a3a62027c003001e0144435803f0766106c13a9387061a08840208f291642483c22d404b80060144435803f0766106c13a9387061a09e48d182310442016400780411e520b0c55a95610bf222fc9c4837900a6576406780d30b3e2e6a020c003007e011c40d800f076621ac0288ab509aa012c020837910723b1c02787bb0836468c13a85c91e864e1c04d806f11ae2bf45568a4915a652244dd8d9c809f0ecc161886b00a203540ca82e3270d01060018047103600fc26a800f07660b0c4358051009e0354047822100ea1ee401880970146352c020407580060b0c02883b3007e21ac00780471036013c06a8195270e0c348b1804b09aa02048d1920b0b9204f47ad9523014e01f450c8345160e2c3c5328a7f139236a2027c003009613541d9886b00a21eec20d91a304ea548c7a193871432026c1868c5b016e2b02025c4d507660b0c43580510f66468c09e919b1e86183c06a81952f1100fe00783b305860c2c182830d007e07a4025804f09aa1ecc8d18f5b00d32c9c1a6404f800600fc16183b30616012c0f08305061a003c5f197948097000c16183b3061600fc0f0800f11ae07a44358e852b0a036c0258be3009e468c819878300a622bc056405380062c640078be300a22ad49d380b8809f000c007803f05860ecc18581e910d63a14ac280db11ae012c58c81e117c6014455a95871d123d6c05c951906f200da025c00300a22ad426a87b315fa3d748d18eab0b923d6c5098ae312d64b0a01fc00305860ecc182830d0616070c023800f10d6014455a803f030e07641bb807505c604e409b91a309aa1e0c0528b071eba299453f81a115e500fe001803f001e0b0c1d98305061a0c2c0e181ed00962c840278a192881013e0018d9118b62104595403f8006003caf082c307660c14186830b008e21ac028802f0056016476f8c6704fa09d48d1837707be0b8c0858361107603dc0358ccf1e86135431a86391e522c8401f84f908121a4c06e89cb14123d42023c00f07660b0c4358051008e00ac027830b1dbe09d40f4805306ed013e023800f07660b0c4358051083609d413c8231270e468c186804f2d1a558404d94f31672147c2fc83fb00d211842298a1918b602da037c30d067213a47a840698006003c023805110d60ecc20d823104ea0b0c02795612bc209e48d185f9013617241108ab5162a235c5878a4915fa3d747559489143626ec4ec87310f0a2c649058aad02a2389c314404f8006011c028886b0766106c13c91a30462088402c800f05863d0c26a86350c723ca4027882d00d22b8c95a8a7f08b621d468b8679143213ecafa899127be2b4c6948a4880d3000c007804700a221ac1d9841b04f2468c7a184d51e52016431c863504ea4e1c186806906762f1c03740698006) (ReplayFast.packedGroup 6 0x82a124cc01019a026cb5781ea83d30b0c94e83af03d2030c18141eb840207ac01842458cf65aca11fcfc711cd08e6523815115f508deb298ae08467360c55f4231a7f21f1c8cd842f266646441cf422da33644544519495089200c209ac5f902ea2e1c09a80308457152c41a852917f603bc1fe801f295908a663b8382844f19ec0f3913484471f9422f87e684430014a91421fa182098a023c811008d0646159940a81631754058418b8f8e062a0c4c679031105d62fb8174803f007c0c8421d8ad2170a10dc56908a908662b48450842f165c55a42138b1e2ad2106c5931569082ebc78ab4841315ec55a42058b7a2ad2074c0e9156903b60768ab481e703cc55a42018c0a2ad20fec5f5156907de2f88ab483e717bc55a41f18b762ad20f7c5b9156907b62268ab483d7180455a41e5889e2ad20efd2a11569077625f8ab483b321c455a41d790da2ad20dfc679001610b48d540479026011a0ddc4c1042d06e61c78ea0836f19bc7ea41b3862a0fca0cfd2b71da906660058c78832f00bc6354145864a05120cacc7b0949063e2a7939881b3219c06c400da9e600320c6c7191fa1062e01790868313209c7d84187a182590a0c1c4bd09e506061878db082eb12f489d41738cee3bc20b6c559240505ae33b8f4682cf21bc2484123868a048a0b2c86f0a39058641a84e082bb1ecc303414f909a018a0a4c24302e904ee435856a80fb512c03e4139800a2b0a09bc86705d9020e04180b8826b21ac6b341339652014a098cb2f00a102fe7b280be812754fc049412381360b14a798122822753448518112825b164455a412383c254241848829200a10b4aa68ba10a61047e2cc8ab48233026c16294f318b248a486081dd2ae2044c13b827f1052209480283fd0ea5024e38981e122fa564c63f84011052024a089c09b068a0c1a088c6730cea5a32022c6fd0da50036c1180448007000c006410f80060e72086c00319c504260018af0820f000ca0040f780064f3a073c003108d0376001945881b7000ca1940d980061d9206ac0032c59033e0018c9a8197000cb3d40c9800653da063c0031c4d03160018d4a8187000c1b040c1800622e205fc00314c902f60018afc8173000c55640b780060d7a056c00306b9029e0018a9680fb000c58c4079800622ea03bc003107501d600188be80df000c2b2406380062b8a02cc0030ac5014e0018ad280a3000c53f404b80062922020c0030e4900fe0018b20806712a42d588771b7628645098151029226446548bf718a213742879039195a4cfc72840058e52010426a807d00960014019804f10fe402c0288ec7156a000c58f803f159a2b2403a8aca807f00fc57a92ff15ed00fe01f8f810b964bfc56e403fa3024bdc4dd862710ee28645098063132225ac47f8d6b0ae225f406583e91f9d00ce3d6804109aa01f403c804b000a00cc01f867d0982219c3a4843b00b22c9c4338051156a460403b805315ee2b7453c85cb00dd01de593918100a22ad47c08adb14ee01be25888391a3615c4acd80ac80a72c9c97f403f8006219c33e80528067000c56092b500a22ad402084d500fa012c0028abb00f21eb43eb8b2700ee280c5048a0113a6329403790ff0bba029c0288ab5096230d4433887f0e52169c2d28f1122321be432e8e950a3a239c47180331192277c01f40a78b3e29d203bc8431a860c9c53b406fa56a135403e8005164e4604536403f884201bc0fd4005a56a000c03b80050096135403e83bf00821f5c671803f140621045b7804b157500fe00183bf19c6014455a8c35014200fc052cbf115ed02865f88a8c807f014455a8c3510ea318c43f872910ee167c2d385a51e2229d43b7928f05623c3447389e30df221045008b591412274c4d181cf1f8e073435f8e6d08f21e9a002c003000a07d402584d500fa01040288ab50fae2bf45838f5d256a00fc4b2807700060efc43b8a19129629fc587865d152e338c1588daf11f6066c0d180a51f8e053c4a14077800a1eb48d180071eb5001603c87ad10ce014425d88670f5a3d6c451807900ee588c002807900fa0efc3d6847d1012093c6064077809601040018722809701e43d6886700a2147492f804b170e3d6c801807723464f44811404b800601e412d843b09aa014402584d5164e01e43d6867704b6014455a808f0dea416c6ff408f81421baa03ccedb0eaa01f426a80410f5a219c028804f00f22e1c062808f0ff201dc05b80b92c4600c405397fd046a20a433e80eb06ed02e600185330c16520c25e8e070a56389c9a684291762608a053c5330f5a2e1c26a886700a2588c0188233114608d4a088ad70ea60fdc783948280ef19dc03b4079809e3b6c3aa84d500fa01044338b2700f220a433f867d0cee1cf40758377076602da03cc04f09aa2c9c3aa807d0082029c03c80b796c602b65998a8f1a862a4203cc04f09aa2c9c3aa80410f5a014455a87290586468c1d9923700f217243fc80ad10ea28646548c5b10860c3418280811ece2b6c6a19052815b0ecc16182950171029e02784d5164e1d5403e87ad10ce014455a8197014e1baca04841f176202b4b118031114604f42e480b7058602e69a08304816f2c9c1df80b71a3e3b3456c8a892912335a05bc003164e3b1c87f88d10962143418e892119c6322a056c7ad00a213540cb80a72812)) (q (ReplayFast.packedGroup 6 0x30d499e911918b6280414288b70622460c34443119086280c61a933d223228045ac8bf714122354469839b06222acc4218a01194a2fdc8b383a8862306cc24b8a4e82b729b4043813900ee4f94469884514061eac97b918302b50a160e08a9f20ca2a220e0cca516b22fdc2548ebd2222459c5b597f9169606cc541415b83ae0b7c1848431200a35640ef8b7a8273017c53681390a6615fc55c8abd22c6197c6ad8a530e26048c04a8a8522ee0ac418880aa829b07cc6008244827329b4043834c815707cc600852a810f021c665408991a6211450189c71b9e3812043c2c102b60af202fd1a9009e02241608a6d00be2b5454380db1086316c83297e480bf29b4044805f14824d84873405f810e02ac06d8a6d011201dc51b867700be0b044218a0317fe30d463191f722324cf493281d7180220b41578d9b06de0e742578fcd16ba238c2d984e28157022406d833e8113021c03b80db14da02243d5867727ca2ff40b394f30382079c0a64089946e458c9c84087809e021c536808915aa28e45628a870bae5f92044ca6d010e0b0406580ab01122c22055c087050a04e45368087050a0b0406588431406280461a8c6316b2329499e9119073e017c1bc836105624d4c055836f23310d864218a03186a4cf46318bff150655ec1b0439f947628cc75e808d008e128a1bcc8b701960b044218a03186a446499e8a01194a2d645fb87ab075a1a243aa8873150a2acc2d984a3212a011a19fd16305823b8a044ca4115b62a3c254808907490a1616083a0810f0cfc0278ab1073e021c0658ccb1086280c6318c3517fe4cf41428aaf1612402c1b08a4a850b4f941da4087a7ca032c6658843141a23645018c35140229ac53b8a8114de28c45388379149a446404391111d7a48cc142439f8196332c1a6433f873e013a0adc8b7054a0cfc0ad8092873f0e7c9f28ac314da2ac41dacab9075b032c4698c37017e20fc5008ca517ee282446a8a03186a2ffc1cd8a5322323db455981a111c6459c628825f11dd0e7e0658013073e0e8e15287131a150e86065834c873f458c05f8ee2873b151402f868e873743440d084d6872f57846e88b4482b7056c1d383e287172bdc8578af8870b0804a1e4383818e210a1c0cc0103d60c521bfc59b04190dee0f2811e862b0c5410680f300610cd6523854715f502fe19a80be843f058cad8821e86f329bc2548a7086eb12ac76e437382ea152c25e84ea85a70b4c66043719f820f1c4d1436f8d0e144a1b6ca870a822a321b5cacf0a822be216dca6b14ea0b6c756436995462a7cc628aa686cf2be47518af686c72a742a08aa286c3017ca6784df17d50cc663184d313450a8e19882a286bf13d4684435da4ae07843c1953f0616452c04080cb1f4105a6389816886b703cc0fe820c86b32b3453c90e714850d5e16194d1075e087a1aacc0103e614a2191c15526e1088e1118322869f12a44429167094612221a5cbf716b23154712904b07a64ed21a4c1fd00610c8e4c487e6811b17a404689e484ff19bc38790e31c3e09fc138429d83be0a720c5c18b043615f20b0c6710f7a1d2c12d8323218a1c3c81189f50c3a05848028c46868f1214ad24327964e303c19343438566126a14dc29b31d908b6161822c8683066c980433d84163d0cac2433b944e316c1904339a03a29aa122c5290a5610b41229822861f0c3c07994e4866f0d14674406f81da0c9427f84f700e601ba199c3b102810cbe0f981dd2136084a194c3f906dd04560ee811502160c9427f40c583ba0834192956c80bb03145418aa3108635e402e4327a4ea220c2e78ad8864b085c7ef820c8647096c3de808e863b01bc27d431989f2301c27b43178b9e3eea18ac1ed04250c462d19364861f03b41848f4504150c260eb81e50cfa1d22183c67b1c350c0643582350f8a1d2a176c55305d906b617582e304260834b2c80f30d7206b4725829c85ff4c8c44191071109076e0d681db02990b162a990c129e60b147d142c990de07b400f8d8f05910bf601385ea85f71e5462142df8cee1efc16f42f582ce0082176d0c10ee90bae0ee883504d2099414e42e7910635b431342e5812a45dc295428f8f2a0a3a0b8c7c902e10b8e40e879b03bd0b86387842f01290b7e0f68748859f19bc66442cd8ed22daa164c27903be0b1e0f681f704250b162a9864c858331a408642bf81da085a15ec2cd065602fa15dc66f16761c3cb1f86b485735d2c6808304856f316441a854b216e1b540778529292610cc24e865083c7199423b91ee836317dc86085fb106a152c85b84f701de326413a852d0e7e044426c81e32c4a06c41e442ad8e320a6c40342a99ca659c214ec1d90416083214cd53f24ae5154018849d2ace2022144c70b0cde54fc92b818528aa58fc215951e84af28645138256850f1c2cc518fe685074cfc2ff427d8c92201a103c66f0e16081a13cc1f1004109de1ca88ee80074014001974884eb36acb8e8fc4845b08c411642738d3a047a128d2ad03b200c44fc83cf04a106fe0df89db0402081a138c1e1281d09be337929c84d70a840d2406180c23232132c6751ccd01ee132807a84d320d433984150d69098e25e8fbc8497092c106426183ba2ce212cc5ab2fc2367212bd23324810956105967084a7082c10b425184160dda125c1dd106a414427f841509b2) (ReplayFast.packedGroup 6 0x3b8c29980c7012a0b9421781eb0f6e0a6a07dcaa31e9a2a32055c7130002077453681ef03b204e4a9f816b015619dc07d81411db605d604782be815700048b18ee30a6600d40f98175015500d654280dd056202bc54d88751c5245c450c8a13006a255c094cbf7071e32b44428c550252141c484416b83ba07bc09c953f03b2064492b854b10360cba0a0c54b02d502ee16180f3014608041d89105028102ae055864d017506460ec871324ae45f41838679218a094a09cc1d906b5048e6348019000204e458281230345058e1c7840e8247048c03c8162827331a400c8a6d0002134409c8cf714c62aac42081d90342636c5018a09140236fc3aa91630ede1db44e38c3518c623545fb8ca50b365fc492f823d22520b5412f89af11ce0e04299930106865f841f38ae0827331a400c813900f2068c0b1c75522c619dc0eb87ab0a6903d63a580f5100e09b415340bb83de07740ec829d041a084c079909913f213e418c80bb0ffd04e60d18001024707bc3aa916301f707643d582df0612497c0b28349053902d6bf889ae8033006455c407b964e30ea00ccac3027229b400081d5108631a400c8b27097a14cc55b8a9b018e167c091887730da2a1200cc1d51082039c30b8c6903aa210c299813903ea29b400084d100f612f40b58a9b22c62af443a8019143227244a5819080f731a40ea8841108604e45368ab31536037425885df00f658c41c4838f150a0d1477b407ba2c61a149f2926f1509006643a8a1317ee412c50c894b143e23644b58a1b13b2197c0b1891b127e03ec9ca8019087a05545d38735016a1e7c3ce9265052201ec1e141d5827229b45018a0118b630d45fb8ca503aa0a4c88c924d155621d4827904b28821d543b683890722530492f8b6b1dee2d2c0f082c3068a119c2f1830b0062220c051847915c251ec767416b8e2619343d58fd902d60c1c80190c1013e14aa149cc3504464f94a9142239536419454241d582722afc152871303aa280c61a88750eaa458c1a887ab1f1a32e210fca0b137e28045fb8a03186a3aac2cf875505cd07565018c35157e075443a41f9994a2fdc25885df24ea31448b3933f1a210756389875522c61eaca45413995722b0c09c81a391a6483a0c8c23b03464954a56912900ae3b5c34c40fb927e268447193950b4e052c07d85490962177c2b94163a09617fc8db8dea827329b463488d30eda1dbc3608841140628045068c5b186a318c4cf8bf711b249344758b6b11c6251448e89150272413c43b904b20ca0e241c8859f1696119c2f18fbb08ea058c52793950586055405791010186038415c85770962295a0b1c1a11afa0b545b388150aed04e6528876f1082280c61a924d0eda23ac4a2893114022fdc50488d518c6068473981a104be0a4c0fc819103a900ceb9c8032800300040274109a5f23ff2000c0011571024e9198b6b192211bc858892d0cd244c40e84001800231a40498abf1bbe2a6a049cc691996000459b8a7c804f009c85d8222800300040274033958602f4084803300c50006558800129060b441868ccb058204e4ae88af514ee058c15e832d012629045808dd126ce0ee4906821e82730b4466582c1061a29b415e8093065a04e49068a3681270e8c00981e101260e9c8a542d18002520c8648842843f2b6c57a85412ba652e47bf88830d8e1b0c66a41638b560b44639910c8003000402740618b6a01820adcd4f1a824904133914c80030004558414d90de03e49268edb03e630046df830f06fd04660c88d3c81ff3a54b0c8c35223246bc4cf85df249a48c44718e7b01fe230c1f79450811312cc25a8088820336fc082939e811300744718973118610441a040478df220fc50489d314022fdcb0c8c91140630d488c8ca518c6334474a916705620ad48a68e7b0a220c4c72881a10656491a000c0470002406400284ab2bc202242d19163285200dc9b04089808e00044558089020215fa044d01914da168c8c084ab1ba2363451b8a9b02c6022418682c1057a0a9468c4089a032001453684ab1ba2168c6c68a3723022a6c0b1839701120ac415283531a322a12000c001157102360768edb061d021e29b84a919a20ad415984a329b2280c2068e51102d00060238a6d1ba204e455d8001107e210406d8ccb05820af445b821e8003197409c8dd11406282450089d317ee2d64000808d0a66036c5618c35267a44646e8865d192239ec84a8a8501360d5c90680ab057a021c54d4001986a4cf44e380011da2606c16082bd065a458c08c8a36827315fc55d865d1ba220fc501808d1d2a12a455940d38cba324473d408d907e280c61a9119138e30dcbeb88e31f9a334415a915f05a64c02043c5a31082034c5018a0914021dbc61a89d317ee3244825933d1cf5011e02791a9008e2ac203bd3e518d2017e54390651539011e02f813914da021c023808d157201dc52940478afe011a03bc70703423dac50189c7186a318c7689119267a46c416c88e322be1a5a023ca6d010e017c023813900ee154c97d81d7029902363d5871302d60c1c162404794da021c0ad804716122b6c5478ebd094602344218a03140230d46318bf716b2444499e86cb03662db2023c15b14da021c09c87ab1086280c5008bff186a2d646529119267a0c44572900b15323db415884a30756011a188c8431406)))) (q (q (q (ReplayFast.packedGroup 6 0x254a378168803b001c02740199da6239444188850bb209da003c0071571005e61a887710ea11944cf8c631402283462d8bf7194a236492192451c5a4c645a588ef12fe26944d4891b0ee2005c9b882430b6e055446e853f249d00262e7821e800f006400480072032007457b859f1bb22c3400291631ba2370200ec6f90012007400380232b562bea011d0190df248d200ec007000a1be480c80091082280c61a91631d56513457c40078032001c01f8841140630d4b608019000e00fc0048841140628045fb8a0913a66034561865d19220074c48936b186a446473f8e7a803b0024003801928c600042688ac3007e21045008bf71412274c9c1865d1922280c5ac8c35301a46bc88c8e7f08ba034c84a96d3003a3fdc5938088803b00fc42085db141626fc9068cbd066a051a003c019157631a4004800109a21be44208a03186a001c5408aff155e39fc07f88771e6e166c2cf886f011a077410b820d03ca07b4956801d03d600c4467813f2ee20aa200ec86f099208d454c837707120a02003c6f9108228045fb8a0913a6280c61a800714ea29ac88c936b233e034a003c6f9108228045fb8a0913a619746488a0b137e280c61a87d7223246bc00e80d3243e001c59380230bb614e431640078fae007426884bd000d007637c88411406318c61a8e7f154636fcbf980f8800f1be44208a03186a44645008bf71412274c62d80d3000e2a8c1c99242800f1be44208a03186a19744e39119235e00744c188eb127a239c4818a0116b22fdc50489d301a6425447193831922267c63185db26d63eec4438ea315522a0c3c18389024a089443795dd058602d402380e114a20234003913703560e0205aca83058621bc4d180b5068602341f28e531d9503fe3b685af1b81038625b859f088e15d2023c8150db6011c01d40b58b3e0f42023c1a102fa40fc46e83eb1185008e32e86f9164e2b640708047102a0402004c0190012008c37c80b52b562afa05ac0190012008c00291630df2483a011c023000a458c73c88748013006405a81f5001200fc01195ab163603e4634989081c3210450191af0cba30d488c8a01194a2fdc50489d318c6034c47188e70232268ca2884210685008e01f8841140630d4b604009816a0004634802315861be44208a0117ee280c3eb81f501c207740f780f9289a2aa40ec8139011a083410b85c903ee07944438031255a002207cc6f9108228045fb8a0913a6280c61a9119141a23648f286f90cba32449c180d3005225142828dbe81c31be44208a0117ee28244e9865d19224e0c50191af186a44646528b5902e629aca2680ff249a2aa454f8e7b0236179484a94e52bba2a0c0038186804731a400c8b110046280c7174023803229e455386170002134461a8d23223221d443b8b0b0eda166c437802303ba26bc09c808d01f20414a72820d05ea008484681f7105244dcaaa8a908047006453c8aa70fae000426880e115ba152c6e88c35223221d43b6924d119a246478689e311ce2dac631928f1a46267c4e38841047a28045068c5b03362fdc46c92431f8e47941c889a316da0ad41a185e30045038661a911910ea1db492688cd120a246478689e311ce2dac631928f1a46267c2ef84b113460ad41a180230d1a0b74032853f260607e4500402390823eec500802317ee0384866843f0aed039e63190af1a6208fa05acac3026a00647a88a03186a4464a7189c714022fdc50489d318c6039c30b800109a20514091845d270646bc53181a118d2624443b81730169048e88c8b0d14be37640d091b12fe2048c4d7414580323d445018c352232538c50688d914022fdc50489d3000231a455d8145031229440a691e501a506262a58188828b46bc32e8c9127061f5c61a911909a2068c0d081890a66156476c80d303aa2a7c0a28a3a83ab1974044c089008d068e61a911914ae29447168877211e39ea0c4cc63186a271c21340ff8cba12c44d182b501fd04d6073801929c60004a318a81307629e452688411406282450089c7235e274c5fb89f32c3221bc09a8a7129da152c6348a6b02e607bc0f982130d5e0cba0b9c84114022fdc06b91a111c504d64378a81108228244e98a0117ee32445268a03138e27cc6348a6b1c5a39ec07c93471db636fc1c483f90b4e0b0c18796e281cf458c00c94e3241d006655c8b3702e604d40d186f501ce006400087b30442142450c88d118b6210c2998b270fa2031c14f929d083206220d1c1a3026b0064000813501ce46a400c413594da40644208a03186a318ca2691a916261ef409a887515c24a3c3aa84b124be268c74482b10c4105ce46981730347006480c8841140630d4110923515f505ce46980191082280c61a88750eaa458c0028e590cee1ef443383010e960d9400840bb83ae19dc0f08b39017605ccaa08031075e5042034c1d900d1006600c8ab883230bfc3f3401980321f5c07395aa82d71da42d28dc08283177c5018a01186a2fdc92690a510ea179c16690cc82471c0c4208a03186a42949268a0913da271c3258ddf0ec637642d288eb16d6239c4a2898712e2126474790d90fd2068414740199586006455f40ab83ae04e4034c2df274100660918c690032000438980ab00f2076403486770f5602543aa8edb040a0df40cb8380812b4fd4402406980021c4c0ee916300d2) (ReplayFast.packedGroup 6 0x77463480b903b2365c05380cf0562275c0c98fe519e203fc5dd4009956e00240069483187500360068ac28033438ca2a8e3d0309003600e8003106a002463480790e1619bc03d8cc9032e127c00691d30f0640dc3aa82872671003603c870b030620d4337818d1992025494e821b006215f49568c75035209940a28306801331a400c948301a6000c00c9483108600246348079003a1c2c33781d9001a01dc5018c3510ea1d5401180b10b563cbc24a8a9c8163460408780b1153d008e3d580f4801b28045fb948300f21c2c3378cc900de065c8e9800d0f060fe4442400d940630d462d88750eaa008c092800d092a2a0a037cc010e1619bc09d8207040203c200ccac3003a000c004883501f20774634866f00de2c9c4218a031402316c61a8bf703b22ce416d8125092a036400c8a8280df077400e8003106a04fc004cc690012520c03780d3a3b204d4540406f801231a4001801d0e1619bc069806f00ef29bc53583c114e101bea41801d024e210c5018c3518b647b403b400995860074001866f106a063410281dd18d20024593884314022fdc091806e801300743378835031a08140ee870b19924a740f5803101d2083409681d7031e39545ab80c719e207fc00441519f964bcc47140f183b203cc078800b04e5034e94e81eb01a501be0ec806e829b4bdc56a41458f061d5481b4127a906210c5008ca517ee280c61a88771e5e5bb429d85d518fa1e0c4728185024e3aca09fc1d90e1619bc0df92ad18e903e663289f51fc9034e0ec8cc9180200c40798ef304190026421801d106a1c2c3378009040a034c0ec80ed057e01bc1068e610709034e385866f0f56034a001c04f000631a407c8aff23b22a047a48135a3022aba07ccc69028a000c00e86830fae04d409f8af714ea2a8c52d82a301f21c046df8a03141228045068a8d0b6616d42d18c3518c6274c5fb88d910ea4c648f28cf915f2277409d819d0d962b643c78c91010d04ee046813a826b2b245668a9d026a29541518701140628045068dbf186a2fdc46c85b10b5e186431188751d464dc44ee41478e0236fa0a2c04f0006051456a8aff23b24f8a0a2c1f5000631a409f8af714ea2b245519483108646047718a03141228045068c5b0b6616d461a88f113a62fdc46c80fb2486419498c91e50712051434d8af906ce19948508fcb1d36445c495847318ba1cdc0bb81d0828b2b2453a8aa32302168c0ec8843140232945018c63186a16d42d9859b1dc6007434187d70e5202344ee9771099204ec365824303be0c5456c90e523320b642e4850d0566453209fc7d7003a000c63486832906486c09a413b83b213247798380826b210c50688d914022fdc5018c63186a29bc5668a9d021e21d473f93bf092a4c649b585af11de277447f8feb048605449ec411b9f9a073462e40038006013a07cc1c901c5025638c877304d2025206cce7f041e0362006ca03140230d45fb8e7f0235000e5618c69001a134400e86830fae000c59388431406282450089d317ee03e457b8a7515b22a8c52d93191c5a005c38086650f2e353c84e840c81f32fdc593812301f204ec09a8abc827729e424a8b0a826b631424a8a70824701e409188d121065772001c00d18d2007441a84bd026a2bdc5518a5b0546280462d8bf701f64c6416180030406384c57c4135801a31a400e80fd097a01e45008bf7024628045fb8c5b1866000c69a812594f65e4c9218aa880070b0c25e883503b22ce412386730222000c12a4123906a21bc2908783110622142e485cf071202341bd81ca82374284107801911c503f64208a530e022aea006c01d18d201e400680fd150229d4538853b0f065234437852081fb003459388431406318c61a8c69003a1c6441a80fd15fe21dc43a859b0b3e1d540ec82eb03ba0994134831b0416085c243860f119e04fc15440fd801a2c9c4218a0117ee280c61a8c5b18d2007407e80fb0232313407c84952f25046638c8773023209a495640fd8e3220d416180fd189a2adc1c4887710ea166c2cf875503b20bac1328269067903f6161811881f30da4554400d94da2b0c00e8c6900f203f407c8ab7082a025425e800d0eaa2ee407f85cf29122894be3400d882a025495684bd0e3220d413298bd0542008407f80eb0b9e0034be380c70675025695684bd0e3220d4338877310de02540c6826529ca03ac0368fe281f312f438c883520da038406383211402316c5fb80fb2f8e17242e781d901f22ee40768205041903e635c8193036a03e207ec01d18d21c6441a811b1086280c61a80fd15fe2abc161918110ea166c2cf875505d6099413483cd03d503f600e871918d201e408d8843140630d425e82c302322adc07e841502461d545dc8eab01fd048e16184bd0e3220d413298bd2d1a0a84010806d1aed03f638c80e102360ba48c1884314022fdc501899f0d72064c0da80f9183a173c2cf933f01fa097208dc4bd0a66031c59f827507ea0382069c77301a5046638c88350ee6384c13288d081ff03b40ec82050649015638c8bb9031a099402a40f981f2081401040f9818e20d4083805717d5038625e88350a9e0bdc78297b281b3428447140d383ae11ea05ac7f70ca102262a584bd03de07640f98355269a084a023c1d7058d00fea01813b2c4609ec06c402390de1eac33b925f0e92)) (q (ReplayFast.packedGroup 6 0x8c55d404d8b464602011c02318d2006c001804d05f20224420404d80e60232011ca6d0006008c2a584bd0daa007441a850318d2013455397771522413c158908d12ae316c4eb82f100ae21040c9808123161bd4ada802e809b000c011854b097a1b54634801d106a01e2011cac314da2aec0268c690036000c00e82f91082280c03d82f9108228045fb8a03186a316c0478a9b10ee4c642cd8203209e008cbc9408f8a9620d43b9886f29ca023c0b28ae7004206ec036408f8ce253940b3404d957631a400d800300e60134046c0db10860226501807ba5ee2ac2026c01d106a152c0268079953601de542838f0446316c08e80e31082166c364937c809b152c41a80230b7e0634088804c80e700741ab8073156212ac54d81b9150901ce2a98719106a12f400c80e10b7e105402a4059986a47e402f402f906a16fc5dd4023897a06c415b401b8006007400d866f0e1601dc0288ac300e631a402c802f00c602e402581fd0bae029c011807b01e101de00e801b000601cc02c802f01ba01ec4218dc3027100be039870b2a7e01ec03c81ef03e209e403b8bb9005e023c018407b8e16077c0ee8d0500f501e6a9f808900e61c2c0fb807880b331a403981d90e160164046802b03fa03cc03d8139023e07c4b2c877e80f70b8c03d408d80b21c2ca9f8077005e00c4046808903e209e45dc808f852e201c3248808811b27e40ef4089aa7e19bc385803118d201cc0ec807902ea1c2c5dc841d052e0e1a017c0730e1600bc24e81f700f601e413c824f034901ee337881d03be3eac0f38fa680f30764337808f042501dea9f870b05c601dc385849d03ee01e4135827880f3076438581ad041a03b45dc407784de00c2039c1d90e1619bc0f98c01199201cc0df807701e604e413981f10f560bd203bc70b0cde08a412840738e1601cc3378cc9180207cc0ec929d006203cc09c811f03e209e4b2c8bb9250d01ce60081d9106a07bc2a58b1709ed016641a81dd03de156477584fb1fce00240398b9c80674444bfc4023858607643388773011a0b2403d9551006244dcbb8827903be04e200dc04f158629b40118003003a31a4019801b00b22c2c5538acd15ba3af429b92151dc6280c5008c5b0ec230d488892332485016630b86830fae016403c8077010f15fc4214077940628245008a0d18b630d463188f113a62fdc46c933d10ea21dc98c91e508ca01dc3cb90a11d463f2c12b893903c501de30d8adf13ba01dc8888feb015e416203cca9f01062aa42548ebd242a19943cb8cab140628245009199186a274c5fb8ca505660ad499e90a1069e238c6048c5c80b3185c3eb8a9d158a2b3c0438029940628245008a0d186a318c4e98bf711b221d443b90a1248a4c647168465005226bc4a2810502060b5c9ca82b3056a1c040ad401b9576300400181f3006631a40ec8023003a1a0c3eb8ab10036210c55e80db0cca316469a8a85144a0ac4198401b980207cc2818617140628245008c5b00b230d463188f113a62fdc62c933d01b62a6c8c088752632490c2cd85b3042610ec03b86650f2e42847518fcb0e6e445c00d4077948a2774121878e80b3280c61a933d141a23645008bf71412274c4788c5b2f8e016443a931923ca472c8638125110211cc23b866521423f2c00d873680b328045fb97c7140630d499e8b591412274c5418aa9288e0ac40d9927d214242bc88b811b11c500ce63481d90046000c00e86710ee60234164803300f600c402c8add154e2b3429b92152302316c2cd924302720e24037d77103bd0166001801d18d200cc011877305920764338807b006207f404687290d061f5c044857f1086280c5068c3511b24cf403b807900b201bc54d918110ea166c2d989dd0ffe050c7f54077940630d499e8c5b140215fc3b982c903b219c403d803103fa023438c82e300de083403b827904760a12044c6170fae2a745628017010f596c421407b8f62461a037c773059200c40fe806e80f301ec39480af00ee01e203dc841242a1c0452b4079940628045068c5b186a318c5fb88d9267a01e4832887510ee4c648f28a4f151211944ee870122221b2c0434079940630d499e8c5b14022a7c0418a511506070438080a880ef132401881fd02b2025c199406f811a07645018c5b17fe30d4037924310ee0e242cd977103be0c52037c1d9153e28d48558d290812166c836881d0629005e00b8a0280671dcc164808d0ce207640f98c01041a047c0f8827903ca0bd411792ad29ca51b48ce4023809e2b0c6348003003a29b40198023011203f426886170d061f5c55d8ab305f228045fb8a0913a6280c5298077038e071403786650f2e0fc46a7926d081901be0378a0280ef28244e98a031a8201be00b8aa8806707bc0ee8139106a19c43b994e50612569a011c1ef03ba076441a8019011203744218a0117ee046401181151771008e38c81ef03ba04e40ec883505d6003413485c903ee082c4418031018a1e0c1564019906a3bac004800d8e320992004c83519f9000e00480bd158600342e7859f00a20074001870b0cde1b043418c69017201e443b80f71432287c3c1894b11b2058c00c80a6801b002405e8ac300a2000c360801d0d06003402985ab18d202e443b8a19143e252c46c8163014e01bc0198052801b00245618051003a000c385866f106a) (ReplayFast.packedGroup 6 0x1659e8a03186a42945008bf7141227b4002402798be1bf43c68fbb02562cf45018c35214a28045fb8a0913a627b4322933d004e0e548638005039242c2013c02b004d00be255802e805b0b0c41a84bd1c2500ae8528f0e804f04ac4ae89b305fa0e62011c027073100865118b3d14bd001637e878d2646001200fc139008e00c200ed3b3006d006e4218a0117ee28244f686fd0f1a317c00c8471072a0012009c0bf0f1a14ec05f8003316e13943c68c5f140628247dd8c3513da274c2ed85d9214a39fc23880128033210c5008bf7278a28244e989ed0dfa1e3459884710a76176c009cb6b194625dc1338424801f007c010400d906a33bc608400596d62da40c84003809e4004027800309aa31a40018a6d000a007400687b302ba06140e1841f00262c9c4218a01194a2d645018c352032003c43580a105620bbc1c488a30b923b3456c8053153d004e0068013018e210c5018c35003a1c2c00187b30fa219bc664818510ea21aca9b92ad0eaa27e4018806702e20122009c00d18d2000c5368005203200dc00980512906460497d801a8027007400187b3030a1c2c8bb87d1106a12f42a7829f005605c46828e0100d60352006cc69000629b40029019003a00345938843140630d4009800f015e028402e82b12302167c56c84b10715004e5938843140630d480c801910ea493400787610ebe028497d8151119a0ac44828013097230cc1c54013856219ac63188c300ca19b40c08e96801b0034634800314da40640098c311086280c02892f700a9006e2cf8ac880270034634800314da001480c84d1006e004c55e80c71086280c5048a01186a274c5ac80a5186a02841588875249a3f2c3af876105f200ecb0780e7039a1afc17987990109004e0068c69003a000c0028037016e12f441a8a6d20321c6400980c71086280c61a8c63014221ac12398ff032636bc54d400d80360034634800314da001480c8059004600b4158805f15ee0424566405f8cca407c5648a550b3e051a02cc01b001a02bc634800314da001480c84d1157a2aec01dc2f92f36280c61a8c6310ea493405082b108da42bc4818fc7007606048268a5080372aec0068c69000629b400290190036008c332802d0562014480f948300ab2b24029c59f2301014654e836325f500b6541974706da4602011c36b25f62b3a00dc01d0e3220d425e854f01c21054a73805480332c9c61d8af8801b000c002803680072b0c63480190006008c00d800d00a6018c0678dc8801b31a400c80030046003400d86c1003a1a0c016857f25f500b61ba8a6f158a2a74543805f0562177c071926f071e252c656817b1f3a074a00cc0030046003400d801d18d200b4025801905861c2c3378c7f167639dc1ae8ac280970dd40318a7114762b14017c5a31a3900b6634800d0006008c00e870b0036005400ccac3009e1b043eb857f1dc2280c5008bf7186a01cc79a8875249a177c0fc82831f9500563378c7f16760d1473b8ef68007008c00e800d0036000c634802d003202b40258015005d00660168c69003a003441a80230e1619bc00d8003030606342df801900972b0c02c80510172012c03185d7014d016606e83211402316c5fb8223065100be02c8159005d0166385866f2a7e20d42ac92c502be2ee45dd8021140a093421b88d104fa0022016cc69003a20d4011800d0e1619bc0018059058601b41d8802d0186089c1828fb7082a0272016c02d106a1c2c337818d18fe078415d85bf02ae0c2c09e87ee80db31a400e800d0cde000c011805903d220d438585cd0586037400d953f00621bb48718185093a079c21584371f6e008414480eb00da1d54b38808115863b8c03188751d8248fa02cc70b0b9a20d433785591dd609a47f381992bea0a6403581592aad00be01588350e1600540179375036d00be2ac88350e1619bc5dd802f027a05b2011c01d001a1c2c0018c69004601dc2fd8089011a276c06192ad011e29b402c80a7019e025202cc01d0006003400d8c69004601dc044808d018617ec38589db255a023c53680db1086280c62d80590299023e1d89262811b0074001800d18d2008c03b8089011a023c05380cf00a2025656180b9009661d4029408f803a000c006801b18d2008c03b808901b6210c5018c5b186a02348fc8a6f00be2b52046c3b11c3d02262fd802b0e160b3c337855302b2026417682c50a5e2074ad185a9002a05fc0688607273a045c05a865280ef007438582cf0cde54fc0188da12c7627e43e8929d079e4ab40248bb901d6105c1bb88191f6d0126385866f21da0122011c70b106a12f42a5864d004617ec295812f013e00bc0d7948715cd00be41a870b0cde3f9c01787fc80471c2c2a5864d106a0b3c01889f900462ee43bc806d15cd008e337929d106a3dda006c04f0036000c30b801d0d061f5c634802314da00342bf80731086460450185a31e0601dc56a400d95862aec54d84d10c2e1a0c3eb807701ba02bc006808901f901de4218a0118b62fdc98c8203002e2aca006ca9b106a156455985df011a01dc00c83450019023641a859b0b7e21a40c686711705003641a88d1001a47346744089940628045068c3517ee2364926887710ea412c98c80d70b4a246c19188e280f32b9403c8ad481072b7456680798a6e0132039c08325f62a72011cac314da))) (q (q (ReplayFast.packedGroup 6 0x220c011887710ea4c64232801b267a00acbfc9107003d008e62f86fd140630d46348a9d267a00c2010c0130c2e000c6348b0d15562b44b068ae113de32ac90a8ebd23023b8c5018a01141a316c2da8c6317ee2364bfc8e2d2632005e7f5824311de1e3c985400b800631a40988a7914d629f48108a6f108201fc62f8391140628245008c3513da274c5fb8645267a024a000c009002631a400580010042280c5048a01141a316c61a89ed17ee23648528017154e2b3452f904f23ca1914015828d0e1248cc17d846f0fcd005e5018c35214a283446c8a0117ee28244e989ed18c60ba430b878d0dfa317c00b887710ea119400d9233267a11bc00fcc912262007a00bc2e90c2e005a000c00b0012004c0018c690002210459e8133154e0d5c6c48a42800307d4005800900021a0c0098c69140630d463190a500462a9c5668645267a0d5c1ac88e714860acc49381a70f1d008e5018c35214a283446c8a0117ee28244e98c6303ea0ba430b86fd18be005c43b887508ca006c919933d1922007e6ee9128802f317c37e8c69140630d48528a0117ee28244f68a9d267a00ac011400b8012004c0018b0d0016210c03e835709c9002e0018c69155600245688b0d00021a0c0098617140628245008a0d18b630d463188f113a62fdc46c904f267a47e443b8875263247941c4803b0b660b0c523801f0f1e26ac4418243127223bc0f189dc801329b426882e90026185c6348ccb00160024b6b80170042280c5048a01141a30d44e98bf711b2429443b887508ca006c56e96fd02820fb200dd1e51c4a1e3437e8173008a26bc1469720802f31a466580070d06000c5868ae114c6139400b87010f2e3eec2ef80288013002c6348ccb000e1a0c26882e90026185c00181f5212e21045018a091402283462d8c3513a62fdc46c96d710ee21d48f2859b08ca413c1c4839100122afc852801b008a2b749658b4b16da249408091e91db101160b989af0202204c1598045192224ba00dc78d05f649ec521814b16d5002619b8008801731a46658007106a004c00180c10a9601b40059097059621045018c35032a006a036c0130a9631a46658007106a000c0609097059621045018c35032a01b400dccbf224d004e0278ac318d2332c009801b008331a40018a7907f2317c53e401b98d2004c0018ac31996425c4208c5b04450066634800329825de2009cc6919962b0c0098b271086280c5008c3517ee006c00c8073011900665618013164e31a4665884314022fdc00c801b8006022200cc00300262b0c6348ccb164e210c5008bf70082001c024801915ee2bec55194bf166246040ee81d90b92166c1254019809231a46658007106a000c593884314022fdcb0f83891a9a17547278ffb01ca21bc8c082c311a23a642cd831c802701045618019003607d46348ccb000630c44218a0314022fdc1618a0b137e30d45ff94270e02004c53a8a6b14fa29bc19c8071277e01fc9198c5e802731a40618c311996210c5008bf71412274c5018c3505d2023443a90a50f1a317c598876907120c0c0e180450dae204c08091171c4a004c551401b958631a466580031862210c5018a0117ee282c4df8a0913da30d45ff9427003604c453a8a6b14fa40845378a31214a11c47128258803730c46348ccb108628045fb8a0913a6280c61a8c5b011a21d485286fd0ed2006c5518ac9147e4f9cbfc88131921006e62f8b310256210c5018c35214a28045fb8e7f003638940284019800631a46658041070628045fb909705d22b0c03b88851f762adc09580c718d2332c1c18a0117ee280c61a8e7f010a42940288e2500322a9a042c0c718d2332c00183831416283446c89bf14022fdc5018c35161a2aac11c93191fd6145a03bcc691996001c001802d1c9d0106020808480e7000c84b8c6919962c9c4218a0117ee280c61a8c5b009221d4852809525961da455197f91591010603b8c6919962b0c005809b18d2332c1618ab70006425c4208a0117ee28244e98a03186a010455d8317110a3eec60083890b920c2c65085308083000c039400b800e3f146d5848b0a9e20d404d82752b6a3264005804080ef01dc04240959a9a52e4820408d80064022024c00300922b82042c0851585022653a90211a9a29c2042c08118d2332c593884314022fdc0248ab7294e2aea024cc6919962c9c4218a03186a42945008bf715b22a7c73f8e2526d60122040c003157d01de6348ccb00062b0c84b88411406280461a8bf700da0b0ca688389110a3f4c039d1ed208101b67e28dab09160b0c0894041800601047db4063a95a0026468800880ab1c3c0c1883500aa07644ff8a10801b0034031406b8aa60b8438782ed058a2074ad140659082192c5018a01186a2fdc5ac802b264642545a5406383e6000c0f7883506e642da006cc010cde20d42a781d9048e5acc122800d041215f202fc86b0459017680c8533290620d425e8609082a03bc782821c80b30764337883504c10156600883517f607942be4053a4be0e02028d0a51cfe01269e28b4b30122daa023c64b02d62db201dcc0103e6316200fc7831c9e5ff4211867103be3a4400f822f04f1009625880250bc2037c2238576806328045fb878d110604ac5018c35214a28244f6802300562dac5628769248a06f465140238f1a220c095895d0045) (ReplayFast.packedGroup 6 0x40028009001600541618079076600dc3de800e802b000c00296d70012002c00c8c691996006c37a80150faa05040a74015800e000487180150f06012c4888bf91471002e6348ccb000e005c0058ac2803b219c0b0401798d2332c00388350002002400296d70cde000c040801b0dea08cc2668ab321c62cec0a08783091a58fc42183271c2e018c06e4009800a31a466580070002000c004801d002e00046df85a300be2b5200ec081000a31a466580070002000c00e400998d2332c00380010006002400f8a03108208cc70f82311585007e0018c3510ea002c0169650801331a46658007000200140018009003b005c00dd6d718d2332c4208dbf1406280450685a7186a2fdc46c90a523ca3894023400998d2332c00380010006002400bc23321c62cec73b8e1e8013000c634887f018212f46658007106a000400296d7108236fc62d859b0b3e413c57d83890a9642dc161835f033e13da002c0032032005c00f80051b3e299a002cc691996000c00d8005003e1f5462d8a01002e5b5c0048709003a295c29b83bb22224c84bfc401f83b20b0c00b86f50036001480c80012dae31a466580070cde000c87181e11676005473b830b019636948c083770b360f3c13882950e8a04b200ec017000a006c00487090dea5b5c6348ccb000e00045628a5521c62cec00a87831cee032c29d91811dc6166c3aa875900390026b6b8c691996000c5688ae113de48541dd83c123023b8c5018a01141a316c2da8c6317ee444446c904f23ca002200bc01b000a4064561901918d2332c0018841140630d4b6b80171d9242946df887508ca1d5450688d914022fdc50489ed0b36316c0038001209e4794712838900a2007401597f905f644442378049046e44c40558a5703b6077a00ecacf159201a405580f300dd005e0018c692dae332c6df8841140630d443a846518c6283446c8a0117ee316c58d8ad115c227bca5c9111209e47942da8009aff20e4400b4005800a31a46658007000600241194005980200046348ccb000e19bc4208a03186a21d43aa80811d920b0c0ec800916720014061808f00d22af200dc00118d2332c02c8006802300440b283472c45002660090190002000c05d827e800b30040668249075e07aa000c04f003e31a4002810d00024064001800900362c32004c00114da5b5c00f8c69000a043400386832032007437e94db02d636fc5018a09140228342d185a7186a318c4f689d316b2236454390a510ea36bc0c082b1001200947e0902d03920c7a00ed6d7003e0074281800114da0014634810d2032000c5688a9523f2168c01782b1143236fc7f4901f12ae016c33386690d8a2314177938f120e0e34048401f957602040008a6d2dae31a4002810d000e1a0c80c86fd29b605ac6df8a03141228342cf85a7186a318c4f689d311b2429443a8b6b11ce002448e801f00463f0416a8025051a40b41e58121299e0552012cddd0555008e40982b1068662bc368401f98d200140868007000229b4b6b808129b6280c6318c3510ea1d5418d8a0d11b21bf46df901902d642940048ec91412274c4f685a710d61a0c00980671526196c7398c490555004e25e80130bf208aa009cc69000601d401f400f90ce31a4001803c800b013c0078005000229b480c8013010600760018001203229b400c887f201631a466586fd29b605ac6df8a03141228342cf85a30b4e30d4631899f13a6236456290a510ea3b245b588e311ce002448e897d03f60d0c4d182d506e23774a678025051a0a2a00ccad113de0132009c001001e31a466590190026006400dcacd0b461c9c6df4019802600045368005001e31a466580072032000c37e94db02d636fc5018a09141a167c2d18c3513a6236456490a510ea0ecc4358037058617e43aa8009114604dc72e955b0146070c36b841f0a62243c0648fb8802700040078c69199640640018ad10b46425c6df400f98d20004665800b000d001663480011996001c80c8003154e2aac59e8a03186a0014005c2c3006e21ac1d99019106a3c8400e88d1173e5dc43e1810b0432003a002d1f915390006027800318d2000408680070d0600145408b1116362abc54c86fd29b60ac45018a09140228340a98dbf1ce6040461a89ed13a62d6446c90a510ea073c3b4800911ce2dac35f89271696069c0e48241226100166348001021a004c30b80030082006c0058019154e2a0c7fd8a9d003e2cf4158808b1d7a018400240198016006c0008c69021a010400386830026185c00c8acd15225ddc1588021a0ca42349f3894b12ae316c02d81631a6e210c0948962803331a4086878d0dfa536c03f8c5f00323eec6df8a0314120e442d985b5186a318c4f689d311ce2dac88b8875124e441c3689131029244a200fcc69021a2a9c5418a9d0dfa0194013401b801613440008c69021a010400986172dae0064548906518b61c9c420401998d2043437e94db00fe317c6df8a0314122804506838f186a274c5fb88d912b6006a005c00118d20434001801918b6425c420400180022b0a004d27b0422040c5b5400198d2332c00482e90006002c0008021003e210410a8132803f002c01080130c2e31a45018a0118b630d4852801f154e2b3456e86450065007e5018c35214a283446c8a0117ee28244e989ed18c6316c3c686fd18be)) (q (ReplayFast.packedGroup 4 0xbc2d18a37230201ac02e400d801602040008009000a31a46658007108236fc5018c3510ea3b243aa800d2032168c56787bd24be05945c38042801b1d542cd800100062b54b2885a310de014a005c009000a5b5c6348ccb000e1a0c00086c115622a14158838f00410026002800118d2332c003866f000620d4005886b00121bd41198183162e2a1435d82b103262e4c2cd8de48013002c000800918d2332c0038835000621045018c3510ea1d5400e927280172b0c0048c691996001c41a8001000a5b5c337800b0dea2a14158838f20ca275c62d819310861adc3aa80348017003400296d718d2332c00088411b7e006c5018a01141a316c2cd81dd186a2fdc46c88751d9247947128755024a014405580fa801331a46658007106a001400084bd0012003c0058ac2801f004c0c58608801731a4665800700020014b6b86830d82000c004800b046607d40068a8505620e3c071904f13ae05bc4a5834b12c6058a006c87f000a5b5c6348ccb000e1a0c00086c10006530454a904f05624234071894b12ae316c0bc81d31a6e00e44218963016604a2005c87f000a5b5c6348ccb0006210400d8c5b2982413a004c4bd18d2332c00388350002000c0ec8055001a31d411982af255a36fc9cf84150b36015c1318106800b5b5c6348ccb000e) (q (ReplayFast.packedGroup 2 0x4062003cad515ca2a6429b92150776128c1588ee3140601846318ddd1b5d000600196d700120034005800f000a31a46658007000221046df8a03186a21d47648755002640642d18acf0f7a096c92f80108027002c561400f80323542006c0092dae31a466580070002000c005800d04662b0c55881712032) (ReplayFast.packedGroup 1 0x4ad40278a6d18d2332c00196d7000a0024006800b001e000438480070022280c043401180f6))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2398580 : (runProg 6 (evenMask 217) (s2398580,get4 s2398580 0) p2398580).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h36 h58 h59 h61 h62 h64 h93 h94 h100 h102 h123 h126
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u29 := (R u93 Z1428 93)
  have u30 := (R u94 Z1481 94)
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
  have good : Claims4 f s2398580 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2903,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z979,Z3858,Z979,Z979⟩,(R u65 Z1682 65),Z2419⟩,⟨⟨Z474,Z3231,Z474,Z474⟩,⟨Z1158,Z4062,Z1158,Z1158⟩,(R u71 Z1993 71),Z2537⟩,⟨⟨(R u6 Z644 6),Z3413,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1365,Z4147,Z1365,Z1365⟩,Z2169,Z2656⟩,⟨⟨(R u65 Z824 65),Z3666,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u94 (R u93 Z1513 93) 94),Z2307,(R (R Z2805 u102 102) u126 126)⟩⟩,⟨⟨⟨(R (R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72) u102 102),(R u121 Z2939 121),(R (R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72) u102 102),(R (R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72) u102 102)⟩,⟨Z1004,Z3880,Z1004,Z1004⟩,Z1760,Z2444⟩,⟨⟨Z516,(R Z3262 u123 123),Z516,Z516⟩,⟨Z1202,Z4093,Z1202,Z1202⟩,(R (R (R Z2060 u72 72) u100 100) u102 102),Z2573⟩,⟨⟨(R u7 Z694 7),Z3477,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1385,Z2207,(R Z2696 u100 100)⟩,⟨⟨Z860,Z3725,Z860,Z860⟩,(R u93 Z1563 93),Z2333,Z2823⟩⟩,⟨⟨⟨(R u1 Z385 1),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1073 6),Z4025,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1866,Z2471⟩,⟨⟨Z558,Z3317,Z558,Z558⟩,⟨(R u121 Z1252 121),(R (R Z4110 u36 36) u100 100),(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u121 Z2098 121),Z2594⟩,⟨⟨Z735,Z3546,Z735,Z735⟩,Z1407,Z2235,Z2738⟩,⟨⟨(R Z897 u66 66),Z3763,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1593,(R (R Z2376 u102 102) u126 126),Z2845⟩⟩,⟨⟨⟨Z440,(R Z3101 u123 123),Z440,Z440⟩,⟨(R u7 Z1120 7),Z4043,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u6 Z1923 6),(R u57 Z2496 57)⟩,⟨⟨(R (R Z601 u5 5) u29 29),Z3359,(R (R Z601 u5 5) u29 29),(R (R Z601 u5 5) u29 29)⟩,⟨(R u94 Z1307 94),Z4128,(R u94 Z1307 94),(R u94 Z1307 94)⟩,(R Z2142 u58 58),Z2626⟩,⟨⟨Z781,Z3613,Z781,Z781⟩,Z1427,(R Z2271 u100 100),(R u62 Z2762 62)⟩,⟨⟨Z933,Z3823,Z933,Z933⟩,Z1630,Z2395,Z2869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2908,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z986,Z3862,Z986,Z986⟩,Z1693,Z2424⟩,⟨⟨Z484,(R (R Z3236 u59 59) u64 64),Z484,Z484⟩,⟨Z1172,Z4067,Z1172,Z1172⟩,(R u71 Z2000 71),Z2548⟩,⟨⟨(R u70 Z664 70),Z3425,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1373 u123 123),Z4152,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2179,Z2665⟩,⟨⟨(R u65 Z832 65),Z3696,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1534,Z2315,Z2809⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u121 Z2943 121),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1034,Z3884,Z1034,Z1034⟩,Z1783,(R Z2458 u64 64)⟩,⟨⟨(R Z524 u67 67),Z3297,(R Z524 u67 67),(R Z524 u67 67)⟩,⟨(R Z1212 u72 72),Z4097,(R Z1212 u72 72),(R Z1212 u72 72)⟩,(R u57 Z2067 57),Z2580⟩,⟨⟨(R u7 Z704 7),Z3496,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1389,(R Z2217 u123 123),Z2700⟩,⟨⟨Z872,Z3739,Z872,Z872⟩,Z1567,Z2340,Z2832⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3089,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u94 (R u70 Z1091 70) 94),Z4029,(R u94 (R u70 Z1091 70) 94),(R u94 (R u70 Z1091 70) 94)⟩,Z1889,Z2475⟩,⟨⟨Z565,Z3321,Z565,Z565⟩,⟨(R u121 (R u93 Z1260 93) 121),Z4115,(R u121 (R u93 Z1260 93) 121),(R u121 (R u93 Z1260 93) 121)⟩,(R u121 Z2106 121),Z2601⟩,⟨⟨Z749,Z3564,Z749,Z749⟩,Z1411,(R Z2245 u36 36),Z2747⟩,⟨⟨Z907,Z3778,Z907,Z907⟩,(R Z1612 u64 64),Z2382,Z2850⟩⟩,⟨⟨⟨Z450,(R u121 Z3143 121),Z450,Z450⟩,⟨(R u7 Z1129 7),Z4048,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u7 Z1962 7),(R u57 Z2503 57)⟩,⟨⟨Z610,Z3376,Z610,Z610⟩,⟨Z1322,Z4133,Z1322,Z1322⟩,Z2155,Z2639⟩,⟨⟨(R Z789 u72 72),Z3619,(R Z789 u72 72),(R Z789 u72 72)⟩,(R u94 (R u93 Z1459 93) 94),Z2276,(R u62 Z2767 62)⟩,⟨⟨Z942,Z3827,Z942,Z942⟩,(R u1 Z1647 1),Z2401,(R Z2885 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R u57 Z2926 57),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,⟨Z992,Z3868,Z992,Z992⟩,(R (R Z1715 u2 2) u36 36),Z2432⟩,⟨⟨(R Z496 u3 3),Z3245,(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R Z1186 u8 8),Z4071,(R Z1186 u8 8),(R Z1186 u8 8)⟩,Z2005,Z2560⟩,⟨⟨(R u94 (R u70 Z673 70) 94),Z3437,(R u94 (R u70 Z673 70) 94),(R u94 (R u70 Z673 70) 94)⟩,⟨Z1377,Z4157,Z1377,Z1377⟩,(R Z2194 u59 59),Z2678⟩,⟨⟨Z840,Z3710,Z840,Z840⟩,Z1543,Z2324,Z2813⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u121 Z2975 121),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u93 Z1041 93),Z4016,(R u93 Z1041 93),(R u93 Z1041 93)⟩,(R (R Z1794 u67 67) u100 100),Z2462⟩,⟨⟨Z528,Z3307,Z528,Z528⟩,⟨(R u57 Z1220 57),(R (R Z4102 u36 36) u100 100),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u57 Z2076 57),Z2584⟩,⟨⟨(R u71 Z720 71),Z3505,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1393,(R Z2222 u123 123),(R Z2722 u61 61)⟩,⟨⟨Z880,Z3750,Z880,Z880⟩,(R u93 Z1572 93),(R u62 Z2345 62),Z2836⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3093,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1099 70),Z4035,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R (R Z1900 u69 69) u102 102),Z2483⟩,⟨⟨Z575,Z3331,Z575,Z575⟩,⟨Z1272,Z4119,Z1272,Z1272⟩,Z2117,(R Z2615 u59 59)⟩,⟨⟨Z758,Z3570,Z758,Z758⟩,Z1417,Z2255,Z2751⟩,⟨⟨(R Z919 u3 3),Z3787,(R Z919 u3 3),(R Z919 u3 3)⟩,(R u94 Z1617 94),Z2386,Z2856⟩⟩,⟨⟨⟨Z459,(R u121 (R u93 Z3150 93) 121),Z459,Z459⟩,⟨(R u71 Z1144 71),Z4053,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u7 Z1971 7),(R u121 Z2519 121)⟩,⟨⟨Z619,Z3384,Z619,Z619⟩,⟨(R Z1345 u59 59),Z4137,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z2161,(R Z2645 u123 123)⟩,⟨⟨(R u1 Z798 1),Z3635,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u93 Z1466 93),(R Z2297 u61 61),Z2776⟩,⟨⟨(R Z949 u67 67),Z3831,(R Z949 u67 67),(R Z949 u67 67)⟩,(R u1 Z1656 1),Z2410,Z2889⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),(R u121 Z2931 121),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1000,Z3876,Z1000,Z1000⟩,(R (R (R Z1742 u66 66) u100 100) u102 102),Z2436⟩,⟨⟨Z507,Z3257,Z507,Z507⟩,⟨Z1194,Z4076,Z1194,Z1194⟩,(R (R Z2033 u8 8) u36 36),(R Z2566 u58 58)⟩,⟨⟨(R u94 (R u70 Z679 70) 94),Z3446,(R u94 (R u70 Z679 70) 94),(R u94 (R u70 Z679 70) 94)⟩,⟨Z1381,Z4162,Z1381,Z1381⟩,Z2198,Z2686⟩,⟨⟨Z850,Z3718,Z850,Z850⟩,(R Z1555 u29 29),Z2328,Z2818⟩⟩,⟨⟨⟨(R u1 Z376 1),(R u121 Z2982 121),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1053 u69 69),Z4021,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1798 u67 67),Z2467⟩,⟨⟨Z553,(R Z3312 u126 126),Z553,Z553⟩,⟨(R u57 Z1232 57),(R (R Z4106 u36 36) u100 100),(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u57 Z2083 57),Z2590⟩,⟨⟨(R u71 Z727 71),Z3517,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1403,Z2227,Z2729⟩,⟨⟨Z889,Z3758,Z889,Z889⟩,Z1578,Z2356,Z2840⟩⟩,⟨⟨⟨Z424,Z3097,Z424,Z424⟩,⟨Z1110,Z4039,Z1110,Z1110⟩,(R u6 Z1912 6),Z2487⟩,⟨⟨Z579,Z3339,Z579,Z579⟩,⟨(R Z1293 u58 58),Z4124,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z2135,(R Z2620 u59 59)⟩,⟨⟨Z772,Z3577,Z772,Z772⟩,Z1421,Z2262,(R u62 Z2755 62)⟩,⟨⟨Z926,Z3806,Z926,Z926⟩,Z1623,Z2390,Z2862⟩⟩,⟨⟨⟨(R Z468 u66 66),(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64),(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u71 Z1152 71),Z4057,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u7 Z1977 7),(R u121 Z2528 121)⟩,⟨⟨Z633,Z3390,Z633,Z633⟩,⟨Z1351,Z4142,Z1351,Z1351⟩,Z2165,Z2649⟩,⟨⟨(R u1 Z806 1),Z3645,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u94 (R u93 Z1508 93) 94),Z2303,Z2792⟩,⟨⟨Z973,Z3839,Z973,Z973⟩,(R u65 Z1675 65),Z2414,Z2896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2904,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z981,Z3859,Z981,Z981⟩,(R u65 Z1684 65),Z2420⟩,⟨⟨Z478,(R (R (R Z3232 u59 59) u61 61) u64 64),Z478,Z478⟩,⟨Z1163,Z4064,Z1163,Z1163⟩,(R u71 Z1994 71),Z2541⟩,⟨⟨(R u6 Z648 6),Z3415,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1370 u123 123),Z4148,(R Z1370 u123 123),(R Z1370 u123 123)⟩,Z2170,Z2658⟩,⟨⟨(R u65 Z826 65),Z3670,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u94 Z1518 94),Z2309,Z2806⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u121 Z2940 121),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R (R Z1025 u5 5) u29 29),Z3881,(R (R Z1025 u5 5) u29 29),(R (R Z1025 u5 5) u29 29)⟩,Z1763,Z2448⟩,⟨⟨Z519,(R Z3263 u123 123),Z519,Z519⟩,⟨Z1204,Z4094,Z1204,Z1204⟩,(R (R Z2061 u72 72) u102 102),Z2577⟩,⟨⟨(R u7 Z695 7),Z3488,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1386,Z2209,(R Z2697 u100 100)⟩,⟨⟨Z863,Z3733,Z863,Z863⟩,(R u93 Z1564 93),(R u62 Z2335 62),Z2824⟩⟩,⟨⟨⟨Z391,(R (R (R Z3075 u58 58) u59 59) u64 64),Z391,Z391⟩,⟨(R u6 Z1076 6),Z4026,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1869,Z2472⟩,⟨⟨Z559,Z3318,Z559,Z559⟩,⟨(R u121 (R u93 Z1255 93) 121),(R (R Z4112 u36 36) u100 100),(R u121 (R u93 Z1255 93) 121),(R u121 (R u93 Z1255 93) 121)⟩,(R u121 Z2100 121),Z2595⟩,⟨⟨Z739,Z3547,Z739,Z739⟩,Z1408,Z2236,Z2739⟩,⟨⟨Z898,Z3764,Z898,Z898⟩,(R (R Z1609 u30 30) u64 64),(R (R Z2379 u102 102) u126 126),Z2846⟩⟩,⟨⟨⟨(R Z442 u2 2),(R Z3102 u123 123),(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u7 Z1122 7),Z4044,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u6 Z1924 6),(R u57 Z2497 57)⟩,⟨⟨(R (R Z604 u5 5) u29 29),Z3372,(R (R Z604 u5 5) u29 29),(R (R Z604 u5 5) u29 29)⟩,⟨(R u94 Z1308 94),Z4129,(R u94 Z1308 94),(R u94 Z1308 94)⟩,(R Z2143 u58 58),Z2627⟩,⟨⟨Z784,Z3614,Z784,Z784⟩,(R u94 (R u93 Z1455 93) 94),(R Z2273 u100 100),(R u62 Z2764 62)⟩,⟨⟨Z935,Z3824,Z935,Z935⟩,Z1638,Z2396,(R Z2880 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2909,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z987,Z3863,Z987,Z987⟩,Z1698,Z2425⟩,⟨⟨Z490,Z3239,Z490,Z490⟩,⟨Z1178,Z4068,Z1178,Z1178⟩,(R u71 Z2002 71),Z2551⟩,⟨⟨(R u94 (R u70 Z667 70) 94),Z3427,(R u94 (R u70 Z667 70) 94),(R u94 (R u70 Z667 70) 94)⟩,⟨(R Z1374 u123 123),Z4153,(R Z1374 u123 123),(R Z1374 u123 123)⟩,Z2185,Z2674⟩,⟨⟨(R u65 Z834 65),Z3701,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1539,Z2317,Z2810⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u121 Z2944 121),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u93 Z1035 93),Z3885,(R u93 Z1035 93),(R u93 Z1035 93)⟩,Z1784,(R Z2459 u64 64)⟩,⟨⟨(R Z525 u67 67),Z3298,(R Z525 u67 67),(R Z525 u67 67)⟩,⟨(R Z1213 u72 72),Z4098,(R Z1213 u72 72),(R Z1213 u72 72)⟩,(R u57 Z2070 57),Z2581⟩,⟨⟨(R u7 Z706 7),Z3498,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1390,(R Z2219 u123 123),Z2706⟩,⟨⟨Z873,Z3742,Z873,Z873⟩,Z1569,(R u62 Z2341 62),Z2833⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3090,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1093 70),Z4031,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1890,Z2477⟩,⟨⟨Z568,Z3323,Z568,Z568⟩,⟨(R u121 (R u93 Z1261 93) 121),Z4116,(R u121 (R u93 Z1261 93) 121),(R u121 (R u93 Z1261 93) 121)⟩,(R u121 Z2107 121),Z2604⟩,⟨⟨Z751,Z3566,Z751,Z751⟩,Z1414,Z2250,Z2748⟩,⟨⟨Z911,Z3780,Z911,Z911⟩,(R (R Z1613 u30 30) u64 64),Z2383,Z2853⟩⟩,⟨⟨⟨Z451,(R u121 (R u93 Z3144 93) 121),Z451,Z451⟩,⟨(R u7 Z1130 7),Z4050,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u7 Z1965 7),(R u57 Z2505 57)⟩,⟨⟨(R u93 Z612 93),Z3378,(R u93 Z612 93),(R u93 Z612 93)⟩,⟨Z1334,Z4134,Z1334,Z1334⟩,Z2156,(R Z2641 u123 123)⟩,⟨⟨(R Z791 u72 72),Z3620,(R Z791 u72 72),(R Z791 u72 72)⟩,(R u94 (R u93 Z1460 93) 94),Z2277,(R u62 Z2768 62)⟩,⟨⟨(R Z945 u67 67),Z3828,(R Z945 u67 67),(R Z945 u67 67)⟩,(R u1 Z1649 1),Z2404,Z2886⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R u57 Z2927 57),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,⟨Z996,Z3873,Z996,Z996⟩,(R (R Z1716 u2 2) u36 36),Z2433⟩,⟨⟨Z503,Z3246,Z503,Z503⟩,⟨(R Z1187 u8 8),Z4072,(R Z1187 u8 8),(R Z1187 u8 8)⟩,Z2011,(R Z2562 u58 58)⟩,⟨⟨(R u70 Z674 70),Z3439,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1378,Z4158,Z1378,Z1378⟩,(R Z2195 u59 59),Z2680⟩,⟨⟨Z845,Z3713,Z845,Z845⟩,Z1544,Z2325,Z2814⟩⟩,⟨⟨⟨Z368,(R u121 Z2976 121),Z368,Z368⟩,⟨Z1043,Z4017,Z1043,Z1043⟩,(R (R Z1795 u67 67) u100 100),Z2463⟩,⟨⟨Z531,Z3308,Z531,Z531⟩,⟨(R u57 Z1225 57),(R (R Z4103 u36 36) u100 100),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u57 Z2078 57),Z2587⟩,⟨⟨(R u71 Z721 71),Z3509,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1394,Z2223,(R Z2724 u61 61)⟩,⟨⟨Z882,Z3752,Z882,Z882⟩,(R u93 Z1573 93),(R u62 Z2346 62),Z2837⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3094,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u94 (R u70 Z1100 70) 94),(R (R Z4036 u36 36) u100 100),(R u94 (R u70 Z1100 70) 94),(R u94 (R u70 Z1100 70) 94)⟩,(R (R Z1901 u69 69) u102 102),Z2484⟩,⟨⟨Z576,Z3333,Z576,Z576⟩,⟨Z1277,Z4120,Z1277,Z1277⟩,Z2121,(R Z2616 u59 59)⟩,⟨⟨(R Z760 u8 8),Z3572,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1418,Z2256,Z2752⟩,⟨⟨(R Z921 u3 3),Z3789,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1619,Z2387,Z2857⟩⟩,⟨⟨⟨Z460,(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),Z460,Z460⟩,⟨(R u71 Z1146 71),Z4054,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u7 Z1973 7),(R u121 Z2522 121)⟩,⟨⟨(R u93 Z622 93),Z3385,(R u93 Z622 93),(R u93 Z622 93)⟩,⟨(R Z1346 u59 59),Z4139,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z2162,(R Z2646 u123 123)⟩,⟨⟨(R u1 Z800 1),Z3641,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u93 Z1468 93),(R Z2299 u61 61),Z2780⟩,⟨⟨(R Z950 u67 67),Z3833,(R Z950 u67 67),(R Z950 u67 67)⟩,(R u1 Z1659 1),Z2411,Z2890⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),(R u121 Z2932 121),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1001,Z3877,Z1001,Z1001⟩,(R (R Z1744 u66 66) u102 102),Z2437⟩,⟨⟨Z510,(R Z3258 u123 123),Z510,Z510⟩,⟨Z1196,(R (R Z4090 u36 36) u100 100),Z1196,Z1196⟩,(R (R Z2034 u8 8) u36 36),(R Z2567 u58 58)⟩,⟨⟨Z686,Z3469,Z686,Z686⟩,⟨Z1382,Z4164,Z1382,Z1382⟩,Z2200,Z2688⟩,⟨⟨Z854,Z3719,Z854,Z854⟩,(R Z1560 u29 29),Z2329,Z2819⟩⟩,⟨⟨⟨(R u1 Z377 1),(R Z2998 u126 126),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1057,Z4022,Z1057,Z1057⟩,Z1852,Z2468⟩,⟨⟨Z554,(R Z3313 u126 126),Z554,Z554⟩,⟨(R u121 Z1246 121),(R (R Z4107 u36 36) u100 100),(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z2086,Z2591⟩,⟨⟨(R u71 Z729 71),Z3519,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1404,Z2229,Z2730⟩,⟨⟨(R Z892 u66 66),Z3759,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1579,Z2359,Z2841⟩⟩,⟨⟨⟨Z431,Z3098,Z431,Z431⟩,⟨(R u7 Z1113 7),Z4040,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u6 Z1918 6),Z2488⟩,⟨⟨Z580,Z3341,Z580,Z580⟩,⟨(R (R Z1294 u30 30) u58 58),Z4125,(R (R Z1294 u30 30) u58 58),(R (R Z1294 u30 30) u58 58)⟩,(R Z2138 u58 58),Z2621⟩,⟨⟨Z775,Z3578,Z775,Z775⟩,Z1422,Z2265,(R u62 Z2758 62)⟩,⟨⟨Z928,Z3811,Z928,Z928⟩,(R u94 Z1624 94),Z2392,Z2863⟩⟩,⟨⟨⟨(R Z469 u66 66),(R u62 (R (R (R Z3183 u30 30) u58 58) u61 61) 62),(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u71 Z1153 71),Z4058,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u7 Z1978 7),(R u121 Z2529 121)⟩,⟨⟨(R u6 Z635 6),Z3405,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1353,Z4143,Z1353,Z1353⟩,Z2166,Z2651⟩,⟨⟨(R u1 Z808 1),Z3651,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u94 (R u93 Z1509 93) 94),Z2304,(R (R Z2800 u102 102) u126 126)⟩,⟨⟨Z976,Z3840,Z976,Z976⟩,(R u65 Z1676 65),Z2415,Z2897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2906,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z982,Z3860,Z982,Z982⟩,(R u65 Z1685 65),Z2421⟩,⟨⟨Z480,(R (R (R Z3233 u59 59) u61 61) u64 64),Z480,Z480⟩,⟨Z1168,(R (R Z4065 u36 36) u100 100),Z1168,Z1168⟩,(R u71 Z1997 71),Z2542⟩,⟨⟨(R u6 Z651 6),Z3417,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1371 u123 123),Z4149,(R Z1371 u123 123),(R Z1371 u123 123)⟩,Z2175,Z2660⟩,⟨⟨(R u65 Z828 65),Z3689,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u94 Z1519 94),Z2311,Z2807⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u121 Z2941 121),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R (R Z1028 u5 5) u29 29),Z3882,(R (R Z1028 u5 5) u29 29),(R (R Z1028 u5 5) u29 29)⟩,(R (R Z1768 u3 3) u36 36),Z2453⟩,⟨⟨(R Z521 u67 67),Z3295,(R Z521 u67 67),(R Z521 u67 67)⟩,⟨Z1207,Z4095,Z1207,Z1207⟩,(R (R (R Z2063 u72 72) u100 100) u102 102),Z2578⟩,⟨⟨(R u7 Z700 7),Z3489,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1387,Z2211,(R Z2698 u100 100)⟩,⟨⟨(R Z866 u2 2),Z3735,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1565,(R u62 Z2337 62),Z2829⟩⟩,⟨⟨⟨(R u65 Z396 65),(R (R Z3076 u58 58) u59 59),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1086 70),Z4027,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1874 u5 5),Z2473⟩,⟨⟨Z562,Z3319,Z562,Z562⟩,⟨(R u121 Z1257 121),Z4113,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u121 Z2102 121),Z2598⟩,⟨⟨Z745,Z3550,Z745,Z745⟩,Z1409,Z2239,Z2742⟩,⟨⟨Z902,Z3775,Z902,Z902⟩,(R (R Z1610 u30 30) u64 64),(R (R Z2380 u102 102) u126 126),Z2847⟩⟩,⟨⟨⟨(R Z443 u2 2),(R Z3103 u123 123),(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u7 Z1124 7),Z4045,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u6 Z1925 6),(R u57 Z2499 57)⟩,⟨⟨Z607,Z3373,Z607,Z607⟩,⟨Z1309,Z4131,Z1309,Z1309⟩,Z2145,Z2630⟩,⟨⟨(R Z786 u72 72),Z3615,(R Z786 u72 72),(R Z786 u72 72)⟩,(R u94 (R u93 Z1456 93) 94),(R Z2274 u100 100),Z2765⟩,⟨⟨Z937,Z3825,Z937,Z937⟩,Z1640,Z2398,(R Z2881 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2910,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z988,Z3864,Z988,Z988⟩,Z1701,Z2427⟩,⟨⟨Z493,Z3240,Z493,Z493⟩,⟨Z1181,Z4069,Z1181,Z1181⟩,(R u71 Z2003 71),Z2554⟩,⟨⟨(R u70 Z668 70),Z3433,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1375,Z4154,Z1375,Z1375⟩,(R Z2191 u59 59),Z2675⟩,⟨⟨(R u65 Z835 65),Z3707,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1540,Z2320,Z2811⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R u121 Z2945 121) u123 123),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1037,Z3886,Z1037,Z1037⟩,Z1786,(R Z2460 u64 64)⟩,⟨⟨(R Z526 u67 67),Z3299,(R Z526 u67 67),(R Z526 u67 67)⟩,⟨(R Z1215 u72 72),Z4099,(R Z1215 u72 72),(R Z1215 u72 72)⟩,(R u57 Z2072 57),Z2582⟩,⟨⟨(R u71 Z714 71),Z3500,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1391,(R Z2220 u123 123),Z2712⟩,⟨⟨Z875,Z3743,Z875,Z875⟩,Z1570,Z2342,Z2834⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3091,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1095 70),Z4032,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1892,Z2480⟩,⟨⟨Z569,Z3327,Z569,Z569⟩,⟨Z1269,Z4117,Z1269,Z1269⟩,(R u121 Z2109 121),Z2606⟩,⟨⟨Z752,Z3568,Z752,Z752⟩,Z1415,Z2252,Z2749⟩,⟨⟨Z913,Z3784,Z913,Z913⟩,(R u94 Z1614 94),Z2384,Z2854⟩⟩,⟨⟨⟨Z454,(R u121 Z3148 121),Z454,Z454⟩,⟨(R u71 Z1139 71),(R (R Z4051 u36 36) u100 100),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u7 Z1967 7),(R u57 Z2506 57)⟩,⟨⟨(R u93 Z616 93),Z3380,(R u93 Z616 93),(R u93 Z616 93)⟩,⟨Z1336,Z4135,Z1336,Z1336⟩,Z2157,(R Z2642 u123 123)⟩,⟨⟨Z792,Z3632,Z792,Z792⟩,(R u94 (R u93 Z1462 93) 94),Z2278,(R u62 Z2770 62)⟩,⟨⟨(R Z947 u67 67),Z3829,(R Z947 u67 67),(R Z947 u67 67)⟩,(R u1 Z1650 1),Z2406,Z2887⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R u57 Z2928 57),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,⟨Z998,Z3874,Z998,Z998⟩,Z1727,Z2434⟩,⟨⟨Z504,Z3247,Z504,Z504⟩,⟨Z1190,Z4073,Z1190,Z1190⟩,Z2019,(R Z2563 u58 58)⟩,⟨⟨(R u94 (R u70 Z676 70) 94),Z3441,(R u94 (R u70 Z676 70) 94),(R u94 (R u70 Z676 70) 94)⟩,⟨Z1379,Z4159,Z1379,Z1379⟩,(R Z2196 u59 59),Z2682⟩,⟨⟨Z847,Z3715,Z847,Z847⟩,Z1552,Z2326,Z2815⟩⟩,⟨⟨⟨(R u1 Z370 1),(R u121 Z2980 121),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u93 Z1045 93),Z4019,(R u93 Z1045 93),(R u93 Z1045 93)⟩,(R (R Z1796 u67 67) u100 100),Z2464⟩,⟨⟨Z540,Z3309,Z540,Z540⟩,⟨(R u57 Z1226 57),(R (R Z4104 u36 36) u100 100),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u57 Z2080 57),Z2588⟩,⟨⟨(R u71 Z723 71),Z3510,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1395,Z2224,(R Z2725 u61 61)⟩,⟨⟨Z884,Z3756,Z884,Z884⟩,(R u93 Z1575 93),(R u62 Z2348 62),Z2838⟩⟩,⟨⟨⟨Z417,Z3095,Z417,Z417⟩,⟨(R u70 Z1102 70),Z4037,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R (R Z1902 u69 69) u102 102),Z2485⟩,⟨⟨Z577,Z3335,Z577,Z577⟩,⟨(R (R Z1291 u30 30) u58 58),Z4122,(R (R Z1291 u30 30) u58 58),(R (R Z1291 u30 30) u58 58)⟩,Z2124,(R Z2618 u59 59)⟩,⟨⟨(R Z761 u8 8),Z3574,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1419,Z2259,Z2753⟩,⟨⟨(R Z924 u3 3),Z3801,(R Z924 u3 3),(R Z924 u3 3)⟩,Z1620,Z2388,Z2858⟩⟩,⟨⟨⟨Z463,(R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64),Z463,Z463⟩,⟨(R u71 Z1148 71),Z4055,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u7 Z1974 7),(R u121 Z2523 121)⟩,⟨⟨(R u93 Z625 93),Z3386,(R u93 Z625 93),(R u93 Z625 93)⟩,⟨(R Z1347 u59 59),Z4140,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2163,Z2647⟩,⟨⟨(R u1 Z802 1),Z3642,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u93 Z1471 93),(R Z2300 u61 61),Z2783⟩,⟨⟨Z951,Z3835,Z951,Z951⟩,(R u65 Z1670 65),Z2412,Z2891⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u121 Z2933 121),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1002,Z3878,Z1002,Z1002⟩,(R (R (R Z1745 u66 66) u100 100) u102 102),Z2439⟩,⟨⟨Z512,(R Z3259 u123 123),Z512,Z512⟩,⟨Z1198,Z4091,Z1198,Z1198⟩,Z2045,Z2568⟩,⟨⟨(R u7 Z688 7),Z3470,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1383,Z4166,Z1383,Z1383⟩,Z2201,Z2691⟩,⟨⟨Z856,Z3721,Z856,Z856⟩,(R u93 Z1561 93),Z2330,Z2820⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3052,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1060 6),Z4023,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1860,Z2469⟩,⟨⟨Z556,(R Z3314 u126 126),Z556,Z556⟩,⟨(R u121 (R u93 Z1249 93) 121),(R (R Z4108 u36 36) u100 100),(R u121 (R u93 Z1249 93) 121),(R u121 (R u93 Z1249 93) 121)⟩,(R u121 Z2093 121),Z2592⟩,⟨⟨(R u71 Z730 71),Z3524,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1405,Z2230,Z2733⟩,⟨⟨(R Z894 u66 66),Z3760,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1585,Z2362,Z2843⟩⟩,⟨⟨⟨Z433,(R Z3099 u123 123),Z433,Z433⟩,⟨(R u7 Z1116 7),Z4041,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u6 Z1920 6),(R u57 Z2490 57)⟩,⟨⟨Z587,Z3351,Z587,Z587⟩,⟨(R (R Z1295 u30 30) u58 58),Z4126,(R (R Z1295 u30 30) u58 58),(R (R Z1295 u30 30) u58 58)⟩,(R Z2140 u58 58),Z2623⟩,⟨⟨Z777,Z3608,Z777,Z777⟩,Z1423,Z2268,Z2759⟩,⟨⟨Z929,Z3817,Z929,Z929⟩,(R u94 Z1625 94),Z2393,Z2865⟩⟩,⟨⟨⟨(R Z472 u66 66),(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64),(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u71 Z1155 71),Z4059,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u71 Z1988 71),(R u121 Z2531 121)⟩,⟨⟨(R u6 Z638 6),Z3410,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1354,Z4144,Z1354,Z1354⟩,Z2167,Z2652⟩,⟨⟨Z814,Z3661,Z814,Z814⟩,(R u94 (R u93 Z1510 93) 94),Z2305,(R (R Z2803 u102 102) u126 126)⟩,⟨⟨Z977,Z3841,Z977,Z977⟩,(R u65 Z1679 65),Z2416,Z2899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z2907,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z985,Z3861,Z985,Z985⟩,Z1687,Z2422⟩,⟨⟨Z481,(R (R (R Z3234 u59 59) u61 61) u64 64),Z481,Z481⟩,⟨Z1170,Z4066,Z1170,Z1170⟩,(R u71 Z1999 71),Z2545⟩,⟨⟨(R u70 Z661 70),Z3424,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1372 u123 123),Z4150,(R Z1372 u123 123),(R Z1372 u123 123)⟩,Z2177,Z2662⟩,⟨⟨(R u65 Z830 65),Z3690,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R u94 Z1533 94) u126 126),Z2313,Z2808⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u121 Z2942 121),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u93 Z1032 93),Z3883,(R u93 Z1032 93),(R u93 Z1032 93)⟩,(R (R Z1769 u3 3) u36 36),(R Z2456 u64 64)⟩,⟨⟨(R Z522 u67 67),Z3296,(R Z522 u67 67),(R Z522 u67 67)⟩,⟨(R Z1210 u72 72),Z4096,(R Z1210 u72 72),(R Z1210 u72 72)⟩,Z2064,Z2579⟩,⟨⟨(R u7 Z703 7),Z3491,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1388,Z2214,(R Z2699 u100 100)⟩,⟨⟨(R Z868 u2 2),Z3737,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1566,(R u62 Z2339 62),Z2830⟩⟩,⟨⟨⟨(R u65 Z399 65),(R (R Z3078 u58 58) u64 64),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1089 70),Z4028,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1875 u5 5),Z2474⟩,⟨⟨Z563,Z3320,Z563,Z563⟩,⟨(R u121 Z1258 121),Z4114,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u121 Z2104 121),Z2600⟩,⟨⟨Z746,Z3563,Z746,Z746⟩,Z1410,Z2242,Z2745⟩,⟨⟨Z905,Z3776,Z905,Z905⟩,(R (R Z1611 u30 30) u64 64),(R (R Z2381 u102 102) u126 126),Z2849⟩⟩,⟨⟨⟨Z448,(R u121 Z3142 121),Z448,Z448⟩,⟨(R u7 Z1127 7),Z4047,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1958,(R u57 Z2502 57)⟩,⟨⟨(R u93 Z609 93),Z3375,(R u93 Z609 93),(R u93 Z609 93)⟩,⟨Z1319,Z4132,Z1319,Z1319⟩,Z2154,Z2633⟩,⟨⟨(R Z787 u72 72),Z3616,(R Z787 u72 72),(R Z787 u72 72)⟩,(R u94 (R u93 Z1457 93) 94),(R Z2275 u100 100),Z2766⟩,⟨⟨Z939,Z3826,Z939,Z939⟩,(R u1 Z1644 1),Z2399,(R Z2884 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z2911,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,⟨Z990,Z3866,Z990,Z990⟩,Z1710,Z2430⟩,⟨⟨(R Z495 u3 3),Z3241,(R Z495 u3 3),(R Z495 u3 3)⟩,⟨(R Z1184 u8 8),Z4070,(R Z1184 u8 8),(R Z1184 u8 8)⟩,(R u71 Z2004 71),Z2557⟩,⟨⟨(R u70 Z670 70),Z3434,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1376,Z4155,Z1376,Z1376⟩,(R Z2193 u59 59),Z2677⟩,⟨⟨(R u65 Z837 65),Z3708,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1541,Z2323,Z2812⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u121 Z2974 121),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u93 Z1039 93),Z4015,(R u93 Z1039 93),(R u93 Z1039 93)⟩,Z1789,(R Z2461 u64 64)⟩,⟨⟨Z527,Z3300,Z527,Z527⟩,⟨Z1216,Z4101,Z1216,Z1216⟩,(R u57 Z2074 57),Z2583⟩,⟨⟨(R u71 Z717 71),Z3501,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1392,(R Z2221 u123 123),(R Z2721 u61 61)⟩,⟨⟨Z878,Z3746,Z878,Z878⟩,(R u93 Z1571 93),(R u62 Z2343 62),Z2835⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3092,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u94 (R u70 Z1097 70) 94),Z4033,(R u94 (R u70 Z1097 70) 94),(R u94 (R u70 Z1097 70) 94)⟩,Z1895,Z2482⟩,⟨⟨Z574,Z3328,Z574,Z574⟩,⟨Z1271,Z4118,Z1271,Z1271⟩,Z2112,Z2607⟩,⟨⟨Z755,Z3569,Z755,Z755⟩,Z1416,Z2253,Z2750⟩,⟨⟨Z916,Z3786,Z916,Z916⟩,(R u94 Z1615 94),Z2385,Z2855⟩⟩,⟨⟨⟨Z457,(R u121 (R u93 Z3149 93) 121),Z457,Z457⟩,⟨(R u71 Z1142 71),Z4052,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u7 Z1968 7),(R u121 Z2516 121)⟩,⟨⟨(R u93 Z618 93),Z3382,(R u93 Z618 93),(R u93 Z618 93)⟩,⟨(R Z1344 u59 59),Z4136,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z2160,(R Z2644 u123 123)⟩,⟨⟨(R u1 Z795 1),Z3633,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u93 Z1465 93),Z2287,(R u62 Z2771 62)⟩,⟨⟨(R Z948 u67 67),Z3830,(R Z948 u67 67),(R Z948 u67 67)⟩,(R u1 Z1653 1),Z2409,Z2888⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z999,Z3875,Z999,Z999⟩,(R (R (R Z1741 u66 66) u100 100) u102 102),Z2435⟩,⟨⟨Z506,Z3253,Z506,Z506⟩,⟨Z1193,Z4074,Z1193,Z1193⟩,Z2025,(R Z2565 u58 58)⟩,⟨⟨(R u70 Z677 70),Z3443,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1380,Z4161,Z1380,Z1380⟩,Z2197,Z2684⟩,⟨⟨Z849,Z3716,Z849,Z849⟩,Z1553,Z2327,Z2817⟩⟩,⟨⟨⟨(R u1 Z373 1),(R u121 Z2981 121),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u93 Z1048 93),(R (R Z4020 u36 36) u100 100),(R u93 Z1048 93),(R u93 Z1048 93)⟩,(R (R Z1797 u67 67) u100 100),Z2466⟩,⟨⟨Z550,Z3310,Z550,Z550⟩,⟨(R u57 Z1231 57),(R (R Z4105 u36 36) u100 100),(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u57 Z2081 57),Z2589⟩,⟨⟨(R u71 Z726 71),Z3512,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1402,Z2226,(R Z2726 u61 61)⟩,⟨⟨Z886,Z3757,Z886,Z886⟩,(R u93 Z1576 93),Z2351,Z2839⟩⟩,⟨⟨⟨Z421,Z3096,Z421,Z421⟩,⟨(R u94 (R u70 Z1103 70) 94),Z4038,(R u94 (R u70 Z1103 70) 94),(R u94 (R u70 Z1103 70) 94)⟩,(R u6 Z1909 6),Z2486⟩,⟨⟨Z578,Z3337,Z578,Z578⟩,⟨(R (R Z1292 u30 30) u58 58),Z4123,(R (R Z1292 u30 30) u58 58),(R (R Z1292 u30 30) u58 58)⟩,Z2126,(R Z2619 u59 59)⟩,⟨⟨Z769,Z3575,Z769,Z769⟩,Z1420,Z2261,Z2754⟩,⟨⟨Z925,Z3803,Z925,Z925⟩,Z1621,Z2389,Z2859⟩⟩,⟨⟨⟨Z466,(R (R u62 (R (R (R Z3181 u30 30) u58 58) u61 61) 62) u64 64),Z466,Z466⟩,⟨(R u71 Z1150 71),Z4056,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u7 Z1976 7),(R u121 Z2525 121)⟩,⟨⟨(R Z628 u69 69),Z3388,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1348 u59 59),Z4141,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z2164,Z2648⟩,⟨⟨(R u1 Z804 1),Z3644,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u93 Z1480 93),(R Z2302 u61 61),Z2786⟩,⟨⟨Z952,Z3837,Z952,Z952⟩,(R u65 Z1673 65),Z2413,Z2893⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),(R u121 Z2934 121),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1003,Z3879,Z1003,Z1003⟩,Z1746,Z2442⟩,⟨⟨Z513,(R Z3260 u123 123),Z513,Z513⟩,⟨Z1200,Z4092,Z1200,Z1200⟩,(R (R (R Z2059 u72 72) u100 100) u102 102),Z2570⟩,⟨⟨(R u7 Z691 7),Z3472,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1384,Z2203,(R Z2694 u100 100)⟩,⟨⟨Z858,Z3722,Z858,Z858⟩,(R u93 Z1562 93),(R u62 Z2332 62),Z2821⟩⟩,⟨⟨⟨(R u1 Z383 1),(R (R (R Z3073 u58 58) u59 59) u64 64),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1069 6),Z4024,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1863,Z2470⟩,⟨⟨Z557,(R Z3316 u126 126),Z557,Z557⟩,⟨(R u121 Z1251 121),(R (R Z4109 u36 36) u100 100),(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u121 Z2096 121),Z2593⟩,⟨⟨(R u71 Z732 71),Z3545,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1406,Z2233,Z2736⟩,⟨⟨(R Z896 u66 66),Z3762,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1587,Z2368,Z2844⟩⟩,⟨⟨⟨Z437,(R Z3100 u123 123),Z437,Z437⟩,⟨(R u7 Z1118 7),Z4042,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u6 Z1921 6),(R u57 Z2493 57)⟩,⟨⟨Z593,Z3352,Z593,Z593⟩,⟨(R u94 Z1306 94),Z4127,(R u94 Z1306 94),(R u94 Z1306 94)⟩,(R Z2141 u58 58),Z2624⟩,⟨⟨Z778,Z3610,Z778,Z778⟩,Z1424,(R Z2270 u100 100),(R u62 Z2761 62)⟩,⟨⟨Z931,Z3818,Z931,Z931⟩,(R u94 Z1626 94),Z2394,Z2866⟩⟩,⟨⟨⟨(R Z473 u66 66),Z3211,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u71 Z1156 71),Z4060,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u71 Z1991 71),(R u121 Z2532 121)⟩,⟨⟨(R u6 Z642 6),Z3412,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1356,Z4146,Z1356,Z1356⟩,Z2168,Z2654⟩,⟨⟨(R u65 Z821 65),Z3663,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u94 (R u93 Z1512 93) 94),Z2306,(R (R Z2804 u102 102) u126 126)⟩,⟨⟨Z978,Z3854,Z978,Z978⟩,(R u65 Z1681 65),Z2418,Z2902⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398580 ok2398580)
