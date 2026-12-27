import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2458783 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3408153) (lf 286739) (lf 286739)) (node (lf 129205167038635) (lf 138553901154406) (lf 129205167038635) (lf 129205167038635)) (lf 129207314800843) (lf 61029808365639)) (node (node (lf 47830433718291) (lf 3375445) (lf 47830433718291) (lf 47830433718291)) (lf 11363464596172608782372) (lf 1745091) (lf 129758144315562)) (node (node (lf 14832345243) (lf 3187075) (lf 14832345243) (lf 14832345243)) (lf 33539064504349) (lf 14832853147) (lf 15906709713)) (node (node (lf 10773348923201055662114) (lf 125356808634426) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 954875284611965122) (lf 123710025195679) (lf 14093889002892771967038))) (node (node (node (lf 147339658756124) (lf 3408169) (lf 147339658756124) (lf 147339658756124)) (lf 11879686315) (lf 13758980293) (lf 57731273498665)) (node (node (lf 10330428900450345598984) (lf 3277149) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12819161239) (lf 14832804037) (lf 139104127639781)) (node (node (lf 4228112407) (lf 92369177608216) (lf 4228112407) (lf 4228112407)) (lf 1135011022429913244) (lf 53332555767837) (lf 70926621024313)) (node (node (lf 56627600613411) (lf 2080894) (lf 56627600613411) (lf 56627600613411)) (lf 127007083520195) (lf 1843297) (lf 17249067261))) (node (node (node (lf 1812127763) (lf 3522869) (lf 1812127763) (lf 1812127763)) (lf 7449468971) (lf 7449731147) (lf 136904835915977)) (node (node (lf 7969822190145161560200) (lf 3506533) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12416524441) (lf 123709622509781) (lf 61030076833839)) (node (node (lf 53328528777241) (lf 102265856147496) (lf 53328528777241) (lf 53328528777241)) (lf 4765294659) (lf 123709890928845) (lf 8389615675)) (node (node (lf 22542605918217) (lf 128657088397396) (lf 22542605918217) (lf 22542605918217)) (lf 12101532530700077023240) (lf 6913040483) (lf 3260675))) (node (node (node (lf 46732801155093) (lf 3162439) (lf 46732801155093) (lf 46732801155093)) (lf 167129056133164) (lf 53331750412361) (lf 61030211084363)) (node (node (lf 981871590655615122) (lf 3342703) (lf 981871590655615122) (lf 981871590655615122)) (lf 94905178124558541550665770) (lf 136904298930329) (lf 140203773485287)) (node (node (lf 3422871587) (lf 116560312827956) (lf 3422871587) (lf 3422871587)) (lf 46734412128323) (lf 53332690034719) (lf 141304224653501)) (node (node (lf 128104447385737) (lf 136354072559706) (lf 128104447385737) (lf 128104447385737)) (lf 8560262142083443769480) (lf 57731139018789) (lf 3260685)))) (node (node (node (node (lf 1335443) (lf 3162395) (lf 1335443) (lf 1335443)) (node (lf 129205167022243) (lf 139653681234026) (lf 129205167022243) (lf 129205167022243)) (lf 1679437) (lf 13208364209916567142438)) (node (node (lf 10671562903) (lf 3490133) (lf 10671562903) (lf 10671562903)) (lf 11363464596172608667668) (lf 1761427) (lf 59930565189709)) (node (node (lf 12684861589) (lf 3416479) (lf 12684861589) (lf 12684861589)) (lf 68723570810925) (lf 1810525) (lf 17248886961)) (node (node (lf 99517413499043) (lf 138550948364346) (lf 99517413499043) (lf 99517413499043)) (lf 1026937276964864197) (lf 140202833862863) (lf 141304358756543))) (node (node (node (lf 13691617436) (lf 3195179) (lf 13691617436) (lf 13691617436)) (lf 11879686309) (lf 14832771277) (lf 66527500738633)) (node (node (lf 119307280507029) (lf 3375457) (lf 119307280507029) (lf 119307280507029)) (lf 104465954029718) (lf 990910679573102740) (lf 139104127639725)) (node (node (lf 10805829783) (lf 109961363914776) (lf 10805829783) (lf 10805829783)) (lf 69823216705583) (lf 68725718556701) (lf 206716307046456)) (node (node (lf 11342766243) (lf 123158724870216) (lf 11342766243) (lf 11342766243)) (lf 127007486173379) (lf 106390194929471084095471648) (lf 17249067233))) (node (node (node (lf 10403094675) (lf 3391803) (lf 10403094675) (lf 10403094675)) (lf 11879702699) (lf 14027448523) (lf 15638241481)) (node (node (lf 50031738707987) (lf 3424615) (lf 50031738707987) (lf 50031738707987)) (lf 136901614280873) (lf 123709622509721) (lf 69826438291503)) (node (node (lf 123705863954589) (lf 117659019165736) (lf 123705863954589) (lf 123705863954589)) (lf 6644359235) (lf 139103322218653) (lf 8255266907)) (node (node (lf 89464347826477860678582308) (lf 119861129461846) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 128106595147973) (lf 7181492323) (lf 3416479))) (node (node (node (lf 86321931657363) (lf 3408201) (lf 86321931657363) (lf 86321931657363)) (lf 3959857203) (lf 114912858317001) (lf 61030076801067)) (node (node (lf 1946378261) (lf 3424627) (lf 1946378261) (lf 1946378261)) (lf 94905178124557991190806554) (lf 9150593986187843240088) (lf 140203773485231)) (node (node (lf 11476967587) (lf 125356405981236) (lf 11476967587) (lf 11476967587)) (lf 55531042054213) (lf 69825498701855) (lf 140754468831420)) (node (node (lf 8560118005452542083208) (lf 126458870415456) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 58829979623499) (lf 13134568226422339960868) (lf 3211535)))) (node (node (node (node (lf 40134926082057) (lf 3178785) (lf 40134926082057) (lf 40134926082057)) (lf 1417261) (lf 7315497035) (lf 130857454854342)) (node (node (lf 14429642899) (lf 3424599) (lf 14429642899) (lf 14429642899)) (lf 103366442524836) (lf 1744981) (lf 68726792429645)) (node (node (lf 1302559) (lf 3539325) (lf 1302559) (lf 1302559)) (lf 103916399665309) (lf 53332555816989) (lf 1153052362329948336)) (node (node (lf 125905692598437) (lf 1753174) (lf 125905692598437) (lf 125905692598437)) (lf 47834058006599) (lf 140202699612319) (lf 1153061708313116862))) (node (node (node (lf 1433759) (lf 3178801) (lf 1433759) (lf 1433759)) (lf 15906218149) (lf 15906611405) (lf 13282196222757368004680)) (node (node (lf 88520954912905) (lf 3514795) (lf 88520954912905) (lf 88520954912905)) (lf 66524279119913) (lf 188022327394326) (lf 16980484301)) (node (node (lf 12819095707) (lf 123155503644696) (lf 12819095707) (lf 12819095707)) (lf 12819325087) (lf 123709890977997) (lf 140754200363224)) (node (node (lf 15503532199) (lf 136352864600136) (lf 15503532199) (lf 15503532199)) (lf 1035941177416278210) (lf 123710025179297) (lf 17249018081))) (node (node (node (lf 1269907) (lf 3277119) (lf 1269907) (lf 1269907)) (lf 11745452199) (lf 13893198023) (lf 128108474212521)) (node (node (lf 120407194837147) (lf 3391851) (lf 120407194837147) (lf 120407194837147)) (lf 1531963) (lf 123709622493385) (lf 17114718443)) (node (node (lf 123156108132508) (lf 126455112319016) (lf 123156108132508) (lf 123156108132508)) (lf 13624713411) (lf 8265136760400524181660) (lf 70926889492573)) (node (node (lf 97318121824421) (lf 128657222615126) (lf 97318121824421) (lf 97318121824421)) (lf 128107132035269) (lf 7181459491) (lf 3547567))) (node (node (node (lf 99516339658901) (lf 3162443) (lf 99516339658901) (lf 99516339658901)) (lf 3959840787) (lf 15101206735) (lf 109412288176133265261412394)) (node (node (lf 4093911069) (lf 3252619) (lf 4093911069) (lf 4093911069)) (lf 105015911211163) (lf 12765696389844770185290) (lf 16040960233)) (node (node (lf 29139809902627) (lf 138550545711156) (lf 29139809902627) (lf 29139809902627)) (lf 117111478853827) (lf 69825364451407) (lf 2089087)) (node (node (lf 58827831877675) (lf 139653010145376) (lf 58827831877675) (lf 58827831877675)) (lf 12175256455500821782594) (lf 129757943210180) (lf 3326223)))) (node (node (node (node (lf 11275534473) (lf 3309861) (lf 11275534473) (lf 11275534473)) (lf 4094009381) (lf 6241755205) (lf 130857387475110)) (node (node (lf 18143619768341) (lf 3391835) (lf 18143619768341) (lf 18143619768341)) (lf 846777897163456660) (lf 186922681532436) (lf 15906726117)) (node (node (lf 6375612447) (lf 3441023) (lf 6375612447) (lf 6375612447)) (lf 139100905971885) (lf 68725718605901) (lf 1007667)) (node (node (lf 1026915284316102818) (lf 1884262) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 56630687948871) (lf 8265145767599913156766) (lf 70927023841377))) (node (node (node (lf 1204243) (lf 3391797) (lf 1204243) (lf 1204243)) (lf 4228259887) (lf 6376005711) (lf 128108608659625)) (node (node (lf 7969714099905612644488) (lf 3375461) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1405189058262794264) (lf 14967038103) (lf 9298226494919463764140)) (node (node (lf 14966841503) (lf 136349643374616) (lf 14966841503) (lf 14966841503)) (lf 17114325167) (lf 139103053766869) (lf 1153058409375531192)) (node (node (lf 15503581351) (lf 119860995244116) (lf 15503581351) (lf 15503581351)) (lf 44535120453701) (lf 9445746397716005191840) (lf 3195139))) (node (node (node (lf 46731190509587) (lf 3490115) (lf 46731190509587) (lf 46731190509587)) (lf 16040452263) (lf 16040714439) (lf 136904835670185)) (node (node (lf 120407194820755) (lf 3342701) (lf 120407194820755) (lf 120407194820755)) (lf 33539064487979) (lf 119311307448473) (lf 16040911055)) (node (node (lf 2885984291) (lf 139649252048936) (lf 2885984291) (lf 2885984291)) (lf 1663171) (lf 1826911) (lf 14020102025499227422780)) (node (node (lf 101716705222823) (lf 123159932829786) (lf 101716705222823) (lf 101716705222823)) (lf 8560262142083443769540) (lf 59930162520133) (lf 3227913))) (node (node (node (lf 954848893111279762) (lf 3342667) (lf 954848893111279762) (lf 954848893111279762)) (lf 33538661834789) (lf 15101206729) (lf 131407411765419)) (node (node (lf 6241624093) (lf 3449251) (lf 6241624093) (lf 6241624093)) (lf 103366643761306) (lf 12765696389844702937114) (lf 17248936169)) (node (node (lf 55528357437477) (lf 116560715481146) (lf 55528357437477) (lf 55528357437477)) (lf 117111747322053) (lf 105784551419033653416149022) (lf 14093889002893577404510)) (node (node (lf 10994736874783114616866) (lf 138553766936676) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 120410282221763) (lf 1062977070777794724) (lf 3162391))))) (node (node (node (node (node (lf 548883) (lf 3424537) (lf 548883) (lf 548883)) (node (lf 102816082649251) (lf 139653412798566) (lf 102816082649251) (lf 102816082649251)) (lf 129207314768067) (lf 13208364209916567371846)) (node (node (lf 47830836387863) (lf 3391829) (lf 47830836387863) (lf 47830836387863)) (lf 11363464596172608782356) (lf 1745043) (lf 130857655943338)) (node (node (lf 10805813397) (lf 3219847) (lf 10805813397) (lf 10805813397)) (lf 68723570860085) (lf 14967070875) (lf 17248919761)) (node (node (lf 95119098552483) (lf 126456320278586) (lf 95119098552483) (lf 95119098552483)) (lf 1026932878649893058) (lf 123710025162959) (lf 14093884496544365527102))) (node (node (node (lf 1417373) (lf 3424553) (lf 1417373) (lf 1417373)) (lf 11611234469) (lf 14832738507) (lf 66527500755017)) (node (node (lf 10330428900450345582600) (lf 3342685) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12752191654) (lf 14832803989) (lf 130307900350669)) (node (node (lf 6375596055) (lf 98966247473176) (lf 6375596055) (lf 6375596055)) (lf 1135011022429847708) (lf 68725987057741) (lf 206716776947816)) (node (node (lf 56628003282983) (lf 116561655005256) (lf 56628003282983) (lf 56628003282983)) (lf 118211393167559) (lf 70925010313297) (lf 141304359002337))) (node (node (node (lf 3422740499) (lf 3211577) (lf 3422740499) (lf 3422740499)) (lf 4228243495) (lf 6375989319) (lf 136904835915945)) (node (node (lf 1269787) (lf 3539301) (lf 1269787) (lf 1269787)) (lf 16711622825) (lf 136903762043093) (lf 69826438324303)) (node (node (lf 1297054836638056472) (lf 1376296) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 5033730115) (lf 139103322218709) (lf 8523833451)) (node (node (lf 31339370061863) (lf 136353669906516) (lf 31339370061863) (lf 31339370061863)) (lf 12101532530700077006856) (lf 7181475939) (lf 3293443))) (node (node (node (lf 46732801187861) (lf 3227975) (lf 46732801187861) (lf 46732801187861)) (lf 11879702697) (lf 53331750395977) (lf 59930565173323)) (node (node (lf 981886983952621714) (lf 3482023) (lf 981886983952621714) (lf 981886983952621714)) (lf 94905178124558541550665754) (lf 136903761928345) (lf 131407411994831)) (node (node (lf 3422904355) (lf 117659824472116) (lf 3422904355) (lf 3422904355)) (lf 55531042021443) (lf 69825498701911) (lf 141304224522429)) (node (node (lf 101716705222793) (lf 138553095848026) (lf 101716705222793) (lf 101716705222793)) (lf 8560262142083443753096) (lf 13134568226422340206660) (lf 3293453)))) (node (node (node (node (lf 1597587) (lf 3195163) (lf 1597587) (lf 1597587)) (node (lf 837765199746654370) (lf 138555109113976) (lf 837765199746654370) (lf 837765199746654370)) (lf 5436448843) (lf 13208364209366475784230)) (node (node (lf 118208171548823) (lf 3539285) (lf 118208171548823) (lf 118208171548823)) (lf 103916265447589) (lf 1794243) (lf 59930565189677)) (node (node (lf 14832345237) (lf 3441021) (lf 14832345237) (lf 14832345237)) (lf 68723570810909) (lf 53332555817045) (lf 1153052362330144976)) (node (node (lf 125905692565667) (lf 139650460008506) (lf 125905692565667) (lf 125905692565667)) (lf 1630279) (lf 140202833862815) (lf 140754603065566))) (node (node (node (lf 385055) (lf 3309867) (lf 385055) (lf 385055)) (lf 12685025453) (lf 15906513101) (lf 66527500738601)) (node (node (lf 101715631349911) (lf 3408225) (lf 101715631349911) (lf 101715631349911)) (lf 12752044182) (lf 1761367) (lf 16980484325)) (node (node (lf 12819112095) (lf 116558433779736) (lf 12819112095) (lf 12819112095)) (lf 69823216705567) (lf 105180088500219139439820828) (lf 1693423836756508728)) (node (node (lf 127004935774371) (lf 125357748158536) (lf 127004935774371) (lf 127004935774371)) (lf 127008023044291) (lf 12987084341976450596896) (lf 17249050873))) (node (node (node (lf 1220755) (lf 3440955) (lf 1220755) (lf 1220755)) (lf 11879702695) (lf 14027448519) (lf 15638241449)) (node (node (lf 10404224882845128286226) (lf 3457383) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136901614280857) (lf 136903762043081) (lf 13503516619794991923246)) (node (node (lf 123705863954585) (lf 119858042454056) (lf 123705863954585) (lf 123705863954585)) (lf 6644392003) (lf 139103053717709) (lf 8255266875)) (node (node (lf 89464347826474012186542088) (lf 123159664394326) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 119311039013063) (lf 6913024067) (lf 3449251))) (node (node (node (lf 99516071190675) (lf 3424585) (lf 99516071190675) (lf 99516071190675)) (lf 3557187619) (lf 14027448525) (lf 109412288176133265261609034)) (node (node (lf 4093878299) (lf 3473779) (lf 4093878299) (lf 4093878299)) (lf 105016045559979) (lf 9150562459341049888920) (lf 140203773452495)) (node (node (lf 11476983971) (lf 126455917625396) (lf 11476983971) (lf 11476983971)) (lf 55531042086981) (lf 52232909938767) (lf 140754468700348)) (node (node (lf 8560118009301034123400) (lf 128657893703776) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 50033081278531) (lf 130307766132933) (lf 3244303)))) (node (node (node (node (lf 145138219417609) (lf 3211553) (lf 145138219417609) (lf 145138219417609)) (lf 3020251173) (lf 5436448837) (lf 130857454854310)) (node (node (lf 14429708439) (lf 3473751) (lf 14429708439) (lf 14429708439)) (lf 103366442524820) (lf 51132995510293) (lf 68726792429613)) (node (node (lf 2214846491) (lf 3359103) (lf 2214846491) (lf 2214846491)) (lf 139100906021045) (lf 51133398294605) (lf 1153052362061512880)) (node (node (lf 125906229469349) (lf 1785946) (lf 125906229469349) (lf 125906229469349)) (lf 56630151028807) (lf 140202699579599) (lf 140203706269886))) (node (node (node (lf 1695903) (lf 3211569) (lf 1695903) (lf 1695903)) (lf 15906349229) (lf 8707854109071898132676) (lf 15638257893)) (node (node (lf 101715094446217) (lf 3228003) (lf 101715094446217) (lf 101715094446217)) (lf 66524279119897) (lf 1540282755446259734) (lf 16980484269)) (node (node (lf 14966579355) (lf 125354526933016) (lf 14966579355) (lf 14966579355)) (lf 17114325179) (lf 139103322218715) (lf 140754200363192)) (node (node (lf 11745419427) (lf 138551887888456) (lf 11745419427) (lf 11745419427)) (lf 1035945575462789314) (lf 123709890961617) (lf 1157564759124410592))) (node (node (node (lf 1220629) (lf 3309887) (lf 1220629) (lf 1220629)) (lf 12819226795) (lf 14966972619) (lf 16712016073)) (node (node (lf 102814874558611) (lf 3457387) (lf 102814874558611) (lf 102814874558611)) (lf 34638710399027) (lf 136904298930389) (lf 16040943823)) (node (node (lf 123156108132504) (lf 128654135607336) (lf 123156108132504) (lf 123156108132504)) (lf 1614019) (lf 9298167940976811344028) (lf 68726792364093)) (node (node (lf 101716168335525) (lf 136353804124246) (lf 101716168335525) (lf 101716168335525)) (lf 128107668906181) (lf 106993846205060452603936802) (lf 3383707))) (node (node (node (lf 117108525703317) (lf 3195211) (lf 117108525703317) (lf 117108525703317)) (lf 1482805) (lf 123709085556937) (lf 109412288167125515646877738)) (node (node (lf 6241394717) (lf 3375481) (lf 6241394717) (lf 6241394717)) (lf 104466222637226) (lf 12765696389844770185242) (lf 17248936173)) (node (node (lf 55528088969251) (lf 139650057355316) (lf 55528088969251) (lf 55528088969251)) (lf 125907571876035) (lf 69825364451359) (lf 70927023726687)) (node (node (lf 58827831894059) (lf 126459138850916) (lf 58827831894059) (lf 58827831894059)) (lf 12175328513094859710530) (lf 129757943210148) (lf 3178773)))) (node (node (node (node (lf 13423018121) (lf 3211559) (lf 13423018121) (lf 13423018121)) (lf 7315234853) (lf 7315497029) (lf 1908841)) (node (node (lf 31338296188951) (lf 3440987) (lf 31338296188951) (lf 31338296188951)) (lf 12819308711) (lf 1531274456545656852) (lf 16980484331)) (node (node (lf 2080595991) (lf 3473791) (lf 2080595991) (lf 2080595991)) (lf 139100905971869) (lf 68725718605853) (lf 811059)) (node (node (lf 1026919682631049378) (lf 1917034) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 12027664488512367419458) (lf 9371954918371161194654) (lf 70927023808609))) (node (node (node (lf 1543675923) (lf 3424565) (lf 1543675923) (lf 1543675923)) (lf 7449485359) (lf 7449747535) (lf 16712016103)) (node (node (lf 7969822190145161576596) (lf 3391845) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12416622761) (lf 14430036119) (lf 1957999)) (node (node (lf 8191210140627843104918) (lf 138548666662936) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 17114325151) (lf 121510733455517) (lf 8523849851)) (node (node (lf 1035923583082487970) (lf 123159530176596) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 57729796874309) (lf 9445746397716005126304) (lf 3219847))) (node (node (node (lf 46732801122323) (lf 3178821) (lf 46732801122323) (lf 46732801122323)) (lf 16040583343) (lf 16040845519) (lf 9150634525732254580904)) (node (node (lf 120409073901723) (lf 3162479) (lf 120409073901723) (lf 120409073901723)) (lf 33539064487963) (lf 136903762026649) (lf 16040911023)) (node (node (lf 3422855203) (lf 102266661453876) (lf 3422855203) (lf 3422855203)) (lf 1613893) (lf 53332690034775) (lf 114852675792889672121417788)) (node (node (lf 128104984289447) (lf 125358956118106) (lf 128104984289447) (lf 128104984289447)) (lf 7969930299079227113608) (lf 59930162520101) (lf 3178765))) (node (node (node (lf 954862087250813074) (lf 3178833) (lf 954862087250813074) (lf 954862087250813074)) (lf 33538661834773) (lf 1008921229322191048) (lf 130857723322570)) (node (node (lf 10805813403) (lf 3473785) (lf 10805813403) (lf 10805813403)) (lf 104466155389082) (lf 122610379350219) (lf 16040927441)) (node (node (lf 55528894308389) (lf 117660227125306) (lf 55528894308389) (lf 55528894308389)) (lf 125907840344261) (lf 123710025195735) (lf 14093889002893577404478)) (node (node (lf 102816082665643) (lf 139653278580836) (lf 102816082665643) (lf 102816082665643)) (lf 129206375243971) (lf 1892455) (lf 3211543))))) (node (node (node (node (node (lf 548899) (lf 3490073) (lf 548899) (lf 548899)) (node (lf 129204361715875) (lf 136355146301546) (lf 129204361715875) (lf 129204361715875)) (lf 981897982156300482) (lf 13208364209916567371814)) (node (node (lf 1252017190694215698) (lf 3424597) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 11363446580124630417428) (lf 1794263) (lf 1941613)) (node (node (lf 12684894365) (lf 3375485) (lf 12684894365) (lf 12684894365)) (lf 68723570860077) (lf 14698504347) (lf 17248919729)) (node (node (lf 99517145063587) (lf 128655343566906) (lf 99517145063587) (lf 99517145063587)) (lf 1026937276696404162) (lf 140202833862871) (lf 141304358887647))) (node (node (node (lf 1679517) (lf 3457321) (lf 1679517) (lf 1679517)) (lf 12684992683) (lf 15906480331) (lf 66527500754985)) (node (node (lf 88520954929301) (lf 3318163) (lf 88520954929301) (lf 88520954929301)) (lf 12752191638) (lf 121510599237829) (lf 130307900350637)) (node (node (lf 6375858207) (lf 102264782405656) (lf 6375858207) (lf 6375858207)) (lf 1135011022027194524) (lf 68725987057693) (lf 1693423836756508728)) (node (node (lf 1324083581899038754) (lf 117661166649416) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 127007486189767) (lf 12987084341976450695248) (lf 17249067257))) (node (node (node (lf 3422773267) (lf 3227961) (lf 3422773267) (lf 3422773267)) (lf 7449468967) (lf 7449731143) (lf 128108608430249)) (node (node (lf 50031738724379) (lf 3359079) (lf 50031738724379) (lf 50031738724379)) (lf 16711622809) (lf 123709622509769) (lf 69826438324271)) (node (node (lf 1297089471455674396) (lf 109962437656616) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 6644342851) (lf 123709890928797) (lf 8523833435)) (node (node (lf 31338833174537) (lf 138552693194836) (lf 31338833174537) (lf 31338833174537)) (lf 114912455614661) (lf 6778806339) (lf 3326211))) (node (node (node (lf 10182836931263069331474) (lf 3342663) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 11879686313) (lf 1513254010252525640) (lf 59930565173291)) (node (node (lf 1286173) (lf 3359091) (lf 1286173) (lf 1286173)) (lf 94905178124558541550600218) (lf 9150593986187843240136) (lf 131407411994799)) (node (node (lf 6644129827) (lf 119858847760436) (lf 6644129827) (lf 6644129827)) (lf 46734412161093) (lf 53332690001951) (lf 139104127525053)) (node (node (lf 6789194545579406164104) (lf 139652607492186) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1663051) (lf 13134568226422340206628) (lf 3326221)))) (node (node (node (node (lf 1597603) (lf 3244315) (lf 1597603) (lf 1597603)) (node (lf 1053937981860438178) (lf 139654620758136) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5167996997) (lf 128108608413863)) (node (node (lf 14429659287) (lf 3359063) (lf 14429659287) (lf 14429659287)) (lf 101716973625493) (lf 1794195) (lf 68726792478797)) (node (node (lf 14832607389) (lf 3473789) (lf 14832607389) (lf 14832607389)) (lf 11658617006051033448476) (lf 53332555817037) (lf 1153052362330144944)) (node (node (lf 125906229436579) (lf 1638472) (lf 125906229436579) (lf 125906229436579)) (lf 47833655337027) (lf 140202699612375) (lf 140754603065534))) (node (node (node (lf 647199) (lf 3391789) (lf 647199) (lf 647199)) (lf 15906250925) (lf 14832738501) (lf 57731139051561)) (node (node (lf 119307817394327) (lf 3440993) (lf 119307817394327) (lf 119307817394327)) (lf 1515577) (lf 188022797295686) (lf 15906676941)) (node (node (lf 14966595743) (lf 117657945423896) (lf 14966595743) (lf 14966595743)) (lf 1432179320012783646) (lf 105181121531399715726917660) (lf 141303956185305)) (node (node (lf 11745435815) (lf 126457259802696) (lf 11745435815) (lf 11745435815)) (lf 127008023109831) (lf 12987084341976316379168) (lf 141304224751841))) (node (node (node (lf 10403111059) (lf 3522875) (lf 10403111059) (lf 10403111059)) (lf 12819243183) (lf 14966989007) (lf 136904835899593)) (node (node (lf 10404368998033204142098) (lf 3309929) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136901614182553) (lf 119311441666201) (lf 13503584176538449985582)) (node (node (lf 123705863938201) (lf 123156577386536) (lf 123705863938201) (lf 123705863938201)) (lf 11880144576919061954627) (lf 139103053717661) (lf 8255135803)) (node (node (lf 89464347826477860678582280) (lf 125358687682646) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 114912455614601) (lf 6913024035) (lf 3482023))) (node (node (node (lf 117108257235091) (lf 3457353) (lf 117108257235091) (lf 117108257235091)) (lf 3557187603) (lf 123709085573321) (lf 109412288176133265261609002)) (node (node (lf 6241361947) (lf 3506547) (lf 6241361947) (lf 6241361947)) (lf 105016045559963) (lf 1794139) (lf 140203773452463)) (node (node (lf 93469629776035) (lf 128654940913716) (lf 93469629776035) (lf 93469629776035)) (lf 11953940561512800755778) (lf 69825364451415) (lf 139104060407996)) (node (node (lf 8560118009301034107016) (lf 136354475212896) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 58829979639883) (lf 130307766132901) (lf 3260687)))) (node (node (node (node (lf 145140366901257) (lf 3277089) (lf 145140366901257) (lf 145140366901257)) (lf 7315234859) (lf 6241787981) (lf 127558852591782)) (node (node (lf 963857191877664914) (lf 3490135) (lf 963857191877664914) (lf 963857191877664914)) (lf 101167217803412) (lf 186923151433796) (lf 13429720636300764741676)) (node (node (lf 2214846487) (lf 3383707) (lf 2214846487) (lf 2214846487)) (lf 139100906021037) (lf 68725718605909) (lf 1153051262549885104)) (node (node (lf 125906229502117) (lf 1835104) (lf 125906229502117) (lf 125906229502117)) (lf 56630687899719) (lf 140202699579551) (lf 2105473))) (node (node (node (lf 1695919) (lf 3309873) (lf 1695919) (lf 1695919)) (lf 8707709976289488486564) (lf 5436465227) (lf 136904835916005)) (node (node (lf 101715631349897) (lf 3260771) (lf 101715631349897) (lf 101715631349897)) (lf 66524279021593) (lf 14564384967) (lf 139104127590605)) (node (node (lf 12819095703) (lf 126454038577176) (lf 12819095703) (lf 12819095703)) (lf 140200551866543) (lf 123709890977949) (lf 140754200232120)) (node (node (lf 127005338427555) (lf 139651399532616) (lf 127005338427555) (lf 127005338427555)) (lf 1035945575865442498) (lf 9445746397716005191888) (lf 3162371))) (node (node (node (lf 29138736029715) (lf 3350935) (lf 29138736029715) (lf 29138736029715)) (lf 16040452267) (lf 16040714443) (lf 16712016041)) (node (node (lf 120409073885339) (lf 3178861) (lf 120409073885339) (lf 120409073885339)) (lf 34638710399019) (lf 123709622493337) (lf 16040943791)) (node (node (lf 123156108116120) (lf 136350717116456) (lf 123156108116120) (lf 123156108116120)) (lf 13624729795) (lf 9298154428528259072156) (lf 14020102025499227553884)) (node (node (lf 92919941079177) (lf 138552827412566) (lf 92919941079177) (lf 92919941079177)) (lf 128106595131529) (lf 1876069) (lf 3178761))) (node (node (node (lf 117110136316053) (lf 3244363) (lf 117110136316053) (lf 117110136316053)) (lf 33538930286643) (lf 14027432137) (lf 109412288176132714901618730)) (node (node (lf 4093878293) (lf 3408249) (lf 4093878293) (lf 4093878293)) (lf 104466222637210) (lf 104576584825608357357895706) (lf 16040960209)) (node (node (lf 55528894275619) (lf 1523770) (lf 55528894275619) (lf 55528894275619)) (lf 125907840311491) (lf 69825364418639) (lf 69827243663455)) (node (node (lf 58827831861283) (lf 128658162139236) (lf 58827831861283) (lf 58827831861283)) (lf 120410416455883) (lf 127558718357668) (lf 3195157)))) (node (node (node (node (lf 13423149193) (lf 3227943) (lf 13423149193) (lf 13423149193)) (lf 7315365933) (lf 7315628109) (lf 66527500755045)) (node (node (lf 18143619751945) (lf 3490139) (lf 18143619751945) (lf 18143619751945)) (lf 12819308695) (lf 1531274456545656852) (lf 15906726093)) (node (node (lf 4228112411) (lf 3506559) (lf 4228112411) (lf 4228112411)) (lf 851282596235411612) (lf 53332555767885) (lf 203417839222834)) (node (node (lf 1026919682631073957) (lf 2031736) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 12027736546106405347394) (lf 9371954918370892693662) (lf 70926889590881))) (node (node (node (lf 1812111379) (lf 3473717) (lf 1812111379) (lf 1812111379)) (lf 3154468903) (lf 5302214727) (lf 15638257865)) (node (node (lf 7969822186296669536392) (lf 3424613) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12416622745) (lf 122609976533143) (lf 69826438324327)) (node (node (lf 1318945) (lf 139648178307096) (lf 1318945) (lf 1318945)) (lf 1144019321196232862) (lf 139103053766861) (lf 8389615723)) (node (node (lf 1384489) (lf 125358553464916) (lf 1384489) (lf 1384489)) (lf 12101532530700077023300) (lf 9445746397715736690848) (lf 3227907))) (node (node (node (lf 29139004497941) (lf 3195205) (lf 29139004497941) (lf 29139004497941)) (lf 8781505959783715651750) (lf 8781650092566125297862) (lf 1925227)) (node (node (lf 120409073868947) (lf 3285391) (lf 120409073868947) (lf 120409073868947)) (lf 34638576115755) (lf 136904298930377) (lf 17114718415)) (node (node (lf 6644080675) (lf 1474612) (lf 6644080675) (lf 6644080675)) (lf 46734143692867) (lf 53332690034767) (lf 14020088513050138345532)) (node (node (lf 128105521160359) (lf 126458467762266) (lf 128105521160359) (lf 128105521160359)) (lf 8560226109437932765320) (lf 55531981545509) (lf 3195149))) (node (node (node (lf 954862087519248530) (lf 3211601) (lf 954862087519248530) (lf 954862087519248530)) (lf 29140480991253) (lf 1761493) (lf 130857723322538)) (node (node (lf 10537361557) (lf 3506553) (lf 10537361557) (lf 10537361557)) (lf 1548349) (lf 122610379350171) (lf 16040927409)) (node (node (lf 55528894341157) (lf 119859250413626) (lf 55528894341157) (lf 55528894341157)) (lf 125908377215173) (lf 123710025195727) (lf 14093889002893577273406)) (node (node (lf 102815948431523) (lf 128658296356966) (lf 102815948431523) (lf 102815948431523)) (lf 129207314784459) (lf 57731273482311) (lf 3227927))))) (node (node (node (node (node (lf 141841429446674) (lf 3522841) (lf 141841429446674) (lf 141841429446674)) (node (lf 129205167055019) (lf 138554169589866) (lf 129205167055019) (lf 129205167055019)) (lf 1053955576194228418) (lf 13208337187768711561254)) (node (node (lf 10268893331) (lf 3473749) (lf 10268893331) (lf 10268893331)) (lf 11363464594523139899412) (lf 1761475) (lf 68726792478821)) (node (node (lf 14832378013) (lf 3391869) (lf 14832378013) (lf 14832378013)) (lf 68723570860061) (lf 999920078253801626) (lf 17248886993)) (node (node (lf 125905424130211) (lf 136351925076026) (lf 125905424130211) (lf 125905424130211)) (lf 1026937276964839618) (lf 123710025162911) (lf 141304358887615))) (node (node (node (lf 1679533) (lf 3162411) (lf 1679533) (lf 1679533)) (lf 15906218155) (lf 14027432133) (lf 57731273269289)) (node (node (lf 84122774184073) (lf 3342687) (lf 84122774184073) (lf 84122774184073)) (lf 12349390998) (lf 121510330671253) (lf 139104127639757)) (node (node (lf 10805829787) (lf 1245208) (lf 10805829787) (lf 10805829787)) (lf 1564735) (lf 68725718556749) (lf 206716776947768)) (node (node (lf 1324114368627269666) (lf 119860189937736) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 127008023060679) (lf 12987084341976450695200) (lf 141304358969569))) (node (node (node (lf 10134659219) (lf 3359035) (lf 10134659219) (lf 10134659219)) (lf 7449600047) (lf 7449862223) (lf 16712016101)) (node (node (lf 50031738740763) (lf 3408231) (lf 50031738740763) (lf 50031738740763)) (lf 101716973658265) (lf 136904298930391) (lf 69826438291535)) (node (node (lf 88521357631641) (lf 116559507521576) (lf 88521357631641) (lf 88521357631641)) (lf 5033746499) (lf 139103322218701) (lf 8523833403)) (node (node (lf 89462576903014139050622984) (lf 139652204838996) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 119310502125765) (lf 6778806307) (lf 3350935))) (node (node (node (lf 10182981046451145187346) (lf 3375433) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 97318457409704) (lf 1513262256791076940) (lf 61030076801099)) (node (node (lf 2214830107) (lf 3391859) (lf 2214830107) (lf 2214830107)) (lf 94905178115550791936065562) (lf 8265118743802991411352) (lf 140203773485263)) (node (node (lf 11208532131) (lf 123157382692916) (lf 11208532131) (lf 11208532131)) (lf 55530505183301) (lf 69825498701903) (lf 140754468831452)) (node (node (lf 8560118009301034123428) (lf 125359358771296) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 58829040083011) (lf 13134550210374361710628) (lf 3162383)))) (node (node (node (node (lf 13020446866) (lf 3277083) (lf 13020446866) (lf 13020446866)) (node (lf 1053944579064430763) (lf 139654889193596) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 6241755211) (lf 131407143297191)) (node (node (lf 10671546515) (lf 3408215) (lf 10671546515) (lf 10671546515)) (lf 103915996881045) (lf 981902380739608722) (lf 68726792478765)) (node (node (lf 8117414157133615939732) (lf 3506557) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399665325) (lf 68725987057755) (lf 1071986469257216176)) (node (node (lf 99517413531813) (lf 1736788) (lf 99517413531813) (lf 99517413531813)) (lf 56629748359235) (lf 140202699612367) (lf 140754602934462))) (node (node (node (lf 148439304618014) (lf 3522861) (lf 148439304618014) (lf 148439304618014)) (lf 12684992677) (lf 15906480325) (lf 66527500509225)) (node (node (lf 119309428007063) (lf 3490145) (lf 119309428007063) (lf 119309428007063)) (lf 31339638497305) (lf 188022797295638) (lf 15906676909)) (node (node (lf 10671579287) (lf 119856968712216) (lf 10671579287) (lf 10671579287)) (lf 12819325103) (lf 123709890978005) (lf 136904835801273)) (node (node (lf 127005338443943) (lf 128656283091016) (lf 127005338443943) (lf 127005338443943)) (lf 963883583378350274) (lf 141302345490649) (lf 17249050849))) (node (node (node (lf 1237139) (lf 3277117) (lf 1237139) (lf 1237139)) (lf 16040468655) (lf 16040730831) (lf 136904835899561)) (node (node (lf 102815008792731) (lf 3359083) (lf 102815008792731) (lf 102815008792731)) (lf 1116994424494424216) (lf 136903762043033) (lf 16040943847)) (node (node (lf 88521290514584) (lf 125355600674856) (lf 88521290514584) (lf 88521290514584)) (lf 13356277955) (lf 9298167940976811344076) (lf 2072701)) (node (node (lf 89464347826477860678565896) (lf 126458199326806) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 119311039013061) (lf 7181459523) (lf 3514795))) (node (node (node (lf 117110136283283) (lf 3490121) (lf 117110136283283) (lf 117110136283283)) (lf 3959840803) (lf 14027448521) (lf 109411845445267746617638954)) (node (node (lf 2214830101) (lf 3539315) (lf 2214830101) (lf 2214830101)) (lf 103916399583387) (lf 52233044189259) (lf 9372022478413690945710)) (node (node (lf 1351717) (lf 136351522422836) (lf 1351717) (lf 1351717)) (lf 112713432342723) (lf 52232909938719) (lf 1153060608667254972)) (node (node (lf 1400875) (lf 138553498501216) (lf 1400875) (lf 1400875)) (lf 58829979607107) (lf 128108474179749) (lf 3293455)))) (node (node (node (node (lf 110512261243017) (lf 3227941) (lf 110512261243017) (lf 110512261243017)) (lf 7315267629) (lf 7315529805) (lf 1071984270166769830)) (node (node (lf 1253401) (lf 3359067) (lf 1253401) (lf 1253401)) (lf 103366241058964) (lf 186923151433748) (lf 13429788191944845393964)) (node (node (lf 4228128799) (lf 3408255) (lf 4228128799) (lf 4228128799)) (lf 139100906021021) (lf 51133398294557) (lf 1007715)) (node (node (lf 810742502202319010) (lf 1867876) (lf 810742502202319010) (lf 810742502202319010)) (lf 56630687883331) (lf 9371954918371161194702) (lf 70927023841401))) (node (node (node (lf 13825851550) (lf 3375413) (lf 13825851550) (lf 13825851550)) (lf 1433647) (lf 5436465223) (lf 128108608659657)) (node (node (lf 6789122479188201341064) (lf 3309923) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1405154423310975000) (lf 14564384919) (lf 139104127590573)) (node (node (lf 14966579351) (lf 128653061865496) (lf 14966579351) (lf 14966579351)) (lf 140200551866527) (lf 121510733455565) (lf 136904768684216)) (node (node (lf 15503515811) (lf 117661971955796) (lf 15503515811) (lf 15503515811)) (lf 1646665) (lf 8302034753247350751392) (lf 3187075))) (node (node (node (lf 46730922074131) (lf 3547567) (lf 46730922074131) (lf 46730922074131)) (lf 12819226791) (lf 14966972615) (lf 15638012073)) (node (node (lf 102815008776339) (lf 3309933) (lf 102815008776339) (lf 102815008776339)) (lf 34638710399003) (lf 136903762026697) (lf 17114718439)) (node (node (lf 1335331) (lf 138549740404776) (lf 1335331) (lf 1335331)) (lf 1630403) (lf 9298167940976408625308) (lf 14020102025499227553852)) (node (node (lf 128104447402149) (lf 139652339056726) (lf 128104447402149) (lf 128104447402149)) (lf 128107668971721) (lf 57731139264549) (lf 3211529))) (node (node (node (lf 117110136348821) (lf 3260747) (lf 117110136348821) (lf 117110136348821)) (lf 31339638579221) (lf 15101206733) (lf 130307900137643)) (node (node (lf 6241361941) (lf 3424633) (lf 6241361941) (lf 6241361941)) (lf 855787295844155546) (lf 12765696388745191309338) (lf 16040960177)) (node (node (lf 29140078370853) (lf 109963645616186) (lf 29140078370853) (lf 29140078370853)) (lf 125908377182403) (lf 69825364418591) (lf 69826438225983)) (node (node (lf 10994520702001000833058) (lf 136354743648356) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 129206509478091) (lf 129757741613220) (lf 3277077)))) (node (node (node (node (lf 368669) (lf 3309863) (lf 368669) (lf 368669)) (lf 90673421238059478307651620) (lf 14027432139) (lf 57731273498697)) (node (node (lf 10330428896601853558792) (lf 3178845) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12416508055) (lf 14564368533) (lf 15906726061)) (node (node (lf 6375596059) (lf 3539327) (lf 6375596059) (lf 6375596059)) (lf 1135011022429913260) (lf 68725987057749) (lf 2039929)) (node (node (lf 1368103) (lf 2064508) (lf 1368103) (lf 1368103)) (lf 113812943986883) (lf 9371950412022486253726) (lf 141304359002361))) (node (node (node (lf 3422724115) (lf 3506485) (lf 3422724115) (lf 3422724115)) (lf 4228243499) (lf 6375989323) (lf 15638257833)) (node (node (lf 7969822190145161576584) (lf 3457381) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 16711622837) (lf 999917878962077846) (lf 61030076833871)) (node (node (lf 53328528793625) (lf 98967321215016) (lf 53328528793625) (lf 53328528793625)) (lf 1597507) (lf 139103053766813) (lf 8389615707)) (node (node (lf 31338833174565) (lf 126458065109076) (lf 31338833174565) (lf 31338833174565)) (lf 12101532526851584983048) (lf 9445746396616225063072) (lf 3252619))) (node (node (node (lf 46731190542357) (lf 3342661) (lf 46731190542357) (lf 46731190542357)) (lf 26941189365801) (lf 1712209) (lf 61030211084387)) (node (node (lf 837756402579759250) (lf 3309935) (lf 837756402579759250) (lf 837756402579759250)) (lf 34638576115739) (lf 123709622395033) (lf 17114718383)) (node (node (lf 2886000675) (lf 109963242962996) (lf 2886000675) (lf 2886000675)) (lf 55530236715075) (lf 69825498701915) (lf 141304224653533)) (node (node (lf 101716705222821) (lf 128657491050586) (lf 101716705222821) (lf 101716705222821)) (lf 8560262138234951729288) (lf 59930430971973) (lf 3244301))) (node (node (node (lf 1237015) (lf 3342673) (lf 1237015) (lf 1237015)) (lf 33538661720085) (lf 1794261) (lf 1071986469458493610)) (node (node (lf 12684861595) (lf 3539321) (lf 12684861595) (lf 12684861595)) (lf 33539064504365) (lf 14832853195) (lf 17248919785)) (node (node (lf 10773132750418941878306) (lf 123157785346106) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 125908377247941) (lf 140202833862875) (lf 115457138711704186097745982)) (node (node (lf 129204227498147) (lf 136354877866086) (lf 129204227498147) (lf 129204227498147)) (lf 129206509461699) (lf 61029942616135) (lf 3277079))))))
set_option maxRecDepth 524288 in
private def p2458783 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20864108838957311e42df4a5b94b61ca2420c63d0c2520960cf81ca8f9b072c41287cd15711f4642087d10e492db652f872296d7098c3894b698e2a093c3854b6783520a9a5b2c91916c72bfc391486d91c621b25b0c6d90c211f263e4883896bf1a142f84b5d958e23d23e7c7cf11f92d6e117802896b30b2c39a4b57833e0a9a5aac7d3111a12b25a9c75516a3244c4824b4f8da229925a6c6530e6d208648488209697158c58b8b49953e12b2448c8f911212d1e52484ac968b24544464b43951222e2428c02f065a1fb446e88509683064c32585f2967f1acc59ec3190ed12cee1ca86029673064c32586990be52c263fc8901102110e621c8b088fa31f4447f47f1914e1f1e01787c70fe12cde18182e2966b231448a88669667220c48488aa96631b1c3bc4b2f857e1cda596c0dd05f52cae3568028904723e44114b29922622e2593c2c30caa1cda592c37d0be128a63588a289647287441d4b21943a221258fc5c10c052c762e08606963706c43094b1986660bd258bc5630ef92c56375878a96270e9c3084801960e2002588c257006d2c3e15f8734961b16143c74b0b8f36159c2d58b0988761de2583c90910712c1631187289607195439948bb921222ea402c8b110092c0632987308c171af43054aff8f9623da404c90110112bf63be84470ef52bee01780cd0fd2202e481880a95f312b4222877895ef0c4c17a4af58dba11c43884af38b12298a578c6470e612bbe1bf802895db0afc1524aeb8f9a2092574c6b700512b9e36b878c95cb1d64571c8f515c324244834adf8c761cc2562c65515892b763cd855f0ef91f263e48adb91ea1c9a56cc7d110812b5e36b878a95ab1b7c01b4ad38f9e2222568c499117f22fc4718886959f1264566c28515972224564c8b1107d2b1e4848882958b0b2439b4ac394b220f2560c4c7151d2afe4798913922a244a55eca8911e52aee2878758957323ec3954ab78726180a55ac9130fa623cc3934ab391e22072558c6470e652abe17088478fa6211a556c6ab0ed12aae324837d07c52aa631a8730954f23f41df886f8f9e21ba552c6a10ed12a8e1cc84ad088e180a550c4ad0f062a7e44888f912312a763f5886391e2218a54dc5c90e392a662b5839909592a5e3e988f30e512a563948a9394b620e2548c2bf054d2a3e3d88730951b09a4181828095171e5c3924a89922a2312543c42d00512a161b485e6950717042f24a818f4e138439a4a6d884629b253fc5f50be610bc357802894fb17d42f9842f070129ae22c8a6a94f71bb422c803694f308243414a778d9e1a0a53ac7970ef529ce2e186870cd529be48288cf922a233a535c25b006d29963d2878a8d53170c33a4425884a089c01446798cf227ac39e874313de27c453286a914de29ac532867913d61d0c4f8873d13de1d244ec8317062a00a4539850707ea29a43c94a738cf227ac39e89ef14de29ac3a189f105da1e843c84a7184060bea537c67913d61cf44f7874313e21d244ec8a6b14a20cd452e4a6b8cf227ac3a189f114d61d244ec86df14a129ae532867913d61d0c4f8873d13de1d244ec8a6b0f0e29a422a850705da1daa536c4250ecd29ae33c89eb0e8627c439e8a6713dd07ee0fd82f694d30cdc19a803694cf1e843c74a658cf227ac39e89ef0e92276429e853f00520c543a189f114ca0bcc1138a4694cb19e44f5874913b21d0c4f88337066a00dc528873d13de1d0c4f88a638f42298636e878a94bf22ec52dc90911e92956498806112cd232e47188ca9447288c0034a5380a6125a51ac16f0bed19e651a867913e128d651a82090e8a295233cca5b13de28d45298679040e297c19b803708a61e843c54a5f946a294c52d89ef0cf229763d0878c94b728d4104873f14ab28f44ec4a53946a082451e89d90e7e27bc52a8a5294b31f3445f4a5786d21252524ca491119295651a8209147a27643a286d113e1294e34d867a94a316442c78036949b1ee40034a498fa62202516c00702fa28b251ec48d0916003a51dc53d005128d651a82f9147a27c45268a3b0d0619f451a8a4913de1cfc4ec8401006e293e19a82fa949b28f44f88a35066e0bea524c3170d4d291618b8315005128f651a873b13de291417c873b13de0c5c51e4a458d021a9c18b82f8946b291407f8a3501b6290451d89f10e7628f44f786a70d01290633e8683046610940144a35948a03fc4ec8a410e7e28d2522ca4501ba034c4ec87450e7e27c44f786a7148f1e843b44a459492036c06a82f3148a19f434186a7080227bc01b873b148d292652480e10202276439f89ef14971a6c3b64a4993b21cfc4f7874513e2033c3538a42948f0cd44f84a458262096c01b86e708aa27c4340873b0e8a27bc4ec80d50d4d29064ec873f13de1a0407f83150052108c5204a438da219f2520c9d90e7e27bc3a289f1147f1e843b34a3d8e761d144f789d9062a0ff40144a3b8dd21b9c01b4a398fd228de01087bb0fb928d635389ee8f6b1ed40034a3388061a02518c063145f001c516c0210f6a24043ed4a2b92021ed2513ca270fcd28a63598028944f240443d4a25918a180a354c7a10ed51a9e35486a70051288e01787b912061fa2510c7e9005d287e3aa8a1d8f96242a50dc8e5122a23ca50cc3510cf5285e16080be942b06c430a4a13832617d2508c0fd0051) (ReplayFast.packedGroup 6 0x174e45a85d28fdf22cc2e947ed916e174a1a6c8590699087e417821e8fcb20b410f402f8fde00ba3f0c7ed005d00863f280208fbf1f7c01047c58fc20082003c7c5000d1f0e3e180068f831f0400347bd8f7a001a0fac74b03e92d0e2e08b429727187c5c94cf38e4e27b25f6c2b317d9182e2e4860a99830b346604cf18c6e328a5fdc62117f529d639d8a7494e71cf45394bf58c9a2fd262ac42118a9155e086855719df009c1924a9b875a1862473c90911ce2a6a676c4010cf533ae22d844d0e25113e386844f0e2923de48c88f911ee2f0a674c01707c1238e200845c91a7238c4694907920e1c9a673c9130ef1335600b80c091a32ad4623483b91f220ea3f4c90911a11f7639d8cd90d8600bc3f489030fba3354347868d004133961bd85f899c71a8c33d84210be1241e48388f499c304cc17a4cdf8d3a1a7c0144cdd84020bca3f3c7e7005d336e113820c97ff0e545ff4cd98a4a335e185875899ab1d5c3aa830b0612148c0104cd38ad21df2668c05d06160a0a667c0f705051f8e01088a50fc533362b684ac9997042c2db4cc98a1e26e2663cae1111d331639d8756998717044de47b98f72001a42ec87d12062172660c65909c61ce265fc017016d32f60b582f299771cfc2878754920f242448387569973138c39b4cb78d7a1de265ac465144f289c0174c378abe30da659c58d0f2532c63278732995f0e7c1b983de995b0dec2f84cab85f60bcc07f8a4096571abc5954ca98eda1bfc3b5486192022182653c1b10545232647c88c90c0932960db82aa99470e9430a4ca18c460e543918bdf096530fe48588ad0a4a30fc3ac4c9f8e321c6c61e877a993b0ebc22584590e1d326e1988a6a993309541064c978e321c9c54982808a9b15342a58028992b151c2a4802899270094013831c992304e419e4c8f852a0a440848078991b10ac23d4b938b822e4a645c65517b53226473871c990f191c4cb4c85830e17ca641c6df19030cec01b4c7f8dbe0cd43c64c7d86d2263263dc7a518f331dc6398a6318c131de36f8c7586721e32639c5950b2600da638c97914ae25da637c17b06d2313a636c6470bf131ae3d28c6798ce1b7436f8c6098d308ac18e4c678f4a1e343c585930b2a319619c803698c700dc53485950f1d315e0bd8c5717f5318601b859518bf0cec3c74c5d8a0e0d642034c5b8b82170c4fe47e792021f9a62cc2c30e65315e561828098ab0d442034b438c062d0c2f14c53821228a25f3c71d17ce12b246dc90111b51ffe01780850fda23743ff4c5184d20a02627c495117e179a626c79f0f15312e3d2873098931cf43438754988f1cec5e44c458e761d52512c9151449310e367861098832c8424a488591f2221245ec8f91179200e47c8802987b30f448d4bf98b8218845fc486b91f221aa61fc0f10b4d30f6465860298771d0c3bd4c398d7619f256bc7a115ad30de3a2879b185d30d61ca8c33895a180c54bc8cb112523163018a97118930c655f8778985f2d943bc4c2d97e21de2615c1ab0c2530a65718724984f0c9c1514c258e46308e5ae849495931924592488991122b241414a5b86b61252441ca5b1105123e004800d091d30862e185e48fd71fac0174c1f872a12c260ecae30e45306e31985f098331aac5234c17805e1fb446e8815028522be45888ae94df29bc3364c1580fe12ca605cc0b0b4d304e17e875898231d041818758981f188c3914c0d86661e32605cb451151302630d87229457001c5158810980f2d443ac4c0596a21de2601c5a70eb2300657088aa97ff17243014bfd864e1e325fdc17b15052fe60bd85e697ef133c5ac4a9d953a00ba5fac4cb0e6d2fce030828497e324645f7c8f911912fb60308beb97321ca25f4c6ab0be52f9e447890911cd2f961ca8be386d229262568a4909292d1e5a3849697c30ad44464bdf968a23ca446c62f0e511f3e44a87cf0e511f4e3e9807f111a12ba5eec2c3054d2f6e164873297b304fc2d54bd791ea1ca25eacb6d0bc92f4e52f85e494371c7450d872897a306dc30c4bcf836e18525e6c5330ed52f2e35e86029793158c3bc4bc796421d7250eca1d11792f1615f8290978718743914bc1872a181a5dfc6bd0c092ef61b385e297770d7c1c683be97731ebc3b34bb78f5e1dba5dac73d0d0e1d5a5d9c5c30d120dac2f14a4d8c761eac3994a39857e0a523dcc9030f711eee3dd83631499207651c802e8f7f00bc3f587bf103a06925d8c6750cda10441f84baf80ba0a0a5d6c06109312eae0cf8604975305bc3428a828fb71f6c0104ba785661c9a50fca1f11ed2e960308496974718a41b485e2974323d43914b9f84da1ed25cecad10bc51ede1ad83dc8f6b1edc3da4b9b872a12b25ccc8fd15a6125a5cbc90b0f971f2c47b8726972b01841414b9386d22e462f188bf0929237e01786cb0fde229446f41f583e207d427984f1018a03245c7c3ef07d228ba438c90110e10c861a88421070d0c7e1908023063d2e360b3829f05292e2e3b587690a9a28a25c4c42b084e17c25c3c48508fa15525c2c6db036a184a5c1ca6d08092d861d68b60970310c401485490d712dfe216838096fb10b41c34b7b8db61c4a5bcc2af16ef00440514b7596ea26b4316895096eb187c3108944947714fc51d4b7388aa11243894b718dba11bc3894b6f89be16f241cc3a50c21)) (q (ReplayFast.packedGroup 6 0x13c4064840b1a7335542e685c91a71355656b89f290c30d2421b8497092a016c1dc841310c134b6696898e9a8317042e189bf0dc22702696cd4113aa27244b189cb189a09a42858d45110220bc2e085c31a59351624b849500c20da44968d2f134935064c9899512ba142c1348d2912ae31346a188b315a635026a1c5c10b86254437089529a83125c24a806106d224844a28d2f89c6347e16287349a1f17042e18d2e98e334646388d531a82343c3be8919122e2474442889115fe22bc6a18d451aaa356425684af10ea251c68f89c290eb225c285849709e212542d380ef00760d1c206836910e935664e98d1f129135564fb8d1f129d21d643a8d55127e354613488989a8b252c4f08d1f9a3e1c9a6a1c94d13da347c6794c719a3225fc4bc898b1302256c4be897b0a16346c3be8d5912322b1c44b889118e2125424b84f309e20edc1b1806300b6356a6a0c98f1aa634646a089cd13ae25244e4896313961df40bd850b1a86245a6a0cd53132635044f3896913f6142c134877d1232245c48e88851122216444b88af092a125c256834909e2169420683b900b635426a0cd4112e624fc4b3877d0a16246448b891d110a224444b88af092a125c25684af09e2169c1b4836b06c603bc01d88749a8335043be89f11a5225626a0c2691232245c442889110b2225c2568d410a1613c421e8d449a8327bc4a6817b1a8135263c78d489abb215c46781f50cd9352668c8d4912fe25e44c5898112b625f44bd850b1a363564563889718e2125424b84f309e20edc1b1806300b6356c44a8b45123a22a43be87790b4e045c22082471a4334840654d5b895a12bc6aa811b1132032c13587bd101935664bc897f12fa346c285888f1156245c25684af0b4a169c3be8779086e045412387c70fc221fc4078d5909e6226c4428c71092a0edc1b584649ab3045402080e70195355e16287329a93354c6a4895c90eb22ec21e8d55113209bc3de8d4710ea1f7c31083f30d1622c26aac5c10b8e351a6a9c7470e9a27926a4cd49131d0d9e21e8d4707e618b41b384110bd135266a489969aa310f4430c36d10b621843da85cd0739353e1948d229a93264c4a18d19132234a44ca4d4184d222ec5638b07113217042e285c713d2352415687330c3619044d483691a81353634287669a9309a41428c5100c6016c17e82ff0f7a1dac3ef85091a7534a6134850b1a92223c45584ad095e16942d38437022a34a41578b0909e6226c4428d4510b12c2608a80c50192050c58480849a5310dc0bd8d4d0b8a171c6a288811116215c56c84f309e2314406280c9081634a26a2c5c70b8a170424a849706d2016c6a24d4d82f609a442c88b30e3a226c5698ad909e613c424b8c51018a102c03082ff1a97050c3e288149a93142c1348ac7112e226424a849709e613c42e085c50b8e170c1b4836b00c6018402d80c71a8e12b45a288a90b4a169c21a887782860fcc43b88149a8f10f46a2c39d000e21926a1c269158e226469f84950b820ab41b489cf134a19043994d418bd2125434285090ecd34fe1348ac7160e22641428c510b8a171c031805b05fe1ed43ed8d3d8a3a34ee1b584949a730fcc69bc7bd10e934d64b389650ab6258a699c9bb1372156c4db4d318b82170c696855b1a5f27a437089ea9a5b274437089ce9a5724c4691892e9a1f346450689fb13e225644c58d0f138e27944b9817b0e461d3428582b104d223d46128ac7160e225c44c836b06c6125c14084f30b8e00f40748d2985fe28ba693c7b5018e349640881429a47142c2d285a708721f8440a814301ce03bc2798497110a226a690c80b1441347e158896112ce25a44b2862b0a161c8c61b88f511e623f45638897168a244c45784f30efa031c194896112ce25944b1850b095a125c2d384f3095e1114077803d013228843fa80649617169c585851d103934764a182b112b9346e3a3874512f9346668c8d1b13b215b44e54d1b8abe158c4e44d1993e2275c2ad89e49a2f27b428789e09a2b165401b4d13889a115c1f04d11841232aa687c9fb0c562562686c37f0bed342e12a825902d934260da86189a0f082466f867c9a0b337c33d4d038c7a1842680c7410e7a261267fc457076933f639f873d13bd2efe2e48bbe99f727ac28789de99ef33dc67cca090d0e27ea67bca09191227ea67acc5b0d0e178a644c5c30bc5166e018859c8b2f166c019859698af1be437f867a988f1d0439d898a922b04dc04a490986f20f6a481c0910549240639f874112f923e6110867c91e317dc45ac169116923be0bd8a8c91db0a54149822f033123ae26b88e98c821cda472c4d711bb193439b48b78cf6089c34148b58446065a458c179150522963108c5690ab1e64623402190aa0082003c855000d00be452802e8f8722943e145d391ba174a3f0c8dd0fc11f1646e87c48f8323743e0487791ba21da3f7c8f10fdd1ef647887bc908b23c4422481791e2205a3fec8f10ff91f6647887d890e7240c4394829920620a23fac9030fe9209e48088268ff324043fc485991f2216244cc90919111f9648487e4912f242444c484992122122417c915105d215e48a8896843f215c10f484d90ae2132403c857100d0d36458834c913b22c444e48959162225238ec8ef0e3922ce476871c90b323a438e482f91ca1c72416c8eb0e39) (ReplayFast.packedGroup 6 0x2c4c30883ad19e634b269cc5f50be234d611881969a5b1aac3854cf3971211ea599c08d0549193617f817705010dde43887da86cf0d9c1bb864d133d21d648c891d110a224469688588c9b175468c8d531ace193450689f112b2275c4e389e51a7225ca326cd671a32354c32689b713a625244e489631396142c158872711ea23cc47e8ac7112e244c457849709e61df403080c71a9d19364ae8d531a32359c69a8d6d04d235d443a894d13da27ac158864d19e62ccc4f44d7584d2252c4f089df0562193439389dd166723cc5a28913095a1de41c586bb0c2121d613485d51aa62ccc48c891d110a224457f8859115e12b46bc8727056221d44a34b339aa61de435d898f0a161aac38585f108be0d6c2d28b33092935be5aa88f29a6b186c6b7896712de259469a8c3712da1aec6b94d6f8c3609a46ba8d6f13da1c8c47a88f311322d1448984ad0ef2180431989e89aeb186c4f0872311ea23cc44c8b45122612b43bc86010c6627726b7c2690c3617546bd877d0ef235dc19583290d7617ec3268d731ade35d45024d7b92322474442889115fe216445784ad0e4635e64e188758a1621d26bbc2690c361df43bc832b06521aec6b9863313fe35bc6bac7230a1623f45f688af1a4535ce350867b0ece35c63b48a6d1ad5359e4d089910c8e359c4ae4d6f937e19344e04d67932626541348d6d1a32354c6b3864d133535b635087670ed217c42168d6b821a15426b3cd191aa6359c4cc8d3109c635ac4478ac71ad135ae4cc84ad0716357c35d8779123222146b4c9270772263a6b3c7311acb1ccc6b0c2c509cd356e54f877887730184285849686ef0d9c1dc899f134225744ca8d191322354c4c98377128519362e486bd1132129648b877886ef19346b086350e62135c3558d5b0be20ddc252876f045e065c0b38bcf0c26358e22c83ae9ac335842e489988c9b1aac32385f10c9a2b7c25287668c9b191c35585f106b6266432683950c4e12b4449889510da24741de877908be1aec385464d931a266c1be864d0d4217c26b0c26909222f9c44c882f1166223c4558917106e2274257877d0a1a05bc6ad4d5f8c6a18426adc6ab1ab3191c2f943b986ce0ee44ae4d358c3630dc35e863312d50ee64d08991128634646ac8d350771351635585f09a6b246457f8d348fdf18cc30843b99aa6351444b8b070baa26744c98491132a0d26158877d06520cac3bc872711e623f45a288af095a12bc1a48601088a14343f5817107721fba6acc2691aa635644aa8be711320e2c47a89170e461de430d85ff0d7618444a84d5984d2354c44c8d4591ea34d66a4899c86cf0d9c4cb43b98f7a199c69a43678b2e0b441dc8367132235144ae4d5586560ca440e4d4985621c9a6a2c9951a32354c4d08993128612440bd899d05621c9c47a88f311fa2c1c44b8b45122622bc25684af0a1a1df26a1c9eb0b8622621b3cd1906ce26426a0c0990b4d0d9e1b389929a6f1cd4162892686cf0d9c4ca4d0f924e205626d8d1e86cf0d9c4ae47fb80fe0a923f9c0c9145d0d9e4a18d530fe61fec1348d0f02f620542e185c70b8a170448c8917117a224444b84ad09e613c40648d3706cd1fee13487fb1a1f226448b88158efa26823fdc509133e170c68785c70b8a05ec1348b171232245c41d8891109212bc3b582fd050e3144171803b055e031c3dc87fb01091fce0bd82690922354c3f9882f116622645f388a9106e225444e8917095e2684286c12106521de422287e10fce1fdc40a850d09e6169c0628d408a1b09a4288850d0fb60bfc1438c5100760abc03347f38fe6267a3fcc63b0e651fce2e385c502f609a42488d530ff22c1c44b8d4309e6031406482d7050e314415780670f6a1fca6a1c50902f61dac17e8c51055a0abc39a84db124d350616b8143055e314269ac04109f11fe62e185c11aa6223c4558917095a12bc09087f90b4a10dc4d0832911be1de23fcc88f095a354c3fc4d318c821cc254ec3290ef2111454e839c8ff314241c589170b861fe4687ca0918e31a6c3b347f98b821de435d89990c7618421dccd49064e31c41dc8974881b225c2798d5b09e10ee61dc8d331a8234c43fc8d35081a34a44ec440d881a156c4e98d0f129134c6698874d0e962d3c4ef4d4193ce27342ad89da9a6334d41348d4113aa27244e58c4d0a1634c441788811a8935064ca855b13250ee61dc87f98e9a264a1dcc3b90ff226f44fb894f13ce25a44e689db1a730ac4134850b0e4e23d447988fd158e22645a28d2d915e12b443ac8610b491fe63fc894712c2270c13482b10e4e23d444c8d410f151fe63fc89d31292258c68789ca8ff310343fc893f12de2594315872311ea23cc47e8ac7168a22bc2568875095d1fe63fc8d2992962784687c17b05621c9c69f88f48ff309a42858d2912aa1fe441788b3115223cc44a889d0b4e2e9c2578b0909e51fe66948d430f1510364a689ed12ce0ac4134872711ea2264687878a877334b44de89f913ce25a44e689db0a1609a41dc8ac7112e226424b849509e20d2c02d840d0ff212b45a288a90b4a10d469c485b86da001c42f47f98a161254206849700b60d2c21e8d38877309a4285888f115612b425785a50b4e04546aa882f1102125c24a806100b60d041dc841306da216c3fc80849aab142c2d2843706922184440885709e6))) (q (q (ReplayFast.packedGroup 6 0x242c44284ed1b621f8440780cd1b77018c24b4db980c60a1a6dbc2691b260a0c02d80cc9b63016c24b4da585a2001c6238da51b6226526dac8cb10592be62ba8af89b6711142564b498aea2d245984db19286147c608890f115e2414489890b10760ca419582690606366c15789271b6605ec143805b153a36c45104db3990e355a6d8cb0b10b136964a18329065613b46d289ed056236be3938da7856209a418188f511e62b84583884918221d5c6948c511b260a0c20e817100b61f6c3ef87bd105e202441385cf019a07e41734da59a9e366e28f8c11121e22bc4828913121620ec4428329065609a41818c511b261934141817100b60d8454ec56715390d863f383611441001e003895c9b2b170c4b64d918ed61da435b8a3a80b31f9c5108d2b06ce12541b583630fb601643dc4b138c7a2c4a6c7c7e7144234ac1b3805f00ae0d863ed83610f711eee585882f0bce09bc3dd4b0b8b8e17143dc48758ac612ba003c0071329204e35e89ea800f001c4cf481182d6082a2f4c72711ea2c1c3268d9311fa22bc47989130e8e05c46bd8d9b06560ca43bb8142800f363c0038d910bd226823ecca590bc917a62f488750fb234744aa47d990ea17a46a7423b86d212620a1c81302862c2a00ac2690e4e23d4583828500c2016c3268d9311fa22bc479891311f62bac424877b0efa15a42b3823b1b2a1f9c51087d5102220c43ed880b1a56050c06685ad05d2118c0af801504c2071a11dc23b048209140e382e903920334317880d0fb200523f6c23b048a07221a2c89909320d143f64d958e4e23d45638d949af71c9c47989130efa159c2b4877b11ea2c1c6c98849158e05c41348d7b10922b1c0bb817102f609a428e8d2b0fc6288444c86c50d9209043f6834505c209fc24c4d7b9af6369424a8345113136963e087bd101e1fac066824105d1366e39388f5160e364c4798913158e1de43bd85690ace0ca46cac7e70fd628843ed8d2b06c235ec3de48758bd2250c6ce88749af7016c1b3436186c2125243ac87504d21df41958329133a1c9c47a88fd160e22bc6c9864d1616204c0a180611b4a365414148139022204c3f38d2b153b10e42d2487592321f4e57f8727133917a64a18875055a0abc4938d9b1a6e138c3998991003a263430d8563190e05ec1b48a9d0a121dac3b38685145217a4084810511721f4c05b4a9d97ca18ec4cc487590ea36744a18da70d7635ec514853f153a36ae3558996953b1dac17e8c51106e2d1441e8a59128636ac48c877d06561a1413488a5133212144c884ad105e0e2c2e28611153a186c6d6c3690bd136ae41d8c511b2b0bf46ca876a9af71aec16887690ece0bf4284853f18a20c7441f822b115e35ec2d24da782f6369a6d4c4851399369e1348997190e1ccc16289270d5636963b4876705fa14246d1c061050620fc5698ba49b43170c4e84d9f833e2efa43ac8751b3b158c6ccc485132121d64a18779123220ec134887518a20bf46cc487582f6265c355891910761da43b382fd0a120a0c43a80611322366e49384cf1a6d36663b58d950ed1365e0ff867c9b2b14fc5144d9384d20c0403182829b231d1c4d04d8f9aa6001a6c6c28301d20b8a6c5c66d082219d269ac5f50be2059c69a4d7f901620a40fc82e7007a03326bcc6a50bed35ce00883c29adb18cc2f94d5388fe263a6a7c2b113391f460bd862b0fa231426a2c17b0bd12bee1208afa9a4f30844e04d238d4e1da2003c00712b92e663238d4486cf2e64393425f8a2634ea003c995134235e41b38d531286001c158825f0abe15a42b389b913c6348c4ed872711ea23cc47e8ac7160e244c4578d2714421f9c4088d291a562e9424a849700c628dc2098d7e9a57148428e8a369a530ac4326c2690c99097e4a182b1131e1c9c47988fd122622bc3bc825f1a46276c4f186bb1ae6277c35e8d4f13b9348e38f8d2884bf1df4194832b086a348a003c99f1aa6001c6c1825e95e3133c5784d2786521dec35d86c51ae6277a566c4cf1a3d097e4c9899d1aa61de435d877d06520cac134898f0a16097c21a8d37099e24cc6958d73115a22ac49b8859112e199c27844358a1609a41578061174a2204445885715b213cc16b828284bf05ec12f84cf099610d46958929115a0da42d4c885092910d6157821e84bf1cd41568d37043f01845668ba4800f24744578917112e2464442826905a2349c4e189e10a16157c42c8ba509e613c406280c9018e0f9400389f7043e28146b986a10ed21d9c340810d044a09542a8820b085a05a42fb421f8696245c44b891f03ea17441f483ed0cc61ee43da87db14420bfc0bb825f043d001e1a585c30b8e1ee4003881310f2050c2d4840b086a0fca693cd831a4e264a69fc51d1acd349e48c88851a7e349c6c5850b174a34dc26789371ada24ca6c5c9bd138235b63238d6c9a4f2464442891704d2360448e88af112e263c285885909e62e942d385d1018a03246934d3f9232221469f82ad055e1cd426784cb125624a46b4c50b14ad34fe0bd891704d2226448c88851a7e133c6b44d3f8b82245c69f8adf137d353e3198d4e9b131a5c01088d89b0f130c3984d859342360e2af89929b03173c44c4d7f828616b26bec1a30342288a6bdc45f0e2130c661887249af311f41b34d779a3a1c9a6bac7231339359e23185a49a9f) (ReplayFast.packedGroup 6 0x2cc2016c4910e8e0abc2058cd10059102e3a38269055e2c8c195832908fe264c2878c1112162414487883b10ae244c457864d081535ee4898d67933232dc4cd4c01982230042d24d298606304466c87570a461a4c3ed4d0f817a02fc0818150999f133c39b48e989c623a2664c4810906003a003c007002a1eac4cf4be98d3217c257dc51f10412bc645a8680955f18cc5f44015802a26744a18919123f2bfc6a44015802a2652401c4f3081e13e200ac015133917a600883be802b00544a1450d8c5e004440143498372186200ac2b10e8e17a43be8015092209a423f817113261c9c47a88f311fa22645838897168a22bc1a484ad095e05ec28648a188fe264a2f4c345002910d6134891e868b158c0b8c47d1321005600a8994828709a414182e305c2016c08f8afa802b00546c189430bd2263c3a3877d086a2bc44f085210a3a05c200ac8a1002a250c0a18345131d2336350876c868b148428e899d02e3018415787470efa0ca4195877904d22e9c43b88f5158e2c1c142817b02e223343f18b310d860d120a1c143131d247e1808cce828714844ce87470efa0ca41958877028500564a1891f131e26742b384ed10ee34ac40a8014914322845578943131e2bc63a3877d06520cac578899c975f05c41424af18e8e2e9c46688fd115e2a72557c943123f247c4c74a9384d20c045d7491f89da247c4ce8061055e1d1c1348ba711ea2c1c6bd8284923f0ca42b38569133a233603082af04d22e9c43b88f5158e2c1c14281711b1d22864a18d9d0bd3263c4ce87470efa0ca419588771142050e6a488fd115e050a00ac2b10e8e17a400a48a185621c9c5498d9290ef0ac4694484d860a1d5c10a82e0902b0cac1948a20900710e422283c0883f1a4c4584007800e25721f3c77d06520cac3ac87550b4a2a7418284171039027620f847a800f26844a1809d07ce0b440038c4705620abc42688a113b227b44988815100626ec3be851510ed22861688c4719a2278449788a110061f2c466487796a23042426c995013a0abc1f38007109a343c43b48a1902a24ba43bcd4f013921361688c470f9630444858905121e215c48988af1326157c3bc898f0abe2214195826910b213c427984410cce0d2c06284950b4e1694209887690072b3468c47cb8a3e332204ec943132a0f9c1688007188e02744018cd1109a1c9c4f087cb106e2b644898911123e1df23e5ccd11006228424888ef13b61f2c4978aaf005b1df448b8ae100591f2e66887cb120a244c58b8af113911f2e66884910059027604e8ad9122230443e4c50f1325027645087c906520cac13483030c9a0a0c04e850f0abe3044482890f10ae244c45787cb1822243c45789051226349654e85a70fa71f9c0778d24813b371c40a809d125d1f263e4850f0fa630423e5cb230817157c54e85a5144228dc20584f08f9327845cb87c90f96370a450c2690606228466889b90a3e3044482884712260b843bd877d15fa09042b48db699a3143c2af88cd98222d443be48a19b36263a44fc11b00820332410cb97182120061c884ac81e7170431085e6814709a41818c110eae1074410852b01e603dc6688801014514ae29587c5114120860bb864d042e20840e745d3883a09a4181852b113e228c45088090042193410a868f106e2b6417388ff019a2a2c00080030c4a174c417402d805a200e13483031acd00b6134830318221d5c29188cd123e1df448c8917123a200c41d8849115e0a0c1718a370f8a00f46de887d0fee00b408d811300ce16ac050801108c9359e66c890b120a20ec4238d8c964733645918cd0955f159c2b482690606247c48589051076211c489828305c60b843bd805515f5247e2b3856904d20c0c60887570a46233451b87e31442235c48f877b1232245c41d88491b7a0b8a48fc26906061b1412082e10d2a212c41d88ee919b09a4557484d84d20c0c47a88f315c22c1c424891318223364171877d0a4615a46de48358a46359a40fc03b095d19a651b8dcd144118c635e89fe87cf19a46a941cd811200da04ec30304d220ec141805519a231440b888ef0c9a208c38f8329065621344868905121e234c4238913115e0f9c3bc809d1b7a1f6c17388270c621f9a04ec77906520cac13483030a462a742d385a5005e288404e8463103e20d446681cd1afd0f9e194832b04d20c0c2b387770fd628843de8a371afe0f9c34685cf0cd52136181826910763344477864d18a20ca41958c110eae148c6de87db0fc61f9c46b85671b9e0b9c426891f0ef21f7434a4dcf9076334429187db104e05c46e588589b9b159c54e84390a46352c2d54dcb8cca07e26e4c485136d371e4858dc28fa71f4c4854dc586fa17e2318c6c303f1073635e82610c62069c0e64dc39232212c608852319b20ca41958269060631443268dbd02e228dc3f182e7144220ac2b381f90fba1de26e0cc510c9a36fe0b88a2e9b7b09a432682830f8a00f440780cc9a531f2469446698cd226826d2c1170b4d19a600382d1188e36946de8994803f09a448589051076216442382e305c2059433481f9003e05dc066805b050d36de13483030fc21f9c4078db718221d5c29385290fb62abe3268215155e20da6dbc2691216241441d88471b6e0b8a6dec51f18222414489877d0ace15a43bd830304d2211c170824105c6)) (q (ReplayFast.packedGroup 6 0x126414285e10e51371e06182f49b7b0da44444143828614aa6d2c441109f0d0c1f845658aca3692186c7c5109e0c326dbc06105ad36be41788f299a71d1c1958cd2882b104c20a84949b5703e407a84969b4f15fc3c74d7f840e19f22eccae10bb21d526a6c49305092c4e3678b128bb32b1c44c85d909292a5654a82809a931b643094bd38c5605ec5e987249a4f17142e387b48e5b16ec39685b69843030405e812902a12e6635d8c329707018c2d8c36b06c628ba0aac155029e16c4095878e96b704b40a84acf82fa3082352c6a50d4600a2565c07505251ae601280230d712a5e2588a970c0d2b0e32983e295570d5c22583b4950f0e5c1cc8a22945b0c6418d802892731da43b3831906362a1a48fc7690ece17cc0868b5a92230c5418b854d005210bc3b3488980c2222424c48ff869e0ed2470c10105f108f617a822505f507de11e815f03ed21de17a82f904a6336a423c1930be520fe38d8280906704b40a7483186660bca410c369103737342f147d18cf225fa32fc5c704d621622e9c175145915c618486930ead14362e3826b1131130615f82a285ff28dc0e542d7860614541418acb092d084e2c986eb0f25072e22181251441069e02a826d050502ce328801707bd029e2b88b308147028c4ce82b1034e0ca419580a70a2a2082053c2b10e8e36ba051c1a70606090405380b30146072c26a89c3056220fa0e5c93912660ac43e840a386060ca43a382690b420abc41f84d10982072c477864d050627dc4d589cd1a92004431788f51b4e2b8447080a2816716844ce898f09aa13440598926839f1b3c30940b3855e0c0c194832b0e8e352443b88f511f623cc5708b0710da244c608875715262a34342841d02de35b405980110c5e073c3bc8dbd0606352447a8ae118221d1c3ab841d10ee35520e7c50d103902ce3a389ad1aaa376c59840a7834e0c0c19583270e8e09042d08d4f133a263c3e88997039e249c053898d103618bc47a88f315c22c1c424891318221d5c546864d086a174c6ec86850cbe05bc6d3839305fd029e32482d706fa029c284854518222cac48585f9107605bc54640a786fa12a405980a70549073e18187d1132e263c3a385a1012e006416b898d0022206c31788f511f623cc43b821283970abc181874704d220f441b8ad915d6211c48888ff18221d5c20e891f136227dc008817b176a18b434981cb039e35fc4188833104e28dc0768db705cd247e18187d1103626aa41fc9c30fa226f240dc62f1515197e20e87470fc6376c46b87790cbe1a523ddc4710b69084e6d38ae110da244c3bc8c11014614346ec41a78482069c4cf826904260bf43dd891f09c21374493898d00c200b441f8ad309320d6c1b48b99132d1eee109881b0f760bf43d8826915be266469b8731055e191c4cb8d4d1149084e1348213123e138426e8927131a0abc0308aab132e2ab60bd8ace95571ec4556491f8f6209a456f89991a6e1cc415780610c8e194c4cb898d02f60da41428ac301e5206e269898e90070dfc60d47bb8a86263a130c6850d36349a109c7af1716263a0d3c241042626740d3899f05620bf43e889970f5e09a415882fd0e8e0b4435582610a66043418e8225045e35b44cc86250e4a23d43dd899b1af21a0433e845506a22e0a130c6ab1771069e15881a70fa209844cf47bb960e226414085c902de0bfe6b68998834f267c3a3832905fe0984158826902f618ac39288f511f623cc45d8b0715d60a1402d87bb1132206c41985c70b82069a130c9970f5e2ab2109c99d0482084c4c782b104c21f44401847f13c615b423e89d484c30bf413042138482084c4c782b10fa209044cf88038f5e150c180cdab0ecd0986130899e85af11e45554213923e084a130c7af1b8d084e3a3889b05ae0bfc180821304c2200c6aa42618e8e24643bc889b05ae110427c41a7834e09840e4421385fa263c109847f13c637763d7876a8427150c29789e28303056410981f882bb05740c04ddb8a5615c46aa4da791ea2b84608874706061d5c20e8b07056210d442487d106560ca46aa85711b4e174a6ecc5190a3635526ebc90510ae13c2470c2b10e8e18bc54588f511e62b845a28913182212b43bc80f70a320e541c888e09bab2b4c4594dd380c208ea3f8c7f10af137461aa8451075d2b3e1b48ace9b9f161c2c180369b9b29644164ae98d6a2ba26e5c3650779371e2a1876a9b87008443f4db984d20c046dc4dbd8872110c1e04db782be07e26cdc63b0e6d364e29283070eb1363e4488885095e026424b4d8d84361d5a6bfc261042e0c143ab48e186520cac3a387c71aaa238418286cb0d1e1d5a120c24112b934a62e681a10c0934961a884210705334631b8b248483001c4d04165871a12b2003c0071329007e0b28dca802b138c46e40079286001c181874704d200546928cd1131e147c6088905108e244c171877d15fa1dec08f8269120a211c1708241005e1f84415880f003d3496181874704d20cac194898f0a3e30444858905121e221441d8913115e00b424b8d250abe158c1a2cd99132500b61578b94802b001c00a8345005930f623e847f1a312c8e3238a7e805b1d1c0168b2319a22282591c74704d20cac194892709b60b1439b861b0c8e18ec3298997133226342e083930fce34a4205c85912150e4e3638393187a) (q (ReplayFast.packedGroup 6 0x4e467045418a8215140144f4d947a3d2e7a58a0f0e7e27927a5c73b0e8a278a105c6810cf609541054f4984a6082a7a3c53d0a7e28b46914e639cc61d9a7a2ce5d14153d0e3558cad123d3d0611880289e7f00341ff820c9e7b02441554f3b8016025279cc6ed0f2539ae30e850b1cd53c260978f089e6f17045d14f358c520da41de4f338c6e184a798c0d505f13cbe13281ea9e5b195c1f04f2b8d7a25b277dc6571df53ca619d8c649e4f209c3ed4f258b122982791c6570e293c862e18a1a9c771a1422f870a9b87147c2b18be50e76246448b891d110a224457088af092a125c2568c450eb238ec1b580f507321a4c6e148ff91fe078e0f18018813b112404e4f1f8442099a78ec1b90c253c6e3cc8c049e33226448b8782980b1cf46028c4882c7058c0fc4f179226215c3be877909e2091c22088de9e230da42e08b9b1e22223a78ac403075d3c4e1b485c1072a187c788888f118e2e6c3b986029e2322ec56385e30ea21252787c369072a187c5a14f0d88161d52785c98102f62502784c04d01bd1f2e3e589bb0a2a2762783c1ad05453c1616182fb02d606ea77fc3391dfd3c0e2c98f018dce1e2a77fc6e90f190f7e1ef83e1084e0e1a77ec13514d53bee00b81ea99eb096401b46698f3219a2051c2730145001e1398006959f197467a45538d162b3a2a7c54f004a154a334c73b0cd1028e0de80a2955b18b455642d784d20b5a426c7411099001e3b880069df3188c61a4db784d236da5e9c2b117a52bee3ce8afa9b271d046c948038d5a200a458c6211161351e1a38d46979717245e54ed38e823b4a20fc621083d06be36d81ae814f1d140534ef78dc2186200fc215003d204612888109c7b05a471e4ef587be112c1f14839907200da779c3a51a0538ae0268e2a9de3065c2fb4eef900e222a776c2c500293bae004818d191d3ba63ac85a7043a04642304ee7958e1252772c35908093b8e19982a2896712cc54f8b169dc3023415e82a69dbf323c74b80091cf13b763cc8c449db7191c6254ed98ace2cc276bc0751dab0b1c14a4ed386061d5a768c6330c253b3e31a87369d9b05a40cc4ecb86261db2764c2090cf93b1e0d482a29d8b18743ce872290831b5c4204ec38d9229d41218eba980f301c3bd4ec18a3e311275fc4db1b35331e2b1851f095a331c62248ff958623fc1f04ebd8b862f5275dc5c10c093ae634385c3176a179475bc2fd02de0a4275ac2a31d67059c0cc4eb18ada2e6a757c77d1d5b04842574eab8a521d62754c52706ca1252753c2c50e6d3a962ec836c9d4705ac17d4db3810615dc2574447888e36ca57ccb4512262be2750c18d052d3a7e48c87789d3b246448b888515c22d7c24a4e9b8a2a125250ac63914293a6631483691d213a5e14a8047191d3a5609f85a69d271e8c3b541dd855607741524e918e46297c2f34e8f8d362ee2746c0dd05f13a2e34385e48cc313c43308778985330a43aa4e8981de370e6e184649d0f232c48d88549d0b2d145cd4e838a3e2e4a5d7c26b175d3a061ad85f096bf0d6c5af87549cff1a143874e7d87c223fc1f14e7b86260bca73cc2a71bf60a9273bc2090d0139be14a8291021239ba73ac2911ce70c3c18880289ce30a5414885f30bea04242178e6f846600a2736c431021a00a2735c7450abe1c8c47a88f311fa30dc6128897122622bc1b5836909e61df454e85a5023a091c65a4e699cca152464a8a291ccf0c543b44d2189f213c408e80ed1a4139963b58767062e28a2731c6a706361daa730c8bd107620fc2f34e5f88f213442da41af8c7e06bc3094bbd8d222ef2230c8350b4a169c23080f1103935763a48d5c9cbb267c72dc7971341396630986110742395e0db800e9cab008446c86949ca7176c41f4e51809e2452727c2a3054e04d404a4aab87c62aac1ef407b809601ea726c2950096323a64bc17d192d392e1a084ac9c930bf41434e47885e0e0a722c7450ada1de2721c4210809390607f80de9c7f150c5dc4e3d8446082a71dc5630b4938e63d187668ba70dac1b185d2842f170471a81731c6e085a0b9ca83116205ca10bcd7d1442072410b8a369c6f068c3f686049c6b05e40b9c173145d05d624c817b02ea0d8c14282890e3609b46d585e50f7a08743ef417582ea09ac1424b5d96ba1262581c2c3160538ce0308ad09c63024c1524e2f8dca35fa716c6e10f1935ce0088d731bea0efa64bc5710612325a715c12f012938a631f8b1a95a318b41b48ad11559389e26e87309c4b0e54711c55b0959388603f82aa9c3f020c2b784ae9c3b18841ca8e1b86d217a270cc5730ef9385e04982aa9c2b068c428405d861601741444e138aea2cc2708c51518492ab60bd8aad0e362a12707c6bd18750d7e1af85c50bcd383622f83dc9c1714cc3b34e098ada12ba3eac7d50025381e3a2856d0ef938162ad84ae9c07147c24a4e018c561c8a6ffc6e70b1e1e4a08cc11702321df26fec7930df21e3a6fdc257037537e63a087569bef1cf43ac4df5886e119a6f9c313052d37c639e88e69bdf145439f87589bdb145424b4deb8f622b7a6f4c6d70f25379e10382fa9bcb110c3014a4f840e293a6dfc20d05f105de0bb8dbe9bc71ea43c548018aea20026f0c7af1799377e32987389bb71b6c12886129bb31b0c3f34dcd8c9617e22f0c8b30e3a22645698ad911ea) (ReplayFast.packedGroup 6 0xcc00680092042037c01290238c920e027fccff913794076176800d203940862c78506a03b0c8401a8033204a0cf2176c47f05d940668049018a03727d44e689f313560e545e550198bce2b3c4b6817b12a5403e39d8743140d402e80590191415402e3cb879b13dd3d1668a8f44965328144fb89ff1416383c5948acea007283450789f10f3a1c8c52f8cf68c6340248148cf91d2218c45024cf993ea1af44f94c9f8f5216d2176c00d05da194c323838485db0034193861b19f219242f7864b0c660e040138421084e39dc80e82ed0ab215f422d8c9f1d961db43b382eb0f2a05b40cf89a12036407c7bf900b14093dfe68e872a993f00d480b460d941a283c4e389f10f3a400a176ccf9203a00343248381084239dc01286330c9617bc00483270c363dfc24285070c1a0bc417686bb02da40540cf89a1201e282c4d989d5140e28047a28d1d072a1d0c2e48c9f1ed5403e68a902712322fbc57f900f203f1c8c4ff501d8c92163c36e84850c1933e601a800d06b6186c1c38321070a009c2138e770c7a195c8128cf90afa116c80e819d1d96405a80ec45b006a40742ac9009064e0bac0b6819f04ce405c3888ecb0f2a3fbc80d8723140a402c4ff501b91e6244c3be874313353fbe80f897299f3003419090250c360d6c1c38025084e0e1431e8657090a39dc80483d3064e3dfc2838fef05e20bb435d86f90b6a33e40b790212046401c80d90298ef6246445e8aff0bce1c8c4fb4cf9a0120024193901502da067c67c9029119618145f6cbed140140a648d899f204f401c68a877a99f333e450750258b1e1b747f75023941627e44f7879b1d2140864f88a0d141e27ec3ce8e90a03f28344ac89fb02f63a4280ec76d202d406e3cb90198f3227b280bc2670f661c425f6c9e913fe26fc4b58bed139d33e64f88a0d12b227ec67c89730f3a2f4a80ac291052e0af403c5013941e27542b189ee9ff73fec4e6501193d2158c4e7500f977e403630489af072a2742805c7431859402662d89f50b9227ca803c73b0e7a2822802c9f11c06271a801c51f184940064e9856313d93ffe5b2877c9ffb06a40b64ffb8ac6279a7fcc51f13cd3fde2e18e909eff3fd41fa8f7e9feb141c176876c8c1b17bc00683810842109c283845d05e20ecc306816c9fe71d544c78ff18a3e26527f7c47f070e0e1421383c908b93fb618b80289fd70f3c7f4c42707013f9e01483fd1a093f9633e869d19be3cc67398f3090df04d409782fa877b0e541de886f11653f8e30e8ebb157a1c92582c2b31609028609f85a7024602827f0c1a30d821812773c3691dcd3cf67c6876a9cb71c4438582490442192c1334d159cb626725b7c47916dd2c363258f58953709c441747f38c72184a062c0c50fe51e163d08f948b2b04cc17d8ce1044a083225ec5930b2a1e243c28d1503720aac79e84bd1a11165654d85930b2a1b5c632878c9537122454d87931f5a32945864a9b86720cec54d8b0d890e003a404c08d099212fc586878b067629aa065c8090195297636f8a5c9fbf0b047ef4f678dd63d9a7efc33b1fbb022415442d780c225d416b899e9f5b024c7d64f3d9c2e3cf47d68fd5001d385e19d8e169fb70b0400e80b89fb30eb47ebc32f066200da7eac3ab0c313f4e3b38f8d1bb93f4636c8fcf8db600da116c7130e1608b41334fcd902e1f7a7e5c09306763f266528fc7890e3f16244800e9f87100c1054fc18576329a54dc1b7006e1bac54d4fbf820a053a7dec2bb1f4537d636f8fa487870efc6fa83c29f770aec7834fb9991e01e401181989f6f2b8465d47cd856a00443e64fb58c263ece0dc88389f63112c1d74c9d84ce32727d7c18d05293eb637586ed006d3eae1d184be9bb30ccc3c94dcb8d8a376220ac4151b953be635e85c91df13ea663f878d1f4b1b7401b47658eca3e927d3c07105253e96149807114513e8e0d882a69f43145427b4f9f8d0622dc4084f9d891a003a7cdc2c50586006266ec31519b93a4e2a18e92906716fc41985b49f331d2c3a4897c9f2b2e2c7c68f949f2f135c3298c4a9f2b1da43b3854b14590ba617482e504de09c41838305145d3e4e0c385f4985b1af46168bbe9f231ec45874f8f8ed61d9c7c6c6b11459358e3098d630c29081610280369f17150c71c4f8983120c6414b4f878dda1e32686cf8706320c6c6864f87852e3e042518ae90ed93e1638385b89f07156422b87790c321af44e74f8180ee0a5a7bfca450ed93df63b58767062e2ba27bdc3e9103934360148ae91a193de63d08f7717160c542a64f778f42399248ac3331dc61e4c15582c1122939a63d78e6894df170c5da868714dd3dd6375879308ae18627b9c6d30daa00da55dc4ed12022aea7b8cf71129e18944f94f718c3a18ac4a84f6f93f218ac4ab4f6d843a0c327b5cdaf0e4d3da630e817d150608741404ca38c7a328a7b3c3a50c2d3d9636b88410c220e945884f638b8218742f1453b8d3619fa29bc53b0a6e00a27b0c10515953a2e2e18e8a9ebf0bec07f80e09ebb1ea45864f5b8b2200da7acc193108e17d42178e6e956b2ad47034f57845e3d56086832297db1e6c39188fd115e23cc48988f515c2158c28f88550e7633642d38bed153a1df408c8247182d3d4e28f8c488d4f1a9c33e4f518f323b0277ec2a70c2a3bf43094f4f866a0bcc12a879299c3))))) (q (q (q (ReplayFast.packedGroup 6 0x26d44b98269056237c447a888c973b2e74029901d0a0e156484e8f450ab234041e4899d05221c8c15682bd11f630c443690430bd1427650189c7136a275c24c8e851101315624690b4809b013400740d9840a37fc5be85ef0c361924319864b08fe03625e0ca0d1412280c39185c911f6232c5e040d9806631541c0842701b135d64c4897f0a3e25e206cc031004e083c01986ef1e8a405c2c0850701b2003c0b689a1033e266c4cc8bbf119635d2582c137160940068008a0c960b04bc283420588fe2df4324813120aa2c1433d868102d61b4c102909d055604dc28350bb85760a4285cc98f133e380c4ca4dff947e37fa85bc9e9167626a285ac0372162003a859c9bb12ce2eb44984dffa04a37fa0fcc2e705c608fc0fc50ab92c2380c4b350258b2204c46fe4dff88fe04c46ff857f1bf90f4606f802501f60e041e983d10b6d37fe5be8131204a37fc8555025890a12348128dfca16306cc15550258b1e17bc1ad861b0c9218cc3258381204a1e5456a878ca04b00942c78559001e0f248125073937e26dc5cd89a2a04b00dc6809015204a06cc15582ad00fe41cc5058a0113aa32844d95073a16227b44e1851f20e542c67bf88f3168a12bc4e5897b136e2bec4b150af80c240ca856c9cb0a3e26da855c6490da2427c58250a99f9a05fa853d03301ee3092852c51f13d1426e33d82550d01423e0c78290973b0f2414b4b7d973a2df4847909388fe31c41908c5696fb2e741ad861b08fe12345be8387070a0c84013863d0cae19ec3408c5704161b443698169040a426c2c09092a137426c01283c92029428e8058240a143011c007509f840a19f284dcf450482261c4c089411e1626244c1898b1a3a426c545509d825e0364155816b001d2f264d08991132a40a45e4509b94be03ca84cd01d052d01be037800ea0c325dc4bd8b9b13053c264ea8c2d94022e6c4d94b9d82620d6c30d9061206e11fc242848d16fa0e1c1c29023064200941e9863d0cae2e743b3876d0f2a1ebc6498f090a0e2684616819f212f0aac15182bd1ca13c2678490370556067c4d08c2da12e28144f689ff13a6158c61650978e4623ec465909593362efc4cc4b9d804e009484c855913422e742c0857d204a26741568f4521294096151800f1d7b06cc01b4b9d8ab2402481b900b001e3af484b82a50546067c5c6902500a640cc4fb8a0514161a1c5ce50998a0e037c0198031024e1bbc2db90169af71c8c6bd88f2a12b40dc84a5097933a402c81b82ad212b1c9447a88f31176244c3bc899b132e1af45678a00a1270f4c1e885b4a0c304c41ad861b08fe37f45be83850afe28fc31e8a510dbe1e343ca9061133d42460bd8970a11f14e45be452f8a5e2df2813c8bd15fe2b3c813506193364184846c9f7137a3fe4612508b932e31244cd50898afa11726dfc32f1b7d421e4e8856313d536866d089cca10b420c4cf48e38b1e1b9c4715083933a42063ce8994a0ff41ac5be507d826a00da83dca3b062a364283cc987182225ba83bc241131541d629a8028a0df270483789c68263122c09850739386261c50289ff12de12542e482691ba941c661289c4a0df383c4df506d8216043414b505f85760a52098c47f20be04c4835c64916fd220e4418494a0d30af414a506786062572832c0350679418e4cf879913293af68058241130a26044c489871e161a1c75e505f88fe417a830cd7514b22b3a82fd05b026141764608a5915a623ec39184951385416e2458b7ca0b339cc14b4b05a0aa0e04013820a954f28344da895912e6280c4eb893d072a2c140088aa68bd326bc4a989fd13a217a449b5057931628244da89731406275c13485c9077941562108351070117a61ca85e8a0a73a5c1535051941a28144d889d313fe383c1ca8bf11795413e4798913134241364cd904b9c1e2662824c351001d3c2e785895a9e573cac4b55047872a2d0a822c99b20871af44cc5041869e0eba6bac8fb1ae940fe50386bd140140f64898b450efa1d0c81dc9af205627f281cc0dd001d04c60988a3ca06f40dc3a38743130940de4c5874b14114076024901c9a0334044c4874b140d40d61208974a0470f44213838887930094013832285e30f241a7838485db11ec388413188fe0bb4006813105e217bc81a803701b604e42838c5507fa408a81ac257200f080c0b64ff5866e00da178c13105da00341ad8321070a0f2417881390c630cbc01b42f19cee0c9c7fa850701b60bc401b8b1104b60cd40b68d0902de194c594861b0c612ca68038b288c633d14318413185da40d43248130a053311c3a38988a01f096c129867c82630bb481a83d1079200341ad8387064204c40129029001200dc06f825b0a0e19ec81b84851a1216743298bb9049a096c0b783270c36403c31887950e21403e6238b29a01e283a318d00916523a443184b2996522832318c63113f540de00480df0a0e00dc126825b0f121c4281ac00d070a0e042f78421205340a4098c1390262141a814c0371622094c0b6501d81fa037a805d00b141a40a450742ed88fe0bb25e0c9d714062f044da4b3784d22cda176c00d203a0bb41fa9022a0672d743915031817a02fc081807ca05f1724302502d938217244df5025938230b44df42ed80660bb401a9025067940ae5cd89d0a0531e744f850278e462812812d01d05da) (ReplayFast.packedGroup 6 0x2be30d8f7f11f6232c055819f212902ae15182ab059e02bc05588c4a09f08bc19250439e8a186c052864b0c9214c429a8029090a410c0ca85f6a087264482789191336410c811504f95fe413c7bf89ff072a26c2821c3272085413e5f78aff1efe409c50642f7845e0bda825d051209e3dfa821d04b1341409e4ff8bcb1409407e18a8a46814b11fc80f905b014940961128768a047140411e501f88fe0294216864909160e0280ec471211140662e08b3aa02f27544d98b3b1401400e2e486069fdf089434041fb862a07ea7f5cae121153e1657287229f0741c45054e61a012398275ec57d0b0200da74fd06b0a3e42da508ca1113d5398645e8bef0bc6406a720ce41191225b2720cc891a8a254a5cec9af12a625b44e08e33126d2c8683189a0960b265c4c7899113322a9e789898c94e3390484c48c59f0a16da446c99d0c1b26843cd89948bdf266c4c689911df226622f4c99b0e86410c61845039642380a22ec7530939109e75e899e814b122c05243d3889a116c388413182621de450289b113fe274c48c85c917de2cea1c2c7a518fd0c86368879285e31af44cd41319a3a30c206cc0db05f502e622b845b0c3102b680381b5006d029623f80a5214a191c052c48d090a11fc06c80a502620d6c30d80ad070e0e14811832105e2009c20480b907a61d9c3b6879505fa28fc84986571cd21be4804819d001e055c22e872311ea23cc45d8b45084e036c2838559132e263c4cc89911d22178c8539033095a12bc10d803b072e28ba213c485084e11768048fef12aa27dc4b789ff140a40040bd8d4f0d7a1d0c7308e9e884f121439188f318aa117428182fb02d6388455343d388fe02b4190848d01b242f409880d9015a02e4213847f070e009c05283850cae06741e9802505e20c84811835b0c362ca47ce860d20164024846905d0b5e406445c88c1105e2b4c44690ab04f2400a2d7d09112ad109e2468dfd001e140c5388a50817311fc056863d070902b6319848d001e036405285ef01720f4c23f8feb20aa12142728e69076642fc1c08027004a04c42d7848508fe139485f84eb064a32f480390890df216ec05682aa817318cc2f7848d0c9202e42f4800f01b211fc82a8381084e009c012848507660294098860d864a42fc17a8cbd0a06401c2da86f9211117a6246800f090a11fc05280b90c92415406c835b0c3639dc32590252016183406f8b2917da2e74800872311ea23cc5638913111a1af41e88855136e41ac61240b981b239a4246800f090a11fc06c87670f2a029424686490702009403e842720aa17bc098835b0c3639dc51f864b0df2007446285590a062d6c17d820302d617a405c807f160a00dc55388f31efe407c4d889d3141a40745024aa78ab2244c5a284af13a2275c3a18f828bd32a9c4ce85e91efd231624283b30a0e117406d8c548bd323d447d8ac710da42cc46285e8a02b082417d40a588fe029275ec9071a17265c0ccc6871335029683f80a507a60e1424281990c8e13920ccc0a507a60e142f7848d03321cbc2708c8e833304c405283d3070a17bc0cc40df9416283c50089d5140e26cc39185c901bd16be2be85af1a15066624284eb20d20af405482a4814b02941c286530331284628f89c0833302941c2863d014a036481183850262284430d8ebd0cae40942428198a0072b3c50e8bb4833312341c3800f004e00940cc8ecb1cee43143d9835b201642342468d0b20064052685c037200e342c1258710a0070bf473b9003201600d480b86bb133e409c861891913d621544e850c5806600c43779016a0bb42342f38e9120ba270c505851f13d9430e813890b1769423684689f89d7b02941c3802701b20e1409886571d7a06660cc8eb302d20bcc14582a29d7b03640988a11014a0e1c811802505e2123480a8ebd001d4306761881c9d7b121475e85031d46425a75ed0bf0a0e16d417786f902da422475e50bf81b6160428340a58c8e17bc6b680a4a00f401c01b40a581b204c45088ecb06b6186c3249025014a42fc2428b291e8a18345ce90010e4623d456390b8a17f123485ece77001d029606c8131142212342f786490702009421380a50afa16040078c55806e080c0d9816c814b12141d985070b6e16d406d814f0df2422483480a518a9409681280d9026228f46fe858f0a0629c401b4c9f8afe327a824c6d11fcd284621083211ce617bc17982f520b2037450881fd209142b658280948b3700d42cd509d83720a8a06cc47f01b24274852c6530709427632380d8a0d742b44ea5045a14a28026d3c7a71b4d37fe623875896fb30944c743d19352272c4f489eb129a0f444b340d981b22df423f906a957b1d64102d06712e903665be8633133a37fc1028b7d01b219244d0848513362654462c991133223144c640d99772121423f80d8918b158c77c43d18b920ac41ca88c481bf1af455e8b3a81b337fc5be86330c9203641028d0106b6186c82a8381004a0f44805860d173a1564283848d01bd2e765ce901f0e4628144d889d3203b1af42e48c34973b23d44798ac712261de444686bd140226fc70189e8911b281c4f58e0313810f465be8649070241546ff86330c96036410285ef06b6186c5ce888d20aa340430d8f45133a34741e88559208a30c21e8c507091a0f42446c98b141a28245078a0312b2)) (q (ReplayFast.packedGroup 6 0x213a5a9c8f511f623cc45d8ae11196244c7458acf18922ed45e58ec31c1e086420c80f905fd0b7616e8a958d7a1d0c61742dd9742402439188fb11e6232c48982dd177d1aa645d8ae11d710b765e58e0f0d7a1d0c09284430fd2068c0178853065a226413882dd1afa0d1c3544a358156265a46ac2b10d2e235446b87e300c62ebc5cf82849363049c469c0fb029d23360fb8674914f05ec745464d93061af44c240ab81562682057c8a7119902ae05780ab0c9a2232466c19514762332453c22f0d42063451683fd0415212e019858118b919de469891a815702bc2f586ab015619dc42585f7032a063451d820b119a0ff4516484b933a02bc35580ab206e193430d872311e6244c6b387099b3a265233bc0af0c9a1aac05586490c9617ac30d8677206e09044c3898312b625044bb898512fe34747bf86bd0b9223ec4798c31119615a42b38bcb1a523f84510838f0f7209b441746778d5617dc38487671b2208bc51d464d8d5614cc5dc4579810e003a233c0710531050e2e5860281db2c1c5708ed3151a1a1451a40df91ea2b8457f83031da61a140a140af81be17ac2338699015e03b42fb8195031a082c0dfc4031f3903b6507864b141a1a642f5861b12b225cc4c5830304d217dc158816f152902be2f580ed08ce1a6405740ed81be40a423386990c92192c2f5861b01da282c4d88f45037d0f063e3887f078106fe4b7898704d20c0c4aa89ff0cba1754051814310762fbc24289d3072a19342bc896f130e09a4181877b0c12245c0df8ae110920a1c83c884d198a03dc20e8e548c9b20ec51a8a8c8287212c48c82e10ef607bc61c40ed81be119c34c86490c9617ac30d8f45205213b424286772146168439188f511e62b845838849122603b4500895112d60c0c6088ed301460ac4326841d0286405a076c72311e6244c47a884915c213b44538957128a24fc4a48303182209a47098b530d7619f40f788f105ce1ddc40a80ed1942202c44f4b53872a23ec465901716761824194832b0b9a1efa453c7230af2229a478c30304d20b82453d0170146257233bc98912ee260c4a0895b12f615e41588a8b11e6244c7098b4511f6232c1ca8c1f14ea30c430481231c2917b615882b5124515e635d88f10cf9119e7a2857887830efc1e0841308cd15e64d0899f01be15e44ce42d5860a0c1c16a8d8b1aa915e630d87230c92192c30d88fb119615e44a88953128a1af45ff8485129115e630d8649133234042f688f3122623ec46588f513362b8427686bd0b922f2c5df8e0f1fc21de4221832b0cee37fc662841d0d1e15e41cb8df104e235f22bcc32b0f8e355445385250af119de1698df08bd717ac05241438efa2bf421a81428bdb23ec46589771306261435e8bff090a25ea1fac209001d04c6283867705f1037e05585ed0d32192c32486af0d5a2cac06a8b2905a2186c7a280df0ab204c41398e7320b22f0417a8ce105f201dc1018327006e12142be905119322682098c5591e8a26741fa89a081bf3d1406a8b290e021bfc342861b08fe04c4739905920da0bd408183270b76121482880df0e4630744798755122640f4837851f13e104c67a2861b02620c9c242904a8263035438086ff0c36121417a8e6d020a11fc2dd813095eb26cc235c9a30a3e26a212ec0a50bee417405285f704ba192c05588b516a611ac82780d506660bea235c0a508d60be438380d50052141421942f18b1e298212ec0ab014a17dc12e905d05e114de4d9839513a90bc63d4864b116a0bc429b85570a020be2178c64b116a2bd212ec0a50bee02ac12e8195031a416c739842905e20ccc28082faa0b714045e0425d8c9602ac45a825d16a614dc2ab846b85f20bcc06a833514d200a413386dd08d61c425a9c64b116a02ac57ac22f106109762bf902b045237f419a833715ea00da055c0a5015609742fb904d0bd21c2632586f9116a19f22f4d07b0ecd0fd668e85e884bb26844ce864b014a02ac2fb904d116a39a444686490c362d4c0c5816714761d9c3b687070df21c2418b802908660fd412e8327090a3dfc479903d922640f48088e0f210d097617d825d01b600da5a9c0ab014a17dc5a9904d9d96065451d4b53814a02ac2fb8e690c96186c4468b531efe23cc489904c96a7065c11788b505e516e65a9877a87af16ec1eb85b885ef22d417b8196815702ac32580a5015e416a82ec18d1479416e7608d7f006e17dc06d88b520b6065c1989014a0b708bc17c5043864e1aec80bc8f3122623ec465877b14ea1c5c80b4d7f8daa35fa815c53120e93b0620086d30cf502ae4d080ab0ab22ca4324861b090a3b044ff89b1140a274c35e8bff1196246c7a287789d833d14594855913321c8c4798913168a1de435e902b135d326639188f511e623f457f8ae1122622bc3bc8c990d7a28044d689bf13d230fc8228ec11a7e3ba67b687589b7f0c243ac4c998efa1de41238a07135e27044f5851f1dd23b02055c47f01552fb635e8c328157186c32586490156121409883d1814a02be24680ae85e3326472d41319342402c06f8b2917da0bc450290010d7a04c2178cbed1efe23cc489899105e221541e84bc19b7e0bd2055cf4520861234324864b090a2f04055504d864e41325e0c0a5015f17dc245818d001d02ae30d904b064e02ac057899c8157186c5e0819f0155) (q (ReplayFast.packedGroup 6 0x21f400983c2826322ec5638ae118921d644d789c112da2a141b4827f0939037e2ac80590cae02ac30d80df0d0a1bfc380869f19be04c423f89f9137a060c39189e711ea2b847a8413181be1a7466f869f0e021bfc3428131205202ac02c86570c3611fc07285590712060c39188f511762b840ff8bd90eaa3b4c6ba41ff8e4623d445d88f3122623ec4658ae103fe37246628755060a2bd427589e91e6e26ea275c5670ad2147c29190c1137d060e81585b50b76053424284ea81bf28d40c180a500b2195c30d847f01be07fa21ec269105d07fe4e289b31402170474c872311ea22ec5ec821b158e0da432e81ff13de34f48538d8883ff27144d98a010b823a6410d865d087a3264014841d01ca362206fc61b0e4604c40c18e152052016432b81bd0c3623d447d88f315c2232c4898cdd0aea07fc6ba848d11e6244c47d88cb11ea2b8400787190222037c2b38d930a3e148c4df89611d861f9c40cc5710fb5037e47a8ae109da27a44dd881904d215c46c580de83ff1d64622821d03fd15d670a80a5087a00a424680e50b4223cc48988fb119623d430d8e83090a15d4134882f0b8226622bacae1158e22ec4b5895f12c215d44b14e8391e6244c47d88cb11ea2b84276897912b6260c00785711b3a3b0c38c87db1b16044457e87e699bb060c098805919ba123430d865704e623d470a81bd10323a0c28f898e9d07186c32b8b7c8e333b0438c4819917627a44d489bb001e17046ce836902ae2e8c542869302fe206485387e29b9323d4570897712f225fc6ba89831d0637243ac4e15801a3f0a6e4c69111ea2b1c4bb897906d212746ccc0f51ed9337624685592056122c052843d0052195c242800f19ba1be437d85b50b7605342754cdd9d82061432b909f0292231427580711da92df65be898d06d2263a2bac3690b82367476185751d223d8c10d8c2e8e3300dc36a909e83ff1d6462286910e32159c2b481ff18220c1c860896a8e3325fc608896683ff256c38c8982830701642458f9d03fe060a64cc9b3138a14161b48c248263156405580590cae186c282868519be11fc06a872311ea22ec570813117e32f644fc41318d0a3114662850905fa04c25ecca0113663cdc4e24bd381aa40ac0988b9f820a16ea53ac3fd1ced1c6666c90c08a0b186c38c872311e6244c245848520262e7c33e86810d76141453a832705f52e7e1048f9c91ab3cc40144719814a10f402c86570c361c64014848b091a03542428723001e082480a90430cf91c661008a33091a003c0c1c1831ff910f623b8e14865b0c3c1328201031e08d2172c9ff140a1af439d843d0ef22fc481342e384da28c2144c021146e21fc14442dd8d8e0e643014289944211945ec405980b226720b1c19f0545021645d8849083e1f8c51b882b1442047c172816305c5016623f805880db01b400740599332016405582dd0cb602144cb894319c21a6c05288d5076e186c144898f0b5a1c642e0869b0cba1c8c47a88fb11fa22ec5638b07119622bc69e832d0a122e7c2d286c7086e180a196c74f0fda170468e895d1ed205ec5e9832d1d212e7e2848a3b092e169c2d282111d110a264c788d5076e1c8c47989130ef21b2439188f511fa22ec58388af0511235634d83fd08ea14f421942899662170434d899511aa142428e85210fda32644588179043a03cc2498d1d0512257246ac5a70b4a04643f3887b08ca0dac20b85e28ffb0ff423a84328cd319a466e8fec8fdb28b43b640858156265c04289428fa3364c6aa432d86c62352042c059065a0ad42e0861b181223d447d88f31196244c5a28fd3133e1cec598877d090a2644257812111321fac02187fd01090cb602c832d0e76267a196c61b0e4a23ec4658fd30b8223cc5a2891316621df4242832d13211c26739866985ea0bcc06a8eaa80b30b7402c8ce10e1116b63a387d080b301644cc41c98fda29d411c82430391149634e80a51c2901664a1861b0e46366451a80ab0cb6186c02c82b50b5a149424290128a4b23ec4658fd311ea22ec20f85248b5b26ec2b18dc88a4b23d46ce873b11fa22bc479891315c22b1c1db84ed0a4a362c2428afd185e272a292c73b0ace15a428f87e70cd21d6443d80f108ca16b202cc99f11ea22ec20f8d9d0e76186c47d88cb1fa623f44578ae1076e01644dd85670ad228843f38a3710f61494232875901e216b202cc8f51176107c30d83b7132a23ec4658fd30b8223d456385630ace15a402c8b9f0fd5366630d8723146a36644cf4fd383461b2475d4f7f938a0dac7c18ee9883a178a6ccc98f11ea367447989130c3623ec4658ec31176107c39d8ae1158e16842768d8b15fa30bc6cc4eab840200a270ac69d07fa14c42194d9d95c222ec3488f63083231126c5c5c111ea22ec53988f3122623ec4658ec315c22b1c3bb81250c06110c39d8c2f0fe133862998e8e99430c2c7554b9f90c62e7a64cc021146e21fc5108465023216aa429c2231d990cb62578f6b0242010c256802f150e214c137832c98733d4428f8c3f07ce3ba216ec2dd133530be2bb8a21180a28da02cc56900b130162948dab0eb12e7e00281a10736181a539c36b0d22178a16ec2dd1331213e29987af1fa50b76055861b146a0b744a1443d8e861de448b87e915c2246445e8c051d162b3c5da8a730832086407c843d06ee) (ReplayFast.packedGroup 6 0x1ca449388f500c222ec5638b07176605d20afc7950d661d9a02cc01300b204c67a2801280b314cc4464013933a02ac4cb89990262004c81b861b0156016480481bd0786072c27687230d7a23cc489815f0885072e098899a80272664009861b0156016432b8131039607dc23f8a9520121d3c4e08e990e4623d447e88bb115e2e8c10d8e6913d634fc34b8ee711ae14843f141f78c362a544d741cb8026186c05580590cae04c40e5900908fe195c0de861b09da07dc734872305ca1d0c1c442e591ea22ec3a789eb13823a645d1821b05ca148428e8d8883ef07dc242844483ef1ebc73241cba01206f42768509147614cc29c82110e46072c81b899711e6244c0de84ed13320e6c22189af0a0a27020e5c72311e6244c47d88cb11ea1fa480482d1087627cc67c89ab13ea279c61d902f0c061d0c221856704860e3c0e5882910e607dc5d8443b91e6244c47a843b05ca110c4d78ee71381110e3a18cb6887726b477389be85cb23cc48988fb119623d456388bb05ca0e6c3a18a5713810e6e47a88bb11f6232c479891305ca14144e083898d7a057a172c9af1352268c7078bcb177e158c2b385691766090c3e387e70fb621941cd8363214d04c64ce8443002601640558997133211fc2e0865d0e9e195c30d82e502621d1c4bb89790e460da474c88f5214e309445d843b174504c632b82e50c36149434d80a507121b2c4c7869b0fda04c21c4c6570c36149474742e58c36149439188f511e622ec5638913168a0b94242907285cb0e2433485ad0c36170432e874f1a7a263452b8ba3150a148417246698d3602943be83270cd21b2e1fe84330e0e1d9a1c4c69b0f5e0e24522876e8a4b14e4292427d84fa40ca098c72311e6244c3be8b310b8223d44ba88150d9604c44c646cb88ba22622bacd11001d14962848b7c88872674055801300b2265c23f84850886338480844438c361c8c47d88cb11ea2b1c45d865d0e9e195c2e08ce1088a110c3ba85ad203226dc1b48e99174634f485382e488871704670861b0e4623d434d84430ece1db444c86f918ae19f41fe82250fda00a418b845d0ac613ae4bd826912c511764bf826912cd11164d285631351110e34d8a3b09fe315c812868088771074172c21b1b1104c639188f51176170474c8ba3043634ac28240138156186c2768013026210ec4fb82e5141510ee30d801302622ca46bd42d591762b845de84ea826311fc098417d8c362d8a098c99d0cba004c05580590cae186c16a813102f90cb66d7872282fb26b44f989bf140225ac39d872311ea23ec4798ac715c221b4489857119421de43be82471d521f6c46d86cb088a10ec79a41318cae186c09889ab0e4623cc5a28b9b1b5104c632e86570c36170422189b3138a04c44b883691d3205f41968c988887195c30d872311ea23cc4c6898f158e1cec2e083691d322574417827d09310b564cf80ab132e266416a902904e6004c30d85c107860e4c22e872311ea23cc47e8aff15c2367448988af0efa110c4dd897909d7037c3e844438efa367457088bb0b822e8c3498c39088625fa22ec3c305aa40a4009861b0712117401480e516ca17041c9877d131e170439188f5117636745d186931aaa25d222ecb65042240a42e083930efa25d44c7872311ea2b846ce84439aaa14a41838dfe8787016432b898c871311dc29242d58cba02ac02c86570c360b5450089f91366271409885c106d23a64391821b11ea2b1c52b832da14e10746c442d580b205fc009861b0e761c8c47989130ef21df435d83270e1200947f3427f8a461a446224013802626720d2cebb0303090c3bd417f8d3e0cb20afc8f511f623cc3f488cb12262efc5e58e0f0486110c0e5838f024a1fac4398ab31762057c0d2401388fe004a06fc693060a3312009c0df165202ac80480590cae186c276801313e633e44d589f513f226f439188f511f623cc57087e91196244c5df8bcb17fe383c1218443071e04940e587f1105221cc28f8f510eb21a3c34682d507e22332098cb6d17b1004e05580df00b2195c30d84ed02621c8c47a88fb11e609fc5949009037a23d447d818111762b1c570886d0026402447a88bb030229cc479891311f6232c5708b2904e605fc6e485750ace15a46c98f531ea227f434990c082ff09cc47a8ae1117606045949009037a16841c48e8b176a312410c817e8713168447a88bb03022ca480489af1d322e8c10d83888263037c59480ab2012016432b81bd0c36302447a88fb11e604c413fc8bb1196244c5008a07136627145ec8bbf1796383c1b48bb30d1609fa098c8f511f622ec5638ae110da06041e18013826213ac28f89af12da2e8c2b88012878723d445d818114e62b8456382d104e60f0c2ba8f530a3e3d444d7875906d2366422e457593d22d4c4f543c391ea22ec1e184eb8d0e2e8c5a989ac878723d445d8a730b4223cc48988fb11962b8456384ed13fa26bc7618e991746086c6c58afd185e12144e8438984e640240de88f51fd605fc0c0c9bf16a627020bfc8f5117605fc5d189ad16a626ba0bfc52911ea22ec53988f3122623ec46588490d0e1d4c4fe89af130a1f6c3ef8d8b1d862a144138817030205fc13782e084ff090c85382fe84f32efc5e58e0f0486110c09287f083ff09e444c40138d0e1a444d789c106d214a45d68a370fae)))) (q (q (ReplayFast.packedGroup 6 0xe2623f89990026191c2b386530c3613b424285a12012263c3f889d5141e281c4d989f9072a40fc1b48b430c061a2434588c7158e0e2424a47f1931a265c4c7899b13220da456788b915120e545e589a082c7058c54b4389871212623efd0091676231c46588bb12361dec837836919ed1f5e4d786bd13691dd667c89fa8e13270435e89c68acf004c3d285668e031ad429e8766802703b400987950acd0e2607b83888d97147c7864697931e25745f989268cf3064c82f465b88323ba22f5c6e719d917a60a685b68af7100445b453b99061e3a21eca41044a0c8a12ec12b026a02fa077c9c5174a25c2076c99d01de004c076857b0b1e164421e825d042d10f621e803684bb004c29d86ff04b914ee355853a8af703b43eb80128a771e842f440ed802603b42c685910b1e156430d872311e62d144c884af00fe31940d9c2ab006e06cc51e40ed81de17ac00980ed0d5628fc5238a3b045e17da076c01301da37f21e8c5c9133503b600980ed01de17ac1e8861b090a19244c689910e4623ec465899913362ffc35d878a87a31b4434c853a81db267c23f80ef0bd61bfc37c853b1a0203b407786ff07a103b607780130f52186c39188f50c9617ac68e857b1aea03b44b0851f12cd16b63a088f08af730245718abc8a77403c33e8e3d0bed13ee51d86b31ccd10f66bf86ff18fd0f5e45d8ae10fd21dd20e5c2530a7613ec63841bf8f4216b20bfccdf1d8103be077899c82ab1d2c21e40fb856223ba077c997037e004c0aa86970d9603bc0e5817f0c360f5c32d80fb0a121c0439143d7837e1a5c2d081550d9603bc0e5847f04e60b440bf90090c3613b432b872311ea2b8438488bb07ae27143ef89b287af2b8445d8bb51d162b3c20c821901f20c320e5cb3f1476072a176c9b713963d4c4ea421786663ea20dfc17f133503be009848502aa05fc30d847f07ae06fc1db8657132e40242bf8559133615ec07785091eed03be4c889991a3a1c8c47e88af11e62d1447d88cb15d623d456388bb131e2ecc2578497184a2a8c40f836301de19e44b3850d0aa628c2077c5a70b4a03bc08a8465042e21f449f8553146d06fe30d80130d9611fc1eb857f0b22163c2ac848502aa05fc32d81bf15aa0bb47bb47d7866637f234bc1550d2e1f5c00947df97e23dfc1b4868b214e0e223ebcf7714761acc80f47d18d1622c23bac73d18922b3c5da86871d16106417e80f904320bcc3ed81ef10e219b46d286728e0f1f444d5457b933e1c8c47a8ae10e7a1dd44cb41bf8e4623cc5a288f515c2266c3838af520d61f440df857a8eeb1a1c7f947199422281a384cc49138a26cc1b48f828e0f265c4cd8ae11892271477389b28e0323d45708c49133d055600986cb0e021c1c2bf853302a91c1e00986cb0e0205fc383865720121dd438c87088eeb402451d8b3f0e1325d44ae8d1d13361d2c1348f6a8e0f004c365870108fe186c39188f3168a05fc804865b090a0f5c2ac858f0b2240ec56a82ed0e0e418438c87750e121f464f98b9b13991dd621e895e8e3328fc7c68ca88e13263439188f3168a23d445d8a3f0d0a2e8c83947078e964182176ca3b0d660bb21ebc0130d96159a0aac78b0de228fa07dc4790afe0f5c64f84df05e2055401280fb18b91c0600986cb0d2e15fc2b3c2f10acd1a5e0bf861b0d2d1b2e0bf80130c361e843d4869788fe1c8c47a8ae1133e0e3e8458ff9142206fe4c78f53132905fe00981bf0dfe05fc63f86d1071d15d619a857482ff06fc34d868502fe186c391899f11ea2b84334c9750bdf419c6fc42ed947614f413282ec8b5b1b443c5457b9736280221dcb9b13310f6e19a83da837f004c21d81bf1c2a123400787190b220cec6fe443b837e004c21d80d5147a1c6419b90148a4b29a43c6417f88fe05fa249c18f21750f6e19b85ac82ff004c0bf86ff0da23bfc1c7c78d05e232020bfc52500260e3c30d817f0cae263c39188f5158e0f6c2f7849321710f6e24b849915ea0da47fc89f882ff004c368867d1d8205fc2bd80231c2a0294292866907b61c642c8856687b7006432d80231e920f6a334c57b0046004c368867d1d9a01c483441bf837e004a2f7c98d14ae265a1edc0131bfa1e346598cff0e0e0f6a2bdc013209206fe3688d97037e19ea0bfc0130da205fc012802311aa19ec187c209037d05fe009843b02fe0c3a21dc6d100520ff433d430f8af6029432d87fd0052004c3688d9704020c3c21d8a33001d0e3e3d0838e8b5b0bc401b457b80261b44760867b09f6159e7948dfc87b713a41ed452d857a0a4a035c06b001d149600987a90da215fc3c544a58b822a0c2e985e28877080474643c38e8e12941cdc7471aa10e3e7a38e6287130084451852c85cb08240b641038206041414942e395361ed20fbc69d14e9072e76586ff1cc9004e00989a08307067c7f14013802626720bac2490e21057e29987670e022e7c514413184a60bd2055c8811749016645f8bfa802711fc009888d02be15ec098884f0ab2016405580130c36265c4c7899912ba26442e08183133617bc3a186bd0cae30cc68e8943072e1ca447a88bb158e2c1c44c850d176605d20c1c79518e105d62a982e302e9057e009888d0262213c02c80ab00261e544cb898f02be31c44cd81cb0ece1c040c18a288397257430d865708f234744a185b509be) (ReplayFast.packedGroup 6 0xf9e3cc83e6977b1d3c5de41738c4205ca3eec6c50fb92ebe8318bae98131e6c7354bf38c3e3c421dec48507791936004864c97e31e5c6ce47cd8c5e1f322cac1390b292f663248f4297a7187c80c4bcd8f5e2cfc64a8f8e97931d1478b4bbd89223a7a3eec7990fb92ec63cc8dc285d31d041744baf8ee22f225bec02317a52dce3cc8cc681471dc40514b4987322d222cac0310b292dbe30e8ec296db18847e94b658b923f82537c73d14dd2b763a28adc96c73f6c05d4b538e7e3e825a1c63d1ec915d63748574966f1d0459b4afd8c3a1ca2578c4ab02e120262c2880895ab0ac45d74acf806a3cfa561c4b91ca12ace1a88e42954f08cc736440b84d2147c3a0840b18212a6e35085f2952b158c2214a758d323b0251ac03d03f128ce3c982a50dbe1b740e648d780c20d9a3f8c6a10be2235c2f946b1871638320f1c76119ca28b203cc07900261eac40f81e30d3631c43b4850905fa355c39982ad12ea257413486b083c701e440f87ab03c614cc5e6876719261fc451441e380f2004c478848503c523c63d58a3283c723c403c87ab0026355c0f1853f147628a43b4822b0e1a113c377848d0062096c12c809505551ac64c7895d1b46249a224c22b070f1c54227847a83c71eac3b3876b14521ac424580ff0e661cc41c3850718ba139c5b984510892078c1ee48f180f231343cf88f094671c04355891e80f3121403c4a25933617244e8c95d02aa25d24bdc193217524d60c68e708d5f10b42f8407980f2267a07ec97b0d5d01e607e8079002623fe3d888cc91a7138475343898b76234c283407981fa01e400987b111fe0e2458186af132226646238975131a25744d0899b1286189c13485c90d7a205a357c6990be217cc82a8af08a5f1abc2f843898f62389a07ec99f1332004c03c852f01fa274449a898f132a004c28f8b21188e3a741c449d18d3217c42f99055032a0634105497b8d3217c42f990550322061c10549358a5e004c62587a51ac9246e0c68a7c91af4154444d09b1c7a1a02297c01301fa14bc27182cb0e6d14be07e82bf077903f64ba80fd00f2004c1e8c98f132a2c84623851f07a21a642f8835b0a5d0f46590851f07a22222297cc4115790056166801481fb1e943c78a65016b1b74641407981fa01e42638013151d01e629789c5131203f4009891b141e40a44ea89f914021ec405a89b300f209a4466897080f3170403c40b58f62137439c80b511ad246e07e88ff8f4e1e2c478c2f10a75233615f8732916f25ac4a8893511aa26b2297c0fd119a263c3d88013057e0b0c162852f1302256c4a0892511aa389c4bb452f932e03f43d880130e62233407e84dd057e0b144c782ad116e257205ac7b108f22dbc2da80b515860f841a7852e91af1ec423c85bd0b6a041c815814f006600c447f87150e261a7c37748d5855e38ca466c0fd002621f203ccdb500f122de1349067124e36f44c6487d8f621cca07ec0fd10531e943c782f11906299207ec87d132a26644cf80fd1642263c28f89970b8222244ba40fd933212144cf80130e6e03f41de438993422c841c443bd891a122c72787d7191d03f6271882880f317044168a5906d2187c80c83bd0bc61aec71d4049809203f403c48b18c423a2a451ca53052522264d0902912ba09a44cf840b157921f659082bf058640d22d1c5c106d2168a235c98d08d6265a414c997134211ac4c6415f886210a438a40858c4e253a009c47f010a004c0af879f0f1e209e5318f288fe303fc0828c5d0a0e11242dd415f8026191c0af464d812239e20afc0130caa2664242815e8b47375424a415f8026194c04280130f56168c0af8de08b47004c04287ab104e186c4cb864d10fa1fc43b38685105225d481b898f131a0da444490570b4627c2444c5c106d22644823881b04d23caa3f8c7f1132d21f64cb8c710fe31424414464d8b8241dc3f882410a1225ec4bb897f18e20e542b1864d186520a62e087f1131e20a4427c973136a31bc4ac4829931a17041b48991092a2f941ca88810ee628923f8d077048225ec4bc89770fe225fa413c013010a207e3d58b3f14763e3a40bcdb5167503be077893a8ffb4284476477786d226d20b1caed00fe058a222c16f00a60a5216ac2af111102164cc801305aa2d3c4d0899f08fe004c3238653090a02144cb898f154e2642042c0130c8e265c00982d5088a12145a790290eee25d4329898d131e26442e087b10cba195430d839516921f7c3fe808512851f7e2708d1e8eef004c32a84450f6212143a9cb0f057e1384246848b0fbe3b7a042c3690b82186c70e886910ce22ec5638a89168a2ef42f1849520323f4c5cd85290ea61ddc04247fd92462484134817b105e22e454247df9c9e1f5e0b3800e888b004c3298445090a263423589948acf0e545a5446b931e264428f87f0888b321c009438993361af45e442d588fe0e242b380130c8e194c30d82d513e627a450189fd137e26b450087990d0e0da47a98393943a322216ac389133e004c32385670ca6186c2428d0105aa0e4c4d789b5135226ac23587d7088a3c6a1c9d009072627ec4e687751ff630d21c9c36907261f7c4e889eb0e321fc62b18be48fbf1a1c35e8e61208e242c8358edd13950e4e80288bf19ed0b5680489bb136e25e44d189bd138e1c242b188550f320e4c48b82d50fbd)) (q (ReplayFast.packedGroup 6 0x8b422a83890a6a40ac5958715045229fa318c0151cd20fd43d887df0c6212345d5c09503652dce61a88b7916e27ca2dcc73b0b71212e24580db091a405400743f581b600c41988c0105f608f424682f5011240ac24590ad001e0fd40b5884b098200941924b6780c20a1a452c709137d07ae13181ad03d504c609882f8903f1c54385824f04cd1b2e4cd8f53132d0056242801485930b2c66741f795222c445764199858632c20b9c2330649058e0468b66816737545d240159322263c38f80a9114a0b240598015103e07dc4cc8b21133e2ca4804899502c60b2c4cb851f03321b2c3aa890b120a22f444289131c0634f424b8363007e2dcc4ac893d00be05ca5b9ca9513350b2600a85210592263a290c7a519150b264cc8015103e07dc16480b3132a058e5948b21201214845d5899f0a3e058c3aa8917121622f4442849700a62dcc14a4bab96422eaa5b9c16f0bca26845b985ff10a92eae2908ab98332267a290cb2913ce27ec4fc87750a3e148442a46d586663b1a0fbc71f0152005451e82090daa3f94369803701b60be40fb8e7291e30cc40478aec8dab1b541038fe48e3b1ab465647018046065453f45759ce600a406a8bc08a43058c48b40b381660052187c64f05923d62090ce731cea0a4c0ca8071005102ce15f848d0916191c49a800e814b1a8482680398bee02942f9401593222664090871f0152005435d8039016627c41c287a514ca0bc47ad40b38d761af44f586990cf60c3c33e40398e3e02a4090801511e2263c4cf895d114a1aec2ea89a10166158c364873b0d7a321c4cd869914ea1e7c6bf867b0cfa11ac01b835b111e04441fa8e03095a00e44408601150e09ac417401582421c7c054801512322654478899f10aa22944d042cd847a0832059c8f1164100564c781210e3e02a4442889117de25744ca80150166250c313898d11e2267c28f8ba50a4102ce30d899501660edc5cd85631342312c3d2871d09cd02ce4ae898d1dda26544938ba50a3e32ca00ac99512ba17540a180151342158c43a8b9b095a26341c580b3128634a416685219dda249a166cba5175a020438040b3931a26542ea82cd124e138c47880b306b642e2166c07f02862e945d680810a3a216c5ee85cd175500564ca895d0a42267c85c851f06b62e944938575002a0b344c683950c12067c7714a4f9dda26d20a1c39702851e7e3238be88e03147442d45758c8e1e9417885f50be222d45958a6901aa0bea290c79f1b221c0452244fb8a4205060a085a681bb13ec06e8a4e89f71ba4103857508061a0a090c71f015204840e8c7ab09f63992090c99f13222ae459089a1131e265c38f80a905a226544cc851f0e762fcc5d88b170aca04840e888ac98030a9478282aa97e71cec5a48bb1162e2154123885096d31df43bc83270d7634425afc65319712ae638f80a9114b0e143d282f11eb622921fac40307e922963d283850ea73fd43c745ef8c8e23322cdc59b12b9174e3a08747141d166e3d88b030ea511ae28f8ac715c22d7c70140a981522672141c7a1167e28ec79e8a3e8153266405482830b8201e4235859b192225744cb8647057e130449a8f59037511ae03c858f0b221724670899b193e00da054c99912ea0a0c054898e83a3224443a4163958e2b8460988a2815301e42e985ef0b3632442ac895d15da04dc01b844d08b6267c57684c1057e2c844c881d1131a0e540b1861b0c3e1cdc23584e7126a02a40dd87ad832641a20e8c07f0ca61cdc27184af1d2e223c0b38ae103760f440e88e7e8bdf207c4ae45d399ba01e21e8c7411fe21d52141c0fd1339072e0e58a5c81fb30bc1e88283133209cc2e085c90ba6265c32380fc8ba715f42c085c919c2174c34c899a8ba7174c01b4283933225d461783d10afe156414187ad0a661dac139876704660c7408282690d3640dc2f78991116622545cd898c8bdf137455c4283985e0f442be85810ab2263c4c885ef0506267c1348741116622545cd8795132e191c713898c85070a0c4cf84e10f2a09a41818bf3006e263432985d319821ce43428943055a2292141c99f0f2a09a4181874117e620bc41b898d124e13740308283055a377a2f7c26904e6267c3a088b3105e22544828b9b0bde00dc342898d0ba71ec4329847916d10f4661785d3133225d466e85c107a223c44cb43d184e62c84120865507a103f607e899a88d727e44fd846b13cd0f46139899707a2267a430c71704e6147c55e8c01121622144488861095933762c8858f19b932363898c8d0e1933862e0899699bb316401b4c9f998e30e22e9c5d3133131965d2893c98b30ce461cc7a50dbe1e3238ec2cd1961196632c8c588ba725d4617855904d2263c6328795193e2c8447889910ba634bc4c689a1072a1d1c5f345d393222c843ca82691342265449389970e8e0e6c030871d105e223c56c8881095e30e45d68ba5010214242e98e490ed5331e34c900e98cb30bc6328c9f04e6267c1208cb78f562c0a659c8f1133d327e6178c650b22163c4cf803719330ce452e48f18c8e23c2647c65309c6312a252cdb1094931be01b8f29216131964ba874f18de2c84632898e98df1d0413485590f4a263c4c8882f113222044478b9b18de249c697898c98df3fc45d24c6588162652626c4df08f233a261cc0630a42125a617c0791339) (q (ReplayFast.packedGroup 6 0x2e145a288af133212bc4cd8399158e08dc2e48899132a0f5c28f85a7187e125c21dc1150132305a1ebc04300fe08dc4c4826f06722a1c1528083057a24ea0fdc47f1932212c2c681b301521b7c4c781fb1aee1c9c156878918e907ee47a88f315c226644cd8d010b9233bc0fd82838a3e2af20fdc96702aa25fa0d9c99d0b1a264423f81fb0366163442580ed0dbe13b4141848d08760f5c39189151ee10f5e19a84fd201223d4570899f0aea266c1eb89968aeb41144fe44fd938240b44df89c5137a2f0c1eb88f4887716442c7871d0e02321c2ba43d78c3a0f5a141c591050635dc39382ad0f12085a141c47f0ab2263c0d983b7046e23d447988fd158e2d1445784ad095e2654141851f1c0616942d38419086e119408a8a26850707ec4cf41b38b1a264423f85590b1a212c0d980a905063122176c9e90c4626a2141c8f3168a10ec4c641b3933a354c176833505a20a0c139858d109603b42c785590e0e330439382ad126a35e459682f305f6003c73984fd19e61ab41ba81b29af309447714cc191ea23cc47e8aff158e2b845a288af20763644784851f1c061cf461f8df70eaa10647b647078e0e1c8c616ccb3135a2bd631489f28e0f23d44798ae1168a40ec6c88f091ea61c1a176c58d109611fc2ac82ed0152263c616899f1a0233044c88af50e32411428f83950b9211745f34c2d909603b436f858f0f4232341268a5c85db2674246858d0dbe0bb448a8d7685db0bb423f81fb0ab21634425898f01da23d44798b45207636442c685591e121cf423542ed933a11fc0fd884b201215642c683350dbe13b424689151ee235dc47a88f315c22d1481d870707ae30b41764915835a24520fdc33503f63dda5c2c8f3168a12b44c848e98c56250a425c8e91af22e14246884a91d316342c8858f11d228f26cbc5c302a907ee51d84fd03f536464f489a91736272a6c5c705049219f26bfcf710e4935ee0d88f6696eb1b7c5ba4d798c7a03b26b2cb2b1591354630e89989a7f0ce48584d2f840a241a695c2c1002e07aa694c61d132d342600b8e7c99eb19447c9452f8c6e14ba338c18d0bed19be3378670990f39cc64344198832104c2d24cef940e26240aa897099db17cc38782491c7933a60ca8d7899c3067c58e4cdd857a0a92667c9f3135627343118b3a83db09940c781ec998334044cf8abd12162bfc624c7231332188c4c649fd93fa31244f94bff940227544d98a0719662ffa65cc01d016d062e0c585f29967187431189aa99632f0c52f8f62846309940f682310e1d321e01b820314d20bca488c9110ed519be38b866e98cb1b846328403075e3bdc58882511c5a1bfc33e4c658dca315c1298e2c95732ae44cb4c5d940a27dc3438a0a985f18a4315894492df05ec4b74bf387420f625d5c7a50ff12e7636b8a6496fb0ce47c34b7586721e4a3c4c58f0b221e24783803696a329f469c8197004e0e02582c1b105863bf46534b019f7223b2372c6e50d052a0606d8a6b866e00c416648e9801a00dc1d786ed1a11213e16588e890971bb400783a10c211cbe08181508e5b1bac1d486108e3f2e1401b46fd90a60be206cc0d900f218ec3788a3d170a00dc09c813719491bc622b845b0c210b3616682fa8497093c12586128da70da40bd89448c6331944e3459b84021a7c33e457f9d1615fa06cc0790c7628f406c81b71a91155e2ab8c5d0867009467740d981b201e431d833103a10c9622a845117a107f60fe82f883a310cc5888a6b0c25036624680790c76036436c8d490c220ea472b40d983a201e431d8a3d170a036401b86cf01b608f417a82fb02d60c94012810d18b90c9626083248aff36b44d741b5938e26d44b98959127a23544fd40d98c2606d40b580d9006d14064e689fb1ff612b2219c61519ea18421edc45508a2184203cc01501fa15fc03c8da70f4e0f6a212c2cb150103f624280fc87f311c42de40fd802a03f41fac4dd0f622c021c4c12b0b7908d62e4866c83670fe421940fd802a1c7c0d980fd0b3502165ba89ab010a27ca110c73b0efa2d44662417382e60bca0d9c1b3065e005424681b3006200d43d887df175506ce00a87b1036600543ef82bf077906ce00a8e6903662fcc75e8b9d04421bc437e86fb0d7618c4193861b0f621f7c1fa8c9f006e115436983892012142429a902b091a053c04a85bd0e5e0a9c73c816702d608d417e8b05138e213c4fd4221802a06cc5f98ebd173a005473487b10fbe0fd401b8471084a1c44133822b00460884280442588e239a41fa87b10fbe2df435c842502e614060a782f90a021cb2318c0151d7a2e743d88c2f0df6212c3189023205530be00a8bf31d7a30ba318c63109c216d2212ccdb084a003401b83b320392df65be8cde985f0054734848d0f621f7c1fa8c13006e025423882ab0c621c440dd8aa719792e7600a87b1119a005473481b317e630bc64f87b107ea1ccc156803708e208b435d86d3132e2e743438c86993f27144fc89b312e2255c46a893a990f263c4cc8991131a3c3c4cb4c2f802a301e3d887de960b2c1439d8c069827099c110822b05e5212e019884b0ddd2fce00a8bdd8f622c0a5d8c82f106e1a5a4d8c00d1a7118c62dd89b1029e041417a41b3802a1ec43ef86310afa160401b832f158606ca318c0150f6206643ef86471cd20fd4318803508e2) (ReplayFast.packedGroup 6 0xa4465384c115da1dfe0b380468eb7158c4d0409b8c861c1c4ca8d9b0986264431d8273061e1c1c1de8d9b1756293439987951d7e23ac261847f1a323d2c4cf8927132e250c4d0898d132600443ad862d106a169c0a0877f104621ac4488bbb1c1201fc040809b054e38d4412477f9136242c48c84f109e60f9c538475b915a22a444889130efa0c9c576807f1c12264a1dec3bd08fe0afc526870713262654287899e8917272c4ea850f13910ef615f8a4d0c762cbc38388e3077a133c427848b147a06dc6b143bd8e0e0afc52683bd11c5011e476804716011cbe3e4899e8dfb1eac73283130ed228a483681010df91c1e31d88fe87570ebc7d8803507550e4e31683690725123624687828db726cc1b489f8891b15b44c843ab8db208b2187c30f0c760afc49a430f8c760c3c005848d0f621c1c59782bf160a1b6c6af8ed11cb20eac1a783a90372139c00e85f1006e2b7c59546db891a1ec418786f30db51c1e240830e891b18ec46643c7933e14544c7430f8c7623347e2863b001e0c3c38087ab0f62120c025804f078e2cac01485f106f62cbc15f84e705261cbc4788322878f1ec43d5863b001e120c24688e31f8a1e9468c8f4d009e1e541e387ef0d762bb419389a10efe267c74e898e878f1ec43d5863b001e120c2468fc500a2013c025830f078e211c307872f0e0e28e2397c2cb109e1cbc65c47078a9e054c087828b1d9e3ecc27343c787161ec43d5863b001e120c24688e31f8a1e9468c8f4d009e012c3ca8033075e2cbc15f8aed078e0a4c193870705fa1a144d0877d1232245c4488ae1095a1d6c4ea4a77806a099a423c6131a923f3a36dc63b0be21b6c36c88470e020dcc1ba8037003a00a459782bf02062a042438a76950302245404adf8112051c540c071016d29de240837309cd24462a1891094e31cec6228759082203ac7b64a698e861d144ef4a51a11e00a2513c83f150927f604690308a23065401441418a22050248ac4870fae0a42471c7cb13c627bc28589c490cb160c7d548618c52286a2e8cd270b9e1a520f0c50d04d61a542e8889883af0b1403a84db1dae1cdc0eb81e10546218406046438c862c12430c25d0e5d1116222849890970f6c2034829826e1662408c7c710ca12bc25687ff00060e723f9c1b314111e261d0877786e60f722cec02915d232b21b7c36f006e0e7c3bb45998b32004c2ce4431886215423bbc46907b91ac6285855b0d611d2e0c281a903d107fe45d8e8b15c2170c0ff8bb48e0f18dc2f846b191ea23cc47e8ac7168a22bc24a8e230b4a0d6c35847058ece10ac2df46ed979a397234fc03f01ea28ba2f5c0770596136c7b080c0889f17c42278715079e33ca2c8c2931cea01dc7a0458f97161bcc3b6420b8d4a17dc0ca818d0416108c014457b8f5e397a2abc9c70eee27ea235c69f11f21c32205c1950be50bc631c88468027004c17843df86661e3a1aac943056a249a190c6ed0f15004e3d480130f2a0bc619082f118ee00da190c59118bd079e1e58616837f274447940dd8c9211ea009c0dd1052004a0bfc355075d02a644a84b08027121406e847f00260f7c0bf80a90dc21e2c235832082ff0f7c009847f03ce03740df83210dce10043c5848b08d612347cf85eb02fe1a14382870311c60ecc205872711ea2b844cf898f07a225d2205c2ad1a3a3bec727417f88021b9c019868302fe38f4246906d081511ae2008a770af6315c4088612864303740f3801319020c82205ca7120410f7e00983df0dce100453c8a3c87bf29a406e8321002506fe06e81bf00250ed606682e6802726741ef83b501ba155c0098d5308d61c8c2058999178618944cb86f91285102e4cc8995133625d44ae85c9081511ae6a983df076a03742ab80130b1e23d423f8ae1071e340423589948df30aec7ac455788fe0f7c2ab86d70df23b440db8a3c8df31b5c06e8793067611fc1c7890b15fe1c8c58d8b430c8330bc4cb45578c361c8c47a8ae10c660e3a1efc58f133d0ed623f858f03ce03746ec83330d761e3c37c86d70dba00dc54080db0c82003417d855706220ed40b4816b086e29fc77184e92012263c15682bb0e4e3dc400c88f511f60f7c56388cb17fe2ef44c6849506d2333a320c0db066e0bd22c7c1e701ba1636533857594c63202111c223041913f650a81b108763f7c53d443b83621fca21bc08919b90f5e1b4903283f71a6474041e781ba2dd20e5cd291331064653f8191005106ce3a585c317cd037652881b301ba30e423f80790dd216442c7858d04ae094c0e88ef70d06190478a40ed8a3e23d447988fd15fe2b1c5a288af187e125c25684af0b4a169c21b843a81bb11fc2c681b301ba08dc2ac83d70152072c0768d53132a26444ba899f133207ec5e181e712ba218420541fb92ea267c3a089950a3e264447a88f311fa2bfc5c28ac7168a22bc61f839903f6125a0f3c72317861c9c31282ad03cd072e0e581b287af26740d983d707161ba42c68559170a1c8c30d8f1c87af1ba42c8858f0b1a310c6818c6483971ba43d081ca83f712bc21d85a68367163c23f86df036601e461c87a50c76095c1268adf0c2e32341e58b7a836716344c8884b0b1a11fc0d980a901da156464c81fb131e0f5c3938723055a26645e1862503cf265c4a18263032606b40f343d79a0223d447988fd15fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbe419381ef132e08d44b3894d135233d449842358536157c11a429b93ba269c5c989b8846b0a6c4df823513810a6e4c6821f97262662107c927128623544c640b38a8e265c107895d131e09a4059420f930625dc5c9897883cf16cc3d587310e66077c51481010d6615340af8aa71aae1a5c10f81e70996265c4c6894312ba09a44bc88d51249079e10f81df0d361acc51d8aa7145204043d587330d2e151c6ab85b302be067439881070a9a2e0427383cb1a32165c14f820f09ce0c9c14d81e70d761e0c48c889113221c54256429f931609a44b9421f83be1a6c3598aa7145204043d587330d2e355c2d982ad0e62041c2a68a3b02be2e0410f84e7053e0f2e63b86d715ae2dc401b81390f190a7e2738547033a34642cb89970cee083e14f83a107961c4c5bd8fd10c1e083c09d816d011f023c007429f9a063f4409d829f0c2919de193829b03ce1aec33b87158716185233bc67713161fcc4eb46778cee3c620f3c1e70e25087e359854d1476057c34d85090d0a087a34bc2f506620a6c423421f899626344cb89430a8e087c34b895c843f170c10f89c08d2f18b40bd85e511862b6434b421f816625b449f871512bd02ce10f89531242170c059421f82f6087c49b89290e2b170c31688208cef1c5c5508da08b671eac46645479f3226143a689de846b1d0c35e87830cee08d20efc7ab0ece1da4086873103be00a411587150b660e1c26b83cb1ad600545e78a3c83bf1eac08680270a8e152c214881f19ba322c18e415f8f56191c355815f0e661d9c3b4810d045600a4216842918da077c40f43cf970a1d9a0afc6ab0c8e1eac38a87310ece1da42d9815f021a0e1c01483cf045e31b238ec6490e3931862e6889902c2181a5dbc543176d119e163846688631dac218876895cb3c0c77f8c609237003448d4087810e2b940074bdb82721662327c64f17b535ae3b38d6b0ed108a611482669b1f099c3874d859b0a0c6418d8ae91b1d36163d18d848a5b01c42964d8f992a38e2253c4a70ed9082e55f86a11cc62a9449c810d041536163b4876b0d6e3252205c6b708152e265c4881e9af70f147f44d498b1235226bcc45b0b31358e3d387309ab7144414844b38ac601fc2594d598d3235626a4c58b006d293e22b8137006d02a605488b293cb0b047ee49b19a9218546b19041136103f64f8849101fa279428582c51406275c68c8a4f13f62f945af89b4949f142c1628097149e0e547128b47111e191c39987950f5607845074129825604a41554d239bae1d52680c67d08aa1a0267ac8d513750cbe1978de699e729143d5854b1cc933be019906499bb036465b854e894b22ec56384a4999f157c4ca4cc1857e39e401881350376130265cc20905f132b636483290ef532662e58898991b1ea4792448389061204007837d19e9321e09485b695df17cc2f8819515dd18e631c8f58978f37b428a8bc698fb06c431f81ce98cb13846f549c3938614544f049a5925a25244d289b711aa273262fc2bd166531264cc8c398c4a250a330c8f3122623d444b866091d7137c00b88ea985f2bf44cc4c179c0e2a7c7044bff8e8e1d345f6c41713410d063dc834109312f8e19c833b1af600da5e0c6290e452ef63bc82470ef92eee01b85891e012ec62b68bec971b22144858dee970b10b448f4b758ed615246914b43928609cc4cb817b17612cb63c6845b0f1d128e2a684a31f11038e0718153021d089e18982f91782008c01382270aa23b2a582c2bf05252b961a985f0957f0c4c3b4876b154a2ba435b810120da06345e04a819ac60d5c30a4a718c56229a526c68f0612331251cc5270d1a311220cc4190929242600883c09207009c0cb48e78e92239a47fc4f708221d52478c31312f523ae23c8f2c91b338242b68d5a90d7150c63848559d26150c1198e38909f11cc48448358d5628fa3e9cabf15291f2626283a7097d1d6e4e3851f141d0b2664682c904591a560db80468ba300641f144a7885a0a5c83684a70aa115962da85bd020e053a27dcae50e490d46553810d0bee10b41a88fef00511276315872914be3a2a20bc013132507865708ac70e7e37bc3aa8495043a03d420d87db0f8a00843fb885f11b2105c24e806504f607842e88898893b000c01f8ea4882f2b1c24a841b0e7e225c1b4835d0d2a0784032803f007a22643318b5283c32b1c24a841b1b6207843da43bd9d0e2cea164c47b004e099a04dc2bf0e0e2eac04d89951b0a12145d58707013626543ad89908137026c4c78707132a2eac4d0863b077a29343998795133e09cc39d82c911022b1c44289131156242c1f3cc3f0b4a3b743ac8417043a0f9c18642c989f6264431d830f077a366c52687330f2a026c4cf873b0996159424e82c900a6245c570875905fa0a4a2b2cc7d132d0b2616487330f2a1274029877d064e2bb465384c112062e3458044fb949a267c5d589a10c761c1c1de87330f2a026c27d8995012e1cec3e4890b120a243c4428913115e2a7442a8b17048e263c2b285a70fa6125a3e4c63b061e0ef43998795013613ec427908b18860e2c4c6899717c6263a27dc707132a18ec18783bd1756293439987950136267c1398927132e26844c7873b0f92169c27d8d8f1216246476e875907ce20963488f6c9047328c01b47c99152244c4558ae10e761d6458b82fd064e) (ReplayFast.packedGroup 6 0x267446e814e8a8b01cc2a2837d09511fce00b8a168a07267c2818cba8f772d441a98d388f6f3bfc19d8bba8dd31e9c3c7878d0dd235223d5c9010ea90f466ba83d1131d1d6e3ad89f08ba7174c62389888f073474697474d9ade1c9a398cc230e4d09d628a83671bda09d45c6471586e62fca389c0370dc620e2384c4c510c91bf63158f2081db23cc0768913177903c607880f90b4d1bde38d8395111e231c5cd8a9909622cec303856f008609143ff46e580ea41a2365c4f309e203a41a18a2e82db2ea40b646b7922e1df20e8c13903a11a5e28583690c5a2e42326c075184118c626b8b4c8c1f27a440989f08b67130c56245839fa2185a2bac46f07c1133e321807888ef11dc00980591651132e4cd8743134111de02c834886431e3c58a83211fe90d2667e8349140d10967be854d0d6e399a0a7c14f1f8e0b14212816300391096267847d09120b144fe414f829e31ac23e807b1f8e12144ca898f00b226844cf8d8300b22574471899305ae0164590854f11c63d2c4408ac7110a215c455890b09e213cc2d383ad1fe61d641f280c3027a1a1417e8e77021e0be436581691645053e5608655029e160c2c38ac308fa1214244848707f2016485a8fd70505053e0a7863b1581053e3d8814e87f3249c4ae82af1285053e02c847d098e1cd41618731090e109425f809307f2191c15684851f8e053c011819d18aa0a0a0a7c14f118a16f423b855487f3131c3dd84c70996053c1fc44cb820e0fe2212c3b1089600cc2b243bf8b2629821d6c90115790d263a489e285af263c5d289268507263c493895d05ae264a130cf29075a2f42129c0530cf1092e2af844283bf267c623898f132a2c8414141c187da3dea079c253069205fc372405980b203cc0afc47d131d016607985b300b2194c31d86550c36057c3d581c11cd21bf473284cb137625844de89a31372251c4df89b70ab638940bd85c1072a30cc44786bb117609846b5802714da10a438882670492316433f8708838325d4079898f0b66264c02c863b1332057c02c863b0e9a0efc0e089910f56186c0ef8c770166092c14d8a630ab22e6c44a89970b82257413488b284970e5408d833b0d761b4453390090ab230ca059caf3190202ca0efc15f077e07044c889a11d62223c4cb85c1073625720e0c7ab1f2903f66e9892081e703cc02c87ab18ee109407987ab18ee070407e83bf18f612442d980590ca618ec32a861b02be15646a484e7161e092c1e541c181fa0efc0798c7b09220164329863b0caa186c0af87ab1cd21bf42ba83cb07be0ccc2ac878d0d762dca07ec0f30f5603f41df80f318f612442d980590c7619540af87ab03be1f7c2ba860f0d36151c0e0460f8b661eac3b48c931ad507060e089908aeb16cc02c863b02be1eac8048c710d361b446b8867a838331dc30d8999072a15d435d878b0ab22f9c0e0896904d226022bac61b186a1564212c5751bf9077e079849103bd0efe02c86531319077e3d58b3f1f1e0b2c2128c7b0b66016432a8c770eca099c6b584290e221b7414d8c83086d03f61ef82c506660a9409b8fa881e70164329898d0b66264c24880f300b218ec32a815f0f5603f40ef82bf161e3b7c3268b0102ce12dc54841df81fa03cc24880590ca61eac5878bcd09cd03f602c863b0f5603cc5fb81df0b66186c3ef8d1901fa0efc285860f13210efe4f489cb0b820e545f28bb10a12398c4f541df82be265a079c15f132e016432a894309221eac0798acd03bd03ce2d980590c7619540af87ab01e60efc4d040f393b627244a589dd12ca0da446a817b125e03cc3ef88b91a323a121dfc0590c7616cc329865502be1eac1df8e691cca3464284899706d212544408887168a2964318860f139e2fe44b1460f97ca26621dfc0590c7616cc32a861b02be1eac4c8856d132e07044cc424b916e265c0e0cb9b1126232c436888f11760e541b485c10c1e2c741df8a850382092a33bd0090a8e2262318c94512922e6c4a84615844a2902307c5c1072a2f945f3850918e2151a2d9c0590c76165e23f807889971eac6798b8a879726944b1429f95e602cc63b8c8084972504134893e846b12144c941df924e257446a898e80b31eac3998cb703be01643b582fd1f1e399434d815f055a250c4ae899702f6266c4ba85c313a220dc62841e79fa22dac01b40b394ba3524533405983be1acc3d580b30dee01643c6824d1606099a0dacd9512d1016665b80b303be1acc133824b00b102ce3d58733058602ca08dc78d02721e2a059c5b30f561ccc0af81df0d361acc5c081e7016631ec08d81b5191e08d414dc0370b321b7c53242358d66153434d9009055a28a40808a3b17022a9c284868516320cec2a38a670f1a156435d86f5133208d414d829f12f108d64b4823513010a7e2a3829b12b625044bf897d124a2fec45f83b8853700644c8823512da24fc4b286211aba30cc45c838b0f6e322211ac269168506d63d580b318f61cc439981df0d6615340af869b1702358208dcceb14c502ce0f3805983be1a6c0af90090b661eac3988733055a1acc2a68a29020228ec5c08aa70a121a146ab80b309960164534895d00b2265c4cc89431a322fec45c8a89168a215c4178b6d04d609b44c884ad095e2a1c6d9811b09e624ba02cc97312b227ec50180590c6102ce0da80b305ea)) (q (ReplayFast.packedGroup 6 0x268405586470f4a1f343998d57055a26545838a8d02de35641348ae10e820c0c3a789430e5e266c493875d0d1a2a4c0d38d811b811fe60f7816b184e0b822edc16f0be5077e0ef85db0ff2204c4cb47f98bb6077c3d884d3160e2f744a188ef055e34da2edc99515c21e6418182d11576264c23f81de805700ac06641df8bb61dc4570874f04e60b443fc81de89bb1374270898d1ba6249a3fcc98f00f22c1c18182690f621fe463282ad172a249a2edcae10e820c0c3a780e31326263c3ae85db0a2a265c57083030e821d743428ac70c8e296c2f845db8d0e1a443498849160e1d041818269073614342e285db018a07e46dc8f2696471ec40cc4b018f3a2aea0aec5db02b92bd628d84fa95e73b846fd8b32959b12040374ac583260bf485d4abd84f6125a550c5c714e709bc41741cda13a073415242ff8d1a0bfa50ec691143a29ca2e9cf4b01b2174a239c47306f60f8a547ce3d006a2aca53eca9b0d4222242f88ab306f60dcc01a8e3d08a920f602c8b208e6f0e5441e8b071196091439b44338902332410484551a0210ca22ac67d0d0211542024433886629b67eb82f29447020c0408a2294d30e2c524464d8c9a3cca530c8290555297e5f18fc08c9b0df466481670be9185616286148bd70e2c666444591762b1c22285e685970b2c26d85eb0c99287650e8c4494bb18d42f84a418d9e19f251dc3091b1a20fa51ac62511ce2f5a4fec55b0ac62fb24edc067000228d2490c56b0ade1faa453c653165d21f61ca898c8f4f376c78f870e8c33186415586eb19011d7e8408f84894f10943d3854d0a721d7c0ca84a70bed1e9e3558eca8eff156c6a08e048ea7143c6df46fb804e1ad477843899a921d4a055c77f01561e9c6b1887d0f1e096c36e86fb071200da43ec77f0dbe3522423c25b20f91dfe3d386e98f1631d46a4464f87f20a0a055c0ab06720cec01b8d490f4e29821c2c64f12b902ae1c280aa829f3c743c840ab8dd2266c05589fd133102ae02c84d309c2004c51d85fb142e17242d084d309c213743748477015606f402c8975002621f430d8647029e211c2608aed0efe3b7a423cc9f12ca25844af89691a1614545c9414f8b9206f4139826902aa327c44c88b9114e276c4998847135502ae02c897509c2134c3d3801314761f3402c8957128e24840a78a4102aa02aa520c93f0e663b7c2608aed0c8e1dfa51dc2ad057e0a0a50bc4c713210e163d383850cc127f63d3896d9f0e1982192ce2f199239dc10483251fae00dc4378ca48eeb40244f98775135627ec4b689e6908f004446388468c0714540f040bd802e1d2c23c84df189a0f8c1a7806b0af202f2122c607048a180a08ac2bd159503c60998c0080db01b405e40cb8ab6143c47a88f311fa2b845a288af0eb2087444b84af01e2169c44c84f3022a010c3ed82db01950bfe34784431c1e0bfc5e549e38a82397a4efc4791e45149628d8cd686431e94190844d0a4927763d489c998fe35243c549b985fa371a4d3c3691c21185e31f861691a31e5c46849a599662bd24c5c63b0f4a2df436b8b9d15ce1c2c19d844d006d2616160808d1f45185e0d8861692fb15dc757496d877a27323c8cd490f21256e4ad812f0011256e026812f0015254e1328f228d8f2cc43638de490d71ebc435494b9dfa0a8a4a4c72315c63282497c6c7156d24562ee8d4c91bb125c24a8db1170523362298bda918b0afc1518a91026a3cea45bc135012922ce2698dea9157135c698419782ce065a434c08100ae219624c8eef013d21762708b58908f2d9439b4837898e1f5a409c4d30faf191c54747a38a1e1e8a3e6c7a516051e8e2ad8c0b1c491cde1ca8869111e12c454c808307811a9632987328073222401c461589b61cda14fc7a3053d152630a85490a8f1a942a346159312174c00989008a9318544c587a30a9118563d7869b1c16346a2a4c6d118e2152464a861516e91f261b6885d08c91eee3148bc114be3222398cd0d0e130634664408b8b0e022c3e443678a52017c1b346ff8e4e23d457085270e62106c62246ed97e22dbc40e45698ad204642d346e18ad23a520f0cac703c237b2352c013206d19866a4878e87a31d3c1e8458d8e8619822bdccc90f7512262e48bb087471d1c656424f849e362a18fc5430af50386376860c81a71b8433d400f81a6003a06bc0d7001d0246048800e80d301a4007405180a2003a025c04b001d013e027800e8017002c07040098012038204ac009012906fe4ab87cd1365053e4a58515128d038e1e3899280f711f42448fc7090e163415382a51a7e1f5c1998f2918e601ec726891500fa1bfc53183c880fb0e8c26684be80f73f1c2c682a702d60a94794807b01c60cec2448333035206dc23e814f00fa32340a881bf016e02ec266801c837f266c4ce81bf0f2a0efa0dfc3f913321c9c2e481be81c71a94680407b8b1a0a9419d848900260ccc1538fc71a7e31cc79484870fae11f4012831f05221bfc38483a3097e133403d80e314c6153a37fca7d070217dc37f83be863f16341538fc71a7e31cc1528f290666122424387d702120a54531831e829f2fd40a7458d9f8e122400980930b1a0ccc771816b1ebe32f22c6c8131f8e11f40468eeb01260234561858d1bea1e4a2c6c47d0672249c4ae82b3002616341414813896e3f1c23e808d1dd6) (q (ReplayFast.packedGroup 6 0xa4a4edd02f201927661ca8488838307cc0f881c093871e942f7485f8042217a4b2c4d31f2101be0378cc11e75229e26b88a690e70df455542c98f4a2994164844d04591d8e1048cc887e721cc1f944498a9615343b18448920301dc514876c8947128c66448e1806a1b746c748b783263732458c075057a3ebc664487390e62882455ccc908fa1eb60db8a8088f701d43d64387903e0e1c53b847a90170dfc405430f931a25744a18627061e2662444c38b0fdd213615d8b0c908b1ef449046fb8c961bea40ccb611fa23c7401b48158c923712406c4d9095110d60c982bb086a39d2405c6ad0bf11fe6226870e8fef3dc461447e39a161d523efca0b176a27da3e2c68f0d1a1f6a3e1c9ed13a640042ad801313c1178e66189be84370da454285e3043642a23e0c96312ca3ac44af47b7932a27f44c847918c8e2cac57743d187a21d523a1c95513ee27fc4588a048e830a9c45b82a28de71b4477f87b70f2112de54884c10fbe22da08dc11b107a059c0c284b708fa3e5c00e82cb0dbf2a44260833b012912de08d883d00261e540b3848f152212dc587411b8f2a059c842888d1f2a004c08d848f0dba1b7c70b803682371e54842888d1f2a004c3c5811b091e12e41df8c6e8d430c4c47084308d0726644cb89431162266a1ecc65707b119de7d380288ccb24043ac464d9b563db2076c79b0e7603b22e5cd0b197516b65f182a28b17018455644858f1a1e2c8078c7282c70b040b144358d5a3392210c193127217e2208c73f0f32143c65d875909e213cc10e841101d6395212dc63d16f6093457340f399de0cf412d80f287f706c47e082bb1df9035e104820101ae033c1fd802885371e3c3c583370dba0a6a1dac5271a750e267e381670be50b863d489dd18fe1b741c4400f801e00a215cc8f515f90a1e3148728842b1d0c3be41f998e635e20e8c6511eb106be76b81851991057615f8e70829318dc455864d0de6334207dc62b0e5102be34c8a40814b2a6c052840b0d4217c44448a7d084241542a687ec814b029405740cd844a3252051c795033101561ad84a8805705244d08149034e2b843a08d1500aa06f40668ca10055015602a8ae10e820c0c0d381491a2a1d6458382731a3a028c07d40cd95c21d0418181a7029234543ac81bd0056146c6a9899280572b840d381491a2a3b4c3a083030eb210740158269019903ee21a874104d200ac57083030eb23b4c20e80cd82ba2262051c02b15c21e5c769821b0e820c0c3ac841d160e03ec158843501463952015c149034e34540154067801a391c254403d816e02ec26f801c80572c1c1348303050e31444248ae10e823b4c3ac841d01ee00ac2ea81af0f8a395440787f700aa0acc44c866505c20b9c08e803d00ce0332051cae11da6069c424874104d2226405186650b5906be583826906060a1c57087410eb203dc7698c510292069c4248215109a0b9c08e803d03a214545b380cd101a21140fc81af141907e6583826906060a1c57087410eb203dc4248ed3042a0b9c01e884d023a074428a80cd10161a3c628814904e6347424887410e9e2684071899b090a31f440a8991169226620e8cb0704d20c0c3a0884900563144156827300aa34740e8898e835f028c15c4055834e2672015cb0704d20c0c1438ae10e821d6407b8ed3083a31440d3889900560acc02a89f71a4e2062015c74104d222645708ed31a1619745838303050e1d6407b841d18a205240d3884904e600ac4fb89fb1caa08544268d1d18fa0b9c4f9803d0b9a172c3e087c3101e1fdc41581af00cf37bc033402b95c21d04181875901ee3b4c20e884904d215c428687c50fc6203c3fb882b13b607e428a802a83a333240c387f91ff900ae570874119423b4c424826900b62264066811d005506be194832b003e0ed2015c5ad166e00ac00f41498e8209a43418899029226642e485c113361a644cb41498d06162c0ef8b07029216246a481af03be1ea457341af835e0744319894301f6265a0a4c1df05a209a43418ae106061d04342875d0292378a2c5c2d104d2069c0ef8ae106061d04342875d02921ea400989c313b219dc2c5878a93b327fc4ec8a0511321a642e089f68cef077c3d486770b122c5233bc1a7006e06bc4aa86770e3e332233bc1a7160e18cc4fb8d4f11dd052628487a900261b4436b86dd0dbe1bd46a480370b76052459586768d072a3436b8b430d052a360ef87a90dd11a0e0ef830304d2266c3d486d10e822124341867c93b337c44ff41df8026069c570874106061d3c0ef89e113b21e74397875883bf069c3a7908503bd1a0e0f78bfd05c1077e570830305a22aec4ca41a78e82077c5708a8d034e0c0c3ae8d0b0d0a2ca20efc1df08fa2cec54680ab15261a0c67d86d7168709a46f8899896772a340558a930d062cec3ca81a704d20b44532878d0272166401a844d0f9a08b431d86768d072cec3ca8a8d0156077c4248b4f0da21e3419381390b5a07bc23e859908a61a0a594c1df10922ca259dca8d03be069c4248ae11da61a145948d0a82bb086c7e6815c965302ac3d28b4f0da21e3419381390b5a07bc33f845308fa0a6a0efc1df13422a4c0d3884915c21d04181874f0156238c3ae8c110d0a342c3ca86d10f1a0c9c2d681ef0cf9069e0d38a9380262a360ef89a094b71bc40e841a783be) (ReplayFast.packedGroup 6 0xb40af40a380f226544cc89430c4e00b44c7899b0b921af41de8170810700b46a94079815626844cc803909a6168440987b116060fd44cb87351a6e250c4c68085055a00442e0847d08fe33244c889930ada0e5439b8489199a2d54477899b112622e44ba8209119605b2023ca9f199900e64c7802d8e9e124408c80ab0ba60b5c01c802d1a1626344cb899b0b860da4190894304fe0eb4316895d11822964569890d008e01e40414047823202ac023802d064209fc4ae89970072266c16b898d1a16250c1d688c115a6137452c890d11862b6431683690b861e543a784910ba618ec39c82ad11de25d406c808381c6208424d827b0eb900b608c88370072046405589a1008e1e5416b874f0922174c4c6899b13221f5c32384e10e66249c15681f70e0e257403080a3128626c4008819f1a6a06dc1ad8b51175a2194434833f069e2204443888b0106357c4898b4510ae2bac40386bb10022de401682d101b2264c071856d091a13c4279885107d2039c11c8177038d00b608c80ab1342011c3a7879505ae263401c899b13221f5c270892703ee1c1c4ae8647014626c469a835b175a222c56c8975040a09a401640a38146011a0fbc49100f226644c980e3072a27642b68b470c4e01841c2894280730b5c08c828303ee02ac4d0820f092200e44c98515131a26444cc879f0ada0e541ad8a48850707dc41b8118841f0b5c0fb8119008e1e5455484c7041e31f431a89b1036e15ea107c707023107de0fb820f04ff046416b874f092226344cb89430e0e0da431680791332038c2e08c4f02de09fa0bfc3db02fd07de32182c3023202ac4d080470f2a0b5c32a898d132e266439c8f13142d02563ca8c8a808f0a0c08c87b10bde025408c82830f6221746458707092207dc263827f057e10f454884b7008d07de1418f910231025614181190f6202542638b0e812b00c401a811905061ec442e8c8b09220afc0fb8095008d0ee633e8f1f0e210b560a58089017d0a0e141820f932e257408c87b116060b5416b820e875b0da43168c8885ab301c08c42838c8e0464560811911a62c8c16a83f912ba264c28a874f0922046405585d313420a0c49389910ada2e944278880850712443a782d105050b5616b8491023201e406c863512ea0c8410288d3075a26c469a835b1286257413482d5124d0eb608c849100f218d4560432197ba046216bc3f5023109864ba87a503c331fc1df8c628233098416281e117560462130c1e102320b5c25e84910232078416b82610c86004c1908dd907710c863758fad1e523f22130c3211e521bac1304321857e190c57684c100f61a52130c2611f8d0b5e0f08119132a147c24882d70642004c4c9873f0eaa1a144c5432180261d3c3ca86d70c76026c6258bab09ce1964156822d06420a0a16bc49103c2265428f890b110a0b5c04d895c83c304643d283ad057e0ab408c84cf0922004c3a781e0875b0eb4267849108821a9427344cf8882138c267898c8b472b8432744cf8b46046426789968b470eb43db81190026264c39f89950a3e175452b8881110a215c48584f301e225d432782db0b462662327c7a50026264c39f875d0d0a342c5a786d11199133e16287a51561110608c80f102321e94587801309221d3c3e68d1f0c9d0eb608c87a507590ee6248874f0c9d0eb66338118869709a4078897483c30a0c078c7a501e20f7a027c77d0ef20c9c35d8f2b1a221a643cf867d14320144103804f180104664ca89a10f32124408c899300f2036404d8975099e090208cc99513421e643a784910ba6147c276855f02320b440f0891310ae1df43bc8bbd19a613c4279844101920b7c510882f0cce0d2c5e485cd0f7107864ca89a10f321d3c24885d30a3e22044828759075a0bf40f04119932a26842af87990e9e12442e9851f109e2204482875905fa04644ae81e1857e228a08cc9950a3e26844828edd0f321d3c24885d30eb2087445488810abe0ee416b8cd9058a2d7c4c68ea903c2169c48b81191a95213e48988570efa213c3bc411d8abe244c42b877d177a3b64279811d10a1213e5de84f109e604742208850807301e406c80388ffb018430140398d3200e482a8a5c8ec301644cf40fd81fa25120ccc8cf105e19ac336826f07de0fa40f88a2e805b00b40cc89428e0b245c44b8919110a145c24b80e909e51b9e0d482e48d5f27144718a56896723143fe419b858612ac3a08f2f03d2066c54884c1064e12ca2c5cdcb0fb510e621c8cb4853702ac078829a887b059c0dd429580262f1414a8109079210f41918e6f0dce08947728680859302ac36b8b9d141a0b222bac7a515cd120635686ae80731a6401c43d587aa12a2234c0ff12b5016e02d8a3088571f9c3e2416d97a60e5435d8b1d0cfa067c0b640b18ec2150c084823300521c1421585b5025a12047df85b5025a0424014807501620c7442789c914f633fa1d2c795171642121b8c3a50ae9049e093812f017d01b600b82c108d200a477a83711e5e06a42bc806c88d30de423483e284b7344c4148599025a02fa05ec657017908b631e86d704b608b2157c2af0b1509fe15f87b10e0e259442e8ede842f1e6413f40f18666316410b813701e123363c688cd0cf5283601a80310b3127ce02b8e3493c3398c44686d10d36291c211ca2d084619ea18dc10b0636)))) (q (q (ReplayFast.packedGroup 6 0x1644cf80a3002b075c01c801500b216cc24f4039802a0a5408d8477013600e403789a1010a359c48c8bef0caa21340cd8990810b01e43db406f8a42005201cc095002b026c14a84c700b2267c23f80150026264c287803900f20afc4e1806f07aa059c5e282fd0b46223c1658998802b026c14a8273002a0c3c04240158136046c14a8059133e131c4d08079107a0afc02784770f6e359c48b891917de266c25b89990d7a12cc00a89db0d52067c3ba8a9109822314219815d1c5633bc58288291eae0f242038506896f186c32386a920350a5645384b6823712dc453805903ae026c03c804f098e130c41e8521057e270c037811b0529130e26381d70136013c2618521057e270c03783d502ce0a52261c4c70985066e00d847f133226344cb83950c3e33840cd44c3933e01e43db809b134209cc23f89990b2e264c2878991131a38944488260896711fc4c9809b1332246444882cb932238944c641d7859601e40eb84b6859701644cf82cb0071070633681c10cd50b2631d82c880df23b40378e7887ab2a4436f84b28597185426d8079009e0b2c03a86e5003a2c147ab83d488ff265403cc0790ec1088e0b48222886701dc3c843bd8d0a0f9469140f1931e142c4ca40a381462572027c4b708fe03c4027432582d60eb465e404f809e1d82041c9eb13d2272c2e490b6809f013c03c8325096e0b44041847d13261edc685874f1342418c3a284cf120a244c3bc84d30c1d020e3a784b7010610cc25b874f00f2268483189930e8a1a142678905122611f425b874f1342418c3db8b691991020e25b82bf01061a747398590810712dc3b18d011fae0ef4576404f80f20c9425b8083009e2652041c64711ca135c7cd847d10e5013e25b8647064a013c2618b2f01062572027c4b70c8e013c15f89351991013e19289a11326157c3a7807920c6020c4c9874512d6013c54f87c0864b0c9425b80730c6a22aa192c993134201e4192874f20c6133c48282d1098e1edc4ca84d38e8a143c42744cf99762652263c47d096d0c9625b8685064a342a03cc7b1096e134c587895d116601e2078c3330aea03c2023c0471c0d12de02c849f8072267a1f3cd1119561a641f3867b001e0bd224dc6fb19c512360468fc7194a3f645e84487945a14b45284483857a28b42968d5a80fb317c794808d0b2601f2026c487009911a62ee903288c30af4199852d1632256c1524455848a1b3458f42018eda0bcc100854c841f1b443d0820f0f19110647a88f315c2244c3ee8778887f090c428403b80761ee2218c5230d1a30a2215c68f060a241a20fc8311bb2081c63944118f362a52207cafd0c3a0ab45ab902e801303fc00443f9826629aa1fac6d71bb10fa623c84c50ac90f9e739837f0e1217da1edc7e70faa0f021e9c4790f5208b21dfc2bd15ee01246f943bd94da0eb623482fa874f3aac22a423f88f2192438540d792fa372c51087790ef608fc1bb400f840e080406b803707ee2b3c00743778cda19bc2e7840f087e0ddc1f8438580561ada1bec691146d0d2e28f8c1d0cc90d262e086c70dd9045e26c8657022d09de442885904ee125a19ac701103d03d607a830c864311a417942d7904e299a0fbc3330dba35e4414813303ed0a6e2e687bc832f1e5c39388f30e762be437f881c82933f44768407380e6120c1be852f0c6e17d414d81971e6633c445a847f164a1a1416b86ab0d9e05244208349064212a42a08aa72146402c53689870f062622190c4d9059d01ce241837d0a5e18dc2fa829b032e3ccc592849f06fa2cac37a80730ba10b5e31b894b058b06dc66442c385423bf214dc37d199206342fa4283826e321a0ccc749113209c40cc40a1814210aa13fc5c1163a09143df413f8a3204fa130c73b115a242c48c83e684733ca4113c3d314c5083e19b8335006e1b7434d8a6308a619fc1758768834f223400990850f2a27840d341f78b2a3a8c15541c795ae1b5c573861708ae3ca20d3c31308621a84836810102d2089a0bbcf8f00262afc1898a4708621d94350906d058e214a0b6c7951f29058e1568f5906a904fe39f889b121623fa057c0af0d9e1e9a08ec3a70c7a2f3c7e341198c920df426884790906174208bc06d1a5600da073c3e90a2613c2071c1631f8d036647e88af11e6244c2b440ab86d21eea051c0a301562642051c02d131e1d3c03c80831f2e18c4156899913421cec590865309ae0edc4ca84ab13fa028c59382c51f36250c4938873132e1704310817b01b2246448b891d117a20ec5f78ae1115e107c02e8b6d05ba085c14440d993fa26645988bbd0efa214423f89930e5e1b8408e88a881471d3c5908273164e0902041c0a30106264a051c0d913421cec03c874f164200b44c780a3098626443db84db124e26344cc89951c4a1e8c2b38b49111e224409f81a712322ef442840d9805a263c05184c3132201e44c68999132a004c3d289931c4a223c0ef829b12e9028e4c6899900f2265459389430146004c3d28edb13261cd44cb873f055a05ec06c86831172230c5a28ad91c4a23bc130899081b31e9476d8997169e156457289990b8226441ca834b17cd028e5938943131a266403c89950e9e2684590873b0106264c397855f0146197405589911c4a1e8c2b3888f1126224408b8ae1112e232c45687530eb210445b684608157) (ReplayFast.packedGroup 6 0x2b3205cc75f05fa2b2c10240518cae3422025c657002e137c73e400f808a02e419980150172012c02886d10d323b2433d800f01d6046c5f485f70c92192c00e82f705ea0a2c188828f18420f9c272411b81721b4434c867b00262acc2298dd881ff1edc278404b8da21a6405c8ec91992005436886990cf602e4107908500a23b2400782070026153c07f8793066e0bac01b815307fe0fdc025810f074d03fe05c820f0026238c05180230da21a6433d83e51326156422984f11566226c0be8be881731b4434c867b00a2004c05c86490be62a3c5f440b98da21a6433d8051013a33b430d86d10d3219ec07580b9013a008c1f280511cb61e543d087b70146004c4c9872311ea23cc44b8b4509e2004c4c9848b1e12143c4f48b9b135103ae36880eb0f260ccc36880eb0f26331c34c867b00a238f42f985f70c9211f482a40eb8d321b4424287a10f2a008c33d80510026264c32e855918e6164c103824f156603ac3248be881d70f9404e870f0c361c8c47a88fd15c2225c457899f0146175405f875f0f5613d44ca821d01d616944c684631ca902fe287899481731fbc319817e80a31a6452140458f521bca005cd0b099d00261998013001200c402282ab1a7e094417982fb00a203fc0054009801202e460683df026e35240fc40b9802a0ccc09782f505fa002400980bf023605740f783250186028c3ca8183141627dc62e895502e61d5c35d890b1bb222f46a48c73105202e43a1909712dd060e0098333001202fc1928ee3025e0bd43ca82fd055a030c0518426825f004c1998009017e0c9477182ad023605740b4807f018604bc8038f750dba3764606855918e61e5424780231afe05c44798b45095d05760c1815d1631060e1998ec705822b0c1ef87951bb21aec1568013023607bc06180a305fa109c0b9c0151416281453789f682bb0ccc76382c1158637640098325023605a409786dd200d02fe166815d06410026004833301860a9415d82ab035205cc0ec81dd05c202fc2ca8c7303ee1fe42cc41738d72336c0b940bf802a0b848428333054a0aac0d882ad0186004c4c98dd90dba02fc68584cf12162bfc3938022817f27e405f8a00804700544ce4009802a0ccc15282ad0556067c06180131326008c0dd900902d632f400482fb05fa04cc1708dd907be1aec3ca8183140a27dc4ff89550fbe1884464890a830740246bf8f7111ea23ec57088cb0c0a28042e589e880470ccc0098ca5059a0144011820d05e603fc0c140238666329400980230307002c1fc83f48187011419982ab018632f44188251041a009c01183330556060c0ee819081870ccc02282ab018605ac12882ef0599030e19982fb01fe0114155899f1656030c0cd81d118e637f41c441d1808a34fc7e3419b85c20ccc155819b030609645068dd883370ccc17d82ab0026059c00481331bfa17ca0c1c1bb0dae1fbc6ec84570b2a00da061c01501fe2cac17080c305fa0ccc15282ab014607740d481d30bf242141ad8fc71992004c4c987cb0eb2242c482888510ae125469984f2808b0ccc0098045075a0bca022c0450666004c0ae82551bb2277425c8a0c82bb0b34106802312b5011619980130236080c022411b90de0022022c1ef05c2011208bcb1900923a82022c1171bb201140498fa4808b267c08b8dd907be1e540098333064a3b8c156815700fe028c022872711ea23cc57087e9168a0574245811a82bb1aec03f8013132612bc70289eb023613bc33a85c90dae27a208dc75905fa2c6436e812f006d011600a8013132628144e98d170f8627b4257888f1122225c7db84f309e21a3c3318899187e01145c74117802a004c19983251dc60ab403f8559026e31cc6bc8c0d0f2a267439388f3168a041e257899080130bcc00482fa817f005435d8a0b0a760a941558795055a060a051c0a313261cfc4cf40a38026267c39d89a081371d1427c4095802e195c160801308f2137c6a482d50b7a16d41f18107085a045c2aa40858dae1ba2023c495092e017c2d84039802a186c4ce8625128634ac00b832709be133426c8037007225d4199860d134211bc4ca87b71322263c30d8047071617fc1ee878106b6246444290b90d560212023c9a1008e2d2c4c98a750995021630d838b0bfe0f743c0835b06f6246452288850eda142424a4039802a0b040e8895d0c3634ac26f899509b2263c4ce82d1067a00e402c8afb133d01e600a84cd1322137c4ca87b7133a186c160804f133207444ae803300f20c9c7948331134218344ba8747169617fc2fe83c280f30b04152406f802e013c0718d2b00de02140d480791a1e02fc01981471cfa11d40c84079811201e2042c01703d20aa44f2818700f300dc657857880df34ac00b825d006e343c2378ef505420f841a781e9030e15e2027c1b1129500e61568d1d009e2664311898d0c3a265c009899500b2267c397803880b31e845ec404f8c3613f40d889970c5216b44c640398026264c30d89951a3a0ab430e8623132e263407180171a5626443db803905fa08141998b190daa28cc09982a50b32293c22687770af100e6311898d0e7e1c8415687591806242c09e88911c4638142fe807f04ee02fc26c898e805b0c4c253401580b2267c016898f007200543d2863b1f2e361c3e682c8802b013c4ba801500f220f412086430073)) (q (ReplayFast.packedGroup 6 0x3aa041c137010502be34c80ae816302c474942cb8e2e28ea164c3ab07650afe0cd838e8553151c6b342278f42089a150c4ed0d5d0a5639e843084f71cf4215406d89b201b20dfc1bf01d509de3cb86fe8027004c230427588261f2212dc2b516ed0966324843484ab0af457940bd857a02f2112c74511b1083e39180ea841b0af424342078c7a0dc2101c64514bd07e615d874a83df13642a241eb8c6e1c520f4c6d91de5077e3228be283bb18dc3c441d98cae34aa0ebc3b7134904de1768136835b3dbc0754191869e35ea0a9cd1d02a5042e68e8107055a34744ae82b3124e02247d14069802e137c16a8068820f3f4471440698362005c08540399a3a257401c8999020e06c4159892718fa38a44c286d71fa226443db89a1099627940348191133d041e3ca8183038e074201cc95d0072263408387950306074463b80131326003c16b8c73133615644c887490b920e540348be71af209a46068974820f257415989271a3a041c0a3c0e31321041e083803901662632093c00f0011041e4ae82b3124e347407187b680df141c4c940399a3a195c68e895d0566249c0718127035a06a401c807f011200dc150857900de1e5459681d080df0e7c00b846f07ba041c1b98059912a265c47e8bc2807317ec037895d1a3a016409381a908de0acc49380e31322005c15680330f6e051c00b8d0f17861c8c4cb80390549051e15680331a1e13640a340599a3a25741598927002e1e540c181d10e42004c4c9800f0dba0b5c02c846f133640246068457132e1c2c1ee874912ea1a141ad8269103501be68e8127035a2574159892701c6264401b806f00d2060a037c1271a3a06b401b8d1d024e06a44ae82b3124e038c3db8991132a0ab4034899f00de23d401581d700f30cc44ba406f97861c8c4cb807900dd075e4cf80a315c2225c0158975147a264c3978759137213ca0c8c32706620e144ba4147931e23d44798ac7168a12b41c583dd06b61254078813d947a264a093c95d0566249c1568d1d054e34ac00b81e902de038c03f8089006e11bc083888f112a22ec47e8127132e18742e08bc30bca1e540e886850dba1c2a093c017030e15e41cf8776820f1edc083410b8c8a07ac41140699a3a0ab41598927011201a47d1899880d30acc493808900660ab40348f29054901a62fd82b3124e022425587b7132a00c468e82ad13420744059898d00a213644c78069132e17045e18c0911ea23cc4c9839b122625d420881d7133502ce60783951add01a62fd808909561edc24880691232224457f8b9b0e46263403c805080d3192c4ca84ab0822266c54d8be9030e01a467183750d763e74722899280d3192c54d818717d21aac0448191028e01a43f8817316c62914085876c80d30dcc0348cbe80a3195c6958017016607644ca80e303a201bc4c8825b0f6e265c5e188f311fa2d14457805108be11bc2d58037027a022412e81270275014600b865700a20f84019838b182a343a0ecc6571a56005c16a8479189a1ebc01b845908ae1c2c69682310b6a1a6c5c040b38cae34ac00b80b301c6096c16b41d78d363b0401b83310549025632b8d2b0f5202520d3c7470ef9005600a81a683a700541d241d1802a22320cdc0152105060e00a908482ff00547a2417d802a353a0b9c01509c9057600a82ce82a700544aa4137802a27b2097c01509d103fe00a87b281d7005450540d3802a274a022c537008902e6570801313260814580897f03be259a022c9ef13aa26cc711889511fa2f044fc400f802a0114007899c808b1a6c52387a118e2011410786d1021a0c7411286a6808b1a6c3d086d10ed2108c731400f81721b4400785591bb1003e00a86d10172003c00980eb0e5e0114842899f0146264c09b8cc8801f005407f801301d61cbc0229085133e003c4cb80a31326263c097898d02a6266458987b701a5054e2e0861d065a1d7c13d827481a700540078997008a421400980eb0e5e263c097898d1626034a097c6290a09034e00a80eb131e004c07f872f008a42144cf800f132e028c368899302a61a1434980d307ca13c444d88850cbe237207fc015002603ac3978045210a267c007899701720b4405186d1132603fc4cc812f0f6e04dc664898f02a61a1434880d307ca13c444d889d110a243c326875882a726444cf8fb70a06223c1b48e23131a0e2c681413794f20ef4764412f962626345e088f5158e295c0af40ff802a004c3979085133e0b4405189930c3a03fc20f82fd0ebd03fe30e87b70ebe2f0c47a8aff1f6e30fc41240eb808a265205cc015001e028c0228013132a265c4cf908512ea1cbc05c80ff01d623d4479898f158e2a84612834b092e0ed42ec8363060a1a7a05cc00f008a02e44cc89970c3618ac0e781b1128503ae00780450172266407580ff802a0114842872281d700544cf8013008a265439790850146264c47a8ae1112e32ec34280d307ca004c4c9847d01fd02e600a8013132a1cbc842899f132e028c30e85c112ea265400989930ee21974075898f01721c9427d8c2911ea23ec4798307060a1a4444b889911962a843ed827105b6236c3da84f7068e0fac22a40b98c3a02e208dce2502e103ae30e85c10e4630941a5832d11ea0dac1b182d905b60b4c42482e881730ab405c892705660ad43af895d12860bf485d8293030a) (q (ReplayFast.packedGroup 6 0x2f343728731004e05b41568eb30f0a0de64508171187a0a9c151807f064e12bc60b889513f626d447e8bc0849b0de4406418f80460ab4516811505260a4403b8029031e0d520f2c47d199206bc0d48740826b06a476382a703ca04d4126833c8757008c4cb8bc113190e9e0bd849c873f0494756439b8e8a157c61843998ac228821c7c633123d00360068d0714f200941a543818ce619b436183f086f70b3c340410382062caa169c0d50356341c19b41ab85a619ea0c3c18703560b921b8c2d506db39dc09e43018dc60c021abc0d5067332e409e4335802e194423684df19aa344c665430185aa19ea17dc3970f690be63fd8e0885e30d4c5bf83811d96240a05ac78f016a1ba2177cb4108f2192419a422b88f21c44385822b0cae099a176c7950ece05fa171c7a9191a31dc794866085b3161c25a85b684533f447148f1d006e11c4114870e851b18cc71487ef18260644387428b8c663f4471487ef1e3a20e482083a91939095e15e8120846f29cc1714213897e0d5c1d8420d8c6620620fbc2d905da00a20edc47105de16ea067c0cf05e90346068806e837f0bac3b3417786b6306a0b0c74909e213cc1f7836d01d2217a096c2bd126a0952080c3131d9604b4240810106e504c601b871f1bb604c2024cfc7179e12ec652402d805a0c4c1498291009204b20a0c633115504c619b82fa825f1e8416b81f7181904b617c8131044501561898e7b15ee012414982970576214a022c749112e05041f784f0802b26444cb8d0b2012105c00a812d133204bc503800913de01144e2850b082e342c4f7855b00122624503868b0d12028c0c18723184a23d41b18140808b105c08a86e500ea08bc0b781831eaa01147fb84d900a904be3c2898f0d0a28fc5238a2d0852102416b810d16b61e143d081770a8e14242ac8c77167a0af40978975133605840cfc39706c629220b0c2d70ab21e8463b84170d0a1a2c0a0888f118e12bc03f82a7054a103c11c86bb04ce076c3854141912e2264279826f018904be15e88f511e62b1c5a28497095e014c03f9069054e02dc0ea843c825b1a1420b861b0c3a075c7b885df140227a44d6820d002e1e143d08a3f1272156c21489bf0a1229a41ee40159aa240240a087950d0a060c4cc878505ae28fc5238939025e15642848015145a151c4ba84291336249c4c7868b17ca263409682b51286195c1ec870b07162e62096c88315fa2fac479805f154204b20a0c927132a1c8c47e88af11e62d1447d88cb11ea105c7028e230102266c344868b1332156c0a087db1c4a0e641cb88e705121b043da81611d7504b602b85b081d71a144ae80eb025a3ca419c8133838e1e841138b3d04cd04b6075810f8f422b9a075c00f01d62b9c79486eb162a115c3f78ab881d7003c4ae80eb0f0e3ca43428ab90fde112c17886330e022382075c0eb097a084c79c8fcb006d03ae4ae8795001e1a1420b8237033e06e40db86d70f521e4c0758d6d157103ae2ac8fc102de095c0df86110de20e2c5278037054a04cc09682ad051a0a2c664835706e203ac1d7810f1a161c7428841bf8c6618f468581be84af0af40e686f10c662ae20dfc1bf127508de84b8de881d727543a680ea84231e8463c41ef8b921afc55b4119823207bc6b2419991ea0664479417d8e46145450f4149962205220a3c63d129503860db894a80db18a41eb4059882e0382028cee104ae317a000c95d1a3a0acc493814700723474085899912ba0acc493838f055a12ac000898d0cae005c47584df08f20f8c73e8459073e33fc028823106b602544d0817f02fa0164108806d0a8217a2108c98f078e292202cc4df002e0f8c0c08029095a0dec02c417d924e23ac228845908f2137c00b865707c615b40c0802902fa0dec6944181829a0bb42db417d924e137c1c7872311f623cc4658b45179612c44cd807f0fe60534682400180723474085899912ba0acc493838f02fa188c000800f053e0b844cd80a3133e25d42e482690056205c0548be7118e1afc09183a4800300e44ae82b3124e05f408589991a3a0e3c0c08623134205fc00087450ada1224666899b111e224c4358ac7112e21b4465898f082a31841cd8509192a125c24a8db104221b2a000c03912ba05f4159810b13323474493838f030205fc4d087950c46168417588a1131e0e6c4498b9b183e20042ac81230ee6000411b83a7029616ec22f830117a62cd479a43a785d600dc23885bb029a28a43b3400187b61ffc433800115121efc304439b82fe26843ca88cb179631c44cd41818c46168439188fb11e621b44658913168a0e6c4d086231736307c4008123074a1c5c1ed86c9030218221d2c607048a1efc00087fe8737003c1708a24871f0e2c07188eb10fa2642065c79d019502be31980ae816302c47c540ed8ac603b20cdc19b07a10b0e38d8914852b1e7414a41c78f42071a073c74901cd0a7614e82c287130af456f438589da167a1b9c4ed0aa10dc6276854e869f13b4247434b89da101219bd03913250c9629f899281a303444c940d581aa264a06dc0db13250c8627f8992861f14e44c942f78a7a264a179c58113250bbe2be899285db14d44c942eb8a66264a16cc53113250b56200899285a7100c4c942cf87fa264a166c74f01461d62065c73f019507fe39e81fe83831d240e04045808a) (ReplayFast.packedGroup 6 0x9c5cd90030ade35f207bc12307b503163e8861d1766170c06285e70932125407b85c31c6a2e3c1cb834c818b0d8c2d887bd018a145c49084f2820b04144d0415782f61d242e187290dfa23d4135826d11762b1c2a985e7036616c2082c1051cd21ebc35581bf02ae26644cd85c9179a2744479897512ba09a40008729146a188c4a1898d13be09941318479047e3254377876f08b62e7c63441d5939a18744e741b38a2e36ea082cbcd020a40247348547132e26644ae89750002063e30e8269143504167348547020a04745e6899b132e25744ba8001131a170c1348860820b0414734854700062f344c7899b132e25744ba80011322170c4e882690ada23cc37e85e103660a1c4a180610716063c4c641059cd22f342a381051a3a250c4cd899712ba25d413486fc820b18fc17587af0ece041437a8e2883a738a40d886bb055601fc11241718cae1c2a066cbcd0d361ebc7348aa50ece03346498171192906a634d86cf0cfa03363d78c71019a2dd20c7c8eb124d05c61178d010d020d441a541658c7e0ee20abc6ab0f5e18cc1e78c1a827727042e189bc820b1ebc175876b0ece28a408281db0b760bcc0f341098ca219e40c9897b0212078c5748420804b0ab431b804f1a3a0d542058483004a1672092c125087d02ce0b7905e81631dec4be843e80db106c20e849480772d140b284af00da2a8401d40678e8e1522013c35d07de0e341a64003804e003c013800310d60742013c003004e019c059841712ba02c4011899b00723de40d48749132e170c4ba826900461e540858d511435042e08781df1e5211bc11640b180ce02cc0018795004e150c749885509a211f405884a912220c7423c81050b7d02ce00181d1016611f409d406780061e54013806712ba055c21285470216008c4cd803912ea074c41a818f0d5609a422489990c36172450d41578046009c033895d082e00044cd8f790e9225d41348157133240246598a1a82af019c0878ad70dae3ca422b8bd11991046e617899682170a7c033c067000607442a186ab05d9019e011810b004e000c0e88001131a075c80480668217008c013800303a226340858997133618a42e18067804e2574734897504d2151c50d40038046055c00181a900ce26540138003082e00e44c6872711e62d140b8811a831f1e84355818e835320d460c86ab0a9a08bc40a417182ae000c0b887a1031f200c1c741718d56055a003c86f0555000e01380671342000c033802712ba26840b88975000e2ffc4ca803902ae1c9c4798913168a063c2af87790d7610ec08dc11b1331063e0b8897500ce2684013895d00721c9c47a8b07000e09a40ab830f0d56192c3b682fd0bb60a020b8c1570d5605c4564898c82e3019c0ab817113321aac4ca89a1004e00e43118c0f11e6244c450839b15ba092c35d8327133634441008a4506fe126a0b8c157028301cc0a041578046265c0ab8027035225744ba899917fe09a430e85c10659055e0ab800f0352151c01380670072055c39388f511e62d144cb8cc902e2063c22e8d42831f105c7118e05071601fc69f818e83533de40ab418f836e18620b6cdd114f1055e4d0816d076e009c0338023000722843a28c3d199200e40b880030e4e09044798913168a1df4257832703523882001c8a10e8a33240ab803902e21c9c47a88f3112e244c5a28af9177a1df43bc897d199a12bc51087eb00061ee44318043073a180444c400380060d1c690416d804e019c4d0802311421d1423e8cc9007205c439388f312262d141d88ccd0d7626341c5839517a226620a8c2d301b63dca033c29f08fa054409d816d00cd04ee45084d50f5e150c18f84790b7e05340a58a29070a2edc01a845b0455019e0a884d50a8633245dc813b00cd0546059815102db1aac71f40b38f5e150c26880b282a3008c4508cc902ae009c0b88001124e268439388f3168a244c734886b0a8e2be40a8856d1c12392c5de8a2282a31c9c47a88bb10d626344cb899b0c5232243428e3e8277150c6ee8c531c7d02de198813a816711e441985bf020a3772013c16d0f0a009a04dc2a5054e0cec759815103aa02da013c297145a152c011809b15e2093439883190626009c4cb89a112ea2ffc4c8898d0c521cac4798913031e26543db8b1701660c9c37282bd13323f0475a418f852e28b42a5809b049a1cc40c78bb881371e1414b87310626008c0138bcd08fa22844cb89a1124e26544ba8bff13221edc3938ab506560ca447a88f315422be444b8b451442388c702808114462c2c1a3882f05be026a1d9c995132226643e9872687230e442b584ac852f128c5258785022a128c5788296876339143bc855f13950eb630e89fa852f0eb41ea8bcd11421cc401180270ed61db42c78ca90d0a1c0c3598297052605bc15d8eb307b20d6c30990091ee235fc1d883b317aa23cc1e8874519f2339a1ecc01907ba05c461e838b0c2612b45ef8d7e87af0f0c4ca43d5894624021d6c4a307590f462ad855f13ad0eb652583ac8787157c154418f80ea13540c784a8877b2b7470389ca876727ec6588a028763279c65889e8875b008c0138731132e26344cd876d0b8618a4342872511ea22ec2f2816f1f0228a2126c0750499063e1a98e46826b061409a4027855a008c01381e506a9009e15681e5031e152c03a824d0046))))) (q (q (q (ReplayFast.packedGroup 6 0x4bc0aa8978814b265c003801300ce00e44ae87a1001e1b5c0e38c0d0216190439488f31336365c4ba408799320a6c44c408380b60a142eb846880cf0a7c003403b85760a4c01d90ba80ab15741cc404d8b1235247948fba8077014c0b78497117e2a0a009c023000e003c0038211002500b615d807a802700ec02a80071b0a004c0168795167e0b5c63b86ab127222dc33882670376089c11c8a60805b00ec3938723055a186c49a802d06aa39e424186b5010d00b630d8f588027075c003803b002601542ea841711ea23cc5638b45005a1e544cd8991133225d47c78c1905ae239c2848a2d0ab209c4137849508122e6c725885a805b23f445788f3168a23d444b8ac703ae001c01d80130a8e361420b802d0a16125c4ba87b71322019c257402d83ae23d44798b4511f6232c47e80070076004c02a8d85082e27ac4e589e912fe2a644738271005a2534312802713521e8460c88350d56192459f881f085228b2016c013000e36144bf88f5082e27ac4f488e704de272c4798b4511f6232c0de8109026e020c4d48d910d820e542b787bf2005004e0038d8500060c4c199801310622c6408b802d077e088c7a78251141a0134155405580761aac02a4099857618e201dc007001e00ea033c5a709e61dfc584403b8076265a02ac0070f4231dc08781331e5100ee0038bcd00760844033854703ae01544cd406784e603ac00a40558006001c20b82d70ab208443d08f8f0a1225d44c88055132a170c59f8c7700ce223c4638e0500fe02644cc8b9315fa103c4c682ad0d760c6c1528a2906e608e4214817104cd02664ca80070f42105c0e3810b12861a5c4c6406792ea170c00387a1082e22ec56388970fd222645d1849503ea13cc278827104de26341b1866d018e0fb43dc810b14421b044cc40558b8623d44798ac7112e22645a28aa104be125424b84f309e209c4256804506d203a40638d470d1606643608a868077001c00183130666004c02a40078046001c4d040258a160092003c0070006019c0e8803b013200e4393865d132a263c07880248133008c4d0803b000e1a6c32e806703a2000c4c7899501e2009439187270c3602644cb80a50be2058c765842d04ad02666048e01133231f44a140258abe1d1447a88f311fa0364563889712262f244578025092a13c45de80a706860fca01dc00700ce0744001803b019a02640bb8241020905de34d864b190a04f2082c007019a25d204cc69b041602943248c57059e41543f68ce9013100ee0118997000e03344ba89a100ce26540e88003020a26645e188f31226170447d88cb0c3a1d1c36388fd115e23d44c7817902ee00ea0bcc06703a2001c0668975020a266430e89a10e8e3ffc0bbc2350f6d041634d86cf18fa19ec12082cf06421fb2066c69b02a20334080c2cf06d90336522833881330c940144007800e008a012c51d0831001e4d08101000e0264355806703a2000c4c780cd0a1604143918727007200941e1899912321894442849704a6250a012c2ad004a18e44c6862f1285041647a88f3158e244c24a817707ad04064d080070132175403381d1031e0404066899b0a16157c3a281791232245c48e888515fe225c4578495020a1c8a0bcc24b13310406003818f01321aac03381d100062abc3198c1b02f204041ad89eb00721c9c47a88f3158e244c24a84990a1229543b68315062e16740ca83270092272c1a781d305e1065661d83bd0d7612320c7c0070e8a026403381d1000626ec2af8179114a26fc61b87790c4a188c48c894713462bfc12c80390e4d05e6003855f0e8a0264355806703a2000c55786331836040401c872711e6244c56e8779064e1aec78e828c800f266c00385c903ae02644cc86ab00ce07445578c1b022605bc1ad80390e4e23d45638b07092a14243b682fd107e2572003c9a1046a026403381d1000e05e401c83b2831726544c88a95133105e604c800700ce07440bc87b7132226641548ef91232263457f810918721c8a0bcc1d701321aac03381d111e23b2c284832505ee095c0148355032a1c9c6f988f500a62b1c24b40078d56019c0e88aaf022600e439388f3000e27420b4c6bb1111001e60d8633027a06dc0c58169179e184c1458c9b000d044e0c6813c8133008c04c89a081cf170c34581788133019c0e88003031e02643a280e7131e26544cd899701e230243918bc10b8638044cc872712860ab401c81a915ba246448b891d0e0a221444b87e9115e125412f88a309e613c42d285a70bbe0c4c1f68465022625d443d8dcb038106a61938fc0820b13c42d2834307da0eec13a40e781321d140c7806703a2000c47a88f311fa2b1c44b8913115e2ef44c789951336265c07880e71ad2169406c84388133063c03381d10132266c4cb899911ee110a04cc06703a2265c04c83ab1c021c9c08289428133265c4cd85c30996019c4ca8003131e063c0e888f511e623f448988af042a1de4361803b868a244c5de8b45158e25f443a84ad113234f4510885104e209bc01d87ff068210e404c85aa82f305e42f24105855a04120c7c067199e08d403387b6820b06c40a340cd932a019e01189a1020a03345e681a91cd2019c4cb899912ea257400085c1031d06a60d48104819b1a6c3d780cd037d075e001898e82470d941ae82370fb5009e0f785c9072a) (ReplayFast.packedGroup 6 0x105c007800a825f1c2c04e867a823723d4015c02b12e9042e003810b1141045e3428d0b0d9e19f433d810f0c7a02740ba83b8821f19f4235870d0492099a086c6cf010719f431e847901061c3c1278f1e8217265c4d0872701fa257447a88f3000e11f457080a30ae214945a28913021a1d544c8851902163914703839f0b150436343810b8bf604264c880a3168a244c2b68e4515f225f45de88de820b23cc2b6858d179102ae5a2891301560e7c70340e98c7a11e407440ab9226021c6e58e44811f03e42f2865b043214aa043c0a3168a244c7038e4512fa200412388de810711e431e870a8103028c043403981460d22003c023000e00e44c789970146000c00381830e4e23d45838ae1158e257407e8c97010602047b540838146000c0c1872711ea2b1c5708ca1192e09ac13685b1217102062e385c5076a020a03cc0a3178d001e003802280db149c50e406181461b240d24007800e263a02ec0a30c3a1e5c39188fb119623cc4898b6f0d8e23d45708571168a2c1c196850d12fa09b454386ed096209fc3ff817b05620172003c0030146001c030841712ba003c804806d13f21454685808110b2242c3ae830300f10206001895d04d201e6004898080db001c6a88061001e03f4685800712ba105c28a899900021ca447a8ac703661292033c0d519be0542031c0a30e4623d45638ea911e62d1460f839511f6232c5838ae112920acc857808106ba1ed451187db05960912030c99712ba000400380fd1aa2028c00180631406170457e88f50a1a05fc030406381461e5c54588f50a1a26642e0806181461c8c47a8ae10ae22524196826d0b6209f4748405b820a1c8a003c0230026263c030800100f2001c031806700da190439488f500b600ac04780ab1301023e0308001000e018c033807900da190439488f500b600ac58388bb00ce01b405589771e160814513405b8006028c5838ac7117627e44d986db0a1a016a036c6cf0c7e30ac7e3405b8006255c2d78aad1a8a2a1452b835f107e107410e805a80c701b40318061000201e43678007012e31f4320872911ea00ac08489fb13021e5c2cd8603011e04f2084c06100c60004036807918fa190439488f5005622ec00381090f2e155c4ac88830ea23512084c0a318fa190439488f511761b3c04b860301ae1a1466f890705fa0d5c4bb8f0b1b5901b60318079000e000c04b8c7d011605fc0828d7680c7000c030800100f2283c4ea800313f2197463e81ad12ae16bc39488f511e622ec5638b07168a041c4d98ad1150a36b40318e5300da08746c441078d9e022c2f58d0280c3000c4b889730f2e01e4003809700c223d43018235000625c44b9879715c2025c301800312e21e5c367808b01ae1a1466f8cc505fa0d5c10240d7860206ac1d78bd10279022e31e81cf036e04f203cc95d0002001c04b808b01ae01e44fd87970e4e23d4301823480f3001c4ae80010116035c0718078820b180c47a40d78006281c071800313f206b44ab81570469022e05180fd1a1625740038097011627d44fd89cd0f2e09dc393890711ea23cc184830b15c21fa43018913168a2be451b87db01ae1f8a045c0fd1a162574003808b020a028c4d081b10f2e041c48389e506620812082cd0b0c821ca447a88bb0afe1b4c720408b800e01a403cc1090f2e1c9c47a88bb133629c44a14069858201a2033c08b0c7a2062030c9690e461c9c7008629055a24fc034895e800f001c009c7a90109001e0118003000e04740098061137a271c49589c513461e5c5d3862911ea07fc01589c1015625e2030c11d00c231f403386410e5223d4055800300f2260401589f880f322ec03c802b1282249446a897681571b3c63e859b1f8e023e0ce81b705c901e6001893b13660abc4ab4061823a26844cb80610f2e342c03c8937015624a203cc0a31a161e5c1598ba7120e23d41848ae100f21f8a030c00312761b6c4d982b300c22d7414340138006001c08e897112d225cc4b0895f0f2e18a439188f511f622ec436808f18fa1b3c009838b17a23f1a047c00312d225c468581b5174501e639388f5160e2b1c030849905860412003c5a10046263c001810b12ba05fc4d080010e4e23d463e80fd0056057400386cf0c7a340c0e78f1d074206dc389808f00f20a92085c00302fe25744c780010e4e23d45708997158e03f464b892713362eb42e1810481fb000c4cf40078006028c0338c9f0f2e190439188fd100a23cc5a2891311ea2c1c563894901fa253c49989cd135601845d6897d15aa0d7400340fd8006028c64f87970c822524033872311e62d1448988fb15d623d45708ac701fa15c41da83cb02f61f6c4be8af903921f9a084c003141e27ec4ac83a714110416051810506ce09ac13685b08147000c051410580c21782078c56f074900963cd802481d313441f140cd8e8a0ec2063c051087a3b82052ce1f10a1027e4c08979174625da033c5ed02a5004e491893f1c36257a003c01104b6027c0a280811455000e0338007183220d4086800f0026105c001829f04220dcc0978c9280cf008c00980670072029408d88f511e62d140638997000e004c4ae8ac7082e06cc007821105ae316c09785590a8e2264134845d04da13ac4c1850b1ad2067c20640c7814a000c2f18067002600e408d88f3000e257400782111382)) (q (ReplayFast.packedGroup 6 0x4cc45041a5860a05120b4c529060e0b32023c0470c0503d60858def01ea37b20aec0fd132e26844cc8975026608d2023c5151bda08b402b8046804b1a4c4ba80251329053e1d68a02825f000406386e4821b07444cc899712ea26844ca861d1d8a23d447d88f315c2232c48980df0049042e139800082030ea42bc40d98d460402069c32b025d030e65d81550a2a26ea003c5770656069a000c0230002001a049c10b006f0c1c28d8dfe804b2b846c98cd30071001e0118093006e00943d486d7000e18cc05cc96d14b61e2a025c6d70fde18cc3d484fd029e0f4c164872d1e5100de07e802512ba003c20b800701b200dc06180d2806f02e4049802512ba003c20b8007001204340258036821b26644cd8975128609a451a40d9812600944ae800f000e046400480379332266c4ba898d0b9209a401b40b981fa009404987a903c2257420b80b901b103be23c83e901de04ac7ae40d988fa034e4c789751b6e249a05cc02501261ea440440a18a1e26ea049c025001e0024015872711ea02e407e40378c46083a008c011014100960d2810d004a00dc003805d03b6024c06980d902ba26840118d77156a23cc1938b4505f103663198b1b142a326c0e989a081a7034c0ba8963125a26dc28a88d68127076c02e8025034a04340038633006e025c0e489a10046001c6bb88f511e6244c5a2809302ea39140b48ccc8127024c06c41fb9fa23ed20e4cb1b142a0b0464d8ca68367060c0558990834b001c0a08024821b04340114187866238c2098cdef131d046e3cb8b97059900960118037021a00944d0806f93322644037898c804b00dc012800712ba017407e81190125012e324847909be012c47580170582116423982310052053419a410d821a257205bc927131a250c05b8be0821b017401b80fd08fa024e39388f5131e2b1c3fe8dec806700cc2c38093042503be2c384c50b7902563cb8a8b045607d447d88f3060e232c48983a305fd01be31187cf1d6100de0118007006e009408d823500ba025409881a501b6001c039872711ea2b1c570806f0a1207dc07782cd05fa07f409e406f81b60bcc319806f027a0d6438e884b0d32061c0864131846a069431981e90391025611a8633012a04c40a580db05e611e426f85b703ee0cc411e4095812a06ca0e4c71f027906ce11a81a58c6604c63d6813c812b11e426f81eb03d218cc0a48130806f008c4d0895d03b60b44450805d006e08d44cc80fd131e26444cd82770e4e172435e81a511ea23ec47981b315c2232c4898b4504d609b40e48a4d012a1f6c17d860a816f23ec47988cb1226018e4c68221133500de4cc8025000e076c11a805d114203f434c837100ce263c0fd872711ea23ec47988cb016e00dc4a18625131a26444938395040207fc03140b78d320dc4033864b016d07ee34c8371131e019c3248727016f07ec01bc32f006e0bcc0a58089016d07ee47a8ac7124e07ec5d6404b88f2012a110c6230b92088c09241db8236008a0cfc6250c46251208dc05d0e4e257408d80fc804b008c012899481b3180c4b04025934203f4012819f0bf6074406c8726833f268407e81d111421c9c11a898f01da26420c1c7c50fb614640aa40d98a1e23f445788f312262bfc2af818303ce03640cf88df04960982012c023134226540ed81d1131e03f4393895d11ea2b8428f82cd158e2af44cc80ed132200946f8899a804b1974012823483b7008c4d081d1044209044ba847d0e4e23cc48981d1031607446648c3d03b5032e0658cba8143143c0508cba844326840e8847d0e4e23cc003891303a208840c5c18b1335094e13d8295146d08863258699190a3322092ce0f088604945df4007800e008a0cec685044105963ec819c825f15cc0d341238d9e38bc33d812f013a0592051c0a30245031605180c4846f028c11b40b181460e0204ac0a30161000e001809482fb028c0be425181460cb2127c0a31ffd002600180088187000c061424b8146110206cc0a301b1092600182a0847f028c1bb423981461fda116c0a3154108ae0518c288337028c0cd422781463012112c0031571088e05186c6842b028c4be421180063d5a107c0a31435082e051875e840b000c3ad420181462be2054c0a3015107fe0518c6083eb028c27d41e781462ef20f1c003078d077e00186da81df000c07741db81462da20ebc0030e3107260518ca0838f000c10741c180063c220dfc003175d06ee00183c8836b028c78641b381463daa0d6c0a31c2506a60518906834b028c5a4419f81462a720cec0a3105906660518858832b028c417418f80062e1a0c1c0a30ef103fe00180fe82ff000c4e2417b800628020bcc00313dd05de00189b282eb000c4ea417181460b9a0b1c0030645055e00189f882ab028c3aa4153814619aa0a8c0a30ead0516051875c824f1a4c1be4007800e265a015c0030305002e0018126800f002c003899901fa000c007895d001200ac15c413781461a4c3ab82190bc904ce051861d151623cc48988fb119623d43cb810b060e2bd2085c0a315c21e5c06f861d0b821b1c5f886ed1aaa386202ec00302fd001e4d080fd12ba002c003899908fa26442e0805c814b0294703400b8006002c0c1810b00161e54042410b800605fc005c0fd0266002c0854133821603f400782e11a162e5c334400b972e) (q (ReplayFast.packedGroup 6 0x23d4570847d014223cc563899701be011c4c740a192ee25e44d38980810f268c4e38087136d027e4e589a9010e27c202cc5150141008600080730022016408e86410e4a23d447d88bb158e2b8443688a1022e168406b868519be054400082fd01ca1904010897712f2260404f89410a5a3aa411d8dad0b8a27cc492402180020bf43208305131a265c4c7894306d23aa411d8dad0042014c0b7887f053235cc15e892681af0044367823500e6035a08bc41701fe045c0cd411d98fa0042064c001027a0614726407380020044064807304060f4a084c1e302a900d60f1803481d32b840f1908a81a31c04000403580ba1c9c47a8ac701a100c601a80310709022e02e8108810700042a0824d005101ce000805d019211e4008863d01a601cc07480190e4e23d45638ae1010602bc380871d03ba07ec0f48029080e022c0f181550d0a306c1ad80d1892a263a045c1f705e60342041c05d00220324039872711ea2b8408e80831a16422c0f1899b134206a407c872711ea23cc48987e912ea0c144c8898f000e065c0f386c503e608fa041c07301a60174367808b03c60554342808281d30004008805d019211e431e84df057a07ec0708031029610dc0448327192202ec2db806b0a120e840f58c430c22342c35d85b9134101ce06984d100e6006407482070942134423c863d199206dc38f8129050616dc52d8ca481a700040d882bb028d01ce00080730c7a01a406940c395c6030a064c10b0022032420b80eb0056046e5cb80ef8056133a064c00101fe0744008863d019203bc39388f511e62b1c570891303361a1408d82bf0132306c380835b103e40141e281bf0d761fba08dc63d0d9e31f478e870d11f2099a077c11d002103260e880110c7a0edc039847d0e4e23d447988fd15c2244c45780ef0192041c8458d0b02a2266c07c8975060a26844ca87b7037e148c0f386c30511041e31e82c5039d03be0008073035e034e03a82bd01c223b2065c3fb000103260e8801108fa1c9c4798b45122623d45708073127a24944998931125a001c06f82171b26041c46887db1b9624da051c00109aa01d408a84a903760d4c1c14011802203f203ec24902ed015603e8000808300040bc802b0cae06bc00b817f0d62038c0ba40118022186c0648c49005b1be400040278f5204fc05a815c802301040078011005a02d4013801100aa0104007802d0b42105c4cc872911e62d1447d88cb10da266c4a18991131a249c5b283951532387c48440558082003c0138011005a032408c80b50082105c4ba89990e5223d456388f3168a23ec4658ae1131e145424b899b128626444938df116ca2a6470f805f00ae09bc099402d8082105c4cc802b0e4a23d4570899b132a264414a85c90195004623e8041004e0044069800f082e25d44cc872911ea2b8456388f3133617244c781e3131a249c24b80a30929004601380c90082003c20b802b0e4a23d447d88fd15c2232c40288af133201540168975124e26546c9899b128600444c6402d805a000202ac02b0e4a23ec46588f5112e2b8456385d5001e105c1db847d03361a14077811b12ea263c28a849706ce37bc4ca8495043a266c4a1841b04a62d9402a81608237000420b88b706b63a6c4c74027800201040d287a90236032400784171162202415e814312ea266439488f511e62d1447d88cb11fa263c4cd8943132226344738271004d069606480410056025c20b8153033f016c4c74153916200020a1cb0d0001046e064804102361ea409fc00109be11e432482bd05de1c7438081031cde19dc10885be82370324020841700561c9447a8ae1000200ac32482bd0e3a1c0449a867705fa37bc5808cc91375028e1ae805f046e046c05141338fce0d8408dc7c5034903be02d892a802307bc5b2801081a716143d480ee818b2d9406240c98082003c17180c8816b000402687a9016903260208417039602760158d0b012b02fc1154081860e0512021c1370619010607e89a1133201040998081008600044ba899b03c60254312811b1285010e0008133109a0204020805d1336250c35e86250736010c08c899481030004020805d0266175432e8b39013a25d44a181e30c4a07d41158a8b060a0c1c47a88f315fe3954489813f014e034c1d180c905b602043f5409d82661a645648043808211f40374041934226640208623131a0104312809d114204cc4a1800103260aec05e8e4c8083000411a809d114201740998a8b11ea23ec4798ac715c221244368913168a050c59c81c9033e025c4ba83a3132226344c781ad000e0e5460f8415044e1ffc01787e70fb6010c020882b060a09440b8801f0351050e54588f3122623ec46588f50fd22b84563809d0b42228402e81a713360aa40d686bd0b922efc7078577131e050c12187c71472089c43c82ff07e2054a0e4c0010c921a6408985f2834f017454588fb11e6232c48982a904f2266a04ec9a101fe228402e8133133208d4000872711ea23cc5708913033606fc34286bb0d7a266c59c867d0cf6043c72d86490139046e562811a833f1c9c479891311f621b42d08975074626444a18927131a06b40038395121105760cf89ad0c5e2542099c0fd1342265c4cc805d02ba170430e8a8b11ea23ec47988bb15c2232c4898137026625d44c88007007205a44c7413392ea) (ReplayFast.packedGroup 6 0x1c007800301fa105c01580e911ea00543208722802b00440018013131e001c007822501fa105c156817d0c363dc40fd81e906760732009c0010022000c003800f044a03f420b82ad00ea1b9417188ed03123acc0778ee1054e242c4c8807f112238144ca40038002038c0d78003000e105c0de809700220ab40078037201230b4009815702fe05dc0ba817b03be0e54222888f118e07041c880f10961004e00384171a1626644cb898f03c62e4c4c640038026000c0034013802a00ac0038417001e00cc01b8c2d0e4623d45638117002500de36b8e28806706bc00040158002001c101802b082e00540ab804102f618740e340158002005c00882ad0cae07b40fc800700aa080c007801503b206bc0158417057e00bc4858885006637b402980370002058c0148299013602241b78578806f0004085800700aa105c0d78059001e0afc4858885040600ac00a802f006640240da8ded007e06f404b801101ca01943fa8843056d00ce4df861d137900c63918ae3059900be0618722803f000400e8eb717a900763918ae302a1004e03e8156800f00040038011055a00bc1aa8033002618cc0688935003e007401881cd02920a740a58389007a2cac014806b06ea306a018c0010c6624d436c8cef0fde0404152401f800218cc49a847909be07ec0f5814b011201ac05d4013800200441568007002600bc0198355006203f404b89a100ba00dc00e8641003e1c8c47a81170d9e00e40e680f3029602241c482a7007a337c0db81ab00d500e667782d51f3e0a8a01bc001055a18f423c84df03d207ec07081cd0296022409c8327017616dc03585090742184462186bb044a16e2019c001000e00441568013005e0d544d0805d01fe00cc31980d1006e007408e8b2b020601c406088b102e500de00082ad0c6639c406880fd06aa1c740a381e903f619dc0dc81cd011204ac17e828f04ce0c9c05d87b7033a113a019c001002600441568007005e03f44c889a106aa0174019807511da06dc0a383788067250c4ca8997131e03b4700402f8002009631f81b11dfa3f02009c001000e004400983551dc206dc7e340138002034c7e08fbd002633bc423401f800e17ec3cb80a10e4623d44798ae1006e180c4db89a3137a021c05580df0305001e02e8011055a009401c8355134200cc4c8803101fa266461c801113321c8c4798913035a2d1447d88cb10da23d44248ae1158e0d5402880970b4225d44c789430746001c02d8227005e1f84510882b101e02344c68395183e3aa41e087ff113e28dc0e28271060a181c662801f02e10236000864908f2137c38e81c90e020aa40148559030101464cc8f710e4623d44798913035a2b845638975132e263c06f83a3000e2fc4113881c8063000403a81150dca135445888ed037608bc10881670052028c450814d08f20a8c2db8031192100ce00080c700a2317c04684c920d20a446e7833d0256097425f8071037600cc1e6818f05b100e607e805d00220ab406e809301ee26644d080390c3a050c4cb403980020044156872311ea23ec47988cb122600e459c81931336367c8294039958e2b844ba89971322263c06f8007044e00e207bc001012603740de802500220ab404b80bd028630b44cc805d0e4623cc5a288fb119621b42d0810513ae27ec4da8395183e17045cd8aa3048a03da049c011055a050c4cc8d291342266402e8093046904164c6810b0e4623cc48988fb119623d44248ae1158e22ec4ba8997131e17045428ea901be05a44978039043635540028159049e047c17440dd800221344cc8d29000226844cc884d00ba2284049c72311ea23ec4798ae11196244c4ba8093132d02660f28000804b03f404c89a101fe01740128105189200441aa810d012e1c8c47a88f315c2244c4cc819b037e1a1435d86bd1336067c33d867d021e0b3c16a80dd1cb504364c88f710e462654076898e820b00441aa815302190096000801106aa0ab409780c7046a0164012812d0522186c17e820a804b3dc40124099813203f2012c05d0e4623d447d88f315c2232c4898999021226840128996817318742ff85008153045c5d0409980022134086409191022b1c37b8194808b17241ca807f0af2307c54b80a9067e223c0d181a104e2211402240358f2e1c8c4798b4500b626fc4db8eb1134500864ac82b51279006e2f1808e8027000415d81b11f7a038c7ea801b026a0242008c0fd0022004c010879500ba00ac31986d7017100860088013004200d436b863301321ea405c40998042046c20b4035821603aa010c10500421c9c47a8ae102120044009868518360d6c0108105006901ce04c8000804300040098073020a0084008411d81fe2e241c341058002004c008863301a2200c0148077020a2e5c000815105fa3a8466441058002004400986850e1235b206bc9590c5e26d204ec105136d0086319891b0279004e039808b0022035c20b802100260272040c51b0101035e010807300ba035c56d81179a1622ec4cd898d132e263c2e18ba281af01cc045847d114201740108d0b00e600442fd8725045623d4479851b15c205444cd8975060a26340d989a0811726343148996808f155c67b4021801e2684007805d00e60084023811d0c821c94479865d002217ec0454047801e2684010800f00ba01cc08e86410e4a)))) (q (q (ReplayFast.packedGroup 6 0xb44391800711f623cc49589c7137a178c4df89b71196244c5a282dd008d012e026805d00a500c602e80308027004c0018009001e004e02a801300ba012a009c01300a2002c064405580ba0144029c2350063263c003c72311ea2b8428a81550a2a000c16887230062309447a821d0836001a028c0130131013602e804c809f003c0048002809b228423e804b8e4623ec47988cb12262d14005800305a22684493899713222664053804780c20292000cb4100010116750800080872bbc00040419236000201dc10b215100e6085830c806f4164000403582163db2017ce73000100ae03b8000804f0c440004025831a000200ac1930001004e15d80008017000c00580fd134200540018013004a009c0ae802f0002004c0018025002a009c30d80d100ba047434286ad00560484156811a804f000c0098035004e00be0008633057a095c73886ad005e08a2013c001002600d43198701004e0054001802500ba047434286ad02420ab404a40358002009c00a80030026009402e8097057a095c45886ad006a09540638ee11666061c1488c5502d60c9c17e8d01006e245c5708130806f016c83740278002000c00980270056044c6b6402b80021a64595831101aa01c47508876804f0054009800100ba1c8c479891311f6232c001825701b2000c16880631331009600082c702850056009800300021c7412b401381fa00ac0138013002a017401b8641004900de0008641000601d426a86e5022a214c11782fd1ce615042548d25085e1a0401b4015802600ac320802700ba0054019c72311ea2b8445d85a1000600cc00d8d0b02a203e400b8527132e042c00182d10afe086418640338e4623d4570803b000500563208014805700cc013801300ba000c015803900021b9408a822f0622020a01fc8e9132d00ce00188a1004e004c02e802b1ee21c8c47a8ae1000600cc01dc01b211500ce7b8872311ea22ec2d080030036342c00e80f9002e149c4cb810b1ee2342c00e90090e4623d445d8ae100060b44021402b80660002013c01300ba025c0158641004e00ec0cf403d82aa422c34281228077004c015800100ea017415e86e511da059c1bc40278002004c01586410076017439188f511762b8415e80268077004c015864100ba0056000807500060af408a88ed05fa005401bcd0b003900ae009805d005600040018037007200ce31e80328073025c7b8819e806f000415e800300ea1b9408a88ed05fa39cc0b3824d028e14247b8820a8057004c02e8001000600ac30d8f71006707ec017c331086d00ae00082bd11421c8c47a88bb15c2009e00f908b14223ae47fc401f8006006e00a813c802703f4009805d0036022c00f401b8036004c02e801f00d2072a00fc001035e009200dc01b0116006c009801f00ba009604b819e803f00041638acb05fa022c05f820a8037000400981af076e017404b801f01c6263c02d860303aa223c48b814f077a03342b68215088e091c05c88108027004c07e4017937a04ec04740138002000c00981af0b4206f402e8235017a00ac39188f51176005c00f801b008d007e00082c70049006e0858d0b003a1c8c47a8ae1211603e447d88cb1176402480d801b00da2f5409b8ba3215226bc4d6815b1be1005600080670029004e0008013058e0174019802b003e009a015c001058e186c0278c2c804f000439188f515c2422c7fc86a903ad007e0018017827a00040c286e6802b082465c8e730d3a0dea009c0010cae005c0fc813c8023244c0c54007958e2b8407a40038022000c1aa80070c9600b2003c0fd000e003c4cb84171a16004c00f898d0c5202a400a8795010a263c0f1821e803f000400380030026003c6858011132e266c2e18355082e0ab410189990c3a25d44c781e3007600dc17e890b00f222f402980b31d1500560038417005600ba009c007001e342c0088003132e266c2e18355055a004c4c68629003e02d40154013800200440018007001e266c2e18355055a080c4cc861d003e1e54015804d08f2278c249823312a5000e0858011002600541568007000601ec4c880fd082e009c01c872102ba03ac02586d702121fbc485838b1122388c4ca40398002009c003800f0022004c00a82ad000601ec4c8841701fa263c28a809712ea016c4a1899b005626340258999072a17240488ded1d52014c7d7829320d239e417e816f00fe01142588a970d1e07c444781c30fc9009e0008011002a263c00180fd000e105c15686490e3a24d4380867705fa00e43908def1216224401f8027007900fe0f48f29039900f60088013055a001c001807b1322105c4cc8e790c4a01fc702894c8073000400882ad0006192438e87010cee0bf400a8007082e03f44c785150062082c3ca813e802b054c00140138002000c23d8193000e105c3258b4101fa29fc509868508ce0d6c17e898f0a2a31040a240038022000c07e8007082e0ab400782250026263c00a864112ea250c4cd8997131a170c1c98036802b00440018013002a001c3d488091322105c4c7800f044a03f415683d313323dc48048943133625d44cb80371216241448788bd110a2fbc0cc8857045a09c406240378a2a02040a282fd060a00e4138826f006e16c42d4889a807300040b2819502de22045298298806f0c14138826f05b62e3c5a940158026) (ReplayFast.packedGroup 4 0x1a64564800d80062684037801a800f1c9447a8ae1158e000c16885151bde016c115849506ce106c01a400581fa013c02e800d000e1c8c47a8ae12116078c0068d0b000e007439188f515c2422c07c88bb00060b4400c80050b42005c2938012800b00346858007003a1c8c47a8ae1211603e445d87e900060b440eb8ff9000a170c073865b007100660068d0b000e007439188f515c2422c45d87e9037a001400c8032800b03e468581d7040a3fe474585c30432196c3ed803b10e200140ac80b0800f0034685800b00060b4400383550e4a08ac47a88bb15c2054407c88a10a32004e4a189970026266a003c0070c7e032a00cc0d3000d00360068031003d003600180070d9e002c450804700320d5439288f511e62b8401e800d08fa33240b68bd0801b1b3c2688cc9040e003201ec8a1000611f432e85fb01fe041c04f850f0079011e63e80068043036c31e8ca30b0602b41d083368027039c01c4007800e003c0018009000f001c02e801300160d544cb872911ea22ec57090091a16004c00182d10472007409b865b01f200e2003c04d0096007c0108797000d00860058013138e25644fd8a03127a00844eb851511062fac07d85c106d60d8c02f805711ea23ec4798e3511762bac4658b450bca38dc70f8a99024e2882003c00b0006)) (q (ReplayFast.packedGroup 3 0x1c009c0010c3600b2007c02b1656010a003c1cb0003001c00180090001001e0078000800b18cc10683310091000607e805d00020014156800b02860d52000c0010026001c4c74001800a05040004013800222840028003002318cc09e8025036e01045e78a7f0042184c0138c9b05e9003603986330d9e02bc5f481910c210006000801113421c9400182d111e6244c47d88cb1332266c4c881ad024900060008011000a003400381c88023000400382348003263c4d08003000a00040af80130022046400a40118e4a004447940158016000c16880b71331000600a864b0002202c595802b006d004e4c7815f000a) (q (ReplayFast.packedGroup 2 0x2c00985fb0006003400883550012017439388f5158e2b8400b80d7000a0064622868518360a2c1ad8111092a027200cc00f03c5005e00a80070006000430d80d10e3a07ec01780290662033a007c003000e00540008803005e186c007804519910056009803f0001004e00980010116034c003c0011892) (ReplayFast.packedGroup 0 0x8c07e80010c36005400380d1001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458783 : (runProg 6 (evenMask 217) (s2458783,get4 s2458783 0) p2458783).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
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
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h58 h59 h91 h96 h105 h120 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u41 := (R u105 Z2064 105)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have good : Claims4 f s2458783 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3433,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1039,Z4156,Z1039,Z1039⟩,Z1892,Z2606⟩,⟨⟨Z478,Z3707,Z478,Z478⟩,(R Z1291 u58 58),(R u121 (R u105 Z2098 105) 121),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u70 Z668 70),Z3866,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1487,(R u105 Z2309 105),(R u120 Z2897 120)⟩,⟨⟨(R Z868 u2 2),Z4083,(R Z868 u2 2),(R Z868 u2 2)⟩,(R Z1741 u66 66),Z2412,(R Z3236 u59 59)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3509,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u70 Z1086 70),(R u70 Z1938 70),Z2651⟩,⟨⟨(R Z552 u44 44),Z3746,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u91 Z1365 91),(R u105 Z2148 105),Z2784⟩,⟨⟨(R u7 Z703 7),Z4015,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1530 u96 96),Z2342,Z3070⟩,⟨⟨Z902,(R (R Z4101 u32 32) u96 96),Z902,Z902⟩,Z1775,Z2435,(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3570,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1126 7),(R u7 Z1974 7),Z2681⟩,⟨⟨Z579,Z3782,Z579,Z579⟩,(R u91 Z1409 91),Z2250,Z2819⟩,⟨⟨Z752,Z4034,Z752,Z752⟩,(R u1 Z1644 1),Z2366,(R u57 Z3112 57)⟩,⟨⟨Z954,Z4118,Z954,Z954⟩,(R Z1824 u44 44),(R u57 Z2490 57),Z3323⟩⟩,⟨⟨⟨Z437,Z3642,Z437,Z437⟩,(R (R (R Z1187 u8 8) u32 32) u56 56),Z2016,Z2703⟩,⟨⟨(R Z628 u69 69),Z3825,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1450,Z2268,Z2843⟩,⟨⟨(R u1 Z806 1),Z4052,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1698,Z2386,Z3199⟩,⟨⟨Z993,Z4137,Z993,Z993⟩,Z1850,Z2557,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3441,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1048,Z4161,Z1048,Z1048⟩,Z1905,(R Z2619 u59 59)⟩,⟨⟨(R u91 Z506 91),Z3713,(R u91 Z506 91),(R u91 Z506 91)⟩,(R Z1295 u58 58),(R u121 (R u105 Z2106 105) 121),Z2759⟩,⟨⟨(R u70 Z676 70),Z3875,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1499,Z2329,(R u120 Z2903 120)⟩,⟨⟨Z876,Z4088,Z876,Z876⟩,(R Z1745 u66 66),Z2416,Z3247⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3519,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1095 70),(R u70 Z1946 70),Z2661⟩,⟨⟨Z557,Z3758,Z557,Z557⟩,(R (R u91 Z1373 91) u123 123),(R Z2169 u122 122),Z2788⟩,⟨⟨(R u71 Z717 71),Z4020,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1549,Z2348,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨(R u91 Z926 91),Z4105,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1784,Z2459,(R u120 Z3298 120)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3591,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1139 71),(R u71 Z1988 71),(R u120 Z2685 120)⟩,⟨⟨Z599,Z3787,Z599,Z599⟩,Z1416,Z2256,Z2824⟩,⟨⟨Z769,Z4038,Z769,Z769⟩,(R u1 Z1656 1),Z2371,(R u57 Z3122 57)⟩,⟨⟨Z973,Z4123,Z973,Z973⟩,Z1828,(R u57 Z2499 57),Z3331⟩⟩,⟨⟨⟨Z448,Z3653,Z448,Z448⟩,(R u57 Z1223 57),Z2038,Z2713⟩,⟨⟨(R u6 Z638 6),Z3837,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1454,Z2272,Z2847⟩,⟨⟨(R u65 Z824 65),Z4056,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1707,Z2392,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z1001,Z4141,Z1001,Z1001⟩,Z1860,(R Z2567 u58 58),Z3384⟩⟩⟩,⟨⟨⟨⟨Z161,Z3469,Z161,Z161⟩,Z1057,(R u6 Z1915 6),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u91 Z516 91),Z3719,(R u91 Z516 91),(R u91 Z516 91)⟩,(R (R Z1317 u89 89) u122 122),Z2117,Z2770⟩,⟨⟨Z686,Z3879,Z686,Z686⟩,Z1513,Z2333,(R u120 Z2909 120)⟩,⟨⟨Z884,(R (R Z4092 u32 32) u96 96),Z884,Z884⟩,Z1751,Z2424,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3545,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1102 70),(R u70 Z1951 70),(R Z2668 u56 56)⟩,⟨⟨Z564,Z3763,Z564,Z564⟩,Z1390,(R (R (R Z2194 u41 41) u44 44) u59 59),(R u120 Z2793 120)⟩,⟨⟨(R u71 Z726 71),Z4024,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u91 Z1572 91),Z2357,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u91 Z933 91),Z4110,(R u91 Z933 91),(R u91 Z933 91)⟩,(R Z1795 u67 67),Z2468,(R u120 Z3307 120)⟩⟩,⟨⟨⟨(R u105 (R u65 Z412 65) 105),Z3610,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,(R u71 Z1148 71),(R u71 Z1997 71),Z2689⟩,⟨⟨Z610,Z3803,Z610,Z610⟩,Z1428,Z2260,(R u120 Z2834 120)⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z4042,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,(R u65 Z1673 65),Z2377,Z3172⟩,⟨⟨Z978,Z4127,Z978,Z978⟩,Z1837,(R u57 Z2506 57),Z3339⟩⟩,⟨⟨⟨Z459,Z3661,Z459,Z459⟩,(R u57 Z1235 57),(R u120 Z2045 120),Z2724⟩,⟨⟨(R u6 Z647 6),Z3854,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1468,(R Z2297 u41 41),(R u120 Z2886 120)⟩,⟨⟨Z847,Z4061,Z847,Z847⟩,Z1721,Z2396,Z3211⟩,⟨⟨Z1013,Z4146,Z1013,Z1013⟩,(R Z1874 u5 5),(R (R Z2588 u113 113) u122 122),Z3390⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3495,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u6 Z1074 6),(R u6 Z1923 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z528,Z3735,Z528,Z528⟩,(R Z1321 u122 122),(R (R (R Z2141 u41 41) u44 44) u58 58),(R u120 Z2780 120)⟩,⟨⟨(R u7 Z695 7),Z3883,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1525,Z2337,(R u57 Z2925 57)⟩,⟨⟨(R Z894 u66 66),(R (R Z4096 u32 32) u96 96),(R Z894 u66 66),(R Z894 u66 66)⟩,Z1763,Z2430,Z3267⟩⟩,⟨⟨⟨Z368,Z3564,Z368,Z368⟩,(R u7 Z1118 7),(R u7 Z1967 7),Z2677⟩,⟨⟨Z575,Z3775,Z575,Z575⟩,(R (R Z1400 u27 27) u32 32),(R u105 Z2209 105),Z2804⟩,⟨⟨(R u71 Z732 71),Z4029,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u91 Z1578 91),Z2361,(R Z3104 u122 122)⟩,⟨⟨(R u91 Z942 91),Z4114,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1800,Z2484,Z3319⟩⟩,⟨⟨⟨Z428,Z3629,Z428,Z428⟩,(R u71 Z1155 71),(R u71 Z2003 71),Z2693⟩,⟨⟨Z619,Z3817,Z619,Z619⟩,Z1433,Z2264,(R u120 Z2838 120)⟩,⟨⟨(R u1 Z798 1),Z4047,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u105 (R u65 Z1684 65) 105),Z2382,(R Z3181 u58 58)⟩,⟨⟨Z982,Z4132,Z982,Z982⟩,Z1846,Z2547,Z3353⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3670,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1274,(R u120 Z2054 120),Z2742⟩,⟨⟨(R u6 Z653 6),Z3861,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1479 u89 89) u125 125),(R Z2302 u41 41),(R u120 Z2890 120)⟩,⟨⟨Z858,Z4079,Z858,Z858⟩,Z1730,Z2404,(R Z3232 u59 59)⟩,⟨⟨(R Z1027 u5 5),Z4151,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1883,(R Z2593 u122 122),Z3422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3434,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1041,Z4157,Z1041,Z1041⟩,Z1895,(R Z2615 u59 59)⟩,⟨⟨Z481,Z3708,Z481,Z481⟩,(R Z1292 u58 58),(R u121 (R u105 Z2100 105) 121),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u70 Z670 70),Z3868,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1488,(R u105 Z2315 105),(R u120 Z2899 120)⟩,⟨⟨Z872,Z4084,Z872,Z872⟩,(R Z1742 u66 66),Z2413,(R Z3237 u59 59)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3510,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1089 70),(R u70 Z1940 70),Z2655⟩,⟨⟨(R Z553 u44 44),Z3749,(R Z553 u44 44),(R Z553 u44 44)⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),(R u105 Z2150 105),Z2785⟩,⟨⟨(R u7 Z704 7),Z4016,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1531 u96 96),Z2343,(R (R (R Z3073 u44 44) u58 58) u59 59)⟩,⟨⟨Z905,Z4102,Z905,Z905⟩,Z1777,Z2449,Z3293⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3582,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1127 7),(R u7 Z1976 7),Z2682⟩,⟨⟨Z580,Z3783,Z580,Z580⟩,(R u91 Z1410 91),Z2252,Z2820⟩,⟨⟨(R (R Z760 u8 8) u32 32),(R (R Z4035 u32 32) u96 96),(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,(R u1 Z1647 1),Z2367,(R u57 Z3116 57)⟩,⟨⟨Z956,Z4120,Z956,Z956⟩,(R Z1825 u44 44),(R u57 Z2493 57),Z3325⟩⟩,⟨⟨⟨Z440,Z3645,Z440,Z440⟩,(R u120 Z1196 120),Z2022,Z2706⟩,⟨⟨(R Z632 u69 69),Z3830,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1451,Z2269,Z2844⟩,⟨⟨(R u1 Z809 1),Z4053,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1701,Z2388,Z3200⟩,⟨⟨Z994,Z4138,Z994,Z994⟩,Z1851,(R Z2562 u58 58),Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3443,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1051 u69 69),Z4165,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u6 Z1909 6),(R Z2620 u59 59)⟩,⟨⟨Z507,Z3715,Z507,Z507⟩,Z1306,(R u121 (R u105 Z2107 105) 121),Z2760⟩,⟨⟨(R u70 Z677 70),Z3876,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1500,Z2330,(R u120 Z2906 120)⟩,⟨⟨Z878,Z4089,Z878,Z878⟩,Z1746,Z2418,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3524,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1097 70),(R u70 Z1947 70),Z2662⟩,⟨⟨Z559,Z3759,Z559,Z559⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),Z2170,(R u120 Z2790 120)⟩,⟨⟨(R u71 Z720 71),Z4021,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1550,Z2351,(R (R Z3078 u44 44) u58 58)⟩,⟨⟨Z928,Z4106,Z928,Z928⟩,Z1786,(R Z2460 u44 44),(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R u105 (R u65 Z403 65) 105),Z3593,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,(R u71 Z1142 71),(R u71 Z1991 71),(R u120 Z2686 120)⟩,⟨⟨(R Z601 u5 5),Z3789,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1417,Z2257,(R Z2829 u56 56)⟩,⟨⟨Z772,Z4039,Z772,Z772⟩,(R u1 Z1659 1),Z2372,(R u57 Z3123 57)⟩,⟨⟨Z975,Z4124,Z975,Z975⟩,Z1830,(R u57 Z2502 57),Z3333⟩⟩,⟨⟨⟨Z450,Z3654,Z450,Z450⟩,(R u57 Z1225 57),(R u120 Z2040 120),Z2721⟩,⟨⟨(R u6 Z641 6),Z3839,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1456,Z2273,Z2849⟩,⟨⟨(R u65 Z830 65),Z4057,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1710,Z2393,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z1002,Z4142,Z1002,Z1002⟩,Z1863,Z2579,Z3385⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3470,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u6 Z1063 6),(R u6 Z1918 6),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u91 Z519 91),Z3721,(R u91 Z519 91),(R u91 Z519 91)⟩,(R (R Z1318 u89 89) u122 122),Z2135,Z2771⟩,⟨⟨(R u7 Z688 7),Z3880,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1514,Z2334,(R u120 Z2910 120)⟩,⟨⟨Z886,(R (R Z4093 u32 32) u96 96),Z886,Z886⟩,Z1752,Z2425,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3546,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1103 70),Z1952,(R u120 Z2674 120)⟩,⟨⟨Z567,Z3769,Z567,Z567⟩,Z1391,(R (R Z2195 u44 44) u59 59),(R u120 Z2794 120)⟩,⟨⟨(R u71 Z727 71),Z4025,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u91 Z1573 91),Z2358,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u91 Z935 91),Z4111,(R u91 Z935 91),(R u91 Z935 91)⟩,(R Z1796 u67 67),Z2472,(R Z3313 u96 96)⟩⟩,⟨⟨⟨Z421,Z3611,Z421,Z421⟩,(R u71 Z1150 71),(R u71 Z1999 71),(R u120 Z2690 120)⟩,⟨⟨Z612,Z3806,Z612,Z612⟩,Z1429,Z2261,(R u120 Z2835 120)⟩,⟨⟨(R (R Z790 u72 72) u96 96),Z4043,(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,(R u105 (R u65 Z1675 65) 105),Z2378,Z3178⟩,⟨⟨Z979,Z4129,Z979,Z979⟩,Z1839,Z2511,Z3341⟩⟩,⟨⟨⟨Z460,Z3663,Z460,Z460⟩,Z1269,Z2048,Z2725⟩,⟨⟨(R u6 Z648 6),Z3858,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1476 u89 89) u125 125),(R Z2299 u41 41),(R u120 Z2887 120)⟩,⟨⟨Z849,Z4062,Z849,Z849⟩,Z1722,Z2398,Z3219⟩,⟨⟨Z1019,Z4147,Z1019,Z1019⟩,(R Z1875 u5 5),(R (R Z2589 u113 113) u122 122),Z3412⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3500,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u6 Z1076 6),(R u6 Z1924 6),Z2647⟩,⟨⟨Z533,Z3737,Z533,Z533⟩,(R u91 Z1353 91),(R (R Z2142 u41 41) u58 58),(R u120 Z2781 120)⟩,⟨⟨(R u7 Z697 7),Z3884,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1526,Z2339,(R u57 Z2927 57)⟩,⟨⟨(R Z896 u66 66),(R (R Z4097 u32 32) u96 96),(R Z896 u66 66),(R Z896 u66 66)⟩,(R Z1768 u3 3),Z2431,Z3270⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3566,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1120 7),(R u7 Z1968 7),(R u120 Z2678 120)⟩,⟨⟨Z576,Z3776,Z576,Z576⟩,(R u91 Z1403 91),(R u105 Z2211 105),Z2806⟩,⟨⟨Z735,Z4030,Z735,Z735⟩,(R u91 Z1579 91),Z2362,(R u57 Z3106 57)⟩,⟨⟨(R Z947 u67 67),Z4115,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1811,Z2485,Z3320⟩⟩,⟨⟨⟨Z431,Z3632,Z431,Z431⟩,(R u71 Z1156 71),(R u71 Z2004 71),Z2697⟩,⟨⟨Z622,Z3818,Z622,Z622⟩,Z1434,Z2265,(R u120 Z2839 120)⟩,⟨⟨(R u1 Z800 1),Z4049,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1693,Z2383,Z3182⟩,⟨⟨Z984,Z4133,Z984,Z984⟩,Z1847,Z2548,Z3372⟩⟩,⟨⟨⟨(R Z471 u66 66),Z3689,(R Z471 u66 66),(R Z471 u66 66)⟩,Z1275,(R Z2059 u72 72),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u70 Z661 70),Z3862,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1480 u89 89) u125 125),Z2304,(R u120 Z2891 120)⟩,⟨⟨Z860,Z4080,Z860,Z860⟩,Z1731,Z2409,(R Z3233 u59 59)⟩,⟨⟨Z1032,Z4152,Z1032,Z1032⟩,Z1884,Z2594,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3437,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1043,Z4159,Z1043,Z1043⟩,(R Z1900 u69 69),(R Z2616 u59 59)⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3710,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,(R Z1293 u58 58),(R u121 (R u105 Z2102 105) 121),Z2753⟩,⟨⟨(R u70 Z673 70),Z3873,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1490,(R u105 Z2320 105),(R u120 Z2900 120)⟩,⟨⟨Z873,Z4085,Z873,Z873⟩,(R Z1743 u66 66),Z2414,Z3245⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3512,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1091 70),(R u70 Z1941 70),Z2656⟩,⟨⟨Z554,Z3756,Z554,Z554⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),Z2154,Z2786⟩,⟨⟨(R u7 Z706 7),Z4018,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1533 u96 96),Z2345,(R (R Z3074 u58 58) u59 59)⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z4103,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1778,(R Z2456 u44 44),(R u120 Z3295 120)⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3583,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u7 Z1129 7),(R u7 Z1977 7),Z2683⟩,⟨⟨Z590,Z3784,Z590,Z590⟩,(R u91 Z1411 91),Z2254,Z2821⟩,⟨⟨(R (R Z763 u8 8) u32 32),Z4036,(R (R Z763 u8 8) u32 32),(R (R Z763 u8 8) u32 32)⟩,(R u1 Z1650 1),Z2368,(R u57 Z3117 57)⟩,⟨⟨Z959,Z4121,Z959,Z959⟩,Z1826,(R u57 Z2496 57),Z3327⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3651,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u120 Z1202 120),(R (R Z2034 u8 8) u56 56),Z2707⟩,⟨⟨Z633,Z3833,Z633,Z633⟩,Z1452,Z2270,Z2845⟩,⟨⟨(R u1 Z811 1),Z4054,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1704,Z2389,Z3204⟩,⟨⟨Z998,Z4139,Z998,Z998⟩,Z1852,(R Z2563 u58 58),Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3445,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1053 u69 69),Z4166,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u6 Z1912 6),Z2630⟩,⟨⟨(R u91 Z510 91),Z3716,(R u91 Z510 91),(R u91 Z510 91)⟩,Z1309,(R u121 (R u105 Z2109 105) 121),Z2761⟩,⟨⟨(R u70 Z679 70),Z3877,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1502 u32 32),Z2331,(R u120 Z2907 120)⟩,⟨⟨Z880,(R (R Z4090 u32 32) u96 96),Z880,Z880⟩,Z1748,Z2420,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3528,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1099 70),(R u70 Z1949 70),Z2663⟩,⟨⟨Z560,Z3760,Z560,Z560⟩,Z1375,(R (R (R Z2191 u41 41) u44 44) u59 59),(R u120 Z2791 120)⟩,⟨⟨(R u71 Z721 71),Z4022,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1555 u27 27) u32 32),Z2353,Z3095⟩,⟨⟨(R u91 Z929 91),Z4107,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1789,(R Z2461 u44 44),Z3302⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3596,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1144 71),(R u71 Z1993 71),Z2687⟩,⟨⟨(R Z602 u5 5),Z3799,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1421,Z2258,(R Z2830 u56 56)⟩,⟨⟨Z778,Z4040,Z778,Z778⟩,(R Z1661 u41 41),Z2374,(R u57 Z3124 57)⟩,⟨⟨Z976,Z4125,Z976,Z976⟩,Z1832,(R u57 Z2503 57),Z3335⟩⟩,⟨⟨⟨Z451,Z3656,Z451,Z451⟩,(R u57 Z1226 57),Z2042,Z2722⟩,⟨⟨(R u6 Z642 6),Z3840,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1457,Z2276,Z2850⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4058,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R Z1716 u2 2),Z2394,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z1003,Z4144,Z1003,Z1003⟩,Z1866,Z2580,Z3386⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3472,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u6 Z1067 6),(R u6 Z1920 6),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z522 u67 67),Z3722,(R Z522 u67 67),(R Z522 u67 67)⟩,(R (R Z1319 u89 89) u122 122),(R (R (R Z2138 u41 41) u44 44) u58 58),(R Z2776 u56 56)⟩,⟨⟨(R u7 Z691 7),Z3881,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1516,Z2335,(R u120 Z2911 120)⟩,⟨⟨Z889,(R (R Z4094 u32 32) u96 96),Z889,Z889⟩,Z1754,Z2427,Z3264⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3550,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1105,(R u7 Z1962 7),Z2675⟩,⟨⟨Z570,Z3771,Z570,Z570⟩,Z1395,(R u105 Z2198 105),Z2796⟩,⟨⟨(R u71 Z729 71),Z4026,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1575,Z2359,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z937,Z4112,Z937,Z937⟩,(R Z1798 u67 67),Z2482,Z3317⟩⟩,⟨⟨⟨Z424,Z3613,Z424,Z424⟩,(R u71 Z1152 71),(R u71 Z2000 71),(R u120 Z2691 120)⟩,⟨⟨Z616,Z3810,Z616,Z616⟩,Z1430,Z2262,(R u120 Z2836 120)⟩,⟨⟨(R (R Z791 u72 72) u96 96),Z4045,(R (R Z791 u72 72) u96 96),(R (R Z791 u72 72) u96 96)⟩,(R u65 Z1679 65),Z2380,(R Z3179 u58 58)⟩,⟨⟨Z980,Z4130,Z980,Z980⟩,Z1841,Z2541,Z3351⟩⟩,⟨⟨⟨Z463,Z3665,Z463,Z463⟩,Z1270,(R u120 Z2049 120),Z2726⟩,⟨⟨(R u6 Z650 6),Z3859,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1477 u89 89) u125 125),Z2300,(R u120 Z2888 120)⟩,⟨⟨Z854,(R (R Z4077 u32 32) u96 96),Z854,Z854⟩,Z1725,Z2399,Z3225⟩,⟨⟨Z1022,Z4148,Z1022,Z1022⟩,Z1880,(R (R Z2591 u113 113) u122 122),Z3413⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3501,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u6 Z1077 6),(R u6 Z1925 6),Z2649⟩,⟨⟨Z538,Z3739,Z538,Z538⟩,(R u91 Z1354 91),(R (R Z2143 u44 44) u58 58),(R u120 Z2782 120)⟩,⟨⟨(R u7 Z700 7),Z3885,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1528 u96 96),Z2340,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨(R Z897 u66 66),(R (R Z4099 u32 32) u96 96),(R Z897 u66 66),(R Z897 u66 66)⟩,(R Z1769 u3 3),Z2433,Z3276⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3568,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1122 7),(R u7 Z1971 7),(R u120 Z2679 120)⟩,⟨⟨Z577,Z3778,Z577,Z577⟩,(R u91 Z1404 91),Z2214,Z2817⟩,⟨⟨Z739,Z4031,Z739,Z739⟩,(R Z1584 u96 96),Z2363,(R u57 Z3110 57)⟩,⟨⟨Z951,Z4116,Z951,Z951⟩,(R Z1820 u44 44),Z2486,Z3321⟩⟩,⟨⟨⟨Z433,Z3633,Z433,Z433⟩,Z1158,Z2005,Z2700⟩,⟨⟨Z625,Z3823,Z625,Z625⟩,Z1439,Z2266,(R u120 Z2840 120)⟩,⟨⟨(R u1 Z802 1),(R (R Z4050 u32 32) u96 96),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1695,Z2384,(R Z3183 u58 58)⟩,⟨⟨Z986,Z4134,Z986,Z986⟩,Z1848,Z2551,Z3373⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3690,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1277,(R u121 (R u105 Z2093 105) 121),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u70 Z664 70),Z3863,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1481,Z2306,(R u120 Z2892 120)⟩,⟨⟨Z863,Z4081,Z863,Z863⟩,Z1733,Z2410,(R Z3234 u59 59)⟩,⟨⟨Z1035,Z4153,Z1035,Z1035⟩,Z1886,Z2597,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3439,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z1045,Z4160,Z1045,Z1045⟩,(R Z1901 u69 69),(R Z2618 u59 59)⟩,⟨⟨(R u91 Z503 91),Z3712,(R u91 Z503 91),(R u91 Z503 91)⟩,(R Z1294 u58 58),(R u121 (R u105 Z2104 105) 121),Z2758⟩,⟨⟨(R u70 Z674 70),Z3874,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1491,(R Z2326 u125 125),(R u120 Z2902 120)⟩,⟨⟨Z875,Z4087,Z875,Z875⟩,(R Z1744 u66 66),Z2415,Z3246⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3517,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1093 70),(R u70 Z1944 70),Z2657⟩,⟨⟨Z555,Z3757,Z555,Z555⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),Z2161,Z2787⟩,⟨⟨(R u71 Z714 71),(R (R Z4019 u32 32) u96 96),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1534,Z2346,(R (R (R Z3075 u44 44) u58 58) u59 59)⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z4104,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1780,(R Z2458 u44 44),Z3296⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3589,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1130 7),(R u7 Z1978 7),(R u120 Z2684 120)⟩,⟨⟨Z596,Z3786,Z596,Z596⟩,Z1415,Z2255,Z2823⟩,⟨⟨Z766,Z4037,Z766,Z766⟩,(R u1 Z1653 1),Z2369,(R u57 Z3118 57)⟩,⟨⟨Z972,Z4122,Z972,Z972⟩,Z1827,(R u57 Z2497 57),Z3328⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3652,(R Z443 u2 2),(R Z443 u2 2)⟩,(R (R Z1210 u72 72) u96 96),(R (R Z2035 u8 8) u56 56),Z2712⟩,⟨⟨(R u6 Z635 6),Z3835,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1453,Z2271,Z2846⟩,⟨⟨(R u65 Z821 65),Z4055,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1705,Z2390,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z999,Z4140,Z999,Z999⟩,Z1858,(R Z2565 u58 58),Z3382⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3446,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R Z1054 u69 69),Z4167,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u6 Z1914 6),Z2639⟩,⟨⟨(R u91 Z512 91),Z3718,(R u91 Z512 91),(R u91 Z512 91)⟩,Z1312,(R u105 Z2112 105),Z2762⟩,⟨⟨Z682,Z3878,Z682,Z682⟩,Z1512,Z2332,(R u120 Z2908 120)⟩,⟨⟨Z882,(R (R Z4091 u32 32) u96 96),Z882,Z882⟩,Z1749,Z2422,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3534,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u70 Z1100 70),(R u70 Z1950 70),Z2667⟩,⟨⟨Z563,Z3762,Z563,Z563⟩,Z1389,(R (R (R Z2193 u41 41) u44 44) u59 59),(R u120 Z2792 120)⟩,⟨⟨(R u71 Z723 71),Z4023,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u91 Z1571 91),Z2356,Z3098⟩,⟨⟨Z931,Z4108,Z931,Z931⟩,(R Z1794 u67 67),Z2467,(R u120 Z3304 120)⟩⟩,⟨⟨⟨(R u105 (R u65 Z409 65) 105),Z3602,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,(R u71 Z1146 71),(R u71 Z1994 71),Z2688⟩,⟨⟨Z609,Z3801,Z609,Z609⟩,(R Z1427 u96 96),Z2259,(R u120 Z2833 120)⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z4041,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,(R u65 Z1670 65),Z2376,Z3158⟩,⟨⟨Z977,Z4126,Z977,Z977⟩,Z1836,(R u57 Z2505 57),Z3337⟩⟩,⟨⟨⟨Z457,Z3658,Z457,Z457⟩,(R u57 Z1234 57),(R u120 Z2043 120),Z2723⟩,⟨⟨(R u6 Z644 6),Z3841,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1462,Z2278,Z2858⟩,⟨⟨Z845,Z4060,Z845,Z845⟩,Z1720,Z2395,(R Z3210 u122 122)⟩,⟨⟨Z1004,Z4145,Z1004,Z1004⟩,Z1869,Z2583,Z3388⟩⟩⟩,⟨⟨⟨⟨Z187,Z3491,Z187,Z187⟩,(R u6 Z1073 6),(R u6 Z1921 6),(R Z2645 u123 123)⟩,⟨⟨Z527,Z3733,Z527,Z527⟩,(R (R Z1320 u89 89) u122 122),(R (R (R Z2140 u41 41) u44 44) u58 58),(R Z2777 u56 56)⟩,⟨⟨(R u7 Z694 7),Z3882,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1517,Z2336,(R u57 Z2923 57)⟩,⟨⟨(R Z892 u66 66),(R (R Z4095 u32 32) u96 96),(R Z892 u66 66),(R Z892 u66 66)⟩,Z1760,Z2429,Z3265⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3563,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1110,(R u7 Z1965 7),Z2676⟩,⟨⟨Z574,Z3773,Z574,Z574⟩,(R (R Z1396 u27 27) u32 32),(R u105 Z2200 105),Z2797⟩,⟨⟨(R u71 Z730 71),Z4027,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1576,Z2360,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u91 Z939 91),Z4113,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1799,Z2483,Z3318⟩⟩,⟨⟨⟨Z425,Z3620,Z425,Z425⟩,(R u71 Z1153 71),(R u71 Z2002 71),(R u120 Z2692 120)⟩,⟨⟨Z618,Z3816,Z618,Z618⟩,Z1431,Z2263,(R u120 Z2837 120)⟩,⟨⟨Z792,Z4046,Z792,Z792⟩,(R u105 (R u65 Z1681 65) 105),Z2381,(R Z3180 u58 58)⟩,⟨⟨Z981,Z4131,Z981,Z981⟩,Z1842,Z2545,Z3352⟩⟩,⟨⟨⟨Z466,Z3666,Z466,Z466⟩,Z1272,(R u120 Z2051 120),Z2736⟩,⟨⟨(R u6 Z651 6),Z3860,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1478 u125 125),(R Z2301 u41 41),(R u120 Z2889 120)⟩,⟨⟨Z856,Z4078,Z856,Z856⟩,Z1727,Z2401,Z3231⟩,⟨⟨(R Z1025 u5 5),Z4150,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1881,(R (R Z2592 u113 113) u122 122),Z3417⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3505,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1079,(R u70 Z1935 70),Z2650⟩,⟨⟨(R Z551 u44 44),Z3742,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u91 Z1356 91),(R u105 Z2147 105),(R u120 Z2783 120)⟩,⟨⟨(R u7 Z701 7),Z3886,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1529 u96 96),Z2341,Z3052⟩,⟨⟨Z898,(R (R Z4100 u32 32) u96 96),Z898,Z898⟩,Z1773,Z2434,Z3291⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3569,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1124 7),(R u7 Z1973 7),(R u120 Z2680 120)⟩,⟨⟨Z578,Z3780,Z578,Z578⟩,(R u91 Z1405 91),(R Z2221 u123 123),Z2818⟩,⟨⟨Z746,Z4032,Z746,Z746⟩,Z1640,Z2365,(R u57 Z3111 57)⟩,⟨⟨Z953,Z4117,Z953,Z953⟩,(R Z1823 u44 44),Z2487,Z3322⟩⟩,⟨⟨⟨Z434,Z3641,Z434,Z434⟩,Z1164,Z2011,Z2701⟩,⟨⟨(R Z627 u69 69),Z3824,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1440,Z2267,(R u120 Z2841 120)⟩,⟨⟨(R u1 Z804 1),Z4051,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1696,Z2385,Z3198⟩,⟨⟨Z988,Z4135,Z988,Z988⟩,Z1849,Z2553,Z3375⟩⟩,⟨⟨⟨Z474,Z3696,Z474,Z474⟩,Z1286,(R u121 (R u105 Z2096 105) 121),(R Z2750 u125 125)⟩,⟨⟨(R u70 Z667 70),Z3864,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1486,(R u105 Z2307 105),(R u120 Z2896 120)⟩,⟨⟨(R Z866 u2 2),Z4082,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1736,Z2411,Z3235⟩,⟨⟨Z1037,Z4155,Z1037,Z1037⟩,Z1890,Z2600,Z3427⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458783 ok2458783)
