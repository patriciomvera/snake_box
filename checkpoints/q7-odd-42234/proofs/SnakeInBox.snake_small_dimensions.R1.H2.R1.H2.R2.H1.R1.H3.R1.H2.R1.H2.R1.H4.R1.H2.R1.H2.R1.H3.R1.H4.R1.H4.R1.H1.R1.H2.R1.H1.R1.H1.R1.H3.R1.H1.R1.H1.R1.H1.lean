import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s1847690 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 3506485) (lf 548871) (lf 548871)) (node (lf 127005875364007) (lf 126456320278586) (lf 127005875364007) (lf 127005875364007)) (lf 140200551833775) (lf 13134550210374361710628)) (node (node (lf 401425) (lf 3391859) (lf 401425) (lf 401425)) (node (lf 7449600047) (lf 139653412798566) (lf 7449600047) (lf 7449600047)) (lf 58829979639883) (lf 131407411962027)) (node (node (lf 828746454143238280) (lf 139271) (lf 828746454143238280) (lf 828746454143238280)) (lf 9076653869361651925158) (lf 14698586323) (lf 130857723297968)) (node (node (lf 35736342749209) (lf 98966247473176) (lf 35736342749209) (lf 35736342749209)) (lf 846779546229620890) (lf 68725718605901) (lf 70927023808577))) (node (node (node (lf 172037) (lf 3375425) (lf 172037) (lf 172037)) (node (lf 8560118009301034123400) (lf 14227767368) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691323553) (lf 56631493189671)) (node (node (lf 12013723795) (lf 3416479) (lf 12013723795) (lf 12013723795)) (lf 11879702697) (lf 6241755211) (lf 13429720636300764741676)) (node (node (lf 120407194820755) (lf 704519) (lf 120407194820755) (lf 120407194820755)) (lf 35737953542185) (lf 120960574963860) (lf 17114800375)) (node (node (lf 3422871587) (lf 100066832859176) (lf 3422871587) (lf 3422871587)) (lf 106115557187765) (lf 1135028616763637916) (lf 3449251))) (node (node (node (lf 40134926082057) (lf 3440987) (lf 40134926082057) (lf 40134926082057)) (node (lf 837765199746654370) (lf 136353669906516) (lf 837765199746654370) (lf 837765199746654370)) (lf 14161600707) (lf 66527500755017)) (node (node (lf 117110136316053) (lf 10201636888) (lf 117110136316053) (lf 117110136316053)) (lf 12148170899) (lf 6376005711) (lf 1957999)) (node (node (lf 12684861595) (lf 17046757502) (lf 12684861595) (lf 12684861595)) (lf 101717107875993) (lf 8120885321) (lf 70926889492573)) (node (node (lf 55528357437477) (lf 105565196386356) (lf 55528357437477) (lf 55528357437477)) (lf 9298023808194401697964) (lf 122610177917086) (lf 3293455))) (node (node (node (lf 1679533) (lf 3539301) (lf 1679533) (lf 1679533)) (node (lf 15906218155) (lf 138553095848026) (lf 15906218155) (lf 15906218155)) (lf 1630279) (lf 16712016041)) (node (node (lf 711652314142883974) (lf 1089622) (lf 711652314142883974) (lf 711652314142883974)) (lf 846777897163571364) (lf 16040845519) (lf 17114718415)) (node (node (lf 4228112407) (lf 1187926) (lf 4228112407) (lf 4228112407)) (lf 1531963) (lf 12765570287955625000986) (lf 1720445434923434078)) (node (node (lf 8412526037914533249156) (lf 12214517814) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 69823216672799) (lf 106993846205060452603936802) (lf 3309861)))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 1204357) (lf 1204357)) (node (lf 8486322024707295297670) (lf 139650460008506) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9371810785588751548574) (lf 130307497681093)) (node (node (lf 1450129) (lf 3539315) (lf 1450129) (lf 1450129)) (node (lf 16040468655) (lf 138555109113976) (lf 16040468655) (lf 16040468655)) (lf 120410416455883) (lf 1071986469458690218)) (node (node (lf 50029725442067) (lf 11274616839) (lf 50029725442067) (lf 50029725442067)) (lf 9076653868811560468630) (lf 14698569875) (lf 129757943038128)) (node (node (lf 53330676293657) (lf 10201137176) (lf 53330676293657) (lf 53330676293657)) (lf 68723839311931) (lf 68725987057693) (lf 70926889394241))) (node (node (node (lf 1220741) (lf 3547567) (lf 1220741) (lf 1220741)) (node (lf 58827831877675) (lf 15301640264) (lf 58827831877675) (lf 58827831877675)) (lf 869299194305118384) (lf 13208337187768711561254)) (node (node (lf 1220629) (lf 3539325) (lf 1220629) (lf 1220629)) (lf 12953460905) (lf 14027432139) (lf 15906726061)) (node (node (lf 981871590655615122) (lf 786439) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279119913) (lf 5839052823) (lf 17114783927)) (node (node (lf 15235063971) (lf 116559507521576) (lf 15235063971) (lf 15235063971)) (lf 103916399665325) (lf 69825498701911) (lf 3178761))) (node (node (node (lf 630801) (lf 3342685) (lf 630801) (lf 630801)) (node (lf 3288703019) (lf 786518) (lf 3288703019) (lf 3288703019)) (lf 1613893) (lf 66527500738601)) (node (node (lf 7822230220957683957892) (lf 12080685108) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12550824099) (lf 6375989319) (lf 69826438324303)) (node (node (lf 14832378013) (lf 11275477032) (lf 14832378013) (lf 14832378013)) (lf 106115288703129) (lf 8120967253) (lf 14020102025498287898684)) (node (node (lf 88255274378863047984037892) (lf 119858847760436) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9298023808193998979228) (lf 8657838175) (lf 3195157))) (node (node (node (lf 9961593105864873607174) (lf 3457383) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12684992677) (lf 15704342624) (lf 12684992677) (lf 12684992677)) (lf 56630687948871) (lf 59930565173323)) (node (node (lf 1253401) (lf 1089632) (lf 1253401) (lf 1253401)) (lf 846777897163456660) (lf 14027448525) (lf 140203773485263)) (node (node (lf 10805829787) (lf 1187936) (lf 10805829787) (lf 10805829787)) (lf 105016045559979) (lf 122610379350219) (lf 140204310388927)) (node (node (lf 30239321546787) (lf 126456051843126) (lf 30239321546787) (lf 30239321546787)) (lf 106115691405471) (lf 15369789603) (lf 3457321)))) (node (node (node (node (lf 1335431) (lf 3277113) (lf 1335431) (lf 1335431)) (node (lf 89464347826477860678582308) (lf 119859653066816) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1581121) (lf 1062977070778040484)) (node (node (lf 1812111379) (lf 3424633) (lf 1812111379) (lf 1812111379)) (lf 12819226791) (lf 129207314784459) (lf 1941613)) (node (node (lf 10404224882845128286226) (lf 12214919222) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 31339772813337) (lf 51132995624981) (lf 203416228479026)) (node (node (lf 106113677910169) (lf 10201333784) (lf 106113677910169) (lf 106113677910169)) (lf 68723570860077) (lf 121510733455565) (lf 3195139))) (node (node (node (lf 73735) (lf 3178833) (lf 73735) (lf 73735)) (node (lf 129204361732267) (lf 16912449608) (lf 129204361732267) (lf 129204361732267)) (lf 869298094524989600) (lf 9076870068535266394310)) (node (node (lf 46732801155093) (lf 3441023) (lf 46732801155093) (lf 46732801155093)) (lf 3959857203) (lf 14027432133) (lf 16980484325)) (node (node (lf 4093878299) (lf 15435874311) (lf 4093878299) (lf 4093878299)) (lf 66524816023577) (lf 12617996332616565440534) (lf 1693423836756508728)) (node (node (lf 15235113123) (lf 125355600674856) (lf 15235113123) (lf 15235113123)) (lf 139100906021021) (lf 69825364451407) (lf 3244301))) (node (node (node (lf 1286289) (lf 3514795) (lf 1286289) (lf 1286289)) (node (lf 4094042157) (lf 16643981398) (lf 4094042157) (lf 4094042157)) (lf 117111747289283) (lf 136904835916005)) (node (node (lf 47832447000599) (lf 12483338298) (lf 47832447000599) (lf 47832447000599)) (lf 33538661834789) (lf 14027448519) (lf 13503516619794991923246)) (node (node (lf 8117414157133615939732) (lf 12482723857) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614280857) (lf 8120967193) (lf 16980476124)) (node (node (lf 99517413499043) (lf 128654940913716) (lf 99517413499043) (lf 99517413499043)) (lf 69823350956087) (lf 6913040483) (lf 3277079))) (node (node (node (lf 1433735) (lf 3441003) (lf 1433735) (lf 1433735)) (node (lf 1433647) (lf 126459138850916) (lf 1433647) (lf 1433647)) (lf 126457663250566) (lf 58830516477995)) (node (node (lf 2214797333) (lf 15436128358) (lf 2214797333) (lf 2214797333)) (lf 11437260579666835947542) (lf 6107603027) (lf 9372022478413690945710)) (node (node (lf 10671579287) (lf 15704662122) (lf 10671579287) (lf 10671579287)) (lf 103916399583387) (lf 999920078253867162) (lf 140204243271870)) (node (node (lf 56628540203047) (lf 139650191573046) (lf 56628540203047) (lf 56628540203047)) (lf 140200686117047) (lf 15772442819) (lf 3260715)))) (node (node (node (node (lf 1597603) (lf 3522875) (lf 1597603) (lf 1597603)) (node (lf 101716705222821) (lf 128655746220096) (lf 101716705222821) (lf 101716705222821)) (lf 96718788228421268288176160) (lf 1892455)) (node (node (lf 10134659219) (lf 3187075) (lf 10134659219) (lf 10134659219)) (lf 35737416622121) (lf 981897982156300482) (lf 68726792478797)) (node (node (lf 102814874558611) (lf 12886007872) (lf 102814874558611) (lf 102814874558611)) (lf 66524816023607) (lf 121510330785989) (lf 1859795)) (node (node (lf 1335331) (lf 136349643374616) (lf 1335331) (lf 1335331)) (lf 68723839311901) (lf 139103053766813) (lf 3293443))) (node (node (node (lf 1122439) (lf 3408215) (lf 1122439) (lf 1122439)) (node (lf 102816082649251) (lf 14227865684) (lf 102816082649251) (lf 102816082649251)) (lf 13356277955) (lf 1908841)) (node (node (lf 117108257235091) (lf 1089543) (lf 117108257235091) (lf 117108257235091)) (lf 3691405331) (lf 15906480325) (lf 16980484269)) (node (node (lf 6241361941) (lf 16644104312) (lf 6241361941) (lf 6241361941)) (lf 136901614297269) (lf 5839167513) (lf 16712122552)) (node (node (lf 55528088969251) (lf 138549740404776) (lf 55528088969251) (lf 55528088969251)) (lf 139101174472861) (lf 105784551419033653416149022) (lf 3162383))) (node (node (node (lf 1417349) (lf 3375461) (lf 1417349) (lf 1417349)) (node (lf 7315365933) (lf 125358956118106) (lf 7315365933) (lf 7315365933)) (lf 1026932878448541828) (lf 136904835915945)) (node (node (lf 84023517438318590189256710) (lf 1089608) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11363464594523139899412) (lf 14966972619) (lf 16040943791)) (node (node (lf 6375612447) (lf 589841) (lf 6375612447) (lf 6375612447)) (lf 136901614182553) (lf 51133398278219) (lf 2089087)) (node (node (lf 125905692598437) (lf 102266795671606) (lf 125905692598437) (lf 125905692598437)) (lf 34638576148511) (lf 7181492323) (lf 3277083))) (node (node (node (lf 1695919) (lf 3285391) (lf 1695919) (lf 1695919)) (node (lf 4228243499) (lf 139653278580836) (lf 4228243499) (lf 4228243499)) (lf 1663051) (lf 131407546245323)) (node (node (lf 101715094446217) (lf 16644087928) (lf 101715094446217) (lf 101715094446217)) (lf 105015777091735) (lf 5839151123) (lf 15906709713)) (node (node (lf 14966579351) (lf 16912621692) (lf 14966579351) (lf 14966579351)) (lf 102816351084699) (lf 1810525) (lf 70927023841401)) (node (node (lf 100617059377319) (lf 12482953274) (lf 100617059377319) (lf 100617059377319)) (lf 105015911309471) (lf 57731139264549) (lf 3375413))))) (node (node (node (node (node (lf 286739) (lf 3522869) (lf 286739) (lf 286739)) (node (lf 6715398561535624495238) (lf 128655343566906) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200551833759) (lf 13134568224772871192612)) (node (node (lf 663569) (lf 3424627) (lf 663569) (lf 663569)) (node (lf 11879702699) (lf 136355146301546) (lf 11879702699) (lf 11879702699)) (lf 58829979607107) (lf 131407411765419)) (node (node (lf 828750302635278472) (lf 1105937) (lf 828750302635278472) (lf 828750302635278472)) (lf 9076653869361651925142) (lf 14295916739) (lf 1071986469257216176)) (node (node (lf 53328528793625) (lf 100065759117336) (lf 53328528793625) (lf 53328528793625)) (lf 855786745484361882) (lf 68725718605853) (lf 70927023611969))) (node (node (node (lf 303109) (lf 3408193) (lf 303109) (lf 303109)) (node (lf 8560118009301034107016) (lf 704584) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115557171377) (lf 61029808136231)) (node (node (lf 14161207443) (lf 3441021) (lf 14161207443) (lf 14161207443)) (lf 12953460911) (lf 7315497035) (lf 15906726117)) (node (node (lf 120409073901723) (lf 1106006) (lf 120409073901723) (lf 120409073901723)) (lf 35737953542169) (lf 117112082825364) (lf 16712130791)) (node (node (lf 6644129827) (lf 102265856147496) (lf 6644129827) (lf 6644129827)) (lf 106115557187757) (lf 1826911) (lf 3482023))) (node (node (node (lf 79791760533807327459983364) (lf 3490139) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1053937981860438178) (lf 138552693194836) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 14161633475) (lf 66527500754985)) (node (node (lf 117110136348821) (lf 11274616837) (lf 117110136348821) (lf 117110136348821)) (lf 12550856883) (lf 7449747535) (lf 69826438324327)) (node (node (lf 14832345243) (lf 10200743953) (lf 14832345243) (lf 14832345243)) (lf 136901614297257) (lf 5839069209) (lf 1711438235534458972)) (node (node (lf 55528894308389) (lf 12080185396) (lf 55528894308389) (lf 55528894308389)) (lf 9298023808194401697948) (lf 139652943790238) (lf 3326223))) (node (node (node (lf 918828892453732484) (lf 3359079) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 11879686309) (lf 139652607492186) (lf 11879686309) (lf 11879686309)) (lf 56629748359235) (lf 1117020816129425576)) (node (node (lf 819738705199775878) (lf 14630469637) (lf 819738705199775878) (lf 819738705199775878)) (lf 846777897163571348) (lf 8781650092566125297862) (lf 17114718383)) (node (node (lf 6375596055) (lf 14630469649) (lf 6375596055) (lf 6375596055)) (lf 11584834534455804051498) (lf 12765570287955624935450) (lf 1720445434923434046)) (node (node (lf 8412526040113556504708) (lf 119858981978166) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 96111964126363120197550110) (lf 15504023779) (lf 3211559)))) (node (node (node (node (lf 1335429) (lf 3473719) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 12885491776) (lf 1384489) (lf 1384489)) (lf 9371810785588751483038) (lf 130307766132933)) (node (node (lf 1712273) (lf 3252619) (lf 1712273) (lf 1712273)) (node (lf 11745452199) (lf 139654620758136) (lf 11745452199) (lf 11745452199)) (lf 129206509478091) (lf 1071986469458493610)) (node (node (lf 50031738724379) (lf 11275395112) (lf 50031738724379) (lf 50031738724379)) (lf 1515577) (lf 981901281160872082) (lf 811091)) (node (node (lf 87045020344130017658339344) (lf 116558433779736) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 33539064504365) (lf 68725718556749) (lf 70926620958785))) (node (node (node (lf 1351813) (lf 3227975) (lf 1351813) (lf 1351813)) (node (lf 58827831894059) (lf 15435874376) (lf 58827831894059) (lf 58827831894059)) (lf 869299194305118368) (lf 13208364209916567142438)) (node (node (lf 29138736029715) (lf 3359103) (lf 29138736029715) (lf 29138736029715)) (lf 7084346957107568115856) (lf 13758980293) (lf 139104127639781)) (node (node (lf 1286173) (lf 1106016) (lf 1286173) (lf 1286173)) (lf 66524279119897) (lf 52232641470535) (lf 16577781943)) (node (node (lf 11476983971) (lf 11274993704) (lf 11476983971) (lf 11476983971)) (lf 103916399665309) (lf 69825498701903) (lf 3227913))) (node (node (node (lf 368669) (lf 3318163) (lf 368669) (lf 368669)) (node (lf 3020251173) (lf 15301640278) (lf 3020251173) (lf 3020251173)) (lf 55530236715075) (lf 57731139051561)) (node (node (lf 1237015) (lf 12214255621) (lf 1237015) (lf 1237015)) (lf 12550824083) (lf 7449731143) (lf 69826438324271)) (node (node (lf 12684861589) (lf 12080783412) (lf 12684861589) (lf 12684861589)) (lf 136902151184565) (lf 6510256153) (lf 1711436585126035516)) (node (node (lf 95119098552483) (lf 12080382004) (lf 95119098552483) (lf 95119098552483)) (lf 1564735) (lf 6510338081) (lf 3227925))) (node (node (node (lf 1302673) (lf 3539303) (lf 1302673) (lf 1302673)) (node (lf 15906218149) (lf 16643981408) (lf 15906218149) (lf 15906218149)) (lf 98531217785703672605851654) (lf 59930565173291)) (node (node (lf 13745439023113) (lf 15301640197) (lf 13745439023113) (lf 13745439023113)) (lf 1499191) (lf 114912791199888) (lf 140203773485231)) (node (node (lf 10805829783) (lf 15301640209) (lf 10805829783) (lf 10805829783)) (lf 105016045559963) (lf 122610379350171) (lf 140204310257855)) (node (node (lf 56627600613411) (lf 128655075131446) (lf 56627600613411) (lf 56627600613411)) (lf 140200686117051) (lf 15772475619) (lf 3522857)))) (node (node (node (node (lf 1597575) (lf 3359035) (lf 1597575) (lf 1597575)) (node (lf 89464347826474012186542088) (lf 12885688384) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 35738356260913) (lf 1044961022799544484)) (node (node (lf 5570207763) (lf 3449251) (lf 5570207763) (lf 5570207763)) (lf 16040452263) (lf 129206509461699) (lf 68726792478821)) (node (node (lf 10404368998033204142098) (lf 12482723847) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524279136309) (lf 6241820693) (lf 2023651)) (node (node (lf 106113677893785) (lf 125354526933016) (lf 106113677893785) (lf 106113677893785)) (lf 35738221977645) (lf 139103053766869) (lf 3219847))) (node (node (node (lf 188423) (lf 3211601) (lf 188423) (lf 188423)) (node (lf 102815948431523) (lf 17046683720) (lf 102815948431523) (lf 102815948431523)) (lf 1597507) (lf 9076870068535266394278)) (node (node (lf 46732801187861) (lf 3473791) (lf 46732801187861) (lf 46732801187861)) (lf 3557187619) (lf 14832771277) (lf 15906676941)) (node (node (lf 6241361947) (lf 15436144742) (lf 6241361947) (lf 6241361947)) (lf 66524279021593) (lf 6510272597) (lf 136905775456441)) (node (node (lf 8338730055520019054755) (lf 126455112319016) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 106115557138605) (lf 69825364451359) (lf 3260685))) (node (node (node (lf 1417361) (lf 3195235) (lf 1417361) (lf 1417361)) (node (lf 7315267629) (lf 16912449622) (lf 7315267629) (lf 7315267629)) (lf 125908377182403) (lf 128108608659625)) (node (node (lf 47832446984211) (lf 12885426181) (lf 47832446984211) (lf 47832446984211)) (lf 11363464596172608782372) (lf 14966989007) (lf 16040943847)) (node (node (lf 1302559) (lf 12483436602) (lf 1302559) (lf 1302559)) (lf 106115288604825) (lf 8120770585) (lf 16980476092)) (node (node (lf 125905692565667) (lf 136351522422836) (lf 125905692565667) (lf 125905692565667)) (lf 69823350956079) (lf 7181475939) (lf 3162395))) (node (node (node (lf 1695879) (lf 3457387) (lf 1695879) (lf 1695879)) (node (lf 3288719403) (lf 128658162139236) (lf 3288719403) (lf 3288719403)) (lf 40136939708425) (lf 13355938164705535475786)) (node (node (lf 3825410069) (lf 15704342533) (lf 3825410069) (lf 3825410069)) (lf 11437233557518980268054) (lf 5704933443) (lf 16040960233)) (node (node (lf 12819095707) (lf 16643981329) (lf 12819095707) (lf 12819095707)) (lf 105015911276715) (lf 999920078253801626) (lf 140204243140798)) (node (node (lf 88859811120685952352403462) (lf 105565599039546) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 140200686117039) (lf 15772442787) (lf 3309867)))) (node (node (node (node (lf 873787397950718084) (lf 3178813) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8560118009301034123428) (lf 136352327729216) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 96718788228420168508112928) (lf 61029942616163)) (node (node (lf 10403094675) (lf 3219847) (lf 10403094675) (lf 10403094675)) (lf 35737416605737) (lf 1053955576194228418) (lf 68726792478765)) (node (node (lf 120407060603027) (lf 589831) (lf 120407060603027) (lf 120407060603027)) (lf 31339772715033) (lf 121510330785941) (lf 1859763)) (node (node (lf 2617548835) (lf 138548666662936) (lf 2617548835) (lf 2617548835)) (lf 68723570810925) (lf 139103053717709) (lf 3326211))) (node (node (node (lf 1237127) (lf 3424599) (lf 1237127) (lf 1237127)) (node (lf 129204361715875) (lf 125358553464916) (lf 129204361715875) (lf 129204361715875)) (lf 13624713411) (lf 66527500755045)) (node (node (lf 117108525670547) (lf 1187845) (lf 117108525670547) (lf 117108525670547)) (lf 12282405043) (lf 15906611405) (lf 139104127590605)) (node (node (lf 6241624093) (lf 16912449543) (lf 6241624093) (lf 6241624093)) (lf 106115288719529) (lf 6510272585) (lf 136905708339384)) (node (node (lf 29140078338083) (lf 139649252048936) (lf 29140078338083) (lf 29140078338083)) (lf 139100905971885) (lf 140202699612367) (lf 3211535))) (node (node (node (lf 1679493) (lf 3391845) (lf 1679493) (lf 1679493)) (node (lf 11879686315) (lf 126458467762266) (lf 11879686315) (lf 11879686315)) (lf 1026937276495052932) (lf 16712016101)) (node (node (lf 100615582834835) (lf 14227767301) (lf 100615582834835) (lf 100615582834835)) (lf 11363464596172608667668) (lf 16040714443) (lf 17114718439)) (node (node (lf 2080595991) (lf 1187912) (lf 2080595991) (lf 2080595991)) (lf 7084382990303170461848) (lf 51133398278171) (lf 70927023726655)) (node (node (lf 125906229502117) (lf 105565330604086) (lf 125906229502117) (lf 125906229502117)) (lf 69823216705591) (lf 6913024067) (lf 3440927))) (node (node (node (lf 927837191354318982) (lf 3309935) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7449468971) (lf 128658296356966) (lf 7449468971) (lf 7449468971)) (lf 50032947060803) (lf 131407546245291)) (node (node (lf 6789122479188201341064) (lf 16912523388) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107859607) (lf 6107586627) (lf 15906709681)) (node (node (lf 14966841503) (lf 17046683665) (lf 14966841503) (lf 14966841503)) (lf 855787295844221098) (lf 53332555817045) (lf 70927023841377)) (node (node (lf 127005875314855) (lf 119859250413626) (lf 127005875314855) (lf 127005875314855)) (lf 140200551866551) (lf 59930162520101) (lf 3391797))))) (node (node (node (node (node (lf 548883) (lf 3359031) (lf 548883) (lf 548883)) (node (lf 8486285992611741450374) (lf 136351925076026) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 7084410014100092207262) (lf 13134568226422339960868)) (node (node (lf 1187977) (lf 3473779) (lf 1187977) (lf 1187977)) (node (lf 11879702695) (lf 138554169589866) (lf 11879702695) (lf 11879702695)) (lf 12175256455500821782594) (lf 129207851638955)) (node (node (lf 828750302635262088) (lf 10200743943) (lf 828750302635262088) (lf 828750302635262088)) (lf 9076626847213796245654) (lf 14295916691) (lf 130857723101360)) (node (node (lf 53330676293663) (lf 102264782405656) (lf 53330676293663) (lf 53330676293663)) (lf 1548349) (lf 68725987057749) (lf 70926889590881))) (node (node (node (lf 565253) (lf 3440961) (lf 565253) (lf 565253)) (node (lf 1400875) (lf 14630469704) (lf 1400875) (lf 1400875)) (lf 106115557171361) (lf 13208364209916567371846)) (node (node (lf 14161240211) (lf 3473789) (lf 14161240211) (lf 14161240211)) (lf 11879686313) (lf 6241755205) (lf 16980484331)) (node (node (lf 120409073868947) (lf 14630469639) (lf 120409073868947) (lf 120409073868947)) (lf 66524816023605) (lf 990909030104334484) (lf 16712130743)) (node (node (lf 11208532131) (lf 105564391079976) (lf 11208532131) (lf 11208532131)) (lf 106115557187741) (lf 53332690034775) (lf 3547567))) (node (node (node (lf 684626317392527492) (lf 3178845) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1053944579064430763) (lf 139652204838996) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 15235375299) (lf 57731273269289)) (node (node (lf 6641530511650192507012) (lf 11275378728) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12282388643) (lf 5302214727) (lf 61030076833871)) (node (node (lf 10805813397) (lf 10201735192) (lf 10805813397) (lf 10805813397)) (lf 136901614297241) (lf 8120885273) (lf 1711438235534458940)) (node (node (lf 55528894341157) (lf 116560312827956) (lf 55528894341157) (lf 55528894341157)) (lf 9298023808194401632412) (lf 139652943691934) (lf 3490067))) (node (node (node (lf 385055) (lf 3408231) (lf 385055) (lf 385055)) (node (lf 12685025453) (lf 15301640288) (lf 12685025453) (lf 12685025453)) (lf 56630151028807) (lf 1925227)) (node (node (lf 819742003801809030) (lf 14630821978) (lf 819742003801809030) (lf 819742003801809030)) (lf 828761849185206420) (lf 1712209) (lf 140203773485287)) (node (node (lf 6375858207) (lf 14630920282) (lf 6375858207) (lf 6375858207)) (lf 11584834534455804051482) (lf 12765570287405265141786) (lf 1720445434923302974)) (node (node (lf 8412526040113757855876) (lf 12214599734) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115691405495) (lf 15772459235) (lf 3375401)))) (node (node (node (node (lf 1597573) (lf 3522871) (lf 1597573) (lf 1597573)) (node (lf 26940786663461) (lf 116561118134336) (lf 26940786663461) (lf 26940786663461)) (lf 9371810785588483047582) (lf 128108474179749)) (node (node (lf 1204243) (lf 3375481) (lf 1204243) (lf 1204243)) (node (lf 12819226795) (lf 139654889193596) (lf 12819226795) (lf 12819226795)) (lf 120410282221763) (lf 1062978719843958954)) (node (node (lf 50031738740763) (lf 12080701492) (lf 50031738740763) (lf 50031738740763)) (lf 35737953558581) (lf 1744981) (lf 811059)) (node (node (lf 87046200935750735069642768) (lf 10201251864) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 33539064504349) (lf 68725718556701) (lf 3162371))) (node (node (node (lf 1613957) (lf 3162443) (lf 1613957) (lf 1613957)) (node (lf 58827831861283) (lf 15704342600) (lf 58827831861283) (lf 58827831861283)) (lf 869299194305052832) (lf 13208364209366475784230)) (node (node (lf 46732801122323) (lf 3383707) (lf 46732801122323) (lf 46732801122323)) (lf 1466419) (lf 14832738507) (lf 139104127639757)) (node (node (lf 2214830107) (lf 15301640199) (lf 2214830107) (lf 2214830107)) (lf 35737953443865) (lf 52232641470487) (lf 2039929)) (node (node (lf 15235080355) (lf 119858042454056) (lf 15235080355) (lf 15235080355)) (lf 139100906021045) (lf 69825498701855) (lf 3178765))) (node (node (node (lf 630813) (lf 3342687) (lf 630813) (lf 630813)) (node (lf 7315234859) (lf 15435874390) (lf 7315234859) (lf 7315234859)) (lf 55530505183301) (lf 66527500509225)) (node (node (lf 47830433718291) (lf 12214902838) (lf 47830433718291) (lf 47830433718291)) (lf 6863008549520194945170) (lf 7449862223) (lf 69826438291535)) (node (node (lf 14832345237) (lf 12214255633) (lf 14832345237) (lf 14832345237)) (lf 101716973658265) (lf 8120967241) (lf 14020102025498287898684)) (node (node (lf 99517145063587) (lf 125356405981236) (lf 99517145063587) (lf 99517145063587)) (lf 35738356244535) (lf 106390194929471084095471648) (lf 3277077))) (node (node (node (lf 1695889) (lf 3359083) (lf 1695889) (lf 1695889)) (node (lf 15906349229) (lf 16912449632) (lf 15906349229) (lf 15906349229)) (lf 113263053914246) (lf 61030076801099)) (node (node (lf 1677910037) (lf 15301910628) (lf 1677910037) (lf 1677910037)) (lf 31339772698647) (lf 1728595) (lf 140203773452495)) (node (node (lf 12819112095) (lf 15302008932) (lf 12819112095) (lf 12819112095)) (lf 103916399648939) (lf 122610245001371) (lf 140203773386943)) (node (node (lf 56628003282983) (lf 136351656640566) (lf 56628003282983) (lf 56628003282983)) (lf 106115691372719) (lf 15504007363) (lf 3162411)))) (node (node (node (node (lf 1335443) (lf 3391803) (lf 1335443) (lf 1335443)) (node (lf 89464347826477860678582280) (lf 125357211287616) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 96718788228421268288241712) (lf 1062975421309026468)) (node (node (lf 5570256915) (lf 3473785) (lf 5570256915) (lf 5570256915)) (lf 16040583343) (lf 129207314800843) (lf 59930565189709)) (node (node (lf 102815008792731) (lf 12483354682) (lf 102815008792731) (lf 102815008792731)) (lf 35737953558569) (lf 5704818709) (lf 2023635)) (node (node (lf 725166411895472272) (lf 126454038577176) (lf 725166411895472272) (lf 725166411895472272)) (lf 68723839311925) (lf 121510733455517) (lf 3227907))) (node (node (node (lf 319495) (lf 3227987) (lf 319495) (lf 319495)) (node (lf 129204227498147) (lf 14227783764) (lf 129204227498147) (lf 129204227498147)) (lf 5033730115) (lf 9076843046387410583718)) (node (node (lf 83417800140907063963435012) (lf 3539327) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3557187603) (lf 15906513101) (lf 15906676909)) (node (node (lf 6241394717) (lf 15704580202) (lf 6241394717) (lf 6241394717)) (lf 94300641436780481776779288) (lf 5839167561) (lf 16712122600)) (node (node (lf 1351717) (lf 128654135607336) (lf 1351717) (lf 1351717)) (lf 106115557138589) (lf 69825364418639) (lf 3293453))) (node (node (node (lf 1679505) (lf 3228003) (lf 1679505) (lf 1679505)) (node (lf 4094009381) (lf 17046683734) (lf 4094009381) (lf 4094009381)) (lf 125908377247941) (lf 16712016103)) (node (node (lf 47832447049751) (lf 12885991488) (lf 47832447049751) (lf 47832447049751)) (lf 11363464596172608782356) (lf 16040730831) (lf 17114718443)) (node (node (lf 2214846491) (lf 12885426193) (lf 2214846491) (lf 2214846491)) (lf 136902151184553) (lf 1794139) (lf 16980345020)) (node (node (lf 125906229436579) (lf 138550545711156) (lf 125906229436579) (lf 125906229436579)) (lf 69823350956063) (lf 6778806339) (lf 3195163))) (node (node (node (lf 1433759) (lf 3309933) (lf 1433759) (lf 1433759)) (node (lf 4228259887) (lf 136354743648356) (lf 4228259887) (lf 4228259887)) (lf 5436416069) (lf 13355938164705535475754)) (node (node (lf 101715094462613) (lf 15704563818) (lf 101715094462613) (lf 101715094462613)) (lf 11437260579666835849238) (lf 6107619411) (lf 16040960177)) (node (node (lf 14966579355) (lf 16644186232) (lf 14966579355) (lf 14966579355)) (lf 105015911276699) (lf 990912328639266970) (lf 140203706269886)) (node (node (lf 100616656707747) (lf 12482838586) (lf 100616656707747) (lf 100616656707747)) (lf 140200686117023) (lf 8634112179769926238370) (lf 3178801)))) (node (node (node (node (lf 1089541) (lf 3277119) (lf 1089541) (lf 1089541)) (node (lf 8560081976655523119240) (lf 138551351017536) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691421881) (lf 61029808365639)) (node (node (lf 14161191059) (lf 3375485) (lf 14161191059) (lf 14161191059)) (lf 11215841098488869093392) (lf 1679437) (lf 68726792429645)) (node (node (lf 120409073885339) (lf 1105992) (lf 120409073885339) (lf 120409073885339)) (lf 66524279136297) (lf 121510330671253) (lf 1728691)) (node (node (lf 2885984291) (lf 139648178307096) (lf 2885984291) (lf 2885984291)) (lf 68723570810909) (lf 139103053717661) (lf 3350935))) (node (node (node (lf 1368199) (lf 3359067) (lf 1368199) (lf 1368199)) (node (lf 129205167055019) (lf 126458065109076) (lf 129205167055019) (lf 129205167055019)) (lf 15235326147) (lf 57731273498697)) (node (node (lf 117110136283283) (lf 1089553) (lf 117110136283283) (lf 117110136283283)) (lf 12550840499) (lf 1695823) (lf 139104127590573)) (node (node (lf 10805813403) (lf 16912539772) (lf 10805813403) (lf 10805813403)) (lf 106115288719513) (lf 8120967255) (lf 16712007864)) (node (node (lf 55528894275619) (lf 100067638165556) (lf 55528894275619) (lf 55528894275619)) (lf 139100905971869) (lf 140202699612319) (lf 3244303))) (node (node (node (lf 1417373) (lf 3424613) (lf 1417373) (lf 1417373)) (node (lf 11611234469) (lf 128657491050586) (lf 11611234469) (lf 11611234469)) (lf 8412670172895966150788) (lf 15638241449)) (node (node (lf 100615985504407) (lf 14228168788) (lf 100615985504407) (lf 100615985504407)) (lf 101716973740197) (lf 14966972615) (lf 16040911055)) (node (node (lf 4228112411) (lf 14228267092) (lf 4228112411) (lf 4228112411)) (lf 9150449853405433594024) (lf 52232909905947) (lf 70927023595583)) (node (node (lf 6641602578041397330052) (lf 12214403126) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823216705583) (lf 6913024035) (lf 3178785))) (node (node (node (lf 139273) (lf 3482023) (lf 139273) (lf 139273)) (node (lf 4228243495) (lf 136354877866086) (lf 4228243495) (lf 4228243495)) (lf 58829040083011) (lf 130307900334251)) (node (node (lf 720660063086346376) (lf 17046683653) (lf 720660063086346376) (lf 720660063086346376)) (lf 135802505322663) (lf 6107586579) (lf 15638077617)) (node (node (lf 8191210140627843104918) (lf 17046839422) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855787295844221082) (lf 68725987057755) (lf 70927023841345)) (node (node (lf 100617059360931) (lf 12483035194) (lf 100617059360931) (lf 100617059360931)) (lf 140200551866543) (lf 13134568226422340206660) (lf 3424565))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3408183) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8486322024707362447494) (lf 138550948364346) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 9371810785588751548590) (lf 128108474425541)) (node (node (lf 1319057) (lf 3506547) (lf 1319057) (lf 1319057)) (node (lf 12819243183) (lf 139653681234026) (lf 12819243183) (lf 12819243183)) (lf 12175328513094859710530) (lf 1071986469458690250)) (node (node (lf 1269787) (lf 10201653272) (lf 1269787) (lf 1269787)) (lf 9076653869361651826838) (lf 14698569923) (lf 130857454665904)) (node (node (lf 53330676293661) (lf 105563317338136) (lf 53330676293661) (lf 53330676293661)) (lf 35738222026805) (lf 68725987057741) (lf 70926889590849))) (node (node (node (lf 1122437) (lf 3522881) (lf 1122437) (lf 1122437)) (node (lf 32438747504683) (lf 786504) (lf 32438747504683) (lf 32438747504683)) (lf 7121298999747529801888) (lf 13208364209916567371814)) (node (node (lf 7748434236364146507923) (lf 3506557) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12953460909) (lf 7315628109) (lf 15906726093)) (node (node (lf 837756402579759250) (lf 14630838362) (lf 837756402579759250) (lf 837756402579759250)) (lf 31339638497305) (lf 120960574849172) (lf 17114783975)) (node (node (lf 11476967587) (lf 11274879016) (lf 11476967587) (lf 11476967587)) (lf 139101174472891) (lf 69825498701915) (lf 3383707))) (node (node (node (lf 756683911430455428) (lf 3277149) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1053944579064422562) (lf 14630469718) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 8338874188302428700867) (lf 66527500738633)) (node (node (lf 7822122132367603810436) (lf 12080021509) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12282388627) (lf 7449731147) (lf 61030076833839)) (node (node (lf 12684894365) (lf 11274616849) (lf 12684894365) (lf 12684894365)) (lf 106115288703145) (lf 6510256201) (lf 1711438235534327868)) (node (node (lf 88253503491431971867082756) (lf 12080300084) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 9298010295745849426076) (lf 6510338141) (lf 3178773))) (node (node (node (lf 647215) (lf 3424615) (lf 647215) (lf 647215)) (node (lf 15906250925) (lf 15435874400) (lf 15906250925) (lf 15906250925)) (lf 56630687899719) (lf 61030211084331)) (node (node (lf 819742003734659206) (lf 786437) (lf 819742003734659206) (lf 819742003734659206)) (lf 846776247694688404) (lf 12396576851988690042896) (lf 131407411994799)) (node (node (lf 86441664369572614550798358) (lf 786449) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 11584825526706189451290) (lf 122610379350227) (lf 1720444884026638398)) (node (node (lf 1368103) (lf 125356540198966) (lf 1368103) (lf 1368103)) (lf 106115691405487) (lf 15369789635) (lf 3408169)))) (node (node (node (node (lf 1204359) (lf 3211577) (lf 1204359) (lf 1204359)) (node (lf 57727649128485) (lf 12885606464) (lf 57727649128485) (lf 57727649128485)) (lf 9371806279240076607646) (lf 1062977070778040516)) (node (node (lf 1543675923) (lf 3408249) (lf 1543675923) (lf 1543675923)) (lf 16040452267) (lf 129206375243971) (lf 1071985919098699946)) (node (node (lf 50031738707987) (lf 12214255623) (lf 50031738707987) (lf 50031738707987)) (lf 31339772813353) (lf 5704933397) (lf 679987)) (node (node (lf 88521357631641) (lf 119856968712216) (lf 88521357631641) (lf 88521357631641)) (lf 68723570860085) (lf 105180088500219139439820828) (lf 3187075))) (node (node (node (lf 1105927) (lf 3342667) (lf 1105927) (lf 1105927)) (node (lf 10994736874783114616866) (lf 16643981384) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 869299194036617376) (lf 135805324288167)) (node (node (lf 29139004497941) (lf 3408255) (lf 29139004497941) (lf 29139004497941)) (lf 3691421747) (lf 15906480331) (lf 139104127639725)) (node (node (lf 1946378261) (lf 15301927012) (lf 1946378261) (lf 1946378261)) (lf 66524816023593) (lf 52232641372183) (lf 70926621024313)) (node (node (lf 12013887651) (lf 11275075624) (lf 12013887651) (lf 12013887651)) (lf 139100906021037) (lf 69825364451415) (lf 3195149))) (node (node (node (lf 9887797121271134814212) (lf 3490145) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 3288703013) (lf 15704342614) (lf 3288703013) (lf 3288703013)) (lf 55531042054213) (lf 15638257893)) (node (node (lf 30238650343447) (lf 12482723845) (lf 30238650343447) (lf 30238650343447)) (lf 1482805) (lf 14027448523) (lf 69826438291503)) (node (node (lf 14832607389) (lf 12215001142) (lf 14832607389) (lf 14832607389)) (lf 136901614280873) (lf 6510157849) (lf 139104127525053)) (node (node (lf 125905424130211) (lf 126455917625396) (lf 125905424130211) (lf 125905424130211)) (lf 69823350956091) (lf 1859683) (lf 3227927))) (node (node (node (lf 1302663) (lf 3391851) (lf 1302663) (lf 1302663)) (node (lf 8707709976289488486564) (lf 17046683744) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 126457193447558) (lf 61030076801067)) (node (node (lf 2214797335) (lf 15435874309) (lf 2214797335) (lf 2214797335)) (lf 11437260579666835947558) (lf 5839167571) (lf 140203773452463)) (node (node (lf 14966595743) (lf 15436226662) (lf 14966595743) (lf 14966595743)) (lf 103916399648923) (lf 999920078253867210) (lf 140204243271902)) (node (node (lf 56628540153895) (lf 138550679928886) (lf 56628540153895) (lf 56628540153895)) (lf 106115691372703) (lf 15504007331) (lf 3195179)))) (node (node (node (node (lf 1597587) (lf 3440955) (lf 1597587) (lf 1597587)) (node (lf 89464347826477860678565896) (lf 126456722931776) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 96718788228421268288241696) (lf 1062977070777794724)) (node (node (lf 82814444134824463330082835) (lf 3539321) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1450033) (lf 129207314768067) (lf 59930565189677)) (node (node (lf 120407194837147) (lf 12885426183) (lf 120407194837147) (lf 120407194837147)) (lf 35737953558553) (lf 12544200348022960848916) (lf 2023603)) (node (node (lf 864779649745649808) (lf 128653061865496) (lf 864779649745649808) (lf 864779649745649808)) (lf 68723839311917) (lf 139103053766861) (lf 3260675))) (node (node (node (lf 581639) (lf 3424597) (lf 581639) (lf 581639)) (node (lf 129205167038635) (lf 119860995244116) (lf 129205167038635) (lf 129205167038635)) (lf 6644392003) (lf 9076870067985174806694)) (node (node (lf 83418980732527781374738436) (lf 1105925) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3959873587) (lf 14832738501) (lf 16980484301)) (node (node (lf 4093878293) (lf 16643981319) (lf 4093878293) (lf 4093878293)) (lf 106115288719541) (lf 8120885333) (lf 136905708339384)) (node (node (lf 29139809902627) (lf 136350717116456) (lf 29139809902627) (lf 29139809902627)) (lf 139101174472877) (lf 69825364418591) (lf 3326221))) (node (node (node (lf 1286277) (lf 3260771) (lf 1286277) (lf 1286277)) (node (lf 7315234853) (lf 14630518874) (lf 7315234853) (lf 7315234853)) (lf 954875284410613892) (lf 15638257833)) (node (node (lf 84022336846697872777953286) (lf 589829) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11363446580124630417428) (lf 13893198023) (lf 16040943823)) (node (node (lf 4228128799) (lf 12886089792) (lf 4228128799) (lf 4228128799)) (lf 136902151184537) (lf 52233044189211) (lf 139104060407996)) (node (node (lf 99517413531813) (lf 139650057355316) (lf 99517413531813) (lf 99517413531813)) (lf 34638576148527) (lf 6778806307) (lf 3244315))) (node (node (node (lf 1695903) (lf 3342701) (lf 1695903) (lf 1695903)) (node (lf 7449485359) (lf 138553766936676) (lf 7449485359) (lf 7449485359)) (lf 4899512329) (lf 13355929156955920744490)) (node (node (lf 88520954929289) (lf 16643981317) (lf 88520954929289) (lf 88520954929289)) (lf 11437260579116744491030) (lf 5839151171) (lf 16040927409)) (node (node (lf 12819095703) (lf 16912449553) (lf 12819095703) (lf 12819095703)) (lf 105015911211163) (lf 999919527894007962) (lf 1148553160883421374)) (node (node (lf 127004935774371) (lf 116560715481146) (lf 127004935774371) (lf 127004935774371)) (lf 105015911309487) (lf 1876069) (lf 3260721)))) (node (node (node (node (lf 73733) (lf 3350935) (lf 73733) (lf 73733)) (node (lf 8560118005452542083208) (lf 139650862661696) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691389105) (lf 61029808365607)) (node (node (lf 10403111059) (lf 3391869) (lf 10403111059) (lf 10403111059)) (lf 11215908654132681342992) (lf 5436448843) (lf 68726792429613)) (node (node (lf 102815008776339) (lf 14228185172) (lf 102815008776339) (lf 102815008776339)) (lf 66524279136281) (lf 120960574963908) (lf 135255098540210)) (node (node (lf 6644080675) (lf 98967321215016) (lf 6644080675) (lf 6644080675)) (lf 95509714830349899919622172) (lf 995415378645057692) (lf 3416479))) (node (node (node (lf 1630343) (lf 3391835) (lf 1630343) (lf 1630343)) (node (lf 129205167022243) (lf 128657088397396) (lf 129205167022243) (lf 129205167022243)) (lf 13624729795) (lf 57731273498665)) (node (node (lf 117108525703317) (lf 10200743941) (lf 117108525703317) (lf 117108525703317)) (lf 12148170915) (lf 5436465227) (lf 9298226494919463764140)) (node (node (lf 10537361557) (lf 17046683655) (lf 10537361557) (lf 10537361557)) (lf 136902151184567) (lf 6510272537) (lf 2072701)) (node (node (lf 29140078370853) (lf 102266661453876) (lf 29140078370853) (lf 29140078370853)) (lf 7084401006900703232156) (lf 139652943790286) (lf 3260687))) (node (node (node (lf 1679517) (lf 3457381) (lf 1679517) (lf 1679517)) (node (lf 12684992683) (lf 136354072559706) (lf 12684992683) (lf 12684992683)) (lf 1026937276964839556) (lf 136904835899561)) (node (node (lf 100615985488019) (lf 704517) (lf 100615985488019) (lf 100615985488019)) (lf 103915996881045) (lf 16040714439) (lf 16040911023)) (node (node (lf 6375596059) (lf 704529) (lf 6375596059) (lf 6375596059)) (lf 9150449853405433594008) (lf 12765570287955625001034) (lf 69826438225983)) (node (node (lf 8412490009117514285188) (lf 116560447045686) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 69823216705567) (lf 7181459523) (lf 3227941))) (node (node (node (lf 270353) (lf 3359091) (lf 270353) (lf 270353)) (node (lf 7449468967) (lf 138553901154406) (lf 7449468967) (lf 7449468967)) (lf 58829979623499) (lf 130307900137643)) (node (node (lf 828750302635278484) (lf 17046741118) (lf 828750302635278484) (lf 828750302635278484)) (lf 7010591510958326464662) (lf 102157552558725185994768402) (lf 130857723298000)) (node (node (lf 1318945) (lf 92369177608216) (lf 1318945) (lf 1318945)) (lf 855787295844155546) (lf 68725718605909) (lf 70927023808609)) (node (node (lf 127005875298467) (lf 125356808634426) (lf 127005875298467) (lf 127005875298467)) (lf 140200551866527) (lf 13134568226422340206628) (lf 3473717))))))
set_option maxRecDepth 524288 in
private def p1847690 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f4e402886305de189c1e586c10ee12f462248522979f070c57d4b81970220125e6c68107052f2e04580890caa1c1a5e4c1ef0c4d2f1e1778bc5916220264498808978722c4433c89310cd2f063588610977f005400b85f4977b25745de896090371c9440d4bbd8a6a256a35fc6bf12b52e0e3c18b8297770cfc4a74b8786860c1235fc05500a617dc35f89710ba6022c0448b870e0a195436084c312dd2ee656e85fe976f07fc31b4bb5893615da413c8b5082e1e963d2882697671b0c3124bb18b521d82551caa310b92ebe19c82bb05c12eb62338628874f0f2c1ed842d074e254a5d5c6c30c4d2ea6177820d0829113622685fc974f13dc3c64ba581a20f341784ba38d261d125d0c1ef0c511e4644d8790956f2adc0344b9f855e0bc243dc387082d1eb619282b1070e0b4a3c7c7ad009d1e363c7878c8da301a436887c1109621ea23fc229045a15842af810b021e120c23f8ab2973b2c842ff482d913220b21e1c43b095611721e0c3c300ba0f0217dc1a505f60b925cdc5010ae12cfe5cc8b250d6e2cfa5ccc7550ea616745574b9783f60882592c3b916492e5625a84b10c1d2e4e19d8300972312dc22b4b8780a6015404586bf0e112cd659a86bb0d7a2e1a5c7cb8d0c722e24044808b12b61c2432586b112d92e3631c802b005a2364322864b11e223b45c5c5e30c252e2659a86b90d6e2e1e2cb806316ff0ee43aa4b358ea21d4c1db8596965b2c64515864b13652c6631e863f134d165e2cc859695fb0fc43b9480390062dfc39848db8db618ca45dc3db16cd1e8e13480628f3f0d4439c42ed91ee1e7c18588db0c722bf439287231196237c47782ed1176231c18788c30cbe1e8c47548bb91be2d9445d88be95fb0c2c39c48db86161cf242fc7430ff72c7444e47a391ae17442338b19103a18a23cfc8f711b6231c5b288bf0046008457e8b350e4a1c8c46588ef055e0b5c3fd87ff0f3e1e8c3f3885f0e7a18e458c88eb0cbe235c59688c2966b2d9445f88db118e1ce457ec02300420d141ab83591196234c46182af05ae1fec3cf87e715fa1cd4391872111de23f40f783d116692e1636a8ae695fb008c00f863915f922ae3d388ab16cd2e0e2d48b52970322b442c4b5387a21d92596c023003e07bc32282129077224c41d48db91be2d9445f83510e7222ee45d88db0a6a235a57ecb53042522ee38b88bb003a030457e82e304d20b9240ecaff10b10f8e03483e30f7e21e440e44c388ce1892260c4c109850d1e1a38b2c96ff1e9444b47c3857a0e84170479d80d21e743e14b7d871e0d925bdc71b0d112de6366876096ef0ce439d4b6596ca237a5bac6b300c51fae3d287ea96e72c7442c4b7186862d6a5b7cb6d0e8d2c66012802316312abe35b8aae96db2a8c3fe4b6b88ce2da62e88628969b0f945a64b678b521d925b2c54311ad2d8e42d87e696c30a4403d481b86721ce228bc51711b5130e2618760873f206c1cf4b5f86961ce25aec8a10ff52d6e330873690b7228442d47e595621f925acc805115a2082448c7a111211f4e44c87d296af1d94266876296ab01a408987bb0fab226c3ea4b5383de19544774b51963e1d925a7c7a711561d925a6c2c306052d2e32d873496931c9415d833906052d1e1c487468fd31e8c3f44b458e221fe4456887e96871af40314b418db61dc259fc59b0ea12cf6154842e9677223c44fc8a1113d2ce658e87f8966f195439a4b358046008415782d705de2cce55887f8966319845914b2f8efe169c3b24b2d855210c2595c6c10c652ca616b8b278f4a200a592c3b700c52c8e1a7873a96432b2c3ff4b1f911a2c7645688aa963715f43a34b198ba2180258bc33f0e6d2c5632d873696270d8c409c7a710252c46011802105ad2c3e19f8738961b1aac3a94b0b86961cda415c88b10552c262ec871095b72b6c3fd4b0785761c9419c83048fe321e43f84b0585620e3c1694b038ef21cc2580c2af061e07bc16b86290ff22bfe456886295fb1c5c38a85210a460b8c0a784b700c52bee2e885fe95f3053c2d084ad09761a3257bc7210e712bd61d9806295c312b45704af38c26184425c86b500c52ba626f8ae88ddf1bbc26f807a95e308fc3474aef8e461c7a576c7790ec52bae2e986930ce521b644e88ad10d92ba614a807a95cf1c843b74ae5872a1df43a24ae3915a1f92570c4af0ea12b7e370876e95bb216c56dc8a1111d2b664c880b113952b5e177862715ab202c434c87d10d12a9e553800695a706d430a4ad1829e0df2567c37d02f615c2566c1250ae12b2e3d1885e959303441784ac783de0bba562c37d0e2e1dc2561c79f0ff60b52560c6150c1e197c0ee45978b2e018a55fc3b10d592af6344868f04da12bc0314abb8d5a1d4a55cc1e7036a06ca55bc7bb0f27013c3c987ae8f1b1e340034ab58be2125c3464ab3800e013c3c688990f592ac64568804955f1ae403146ad8d5e1ab40314aad857a0e841be4aab87b61d8a554c3950e89113e2278a26954f01a43c8889b0f752a963dd806895471e844514aa1887a10ec3434a9f83f618d254ec1cd05c92a6e060852295332a545248a978a9a288a54ac53d0a82289a549ca9313b60c944de4a9386260c644e04a91949614f453245499522152451a853d147115262a4853714912a465208a510a6629aa547c029013604fc093806b00c5) (q (ReplayFast.packedGroup 6 0x22643f647db91261f6a41fc8a1181920f6450883e902b228440a47c5915a1f12414c8ad107920664148818812f214404b484390a2210a388c8890e2120d644387108fb7220c38847c590fe1c423e0c8850e21178642985e08f7f215c2f047b790aa178227fc83509fd059e3ed8166812f1f1404b40698f8201a23d9c7bf00d1013e3db804e8f631ec4027479b8f66013a003c79b000d1e663cc80068f2f1e5c00347958f2a001a578c5f315e12e462e88bf485f70b1417d4b418e4e2d02377c2c5184113ae3958c2689cf0cf460b446b8c7e2f3a06cc03f0ddd00ce01980d8853f020414f429d81020a720c5c07f0315063603f818c816f008405b41c78046071a0e4c023039107ce01a81f2808700dc235401f803e010a25ac08309cd02d601080b488e30d2c3e1408b811612d2237c02d172111b601f846c88b700fc23742ab807e11c2023c02d08b500e601c8046832b022c27540c580520312063c029018d022604482aa808b00e40224087810e0652574c03f15d1038601d80e081cb00ec07240e38076038a103c03d040d080e01e820281cf00ec0734457805a115a0f2c02b03c9065e0438196841300f41044205807a081222ec02d08b91166016845888bf00b422f41e38056078a0efc02b03bd078601581e083bb00ac0ee4c2f810e30ba064c02901912fde2558bf6878700b41e14c5f83120c8c20b4c5d80c20f22584c4950add220645088811611316e1aa8b5a98b313842698706989b1c0426a870890fb0c44564487390fa21ca3fec8930ff921be450886e827b04f421547bb8e421dc23d7cc4f0d9201a43dd889b0f5e313434d8699009d315e0ba837c98ab1a9c354806298a708dc1bd47b98f7201a2628c26104852f662338bd8989f16241ce8746989b1d143a1839d0736161c0274c4b850209fc1774c4987c216b43b24c47815e0e7416a4c4582720b523dac04f10961ed2621c57d146d310633083550e791e463c8800696f72dec1bd4c3f870a0dea064c09b027e032261ec57d0e8530ee068898a987309741bd4c378d821dda61ac6c30ec130ce11f837a98630e842154c2f82d204f40ca4c2d8cbe1cda615c4f5146d30a61c1837b02822af2297c52f05e52dd635a8b74984f07ec1804c2595561d8c611c3cf13b530860ff8308881314042c987551736101e2b7826d02822b840314307881201d420342ff860e1c5c17f4c1f8b6e1d9256dcadb05a530762ce859b00c5306e02f8061077d30663908734982f0fbc06e8302982b280c1c48a18896b12d42754c138f12213a608c315181f0adc1e682ee981b22043884ad783de2b5a5b0c03d16c1302e37183fd0ee13026014802d0a45301e2a38a0a980b196c30b4c03883a1ce2600c2b1055e27625fcc1c317f22f3a5ffc93900f52ff63908a5097f717442e98a7a96c72d8c10947b991321ee25fccb2105a52fde21d849a97eb189440e85fc97e300a40a58aae97df00a401685248fa3052c29040d780d2035c3df88790fa12fb615882d297d70fec1844bd392c22f4c4b44bdb8d261d0a5e9c53b12b520de449883697970b0c38f485d912621725dec5d90d862f22406c82910192eee3428382966f0aec38f4b1f963e1d82166c2cd0e3d0e9e044808707960e9c5dd842e92e31c8c59b496f81160224360870517961a944b786c312e10e9e0448087074d2dae5e1876096772cec398497987960c02431c5e50e3d213e1ca8746900b2c7c39847bd879e1d8a285c0150032142a3d3c5d30bfd1e863de80688e93193c30746bf90a2213a1a4c71d092e2ad41bc857680d70e3c3a34053977a01ac4bc8be912c215e4045808900a601441a489570e92253c3948bd312ea201431c86550cb619844b7896d129217445b58747113a228c3d387a110c6217435f86d50ee21c141fd8691078a2f3c2ff894b036a2eba5b5c06b12f20e5440d894a900b1ca439a47498af225845f4806b177a2fbc4bc8721100a1b0436d86d517d625bc4b887491292254e33087348e9307bc39a86390cb6189c4b688630d261d22402c9790116022438387050c72195432d86610d2225bc4b6894912b607bc2e884670c52218c3a4c7a7113a1d0a1a4c979011602240438bf1129e20141a4842f08621db41c287070e0a18e43488749113a1e9c4318bd312ea195432d866112de25b44a4895b03de2daa1a4c34b06922fb2402c97901160224043805300a2252c402876d0ed60fac3828953078e1a441c784310e96228c5e987a112ea21741aa8bdb129120165f8894f12960abc4bc8089010e10bc216830b070a1d1c44e8bd30f4e25d4402872106aa0d5c3b88949128a1b6c068896f17e707bc1794bf18112021c1f8842f067e0cf45f6cbed12e92ef64b08bbd17df2f4c4ba4bed8a8a25125f5c6db0daa25bc2ec897097a715044ad4bbd97d21c8439c8be90e4201ac5e9897880d72ef4036806b0b2617025e9c7350c720c2c5f489690f12255c19f835516be0d5c32a865b129e25244a5894512de256c4b682af03de01042e881c317a6084a571c71104262b8c43f4be980da01ac2e24ba18ba22e825f3c747038622a459382d297cb0af41be4be3818204125f0c7fb0e8d2f7e3a18bdd8ff61d825edc08b01121cd431c86550e0a196c4b78691179e25b25ecc5d90c492f5e15782d297a72b8c5e94bd587961dc25e8c0a917a1) (ReplayFast.packedGroup 6 0x20243ed84f709f233544f183db061e0bbc1788bed05ae07a4068838d016e1e5c3e64cd594222c3e3928b0e99a3305c3b089e30d861c9419f8cc714b531b66368ccb94da332629d8a3098db31b4662c9cb196714ec4e14c6d89ea0ac4668853b0a7e32cc4dd8ccb107e22bc3b28c6d079e334a659ca3305622ce46698c6d11621f6c50585d3199233045e987150e4630246624c6d86c21d9460b8761184e32cc63686c319821c8c4f44cd38e4a1ce419f8345130d33461588a6f11d225a44d78b391426328c53485d3107e22bc3b086c312e2299a667c725068a1ce2666c10f1565332e48488c511862524158850d0ba217542eb85d3136626d43918ca3134a0f3c1c38b67116222bc45a87fd102a1e941b28c5f0216043c3c687c70e7202dc18582d49993265c4a288c11945331e32a873699670f6c6338cb313d533166518bfa996723344a78ca299571a943a84ca3996616742cd86ad164a1d4a51fcca3079632ac51f8cb8995b299452585a514b101f64b28013001e004403e4a3f8a9228fc6568a3a947f1c8466189a9147228dc51a89c50a7e13d41588ae713161ce451f83570f8a28343fc88f49987330c52485471445330e29a8533144d28fe2e885d3147a1b9451f4cab9972152464a8cab148a28ec4d48a39146e28d44e28765167213d415888b1141a1f6c2e88a3d0e4614fc39c8357131532ae64a8cab149629544d58a47138e29243b28b3909e20ac44588a0f0fb617442a58a4d131a1c8c660c3570e7132ae655853314c932ae2778533135e32ac4e54ca38a92328c65fc7210ee532f65218a6d197714cc5294ca3994632e64fe89f70a6627e265bcc9b022132d61a287369947328c4e28ca9939614cc4e34ca3856232546518a45147626a451c8a37146a2ce427a8a0d0a7e262c1ab87390e461c9451e8ca913bd32ce3a8875507721ab2651cca3195b29942998a4a8087177402140d787ba035a651cca3195a26bc658c533135532be1628204995b13c41588c95195629545248b390a96283c4c683570e721c8c3928a4d19522782655c2b10a7214cc4c88a6f1672284c1ab87390e461c9453389e519531744653cc17194b20fc4574ca394ae14cc5234ca1907e17445264c9f939216944e34c9d949e1b945264b39879e23d459c876499371f545524c9999320cbc192899e9933269419489c0992f325c18e83291379325e4cf8313134123d61c388f4992b325464b8a570b5e292264bc5a70b52291a64aca6f14aa16945314c93856e0bba648c2310d15323e535857d14bd323611f8c2899171cc454886491901322606183b505c531b6636899c990f321c4d083331305321e18f831d12fd321638a851d087615d2641c9eb0d26279a640c9af18ff15344d34c7d82ea04a263dc9dd182e27d263cca6f0afa298a63bc16f010d31d65ba806308aa1852639c28f052606ca638cc550d0d31be03c84d90d1e22dc1204c6d930a305c4c14c6b831217325d5c5d9175531a6534857d14b9309e6118c2698cf0f3c1ed89da98471d9460b8c2298433084632ca870d2629e2631c175024d30865438c2114f131865fd86930bf9309e4f98b5313b130862e985fc982f0f6c3b24ba194f226ec5408ba113e1303603a85c497f300ac01482e48b8717cc15f871e8b7f170c03b85be97eb01cc03785c49247140c2f8871e8aa31544491408582f2039a01cc08500712f3e5e789a1062e25fa5e7c32d062a260a4a0ca650afa296249ec9e7122226f249cc98f01a2278a497c57d149115462a88a490a8a2642450c8a1125e1d0a49ac9330b42147a499c523029a147a485c2c10a0a1c7a029c0530b22242a497c745071e272c2be89c88aa314f42a8898c9257221429e801a924f01f42be8884920f00541608906924729ac528853f1331247e4e589c70a7a274a48ec05f024d24664f6888303560c02456c1a7115924564c08345137924460e18b04921b279c1a28992921715a42ca88b700c5241e05e890385ca0b8c13481de91f7140424b84910ad2116428f48a191421d0a47ac2b1064223460e182d2917b125c22348b78d0e098434748ad84ba0772450c9fd0afa27ea0e0c1c115f5226e31f8bf891331dec5d8401b91c2006a449c8dd1159222e46a88a09113233444d488791f62262442c8e91125220e47c888a90ff23fc444487991ea221a42bc8d911092156464888290a7230443f485191e221e2425c8ed10ad207e46288548ddf2344429407d91ca214203dc72b0ddd011645e884a805f22e4017401d803a207a01cc027007100c60138044803f01f4018801e8027004c03d4011802201ea007c00f00f5006e491801a915b247c00d48a19232006a44dc9110035226649e801a912724ac00d488b9272006a444c9410035221e49a801a910b247400d4883921a006a43fc907003521e6499801a90af24bc00d48559216006a429c91500352146493801a9097240c00d407180e2006a037c06f003500fe01f801a807b00f400d402f805e006a40fc8b7003501ce039801a807700ec00d404f903e013a003c81f000d01a642580688f33212c3cc47bf90f21efa3d9c8790f651e6e43c879a8f2f21e43cb47f790f21fda3dbc88b0f6d13fe44584fe8f2b222c3ca47df91161f7a3e7c88b0f9d1f2e44587ca8f57222c3d545e1913617823f7c89b0fdd1f2644d87c88fdb))) (q (q (ReplayFast.packedGroup 6 0xac41e7838706ca0d8c16a84150122044c1398c9a80a307a402880550d291aae009800f0079102616a812f06c905563ea87ef045e0d9c048811280db178c327861080ab0d8402a88ff12fa26ec5228a8b0a02164c19487550ea2101c1c2826d100629e459a86ab1a060efa02ac1550a02164c5f78ae100aa0ca419089751712286a02acae10b261d543a8826d070a14045f783611932341c2d18409173615bc02a806d12ea2a3c401852512da1aac5fb4d0795c2164c3aa83850ea20d843b283cf1a0e343440186b10a02164c5f7896d1711200e0e1864910062fb2686c5010b262fbc4ba8b889a0f164c3aa875104da14045f78957077e101c0a0814b0aea149426c86a517ed32662c98755070a14041588b259a1622c2570c5930eaa0e143a8850117de0ac41b08949136e101c68688b11a1632641dc8b2515c212e42ba8d070a4934362c9850117de252420385a30eca0f3c5c489a49a171ff4684c2d519d302a4290405183d233a41b0805112fa3414522405180a205564d481550b5228d24aec27b16a9101e3aa8751080e15c20aac8dd12ba0ac42aa8d0914762cd450683cf070e0c840aa87649a1323744ae8b3917122832028c2b106c201446824d038282052c2ba852517d313645fb40518b261d543a8826d070a0d84028896117d20efc5cd83a7020e2d9c68183649a0b164c3aa875104da14045f784091a0a052c0318ae10aea341e04d8c629a0b14042c98520906320c425a4d03903222d265ec2b11979340639a873919a633fc1ab89931306194466c899499ff33fc66c89da99ff28543288a1689fb13f43ca4cfd83862f4642d8b5d0c022f4416b4cfb8bbe33e627d883e963f2c7c3984cf78c26183c13581dc997b0e2c416c1bf05a5167e3ed855f0ac233442ed849f097e042c2438249905a1e3a0f4c1e90492167c65e4cf58cb62c5a2cfc5490b3e29bc52a8cf38a662912678c47f06c5167e64a8cef146a291c4e384f10562196c2cf8a4f19a213445264ba986160ac41b0834506ae278c5088c2718ce0e1c45888b50ffa20243d28ba917d9167e2f286ab0ea21d4c30784b7029e167a677cced147214d45134ced8a6614ec510424983d2247c1248ceb94da33a66648a5299cf1e9445a4cd9982e0f6c18781ef19b109261248ce594de295429d8a3299c7179435586110ea21d4c1348c1c84930924670c9cb1966271a66ccbc51925092664a82b1049226bc52b8a4909ea336450983cf070e0c843b288b10ffa1f6c5f685cf036a337e3588cdd8cb6184266cc96911d2328c5348cd114ce1944268c7230e6909261588c95049226ac26888b1116a1ff440488670f4a337450783cf070e0c8420a8bed041a336266ec96111c210446518a4f19ba1cf439a8b1706161c8c4f08a4d07b62b1a66ec6390ca229345118bab0a9e07bc4adccd313c1092629d853f144a0ac428684f512b6282c1e7838716ce22c445788b50ffa20243ed88150f4a0d8c1b281a30216043c66e865b0e7a0c2c20a82d504e6092405b87cd0fe217641174cdd870e0ac466e873d0e6a0c2c3918725082a2fb44d989e9041a0bba4adc95b19a2337439e873506ae1c8c4ca4cdd8ca228aa66dc3570e793366177865b13c21c9439a4b178e4a2c5a0aac8b1115e22d43fe88150f4a0b541b28c5f082e04b40488155022602dc3e587d699af0f6c1784cd18bb21b0c41f88af0ec1137e26f846c92b728b446c895b1945322e5458a9594de2a4629e8a54923f247c51fca9914a113464b088e10eca305c3b083cf13c21b045078ca3149e1b0c2688a4c923f243454a8a6a921b14f429d8a2e89ef140c229844689a31ac432785e30e56183c37f863108aa13440ca41e9992a16fc1b08a3f03d229dc4d88a65139a29e45258a59056213d45488a7509ee22c445a87fd10121f6c3d2891f142a0f3c190838718be2fb420a820d05de279c48689658e4a1ce248fc8ed12da328c53985d914e21c8c66088e58a7e264a27bc8ed12da1d9460b8761079e279c50a8725067e328c39b8a730d86195453841e98b7e0d8451f81e909ee22ae5368695951214f452944f7992a13dc52888e114aa26ac46f896112be24844e383290c92322c0e18b390562223c4468a0f10b62d7458e8ca305a61d943b08a4f071a0e2c1ef83dd0ba61b242ff8aa50d2a1e4a27bc91f192a0ac427b88ab19a2298c471892512c623944d6896514be070c59c83290c92322c508888f111a328c42d8b5d163a29742ff82d30eca1d8436486950d2e0e341ef83dd156d334615884f50f8a22346688a8b191626ea668ccd10a7a26da668c2b109ea20fc4578765079e1f144468c8b143625d447c8b3e99170ca464548ab89ee3254455853d151522ae2e98cd1129223144db89b5194632644d28c8b079e22ac4464cd19672334429e8a1a99a3174c29e88f912ea328c54144f78562325453788e912d226bc52b8a6b167213d41948a131916328c4478a690ba620fa0f4c50d192a13dc4708a5514a626ac46f89611242291c4e38b3903860ac45078ca3149e174c66888b10ffa20243ed84fd09f6335c4f083db061e0bbc1788bed05ae07a41c6878d0f8e03b405b4cd7961e283a668cc170ec227843618c6d8e4a0cfc6638a4c89ef14346368a6311c6249447289ad12ca27245308b3903860ac45088ca314ba174c66888b10ffa) (ReplayFast.packedGroup 6 0xd941b187630eca2d9c2d680550a9626ac4518555071e143c187832112b5143e13d87fd05622fb465e82d50a2a06dc28787d90fb61fc4337822e8a2b0ac405982d5015a044a1dfc50d006601541df84f399de2922266c8690f810efe65884cd064e0f3c1ed83be899b161403588a30ffa0f3c1ed82b1071e0b5405883bf8a66256a0f4ccd3130500ce1b081e90066252c4ea8ca91a0a2712096c7230c6d01462eb85d50f2100ce0f48361006629b44b480511a0a28e2028ca6f135e259c49482b10aaa014450983cf070e0c8402a812d11ea2fb453281b5149213bc1df876311621f6c2e78cde877f196c5e083b78bc617941c5ca6705371b0c534418d8e4a32d2096c321070e0f3c15887f916ba204c58e882306ca0d8c3b18765082e057c13d84cd025a1ee43ce87dd109a063429c85b880a325a44748b88806701440198cba81af0f7c06b403380a207a4019820f8a6629520adca1f079a27c2033c1070ae1016613b827f042100ce01980558a1a1522019c06700660c3c19083271292019c1938321061e0154669894e80ab14cc107403380ce0154019805902b616a44b7820f91c22e220adc15b041e2f4c033815b05361d941e58c170d22104459c87ff159611ac3a78b8885371a4415888b110ba1ff428a415b8ea61d441c283b717a62fb42cb87f9163a305c58788cc80b3019c02a803317a601642d185a90ebe056c14d882507161d541c28a0f074f172c20b438b874e1a44158859907160e1c44d8aaf077325c4478415b86c21b0415887530ea20e1460d859917da0efc3fc826504be204c1b2810702b6292c38087050caa065426785770d1613b45fd87c480b32f4c033803300b20a6c4588765079e0e2c2cc83b90d6228521dcc755070a019c14d88b10eca0f3c34882b1113625c450b429b8ffa2fb41c283870fde1d5202cc3610ea60e145f687f9163a309c3b283cf12c100ce0da81c30066083c4ab40338066070c02c85a905360e9e3588a4a85370d843a987510b320efc2d4875304ca070c3608a4b02b7196c380405986c2309c3b28725079e016439b83450a96261a02cc65b142900ce0e1805900660f7c0ad405980b2083e4b6896f1711016629980588067155410785ab0b5200ca107c8b50f4a22bc40a88b103860a6c50a86b1038628540da82b11172276c67f8cd90c22178c50b405580ce13cc2d185a90f9e0ee43b18aab07960f3c4ba83a700aa2a3c58b8b350cb623b202ac2b100aa1a4459c87ff0ff22b2c235820f0e9f233447884078caa2c5a107c055041e1ab43a7840709da1f142e98a4e8e9f1d3c2cb82670852152c5704b3985622fb416b838501621d54570842904ce165c66988cc95c30d5c19f898280ab1d4c3a883b700a90ee645887fd17da0e141c387550ea62f4c3f783b911621ff45f683850ea61a441c3875517a621743f782b10a2b145416b47cf89e616a403381c30f9e1d8c4ba83a715c12cd659a8a4a92eb1d8c1e78c2512c3152c66947cf80ce070c27985a90b5616b4019805912da25845c4420f8b322dfa02cc7530ea20edc5e9805591c2165a019c033079e283a019c8b10ffa02cc0e185550066283c45a87a5070e105c03f80550d6224b2019c8b10ffa02cc4578815101206fc0db81c3056215541b087530ea20e145e9859905aa0d941b183bf015a02c408980590fae1f643ea87cf0fe200cc178820f1293334c4ed420f916a1e944588867036a105c20a807f053208341078aa5045e2eac49689310bc6194457944f380ce0ac43b088b1116a21743fe87a509e60f7c4a4897517da0b5c1c287550ea62f4c34887ef0a2a14cc570ca4b11c22cd228acb8f0a2925d61ef8761036a070c0ad895703862f4c1dc495797a62b820adc1c3116a1e944a48a150d6222d43d28949115e2054458880905621d4c45c838513b60d940ad82f089e7019c3b088b10ffa0ac42798957074e25d45f682d7070a1d543a98599167125d60da81c315c20ee66038755077225d2603c59912e92b863a98751076e165c0168c0511d9255e2aa8761116222bc40a88b50f4a0a6c3fe82b112ae319c5708bed070a1d543f7875295c3070c50a86b1117322c43fe8753070a0b540588cd289e715540338761116222bc40a88b50f4a0a6c3fe80b3056232641c28bed05aa0d9405681130fae301c1db83b917a6326c0db81c3036a22c43fe82b1162200b445c88ed0f2a13cc3ed8ae10b9e185264dcaaf0b2e1d4264cc55500ce1d8445888af102a22d43d2829b0ffa0ac43aa875317a616643f78ae105ae2ce65c78691116221744ba85158a2a1812570c1c312e92a3e4f388cd166925d6557896d8d6223b23f7c59907172354557429b8ffa02cc1588b1110120f3c1c38b3918be10545f682d506ca0d8c14c829b041a06dc056811319261f5c3ec87f1045e0e2c3ca890f120a24b4392834516290e2e27985df0fb5019e03382738b5226aa033c273134a0f3c3b287ef116a1e94457881511621ff41c383cf1212251c2aa8bed12920e2c0334949870e061420b438b871623144a482b1038a092c4d88363166a0f3c4d247f781a225fa033c8b10ffa02cc45a87a5115e205415883cf070e015420a836505aa019c04881130fb21fdc14e47ef86160c3434ac965134102ce158838d01660b52139c8c512922e2202ac8b50f4a22bc40a88b10ffa)) (q (ReplayFast.packedGroup 6 0xd5c39181011502032c5f9415f933a153c51940558ba218fc30040058122024c1b3883f04f21e72000c0550aaa00cc00089af147214042db8005061e0ca4190832713ca29ac2dc8a12800b259c473892905620e3c0028a6b0b32228c44e87fd10262c7416a83650ec61d945ab812f0122172c0af8b548b330ac41c7806b0e8a129c2cc858f026604e41b282d50ffa205a002ca3912ce239c158838f000a19bc44e8813163a0d940af87648cdf0ac41c7806b0e8a15e425385991a16163c40b813306c916de1ed83cf13ca284c2db8329064e29ac2dcc5b9132116de1e78a1307b627941ef8005161e29aa2c7c58f0f36211a002c00502ab228c4488154800b28e41c7880312ce239c158806b0e8a15e46858817000a04e416a8273964e225c0aacb030c9a289a002c4a705620e3c2c788451092211c3e9804f197a093434d87f9164e0d9c44b81131606000c00280950c861efc3e2400180aa15541588033071e055400089a90b6e0c2c1398765116222bc3fe889f102a01ac1b283630af2041c1128c7f136e19bc4bf83110d2919be28087390a42147c38987170e461c9464280a901722e6c2ba881f0cde0b623f6c011103d16de461894705620e3c20485b70eca22c445787fd113e20545f682d500d60d941b1824b033a02442c387b10f6a1e6c3ef87f30fb207240898ba300ca08ba2dbc4091212251c158838f0b5a16ac3f688a3113a1ff44098b1d05aa0d941b1876301222572000c2b1071e199c000830b061e0ca41908327037e1d9445888af0ffa20541b28363113e0894083850105620e3c03585790b6e1ce466985210a3e1c4c38b8723190a260c05480b9173615d416c88890cdf13640da85c5036601d410344ff8022220a0dfc5a912b606fa000c6670a021554158838f08121fbc451889d0ffa204c58e8b1117da32f416a836506c62d9c3b18765036e024413d85ad02261f5c3ec87cb0fe202dc117866f0fb613fc000895f0f9d1fbe158838f00d615e43f68b250ec91026158838f08111fb62e3806a8813313c451889d0ffa204c20447cf8b5616b4158838f0f6e228c44e87fd10262c7416a836506c61d8c055895c8f6f16ac2d682b1071e01ac3a285870b321e4c3da8aa510ea1edc3b188b1115e1ff440a820f06c91ede158838f0d9609ec1b186a1102e1ff44884599856216620aac3db079e05544d089a518fe139e58789b682ab0f3c1ed80550066055419384e70f67334c3afc9e10a762772333cced1469186e67a8a3a89cf00cc02a84e702a9178667482d889cf0ca42db43bf854e10ba0dfc5a914a105561e783db077e05544aa8b0f129905561df83cf07ba0f6c1ef855505620e3c0df87fd16222fb465e82d5036e02a42738c470a7e153c07880ab146a1404290857900d6229444e88a710e6204c58e86bf123611f42e6876109822a942ef86c302a9139e1e783db0aaa0d8430d84e70bc2227458e8cd312b614ec63d45e1871e1ff45f681b712220ac416a8cbd16220f741ef806b189e1d142c3820f0f361ec43c787cd0fda1ee405b800501261f6c3ce8367103222d43b08b790f5e1eda273c3db079e16a44ad41bf8aaa205c45188b109ce01ac3ff87f90b8e1fa42f0853f16ca24843b083cf07b615540df8b790bbf199c2ef45e1879e0f6c2f083db079e186c3b08555037e2de466985df92e227a223ec3dd07be0ac41c785ab0ebe1e8455287950f26055423e86990bbe19ca3cec66b045d1d3e24881948ccf31b450741bf87ba0f7c3d98aa50fb206fa30dc917121e16e448245e1917e234c46585b98e4a33020dfc06b0b0e0e3c3a28c4f07ba0f7c15887930f5e06fc126869f04a60d9c0898095000600143e285e10c36187c10844e7914601ac2c3838f0e8a313c458881707ba0f7c1588b1117da32f4273820f036e1e3c1b387ed045e248433388988b6f28bc29d8a508b17290428ac5010a41143e074855089cf22c440b806b0b0e313c1ee83df05620e3c5f68cbd041e06dc3c987b506ce2a943f985ab045e1ebc3b043bf921a28fa138cbed197a06dc559422788a6147a107c2b1197a0b543cd80910fb2044a02ac05500d3083c5374055856200cc1c783bf0a1e239c4b3805500ca292427785b70b721d9202ac055135e25a44b388e70aaa0ac41c7806904e21454185830f06420c9c4f28a1313221c9452484ef0e9e1d8c45888af0fb6227c40a85cf00d61d141b283630b161634348866b044a089c3cd8a69156a1f6434481130d1a023426d8885058a139c008474f8e4a1b3c6638a668a2b259c47382b1071e172c28a87628b970ac41c786cb0d9e09ec5348a6706c617ac32a881710321ff44548bed12221d140da8a650d221842034c055135e259c473855505620e3c52484ef00d216e645888af0fb6227c40a806b0e8a0d8c2c5858d0cd6068c12687b50fe608ba034c92911ce259c2dc832114260c3c4f2838f0ec62d5c3d980690f721f643f985cb00d61d142c5858d0f1e1a7c67a8a648b970ac4451889d0ffa1f6c409836506c6068c337822f009606fc08980ad05b116e6158838f0b2e2d5c28ac8b1115e1ff444f8815016632f403583650b1614543e9878e8b2f0ac41c787b30f721f642cb806b0e8a162c2c6878f0b3332f41268b130ff1165e15888a3113a1ff4409851506c9143e158838f0b0a01ac44e8813163a) (ReplayFast.packedGroup 6 0x2824484880705e20f2c461890c9213267405882cf12fa23fc5ae82d5070a1d4c3aa8909121b14e452249098a46307410782610701241615783cd070e0bc456188069203184c53c48d38e2a26740588a550e4a27c406882af059e1c8c540830b151a234c3fc85391562291417982f10a4624cc0f783cb041e26ec1aa8901143e0f3450449018e2e0df41c1825f0791234e39289f1055e1ccc389830b05ae0b540da83950c26287c53c8355038626ea465c4671465230e291851f041e307445fc37d04be0e0a058c0a90162148c52248b997ca0e041468c5091430e5419081c310ba1ff42ff88738e1a0b4a426c9690022003c442484987361a7c3a248478bae0acc41f484586720c02417c4c902ca2a9210fc1fb0686087a415c0ab056a0b5240cc39506461ff442e82db05a602bc055870d056617fc300869d0d3e112c559480399122bd23f8c6490e611fbe008801300751f762d88b788f9f0ca440147bf8da618ca3dbc029005a149a3d9c65b0c1d1ea6224851e8e9311543a4479d8d621d4235dc2a70e09092e0ce824b045d1a560cf81c88cdf070c109466d8d762d0a30dc7b90f52007a2efc53b138d172e3918cc681070cb4041427f84ee09fc10a45b984ae1d122dbc2150426093c14f45ad83de324a0f5c5dd03d6189a1c6c38d0d11167e21d8599895611622cbc10706cd068e0d1879c8aaf1ff416a450f96da01aa273cb6d05a9121e2808c9488fb14fc507447b8152166221bc57d00d510261e78764876f318c2ba427184e215ba1c8c6a30c1d0e364568610867b0e1c62f427b858a09ce2f9871e84e305d42ba420f827e026c06241e9827e14920c5c2b1031506fe35c875683170e346224189894e1e4a0afc2250d1100060008ce082ab0e443a2824d06c503b634f81c081af0adc66b4083879e00ca034c4a9032900ce1c48189082d00164a5800f0026004442a40018066000400289bb0b6e26ec1c78c7900d6227440982b10106298c1b2810b021e01a441488a310121ff45378bed197a0b5448881b714f22a445458c9501ae010c4f880ed05e1035e4bd893f11fa02dc3e387cd14aa1e343cd84f508f6157a041c9bb0b6e31e403588a310121ff453782b1071e0b540548a9102be2a2a021c725169500160008033000a0c2c02189af135a02cc1ed89a1190225944db4043800a0004019830f06520c9c02180d70166020c52f4043800a0c9c194830f0086035e4f28a6b199e2642021c005064e0c8418787b30085020e4f18ccf131d010e0028321061e0ca41938033000206fc1ee83df0562297c64788f7126e25cc03588a3113a20ec4148b1d0ec2294427a853b0fb6157c2b084c7086e043c55287a101ae1e4441580430a61001e2c28c42800b00040198005135e26b405983db079e26844d28c8109cd001600082b100660e3c0038a57000a020c3fc8b2710262c7445483650eca155c0354083800a020c1c78bed197a24440da81b714ca062c52b896711ce24a4158838f06c222840358691094e160c3d88c9514921d9427a88b1115e1f6c40a85cf06ca184408786510f2a176c533408394ae0ac41c78a6b100629942a4818b00d605543fc88130105062e44e8b1d192a1d920aac38f05620b540548bed036a0d84450806b0d2215e40788b030c72148438c861081e3223c446881501072c741b285570ec900161ed83cf13ca284c5878a6b04e629ac0aa838f17da06dc0da82b105aa32f4535880314ca295c1ee83df12ce239c4948361114201ac34884a70b061e4c3da8aa50fe621d42d88083000a09c467d86a08107223c4578b030ec218e41db8610800b20540024007800200cc04184090166238c49289630316297c00387f9164e2c7445487b70ec9001e0598963124a238c204800705620e3c1b08bed197a06dc078898f0f9e1d9445888af113e2054450806b0fde0d941b184a709da1ed410787db0fe601943ce40f1816603c444e8b1d16ce291a078c0b312c6249447184090fde1edc38a8ba90e71020e1ed83cf04f6020c59388a900d615f419e4083800e09ec1e783dd07b60f7c158838f16222fb465e82d5036e11f42be85a700d6228c44e88a710522c7435f81e9015614fc2a780f11236173404184c1154a177c3c884fb0b3d07a6035889d163a02a4488873f06c207a46698d01184e1c54570848688fb0f3c1ed833d99aa278a13dc3cf07b60f2c00382b1071e1cfc13d857d00d6228c44e87fd10522c7416a80a908fa143c50d89ed0b4e1d843608999067a121c38c84ed0e2a1c7428285030abe1f6c48c84790cda1a3c54144878a42148c25b85a100720524082447d8a7a2a5a13dca5f031714f4523400785620e3c00380b311c624944b18a370b0a01ac44e8813163a0d8c3b1876516ae09ec2d68596816715f42d3806b00931fec3b2400787b60f3c2a48007146e277c506857d00d6228c3fe89110c35001e1e783dd07be0ac41c7858500d6228c44e88a70ffa20a458e86bf16222fb40598cbd05aa24440db80ad016211f42d384f10ec2157c3ed84c70cda10dc0248487105e013c48080068093012424f85cd0a66062c3ee89210f7111f605880ad0b0a01ac44e8813114a21cc1e783db124a258c4f1847d0e4a34022dbc30f06520c9c4f88a8b199e26722ccc5790a4100060008ce482bf057c4dd8ccf13e200e41e68a1f1982)))) (q (q (ReplayFast.packedGroup 6 0x6840cd82d28053023c5594027804e23242a688d5119a00340058009005a0adc3778029110e03bc004800b001a009c46488cd005a0adc3778029110e161402b4029920a00a401583ad05cd015e006800b00121cfc51f88e9001200340058057004e232448280290056016c4518891077223e41f082e480b7009c4648905005200ac3a3838505cd00b601388c90a9a23544668905005200340058009005600b41e686ef11d20b9c1c283ad110e1e242c28747004e2324004800d001623342a688d5005a0f343778905005200ac17383ad00b6237444388e90f120b9402b88a311220ee447c83e186a2152c42940ef8f1223a2016c00d0012002c48280290056009c46482e5005a23e41a888d8805b015c016854d12ae235202bc027119224141858bf8805b009c4648905005200340058009005603bc405880d10d2225c1dc88f905ca0d3c40f8057171a25c4428802d11da17441f08628805b00b4015865b11e10f860068009001625c442888e108ce215a1dcc905005200ac01388c905ca003400580090e620f84462834d124e214a077c8cd001a002c00482f101de209444883b91106009c464890500520034005800900560b9436f88c1069a207c39883e18c920f8447646df919a0034005800912950ee646682f1004e23244828029001a002c004802b05ca0d444a6417f8afe1d1a077c8cd05e2009c464854d11aa2414014802b05ce0e140774057804e2324466890500520034005800900560b941a783b9103d009e2a688d5119a23a436f88ff0f060f4402b817f116a1e94013417f919a23842a688d50dbe23fc5c188e880af238447486df11fe153446a88cd101222c45c14027919a25bc46082af0a9a235418680570052009c17880cb02fe03f21c9c393105921ee1c982d3049e10520bfc17f032e05b40b4887a8dbf0024006800b11c223a436f853d11051b7e4b788c10a9a015c014802700121c8436f8a9690f7153446a88cd061a2414006800b0012105c43d838515212bd611e838281df03bc20b4ae1852a1032106c7fd10121e9416982ef041a2b0a1dcc1ef07712b0e1ca877d08292a5e07e80e7010a05dc3b9487b861a0f3443d4a9186fa1bba2fcc5f90e612a3e0b580e692df00340058009151e25ba493c54500351616474800d001600242c28926951f0024005800d059e2384074802d005214e444985230e2a15344bac7390e6a19841ad454d8012002c006854d12ea23e251fc05b11251ede3a3838512f9016e02b802d0052016c29187b70a02168246cc85311c2150c46c48f18c26190e389873487c300b401586390c8623c20b1c3e105e2058c3b2454d91b215344744a2f8a0214924bec5a70eca15841e5810706f925be4b7888292eb23a44ba853f003525d64608029004e00241ab810502020644073495b96ba24422c2c00d001600242c2895b0a02224a242c435090925be2a288e092db2034179496986ae2bda4b2c7150edd23c65c588f092c30e841bd495d847a1a224adc00d001600242bc858517de224a4abc78b11d12536429894b81a2006a077c17f019600a401380ef01fa23024a4c3d105dd24fe27a855e8dbb1b7431949198c92070c5dc873091a705ec0ba837e8dbf1e9c46981968c6318c431a86df040517562ea85d70f19243e1ac8738921b0414080816b032d2416470871d181223a429988dc920313642ba48d382da1dca3d3c16f032d1e8e0e287a688d30d441dec0c105c50e361dd83bd00c502c6391872514aa1ccc18580b1071a234c4ce835908d2241230dc7530ea218440a787a288d32a044f889bb03de1124157897d11fe186c53184f508d229e46718a87146617642338645107e219431448d391a62952465c80d0e21186e68285930eaa1d441d783b10972018a1c6ca5512021c4c4868a790e660e343488611036a2a3439289f1055e0b3c3918a810e2e0c2c1ac8357137622b450f81ef072a0b4c3fc8ab105de0f2c1e68a0907060dec13488ca871b243453c8a8d0e4a27c415782cf0e462a0452a87330e2a1c4c1858a3308ce246450f890f06b226ec0f78645071a219430d853514890e3631586290d82176454386a30719186e1ca889f16ba186c684491994aa0d5c487c5431339243618587250e462954058844908d20d64480c99d11a7150c51948c389ea1f6a30dc5790e9511a654085d10bee27c4157897b127e26ec0f781c30c7e015442c886115fe2ac43f58ba10c4e0bcc109846708d2312c06a80d10c3502c639289f1055e0b3c3918a810e661c5c389830b01622a34469835906ae26ec50f81ef11860e5416987ff0ff21fa44348ab105de0f2c1e68a09120229e42e8889b0c7e1a441088627052e1b0438049018c2633dc0e988ad06f60e0c465c141079102c639289f1055e1c8c5408a550e661c4c18580b1137607bc4808a0911961a443588a79113611ac1c38859143e2ac41ab82f301a22672484c8650c4d232e4dd88c3150227c415787530c1e0e1453c82d30c7e1ffc43488cb1741240652a897d11fe24043a98751075e3074482ccf314dd240605889bb0e4a27c4157872315020c2c4be88ff0d2224041c283b1113619b453c490194aa25f447f890117322912058c72513e2295438b871506160d541ac80b1143d240629a8a32918706d40e1890081630abc167897d11fe267406880b1120a) (q (ReplayFast.packedGroup 6 0x2fc2474cbd311d123865e988e091bb2f4c46e40d997a6036246ccbd311b100c65e9803080c72f4c03148cd97a62332356cbd30d5923265e988c88dbf0e0436f837a9a5700540d383810dbf05cc36f4d298ba218ec2fe4d2797a616542c880629a4b1c74281850505ca073401d4d238182051c0a483bd0e3a14825c6c5d317193486191882a98af2f4c1c6875304d60b9a27fcbd3002613fa5ffcbd30b7616f45ff4b638b4616945fe877287271e443c982b307250a4e3b8829306112af638c84b9097614923f6caff1562344c38682f28d5727940f78a668c532f4c55e44cb84da09ac174441397a6004c3f6439f97a61cac18286350d5618ca128c17b18ad04de5b1805480b30c3c0f7863f0ba2070c300885910c22bfc55887eb164e306c31482ef05e6016410882d305ae132c0b08251082604dc3dc839e9a3f16442ba4d1d8d1a1a1c14782409a372f4c008800f00261bba68bc6871a2e1a2a3b4c7130ed21a1a68ccbd30daa241434587711a2f17cc68ac28d04812a5e54b8a889a2707bc32286289a23005c0704cdf82e2337a687c6c313a1343620184010009133e26780689a170f6c15b82f69a131d0c3fd8b529a0f1ef43fd8bc097bb2f745ed4d0388ce1b0c5c84d01978233fe3fd840896cb1b0c5b24cf388ce1a4c5c84ced937e0adc4de4ce9895a126a671c9ff0386268a49ec93d1341338618683211341337e04f812699b30c5c1e680328fdf2f4c00787ee99af001c51c857f14ad335611c837a998f07e41804cbb82960f2265bc343070606ac1024cb1880232be375877095d32f4c0088013001e221a355c17715d10a4e14986aa8a97152c4c646ab97a61aaa651c6930daa293a637c2cf194502ce3bd80b298c30b3c6374bb9862e2ee23d1c66518c11a5e34b87a299532f4c09f80629947082c0004c6f8eb2000248cc3291231020e3c1808280671e24019421f8642087a1c9c32107251d26359874897671384637482f8bb22eca076c63f01d900de01b882e967f1df44274ac18be62b02058c7210161068e12681a289ef179c27b46098c122cfa373c1a70dcd326e5e98011001e004c428488b97a60044007801311150f8604f83e0993326dc0fd8a7c96c32f4c5b046ab80221aaa646c3db19252f5e1868bd6990b0b2438f421780820cb410b44438886126263fc72905860fec1804c7b802a031263cc65b161531d63bd87428c3b187444c4c718cb630622d5c5ab16f131b62bc851e98c70e3c3a24c5f8c9e18ca4b6c96d10d531560d381de98a30eb43ab429d8cc2306213ac417083609d414e4c4787d61dc2622c2af05e5310e32b822084fb1ee43678aed04fa306a3f2c2f30fca084a43ec2af10f930a66608b5f0189309600b80c48fc72f843b141f38fc607ca60ec72516ed306e2e8862698130aec4224c078672172a5fcc6930ba62e8c2ff8385036a0b823f8c32f0fe12d961e885d10c7e07bc5b2862697eb1e0c2be885f0f06169c5a94bf3872a0abc16a458d8b1a1d1a5f7c303195e0bfa57ec72915f92fae283871e959b14245664bc187121d125dcc3d115912ea624b856e953f194c54f4b9984a610525c7c12507012e3634985fe97171c6c389833b06052e2643488b311312dfe21e845c96eb04942ba4b6597861d8a5aac43d08b12d0e187889a967f10f44604b39907e201c56440a18146028438f4b3581821482592c2bd0576276c1c489d896270aa43804af38c96070c5ce88f48a9b1c9c2a645999542166256dc9d914122ef45014057860a015c181446f829a11bc00b80c6958308fc3464abb85ca0b840a58aba957f0af41708abd87520eac0314abb84da018a559c71706fa0e0c0a7825f00c513f625d814f00c513ee27d84fc955f0af41de494f8aca157c0ae8133196d171e3aa875107622382226c69d08990e9e4a78011001e004c444427784ee171c3a3427791521e941d3405b8ec62d5c02d827715492a5e43b8a1d0f022a3243bc7790f0e287a302c02500461812027c04f10ee1a82548c5fb10e524062808901173525164a280110026003c4294a3f855e0c34177496f8e3a1c54180830502ee038247fcbd311fd200e2d682ef05e207bc06889948b5b29342d689f880130024401438d80120e323f7c0090fdd19b6004866c92bb002455d49578012328a30dc0090c351aae00486aa929b002463a494b80123232038c00900e1249e0048bf4920b002463840538012014a037c00900dd00ee004803a80e70024039403d801200f201fc009007d23fe0048c1c91f300245ba48f1801230a2476c00918a923a60048b9891c3002455748dd80122cfa46cc00915e523560048ac080c7002403148cd80122af2356c0090d5923260048abe918b053c0a1837e918312e422c482d89561262373c25d04811b960a2842c8dbf050c09445b586260abc56d87308a1f0b8c173834f03bd07061ca874c83732bec0e081b880b307b402c8626837306e45594027801200f401d82ad055e0ac444486ef0e522faa006c72512a5002e2878b048013009c006800b001223a4470892b0a7e23e466788c08b0b17ac373895c8a9b1b943b843e182e203821dcc1710251087e1c382b1113502be1ce80af05b506862da8b7883371b0c3b141598b5e1d920abc659043d03be2b7808f89c21a1a02dc15702b21d9202bc291040900b61f887708057) (ReplayFast.packedGroup 6 0x2a721ddc47f061609dc0fb8a53006e27e4282850300361404523871d0e2a1c64524857d163630f40358385138e0eec1de82e107e20734643447f84ee07dc5298501148e00dc4fc85050a06006c38a84ed0e320ec4524857d163630f403583850d22271c1dd83f307e20fd44f08011056e1cc4370888f12ca20f441f85a309b2157c3438669149d0eee34887730ee213843718ca30022292c0b781d5085a1bdc3084277941e0cbc0fb8a530f0e00dc4fc83890a0a140c00d8501148e1c54276871914922c6c451889104ee2934320873084ef291c507878713f20e245248b1b113a20a4409857d12be248446f861907761dcc3b783cb052a327437680110806278415b827719e10eee50789f9148e0eec2e080790dda13743b8863703fe10121ddc5a30c32257c49088df02f205ec3b8807b193a278423f82b7079a0d8a1d8c7150e3218e4320864d11b62932197c5050a06006c192832f138e26ac0e683b087731b84008423b847600420fbc1f711ba283c3c58a4887631c742d841f787761adc470859d03ee271c1c6875483ef0ec452583bb0d4a293c2e986b90d222374507803713f21414281801b09da0ac40fb864d0c9214644d58b45077107de4fc8387064a293c2e984ed03ee14640da8b9d0f5914664fc838705621c742768719036608941228c73051a146c52a83cf0a32205c1b1451b8e2a1dc21ddc8dd141e0ec4525803713f21414281801b0e3a13b438c875111fe146c1dd89c7064a0e1c3a9825f04d206cc32681f785621f3c39889ab111e07dc65043bb8e3a07441dd82e68b630c2c19882e50182263228cc8910ffa0ac419287ad0bf21f6a1dcc1b5039a1eb44e343b18a0a140c00d83b103a623fc3ce43b187621ac438c87570a3218521d8c3b1029e1e721d8c7190cda185428c8750806f00dc699827d8f0a292201bc501148e257c49088df0e321f0c447888d113e20f458e85b114960ee452a827d070a00dc1e583690ec62d5c3b28d350d8216cc52987450e8e1a4425385830d12293c34d86cb156d00de3e1888f107a223458e85b114960ee452a827d070a2254434889f0a0a140c00d895f11be1c7438c85c702560ec40a08a5307061d143a3823f034e1a442538a4f0c2201b434d86390cba29343c989ab0d862eac417819b0ec207b401b45c78f86223c41e888d163a16c452583b904fa0e142808a47113e1414281801b0b8e34d463e45c78e32069c119894c84fb295413e8501148e1414281801b0e3a0dec0d3874914a6171c52447498d6234b22e3c71d09da15f44be43b98b62292c3e1888f107a1414281801b0a02291c38e871509da0ee43a48d3d00c62ae41bd837d0472041c0a181150b8e004452986e10eee168c4978560957316c452583b90e3a1404282850300361d2469e80630f86223c5ae888d07960fec1ff83eb07fa27840088a0f0dc22ae40da81d51a56271c2e38bd7072a294a55ccab10a0a140c00d871d0e2a13b438c8ab9047e06ac5278d39138e0abc3e285d918be293269cc71d01860b9a55cc381036604fc0f38d3e8e9316c452583b90f862234558888f16ba1414281801b0e3a1c641c28629138e1d241e583fb06d20fac4f08a0f17ae2ae451f4749870a16c452583b90f862254434888f113e14142818501148e1c7438a87190e920ec463eca53186f24bc3a34749803623e40318d3903a6097c527861100da06cc1c18639149a079c63e85d9186e189a1dcc5050a06006c280871d0e2a1c6402f80610e92253452681b5034a069c0ea86411a76271c1c285b513c20fec18483b9070534fe1738a3f138d34f602e82331a770dec1c083ff025134e611f868915821ba424c4d37874a0e8c0314d2d8e32185422a85190eae30fe1d883af00c516c661f8a550a02291c69687c3111a2c7444a8869111e227c38e87191a6a294c0b2838506f609f61e584870ec905964af892111be2e8c3a28747149e1a4434f869d0b061a243c786c10da61d8c3b08a4d02ca16c431d827c9a6b29542808a470a0a140c00d871d0e3223745078a49192a2d4c597876113c20f2c360837b0706252c1d88a4f02521b0c0b8807b149930fe61f8d3394a634c62e388e91a5f0ebc47f4c3f9a5a1f0c447889f0a0a140c00d85010e3a34bc37086e3194600443a283ff187d34be52387191a5e293c34486a715e2126426c89649a5b1f0c447889f0a0a140c00d8501148e08fc5278d2d14a634be3498c3d149134b62828503003608cc47f85c68f87140c38a87190f862abe31c8641149a137c326c641149a1414281801b03ee26ac3268a2289bf18cc26f86348c83190451147c38e621f0c4f08313155e271a3e1c30b0a0a140c00d871d0e2a1f0c4e38329064a26ac50781f51a4b0f9418047c386161414281801b0e3a1c543e18305060225bc1f280c1141e349419789aa8f870c2c0d281f50f8626ac1978a0e955f0c2c18c831f141e26341d08aae8f031de43c08a5311ba283a368c76316ae1b425ccc25917312f4e119837a89fb2f4c27e4ab397a62aca55dcbd315752afe5e98abe8b8f2f4c2e3400997a600221c6cbd3071919b65e9866c92bb2f4c4ae495797a6255a30dcbd30c3534165e98d04929b2f4c4a6494b97a6252a482cbd3120900465e98010801f2f4c007401397a6004a47ccbd311f123c65e988f091db2f4c4764bf197a6))) (q (q (ReplayFast.packedGroup 6 0x2256673808290f722543688a950eca21ec4584a9f8be62ae21c5c13700322a7c1c585e90c1a0a44008812302f615cc5fb849108ad0a461648291047308e40d94b0387fa0ffc00840f181e21cc2447ca8d14f2223c56e4aef936229c453989e703362f0c5de4add93761fc450f4a9f826e2a7a55cc295051a1a2244ac89515152a7e00c804708ae17a4306805f09562a7c557c17b02e615ca54fc01500222d84093828d0aea1c740d94a9d880610040084a97827e049a4bbc65b123d091602e824489131dfc5458489151925be52a8a81175a28ca4b2cc210c5e25363bd8a6490ef272c3bd89d6826f21dc280813700ee0054480893b824e04fc29047cf85622df2329c5d90c4d193e35589ae89131e14537438b8032011a17ec5bb0ae504de03c82c910ee24042808377026e17a4306865d0c9e06cc38f82fd040d04de43b890106d61d5c28082c900320f2c22486390912198432a845900c212ac2588ac10ca615bc2d187cf036a06a40f2871f08d21c943f6838b146229dc4dc89ef133629fc0f7831b008204da1c5c38b125f1b4443dc85d10ce180433147ed946626ec5438a8d14f2295454089f1133a119c3d181ef01a20c6c3f688588f9f14042b7865509c2168c560866112020dac3ab8361079618e43e783e508e201646728817071722c43b287670ef60e2a40bc85d10ce18bc33147cf8cc201e43e7462f8da218ba331ca73149629c45148467105d18be30087a313a2070c4da448990ee24041b587570796112431c887b091213645608c8b0efe18bc32b8a99112918be43b890106d61d5c24484d9158218e443d8c8b0efe134c27085a305920f2c40b83e5083e1d9445888910c5e06d44978551077a325c398462f8a02198c2f7862e883f107c382481780f200643e7806108b11dfe3bf881715111dfe3bc877f14d924be5418a75151229445358b8d16e62d9a244c8770a020064244856e912f146454b4895950629d453e8a8903362dcc3d1488f95ba3082446ca730d8629c243dc0190ca61226244845890ef0064411c5490cb6011a329c5bb0ca5205e3bd8a6a8f9f022438247c383de07da3cec34f05c1016653b893b12ee29fc4dc89ef13aa0abc02c4781951a294c2d48a6c8a97152c525474994ce16a452647038bde2bba376c20703651b465fd8a730bb229c2317c2c90e3e15d4317837703651ade52885a914d507d60fa81b28a9716a453245398a9614e4334c98b0a7e28e229cc5330a7226422a5ca490a9628d2329c56f0a02011a326c11d02960e02320c0630922241231bc17702e20e0a319c2910819187e0b8809f01cd17e60e183210425171e2838ba887af0f5c1ec8aa48667004419945b18552310a28dc50112022fdc2ba42838e0a1bfc141825b0cba022228cc87714361df4545447f889231b221bc5e30ca618ca20bc10b199909460ba82c30706094412f8242871b1b8c3b843418802100c00942ff8a4624cc06240dd8682100c06e82fe86630cc41c644158bc62a7a1ddc3e506f90ee61538c7708590ece1438704876311e42af438d82f6138414a8333801e004c43f433189c205ec14a801084cf1c1c37f826701110cbe3ef87b0863f23e438143198db61dd217dc013001e004400d4067968e0d942bc806682cb0e24019816510450bc644f8c3c85df0fd43b8425398161dc437087ee83130ed41d98062826b14045cd856f023a124403140298efa0f4430f85db0051016e1ca877d104a228c4588ac3082e2b94427825300b604d40c44277875e314a078c0f1130e0c644c140f186620c7c4ed402b91d203c401541fd8f1210da015c7530ea2166c1c64029872a0c341578763116222bc45a87fd1012227c3d282ef05e2213c554887b05aa00ac09c84a7005107de3618b6b1755059644f8b1a81e31adc1c6406b91ea17445a240378a02291c01b89f903ee294c0fe8a550f020ccc0b2832f08fe09dc50789e1079603c403582fb138d059619988970f4a223458e889510d2223c44f81fd14aa1e040fb8a53006e27e4282850300361404523895f1242237c38e87190776283c1d881ab034a0ee41ed89e103ea26ac63789c7066e0b846448385076605944a68a4a8773140452381fd14aa0ccc1dc888c87770e241e78b471782105c20a85810b062e643c9805a87630ccc4468ab1163a223c0fe8a550f0200dc4fc895f12421c7438a84ed0e32146436080f113c20adc1ed816305de312c41f861f149a1b4431985d30c9e292a078c333111a2c740fe8a550f021404523803713f21c7438a83bb07960ec2035c88f113e0e3c15880f100d5146652a876315560f2c4f083bb86022e4c19b89ab18de271a199c1fd14aa07dc52985030e2a1c641998aaf16050cce13b83cb03fa29542808a47066622741dccb1d07632cbc524433384ee0f2c0fe8a5503ee294c01b89f90a02291c19989c701662922199c47f13c2141418581fd14aa1e040fb8a530a02291c38e82fb12de0ef41c28c3685f711fc4f0830b0a0a140c00d871d034a07d417289ab01820ccc4c6427788fe278418585050a06006c38e871506020c0c0fa89ab06520ccc4e3898d01820bea0fec1f714a609f41dd88a311220ec439882770a0a140c00d871d0e2a0c2c23f89e107e22bf418083030ee207f40bc83b888ff0c2c282850300361c74189831f063a271c4c689ab0182) (ReplayFast.packedGroup 6 0x15bc48e807717ed13562fa838d0021103e1e68a14826f102c3a38bdb1829032648f865b026e247c6528507087a032420780fb1a4e147454f8457087210ec00c866109aa2df420683a30dfa1e2c0f0876b86960b8a37ec0c9081e349c09b891f194a141c21e80fb153e115c21d843909aa2df420685950032005c3b586fc89ab0ff46488ca315ce13540094ca5923e032425b8ab8992f1c9438f478b857a1e2a55cc65b08b11bf6283857706ee0dac13786fd192d2a7e21e843b0a0e1a3455c8aa106ee15dc0bd8a9e99470ff42dd80129943279c18989cc993b08dc3464c9784de0ecc37b84e3002532461fe83ff002616ec37084e2990f293c2d48a6888af05ec22b4b7d80f22df23c5c2c903c1117638d85f308b91e1e3c38a6d15121e2c50e4c5f94a627544f7887d13351e1e3c38a1b0f1229aa3c3c7850f0e284a1e1c2bd07852eb64fe89f50a7627e25bfc89913f12df620f83b296d714d44fc4b09829a053c173413792ee04da54fc4e10025220e1c7838913811176053806e881727fc5a38a14826f03242078d2708ba04dc0bd85c500f2134c27086bb08150ece14a83b28ddf1bbc536878314391bbe3be877b14250cc60008a0313fe281c349833088bb032425b813702f61db42dd841f0766004c22c4137881e1404064845d002e10ec09b445d819212dc22c445780ee05cc5fb8576881f032425b845e86631b443a188a3113a217458e8b2f0bfa22343b141378aee050c0b98126819304dc064840f0662181c3068ab908ae114c54f845d18be325a22ec135173608dc1b586890dee09ba22bc45702f6103c06483310c0e2ae462f813716fa220c27080130ddd115e20780c916fa115a1e1c62905cd0cc658483c3081e11745b580c9026e18e454f8c5f0b4614041e5859f110615d436084e106620ddc009868d10ae173c2f58c9b0ece22c443384c305f52c26207845d01921db45844b6b881e032414a8b098b3e220a22ec3c30a02167c2b743c3881e032409b83c3155e2dd422b845d110613845b548838d0e1a2c38c83770ae9117614a8aa100e1115e2b785730e320ddc346440f88ba115c2298137153e03243038ab90c1a11542078bb3001e1bbe42b865b001e321a207c50115720f2c5cd856f1612041c09384950dde01740a08d150eae1a2444386c10daa102c207887f001200143e78815115e2bb432d888288af032422e8607157204dc5bf817b1766004c22b4b7f8192117430381370b8e115a584c5091612003a2ccc17300de14242b8445796fa327422b445d8b3204dc064845d153e14045bf800f175a24025bfc1370192117454f85010b3e15d4093805f00ba2d5468e491d8a022eb42b8459981920a542cc8c9088bb0f0c5578c9108ba224c2b78bb309c22dfc0308d1688bb0f0c48e80130aea117438c8c9d80c23472648c2951922345a64bc8570cb6321e03988830a820bea63ecbc3033531965668c530add317e00784d916eb14245ba4bff95162f2c398433780022822004c2bb066e00241704b99950a27bc53f8bbd13712b6e5008adb134503264bb80c896fb12ac21d84568b5b27842d689aa952b2f0c417492f93f2223e4fa887b8a862612319c5d9194a066a1c5c0790809032609b80c90a022a7c1c5851b024a0474629856f0c660fac3b5c5c5124e138426984510d76018a319c0c90a020e2c09b851b024a314c2b785a306d61d5c1ba811d06ee2a7c1e5844918be1dac2068ae10c660a1c038843908a210f4031826f10f604b40da86390cc2078423487ed111e2e74497877d11622e62495c6c30ecd223e368876515de2a54458487b836a168c31c889710f6168c31c8657036a223c0f0476b8a0215bc1fe8b7d0ed6004c38f85f5125619545ff4c5f87f6140448f87250e3e10f44934c5397ee10ec0394c4b85760b92621cce3137d30de68789ce98431a4c6814bcb93e20c4c4eb4bad952e14825d4c46717212e76529899b0a8628c25ccc76714321b0c50b4b93945a29a42a7899696e727fc50a8a79136229944c98895912a1022236c43908d924ee54284218d8629fa1a6c34d05c5107e25881948717032428d8173152e1452064c75101910bf60f0826e83bf151c52440fb8e4a2f2a064c13705fa24ec2a48b9306c20f0c557838b0796112431c86610caa011c22f80390a0e004c03085750ade13840ef85a30e0a022421083e508e2107c30f80c900b203ec3f6881711621d943bd8b7314712e4e1e18aaf16fa2dae009804692770a54143838b0e090bf609b8b6b07862abc17e893b078615d42b985070a12249a17ec3c316fa247417e4b7d8b7615bc449c5070a1201ca17ec2fd0026003c449801b0a66213248ec013001e247422e4b738ef6289c29a8a4896d70f0c09b8b6b16e615d254bc09b152d2dce03a893a96d7141c284807096af14d452a4537948614dc5294b2f98422a3249dc04708be005c48e438b8962117a148c05f00c20f1209bc13707162a7c008893b165e17a43068290965f04dc1c58a9f00220a1c14a8b2e96a328541ca89cc968b29e44eb89f113762a0450f8c65055e0c3c1ca889a965f0064455c70509621162447c521018222ac44b8b2f111e2d440784b2f94ea2a2c541876516e62e3249dc13707162a7c49d8010953f05ec0b98b9a92772a7c1c5807512752a5642e86009277140400a893b0a35)) (q (ReplayFast.packedGroup 6 0x171411c82bd0c520dec12d81e48473214c02c881711621d840d8833304711cce0318d37054e30a4399842890ab2a145188a7f14a630543618ccd17b121465148a4b0a86264a317c7610d8606c2207c40f13fd18365048a8d150e0e2450f44d59a921d82210c9c5038626a21b7c62906f50cce61b86c314fe0e5450b4239850a10820f2c4d309c21c120d8ca1916a627aa062c8670985011e283827101de0a3c009401b8c1a247c6288d03123e1d4430680c908920dbc5f48b7504e2006c2dd862f13a1006e681860d123e112426a83330ea20dbc5f48b7500360b243818575023a09c41b080c90c72196c3308ab9008e018425881e503620dec1e480c500f2138411c87050e2606b42118cc106021fb402c86ed103a25920d8c361036203ec02c896510b22bfc3768a811466207e52a846717411bb63bd8a690c9e2eac533401b8c7221e4443887f0cb61954425885710a2308400d436f8192247c42a80c91a0630e4199891f0cb6167c5ba888710fe1dec4424333923e183462887511a0618341998be904e2247c064881f06de16ec317c01106e31c84605436f8666032468184d50c1a247c3178385103e2fa42ba837106de04741388b750b460d8422486390cb6198432a8ab9008e2a1c03084b107920794062807909c222ac21182390e2606b4660830100b2205c45188b10e8a1d844468693172508e607d86ec818b08e43898cc1018a148240fcbe916ea112443c888711122fa42d1881e8c5f0ccc48f860d1a06135406487570c5e319461882c917a518be2248be916ea09c431785bb13a20b2466a801093a321e44438889803618e432d86551096215c42887bb0d26119c3608b908c5f2fa42d18361089218e432d86610caa011c40f82c906f606c407d80590a4202a444489b3139e29c431789e903862184157830f1651222644489cd13ae270c4e889c7186e33ca444cce5102e22244588c3513692226368881711621d8444686c3038628b44f58a4f08ce2c0240fc6550cc2196c5ba86390bea21e443f8851103e03ec3e188888667247c306833318a315bc2558ab8866703246818c3918a2247c3068d030cb6167c2ba83710d161b541994c518192340c619891f0666215639086d50ee10cce48f865b1a06167c5ba884b0cc2207c32a88510892135442a81c300aa21843f58859163a01cc038803b007a183464885a304e22ae4030805f019218e443f83330ec21c4c38d86c1061222240f7830f04220a5c4554c39958215b43034bbb8e3615b45dd43339a1e190419986c10ec130ce1648c328fa31f4403146078592181a543ca79150e0a14546462f94fe18bc538491d8dc62472618c56f0ae212ac08e806295df048c1c1460d8a02011c32d860c953f2a7c4dc4823942e0f444f4460d8a021522303c23f0705135668180c9057a208c26a84b70a3a349c3148c390785135663986551046140429080bd1a0631cc30380c90b3e324426a892718e61124681882318a214043038b350192148464885a30b3e13545608661018631dc22c806104e202f415e863916fe17145a4807909c21fb430681b103520dec23883850dde214c5c98285137229fc3e189ee90a7279c50a83d115dd183633082bd0e3e1ccc4558c310111135628082710a4202f459a82bd0e4216ec38f84d510ae22142a7885289ab1c8456084d48c0f0af4303860d08aa1c7c3998abe98e7208c2808b350aa10a163d18aa3174508e6008823918e60a143824d5f949a26ac5078a4f16ca278211cc2390021343e36a864096ff2dfc0704d03923e208c4bb8d02981b01e46064d03957212dc2cf8d0e95b71bbc56d87bd1a06309c36187489a1f14046874b998e2e1ccc6ad826905c52b6e5cc88b1116a217443387a515b635343d18d5c840308041804d5d93ce0f6c5774d5b8e2e1ccc1724d59933e2f244de4d578a0233b428d8bf700ee2a5a6aaca711366285c47a89ce98970aec19c8c4b0e3e06a44814d53942e0f344f44d51885210b41ab808683bf33bc51181df1469031e17382e106a2031a67fccff168d353e3a38883141226fc59f89f2982307bc6084d3d8e8e220c4fe89bf182627ca651c8831a7a26fa5cccb991786328a6a6ca03150a29a450c89b50106265a6a4c76516fb2df43618d48813f027c01d415b82b628226a5c71504e1352650083cf142d2dfe0bc8b7e8d6f1adc5454d47913227f25bfc1710ae50a0e14186888f7b2ec43de8a0716fe27f2077c49501dd023e24a808e9a8b275c1928a1e9a870d9c1b1815d0225350653384c3144d09e61b3836504f208ba69fc11700c534f61ca89f29a771b543ba48c79622231a09ec141027934e62338d129a6b27e44f08a0f079a16b2372c14b0dc9071e19781c68133026401d428f8d0e0a3c3464d3393fe2aac4f34cf19402305c4f446fd8dfa146c67885209a5b27cc1e889d89a5712240004d1d871e0d9a68bc25b0e0908ee2f9823b0d1134562f982350d19343e67685209763287c5078bb1142533b62b78cf10ae930066008cec9a07293c5348b7d16cd33c60ba8a968a8b294c2a2899a999b2f0c3b34ca5940e0f6c4f74a8f820a241c5478100965f29e45438a8d165e2a8c5ed4ca3940e29fc54289ef0d862aaa648c59f08b212dc2b74c15940e0f3c50e4b7d94060f3c50c4a9f8386275248ec2a30e091e2e00781268dfb) (ReplayFast.packedGroup 6 0x100c1fa81730aee11e44368a0313f2294c26280c890db28045388a6714f629fc50b869315d61e244368bc094071b441db8a031686228c09b4b439012219c5a143b7940e28c44dc8a1d076e27ba501c6d116ea2194262886f14062bac4ff4b759a82130c5a7c78914151316432886b10de20342628aeb16412d0e2618a8684fb09f45294b2f93de1e144f2491d94ce1e1453f4769899a344a1dcc3f307ea0ee2262ca7b143227ac60889b4871701dc1c544a5894a13123a7c495116d1aee466825f0789040e0b6817702050ede233828398222b5468942418bca0eda11dc5e50daa1a8c3b4874f0d1208ec14186bb123a090254bcb9b145e05cc54b4b29856e0e3c5a14b2591da0eda0afc389113e20545e083630d22057a129c2c304a500b6394802c85270ca4488425387f61ca4129829290970044009884a8ad70fec59242e98ad60ba23c5c78b00262ed2592c7290ee52c864d88a151822279a580c353085d2b6e3948cb09107220c3a2474f8e9e16ec0ca476980be018456d474f8daa1dbc3ba87130ed20edc3a740478be2125c023441f80ba107a54ec7290ee2187c54e4adb9a1e2b6c031458d8a0e163256dc71309223462569c0bf0a292ae66768a2e904f209c0cd4aa3851606ac10444cb8996349a54dc985130e2d1c4cd4a95812602da034c70500d21a2a4e8c2c9070125de3008b2117ad252e146837c924f083c51748e190d6203417a48bd8b2623a4655875111c22fc40a088a18a3628ba426c013109922265df82cb0e3d0ebe1d78237193a1c6c1c04885944616a4513413b91ae256451686c30ec204ec54a426f90921e3a0e5c1cb046a09ba419c5f1092e22da0c2c83303091b3e45f86f0896b17cc164894a830b2a9425a81850b9903b60768aa30d9d04d6693813490ff32a42904413801e104a367c69f072e1d122c6c5f1117907b60f686cf1835131625385fc890b0e742c6424984ba315209dc761115e21bc44f88b110ba2f745c687a317462bac252825502761314124848490bf215438e83c290ab216c44f8bf890a70abc41f481783862e321e1c86f113e2f6c1e18aea81b7036c01d47ed8a022a6a3d3cb5d113e318c582869115a5107e28080c3083d1bde1c782b106c50eee16183ba8de3349c5cd461f8b762b7a306c543128915a61fc83f70021159e58e8b4f0e92066c64344ff85962e3a22fc85f0ec5107e69385248817141c2b8856f023a123403143c38af211e42b74197915a065c0ee43b9801e13fa1dbc4950dae1a1a1b7c5010a3d0cc61cd874685d322fc693429f8f721fd414f424784d2349a11cc9af14d22ef44f241e597ca0e041468242832f09a41bf401b8036195448f40858a0e004c09185768037006c25b808512ee117a0b4cc6702b503264d58a4d149e27840f78652811f26a40f789de810b0214064891f197e247c042801b096e196c55c80170cc200e45aa859f0b26349c28e85950a0215e406484490c7215dc047819719be049c03b807502d2107c37880fd0d761ccc3068adb16920cc45be81e4832f00e41b080fb0246187c1238733032e03f417482390fd90ba61e182bd04ba0dba11cc8531abe016440b8239114616a45ed8a68848f0a9c69b842d08520d5c617408f923e196c2cf8501010a15dc083801b096e198401c8b551572164c693851d0b2a15e4064863915422ad41478c9d0d821b5c37b822504be09740098cdf02d210b407e81e510360b9c174830b011e1ccc5368a53151a16a44e8408f855a07943998247164a023c45888af1012219c69a8a87076e227c19b840a876f26cc540882310050cde2e884c2811f1ccc3de808f1761091e3998747113a2c7440987bd06ce28220f2c733110a0cdc69e87fb0f79023e1c48a08810b006c25b891f010a196c22f4085923e195400d891f096e032404283b71571021600d85931a4e02142b484b701921ccc0478c0d054e2d540f2841f0b8a1aec0b786f1085a097c34641e19a6e0dfa047c01b0ad603242298d271a0608cc45f82cb124d021648f801b096e032455c83b70036247c32d84b708be164c693851d0b2a2ae400c80170cc200e45aa86550ad6159c2d180c9089218e4606808f0772091c0f08b99189602145af87a701fa22220f0c85503c20004153826f110a0e1443f43b98b4615e41b080fb156622fc15e8b2f047234dc66083b8811f006c48f865b096e117c2c98d270a3a198401c8b55157219542b385a30af203245508ab5011e1b0437b823704be09742e2817902de03f421688a11ab6312c174830b19ca27463de88b1101234d4543853b13a12a1e4fa89a7145627746088a0a93a329b44fe8cff14252286000892e866722844514233859208cc1c1401b80360ccc21d85070add221e368888692cb1c9460448ab857a1c7a443c85d10ce17f433143b78e4222aa199c01b08760ccc48f865b0a0e005c44383b6915716ec2de87710dc6004a444c60d15b62d2442a48878036141c21d843d008e0ccc37e48858002281a42ac60d10aa205c45884d4876f117c02f83b690ff280c14289fe86671d4419947338dde2a345378789143d0cce0ef801b0876141c2ba811d08a2018c21e891f01f609c444280470caa198432d80170192112431c85210e6621fc3778332910b16ec1b8801290ff2a343f68b3516890cce3ac83610caa198432d85a30c72))))) (q (q (q (ReplayFast.packedGroup 6 0x2e1c5b0830285471fe45eb42a1855e0c34643408580ea01dc042422187d61dca043c2a307da021a0fcc2a103f20882642cbc5184d2cde4fe8b371425252e2f48c848dff252c1c042898e121bfc14480888473299c4d78645047109ce16482729047228c609462f8c5e208c3b24ca78aee33a42b84c7d85860fdc663482f98fa20ba5cfc30d173d1f0e50b89a50f862862648c26d0791021e2178429028e021a5e3cbc70ec5321e273874691271254449857498ef1c845984c738e661d82637c61500361842633c72106e2187c62582fa98771c841b8861f1876222c2de877298af22fc1214c558e4a0b0c1804c2d8e4a0d0c6164c518e420dc430f8c4b12892d963908c508723196c1c84029855e0c340148b6498a30dc430f8005189716f41ff8772970f1c941618b8698770ff41ff888a810b125c0424c39892e1a3a618c72505860c0c65b8308985f0c0c1848343040930a63b2876107961b0425a4b65855e0f441868b6497d717c45f54c21856e329a1c8c5e507211c3632d873c881f2194689415f8e422cc463885d114ee285453287890ba21c342e786d114ee279c4d88a15081e1b54608815f100d16ee2dd85bd17ba346a310c6210a592f763908bdc876f0edc5294c1b83ce2592014c0291291126e330849a81631cd4058873c982b293c17d8c0987e632ba5f2c72107e60e325eec40107192cce47a8b331821215e00780130022215a56dc94515b6265a5a7c2650e091c065a78a2681171c040458706905b26443c489868f5f29243c48a0e8d5f28343c48a38837318fc0dc42418d96090211dc501047509460bd8250875f1abc1d743378c7a0cda22ec5f108b91bf6395882c837318140dc42418ef61eba11dc6fd0a3d00d6120823a805300d401441658f1205925ecc75918dd0a7e040829e81db1df407641e5857a07925e9c77d19fd094603a825097a31df46804bb780c2315a5dac77d1a1122e615e88b883db18fc0f64bb18a3a355a2ccc17b0b31117638c845c95a7165456942018e5608025d6c2b11a3920b62f78bb68d8f140468f416986c205a216ec41105b91056395841488df14742374653887620b227ec26d09f907c636381f10ca52ea62d48c3484831a8c1204ba7812209e25d2c709189a06525d0c53f13010cf619e8b5910f92e6661d8a3497272f1406b4b3793ca30444d744f989f22e9a310c5e5166d0bde31082f697231c8439b4b8f9a2625fa5bfca0f0dcf261c2a18a0a89370d6439e43178d6a183a16ecb73062e2602147c28f0dce1a32122ccbf0e4204fc39b8ae70dc21b8c5c28b31040e0b7438c871d0a12141c03781d511b209140d942dd82e6115c2b88577095a126c2f3871f05ba184a5bec2b7062e2e925b9c30d0622261a5b2c7db00b5155e2ab805a850b18f41424b4384d2018a575c63f17192b565328a6f135e284c5348b6513c92a3e1a5873c92b719144d8413f8012077c28085930a422e6c28f813f00361ab46ab490781922b542d648e5861e0c9c4c144cd899a130a44ac45b09c5212e4338b43019113166998a78827702644814083801e212a004c91f0cb6198401c8009170a020c50089b3150229fc09d850114ce1d243bd84c50a5a27a42b98cf107b60adc4ca88b10636202440144c59502299c3bd80008277020c5158a3d0a6a2932041c009123e2e146728ceb0012247c5c286610072196c0ef850102761ccc04189ff0a9600045b9852d0ae5020e28086610cb62eb43998039000214b42b98083098a269c5058a27110a22544c44083949226ac50789e1131a020c5ac8c10898b1314355c97f0a7e26ba262c4670ba2150c262457381820d44547413b923e00240ef8b850cc2196c09d89ff14ca292c3bd80010ae6239209dc91f0012077c5c286610cb618e409d877b135e289c4fe8a4908ce1aac43b8b0f0c9e27945b4830f12b62192355c9af0a0218e429685730c9e27944c88b6907b61aaa09dc91f0012077c2808b850cc2196c09d89a7144e27d451180010a5a15cc4ee898907b607bc068831b11762f1417a413b827627e429d89fc91c32f44432413b923e00240ef8501170a198432d80010a5a15cc09d885f949221162a7898c827704ec3dec54312fd04ee2e8854302751aae068831b11c104ee23389910276260a2b9c5011982030459a8b991a4d14b63928126898b261c1418982827722ec5e18d12824f0ce42e182bb18961c7c02b85f1013100260048a67145614ec526400999d613140048ce4818b217c43240098c72247c32d8661098a2df42aa81270012293c29d8a688013155431c891f0cb619842628b7d0da2049c34986c3171e002439987bd1a0e22c40628a0e824f289c442877b027500263618639123e196c33084c503be2df434986d1171e21143bd89af149235045d4886510d621a4224885b10de20344598b8d08d62bac0da887708f20d2c483841f00121aac4f283db056e342c29687668013333c00485910ae62dfc09381731691211636180010696217c4228865066e03225c7c9f9098621a44598d46908b1c9436182bb10be21944578bab0336079c1e5884496fb29e44ff8a650ef6357440d80008a5b14b43e04b7594aa1b0c5274a03986e275a446ca2d0d8628ca3c5c88d14f1131648f86610cb618e43908cbf0c3e1dbc36086e30de6006c0ef8501152e15e42c885950f16) (q (ReplayFast.packedGroup 6 0x14fc4cd46c58796306a240c4810d8a19ca42bc00513c6284452e86d50059212e4b1800512f520962d485a513e200144f148239712130a40fc4b70b411fb602e85a08edb11f44c3473b8a7e265a393c22b06c51c0e54685a714c11c0650989e513222df44fe461f9492294c2be8a468c1b15f4531861f196d10fe3998a1313ca29bc53683d1196d05a6306843f1469056e0ad81691a59191e4f9877d140d18263b187670b5e182230fc9e307a22842306c43f1855182e49980628c13294c3be8a0e8b8b150c4fc45c1932216f652485bb8a86289a2c7c8bf19760df22bdc9dd1306153c4f245578dfe103229ec9cb142627941e88b9e89df0bac1678a79112213bc54586471796122439844ef855e29e454688670ffa13bc29e85cb061a0e5454082d505a6174431e80a9036a070c4dd866114aa25bc39d84f103ce1c5410d8521054a349a29ec2eb09de29e44338a1f0b9631045408b2d103d009e282802689e3230c53144ef89d629e43fe835906ae0d144dd8a1f13e2070c5eb8385072a23a454644eb96ae2912231c46308ca2a9a075c2af10b2218455887eb164e311410980eb05ad00de42e8d29089214f401b851e89cf335c5308a6d0af6290a26bc3950aad132e32c839e894b05e422744478e361c74223444f8b8200142e2443f89e213bc52342d190b62e340de8697113e174c5ed8ba3094a0b441ce883f0f6213ec2c744378696322220ac0c306a2348c0824413857a0b8c55f80c304d6018a106c39507a22cfc02d820d1151101619183d117721006404805a878f12b403143b783222c0213ec27d14a1031e58480c6874f048c653438d966e299a1b8c113033a0d9a06ec11306cd0366393841503f60dc406e80d886e307ec21b435b9472113c53240678712019a1a0c429085e34dc0c4826d028f051c1e34005800a077a166c2cd0aed0cf659089fe85c334fc37842cd89ae10fc65342a195ee04d2143c5e5062d091628089270ae108ee524833714c9075e1128d4283830a940eb822282bf29ec5278a2d1a7226d2090c121194d04de305801a800b001448f403d8bc6114c4a5871f059600f2002c9710009022e36d8ae681070b243814069858a1c0a022c32112fd00d61ca82a080670e540e082af061a139a017c5d1055e344c0e188e0804f02e4291401d8a022cd4060835109960d443f6801b0e75004e5038a1d14da27bc4cd89d5067a294a007c59f00121a2a002c29d0e4200145c285bd0c3e003c1b88c670023215c29d884c801f1c8400286d50ee20f2c5c285bd0c3e22f433284eb0a0200d44ad80110802049c6678a9d0b760d0456d8ae910ae222c007884d0826020c6868323006600740178045038620644124011800a2e142de80350e421b543b8861f09d61404170828d050e01a43548d270a3e00262cf86090d1d0016390861f011613ac3908501117a04dc487879f18321ce432d830b000a312c61d8b651112326c009801115d2104c0418027072a21e4349889a800b04dc60c865b0da218e4390879f121e333c45e808b09d60b84004823b076e1b042de8579199a222c4268823000904de04581370e42057c3b985bd0c19057e201860c826f022c39081371896319c628854310ad04de45e808b09d61c8428082e1026e31dc3308c010e6e0c2c0af87730b7a222c4a2884d15d20bec1d38d1b079a2b245ac803282bf10143b681730aee329c00b8019088a0b3209bc4eb01160b8445e8721026e196c39b835b048a1dcc2de8c9b1a36057c1c64245880a1db4122413789d6022c17086c1117a1c8428086d112b60edc1c685bd197e04fc1e5845702e61cdc54b8577194e0c2c2bc8479088a241c436871f19b2212c156887106de2bcc64181370e0220b43c4896d135d2bce33981370f1229a21c6cc9b128a215c17d83a71a36104c15b896c85c31c8457387710b7a1012045c4eb0e4222f460586e317ba0e34143808b0cb6198436883b705c21e7c39c823b061615e42c8819507661a445df89b3142e28045158a7115e6273a5dfc6d1177e1c045f289f3134a276c50a8b2913812f963c48a65135e27f457989ca977f34f4451880919be34d2170c4eb0e42302c5ee86e3071a0a1c04586610cb61b4428082e10e3e0ab41b78bcf047622f436883b70af233521b7ca17130e283c50589a512da276a170c8bd0cc2196c36883b70e362f945df836f0af2349c2c88195076613f413582e10616335666a87af8e0233a43d74ced94ce1e2450b4ce98a8620b266ac137114622a440487a51a6a337c4ca8cd514cd337e543853b166d336645188a910ce212c3d28d41132a335650b8a0119b227a25dfcbbf0a020bfa1dbc3b714fd333636887fd109631f66aa8a0097cb182400d44eb89d625a4390861f17ca18325f7c72107e20cfc5f7496d88ce07bc18d80d112da344a275c5bd07ea32fa1cfc1fb06860e7c2754c5d80ea01bc165899c97c32f843b04c57943a0f444f7499d98ae0e0a43eca5513ae27c443e899c95ef08dc35486888dfb017c62e403f89b6135c37e403d807a00fc31a488d86a22bda1f6cc7d07d91fbe4468a2a87db1fbc1f64c7d868631f2663c5d90ce913fe37f84ff059201c24adcb2d1452256c5384cb78eca1fec3a24cb18e2e1c4c11e88f0995f09ac0f14b87869e1cf25b0c01919ed183617d860d10ad0fb616187250686) (ReplayFast.packedGroup 6 0x12dc2598c0504320a221c5c6b10cb60e2a1afc65b0c861ac432d8709172a186a1aec721188d0d1e1fa8010810f01d4043431d938e327c2d4800513ad0c1e0bd844e85970afc160806e843b196c60e42098bca1a8c66e41af89fe1bfc0d781e7859601ba0c4c3590b9505b62f2827310c633dc165845300dd00f601e8cf681f31b7431a84df08da2d82075c6d70db20042063c077018d00de35186a711da1a9434883cb0d821b6433d86d70da61bcc37a86790daa00440b9816d006e06240758a7714fe03e40f3830707021c5c39a83b483cf27544f78a7f14ee05b41e584310616079c4dc820906aa2a22104c3cb14ee29fc4f789d50616079c4dc83530a89079e157846b17022b1a07cc5d113de2a340788307140e0d1c4dc863f179221a4218834b10160c7454440f1857a0e02075c6d50da61a9447686a30cf21b6436b80110d4e00dc0c4816d02e61bd4379867b0d821a441e580eb14f22a044f885d101e20c2c07c830714120adc0f38347137618fc56b41e794120c1c4f88a8114f20f2c4eb8b2913760d5424484c518c503e635286a30db219ec36986f30dea1b5436b801102e605b447686a70cf200dc0c480f10d220fa41c082bd13ae02c44eb8a1f13e2225c1af8aa91466228c27784ea81e32a0453c85d10d2210c4183888b0702082438b82bd0e6e32bc4eb88971516086c48c89ba81d71b5436986a511da1a8c33c86d90dae00443538037031205b40bd81730dea1bcc33d86c10d220f2c0f380eb060e222c1c082090e3a1c5c15e8577195e03e439b88970ec6117c45888af0af2224444f81510e8a139c6478b51017e18ec07840f98e2e1cd444b835d06be117c10e857901f20542075c16d02f605cc37a86c10d220f2c1f4843106160fbc60080eb087e228c44e87fd10122c74409876715da13c42e887db09da15dc2ae835513a614dc52f455d927a2b1c4cf89ad0a6f15743e744f18616279c53a8ac706aa26c221fc691087e27344a68c62887f0c2c3608691087e13c41aa89d30efe318a278c6c10d2214dc31f84f08a6f1a444cf8c630ef626ba278c5d109e235641c7889a89e321944358b5d101a2b1c49e40eb861627fc4ec89bf087e28141aa835719c6268c4c2863f08d607bc075443f8ef218ec21f43ef8dea05b421886c10d220f2c1a583ef0efe117a20ec2b71196324a1f7c16d02e615e40a88aaf0186139a0f3c16d02e61bd43608691079629c40f383e90862280418583ef083a0d1c1a589b314fa19243bc843f900a2bb220eca010d22273c631877b14cd0fbe18588a3113a1ff458e8aed14fa0d2c1aa89cf122226ca0f3c3cb060e285c1c0877d057a1d8c0f389ce83130f2c34886c10de61bd41f783f9083a10fc2788a81031229e221fc3f907de1b0434883cb13e628243be843f0ec626fc0f3c8af113e2b920c4c5d107f20f2c34886c10de61bd41f7841d09e2287c29b8c1d112e2a2c5e0863b11462174433889115f6189c3988add036a079c0c44537943e275c10f89bb001a225c54588830c76351459d44f187de1b0434883cb087e1ccc3b187fb110510fe1f7816d02e61bcc36086910796307444b845f0af2054455780c319ad107653b8a7f140e28741da8c1d13aa087c00689b8876b174450e8a8d112e2a243b1863b11622174433889115f6189c3f88731036a079c4dc81898616086a01bc6f30d821a441e5838509fa2abc0c483ef07f21ccc1e08c1d076a1d145468a8914da29dc53f87630e0622c401b8536876b227458e8763191506261c28189076a10fc20e873c876b0eac1da830683130e141e584890c1a062469b84c50e8a2a345308a8914da29dc53f89ef13aa169c18984f0898b228c44e8891163a1d8c3a684c48c1b12241c283cb060e0eac3068745114622744488b1d0ec629e43a6ca8b150218ec5ff460d89122a345308a8914da29dc53f85a7152613c631d8b1e887f1ccc1e58c95087e33ac30687e30e9a200453c89d7150227c445185d1055e13c2483c7190d12136c34644af8d121a3c257849891eb12dc29148e987ee2bd2470c0bf029e1482080c35101820402461c38106f605cc20645958b2a077a05dc0bb00dd171e2e38acd00dd22e639282bb0672015c03a8177040a2592445c23f13a122262ed8cf890f30fd41f9801090e3122c008480194aa2f8452946058c0a23aa3dfc3e90021141e284850700dd070601881c0822f045c2ba46df9a6e0fa421641fb8e5607ec32b86cd8bd61efa29bc4e717c214da35ecb350a4612dc0a785a08cdb287c0028a108c57349c55c42818ec20a043b244b986a62cf21d6c65f17210e2e3a8860f096e186a19eca11135a23d452c41e590121f6c2e8833c834f0e2c3b884e10ee5031e03c840c80e7147c29084b9195101c61d6875500e601c42c981de80e70eb43a987550976079415e801500e6257403188b901362eda039c05d029a143a038c3ad0ea61d5425d81e5057a1b7c13088ff00c6031c0a681a70a1d01be039807100de00420f2c2bd075a1d4c3aa8b0d0cda1af40a18b0903aa0792220c4df088218d2204c5a708110c7618e81ef191913265bc86cd099218aa3abc1bd09f620fa202c6ad0ead03363b18ce71585025e15884f5021e0334055882b012e2002035c2b100d50bee15784048023004417d44d787a20c3415784d690db336c547820e90c3))) (q (q (ReplayFast.packedGroup 6 0x4ea21fc5d9090110263c184088863047c62e43498a0e3192163c34903cd0b1616188e8844f140c11341298a060b1a05ec2c5025101be05e806e82330464037411f823e01ba05cc0b900dd0496092806e814b0294037409d813a01ba163c50500dd026e04d806e82530b1c03740a3814601ba046c08d00dd005e00b812881c7005c0714015802a04a2070c01501c110060f38862879b315c5464219843226f21a3c72118121dbc3b986e9068d028605080e2876b02fc07e4165879a0592182cbcf130e269418d89da8593242c491806e85830f445074211994a317a08dc11b00dd079e16481e682d71c4c38d8305035a015a080c46709ea039e2ec8881081d009e0608351007210545f1810102d6009c0738573058211541de8b4305c9009e080835117c605ac01380e683db0abc2e8830f0c7e33f20b1c63f03de1f9c4038865115e08440b181ed09920a7a1d8c1ef061e18fc337434d821a2ada18ac31506990e1e2008a3e86bf1d542ce895c85470abc0e187c505450d361ca82af17cd0d0e5b782d2865b0304486429b94ce0a6c53742dd83c61b0c53381e30d860b7452642ff8a7e265216ec00503c614ec3f74247869e140400e80c1166a1c5c1a6824705c90b464738967125229246a089cb05a22192132c991062227920abc6590686055a028c051130626f419189da843327041e889d6842f279441289e082431404090857718a60bfa106c51b0a3d078e32c84d082af055c5cb826303c50486284801700ee04820f9c2af06420832059c3db0165025e38e87190995011604b8987008a260204bc097064e0c8c4d2409793820cb44cf408f8dd21bac008406b8dc221e2028c2dd16e62702017c08f161e00bc69881de805f023c1af802f13f2333c43d402f86be023c1da8ccf005e13bc523402f86be0ec40478ccf05d600bc13286550cc218e410c843f00d623bc53889311366265450b8d55139e01040e183270ffe2c9c1c382b10fd21c4404b85f9042e175c028829903e501ae10c82650cc21954017835f076210fc0478ccf0a86264c4bf8cd300d62602210c54313210ec640d808e86bf023c01782650caa198410c881b0861023e01782650cc200e432a8219011e11cc0ef8d310ae610c423981df04ca198410c8039011e15cc1d883b5195a11cc0ef82650cc2086401c808f0ae60ec42d186551a620d7c01783b50c7214dc21083370d822b9c22f85af08d510860ef82650cc2086401c808f08e615cc69883b510ca21ac5ae880d08da11cc0ef82650cc2086401c808f0ae60ec432a8d310b4a0e321afccc304ca195451e88dd1986099432a8a3d1a6228ac10c808f0cc200e42b9835f099a2a021afccc304ca195451e808f076a198401c82190ae60d7c1d8408f84ca19540478a2b132a150c526408f811e00ac0478071198609943308219147628844d489df131627dc2e882b712da28d2047ccc304ca195433086390aba13146988a21135228f44ef898b138a1084047832700820abc5cc87e4898b330c1da82650caa166c5158a3d098a0d7c54088dd0999166e600855d198600bc13286610c7217443068a211352262c4e28421011e0c9c2cd460d8af60994330860d134e1ef44d5460d8aba1744600802f03de183451189c31312034418788cb05e518362ae85d1180218344c0896d138d183613286550aba1744600802f0cc218e40e1830f0c1a261403588dd06dd18360f7859b80822b8a2aec21910a115162d184f18ee62b7c1ff83ee899b00bc13286550cc218e410c83b11802168c5738b850d821b443e2843f0ff2133463e441d879a1072235ca59135a278c52d8a631422272415781ef08d500be1da802f02d111ae18a846b129107de52681f7149d00be0178ccf076a13c4295c85f144500be69884ed076a099433080390caa18e410c88dd0a8a14dc2b984f50762296451289ad1392278c52d852b061e00ba2a2c8dd1a620ed413286550cc218e410c84ff0a6f283c5258a2313c226ac52689f9182211ac01589c689ff1c3c38584f5144a26b44c789e312da296a278c4f5144a13be2a1898e89d71b4441f44c5876211ce46e81de88d7202c43487e9100e216c2e881ef1a26070c2fc847300a90ec61da82650caa198410c81df1a6230041d88a29144628945158a8709ea174446543b184320ec4525853b14c90ec60ef8d3104ca195433083b113f2271c50789e113562ccc52643b183be34c460082650caa0ed4330821908d6273c5008a5b142e31f46a984f5070e1fe440988290f8a0d8c2e786d1044a32ac352868d0af20ec2235c1df1a6209941da866108d6276c4de89a113b2278c27a806a88d708641328661076a077c698846b08ce1744689853b135d11ae4328b5d08d613d4236c9c9067a27ea235c8690ba230043e0445f93ae29e45048a1f137601ac540443f949627e44e38a0f135601ac52644319452270c4fa89a7141601ac51543b5917a077a132c265076a1cd43aa8bf103be108e38a8520814f029c03743ef8022113c3718ae6843f271c4d5821f141d037e0bd87708077037c01d43b584ca1ae447f81de87170f6c49542e3869e0b8a132c75104ca166c0ef42658ea21d4c0a7806304ca2e921afca4d0b5e296a0f2cc010ffa079463e4289937a279c46889a08433196c358835f07161c4c39b87510ea6053c132842300c6) (ReplayFast.packedGroup 6 0x77c033875916ba0ac416c80a90a2a28445238c95045e33d466d89390b72263a117ca1119ea278a046c89f071e1dec3a3857918c6129c3488c4f1636077c033807f102a2d74158846d0cca023450a8a5911d6013c12b815505b20f6c05489e7145e006c58b408d913e1dec631846d0cca0e3c3a384a7189e2c6c0ef806700fe212404688e314221ed43cd87f30f9a08bc0e18c41135908be286881516ba0e3c1588bed05b216c4188832713c600344d6408d913e1dec631846d071e1d1c2bc81df16ba0ac428085e1113e1dec6318691071e1d1c2bc804703be14044248665094e313c58d806700fe20541588023038606f42fd87b50f361fcc3ec8279020e15c42d184190aba1c9413d808d022601941ef822f0ded10661ed8c210dee025420c455d8aba276a2dcc3111726305a20cc24b064701940894081988226ba033c1df0efa0f3c40a889f15ca02042fb846d06460ac428080670f9e041c59f85790aea17dc47d4323913e2cfc5728691102a0f3c37b8225010217dc23683230af21f3c208841912a61c4c38a86890d1a1b5c2a0c6530a3d10662fb8b5d05620b3c1b0833d0d4a31f2191c5eb0b71020644f8ae5056220541e7877d02aa2cfc253807f0f9e04cc5ae808116221ed458286f70fc206740e481fd84161df4630408186160c840408ce113621c9458a408186460c3424d8983185a264a03fc89f0a82255403f884b03fa259a03fc54112aa020403f838f0efa0f3c20c8821163a257c5b389668a8315044b98b5d0d622c146208947038625ac32d8cdb12b2257c2a189428d631ac44bd89670ef6310463046b18e4225a462d8943064e251a352c5d10ab620fa2a0c9590a82257a34ac5fb0d2907063308247038119e609283808cdf0014672466d8a0e0d245f485748c77179431d8c6e8cb309c4227856e86bf1964697835e8cb31d444648754822f141c0a7814b022e125c05346498172148a323c0190be6136a321c0bd192d18ee0e781d900c6046c37842318db21a2411886408c6f000466d862c8c6b079c38f462d805e1cca315c1ed10c9186e05c85208c1b1c9407d82c3124604a411f84db120e1832309c17300290b2615e82c9047e233444544db8d121a3426d84988c1b1bf4300c37b07f20fdc00842198eb20bac4e089cf138e272410c899f0efa05645e28ac68b8f29244f28a571396171c4c845f98c26069467b45c789ea0c441578b38882b28442be8a1c865b0d4420a832c8b8b0ce431f819a8b331c941618beb0a021c9407d827b0b8e04941628575120200442cc8bba8b731b4c34443d387a61bfc2b8857509b200421e9c123159d0a661cd85b910e50336190829907a61b2c06645c3841e163a2d9c5a50b5219b22d8c0b700062e9a198c57d0661166e2cd898084c309841bf45af8b061ec22cec59d1356294c2368b288b3b174427f87c10f8a21a43fc859d134e2444518459d88ce150c5c7421f949a293c5298693043d166e4e38543138516163908ade8a5f23944c0831b137910760f7852f0c5901ee0f7841c807f17ac16180fb0b0a04a4560823f007e15a4008863700f509063bd88a3116231241204509961e14220b8c6d114e21e2c514817114f1021e32a833f010e2fbc57e802d09c212920cdc2bb10aa21944578bab0d8a066a2aecc41134114de3af89e48a1315ec282cccf13ce03a423689dd0a0a0d5c1ac835113b6268448a864b06661e244f24505999e27ac4f385d313ba172c4f4863d0a0a276c236873909361c8401389a1168a26f43be83328a0b25a44f889e513c2140e361882289df28a44d38a0b0666270a268cccf19b6198401344cd855e070c0b1883f09da07b2265c63f055e070c16987ff0ff221a45588bc90eb62b1a264c1231559120601885b088db11dc240853b08d913160008042890329943498a6888ef293c3498a4a88db28b43498a2882e329944118a4a802f005c0b88014802f027c0b88016870f1c5428f42fb8b660f543b241578062055a151c33905760c0458381771a2106862e1806e808725c402140ed8876147a021c9f5098a03b402180ed0cb6306415189bf034227e44fa802710f50a8e0178a0701da196c50081a1134627640f782a313f2336c44742a3941227644678951122627cc0ad8386834327e40d082a3069e26fc1ac835513b203b432f898513e6233c4a88913005e281c17d80b0854703b432f873c834330b4076c1a1001a06840768721054631dc487897485470684076872118b506864978cb901da068450089ff134618fc2e88969111a333c4f989bf188627642408ca3062a0a8c4bb857909da1ea20d0c0ed13fa00bc50389f50f1227cc4b485c5130903b607689d913f200bc5038a09119e254448981a10cc2310424d873d13e626141a782fb137d068650089ff134618fc65c80ed13b227e42e889f508ce150c689898510ca21ac013885b0fd626fc62183b108ee1802076cb0f13f22824500802f0c8e27cc3928a0713fe233c4a889131036333c0068735137e310c4c28045134618e419980ed13ea1a7440c88a31162016c42781a108da0f4c55287930b1227f2262cb6b13ed12060178a0688e7091c0ef433386662aa2214c3f1067610a2236c3d5183d0f5e15b87950f221e841eb872688d704a438f4387861a0e1a22fc75918e50a1630c828485971404315413b8596)) (q (ReplayFast.packedGroup 6 0x105c0338365175a220441f83cb123a19c418c85a30ac903de004810b14d6001c53288e71252001401680510e7e1e1c03f881516ba227c1c782b10cba0aa407b83cb07ea0fc41f986f70f9e2cbc426810d021e0c4c25e8c4d160a1a44351819d0e9631a467d83d681ef1cfc004802d0f0e0aa4003810b14ca19745ae8a6b028e0014028807f10de205444f838f05620b3c07b82d503261a4435186b30e9631a41a08cfb06a60cec4c88b2f1056067c3ba870718b206520cfc8e712521b0436d86e10dc6299c426843f198e054c11683d683270aa432e8b13189a067c371884d14720edc56c40f78552197418583130656088c2178b2f132203dc0c98b8b11b1051e1c7873f059e0d840da8bed06520c4c1958c81165e264415481d907e210a40a384b882170024002802d00a21cfc3c38007113e0e3c16787850afa29d43a58691038a042c54185e50daa1a24456865d1625042e44f838f0012001401680510afa1d2c3c2873f0f0e0ac434c869b04ce0024002802d00a20ac425e810b07960992085c00911ee24dc03f88150dee1f3c115810b0699071644f838f0012001401680510afa1d2c34880070f0a29d415881c5150601b41144267877209965a0822994fa13ac52841c5913e0e3c0048005005a01442be874b0d22001c3c28a750e7e1e1c2f281c50daa34ec34381d789b2194c30a419f8cba0aa430b8c4d0e1211540ca40d9910229f203ec65d05520cec111405194be1e1452b402d800e00140048b5d113e0e3c39f82b118c61d1c348857909ce2504647805114ae036403e8b0505aa06d40368a5b110202a4016407d800a0ca41898325065632044f18415131e197415483f1162631341db86e300f9036644f800500a2295c6278009071e1d1c647800712821cfc2738a5d033e03642f288e3113e0e3c3a38c63094e1a4403f881516ba0ac458282d50f4e095c049845508a61e3c26d87d303ad067e0038005113e0e3c3a3805114ae313c4718009191e318c253807f16ba0ac441f80d90532013a06cc313064a215a028c0050012227c1c78747191e001c4a0873f09ce318c348881505622c6c0cf832906260cac64089e5132203643948a670c3e13d4440805118d1067e1c7889f1636239c49487470b06143463184a700fe20545ae82b1160a0b5412b87b50f621fcc3e58067107e067c51380b10aa616c2058c81519f619ac05840678ab613ec0ce8bac805b13b42904007800a17dc44f8009005a297c52b878518c611b436a838f0e8e001c2bc8691102a0ac40de806707961bdc11286890e2609ea033c0050ee21dd438a84d90a8100b62fb8009107a205444f838f0e7e0ac40338787005a1e142be874b0d2211b436a81bd08f207143b88b63127e2ff20e2c2b1071e205436a81bd000a00241e583b90dee124c245822504f61c4c26d41bd8d161a1c112871317aa0d8a016c73f0012019c3c3800516ba227c42d838f14d608a43a5802d038a2fb4189872f165e1a5c57d83f118d2153448e402d913e0e3c114874b0b02160c4738929000a01fc43782b10f6200b463485d3107e156427d822d0ced00b6473889f071e08a43a585810b0601fc3d887cb0f6a1fcc3c7857f001229ac494873f00ce1e1c40a8b5d0562199436a802d165e0c4c58282d5037a16c427d882b0a2908a639f800900ce1e1c5ae8a6b052626bc15488e7125217dc03f8815071e0ac4348846d0d3e1a7436a802d16261c145978657099e0c4c533868b160a222411281bd0163105c1b34067800a17dc004807f16ba227c1c782b118c61d1c4248b1b08da129c64785831252239c36a82930f6226bc03380b11425019e5ae838f05620c9403387ac8163239c494869116ba00b458989e50c720c4c2da806795221d5a004c0670162227c1c780090e9611b434884a880a31b5413d400981620994033894100121c841888b5d00a214244b48c5b05d602345828911083215f44d6405184ce1cfc033826505622d74390852f0c3e00246348741016201fc43782cf0d821b6c368833d0ce619d4006890f094208b411480511622062c41f878f09ea249427c433d84ca02c45ae82b1059e0cf46aa84eb89ea2202133c73f00ce099430f80090e4202c45ae82b106c22b9c3b8817b089e01e426981a7001a0cf413384f50caa13aa004c57900ce1c8418880b1102a15745c286d511da1dc41e5817b0dee0894004844f09b21a3c38c85f10be602ec292455d80ce12a640a84a88a5f019c0588815113e318c34884a908d914562ea883e865f095c197869484f709ec3b744a98e422e1436a8771079605ec37b82250d1613641f7406780ce3392188c06719ca09940588815113e0e3c39f872109ce1d2c348846d170a1b543b883cb02f61bdc11286890d1617c426c8011093212a41d9427b8ee20f2c0bd86f7089e089426c868a84cb019c33741ab844a06ac4bc83628163019c32d80b0811b0b3c29789a1062225fa033c06716ba0e3c0468a1304f6299420c8bed0a2a26bc330800d19b6099228ac327061e264466789e48833070c040427b80ce0234509865b19b61702117c9910a862922046c1df00ce01fc40a889f071e1cfc158877b189e318c3a38691094e15e404685f7045e06d40118257180a08243da87e118c2082c62081c9082a06742cb851a845f023432d889f071e1dec3a385791636) (ReplayFast.packedGroup 6 0x1ebc5ce4113805618b43908619034a07540e681b5008604cc0178039065a03840d38139173a0fbc15b81470ee21b54368811306de21643c48ab10719051e316817b16fe2e143c4811317020e32070cb0701c22592099c2bf005618b439081a9026504e64f289db0f1200bc4f7402b8f0e00ac2a44133800a142c38f40e188060382089c1130f1226bc5328a6915d6299a089ca17142a26945758a18821f1a3c26c84ae821728dc2d28a3881ef248448d853b125103ce283811b014d037618e89ca81b701d403b86011185036602180d9116222bc40480090421036655582170ec102f662d8a1281631c6422040ab8586349204ac95912be14ec4b340938afa2cfa03fc13d002d01f6037852080db0fa4577406790b222742ff8745036a0e143ce406586b203041de8b35048e148c470881e80633104017824715a602e41e088ed00c60a940e5402d86be3412003c007005a0024645402d805a002400380310a323182016c067113e0e3c0048007006214643a38b5d041600b42c4818b064a284a016c89f0012001c018851918c60e3c3a384a7005a095c011807f102a0ac43cd832f0fb220fc03e83df079e245c036806500060dc203ec89f071e1d1c01688150dee1f3c0ce855b00c9019e44f8009000e00c428c8c63071e1d1c253802d04ae008c03f88150562286c1e786f70f9e067409987b510ea019c41f855b03fa0192033c2570bf619ac3504031800e002439f8489153200b440a889f071e1d1c03e80310dee0674033820b000e002439f82cf1a55019e44f8c63071e1d1c253802d04ae008c03f87b1001224dc158832f00ce019441f4031805a008c44f8c63071e1d1c253825700fe00c454c807d0f3620443e680e908222d7415883db17b20cbc19a82d5107e144454a407d801216245354065805a227c6318257071e1d1c253807f00461ed43f987b10fbe1e6c3ec8815056207245d18279012a044c032815d016101b6016889f18c6095c1c78747094e008c03f80670b5d00c60048550805b001c004873f09122d74158838f05b200845f6807f102a227c6318747094e04e403685f7012600b43cd804f0fb21f34018832b107e19ac1b1836702ba02440858112806301fc44f838f0e8e318c2538b5d05620b64010806d0bee04e4016804f0126001c0048815151600c44f6883f07b601f2018c2b10012024c03f889f071e1d1c63184a716ba0b64010806d0bee04e4016804f01b218645f6830b0156286c0188999064e26dc64c84808157001c0048a8b126e01fc44f838f0e8e318c2538b5d05620b64010806d0bee04e4016804f0f1e024c5f68815079e0c8437b87cf0c6626dc116809114fa326432e878d0e56178c21984de806303a4175800700122a2c44f838f0e8e318c2538b5d05620b64010813900fe00b43c9880f00622fb203ec66b0ded00b65ae82b1071e0b6444f87470a262d74158838f05b2205444f8c63049a0d9c048810702aa0574049806d0e8e04e434880a917da0c2c39f802d06520c4c195883f190202dc2e787c70fa6044c2aa8b1b13ca139c32e80f70c22183c0e78453017a029c06d8990805b2d74158838f05b2205444f8c63049a0d9c04881550e8e04e45f6800700122a2c52083db079e00b405b87c9101e00c65ec8334805b227c631869100da002434d8a830bca0ac440a8155000e2a2c1e78a1b07b627b41ee8b5d071e0b6412683670122041c0ae809301522fb4185807f01d20c9c01889b700fa19740fd80f7039e183c0fc8a7d08a620fc2ee85db017a00b405384bd00760042049cb5d05620e3c16c889f0e8e04e42bc8c6301522fb4004807f102a144404980ab049a05541b3815d0ab6044c3eb87cb016e0cac2c58a5e8157024c28884ed027215e425380a900421e6c3e680b706561484520406d96ba0ac41c782d9113e1d1c09c802117da01b42888093015603cc05b40ab913e0e3c3a38c63094e001c03f881505621f1c3e687d30f362124126815514f20d9c1ef855b022501b65ae82b1071e0b6444f87470272318c253802117da002403f883f00da0cac055893714ea1754137406d856220fc44f8c6308da19945ae838f05b21d1c09c84a700422fb4003800900fe2054167806d14ea24b453c804f065232841268155190207ec1b38a71012217742ed87970f321f643e687f301ba042e0bf80b680db227c1c787470272318c253802100fe20541588849108e1e6c3da87d90f9a1fcc2d882790afe01b207bc7190e2a1c7409481cf035607d2056c5e518dd01b644f8485071e1d1c631881505621444056883f0226057403640dd87ba0f7c0d180dc80db1bdc3e783230345019e44f838f0e8e160c63184a700fe2054158806700d902c612586f680db0cbc41f40518ba2292a016c93711ee2a9a003c005001220545ae838f0e7e0ac4003802d0f0e042c5358a65028e043c0288a690bca1b540de8689044a0d8c1e581d71a7501460878b5d071e0ac4004810b14d603dc4d78329160a06dc65e802d0e7e1e1c0038a65028e239c494800500a201fc44f806d0e961a64058883f09ea09f2036c8e7125201fc40a82b10b02160c3d8806d00ce2204533410f821603dc4d78b5d001229ac1948b05036e32f40038a6511ce24a4002802d00a21cfc03f883d102a227c1c782b10d221a8c47c874b18d204ac2c08cfb0f62)))) (q (q (ReplayFast.packedGroup 6 0x310420c885900aa26ba0dcc53f0b7506d639181a314cd06ce0098a570a7628920d5c533146d067e662819f144e150c27984d11321068e29d8a2a833f14ec29f898909a2077a06cc83b101217742ed80d901a6016e17b853080a301445264029861a016c40480288207036402c409589fe119c3de85430ed217644cb40538cc22e1a016c5d10e2a07b4207401b91be294c0ca89c68027004c0ef80530e421c54389862d188200b41ab8cdb15a600e459288ed0462006c008851f0322040c1df8d26805b004c3908ce5005a1dec2e0402d83be014c0168b9c80a7004c39181df0e423394017862d00a629fc5298a6d12762a142ec88610e4629fc0c98c41137207bc392871519b618e432d80270c4e29dc31589d480a7004c39087230c5a31040ef819319ca1c9438a877b1492299c4d7864f012a2194435880d00a61d740cf899119b618e432d817109a207b44e5419f81a20c6c17a4053812a21a4459872300a6004c3908ce50ef629a414d8a6703be349c31682a70b2216540c9876707160f2c0218ab302460e8c6a8409580261c84672877b0e4618b462087250472289a029c02f00261c840298732809f025402740f781ee13320b1c0f702c5067607b809507c5066607b809508c5065607b809509ad00a607b80950051062e07b829e830b03dc04a818480b7025407b805a826f025407b8392823b03dc04a894e823703dc27d4113812a03dc0dc40f381ee1e42077c0f70f29036607b878c819303dc04a8aa4818703dc04a87a0815b025407b87b880e702543cd406d812a1ec2033c0950f25016604a878e80a7077c38a851f0a42146c029801b10d9014e39181df0e2a147c2908bb106c2146c2248053005e004c3908ce50e4a1a440398c4104d611c402c877b10ee019c20c8a6480cf256c368817102261bb2029c0130e42196c0ef862d19b61c5428f85210e7a146c1a5820e8063284c2d98a0e8027004c01886b500261c4c3d9803100261c4c637826300c204dc5d240318062004c0ef87151a4e0e1c28d845510fd00c600981df0e2e1c5438986a3015a00c4693804701de1964248806300a6030c0ea80f302361294378405383be004c38a86a30e2600c469380ef0cb2124402380ad0316018c39081dd098a04d408e83070c0d00c600986a3015a1c8438b81d903b609740e98269156a19e426240138e46077c39087250e2e1c54389806700a61b5c15580c900c21aa40ca80130cb232743468d1500860a3c12f825b006200e4000857305ce11bc2c6806e80631984384401380ce014c07586c1005e1c8467287230e2e1c543418013024601b41c18381079605ec1c285710af21f8c53f8a530f0229dc518845f17860cda009c06700a61a0c2cf84970192018436c86c1005e077c0c9872119ca1c9438a804307b62aac457889f0a3e148c2bc80d9000231040188d4f0025036639181df0e4a1c5c389806f03a206cc103834f03810326033805301d61b04017872303be064c3908ce50e4a1c5c6938d4b0922167c341842300c60b8420f80bf0c9a168c02180d9182e271c4e189cf034622c2029c06703be1c5438980530192349c0cc86590ade1a1c165819d176506663898067019219040ef87150b3e24ca064c7130d5222dc34484cf1a2d014e0ef87170e2a1c4c1508af700a6190408e83d30296108a033c02f0e46077c28681930e42339438b86d100ce06645368a67144e299414d8a6908ce18f419b882f05a221941e888550696284a033c02f0e46064c3908ce50e4a1c545268a4f1496294c5118b750c7a019c2d183c310ca22bc064876318820b02033c723149a292c511863d005e294c23b872116ea293c368819319ca1c9438b871503ee30d40f788af163a26ac44f886f078631040338ba3198e30341c28ca3044a230a0ccc02f1992025407b872119ca16a439186d103be064c39287170e2a11b40cf863912b6082c620862f116222bc42e889f035211cc1ac88830e861d1402185790b12161c1c28b510a3e11242cf86030cb206d4011825500f21e3c4618aa304360a941218199038e13e442941a98a7614fc4c441a390ce150c19b8992833f11b43908ce50b521c8c0ef87250e2a067c620862f116222bc443889f089231b43a1419f8e421c8c0b8846d19ca16a43688193033e010c0d1857918ea2ed45ef88a3113a1f0c58e81aa834711b43908ce50b521c8c0ef87250e2a06a40d1862e8353025407b846d0e4233942d487230da2064c38b81a90eca1d841e581ab11461d141c2837b049211c450181bd10b22bfc0af8ba911de09020dec09501ee11b42ff8605038609044da41ab99ca217443385ff02be06d45d484711366070c50141a988da1c8c0ef872119ca1c540d1c8b10f52221a0cfc7210e4605c42368ce50b521b440c98717117600045e888b1115e1f0c42e8867113e0d2c5fc815e833b006446041938e4a14da0c5c7170e2a18ec0ec81cf094a15b403180bb014d05fe32284c282ab025407b88df138e26ac5078a5303e627820a3c09501ee270c51888d7134e282c0f989dc82672b04256864681131c141d98088822720742ff402b83520694015862d0e42044c0aa8147026633b20aac02f0055051e316872114fe04ce32a88da822700ac31681a5022604cc19c8c7e826700ac0898071057e18b439081a90e3e00140e6850b004e) (q (ReplayFast.packedGroup 6 0x1cc32140fd87f61eec2708bdd04a605e40ba8c3081eb14ec52340ef888e079a03cc2bd12c101d603c8075089d03a61aa83ac81b7263c2d2899080df01bc45c8d1081b3007c15e823f08d5035601c832c81a328942d28a26818304a429240b5815a20c2058c0610fd902165d089c68103264452489e501a214f2039c72b025207fc058406798d6127c25f854f00ce0612036c01f1695016602c8a2680b7288c3228a4c80b319145334035817e0542019c8fd11de1b0c47940138a0201d40918035003201cc00982bd133a05ec2bb84450e3e007c48f401380e600d400c81230a02004c2c98271173619b4246805b187e06fa009c07300da00d400c8059024601d42808005123e004c01985a302f605bc0bc8251133a1c6c15680b5115e227c04087330af201945ce80850a3a03f407f8359007102d60028ce500261ccc0d8862f08be0b741018655165500ce0918073123e0014009806d00b200d400c80770a022e6c2bb82cd0af22fdc22280fb08d60ab404280050e66019444e8b1d08da33942808523015202d410b803100362e0c01989ca816b001467280130c5e078c32a8630810b3394399878113aa2e741e68a1d13de29dc3b2830d1162148c3fe80a905ae243c54f4073806a140404284970be209c46938237193a09b4469406d806a006409183e9099201b403980b50322048205ac3e90992048c0398b9b0b220784378825b00da01dc280857717ee0e8c01a801902fa109c09080f50a4501ce03680350032048c2808073010319b428f407382de0fa40918d270b22078412d86de80db0fa401a81230a02125c13886c71a4e08dc0f0406588da1d0a01ac91f024601945cd85930de200140f388bf07d201b411b80db07520e1439983f902ee0f2c2bc85010026339413980a7015202e45ce8747113a2c743b282170062006c01a8b831395019603681e70a0205ec0bc82e900ca09c2036c50103ce01dc1d3817b05d2048c106406582460df445f84910c0e045c031405980b2247a02dc01900ea1404693824304e21494469848d187e052c69b83c880b3048c03a85010026252c02c8d270de209c40bd805b0a4a0194246849700c6090c0a588d280cb252c200843080b7140422984010a35016600981230a02016422981e70802115c45f40598a02004c4a5812300b222fc38d82bd062e197c0cb861504da098202cc50102f6196c03b8317050e179c1d340558bce17a433c404f8a0e04942ba40298d361a6402c402594d6294435b85a5000a297a00fc02f003e29b4664804e803f013c00f801303261c846728723004a239c52b8a67142613d41e8805b00aa00a44e5405b89e6009600f8025009e14ec5054025809e1c840c98ce5170622bc44f802500aa016c2be8c131965016e02a8721005e007c39980130326339438a88e31392213c23d819480ab015401787250e2e1c540328026804b064c3908ce5009e2e0c457889f005e007c3998013192a139c5e98bb50e8e304c1cb839903561c84017801f0e66004c457889f09ce1d1c1c2804302d220f4458883700aa03a464a87250e2e15842af810709460df437f840d02a6016c08887d70fb21f2c03980b5004a145a02dc013005e139c0b488af009e1c8400f873303261c8c15c80d3107e14cc02d8a3c80ab015402781a9132101560dc804f949200b40178a530e42004c00f8a0f0c3e292464a873319ca064c5a988af113e304c4e387170e2a077c23480c10d79007e027801f03be13444e38055009e1c8c00f8a4d03261c5466d8c410cb626ac0f68a4a80ab013c1ab802f003e294c3908ce514921dec009861f0e4629345238c9503261c5438988af182e1d9461a876100860f2c52786c100aa0e1469b83a50e8e241444e8479095612b4414855f0a3e05a202ac7170e2623c411b8cb106fa10ac09e8191120a21c4031404f803e14aa016c98d0a9e288a00fc02f1996067c390819319ca33bc0da81b9003e1dec6208991135e336c513865b08ce00b200fc19f0e42004c64a81b503260abc67281b309ea33440dc8cef0e5a015402782ed01aa034c294806d05022de406187ab0102310429d801f01b2196c66d898881b3064c38a89a714520ec40f687e68103064c4c88c4119b626bc513865b005b00b4532406d916222bc3ed889f107a22242ee87430e8e157c077839d0736128c036404f833e1c840098c95036a064c1578ce5036613d46688055009e0c3c04084f503260abc3908ce50e2e02cc021805b107e20d43ed88af1086228c3db405b89ea1c840098c9519ca016c41c88af0c3a14c202dc4f50e42004c64a819319ca1c5c44f883d0e8e15841c2810712fa0df445883cb101220ec02d404f833e1c840098c95036a064c1578ce5036613d46688055059e1c5c02780b3008606f444f8b5d107a20fc6278c3d0e8e0cc446385610abe128c1c28059020e25f41be88b1079603620dec807107222bc17985310c462262027c19f0e42004c64a81b503260abc67281b309ea334402a87250e46013c2e8883f1882201c32782f2809f239c3908013192a064c1578ce509ea334451384670a6220e444f8b5d107a20fc3a187470532157c251839d009d01560dc81b519de067c0d984f503260abc00987150e2615e4634857d0a42147c4c880bf0892015453286a3044e115426d80b9046a018a02ac5d10f8a) (ReplayFast.packedGroup 6 0x1c3c15985610abe2f8409784c701210136208802f19da29fa025ca71198628f400f8739121e14141a889b3062a273a019c5e90e3622b40ee80550161002607d8ce5167e228c3fe873f0e661d845a982cf001200040218081008a0e5404b804b00660a6a025c7650796011408582ad058603f4144403399ca2cfc45487a5114e1afc451885d0ec21b043b283d505020e546618033012602b43fa800300960134095818704ea173420d84e500d611d414b80670cb60c7a033c78b08da1b440e18602800702ac3e487d5167e229c35f889d1052228c3fe876507aa0a041ca809100060acc08882d505a6158c05b81bb00cd024e2d586c914f5024659f889d10521d941ea8281072a02ac06187d50236158404880928217170c290810b0a450206167804519ca1cfc39980fb072a13b438e85010252025c000804301021d943b082fb18520f2c14d857d167e2274414855f12fa15842638107015608cc3ea83c9012204ac049cc87056a0442040c2cf0e7e1ccc00080430a02025c38c8ce501f622c4457880910ce227c59f8ae50c3e15f43488a67010226bc3068c69053617640bf8a268013339439f873301f60b3c00f8b71022e1c6438e81df08d6140424380970012010c09d88b1115e202444f8093010104ee614862e822f007c5ad8b710616009407d8ce503be0b3c08b88b1115e1ff4404889f167e15e4290808101522fcc3af411781f6339439f873316a615ea085c4b70b42050c568400999ca1cfc39982cf003e0d84000800916e222bc61340fb9416284c29d8a0e81170b0c0098501003e09cc0758599124616540458d2681ef1cfc3998a1719ca318402189a51986283416780fb01fa285408b839b01ed03f600f865b02d903ee672873f0e6600943e140f7861e174407b40e9847e30cc37e864681bf06041ea882680530e543be88a311622cfc3a280df0b0600a206fc2fb0fba02b206ec01f198101fe00f8974802f007c19f83e500fe0c0c18083a5002e181c162820481b711e456040c9803e069c06f83ee814b03f42b540a38586007c3b2876107961b0461b84b50d460e442f288630d122a84052823d014630c2062cb1d10521d943b082810abe15840ae84c703390246048812f022102d60178cea81570bec14080c8811723b411b81250d160b1424a801081070a8c09d406b898202d201ec719057600145d782e502960a4435d83c515761ba412f84430d1900960ef80d101b600c400f85a3007a0d2c59885cb18f2042c4ad807b0a1200940358ce4804b00942d187590a961b0c5de80c5192900f6041803d195a0374018801f0b4632541108043056225a4068873f0a12022c62d82eb00f602342ce408381ba0094018801f0b4600f464a8221008614bc4328807056225a406880db01d2042c0458cf500f6085c04685d903de2b1c1e587750d82107402d8626807b00c400f8c5b000a339428080dd01a2036c018801f004a168c0858169008602ac041803d0a963304442864b102e2b2c45280650af20d24122403d8106007c2f18651007902ae0028ce50b46009406880db0a02042c0b480430e921b0c055821703de03ec2a580dd055e0c3c5e383cb003e252c09c846b03ce114c32d8cf682731c6c09c40fb8bb20f0c31f890881571404018801f0b460cfc1f280fb058602ac0d685cb040a0a2c1c1837b024a0e8c693840a81a300c42d1834719ca03444b880430eb23254018801f004a168c09f8b0b18b60002068c759192a007c2d180d103bd05be0a0801682d30094000416383be140400f862082af003400040318062048209cc5e7024a1b3a03dca6700f62932085c9af00f626aa06dca69149e01ee2d485a519ca001404b403181b6339403d85a9192a18e4018801f004a168c32a86610cb6293409f81df1356292c0688a4f08ee357c19985c50639036e03d873f0b46001404b85a501b6010c32a86610cb62e1451180391496087c2a38a35065a211206dc01f0a8901ee31c801f0b4601ec32a86610cb613c45338a650ba2007c01285a3192a33940ef850d01a229a456a829b05a20ce40cd40d18026140409a827301d61aa411b8833058e1a2c33c84cf169d01ee2d1807b192a195409f407b8062010c32a8a6700f6299c2d185d9170a29a203dc0050712292401285a3170a198432d8a69144e26bc656846705060a141ad85430a0a036a012c73f0b46009400f80d100621ccc3c48b85000a13c45248a6912e233b42ec807b0cc2196c513803908da14d45f2810b065a33a203dc78912e233b4021801f0e6e0c2c03d89cb000e201c09c818d0b7620b209cc38d06b21c0203dc7890e7e1ccc2d18b8514d217640028a5709ea007c5918c1d135e01ec09c41538b762642068c02501a233943bd8a49003e289c073ccc10841034606885c9149101ae3b9806b0edd03460a985a3063200942d18005012e169400f84f10086299c06885a3068e001404b85a514d210440738b0f042d039e233809709ea169400f82b7017a039c4d74153804a168c1f983f50b0a0042012ca9900490546513823b14cd04f638c8520824704a42904121803e1cd204bc09714ad045e2e881c3055e0c3c169889b09962d7434f816280c3018415382370c8e0bf203fc01f067e2d341f2807f077503fe00f879e81eb007c5af409781ea2892034c09700d2055a039c5e30cb6))) (q (q (ReplayFast.packedGroup 6 0x33943998cb6802f08fc27e8132801300bc00f800912460dcc2f880170d1e00dc3464017801204a4010848f087624d2004c0330252008c010801f03ce18d40048685070200bc00b86fd093213645c2400980920ffc1fe8011008a007c094863503ce00cc01180030ede134c0048381046e19f401f80a701ca243c044400980920d7c1ff804503ce00cc094802300060da43458c9109fa02ec00480e5014d0126022801f025218d40f380330006031c00b83af11fe0124008817708ba02ec356840506d21a2a024c28d0dfe232434540178066000c00f81290c6a173c0118021079633ac3998017012e03442e380670afa021460980fa802f079c09480030172002405380b102ee005c2ab4045803e04a431a80330046000c014817708ba00fe05c807e8067007c01f8c03006500fe035801f124617c424983730dae1a3a019c00307d600841f4806b0252007c0f38635070217ac11b86850d0200cc05380dd01c900ee09480e511ea0022019c0bb00c600c62df84e91129008e00f82bd1246008c1d0876b111602740d040238042025c0388ceb003e0f2c00180230e3213b409480d911160eac16486c100520ffc6728609116222bc433883d11da04cc560809308f203442af857d12e20542011c01f057a248c00182731156030c0d080a702ee008c0148031046e0da4287403181e21a2c55e86288053023c57040238d0a03c431484ad09561492010c003003e0014280801304e6008c2068021051a03c431484910d8d008e280806b112612542c88d270aee34dc11b807d07021c6c3a74021803e14041398013000a0f2c001840d15c200842ba8497001201fa010c00519ca0d7c67585791a4e1ccc41981af070a1d1c44e8b1d0051000e01180030116000c01182c3005e008419c833f068a00c42e18033117e349c4504033800600bc1618023003e140438f8021067e0d1419c80310b860f8418481ad024a10f4291403180420ce4001802f19d600cc1a2833f004614040028ce500260f2c1fb80110062083c399802500761482018c02f19d6001467289010af21ccc01280308067000c1618023003e140438f80330bce17a4092899d00ea04e2019c003000a00bc67580230586007c280871f0bc6003401083390bce17a4092833f0e66339400983cb07ee0be42b38011014e2274480851d017615e447c8747180a0e140194029804a1d92010c01f162a000c0178ceb000a008c17580210a121cca010c003005e33ac01282c30046007c280871f000a339400980210bde17b4092802907960fdc0088901007715e4018c04900c900a616182011339008600680030586008c00f85010e3e004c0b58021079631540d685f5199e3442010c003005e33ac002800d12b605c423682c30046007c280871f0b9e33942b38859113a17f423f8064802f053c1e4400b992203a2001c0a5000602d2004c1290c35000e004833f0e1a0024001802305860bac00f8c5b002e1422004c0090006008c175800b0a0a11b439f8ce50dde025c01088b1115e219c44f8c3d05360542010c0310e7e3394377876105361fbc29d884480170024001873f00460b0c00f89230016008430685f300521bf401f859f096216fc22d803b06f60df411e809f003e30ba01dc3f907ee00ea01fc0290046002c39f80210c1a17cc38c801f0586248c00186490a3e042c25984ad07f20fdc2df845b007703ac27180108053008c005873f0042183438c89350046007c161892300121162010c00b0e7e339437780970d2223b4079889d163a008c00f82c312461cfc67286ef006230a43b2846b02320f2c33e83828017002401183390042002c353862908250086011801f0586248c00187190be6068409382e30b7e116c314802100760fb4075848b09d2138a010c2c316920dac053400b80460b0c00f846b0e3e0364483856901022d22004c73f00460b0c00f80090d461794306846b03aa0822004c003012e007c32d8cb500120a6c5348a670bb233944c88a271426239c39f86ef003e2ddc5b88045139626bc1ca80cd00b2037c01487fd10ce34840f580b68013339404b857d003e196c65a873f0dde2ddc00488af113e021442780fa8013196c00f8b7719ca025c2d3857d004632d439f86ef00060024051400380460b0c00f80030ca2178c1cf8c0701f217e422980728007101c01182c3003e195400186cd0bd607fc2354003812e339401f8c070e7e1bbc079889d10522c7445187fd10ba008c00f8655196a01a4022850d05d60d8401880fd0006272c4738a65135e284c4c88a4914d20e540e1882b09ea056436485d30d96002c30180af015604742c08435026d000e4148b1d008a15f40018a0f09ea0312001c0850afa0e54010800b021226c45258a7309ea000a084c1c312fe14fc4d540fd8e7e117a079cc3d0e8a272c1ca8a12807f008c348803f08d902961fd8b410149008e6618a35199e19a2001cb3f072a0c8444e8be1163a20a436480030ac2157c00580ab0212120c0db80f28043008401182da81870af443140c19866181c0ba8141002902de0cc8624812718a422a861503aa0b7c0604091823e03aa040c2c30c0205bc1c1407d852a05ec270801080d70f9c3df4067914622744048b1d0eca21f202ac12900f9011e009804703ce04941c18901047a0042005c84f16da0e541a1800b05b6) (ReplayFast.packedGroup 6 0x14dc00f82af005e01346758789149229a45138101135e150c487882c8017077c00585f70012000c008802f19d611b40098a49002a26ac31f8333138e288c00bc027108900560098a230026126c42f40138012002c00880030a6e004c24d80150c7a119c14e8ce507a220bc39d8a68802b004c24d81a9144d004e00580110822004c0178ceb001217dc23680031632289c27780270351004e0178ceb0012002c2fb846d002225c45fd80030a6e18f42338013000a025c27a8015002e219429d864f16d1005e31e85f708da2fec42d889f05e222043d1844d00ca26bc15c844b0b06044a00aca6902be0bc443240138022119c005863d001225c45fd85f70822000c29b8ce515aa0f445c1882f1162219c0af4011801225c453d800b005e33ac3498a4d000614dc00f807b14ce004467283d117ea32dc29f8097072a265400e89ce802300bc6758971149a002c2fb8009000a025c17f857d0095002e0058a4b14ca14ec514400b801631c4672400f85fe2932005c009000614dc1e8800f001622c4433897100da198a007c75912e200243b1806d0f15002e31c81208013077c1af8009002204a430385011866050400a8077002e007c007800b11da2b040098cc118f5004e3298526801f33ac06880110a02025c00481290c0e30cc0a08107018208fc276800f0d82007c03c877319ca117c457883d11da036c2b2400b8c0e30cc0a0800a8023003c00f8273002202440088009003e248c2f8837900321a3421d8013118a07a2009c011003e248c1bc85f100321a3421d848f04e6004c28f835f0b410066476800f002204540754011803e003c0048019002219ec1bf826d09fa147c22887d08023007c004800f0032248c010801b0a46114400880628037007c1398009001e006400980970042248c15e82ad0be210cc00180a9184a0d7c67580d10036008c11b868300c6127422880ef0a3e23542bc86d508c21b0400f8cc119ca14dc27a8ceb0e5a117c31688b1115e2f7c5f0883b0fb620f412c8b510a6215842eb82ed01a604c408140238be20dfc3468af901d9004e0098ab480370d7c00786d519ca000c00f8923057a14dc00d8cc1141d008600f8009001e00642f88273000600840a680bf028a011c05080228043007c004800f0032008421d8683118a1492010c01f04e6002400780190be21a34009805d0a4215e447f81490042008e36a85bf02fa03aa010c01f12460af400780030196038c36a8ceb01a21b0400f873919ca0d5c1ac845f028e055445888090a7614f200cc1e7179a18d2008c71b03ce10ec64e400f801e00640f3871b001212d411b812900221a1c550848f0c150046017801903ce004421c800f0e36007c00484b5002604a40114011801e08f401480110cfe1a44010801906f20db40f382bd055a1c6c00f8009096a004c11b800309ee111c2288063005e33ac0188579029a05240688975025214dc00f849b040600e409683b5020a256c0bc830b0eee33945da80f7043100c603f818f006900a60148691004200640f3800f046e002425a8129000614dc00f80310872137429287770af223fc6728ceb01a22ed407d4031801e19fc00c837906da007c00484b500262b1400f85bf09c61be439a4029801e19fc0108019057a000c38d8905017e01fa010c00f00320db40f3871b003e002425a8013046e04a44ab801f00461144550802100c614840a487350df610b2011c51f126a12ec25686868043007c2288aa100c61b9437d87348033007c00484b5001e004c11e8129124611ac43185eb0d0a00641be802100aa147c2908b550962026422d802f0dfa0d7401185bf09c605f40084021801200641be84b50252003c11b814f00c612dc291800f047a0084008801f001212d4009823711fe00641be81291246068404c858f06ba008c2df817c8047007c21287388043007c00484b5001e004c11b88ff00320df40a7806308d61a142f581291246000c03b80210342163c1ae8030804304a401d80a68033003c00f8009096a04a449182370232026c03188f5003e002425a846b1246026c09e4013847a08dc00981351a4e004426c8901009e0de45f5400f801212d400f800f00321c6c61c81e68033248c0928382801f002425a801f001e0064491809b0705006600c8009096a04a438d81e701da1a3a00cc00f0012231401088ed096a2dec3448629187e34dc38d85f10136163a007c019001e008625d84ad0d15003e0048019118a003a00cc009096a048a007c06315ee0024031871b04ee168409e4009801e000c0048377003e0dd449180190252049404d811902e600a4476868b0042126432984ad0a49008606384d915cd003e00f800906ea006449181250252218c08c809b06ee0dac035876b0dae316c476800f00c21a2c1e385248033007c004837512460ddc13985f30a02184c02f84db006e007c139800300320fac280895719ca33ac004861306ea10dc208809709da041c1e5853715e211e464a8565108220f440488af18521dec43b8cc1017a264452482af011a2b2200cc00906ee007c139850106ea248c2f98173000600a4257810f170a031a004c01f0042008c0048273047e222c00c8647120e01ac01786fc803300244458019074a23b200cc009111623243488385047e17cc00c8021079600cc58186e9021e2e12019cceb01a2)) (q (ReplayFast.packedGroup 5 0x1d640088003008633ac3bd81568023002c003801f01ce2922005ca23144e001c00f8cc10351001e00886551832000c021800b0c5a00040068011031218b4672802f000e33aa008c02f19d6004c672862d002a126c0068007801600440018043004a02140038c22802b004c316800b00061312009c02f19d6004400280970afa002c0018ca3003e31c460c87390cc20c2c00a801308da1d2c451880903ca13d469a40158022333c00a400b8022006c005832d093600e2005c05312e20044007801112e2206c29b800b0a7206a4004400b805e33ac4b88025002e000c672862d0016135400e82bb116222bc45a88670f4a353460e86390cb621543314017802e03fc29c400b804a18b40054017805e03fc4b88003002e18b463b8013067208742968019005600f200bc0ff12e2000c0108c7700260ce410e852d0032005c0d2803c8043007c5988ceb004a25c46728003008603fc008800b02c6025c01084090ed900866758011012e15f40018043115e227c5a3847d1535002e672800302b60c14005401d99ca000c4b8830b069e0ce40ad802500173214005401b9986199a00cc2bb003e240c0378056802f007c58380e1010500462de8010800f001c4574011805e26446618a39002e004453380d50006010c32a8c190c6d005e24d89908023264467586190006010c00f8ccf0f3e004200ac1a90059002e00180430a6e0adc40180d70fee34d2004c009000a025c0018043003e29244d5802f18b631dc24d8ceb141e271c5b981651319002600480250169002617580090016004e0018b850daa0322005c0090cca07bc10580030086001404b82eb003e10444ab896919d626345118a4900b60c6c020800b0daa0bbc3b88c15079612f42d688071016001c3f48869138e08541098c79049e01440c5827f0c4d002605a8009149100461c689cb000e201a004c20b05d6293c511805b0012005c4e3400b856e060c06783d9021a0bcc4048166801317640f7820b0006010c15b82eb000e0c3c3f3880710ca31145638c0f1a6a344c0f8816112d21194056898d0fea01042db4003803e002c00a8003198200b2001c00b0026007c0018cc10d55000e00a8971034600540058011005e33ac00980030a6e0abc4b88009003e330400c8997131217643228095000a140c67240198a7e00560058013000614dc00882af12e2002400f8a4914ce29a44d785d91982289c4b689908017002c07d40138016007c62d80fa8023004406e80f50b350046005801f141e27043cf86e68017004400584110c5a000c0178ceb19861e243578a49139631dc01381528023002c208862d000a025c4b880030012) (ReplayFast.packedGroup 2 0x247c00380f512e2001c004802f000a007c6608c5b19d633940058003008600043bd822e8013077c003801319ca25a4008800f0022004c672800712d2003429b800b0a760022006c007162e003404340138022025c00580030086004c29b802f19d602cc2ef4013805e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1847690 : (runProg 6 (evenMask 217) (s1847690,get4 s1847690 0) p1847690).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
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
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  intro h44 h58 h59 h61 h100 h107 h112 h120 h122 h125 h128
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1847690 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3569,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z942,Z4084,Z942,Z942⟩,Z1578,(R Z2565 u58 58)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3835,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1130 7),Z4157,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1866,Z2739⟩,⟨⟨(R Z577 u108 108),Z3939,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1370,(R u121 Z2096 121),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z745,Z4016,Z745,Z745⟩,(R Z1479 u125 125),Z2337,Z3271⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3614,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1002,(R Z4102 u100 100),Z1002,Z1002⟩,Z1621,Z2610⟩,⟨⟨(R u65 Z408 65),Z3875,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u120 Z1196 120),(R u6 Z1914 6),(R Z2776 u56 56)⟩,⟨⟨Z619,(R Z3959 u107 107),Z619,Z619⟩,Z1386,(R (R Z2166 u108 108) u122 122),(R u121 Z3026 121)⟩,⟨⟨(R u1 Z806 1),Z4033,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1508,(R Z2379 u112 112),Z3333⟩⟩,⟨⟨⟨Z161,Z3737,Z161,Z161⟩,⟨(R Z1051 u69 69),Z4120,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1681 65),Z2655⟩,⟨⟨Z463,Z3904,Z463,Z463⟩,(R u121 Z1252 121),(R u7 Z1967 7),Z2806⟩,⟨⟨(R u70 Z667 70),Z3978,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1409,(R u44 Z2231 44),Z3172⟩,⟨⟨Z858,Z4050,Z858,Z858⟩,Z1529,(R (R Z2430 u107 107) u112 112),Z3388⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3783,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1093 70),Z4138,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1746,(R u120 Z2691 120)⟩,⟨⟨(R Z522 u107 107),(R Z3920 u107 107),(R Z522 u107 107),(R Z522 u107 107)⟩,(R Z1317 u122 122),(R u71 Z2004 71),(R u120 Z2840 120)⟩,⟨⟨(R u7 Z703 7),(R Z3996 u107 107),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1428,(R Z2299 u61 61),(R (R Z3232 u59 59) u61 61)⟩,⟨⟨Z895,(R Z4067 u107 107),Z895,Z895⟩,Z1553,Z2511,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z950,Z4089,Z950,Z950⟩,Z1583,Z2573⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3841,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1146 71),Z4165,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1880,(R Z2748 u125 125)⟩,⟨⟨Z587,Z3945,Z587,Z587⟩,Z1374,(R u121 Z2109 121),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z758,(R Z4020 u100 100),Z758,Z758⟩,Z1485,Z2345,Z3280⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3620,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1013,(R Z4106 u100 100),Z1013,Z1013⟩,(R Z1635 u128 128),(R Z2618 u59 59)⟩,⟨⟨Z421,Z3879,Z421,Z421⟩,(R u120 Z1207 120),(R u70 Z1935 70),(R u120 Z2783 120)⟩,⟨⟨(R Z628 u69 69),(R Z3963 u112 112),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1390,(R u44 Z2179 44),(R u121 Z3038 121)⟩,⟨⟨(R u65 Z828 65),Z4037,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1512,Z2388,Z3351⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3749,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u6 Z1060 6),(R (R Z4124 u107 107) u112 112),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1693,Z2662⟩,⟨⟨Z472,Z3908,Z472,Z472⟩,(R u121 Z1260 121),(R u7 Z1976 7),Z2820⟩,⟨⟨(R u70 Z674 70),Z3982,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1413,(R u44 Z2235 44),(R Z3182 u61 61)⟩,⟨⟨Z868,Z4054,Z868,Z868⟩,Z1533,(R u44 Z2441 44),Z3413⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3789,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1100 70),(R Z4142 u112 112),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1763,Z2706⟩,⟨⟨Z527,(R Z3924 u112 112),Z527,Z527⟩,(R Z1321 u122 122),(R u120 Z2040 120),Z2846⟩,⟨⟨(R u71 Z714 71),(R Z4000 u112 112),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1456,Z2304,Z3255⟩,⟨⟨Z900,Z4071,Z900,Z900⟩,Z1563,(R u121 Z2523 121),Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3585,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z973,Z4093,Z973,Z973⟩,Z1587,(R Z2589 u122 122)⟩,⟨⟨(R u1 Z373 1),Z3860,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1153 71),Z1886,Z2753⟩,⟨⟨(R Z601 u5 5),Z3950,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1378,Z2124,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z771,(R Z4024 u112 112),Z771,Z771⟩,Z1490,Z2360,Z3319⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3689,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1034,(R Z4111 u100 100),Z1034,Z1034⟩,(R Z1639 u128 128),Z2641⟩,⟨⟨Z437,Z3883,Z437,Z437⟩,(R u57 Z1223 57),(R u70 Z1944 70),(R u120 Z2790 120)⟩,⟨⟨(R u6 Z641 6),Z3967,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1394,(R Z2196 u59 59),(R (R Z3074 u58 58) u59 59)⟩,⟨⟨(R u65 Z837 65),Z4041,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1517,Z2396,Z3375⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3763,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1071 6),(R Z4129 u107 107),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1724,Z2675⟩,⟨⟨Z484,Z3912,Z484,Z484⟩,Z1274,(R u71 Z1991 71),(R Z2829 u56 56)⟩,⟨⟨Z682,Z3987,Z682,Z682⟩,Z1417,(R u44 Z2242 44),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z876,Z4058,Z876,Z876⟩,Z1541,(R u57 Z2490 57),Z3427⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3805,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1110,Z4147,Z1110,Z1110⟩,(R (R Z1797 u100 100) u107 107),Z2719⟩,⟨⟨(R u44 Z540 44),Z3928,(R u44 Z540 44),(R u44 Z540 44)⟩,(R Z1345 u59 59),(R u57 Z2070 57),Z2858⟩,⟨⟨(R u71 Z723 71),Z4006,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1462,(R Z2325 u125 125),(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z916,Z4076,Z916,Z916⟩,Z1567,(R u121 Z2531 121),Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3596,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z988,Z4097,Z988,Z988⟩,Z1611,Z2594⟩,⟨⟨(R u65 Z396 65),Z3866,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1168,(R Z1900 u69 69),Z2761⟩,⟨⟨Z612,Z3954,Z612,Z612⟩,Z1382,Z2148,(R u121 Z2942 121)⟩,⟨⟨Z792,Z4029,Z792,Z792⟩,Z1497,Z2365,Z3325⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3718,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1041,(R Z4115 u112 112),Z1041,Z1041⟩,(R u65 Z1670 65),Z2647⟩,⟨⟨Z451,Z3897,Z451,Z451⟩,(R u57 Z1232 57),(R u70 Z1950 70),(R u120 Z2794 120)⟩,⟨⟨(R u6 Z651 6),Z3974,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1405,(R u44 Z2227 44),(R (R (R Z3101 u108 108) u122 122) u128 128)⟩,⟨⟨Z849,Z4046,Z849,Z849⟩,Z1523,Z2404,Z3382⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3775,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u6 Z1077 6),Z4133,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1742 u100 100),Z2682⟩,⟨⟨Z496,(R Z3916 u100 100),Z496,Z496⟩,(R Z1294 u58 58),(R u71 Z1999 71),(R u120 Z2836 120)⟩,⟨⟨(R u7 Z695 7),(R Z3991 u100 100),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1421,Z2281,Z3211⟩,⟨⟨Z884,Z4063,Z884,Z884⟩,Z1546,(R u57 Z2499 57),Z3446⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3823,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1124 7),Z4152,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1852,Z2729⟩,⟨⟨Z567,Z3934,Z567,Z567⟩,Z1354,(R u57 Z2080 57),(R u120 Z2897 120)⟩,⟨⟨(R u71 Z730 71),Z4012,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1471,Z2329,Z3265⟩,⟨⟨Z929,(R Z4080 u107 107),Z929,Z929⟩,Z1572,Z2545,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3570,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z945,Z4085,Z945,Z945⟩,Z1579,(R Z2566 u58 58)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3837,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1139 71),Z4159,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1869,Z2742⟩,⟨⟨(R Z578 u108 108),Z3941,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1371,(R u121 Z2098 121),(R u120 Z2908 120)⟩,⟨⟨Z746,Z4017,Z746,Z746⟩,(R Z1480 u125 125),Z2339,Z3274⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3615,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1003,(R (R Z4103 u100 100) u107 107),Z1003,Z1003⟩,Z1624,Z2613⟩,⟨⟨(R u65 Z409 65),Z3876,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u120 Z1198 120),(R u6 Z1915 6),(R u120 Z2780 120)⟩,⟨⟨Z622,(R Z3960 u107 107),Z622,Z622⟩,Z1387,(R (R Z2167 u108 108) u122 122),(R u121 Z3027 121)⟩,⟨⟨(R u1 Z811 1),Z4034,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1509,Z2382,Z3335⟩⟩,⟨⟨⟨Z163,Z3739,Z163,Z163⟩,⟨(R Z1053 u69 69),Z4121,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1684 65),Z2656⟩,⟨⟨Z466,Z3905,Z466,Z466⟩,(R u121 Z1255 121),(R u7 Z1968 7),Z2817⟩,⟨⟨(R u70 Z668 70),Z3979,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1410,(R u44 Z2232 44),(R (R Z3179 u58 58) u61 61)⟩,⟨⟨Z860,(R Z4051 u100 100),Z860,Z860⟩,Z1530,(R (R Z2431 u107 107) u112 112),Z3390⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3784,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1095 70),Z4139,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1749,(R Z2697 u100 100)⟩,⟨⟨(R Z524 u107 107),Z3921,(R Z524 u107 107),(R Z524 u107 107)⟩,(R Z1318 u122 122),Z2005,(R u120 Z2841 120)⟩,⟨⟨(R u7 Z704 7),Z3997,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1450 u61 61),(R Z2300 u61 61),(R (R Z3233 u59 59) u61 61)⟩,⟨⟨Z896,Z4068,Z896,Z896⟩,Z1555,(R u121 Z2516 121),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3577,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z951,(R Z4090 u100 100),Z951,Z951⟩,Z1584,Z2579⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3854,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1148 71),Z4166,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1881,(R Z2750 u125 125)⟩,⟨⟨Z590,Z3946,Z590,Z590⟩,Z1375,(R Z2112 u107 107),(R u57 Z2926 57)⟩,⟨⟨Z760,Z4021,Z760,Z760⟩,Z1486,Z2346,Z3283⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3645,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1019,(R Z4107 u100 100),Z1019,Z1019⟩,(R Z1636 u128 128),(R Z2619 u59 59)⟩,⟨⟨Z424,Z3880,Z424,Z424⟩,Z1210,(R u70 Z1938 70),Z2784⟩,⟨⟨Z633,(R Z3964 u112 112),Z633,Z633⟩,Z1391,Z2181,(R u121 Z3040 121)⟩,⟨⟨(R u65 Z830 65),(R Z4038 u107 107),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1513,Z2390,Z3353⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3756,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u6 Z1063 6),(R Z4125 u107 107),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1696,Z2663⟩,⟨⟨Z474,Z3909,Z474,Z474⟩,(R u121 Z1261 121),(R u7 Z1977 7),Z2821⟩,⟨⟨(R u70 Z676 70),Z3984,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1414,(R u44 Z2236 44),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z872,(R Z4055 u112 112),Z872,Z872⟩,Z1534,(R u44 Z2442 44),Z3415⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3792,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1102 70),(R Z4144 u112 112),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1769,Z2707⟩,⟨⟨Z529,Z3925,Z529,Z529⟩,Z1322,(R (R Z2059 u100 100) u112 112),Z2847⟩,⟨⟨(R u71 Z717 71),Z4001,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1457,Z2306,Z3256⟩,⟨⟨Z902,Z4072,Z902,Z902⟩,Z1564,(R u121 Z2525 121),Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3589,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z975,(R Z4094 u112 112),Z975,Z975⟩,Z1589,(R Z2591 u122 122)⟩,⟨⟨(R u1 Z377 1),Z3861,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1155 71),Z1890,Z2758⟩,⟨⟨(R Z602 u5 5),Z3951,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1379,(R u44 Z2130 44),(R u121 Z2936 121)⟩,⟨⟨Z777,Z4025,Z777,Z777⟩,Z1492,Z2361,Z3320⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3690,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1035,(R Z4112 u100 100),Z1035,Z1035⟩,Z1640,Z2642⟩,⟨⟨Z440,Z3884,Z440,Z440⟩,(R u57 Z1225 57),(R u70 Z1946 70),(R u120 Z2791 120)⟩,⟨⟨(R u6 Z642 6),Z3968,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1395,(R u44 Z2224 44),Z3087⟩,⟨⟨Z840,Z4042,Z840,Z840⟩,Z1518,Z2398,Z3376⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3767,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1073 6),(R Z4130 u107 107),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1727,Z2677⟩,⟨⟨Z490,Z3913,Z490,Z490⟩,(R Z1291 u58 58),(R u71 Z1993 71),(R u120 Z2833 120)⟩,⟨⟨Z686,Z3988,Z686,Z686⟩,Z1418,(R u44 Z2243 44),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z878,Z4060,Z878,Z878⟩,Z1543,(R u57 Z2493 57),Z3441⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3806,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1113 7),Z4148,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1803,(R Z2721 u61 61)⟩,⟨⟨(R u44 Z543 44),Z3929,(R u44 Z543 44),(R u44 Z543 44)⟩,(R Z1346 u59 59),(R u57 Z2072 57),(R u120 Z2886 120)⟩,⟨⟨(R u71 Z726 71),Z4009,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1465,(R Z2326 u125 125),(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z924,Z4077,Z924,Z924⟩,Z1569,(R u121 Z2532 121),Z3524⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3598,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z999,Z4099,Z999,Z999⟩,Z1613,Z2595⟩,⟨⟨(R u65 Z399 65),Z3868,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1174,(R Z1901 u69 69),Z2762⟩,⟨⟨Z613,(R Z3955 u100 100),Z613,Z613⟩,Z1383,Z2150,(R u121 Z2943 121)⟩,⟨⟨(R u1 Z795 1),Z4030,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1499,Z2372,Z3327⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3719,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1043,Z4116,Z1043,Z1043⟩,(R u65 Z1673 65),Z2649⟩,⟨⟨Z454,Z3900,Z454,Z454⟩,(R u121 Z1246 121),(R u70 Z1951 70),Z2796⟩,⟨⟨(R u6 Z653 6),Z3975,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1406,(R u44 Z2228 44),(R (R Z3102 u108 108) u122 122)⟩,⟨⟨Z850,Z4047,Z850,Z850⟩,Z1525,Z2422,Z3384⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3776,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u70 Z1086 70),Z4134,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1743 u100 100),(R u120 Z2684 120)⟩,⟨⟨Z503,Z3917,Z503,Z503⟩,(R Z1295 u58 58),(R u71 Z2000 71),(R u120 Z2837 120)⟩,⟨⟨(R u7 Z697 7),(R Z3992 u100 100),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1422,Z2283,Z3220⟩,⟨⟨Z889,Z4064,Z889,Z889⟩,Z1547,(R u57 Z2502 57),Z3463⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3824,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1126 7),Z4153,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1857,Z2730⟩,⟨⟨Z574,Z3936,Z574,Z574⟩,Z1356,(R u57 Z2081 57),(R u120 Z2898 120)⟩,⟨⟨(R u71 Z732 71),Z4013,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1476 u125 125),Z2330,Z3267⟩,⟨⟨Z933,Z4081,Z933,Z933⟩,Z1573,Z2548,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3572,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z947,Z4087,Z947,Z947⟩,Z1581,(R Z2567 u58 58)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3839,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1142 71),Z4160,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1874 u5 5),Z2745⟩,⟨⟨(R Z579 u108 108),Z3943,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1372,(R u121 Z2100 121),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z749,Z4018,Z749,Z749⟩,Z1481,Z2341,Z3276⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3616,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1004,(R Z4104 u100 100),Z1004,Z1004⟩,Z1625,(R Z2615 u59 59)⟩,⟨⟨(R u65 Z412 65),Z3877,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u120 Z1202 120),(R u6 Z1923 6),(R u120 Z2781 120)⟩,⟨⟨Z625,Z3961,Z625,Z625⟩,Z1388,(R Z2168 u122 122),(R u121 Z3029 121)⟩,⟨⟨(R u65 Z821 65),Z4035,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1510,Z2383,Z3339⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3742,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z1054 u69 69),Z4122,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u65 Z1685 65),Z2657⟩,⟨⟨Z468,Z3906,Z468,Z468⟩,(R u121 Z1257 121),(R u7 Z1971 7),Z2818⟩,⟨⟨(R u70 Z670 70),Z3980,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1411,(R u44 Z2233 44),(R (R Z3180 u58 58) u61 61)⟩,⟨⟨Z863,Z4052,Z863,Z863⟩,Z1531,(R (R Z2433 u107 107) u112 112),Z3408⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3786,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1097 70),(R Z4140 u112 112),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1752,Z2700⟩,⟨⟨(R Z525 u107 107),Z3922,(R Z525 u107 107),(R Z525 u107 107)⟩,(R Z1319 u122 122),Z2011,Z2843⟩,⟨⟨(R u7 Z706 7),Z3998,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1451 u61 61),(R Z2302 u61 61),(R (R Z3234 u59 59) u61 61)⟩,⟨⟨Z897,(R Z4069 u112 112),Z897,Z897⟩,Z1561,(R u121 Z2519 121),Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3579,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z952,Z4091,Z952,Z952⟩,Z1585,Z2583⟩,⟨⟨Z368,Z3858,Z368,Z368⟩,⟨(R u71 Z1150 71),Z4167,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1883,(R Z2751 u125 125)⟩,⟨⟨Z596,Z3948,Z596,Z596⟩,Z1376,Z2117,(R u57 Z2927 57)⟩,⟨⟨Z761,(R Z4022 u107 107),Z761,Z761⟩,Z1487,Z2348,Z3317⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3661,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1022,(R Z4108 u100 100),Z1022,Z1022⟩,(R Z1637 u128 128),(R Z2620 u59 59)⟩,⟨⟨Z431,Z3881,Z431,Z431⟩,Z1216,(R u70 Z1940 70),Z2787⟩,⟨⟨(R u6 Z635 6),Z3965,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1392,Z2183,Z3052⟩,⟨⟨(R u65 Z834 65),Z4039,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1514,Z2392,Z3372⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3757,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u6 Z1067 6),(R Z4126 u107 107),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1705,Z2667⟩,⟨⟨Z478,Z3910,Z478,Z478⟩,Z1263,(R u7 Z1978 7),Z2823⟩,⟨⟨(R u70 Z677 70),Z3985,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1415,(R u44 Z2240 44),(R Z3184 u58 58)⟩,⟨⟨Z873,Z4056,Z873,Z873⟩,Z1535,Z2459,Z3417⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3801,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1103 70),(R Z4145 u112 112),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R (R Z1794 u100 100) u107 107),Z2712⟩,⟨⟨(R u44 Z531 44),Z3926,(R u44 Z531 44),(R u44 Z531 44)⟩,Z1330,Z2064,Z2849⟩,⟨⟨(R u71 Z720 71),Z4002,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1459,Z2317,Z3257⟩,⟨⟨Z905,Z4074,Z905,Z905⟩,Z1565,(R u121 Z2528 121),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3591,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z976,Z4095,Z976,Z976⟩,Z1609,(R Z2592 u122 122)⟩,⟨⟨(R u1 Z386 1),Z3862,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1156 71),Z1892,Z2759⟩,⟨⟨Z609,Z3952,Z609,Z609⟩,Z1380,(R u44 Z2132 44),(R u121 Z2937 121)⟩,⟨⟨(R Z787 u112 112),Z4026,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1494,Z2362,Z3321⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3701,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1037,(R Z4113 u107 107),Z1037,Z1037⟩,(R u1 Z1647 1),Z2644⟩,⟨⟨Z442,Z3886,Z442,Z442⟩,(R u57 Z1226 57),(R u70 Z1947 70),(R u120 Z2792 120)⟩,⟨⟨(R u6 Z648 6),Z3970,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1400,(R u44 Z2225 44),(R (R (R Z3099 u108 108) u122 122) u128 128)⟩,⟨⟨Z845,Z4043,Z845,Z845⟩,Z1519,Z2399,Z3378⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3769,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1074 6),(R Z4131 u107 107),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1736,(R u120 Z2678 120)⟩,⟨⟨Z493,Z3914,Z493,Z493⟩,(R Z1292 u58 58),(R u71 Z1994 71),(R u120 Z2834 120)⟩,⟨⟨(R u7 Z688 7),Z3989,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1419,Z2276,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z880,Z4061,Z880,Z880⟩,Z1544,(R u57 Z2496 57),Z3443⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3816,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1118 7),Z4150,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u44 Z1810 44),(R Z2722 u61 61)⟩,⟨⟨Z556,Z3930,Z556,Z556⟩,(R Z1347 u59 59),(R u57 Z2076 57),(R u120 Z2889 120)⟩,⟨⟨(R u71 Z727 71),Z4010,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1466,(R Z2327 u125 125),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z926,(R Z4078 u100 100),Z926,Z926⟩,Z1570,Z2537,Z3545⟩⟩⟩,⟨⟨⟨⟨Z35,Z3610,Z35,Z35⟩,⟨Z1000,Z4100,Z1000,Z1000⟩,Z1614,Z2606⟩,⟨⟨(R u65 Z403 65),Z3873,(R u65 Z403 65),(R u65 Z403 65)⟩,(R Z1186 u56 56),Z1905,Z2770⟩,⟨⟨Z616,(R Z3956 u100 100),Z616,Z616⟩,Z1384,Z2161,(R u121 Z2944 121)⟩,⟨⟨(R u1 Z798 1),Z4031,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1500,Z2374,Z3328⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3733,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1045,Z4117,Z1045,Z1045⟩,(R u65 Z1676 65),Z2650⟩,⟨⟨Z457,Z3901,Z457,Z457⟩,(R u121 Z1249 121),Z1958,Z2797⟩,⟨⟨(R u70 Z661 70),Z3976,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1407,(R u44 Z2229 44),(R (R (R Z3104 u108 108) u122 122) u128 128)⟩,⟨⟨Z854,Z4048,Z854,Z854⟩,Z1526,Z2424,Z3385⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3778,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1089 70),Z4135,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1744,(R u120 Z2686 120)⟩,⟨⟨Z506,Z3918,Z506,Z506⟩,Z1297,(R u71 Z2002 71),(R u120 Z2838 120)⟩,⟨⟨(R u7 Z700 7),Z3994,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1423,Z2289,Z3221⟩,⟨⟨Z892,(R Z4065 u100 100),Z892,Z892⟩,Z1549,(R u57 Z2503 57),Z3469⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3830,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1127 7),Z4155,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1858,Z2733⟩,⟨⟨(R Z575 u108 108),Z3937,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1366,(R u57 Z2083 57),(R u120 Z2904 120)⟩,⟨⟨Z735,Z4014,Z735,Z735⟩,(R Z1477 u125 125),Z2332,Z3268⟩,⟨⟨Z935,(R Z4082 u112 112),Z935,Z935⟩,Z1575,(R Z2562 u58 58),Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3574,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z949,Z4088,Z949,Z949⟩,Z1582,Z2570⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3840,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1144 71),Z4161,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1875 u5 5),(R Z2747 u125 125)⟩,⟨⟨Z580,Z3944,Z580,Z580⟩,Z1373,(R u121 Z2107 121),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z755,Z4019,Z755,Z755⟩,Z1482,Z2343,Z3277⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3619,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1006,(R (R Z4105 u100 100) u112 112),Z1006,Z1006⟩,Z1634,(R Z2616 u59 59)⟩,⟨⟨Z417,Z3878,Z417,Z417⟩,(R u120 Z1204 120),(R u6 Z1925 6),(R u120 Z2782 120)⟩,⟨⟨(R Z627 u69 69),Z3962,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1389,(R (R Z2169 u108 108) u122 122),(R u121 Z3036 121)⟩,⟨⟨(R u65 Z824 65),(R Z4036 u100 100),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1511,Z2385,Z3341⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3746,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1056 u69 69),(R Z4123 u107 107),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1687,Z2661⟩,⟨⟨Z469,Z3907,Z469,Z469⟩,(R u121 Z1258 121),(R u7 Z1974 7),Z2819⟩,⟨⟨(R u70 Z673 70),Z3981,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1412,(R u44 Z2234 44),(R (R Z3181 u58 58) u61 61)⟩,⟨⟨Z866,(R Z4053 u107 107),Z866,Z866⟩,Z1532,(R u44 Z2436 44),Z3412⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3787,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1099 70),(R Z4141 u112 112),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1754,Z2704⟩,⟨⟨(R Z526 u107 107),(R Z3923 u112 112),(R Z526 u107 107),(R Z526 u107 107)⟩,(R Z1320 u122 122),(R Z2034 u56 56),Z2845⟩,⟨⟨Z709,(R Z3999 u112 112),Z709,Z709⟩,(R Z1453 u61 61),Z2303,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z898,Z4070,Z898,Z898⟩,Z1562,(R u121 Z2522 121),Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3582,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z964,(R Z4092 u107 107),Z964,Z964⟩,Z1586,(R Z2588 u122 122)⟩,⟨⟨(R u1 Z370 1),Z3859,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1152 71),Z1884,(R Z2752 u125 125)⟩,⟨⟨Z599,Z3949,Z599,Z599⟩,Z1377,(R u44 Z2121 44),(R u57 Z2928 57)⟩,⟨⟨Z766,Z4023,Z766,Z766⟩,Z1488,Z2351,Z3318⟩⟩,⟨⟨⟨Z88,Z3670,Z88,Z88⟩,⟨(R Z1027 u5 5),(R Z4110 u100 100),(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1638 u128 128),Z2629⟩,⟨⟨Z433,Z3882,Z433,Z433⟩,(R u57 Z1220 57),(R u70 Z1941 70),Z2788⟩,⟨⟨(R u6 Z638 6),Z3966,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1393,Z2188,Z3070⟩,⟨⟨(R u65 Z835 65),(R Z4040 u112 112),(R u65 Z835 65),(R u65 Z835 65)⟩,Z1516,Z2394,Z3373⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3762,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1069 6),(R Z4127 u107 107),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1707,(R u120 Z2674 120)⟩,⟨⟨Z480,Z3911,Z480,Z480⟩,Z1269,(R u71 Z1988 71),Z2824⟩,⟨⟨(R u70 Z679 70),Z3986,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1416,(R u44 Z2241 44),Z3204⟩,⟨⟨Z875,Z4057,Z875,Z875⟩,Z1538,Z2488,Z3425⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3803,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1105,(R Z4146 u112 112),Z1105,Z1105⟩,(R (R Z1796 u100 100) u107 107),Z2713⟩,⟨⟨(R u44 Z534 44),Z3927,(R u44 Z534 44),(R u44 Z534 44)⟩,(R Z1344 u59 59),(R u57 Z2067 57),Z2850⟩,⟨⟨(R u71 Z721 71),Z4004,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1460,(R Z2323 u125 125),(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z907,Z4075,Z907,Z907⟩,Z1566,(R u121 Z2529 121),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3593,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z977,Z4096,Z977,Z977⟩,Z1610,(R Z2593 u122 122)⟩,⟨⟨Z391,Z3864,Z391,Z391⟩,Z1163,Z1895,Z2760⟩,⟨⟨Z610,Z3953,Z610,Z610⟩,Z1381,(R Z2142 u58 58),(R u121 Z2938 121)⟩,⟨⟨(R Z789 u112 112),Z4027,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1496,Z2363,Z3323⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3710,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1039,Z4114,Z1039,Z1039⟩,(R u1 Z1659 1),Z2646⟩,⟨⟨Z443,Z3896,Z443,Z443⟩,(R u57 Z1229 57),(R u70 Z1949 70),(R u120 Z2793 120)⟩,⟨⟨(R u6 Z650 6),Z3973,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1402,(R u44 Z2226 44),(R (R Z3100 u122 122) u128 128)⟩,⟨⟨Z847,Z4045,Z847,Z847⟩,Z1522,Z2401,Z3380⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3771,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u6 Z1076 6),(R Z4132 u112 112),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1741 u100 100),(R u120 Z2680 120)⟩,⟨⟨Z495,(R Z3915 u100 100),Z495,Z495⟩,(R Z1293 u58 58),(R u71 Z1997 71),(R u120 Z2835 120)⟩,⟨⟨(R u7 Z694 7),Z3990,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1420,Z2280,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z882,Z4062,Z882,Z882⟩,Z1545,(R u57 Z2497 57),Z3445⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3817,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1120 7),Z4151,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u44 Z1814 44),(R Z2725 u61 61)⟩,⟨⟨Z558,Z3933,Z558,Z558⟩,(R Z1348 u59 59),(R u57 Z2078 57),(R u120 Z2892 120)⟩,⟨⟨(R u71 Z729 71),Z4011,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1468,(R Z2328 u125 125),(R Z3263 u125 125)⟩,⟨⟨Z928,Z4079,Z928,Z928⟩,Z1571,Z2541,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3613,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1001,Z4101,Z1001,Z1001⟩,Z1618,Z2607⟩,⟨⟨(R u65 Z405 65),Z3874,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1187 u56 56),(R u6 Z1909 6),Z2771⟩,⟨⟨Z618,Z3958,Z618,Z618⟩,Z1385,(R (R Z2164 u108 108) u122 122),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R u1 Z802 1),Z4032,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1505,(R Z2377 u112 112),Z3331⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3735,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1048,Z4118,Z1048,Z1048⟩,(R u65 Z1679 65),Z2651⟩,⟨⟨Z460,Z3903,Z460,Z460⟩,(R u121 Z1251 121),(R u7 Z1962 7),Z2804⟩,⟨⟨(R u70 Z664 70),Z3977,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1408,(R u44 Z2230 44),Z3158⟩,⟨⟨Z856,Z4049,Z856,Z856⟩,Z1528,(R (R Z2429 u107 107) u112 112),Z3386⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3780,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1091 70),Z4137,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1745 u100 100),Z2688⟩,⟨⟨Z512,(R Z3919 u107 107),Z512,Z512⟩,Z1312,(R u71 Z2003 71),(R u120 Z2839 120)⟩,⟨⟨(R u7 Z701 7),(R Z3995 u107 107),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1424,(R Z2297 u61 61),Z3231⟩,⟨⟨Z894,Z4066,Z894,Z894⟩,Z1550,(R u57 Z2505 57),Z3491⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3833,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1129 7),Z4156,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1860,Z2736⟩,⟨⟨(R Z576 u108 108),Z3938,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1369,Z2086,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z739,Z4015,Z739,Z739⟩,(R Z1478 u125 125),Z2335,Z3270⟩,⟨⟨Z939,Z4083,Z939,Z939⟩,Z1576,(R Z2563 u58 58),Z3568⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1847690 ok1847690)
