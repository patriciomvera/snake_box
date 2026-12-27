import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2470529 : Store4 := (node (node (node (node (node (lf 286739) (lf 3691421747) (lf 1531274456545771588) (lf 3416479)) (node (lf 10256632915856673923090) (lf 16711622825) (lf 6510321749) (lf 3490121)) (node (lf 1297089471455674396) (lf 112713432342723) (lf 129757741613220) (lf 3219847)) (node (lf 10920724719606218145800) (lf 7315497029) (lf 62129856897103) (lf 10920724719606218145800))) (node (node (lf 1679517) (lf 103366442524820) (lf 12617996332616565440534) (lf 3244303)) (node (lf 31337759301641) (lf 12685058221) (lf 53332690001951) (lf 3473751)) (node (lf 11476967587) (lf 56630151028807) (lf 130857387475110) (lf 1474612)) (node (lf 8560118009301034107016) (lf 7449747535) (lf 1657386792662171696) (lf 8560118009301034107016))) (node (node (lf 10134659219) (lf 104465954168982) (lf 136904298930391) (lf 3408169)) (node (lf 221203) (lf 17248526497) (lf 141302345490641) (lf 3424613)) (node (lf 125906229436579) (lf 963883583378350274) (lf 128108474212521) (lf 126458870415456)) (node (lf 15906250925) (lf 1712209) (lf 679987) (lf 15906250925))) (node (node (lf 99516339626131) (lf 101717107974313) (lf 8265118743802991411352) (lf 3424567)) (node (lf 14832607389) (lf 6644392003) (lf 6778806307) (lf 3457393)) (node (lf 96218610196643) (lf 8560262138234951729288) (lf 1941613) (lf 96218610196643)) (node (lf 11745452199) (lf 1008921229322191048) (lf 25502253148) (lf 11745452199)))) (node (node (node (lf 1335443) (lf 3691405331) (lf 121510599237781) (lf 3547567)) (node (lf 100615985504407) (lf 4094058523) (lf 6241820749) (lf 3342667)) (node (lf 15100813471) (lf 125907840311491) (lf 1612349146651181126) (lf 3441021)) (node (lf 92919941079177) (lf 14832738507) (lf 16175194343) (lf 92919941079177))) (node (node (lf 1433759) (lf 1499191) (lf 119311441649815) (lf 3227925)) (node (lf 88520954929301) (lf 4228309023) (lf 123710025162911) (lf 3391835)) (node (lf 29139809902627) (lf 12027664488512367419458) (lf 128108608659625) (lf 1638472)) (node (lf 11745468587) (lf 7449731143) (lf 132507192074417) (lf 11745468587))) (node (node (lf 46730922074131) (lf 1515577) (lf 136903762043033) (lf 3522857)) (node (lf 6241361947) (lf 855787295642878112) (lf 123709890896033) (lf 3408231)) (node (lf 125906229502117) (lf 1477224663142154308) (lf 136904835670185) (lf 126459138850916)) (node (lf 8707709976289488486564) (lf 62128917192777) (lf 25233924152) (lf 8707709976289488486564))) (node (node (lf 117108525703317) (lf 12416639129) (lf 6241804315) (lf 3391803)) (node (lf 4228112407) (lf 111063963566275) (lf 59930162520133) (lf 3424627)) (node (lf 127005338443943) (lf 5167996995) (lf 7315693645) (lf 127005338443943)) (node (lf 1450033) (lf 1080987069898653896) (lf 141303956250849) (lf 1450033)))) (node (node (node (lf 40134926082057) (lf 33538661834773) (lf 120960776315028) (lf 3178765)) (node (lf 118208171532435) (lf 1548349) (lf 123160135106764) (lf 3391829)) (node (lf 1008894837821505688) (lf 125908377215173) (lf 131407277777095) (lf 3383707)) (node (lf 101716705222821) (lf 15906513101) (lf 132507192058031) (lf 101716705222821))) (node (node (lf 1543675923) (lf 11437260579666835947558) (lf 118761685827734) (lf 3490073)) (node (lf 7969822190145161576596) (lf 12819341489) (lf 123160269275294) (lf 3375457)) (node (lf 55528357437477) (lf 127007083520195) (lf 136904835915977) (lf 131955623329876)) (node (lf 3020251173) (lf 14966989007) (lf 9445818464107210014928) (lf 3020251173))) (node (node (lf 46732801155093) (lf 31339772715033) (lf 136903762026697) (lf 3309873)) (node (lf 6241361941) (lf 1153025970560958624) (lf 9445746397716005191888) (lf 3539303)) (node (lf 1368103) (lf 114912455614661) (lf 9150634525732254580904) (lf 1884262)) (node (lf 7449485359) (lf 132505178595533) (lf 141303956185305) (lf 7449485359))) (node (node (lf 954848893111279762) (lf 136901614297241) (lf 1558296054108602394) (lf 3227973)) (node (lf 14966595743) (lf 55531042021443) (lf 1603336999258325028) (lf 3375481)) (node (lf 819750800968704162) (lf 13758980291) (lf 16175177933) (lf 819750800968704162)) (node (lf 1369155862660497452) (lf 5704933395) (lf 141303889133792) (lf 1369155862660497452)))) (node (node (node (lf 13423018121) (lf 11363464594523139899412) (lf 1761367) (lf 3293453)) (node (lf 963857191877664914) (lf 499757) (lf 1826911) (lf 3539285)) (node (lf 6644080675) (lf 1026937276964839618) (lf 130857454854310) (lf 1245208)) (node (lf 8560118009301034123428) (lf 8707854109071898132676) (lf 1974385) (lf 8560118009301034123428))) (node (node (lf 1812127763) (lf 11437260579116744491030) (lf 119311441764553) (lf 3178789)) (node (lf 1269787) (lf 12685090977) (lf 1585320401457348640) (lf 3490145)) (node (lf 10773348923201055662114) (lf 118211393151171) (lf 132506789388489) (lf 131955757547606)) (node (lf 7315234853) (lf 14966972615) (lf 9445818464106941382832) (lf 7315234853))) (node (node (lf 10182981059645553156114) (lf 66524279119913) (lf 123709622395033) (lf 3506485)) (node (lf 12684894365) (lf 5570601027) (lf 9445746397715736690848) (lf 3309935)) (node (lf 56628540153895) (lf 128107668906181) (lf 16040960203) (lf 56628540153895)) (node (lf 7449600047) (lf 123709085556937) (lf 140754200232120) (lf 7449600047))) (node (node (lf 47830836387863) (lf 101716973658265) (lf 6510321693) (lf 3375433)) (node (lf 14966841503) (lf 55531042086981) (lf 128108474179749) (lf 3473785)) (node (lf 31338833158153) (lf 5167996997) (lf 132507057823949) (lf 31338833158153)) (node (lf 132503030833321) (lf 680003) (lf 3219847) (lf 132503030833321))))) (node (node (node (node (lf 548883) (lf 434227) (lf 1531274456545771540) (lf 3449251)) (node (lf 87421443301523) (lf 16711622809) (lf 53332555767837) (lf 3539273)) (node (lf 123705863954589) (lf 117111478853827) (lf 1062977070777794724) (lf 3375485)) (node (lf 10920724719606218129416) (lf 7315628109) (lf 62129856897071) (lf 10920724719606218129416))) (node (node (lf 1679533) (lf 101167217803412) (lf 1540282755446358038) (lf 3260687)) (node (lf 10330428896601853558792) (lf 12685058205) (lf 6376054863) (lf 3490135)) (node (lf 11476983971) (lf 56630687899719) (lf 132506789404901) (lf 123157516910646)) (node (lf 1400875) (lf 5302214727) (lf 1657386792527724592) (lf 1400875))) (node (node (lf 84672462880915) (lf 101167352037526) (lf 123709622509721) (lf 3424553)) (node (lf 10604478619) (lf 12416589985) (lf 123710025113761) (lf 3457381)) (node (lf 99517413531813) (lf 1035941177416278210) (lf 136905372803273) (lf 131956428636256)) (node (lf 12684992677) (lf 62128917192783) (lf 203416228479026) (lf 12684992677))) (node (node (lf 117108525670547) (lf 101717107974297) (lf 9150593986187843240088) (lf 3506487)) (node (lf 2214846487) (lf 13356277955) (lf 6913024067) (lf 3482023)) (node (lf 100616656707747) (lf 8560262142083443769480) (lf 7584194661) (lf 100616656707747)) (node (lf 12819226791) (lf 1080978823360118984) (lf 25502253116) (lf 12819226791)))) (node (node (node (lf 1597587) (lf 417827) (lf 119311307415701) (lf 3383707)) (node (lf 118208171548823) (lf 1414164371881738282) (lf 6241820701) (lf 3211601)) (node (lf 10805813401) (lf 125908377182403) (lf 1612349146651181094) (lf 3473789)) (node (lf 128104447402149) (lf 15906480331) (lf 16175194319) (lf 128104447402149))) (node (node (lf 1695903) (lf 31339772698647) (lf 122609976533143) (lf 3277077)) (node (lf 119307280507029) (lf 12819292335) (lf 123160269340878) (lf 3440987)) (node (lf 55528088969251) (lf 12027736546106405347394) (lf 136905372803303) (lf 117661971955796)) (node (lf 11611234467) (lf 7449862223) (lf 141303419347153) (lf 11611234467))) (node (node (lf 46732801122323) (lf 31339772813353) (lf 123709622493385) (lf 3309867)) (node (lf 2214830101) (lf 1153025970829459632) (lf 141302345474209) (lf 3424615)) (node (lf 810742502202319010) (lf 1477220814650114056) (lf 9150666052579048063176) (lf 136354743648356)) (node (lf 1433647) (lf 12396716473473078771788) (lf 25233924152) (lf 1433647))) (node (node (lf 117110136316053) (lf 16711622839) (lf 1558297154291384394) (lf 3350935)) (node (lf 6375858207) (lf 1613893) (lf 59930162520101) (lf 3473779)) (node (lf 127005875314855) (lf 1486230763086635074) (lf 7315693613) (lf 127005875314855)) (node (lf 62125695688745) (lf 5839167571) (lf 17249018097) (lf 62125695688745)))) (node (node (node (lf 145140366901257) (lf 11363464596172608782372) (lf 118761551593620) (lf 3195149)) (node (lf 118209782145171) (lf 4094074925) (lf 123160135106716) (lf 3424597)) (node (lf 1335331) (lf 125908377247941) (lf 131407277777063) (lf 100065759117336)) (node (lf 128104984289445) (lf 14832738501) (lf 16040911055) (lf 128104984289445))) (node (node (lf 1812111379) (lf 11437260579666835947542) (lf 999917878962077846) (lf 3522841)) (node (lf 7969822186296669536392) (lf 12819341473) (lf 122609909481630) (lf 3408225)) (node (lf 55528894308389) (lf 118211393167559) (lf 136904835915945) (lf 136353669906516)) (node (lf 7315234859) (lf 16040730831) (lf 9445818464107210014896) (lf 7315234859))) (node (node (lf 46732801187861) (lf 66524279136297) (lf 119311307448473) (lf 3391797)) (node (lf 6241624093) (lf 1153024871049330848) (lf 8302034753247350751392) (lf 3309933)) (node (lf 30239321546787) (lf 128106595147973) (lf 9150666052579047833768) (lf 136355548954736)) (node (lf 4228243499) (lf 123709085573321) (lf 136904835801273) (lf 4228243499))) (node (node (lf 1237015) (lf 12416622761) (lf 1810525) (lf 3342661)) (node (lf 12819095707) (lf 46734412161093) (lf 1603340847750348836) (lf 3408249)) (node (lf 1035923583082487970) (lf 13893198019) (lf 16175177901) (lf 1035923583082487970)) (node (lf 11879702697) (lf 712787) (lf 3162371) (lf 11879702697)))) (node (node (node (lf 13423149193) (lf 101716973625493) (lf 47834326425623) (lf 3326221)) (node (lf 963870386419851410) (lf 499741) (lf 6510338135) (lf 3359063)) (node (lf 3422871587) (lf 1630279) (lf 1071984270166769830) (lf 98967321215016)) (node (lf 8560081976655523119240) (lf 5436465227) (lf 62129856946257) (lf 8560081976655523119240))) (node (node (lf 3422740499) (lf 101717107859607) (lf 136903762043093) (lf 3227941)) (node (lf 2080612379) (lf 17248526521) (lf 1585320401323032608) (lf 3514795)) (node (lf 99517145063587) (lf 127007486173379) (lf 132506789388457) (lf 136353804124246)) (node (lf 7315365933) (lf 16040714439) (lf 9445818463007429755056) (lf 7315365933))) (node (node (lf 86321931657363) (lf 66524279119897) (lf 136904298930329) (lf 3522869)) (node (lf 14832378013) (lf 6644342851) (lf 9445746396616225063072) (lf 3342703)) (node (lf 56628003266595) (lf 8560262142083443769540) (lf 1941675) (lf 56628003266595)) (node (lf 11879702699) (lf 132505178579145) (lf 136904768684216) (lf 11879702699))) (node (node (lf 47832447000599) (lf 136901614280873) (lf 761941) (lf 3408201)) (node (lf 1318945) (lf 11953868503918762827842) (lf 129757943210180) (lf 3506553)) (node (lf 10920724719606218145828) (lf 5436448837) (lf 132507057823917) (lf 10920724719606218145828)) (node (lf 16174686381) (lf 679955) (lf 3227907) (lf 16174686381))))) (node (node (node (node (lf 548899) (lf 3557187603) (lf 1531270608053633044) (lf 3482023)) (node (lf 100615582834835) (lf 136901614182553) (lf 6510321741) (lf 3162443)) (node (lf 10805829785) (lf 125907571876035) (lf 1892455) (lf 3391869)) (node (lf 97318121824421) (lf 14027432139) (lf 1648379043718479918) (lf 97318121824421))) (node (node (lf 13691617436) (lf 103366241058964) (lf 1540278906820018198) (lf 3326223)) (node (lf 10330428900450345598984) (lf 1564735) (lf 6376054815) (lf 3539287)) (node (lf 93469629776035) (lf 56630687883331) (lf 136904835916005) (lf 1490998)) (node (lf 1342097980676988962) (lf 6375989323) (lf 141303419363565) (lf 1342097980676988962))) (node (node (lf 1220629) (lf 855785096552431766) (lf 136903762043081) (lf 3457321)) (node (lf 1946378261) (lf 17248493745) (lf 141302345490593) (lf 3539301)) (node (lf 125905692598437) (lf 1035945575865442498) (lf 136905372803241) (lf 136354475212896)) (node (lf 15906218149) (lf 53331750395977) (lf 2039929) (lf 15906218149))) (node (node (lf 117110136283283) (lf 136901614297269) (lf 9150562459341049888920) (lf 3522871)) (node (lf 4228128799) (lf 13624713411) (lf 6913024035) (lf 3359091)) (node (lf 127004935774371) (lf 8560262142083443753096) (lf 7584194637) (lf 127004935774371)) (node (lf 16040452263) (lf 1080987069898670284) (lf 25502122044) (lf 16040452263)))) (node (node (node (lf 1597603) (lf 417811) (lf 121510330671253) (lf 3178761)) (node (lf 118209782161559) (lf 1414164371881738266) (lf 123709890928845) (lf 3342673)) (node (lf 15100813469) (lf 117111747322053) (lf 1612345298024710182) (lf 3506557)) (node (lf 128104984289447) (lf 14027432133) (lf 16175194287) (lf 128104984289447))) (node (node (lf 1695919) (lf 30239992635415) (lf 122060287959238) (lf 3277079)) (node (lf 119307817394327) (lf 12819292319) (lf 1008928926440472734) (lf 3490139)) (node (lf 55528894275619) (lf 113812943986883) (lf 132506789404873) (lf 123159530176596)) (node (lf 11745452195) (lf 14027448523) (lf 132507057660081) (lf 11745452195))) (node (node (lf 29139004497941) (lf 31339772813337) (lf 136904298930389) (lf 3178801)) (node (lf 4093911069) (lf 1153025970829459616) (lf 141302345441489) (lf 3457383)) (node (lf 1026915284316102818) (lf 1477224663142154248) (lf 9150666052579048063144) (lf 1867876)) (node (lf 3288719399) (lf 114912858317001) (lf 25233924152) (lf 3288719399))) (node (node (lf 117110136348821) (lf 101717107875993) (lf 1558297154291384346) (lf 3547567)) (node (lf 10805829783) (lf 46734143692867) (lf 1603340847750594628) (lf 3506547)) (node (lf 127005875298467) (lf 113813212455107) (lf 13429734148748914294828) (lf 127005875298467)) (node (lf 62125695672361) (lf 696403) (lf 17249018081) (lf 62125695672361)))) (node (node (node (lf 110512261243017) (lf 11363464596172608782356) (lf 120960574849172) (lf 3244301)) (node (lf 118209782210711) (lf 4094074909) (lf 123160135041180) (lf 3473749)) (node (lf 2885984291) (lf 954875284611965122) (lf 131407143297191) (lf 116558433779736)) (node (lf 128105521160357) (lf 15906480325) (lf 16040911023) (lf 128105521160357))) (node (node (lf 3422724115) (lf 11437233557518980268054) (lf 122060220711062) (lf 3178785)) (node (lf 7969822190145161576584) (lf 17248542909) (lf 1843297) (lf 3440993)) (node (lf 55528894341157) (lf 127007486189767) (lf 128108608430249) (lf 1736788)) (node (lf 3288703013) (lf 13893198023) (lf 8892402629997261095088) (lf 3288703013))) (node (node (lf 10182836931263069331474) (lf 66524279136281) (lf 136903762026649) (lf 3424565)) (node (lf 14832345243) (lf 4765294659) (lf 9445746397716005191840) (lf 3342701)) (node (lf 56627600613411) (lf 119311039013063) (lf 9150666052578913616040) (lf 1966192)) (node (lf 4228243495) (lf 132505178595529) (lf 140754200363224) (lf 4228243495))) (node (node (lf 30238247673875) (lf 12416622745) (lf 6510321749) (lf 3162439)) (node (lf 12819095703) (lf 55530505183301) (lf 130307766132933) (lf 3424633)) (node (lf 1035927981531652258) (lf 113263389532354) (lf 15906676941) (lf 1035927981531652258)) (node (lf 16174686383) (lf 5839151171) (lf 3187075) (lf 16174686383)))) (node (node (node (lf 147339658756124) (lf 103915996881045) (lf 52232641372183) (lf 3162383)) (node (lf 1253401) (lf 4094074925) (lf 6510338127) (lf 3408215)) (node (lf 6644097059) (lf 56629748359235) (lf 127558852591782) (lf 116559507521576)) (node (lf 8560118005452542083208) (lf 5436465223) (lf 62129722499121) (lf 8560118005452542083208))) (node (node (lf 5570224147) (lf 105015642742935) (lf 119311441764505) (lf 3309861)) (node (lf 237595) (lf 12685025441) (lf 123710025212113) (lf 3375461)) (node (lf 125905424130211) (lf 127008023044291) (lf 136904835899593) (lf 1753174)) (node (lf 11611234469) (lf 16040845519) (lf 811091) (lf 11611234469))) (node (node (lf 99516071190675) (lf 66524279021593) (lf 136903761928345) (lf 3359031)) (node (lf 12684861589) (lf 5570617411) (lf 6913040483) (lf 3408241)) (node (lf 56628540137507) (lf 7969930299079227113608) (lf 16040681643) (lf 56628540137507)) (node (lf 11879702695) (lf 132506252353741) (lf 1153058409375531192) (lf 11879702695))) (node (node (lf 47832446984211) (lf 136901614280857) (lf 761933) (lf 3424585)) (node (lf 53328528777241) (lf 11953940561512800755778) (lf 129757943210148) (lf 3539321)) (node (lf 10920688686960707141640) (lf 7315529805) (lf 1080994217999302828) (lf 10920688686960707141640)) (node (lf 16174686377) (lf 1744981) (lf 3260675) (lf 16174686377))))) (node (node (node (node (lf 141841429446674) (lf 450611) (lf 1531274456545656852) (lf 3514795)) (node (lf 118207768879251) (lf 4228358171) (lf 6510321693) (lf 3260747)) (node (lf 123705863954585) (lf 117111747289283) (lf 61029808365639) (lf 3416479)) (node (lf 101716168335525) (lf 13758980293) (lf 1648378493358686254) (lf 101716168335525))) (node (node (lf 148439304618014) (lf 846777897163456660) (lf 1540282755446259734) (lf 3178773)) (node (lf 10330428900450345582600) (lf 4228309039) (lf 123710025162959) (lf 3359067)) (node (lf 1351717) (lf 56630687948871) (lf 128108608659657) (lf 136352864600136)) (node (lf 96218878664867) (lf 6375989319) (lf 132507192107217) (lf 96218878664867))) (node (node (lf 29138736029715) (lf 104465886920854) (lf 119311441666201) (lf 3506473)) (node (lf 4093878299) (lf 17248428193) (lf 141302345474257) (lf 3359079)) (node (lf 125906229469349) (lf 1646665) (lf 132506789159081) (lf 1835104)) (node (lf 15906349229) (lf 62128917192781) (lf 3080313) (lf 15906349229))) (node (node (lf 99516339658901) (lf 12416639145) (lf 9150593986187843141784) (lf 3359035)) (node (lf 6375612447) (lf 13624729795) (lf 1876069) (lf 3391859)) (node (lf 100617059377319) (lf 1663051) (lf 7584194605) (lf 100617059377319)) (node (lf 16040583343) (lf 1080987069898670280) (lf 208914457788476) (lf 16040583343)))) (node (node (node (lf 13020446866) (lf 1482805) (lf 120960776315076) (lf 3211529)) (node (lf 100615985488019) (lf 1414163271698956314) (lf 123709890928797) (lf 3375445)) (node (lf 15100813465) (lf 125907840344261) (lf 1612349146650951718) (lf 3539325)) (node (lf 128104447402121) (lf 14832771277) (lf 132507192058063) (lf 128104447402121))) (node (node (lf 13825851550) (lf 34638307581975) (lf 122060287959190) (lf 3375385)) (node (lf 6789122479188201341064) (lf 105015575691422) (lf 123160269340830) (lf 3318163)) (node (lf 29140078370853) (lf 118210990497987) (lf 132506789404841) (lf 126458065109076)) (node (lf 95669055742114) (lf 14027448519) (lf 141303419314385) (lf 95669055742114))) (node (node (lf 46731190542357) (lf 66524279136309) (lf 123709622493337) (lf 3211569)) (node (lf 4093878293) (lf 1153025970829394080) (lf 123709622460577) (lf 3506535)) (node (lf 1026919682631049378) (lf 1477224663142137864) (lf 8855486620552901755048) (lf 131956831289446)) (node (lf 4228259887) (lf 123709085573325) (lf 25233924152) (lf 4228259887))) (node (node (lf 810733705035423890) (lf 136901614297257) (lf 1558297154291318810) (lf 3178821)) (node (lf 12819112095) (lf 55530236715075) (lf 1603340847750594596) (lf 3252619)) (node (lf 127005875364007) (lf 13893214411) (lf 16175177957) (lf 127005875364007)) (node (lf 1369121227842879528) (lf 5704933443) (lf 17248952545) (lf 1369121227842879528)))) (node (node (node (lf 11275534473) (lf 11363446580124630417428) (lf 990910679573102740) (lf 3260685)) (node (lf 819742003801809042) (lf 499765) (lf 121510263619740) (lf 3490133)) (node (lf 3422855203) (lf 1026932878649893058) (lf 130857454854342) (lf 123155503644696)) (node (lf 6789194545579406164104) (lf 15906611405) (lf 1080995317645164718) (lf 6789194545579406164104))) (node (node (lf 5570207763) (lf 11437260579666835849238) (lf 123709622509781) (lf 3277089)) (node (lf 7969822190145161560200) (lf 17248542881) (lf 1585320401457348688) (lf 3473761)) (node (lf 10773132750418941878306) (lf 127008023060679) (lf 136905372803301) (lf 125358687682646)) (node (lf 4094009381) (lf 14966972619) (lf 9445818464107209818288) (lf 4094009381))) (node (node (lf 10182981046451145187346) (lf 31339638497305) (lf 136904298930377) (lf 3473717)) (node (lf 10805813397) (lf 5033730115) (lf 9445746397716005126304) (lf 3285391)) (node (lf 56628003282983) (lf 119311039013061) (lf 1958125) (lf 2031736)) (node (lf 7449468967) (lf 132506252353743) (lf 140754200363192) (lf 7449468967))) (node (node (lf 30238650343447) (lf 16711622837) (lf 794717) (lf 3211591)) (node (lf 14966579351) (lf 55531042054213) (lf 130307766132901) (lf 3449251)) (node (lf 1384489) (lf 1679437) (lf 15906676909) (lf 1384489)) (node (lf 11879686313) (lf 5839151123) (lf 3195139) (lf 11879686313)))) (node (node (node (lf 1417373) (lf 103366442524836) (lf 1540282755446358086) (lf 3211535)) (node (lf 18143619768341) (lf 4094074909) (lf 6510338079) (lf 3424599)) (node (lf 11208532131) (lf 47834058006599) (lf 1071984270166769830) (lf 1376296)) (node (lf 8560118009301034123400) (lf 6376005711) (lf 1657386792662171728) (lf 8560118009301034123400))) (node (node (lf 3422773267) (lf 104465954168998) (lf 123709622509769) (lf 3375401)) (node (lf 253979) (lf 17248526513) (lf 141302345490653) (lf 3391845)) (node (lf 99517413499043) (lf 127008023109831) (lf 136904835899561) (lf 125359358771296)) (node (lf 11879686309) (lf 8781650092566125297862) (lf 811059) (lf 11879686309))) (node (node (lf 117108257235091) (lf 12416639157) (lf 9150593986187843240136) (lf 3408183)) (node (lf 14832345237) (lf 6644359235) (lf 6778806339) (lf 3441009)) (node (lf 56628540203047) (lf 8560226109437932765320) (lf 130857723052202) (lf 56628540203047)) (node (lf 12819243183) (lf 132506252353737) (lf 7315628093) (lf 12819243183))) (node (node (lf 47832447049751) (lf 12416524441) (lf 761885) (lf 3457353)) (node (lf 1297054836638056472) (lf 11953940565911115702338) (lf 127558718357668) (lf 3187075)) (node (lf 10920724715757726105608) (lf 6241755205) (lf 1957999) (lf 10920724715757726105608)) (node (lf 1080961229026328744) (lf 51132995624981) (lf 3350935) (lf 1080961229026328744))))))
set_option maxRecDepth 524288 in
private def p2470529 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xd341a782d505fd0a7e243829f0bc907660ec81d704610136026829f04291abe06882148c330074357861891fb0fcc20f48fb899e16ea327c5b3072216e22fbc5f7000d17e60f7801d0bf2193a338c6ef0ce123e62a4845d0bb923de00a80ae91eb11dc2f047058e0e1c142f148f382ba139428548e991d21422478c5450bad23be29f85d691db15242ed48eb86e60ba2474c5bd0849239e2f783df0b7123963ea86dc91c70c3c27d46498af6192233ac6ff0ce923860b5823e848f05b412348bd8e121ad424388bd0bc9237e1ce841e91bb0aec15a823e8f5717243d5850c91b7088c10f80dd00e1236615680890481235e1c883e090ab137442a48d58a8a2202373c6e70b85234e1f6877491a311143f748cf88761042466c133119a225a320c64102fd187637f861c919b195c10948198a12206427648c986362322311c0270102188c36b862c9197080c10946c388021b0c27848c980e61092303c0510c0e1c32463c56305ee178440184008d271bdc34946c18dee1b02462c5eb0fed230e2f587f291830d34384867d8dee19f245fc4390ec922f606684b88ccb19b433248bb89ba158c3b748b984fe0b223cfc323083e1424350c6cd0d411b1e3cf86c6916f158c3af48b590661c22459c5890b691f5e0b285188dc7172414887d68dc31b8c37048b186460f241a448af8b8e209c20048ad8a72201a34bc1470a5213fa32cc6970cb20852117c22f0a1d188631080268ebf1d7c2e348ab8646109235cc6bb0d7122a61f98884914f0a5c2f246b190361ac23ddc7bb0e0922962e485630ebd228e26e886a914301ac05b489f8ebe172244ec7d50d65226e13880b4913301141758412912f04cc3c348218892208244ac4010f161a3a301c88d0c06171a449c3370a6211141b14891888a176a447c1590a1522361e484b68cc31bdc33046cb8dee1b2a37ac7bd08051a4604682690169182e19183c9083e1a6c30586b1096d198e35186bb0cc5180630086908c07180c37a46078c0e1a5c43f488b8d36182c35884b8911309742e6488790361bc2442c07b0845220e1f58400910309ec2eb487f87d6100a3bdc77b09dd1d6e2e1875b0b9921f60b6852090f705b428e48799006179a3aec75d0d8121de132821e90eb0f242d1487386461432438c25f05a521be17a84ec90db0fd42fa486b82b21432434c3ef07e21daa433c65d0e2218ba380c045044517de38085f68c3f187c013486586361092431c07b08491f7602887dc90c314d428b46118c22007242fc25b0b951d7e3af86f490bb0fac42dc05108051dbe17b84ec8beb17d43b748598646107a42bc0510429215617b84ed0d861002342c6ff0d09214e172838706312146133884f82d6067a426c267047d20b619f882c862b0e4c18a484b87260c62424c73d08761cd2423c27f021e02d2422c45909b1210e19a85169083129c268483f8b12145a41ec33708611dee3bd85c68c03180435984b8907704ec41cc161033920de3488601106b1bcc2e348338fd6171a33fc6e30cfd20c6253882f866610ca416c58f0a2d20ae2b084fa90530c4420b48278f621bca412c1510a31208e1888412904309f42ec481f82a2090a40ec4490bb51a7e37b869e90371c4434d48198f161af240bc3230a111f0613987c08c4b09cc0fe82c88bff009c2ff8624902b0a5c146481387e6126c23648118c0619f2407c2e30685203613285da8c9315e4012460982fe1824324480b84d61762321c6f70c8520263db8788900f0c4427d48058eba1952401c75d0d25200626e850c8fff05ac28c46418d7e19023fec3370a2d1fee0f1802e8c07180c35a47f98d2e1794303870c8fef14ac2ea47f584ca17623f9c2770bb1194e38386528d7f1c1c35f47f18df618c635d86308fdf150c2ea47ed861a103a3f5c6030de91fa62a487ae8fcf158c3c347e586da0ba23f1c1fd05a11f8637c86cd0a151f7e18980248fbb0fac202464584ca0902302c6050c891f6e183840e8fb317343ebc5e50de61f5638387048fa7180438285e48fa317b42ea47cf8876176a3e6c16b04851f2e29285da8c7f1974305863e8f9309dc2eb47c784be09023cdc79b02fd18fe31f817e8f8b08c43e1c79f0cb91f060fe82d28cb7182432d47bf850207f40cf47bd8d221eee30086f30b951ee630386968f6f1014361c6c30dc61a523dac2170f671a5c32cc6bb0cb11ec638386908f5f09ec2ed46578ef2195a3d6c147043d1eae3c586f08f5311dc2f247a789ba13c23d2c67f0dc61be23d1c26b0bad1e862c485188ccf182c333479f8c161bc42e64793866e1e4a3cdc79b0c891e7629285d48d03181c340479b8c0a1be42e6479984ee17ac2eb4797866e14723cac3f309460c9c20f4793887210c23c8c26504851e3e2f485d48f1b080c14b82128f171c44363478985ee13c23c3c4dd09dd1e1615080248f0710ec217478189fe13f41ca857b00491dfe27f84fd072a0c523bec3bb03ce00ba3bdc6bf0e0e1bca366c6e30d991de630286c28eef01ec119477585ee10023b9c15904611dc603d80510846100c34d860b0d1d187e30f8613803a17e62fc86128edf17cc003476d8096014c3b5c007003a17cc37f86108ed31bc43b3c7110cb91d9619b842c8ec7001c01385f70e02187a3b0c61f004d1d7e2f0875d8c061c223adc6e50e221bc23acc08d0861) (q (ReplayFast.packedGroup 6 0x196c38782139222229a094c71f078e1d5c3a388190e6a1204453870d0d721c2410182970e3e215c4ad878d024e084c35781290d7717ac3aa46af8d26080c10a804b12b6100435d82eb05b613fc4c0853d12f5084e38f8481114e1c24349895b04260a5c101870d0d721a7c33088570bd61d544cd86af12ba1cf240cc8a30e3e0f1c3ab878d024e206400d83c70eae1e3409382970406085402288190e520ff43a385eb0eaa0f244bc849b109125e63a389110826229c384870d0cfa1ae44bc84bb0e3203ec14180b691471c7c1e387570bd61d541e387570f1a049c40c87290e8e0f24488898c903314f440c43c784b22444451412f878e0e042cf4129825204bc1f783c70c6a12ec07380fe93371c6444686af097212dc39480fb078e111c2fe863701fe0394119872504d202340588045042e04bc20149998622265e21c840e92f30bac18886870e51073e0e7818092e304cc4bc89708cd7117433549958faa197a402c805114d215e12b88569327201410a43f587ea107a4c8c1ed0ace16824c6c8a7113a12da369c6d30ad925f614186e492d70fac20f4923811a112405a46e588ba1b9244dc08d0892226a3b4c56f09f51a1e1e4895488f311e434346af897212dc07180ff078e248a343c0bd08d9199e008834a8c4f05bc290439b8b921da448c429584060a521b4c5270ff90a5614a86ae809b013439043598532178c0d9828a853f15ac09840bf82b21f12026c71f017e1cd44c6871f052e244445387030cce080c026828d017a030405f87350e1a1ae433687090fd619f433086550e8e232c10982150dda04a43a685cb0eae0a7c1ac839b0e4a027c11943598e32015c43486270c561cf42fa85fd07e60da4235404d8e3e02fc39a898d0e3e02fc39a8911114e1c3435c87090fd61a7c33e86550e8e080c10986ed0e9a172c3ab829f12561c64026839b0e4a0a9c15484b706b21d5429b894f11521cf21cdc7a30a7a14dc39482e1911a1d5214fc499123a21a421d894f085a14f429b831b053d02fe48888a70e1a1ae4381866d0e121a4c3a3820312fa0fb4125825904ae1aec39287570e3225ac235846d017a02fc17084b70736100425c84b706f61a1a4b5c96b1239263e1b5801d0d112636125825904ae1c943ab89330e31228e3dd88a6853f228c3aa41a583a60692026c29f100a01324c5c70d0d7212e21e2c4850789262608a81b103491d763ae85e2930f14dc3d1498583f616ea281c3110a05260e188840e9303232c10981290ed525fe1fb8039084525f624088a70e121fac32a869304060a5c2e588cb12b6084c10a86ed0eae049c094804b00a21d3438c88690e7a0fac44186bb05d60b6c27f85f50a7a18444bdc2f30e5125e6025821892ef1b3430b49758752107a4b9c52d0ff925c627084df0bed25be09181ae92db0fac39e496b889224c241ec08d088e20f24b4c33f005d259e2de878892cb07440eb817a92c70b6c354496188020bac280495f85ee13ca494c445125125761f5842292b7080c14a8053042903c607882ce92b300440c0494389fe13ec08f894292a715bc4a949578aee14024aac011069d254e29184fc92a304cc27948698892249a42dc2590427080c109412f825204bc43447b580a21ed442d43ef87de0fc42fa477587da11d43ba43fb87f617ea4a7c43b0ba9226609986bf0ca613c444c8216929b10f44a5c08d085d25261fc86a8878b0f1425b4947824e13f24a2c4ff09f6250e0e2814a928309a4149c08d0481084e149812f042524fe028893d88ea100a49dc2830bb924e61dd8340926f149428b409f813e12e249ac52b0bad24ce22a893184e21762497c073048124b6060876a9257115449349298a621752493c2830bb1249607f89238bfa18da343c0ff06d61a1c31b492185f2100248fc3f3084524763a3891b89361cf248cc2070461245e1d883b906c50d661e383c30c3d0d5e1ab83590b69245603682a30441109e03d8426922709740088182922311dc3a3490f8a5a145a47cc3b9076e0ba246cc3b90689228e38c87470e3e1ca42cbc3c900220d32257c74d0e3e1d444518724895712ac1de84b1005203dc2cb8511086112ae257802b09552246186835c90cb0c0c1ae47118826037c207470781260902375c0090dd51bde14b85630dda20142f146ef8d52143420dc41b04691bb6099878c8dd70194374c2230442070c0a646e788a21b9629885da8daf1144335c53d0bb504c60988786803b19ac00e45fd8dae17f2003c6d7000d1a1e36b86868bf71bbc2fd463b8dde18ea314c6ef0c511aee37b86e48d531c1c37346a78e0e1aa2334c7070cd1186e388861a8cdb1c4435346338cda18ca356c6bb0d591a8e35d86a28b871bb42e146e58dd2170a30dc6e50b85185e37585c2803b186c00e46158c2a00722fec6170039001e2fe80068bf717ec0034819862213fa11bc255046d1eae26e88188dff13743d5469b850a23e232ec26911b118e629e88908a3f14fc2ed423780f6172c37887110cba1a6c11b823302a21704432851e8be7137427184e5000e04e42f986ff0c7124362ba84fc9217005405a4909867e1482483c4d709a2043c2324905877a0ec42dc49038b660ecc2dd4777849a1dda382c7050b95240600a80b68cab1bdc32a47058e0a1bca30ec5710ae60092013c61d004d23a619188e891ff) (ReplayFast.packedGroup 6 0x1df428c4a9189322232472c8e50b3d2a3e02080968c8319043d34a8d891a123c0124a8b8622260c27d84ff0e220e5c0e2802492f70a042f5897a876b0ed417383748f2f14d43cb4a8980160262543c5230a312a1617b834895070ccc2164a618a8e2982540c10f09b129fe2a385ba812302440074a7d8ac20f042d84a7b850a240253cc3eb118d130e261810d0c3a16da426c167109929de0b2819c94eb11042164a7382de14623d5c3230f5529c61f5885494df126c25b49b993721782536c4dd09d929ae23b847b0e5929a61d6838507c9299e1a28a6586c20d8c1c683188efb03d43be4a63802a0682530c015033d28ee0f2802e8927025421744918922008424947b384061eca509c59114250916133824485f70b5c17d496f83c225ba505c3b5147504860908a0a94bf0d841d783649087210c01746998c661a6252ec2710cd5296e188841494b3081c11a4a578012050446d4a558f62220a529c08d04c6090a517c8db145e00244fb409f8e12027c3864a518a6e1e624eec29713b9293e03582790445275614b85e292a3051c139821e8ebf11dc3af441b88362212368c9d50da1195e125813312a2195c4654a4d80e627f2525c163047d29262e3888713f9291e13c845300d62402522c009023e236a521c2010469290617b84811451161e36d85868c7f18fc11a477784021dda51fc4dd0a1528f608f814c94770b9c1a14a39889e228251bc3eb115d28d624482f3080128ce27482fc9463099c4704975875625d21cfc39f0756167a517c2230082236a516c62900a928a62b18a289457206c20f4a2989da1de438585e0919b092c4664a278d7e1a72512c0b7016a010404d482b85d620ac2f04a2380d610424d6c363135a0d92510c25f0441287e0fe85b2943b151413785d68837170420d49f7848627dc120431581be0c5400580709433088c10f80dd1431286e111821f09fa13fc06e83951433071c01246db8bfe1b6a3d7c5330f5d285e2f085e50aca0a6c30843fb8876103a070c39701c200921fcc3f907f528561ef844b09a1284e2978a1182d21462437c56910dd283e1ef85ef09b50fd616a83f4941b0e1c1ba4a0b837a06ba504c2f7115d281e110822504f605323c3c425074e108a098c7870262281a4b2c15712ca142a503c12b0ed5209e4138404940b014410b497b8a8a1772402c5ed12f51ede402878c8b4f169c26b421785ee1edc10b4a0388ae1752500c323083f0fcc24d841e93ff11ec45742178266085c2df8788903f01cc40f49fd87e6126c21149fb8902220a4fcc4810bc927de0f1817293eb07940b949f38212134a4f8c26104450fc610483f10d5127be23d85e493db0fb423d840293d717a43fb49e9887a104a4f3c47309a92796443885893c703b404d49e18a66176a32cc0510cb22172433c0a310ce08d24efc5eb0a86177210bc133042d27764c985e28cab11cc2f2437f8ad225441bf85e0853b0a7432a49db8b962766443842493af12242f0499b88b6266a4eac66504691ece1f687b293a701fc21149d18ece08d23d9c0510f65273e30d86f08fc31f842e440d381a6033c43f49cd89362232122c167055609124e5c8b50bc513a63ea84e90bc127262c4897289d31ec435484e90801271e22089c58bda1fca348c4df09c217d210bc2f70f12085c2de86909387137c270876a9383145c4dfc51d0b2a05c2305c3eb0c1526f617b81330d85183e307888c93770be4178876a9373186c381477187d61dc24dbc437082115de2bb8575004926d60ac84e3046a01f42fd49b380d60882350c4250d4214324d8c325064e1d8a49fc3ed127d26be2b785b0935b0b8c1a249ab828e13f217dc37905f526a60a389a78aee15d410f822301ba00924d2c29d0ad6178a4d1c265047d03ae30980ea8f670a5c23d82150f66100a075c3a701d61d820eac23303aa08d2102c047040a08524c3c5eb130d2686208841301c21f7a4cfc9150f09267627b84f90731266e08780b690830f5c420498d88620ee4407497b889a202a4bcc3dd09b525c61f6846c92b707ec2db4119823204e24a6c5ed1255248e2f6880a91470e0c369c6190da5225e381866d08d51ee63dc85c290af233c209848d06a70d4c412c2e3062d206626a84db07620f8a348c7b30809183625484a7005d073608784430d21004e30680128307060c0bf81cd03e11d9602884048e1f10fc3b24487890e1aee14d85e485ff0bfc3388614878b1ad445e83c50c211abe14c86558ace178a04fc6930d3e1ae443f809f12b9190e25b860f913a1782026c04d0e4106060e881d703010f1e14c85e282fb13940aa850a82f30b941c383168253149c403404d809a080c38f8297078e1d5c09482570e3217ac3aa81790e9a04cc2b185e30e121c2c36086430caa1b8444b895109de08643a882eb09be138402286af0e6a0bdc17c897100a6012c394860f0bf614c40098615132207b42bf882502f91abe22a841282f31c7c1e38757025217ac3aa824b04ae1c64124866b00361ca435d87350d5e05e235dc74707921c9438c83c70eae1204453898d0e1a1ae425d80fb124624720bcc5eb0eaa092c392824904ae1c6422a85db0a4a1d4433587290e8e0f2414b82031222229c4c68709093219f44a689790e7a0114191821902f20d32094c71f078e1d5c094874d0dee1aea094c1290d5f))) (q (q (ReplayFast.packedGroup 6 0x150454c4b8b840e2ddc4424b81850215242ee48fb850223ec4bd48d78b72235c2d94803900617824efc28308ba277a42ec85d0e312bce579871896cb0e441f2410788b2041c26a4a178d5e285a59cc00917012ad61f68ab491f717bc47d4b0384be2ce254bc66b160513160ac8a9682b713940ad44c3898a130a56ac33315a920c6131883094df11d453749dd84062772506c1f716c9278e10189e282df05bc4b4484d8556213218ac40d06290b961728a0c81c3071c0704a6384fe298a097c12f05f9056e2c1815b0a152e262c08760939f273c2e341a58066069232cc6590e4116ee2dd890307c12ce60a38b39170f0afc0d04b859436051c436c1a1033a07cc0ba43f787ee21b250dc14114352e0e1c984fa8c0f181c4534a7b88ba29ea54dc45b15352c1622d827d0bb92a6e14285dc8c2f0fac26e8616927717b422d893a940b09942eb497784ae281247dc1fd033e068408f8a9b029e0b4c0e288fa8c2f25dc30b4a41948216f44634a7d8386009230bc3eb09ba185c3bc82f7168a2c14276857f14f91ee626e82f70f712e0604989f68f731ee420047138496095c3894b7f92ee205a466c5631199196639a873d0cb21c624abc14912ad2a4e0a48a930a012df601482ad02e6268a5bdcb350dd12de617b872891cb23942f04701824e1c02375c06b04fa1154375493188b624c25bbc6a30b85202617b8221043e0114093880896eb047c00740978016025a3dec7bd10fd2dce03d825104692dc60a4850095bf051c4f8455d8aba0492077c0ef01ea02d2569c27315a51cbe3a787490e5e2b7a5b7c1f705912336103829711991bbe37887670df21b34379825302b2081c3774b6d84b21bb25b5c27f05a12da6043800e96cf078409181748ef713743bd4af3910a1c920b0c9e915e22bcc58640d982c22b8a06bc0d701b20882578c45314450fbe1f78af10be903c607c80f0898707d42c684c296cb09cc0a1819696c7099c5b0ca4b0e0e003a5afc86f0b7a28d21e3c56b078d2d764d2861080e304ec03847c18bde1f0258ac5ef02121f020d5c1ab1629034e24580d30bc90be617c856909d92d6e1ef843f09a12d66197800e96af2b441204a19804628625aac48b091218424d3c14713521402474c085001d13de27b89a68d1b138c284422f864608bc474437b8bfe1a341bd48a381a2228a145c29704060a2a5a9c621136b13944da41cf82ae073a1bdc34b069a0dec1e543d187a216da5a8c4d10582134a5a7c27515e92d361f588aa9697110c54041f1804e19340f84b4992b600925a3c2770dd12d1626e88168b5f16bc2694b4380f6290a42cc3eb10b12d061d883bd0b6d241e2f78906967f05bc11f47418e7a1d4438f87290e421c9438c81590022092c03d88668caf158c32b472f8e821cba59ec089005d2cee2278a2286870ee41a147a58f4a25524b6c96d0e692ce6130821e834b0a3c0d2828c910f171c443895c826f18ec09b4b37904e03444574b358082003a3a0c4810e812cce127825b0e252cc60b08124965f050c10f4b2d8212283a4f1c297051d16462c881f516251bae05b86eb13c602ca595c27704412ca629b8543062d02fe12980be964300ac5904b278f0a2c02592c7bd11052c8e131822281e703d407980438086003a569c7850441079e0f38ad2964300b41574b1f8eae2c6c2e44b1d8f0a089258dc725049e1c8258cc25f0dd1202e2f5880a962f10bc216802f01260ce4007434185c60d0258ac13f03912c4e2f785b690e71cf43a888730e51205610188148caf0a5c32b4827904e171a584cb090e792c463c28b0f84be087a586c27513652c2e13d8aaa96131d1c39487350ea212043054b078e7a1d1c4fd873480e3087c112827900e12c1619183eb06921a042e14b03816e147c00d4a818bde2a02363c6c7147d2c060a38273044d25e62f7897895ff0e341c984da95fb0aac1684afb83fa14bc0cf441b8d3a197c20d4af986020d7c57bc38505d12bd60128785156d29de09d8a7695e70e4c3c2484587be2112574c44b15d12bc6106861a95cb0bac5724aef887a288a576c143044d27a603589e8925b14a428c40bd817a24b2575c1e302e1214e429835e95d3149c5454ae788722a0a037c4130e2201ba572c473081d2b8e0f9819695c30cf40074adf8ac6178256ec33d0a412b6e0b582670a5e2b663be8a3095af02545664ad5917e10e41d8886495a7077c2db4ad1855a0aac0174acf8a422b362ca8acb8b2600ba564c58f0b2200ba31dc63b0c292b1e13088e0958b0db41df838d05d12b0e0128313081d236e46d8071003e05323f8c25d0022173c3f880a28f370974008879a908714640b78842958306fc0ff4abf875e0d0255ec44f151a104255dc141044528660a48a190a012ae60ee81fe93b30fac4ec85c6956f019c110483188b2294c04682930cba20c43fd4ab588f611c23c2c2a30f092ace2f588d0956310ec2164aaf8a92114413785da955b04f427f4aab8276087a49cc51912721472554c1410a012a9e0d6802e8b5f16bc26a4aa58a4e210a551c2eb082d2a8623a8744897f12fc2484a9f844604ec0074a9d81b226ca54dc1c3029d2a660a389ab09fe0e5450c4a978f161d9c43585bf04692a5626a84d9071e0f8a4cfc99f13652a4e0e381c5044d169e298835f06b6117400b45a58b4a169a3bec2430a3a) (ReplayFast.packedGroup 6 0xc040ba8a0d0049020e0388161010a0bac2a4802904fe2404022873880e302142a4827f00e2022439b86b1008a019c054808307a608f43a1c2eb0e731cd43ab83ed104d0f4e1e983d9005e0aac055423d802a00a404287370a9201cc11e835c81071cdc042854900e6020a358c737010a15242a38541005201cc13f86b112011cde014873680e300a4038873780d6104c578839315a501c604285490a8e1504014807304fe00540388a250d6303ec0878625863218943958a490e65189618c86250e762a8424d888b13f918962e386f30de21f5440d87370e720d162b188f481071cd43ab873d123a221a038c0850a9200a4039827f002a020c082890100ce01c411ec31b0e6a1d5c4ec873c80e303d405580450a92151c2a0807300e22cd4180835d07820f641a2407181ea02ac07b85490a82151c006823d00e10d1618c83450b8e1bcc37887b110360d5c4fe872a86af0fb45358402868b1ccc39d89fd0d6229ba038c07300e20a444fc43198e8a1d0c39f8a6b116d08f61ec835d1096134a042c0ad005209fc00a80850056022c0448105170a291c11e800d14cd08f6042802904fe04144808015015a022443680f5043a18940938b850fd22bb2042c0ad005209fc00a823d14f628dc3f48319005e0ccc1968bc7001202144368175024e067c0fe8aec863300a453d80ad04fe00540f98a63033e04ec0b38345010e2d6211ec0ad005209fc00a806b00ba019c0548319166a08f41b0832d065e00bc04d81f317410c66006813b143620e40178bc70666299211ecb3506021e1401281f7047902b6014827f002a14d45e580ad005e0cd453d836300ba0ecc3ff87fd013502b629a827f002a29dc014808301ea041400789010662019c1b18361071a02ae3c28b6f004900a613f8015107614d453b80ab005600a45e487848157005413f883b0a6a2f2c05580ad088e114c22c845d005e0cd41ab878506322e9411343198f0a14d45e5802f066a2b7c428809b00160c64169835f07aa17c21abc83b0a6a00541ab8b26979705a40f9819e9793020c54e800e805302ac41d853504fe005453b80ad044e00a4017808301ea003c1648331174b061428e4b27866a0f341af4357815620ec56f853504fe005453b80ad088e114c22c845d06020e540078af9010a088429a8291164e067c0b482af05a217c45648356964f01cc0fe89f895bf2c9c187869693f329ac4fc87090d3e1cdc39c88b70e7627f43a247398e8627f439c47378e7e27f439b49f994d6179241dc27f0156114c22c845d1076089c14889f8946f2b7c2a08b8493f31cd43a387570b8e1bcc3ea89f89077117441d8127028e2bb241dc0ad04fe00540fe854714c2298c08f823d0f0a051c093844708a602ac22c845d002a2bb42a383db107628da576c7570b8e1bcc35f8755174a1d4251bc35f05d61cf439a875714d628da11ec029033e0b2411e8174805300b401481f3033e1fec1644a7b84fe0054480836306c2042c1c688818f0a2bb4012483b84fe0054440808706660cbc045800f107600ba440c27f002a22040cf8a63023e0d1432e808502ce00bc1968bc6868b05d401680290689220618d807311020b1c53d8bc8910301cc4408bc98eae1cf44ec8735161a0af45234bc7801e026c5e2c13b02c606721a2c3450016026a3aec7550ac61d743f34af98106041447b4a9d86622be2470c8e102d61df24e1c52709f5182e13b8914842f01b413e8455153a02da029c4b50e7a2474305404b82661b0c10b804b00a6270a5cac5491729039640d851d0636218a071c0e501c608ca5bcc73516f21d32104c2090be92dae29489aa91bf07ac013439f873e237c2cf49d78aca275a5aac10516d51e1e35184248d1b148c28b42398d5e2d5450b4171840e23cc34683f70f0e17d40af82a700fa08e2091c12302e12f0e5318a69823e05d2496c16b12591e1e01385f500fa1e1a4e9c2f30c3d13a610384e8894312844e9485394d2214a3f0c19b0342054412487e0955b15045564ba78a4e2e9a485c27f12152f0619882e8977f005c1af42bb85760b0451241db83b604825dec151100107e60fc814303412eee0fc81a1038a16d2112c785044909e613c8a98830f07dc1648187039122e608288b8884f1b043f3405f80be104a20dc7090faa1a7c20d842697731b4419185bd10c51b46191815904a201ec368886a942316545084ad982d609bc56c48db91b61ba2372c27d0dc92ede2f587a2902320444464bb592da25da1dec3b9077a145a3bbc73d0e421c943bb871890bb1cd442e873c976714542da4bb1866a169a4bbc7350e521c8438f871912ee1d325d7c51d1476145a1ddc5190776147254dc5e90a8a2a6a5d6c7510e5222ee3aa88bb0e9923ee2f4854511f62a6c00c4bab838a053a4a2c00d12892ea65d384fb071600925d3c4ff038a13ea112c14904492e963f3874c91e30a042f588f0974705d40cf4b99811a09c45cc82929743059c0cf47d385221f4a5cfc095005d0bf600e867305f92e7632484fa87cb0d8c1b0838d07c92e6e142881c91db09bc4764b998ff6090a4c9c9930bc919ae141866a91c715e44714b97803e05243c04b9584f62a624a3c561128d1a36192868c8b2f0c8c2cb4b93890603f425c4b9186360d6a5c7c2d303be0b324fdc57f0c3a2c4a415c4810f621f5441589fa971b)) (q (ReplayFast.packedGroup 6 0x15bc30e83c107ae0f7c3a68729142600bc081869b02a2145c18d839b0e1219f43f58a850b922c7c39a824912290e6e2f182910e4a07f458a82cf16360a941cd46b192de1e8234dc52f0f410d5e2a28455143a00641ab819e8c8317ac43487250ea210642f587190d361cd4424894f079a25ec3f985d90a6e1ca438f8721001609243a6801102b20bac09986408d371c9410387510e8e17ac1f684750d361c844688a510e521ee43a6469b849a1eca20fc52b083d19ce23d87348cc711ec399464f866a243a149c2630525189651189e90726267a300c27f0fc515062a088068b570f2423b88e48a1717b42ee437b872a103a117c2650441073e48b83e481d300441bd407d84a61bc43b3815912320a9c154820710361e545a986ee80271bc43b3815904a61be4366850b0b7e08d411880e909c6143c0be881b0c0a08bc03d807d136217d400981ce8adb1ec44b045158afe157a26fc47507da1ed2256c1fd0a8e239a219c86304022dda20fc2830bad10762a287be87a70564125820100f62ee43318a42879b114404443b187b222421d2c5270a350e462098393119d0d5e53481a086ab10fc19b84328687120439a4321885603dc5d74319877a2ebc07b843085cf013c20142c7937e24da108c04500d6100c39a408784de147a01ac5ed08ae2e02001c7d50f620fb44f785e1080206ec06783810c2217f400e862b0ce61b54163800300aa084404386a88007000c01a8a32858f1ec41f6840107020bdc2b642c1800600cc55a8971057b0e941b540d981b2165a15dc455042e27a4511839309290ade52a869c80831ba402088da84f3003449c423d8a561e620fcc06f101e00ac54741f782b20c842c0850e83e711cc1fd41c3965e0092037c43b131a1e0a005c41300de01040058783068610c202fc45500bd061e0c388330ead06f61f68734830f1a4c39a834716f2061c3a383ed090210020c3c1bd068e2de439a874d041e1b040c3875111f614ac38f893b0266259c4bb41bd868e2de439a874d0d261b043aa8b5f0ac613b427985bd09c2137c09a876d0809061e39a86930d8213743c4813307da1c7c54d87650e3105d644d82b70525036633c881b140102b60a48024815705ac3cb40a9863a0c843b140898bd61fba043c6910ad902162998ad881071c042024071833e06740fb814e80b70cc4182835e802b005413f8bcb03fa2bec531802f020a016c0e281bd0386061c077883f0a2a0d545dd405b802a00a40fe827f15f6298c0b28071020a00940a7805b16ea0cc4182835f01062d5416980f501ba02ba041c5ab1385016e13f805b15f101c6010802307b6053c187864917660d7a014c27f002a00a404380850a6a2f2c53b8089004a01c40fe8afb14c602a40178105015e0174041833116e902a61ed8b270b1e0e542da407180e2114c0438089004a00a4042801504fe14d45e584590152017457c802f15be23dc19a8b2710a60e54055819f12de157c00a80850a6a09fc5e580a900ba2be456540ab857a0882054c08504fe005429a8a77001e021c0448025002a021429a8a9c8113021429a80a8810b01c422e844708a61164014827f002a02240228a3711ee03ec05680ab03fa021453040ab802a09fc0448045146e01c422e84590052114c22388f701f602aa056c54701570c6405585c70df61ae4535891d097102ae18c87530e661d2c39d85631542126c4c588f4810b0884044804501560614093802904fe23dc0438881002a28dc038845308ba116414882b305821f1c04281e50c9e1d5c2e386f30faa1cbc3ae874c815700a413f88f7044e0af4531408980e2114c22e844708b21cd43ab873d0e8e0fac2e386f30f6224f2043c02904fe019c08588f6810b09fc00a8bc3033d020e13f801503f2009400a83db06be0c040074071805209fc00a80b3108e0214485804500d6017407d810500e2021c04180ab015a022404380291216041400a827f0a6a2f2c0174089811226b41b083e5071a07e401240ad8052005413f80b300ba01c44858105010e020c05580fb00d6011442380ad0113152404440ad8052242c00a827f016601740428071010e041404180ab001e0cc4173802f048a07cc4d6886d033e050c51d81e1004a0e442af40ab96b210ca043c071005220bc0438085002a14d419a8363079a0094054c14303ee298a043c02d0052242c082827f002a021c2a488ed0d360aec1638b0b1745021e014890b01f6005413f80b300ba01ac0228847011202a413c8086815309fc00a81fd07aa067c5318363023e0cb400740898a82151c043c625063202242e386f30de2021c3d8881b06ae1cac20e841e81131ccc39d8aa106ae126c30040718052005413f80b300d60114038891707720ec42a4874306b9021e37d86b914d612e2038c0291216041400a827f0166017442384ad01062d6400a8029121604144238070810704ec06c802e80e310c42564029810601c4045808700520214046827f002a0abc0f981e3032e283409d8025001e0c041b8832f05d1021613f806702162402041c0710116021c014827f002a020c042832f06ba2bdc014827f011224040858880811309fc03380a901550216007813b01b200bc199835d079a1e1410f408380e2022c0468087015a09fc00a80830152042c042802f11020c04007813b01b102160168a9f001a) (ReplayFast.packedGroup 6 0x15bc2bb85610dd613d438883fd0c721d52375c3fd0e42018c394856f0eaa158413585db0c7311341dd884880c7158429e863908a2018a31cc73508f62974135863910062172043c18f010e01342ebc53d0bda280a043c087031e15dc2ba856f0ac2175c33a87510e421c7c392873508f6080412585e1132a1dca2ebc18f0099021e04385d7031e158431140878dd6006c152818f0aee042c1418087059a03744cd804c8dd7063c375845700991bae0c7853d010e17522ebc5d7031e15dc2ba856f009a19d62f6848f089a043440c46358b7a223a2ebc53d0a3904960a08124831f15dc305818e85a72474584418f8aea158413b84f70bae1e142f6818f0441077e16981df0599188e39a87190e3e1c8412b805113b9174e50d806104410fd60318720873b043c22c84d2865725ac44184b9096e0fd407f839d0c6a19d419541df83be2b02262c2530df21bc400986cd0ece206c262886b00fe16f42df89b512ea0aee0ec8620845b040c5b541d78b7e0c8c1f6869d0d9221643ca8425102e1434252803b045a075c31142178bda21a202fc06b04fa006c10b805f01361bac18989b314fa088a04dc2bb1041017e2e9827d08aa2284076805f13d2026a383c06b1645132e22a85da858f080426e824b11310316236846b018a0b5c3b542bb84fa112451182bb09962282006c00d067a0b1a123c2710892252c3ac875d0e0e091a3aec4490eb20cfc4a580f91731091e570842b048d16ee2a2828112f617ac0fe845106ae00b446b42798876029a038c27900e1053e5d5814f004616ea3a9c7550e52231c3a641eb83d6274c4aa44df8e8e1cd438c84df0e491d16015810909522a5226fc20109bd1d0e1f9873c8e83080c390408f811e003a39dc10f0bde0b4a39cc53911c50afe2da82bf0b611cde011801f092d0f960fa8afc8767043c22c84da82371394354811b0a1905d6410827d02e9073e0e7842c86d3111429e8893066e0da41d983e480c3018400744918bda1f220ffc2cd05a6077c0ff43e789220e641f3802d07661cce090855e8e5f1e1c2e1472b802a1d42240c44d0f1d0eee3a3891111ea22744e6406380c6175410780878bda0132031c3fd010e1c941dd84fb09fa0c4c1858127028a04f4012800f00c6104423987b709021caa1ddc51d0e5215842b7875513aa1c3435c83ba8e57093438c451d88a22a2a1ddc2810a3e113421d874712220b9648e888c814f0a042ed4059814a029c018805883b716c42d983d705ca076c2af43418776147449c8341128916362c5858d005d18be0a881590e4a09c4046824281cb1c7c20c87290bae1f243d1893b04921c8439282030e320044028807b0e82028c433862f02a20392393c8970bc11c062c989088ba7115413e806b0165120639a84550506176a029c48100a510a6031800e822311242e9843b14ae14942e88b39145e2df44fb800f029213e421482e901ae1c044d18ab905a1035e06b81108e030dcc56846ef88ee225c47a46e989c62522331c311155915f625489f286430cf421684a708620c84216455b951a2b0a233c577077b13f427d81490fbd0e56036848f08210e2e2ca862684ab149c0e2c3bd175d06362948a9881df03bc29987c90bda040c0c6857500462c2c2b08a07031f011439a8a6b07da200c201418d81de09cc10f89a9038a15f2077c0ef0206158415185770a661f2415a8ac7052209cc2ed85ed14d6063420c844500321ba4093874d0e52212417b83ed08021a543bc895e831b24744b685e30e121a7c579873c81df040c2b08029071615dc0778291031a14cc5cd893b0bc61c24349839a831b03bc081838b0aee15841488029031a272c1f6855a831b272c399418b93da11ec43c40ef84e6119c02e80ef1556003a077c0ef020600a41c585770ac20cf40c585330729062e1ca893b0c1d03be13980ef0b26062c10f40ef820600a41c5857704e6155c28b85210a6605a40c6818f04aa00bc077810505a617c4221839592da0e520c5c517031614822adc7530e96198c463872688cf09cc11043958eae1cd45bc89fe8717008400f82a300ce2c042be425582d2063445c802e8327064c16942378e320954392410383860e541cb82370206059409d855b024908de0328414820708dc14881c3072a0e2c0078bc1020601ac10e80190dd2158423346e984e614cc5c387c88d632b44563446793961d5a11bc1c3072a0e5c1c582730442087c4d980650276003c5e082e9046e103c18d833b15c214cc0c984670dd200bc08482c9055a1ac2374c84d0d631d5c2e386f110361c64392873d07e6218a11bc273043e04ec11080651366070c1ca8397071615845e082e9081e006419d8ae1179600bc3588237089a183e48e87550e521d1c488860e846f070c1ca827313660e2c5e08397081e0884032821f02760ba4570801917960cec0178467021208da36ac635020108de47085570eae14640c282c9054a1c6439282370e791ac611e8b1508cd070e13989150f0a070a081c27304422b4c07083950829005608180150ac21a6e3a3875f0ead0e6e5bc8b06802b14bc0fe838502062b6c39285890eae16d434d81510a2e0c6c1d783e1002a25cc38c873d04aa01ec2e589db0de217044e843858b12008c2b885b5070a0e6a081c5ef02050e6e358855e820707f456d852f0b121d5c2d985b90ac2)))) (q (q (q (ReplayFast.packedGroup 6 0x28c0398a91085d04ce18d871f0e9a1c9421d849b0e4223143a884af058e1b22037c71f039e1ca403787550bd209943df844d0ea204cc3fa805f0e32126c17f4133839e1ca438f806f0eaa09943df87510bd204cc39e83410e3224c410b43418eaa1efc3a8880505fd04ce38f872100de1d5413284810a6e1d3409987bf0ea211342f481cf0bb209241a0800b05d61e9c362865b0dd90d06132806f0eaa17a4495426580de1d542f482650fee0d0439081bd00de1d543a882650bd2073c38f87870e9a2de44bb813309ba1e9c35e89310a3e1c921a0c9c700de1d542f482650fea1cd423d81bd039e1ca438f87510e7a0bfc1918719160a14dc5bc8895095d099639a806f0eaa17a40e787290e3e110422d896d0e320d043a882ff08f6150c3908a0504ca14dc517874d16f2049c26e86c286831c7c0e7872908b61c64008844112da1cf439a806f0eaa14ac11e8721176a014412b834112860bac34c807b176e1c92037c5ed00dd03963a6852507e901be072844d1246073c22b874d01ca11343ce875100de1cf438f82178e4a085c39442ff8e4a1cf417f85bd0b821b4210bc44d1256271438c83d30e4101be22b874d01ca11343ce87510b32073c38f82170bb20924402872502b2271c3a28721001608040378073151e08d44db82970b3e197a072c0e50882176412487350a161c644e387b30e4103964b6873d039e1ca439a850b0e321c7c22b874d01ca1e8c13585250ea20c8c23d85430e42295c5be89f7151201cc59a8425045e1f4c34e454384ae1eca072c96d0e7a073c39487350a161c6422b874d0e3e0bfc3a8852501c90bfe39e872500f60c8c0ac88630d421a942df866505fd142e22d892688af073c394856308ae1cd4285873d08f629e2285c217138e188a22bc44d0e3e2714491894d0e421c4c37b41cf8bda073c39084571389073e501854308ae248c39287550bae1d340e78751119a1c7a0e7c4570a62142c38f85a7041e168c29887250402092c3dc893b039e0a5c39a847b0cb1169e29884910e41168e22b89ea8a3f080430d43af8cd60eba265c27b0a3d0ebe36b8281002e0eba210c26b096e0f042d38bb106362b444978420856f0adc4b543a384e2132a17fc73d16e61c920f6c1ed0ace21d2041c6bf0f62020c278400d8a4a0032077c52509f5031e22487190eaa10ec22284490b4617e4394865505d60f2439a8b79037a0bcc17b801d0932031c35a8709097617942f080fb04d60a442b0850109f617440ef40c78e3e004421d873507921124349867d127e27b41a68721008a0c6c1328a57045e10d404982e901de0a8c5d4401d911a1ad435986930cfa1f5435385e50bc206ec148846d08d6031c16b82ff079224fc4f68045045e1c6c00e80110d120d341d1836a8cab1cd41f684010d2a19fc38c871f0d0e1d522fcc4410e8d168e220843b14d5167e3ea865483a3088c0a489a1044106962cf85a3036a07442fc400180ae00040d243af862214f4228836506c20ebc3c14789824e1e9a32bc7f1103e1e6a288c30b0a0106a60d4855e871717b410b84410a2229d421884a90716212c54787cc8717144453a84a9094e00bc220894f0bb209bc1c5854e8a23253c32b88270a21195e22088568a23253c3c482170a220bac0fc85330e3e1d3439287210cae1d52288c04508821764124894f0f12085c005840f067e144419e848d151a0dd43a2802f0352157c2b089dd0e41212e2208a75086212a4423ca8f012e0c5c209483b8e9a1d445bc84dd08f628a241cc583171120be0128a8d09a20e342074829821200ba413c4411245108e39e8751134619140a880730e861a820f9c6bf0faa13b42f082eb03e501e61f984a500f2108a410c47b0005205e02e88e9016520462538ae6892712a4249426384c626ca407c43b04e20994005480d8876176c40682710015126e21d88c28513126c23b86f30faa179435383f30d520a2423648038bde07f41ef8a7e8fff256c54647fd87e61d6a3f2c1c3109a099c3e38a4b012a024c0178339060e1f923e6c48d119d0f4613683d0838b10c4216808b03890f4604687cc85631e1415883d08fdf116450747e38bd608f401182a103f62c44438813f01ae27dc40280408fc317bc3c282cd059604340fd80248fbf10dc19f842c8fa31df411f4601821e17bc300450b84d6142a0e7c44512520cdc2f681cf002e1f2614089e08f7f11344f547b9889a1f423dac81112a91e5e132823f0f2203d4544478f81ea00223c4c44d1389052e08f814a8d33101434c80a28f0f14dc3c7478396ca201a2ffc0bb0bfd027e24d847b013e0d123b6c10f04d20b423b2c4450fd2005c49488930a620cdc0e784c114e91d8e254808b06a9000e3d8800313d91d7621c8a8a8dd7040c4d5467584e62e3231cc26711c10f8e1f183af094e10b2307c4431295044626e87e081df271c08840998b7e26d2032c23d01dd003e032800e8127024c007405d80ba003a004c0090131147623d871c80d301a4247882889eb018c29f827900c60b4c2bb85750ade19d403182d30ade158430742d38a7e14720c7c04513d9018e043818f0ade15843aa872100c613d439a847b0c721784384869313da014438c844908b60b4a31cc47b0e521c843a887550bc21c2438686930d72248c3a38053111a24fc24c894b0e3113d639080630e52) (ReplayFast.packedGroup 6 0x1c7c2868a3f075213743a38911068a28a438482d50d8200fa025cab30eaa158c20c875109ba0d1c317816100961cd40de834311ea1e2c30d8a290e12143451f82f10d820ea401fc7e7065204ac33b820d0bed00263a68751001601bc3a3871f0e7a00244ef87550096206c01f815102b21c945268790807f01bc3a3800b0e9a1d4426e800913be1d542b1804b00be1704336878b0e7a1c7c2868a3f064e0c942c1891d12220d14377846d14521c241bc803f0d820dac09885ff0d11017e3a1861a8097158c38188f48013002c037874d0e3e1d4426e871900121c94128815900960f343aa873d0e8e247420d834480971cf44b6891d1715002639e806f0e8e09dc3a6800b0012268c322807313fa1a743ea804b148a0102025c747079a0d143aa400984ee0ab40258a890011012e13b824313ee291408f845110ee0ad43f9400b80de1c7c394800b00961c64051872104ee031c3a680d90ea2137417f805f0cf21e2c43981510f22268c3cb82ad001300245bd405f81461c8438f872900de002c02580c70e3203643a882ff0e8e09dc041860b0e9a137439e83230022165c1a6834b0eaa0f0417585eb00be108c56882ad0c3a162c15887e3045e0094204836f0731020e3a6875109ba1ca439e873512da2de405980830d39036611e87290eaa1d34043873c818f09dc38c87290e8e036429287cb018e118206cc73d0ea20bfc4c380d90ea9031e30584668147083c00e405f918a202c17f8750809701bc02580a300be0132051c09d00161ca4037874700a617ac20f80a280a725b439a873d0e521d1c3aa8a6b0ea6039402987348097002c394806f0e8e012c39a80c70eaa04cc02940c78bd6031a099c96d0e6a1cf439487470eaa29ac3a980e58a4a20ac35982e4818f1cf43948747130e0e6c347881b083e02ce500875080a7014c3a840a38b321cd439e87511402208434e404b92660e8c005873d0e5201bc2f587550096149404dc74d010f158c1dd404b926617ac1d1854f08aa09c4037804d001b01ac0e8400b80de006c005800d0e6a026c026400d80de002c00683fd08921ca400d87470e3e0a0c43487cb0bd61d443aa81bd00c600740ba87250096081c34780870c35012e1fe8a6b050611240de804b10d217ac200821105d62a5c0598a930a02042c5b4802506e20f9a043c4e509c61a3c34a86930f1619b4370870903ee07b411c89d7017a1a141b58ab48097050455d821f04220a443fc401d80de0132006c71f0e9a0ff40378a6b0e52002c006875109ba06f44de88d30e421a4c13e87090bca0a44404400d8e3e0ff40378a6b16f21d34394800b048e1c940de88d30ea61a54349823d0ef21c24390837f134a092c025400b80160034037801d0e4a080439a871900a21c7c1288a6b01c9003600e806f0e42003413b85eb126a1902006c00b0e4206f413b801d0e4a01bc53587350e8e1ca438c86550ea60bac52b8207010e003407785750aee1e140308b2a810f1c7c3aa872504a2004403787470ea2021c0ac850104ca049c18d817f0c7e191c03986b9152210d200ec00b00de29ac39a87470e521c6438f826b01460bac5bc82f705e6261c3aa81330e42295c0de80c7003a176c3e5849909ee28bc5be89f7085a035c0498a0b06720f9c0178ad10f0a268c0ee82c882671c64107825700a21d04072c2971325028e005806f14d61cd438c80e501461c82072c051080e1a4c38488a6814709ac005806f14d61cd43a38729037a195420089870bd624d434a874d0ea228bc3bc878880171c64051800b1562126421d8431012a01bc3a3872904d6202c3e78755079203943e5874d0ac6244432140e580de1d1c39487550792126438f854f00c6244425b86b50cfa255417584b10956140401683b70e65002e051843b0e3e1ca438c801100de0c6c00582eb01ca0d2c33d87d504d6202c3e7854f12220c4c27c8b1101fb229c39040e581460c6c21d871f0e3201bc462872900221d1c3aa81cf0e9a09ac3e5400b863610ec38f87290e320044037874707f61c4400582170eaa12540e7839701de1d32005c43b01461c64406800b01ca085c2a740e58876203c394871f101a0fec23987110636004403787470a6e28643aa80250792018c1bb834d0a0219fc33e81410d6e1b7c5be89f7111a12ec0f6842b093e127407e8613162e072c3b040a388761c64394871f0e4a09440518133063603943a8815903f21c4413285371739099638f801100de1d1c3aa83c900c60d342808683024e18220fcc0e5026609940fc88ce81cb028c273843b0f9609dc0724265814604cc18d871f062a11cc175843b0e521c64008834b0cf61f54453872104ee0742099c0a3087601bc3a387290e321c7c5588431093203dc54788cf082611cc17581330eaa0f243da4133887610c455880f7151e104c1898097165217ac2ea40a3887604cc0518ab1086203dc5478390814704cc38f874d0e321c941288729002201bc3a3831b1222028c0e78755042f10ec462849b0015073e1e488c10689028e18d843b0e8e1ca438c82eb07260d2c46786830cfe01140fc86330d6e028c039842f093223141704133839e04cc239882507f5073e21d8ab1086203dc42341338e3e1c64392825108761ca4008806f0e8e0c6c099875507920d3433c86830cfe1e2c31986b7095e0cf418b8413008a)) (q (ReplayFast.packedGroup 6 0xa5c1018215008a02e4026875500be1d5c00086690faa1afc14689e3054a068c08a81d30362180438c820500a21cd4067810901a203fc40184ad018e112c2b08ac90e9a179c3a88473154629b207fc10d02120a9430081fd024e1ca400c81a10336099c15c87250552032439e843701ce1d342ad86490391039e0a885cd0df21bc43668767148601cc073875102d225a421840e781522002068c1770d7e14ec2a3852f0e9a039c39440cf8ca60854300871900a21cd410280450bde07f40bb86bf05a20b3c133872501a21ca4067853b0a5e1d34073c7510be61ba4437876a819f03440fe8757024e033c064873c81a3200c07080cc819f10dc067880301c2283a067c5ef03fa00644db848f01c2287c2bf80cf0f021d32067c75702221caa066c44b141d032638c807b024e00640cd81510f86290a05cc04d0eaa017c3ab86690ca61f5414b8203041e179424380c9052a1d1c146825b16360a9402b8718815f15a430a80cf129217ea023c0af0162116400d4037821e1cec1eb89030b72241407085a48003194c1018297043201343ea89d50bca0e0c068800109ce1b4c14b87d50bca11ec3298203052e086433487d513aa06cc14780b906b20a9400085e50ac2039c02288cb006e0964127825b0e3e1ea402387230c022cca023c0470e2a29ac02bc1fd0bde1db2023c53b09fa13ec09e830b008623a404787170b1a17bc0ed403780be1d5a000c65304060a5c10c87d50bca0344465805f00020ffc01b8047019a015a023c7d5052e17944ea83830c5617f44d2874c8003194c101829704321f542f280d113aa0e0c465805f0d52000412d80470e961a445ae40018406194c14b82190e9a1f5414b85e501a227541c18669040626942fe86190c56192c23d800081cf1d54026c05f0cd2194c3ea8297040627542f2829d0706039c1fe847f009a232c10c85fd0c3218ac3258001019b096c3ab404d8cd21f5414b805f053a17944ea838308fe186432580ff018211a431e85fd0c56039c1fe85630ca6080c10786a9019a05dc3ab804d01061d344c082150b920b7c059804500021be4063867f0cce1ca207fc29704060a344f181d3131103ee29d81fd04ce0682067c1b90c76033202fc0e7019e1f5414b874d0012275402f85630eaa151424040e78faa0a5c4f7873481cb151414085dc819f033c3ea829700be27bc2268734819f194c3ea80cf0bb609244ea89470f19033e29f8008819b13ac08c40c78622112c20940b385b2258a051c1f50bde043c39d82d101c2079a001c73508f600fc2cc8002811323c4004408380121c7c12c875680c31c94129871e807f1d5401f85630d3500fe3ab87550e9a1a6c04180891066158448881290ea20c4428085410e12018421c89970e22125401180fd028200fa030c9110eae1d1c39e891d0e8622f42e386ab0d6a159c2b2828909c6018201fc43913d2265c2098711002e003c012832f007d0226041874d0d361d542b385650ac21d5c3a3873514d620cc35a86df0e1202242e386f30df21ec436680a30a4e1d440de805f13da127c20080cf0c2a184c3388839018d028e39a856109f60bac0de88ae81131d1c3aa87570d361cd453588350f62020c2b385650ac212dc25c859b01f6171c37c86e10d9a022439080b30e322e4c30a86710146031e1a3874d05d604bc4e182db05aa14243a840b38faa1ec434d808314d61d342b085f1005209d405982eb0a02077c148805e81671cd4051c1bd080102263ea88a681071d5c3a387290eaa171c37c867f079217c434d808305d60d3c1a486fb0d721b3437986a70e9a159c2b285610112177c30184bb074e039c06686110c2a17f434280270c6e03fc008871f014613f4294875102b60c741fc85f506d6030423840a38faa051c07e40898eae171c37987d500bd020e2b385650ac224443a387570e52171c37d86b90df219fc30286f30faa0f243a68603097603ec07385e50522033430a85fd0ce218dc07f80890e6a13ec280812701061c7c0088913069a0e9c0f540898e9a0ff447f84fb0a02004438f8083832a064a037c4e100c7082c30d4061896e0f0c4c7846a80bf24442f2404b967e2cf4120400b861e0d92004c009001614f4025805f09fa049c03783af0e3e29ac03087210cd61c6412b87b680c301bc005800900960ebc39a853d00be13ec182830f09fa0524012814100c229ac17581bd08021a4c38485e505222caa02fc06f0016002402583af0e8e1584031897d14d606f400b88f506d21c24386873d123a1a4c34f86b9160e2bcc17584208097002c004804b0e4214f43cc404b8012002c0378089130e277c55984510e4a1c6439e873514d624743b8401d80be0d12004c01d0e9a002c037871f001214c4372871900961cf413b87990dce1d542b1873514d61784384870b0d261b8443f8b07008a013c0248b47022629144dd85190afe2642025c6e5047a1d92004c083001100fe1c7835c801300fc38f806f0e8e002c3a68009088a2acc02580170eaa1d442b184dd0e8e24441a28a2913721c2417581bd0d96103c388850d092a0c6c1c78890807f01bc3a3800b0e9a002455987550ac61d4426e8347010600fc36487d503e60d0c2f04083801600242228ab30eaa1fcc3a8874d00de1d1c38f815102b21c9446e8877068a049c02fc4270e1100fe20c874d09ba) (ReplayFast.packedGroup 6 0xd1c1d9848d016603d41ec83b308e6033c13a86e301b103d63c28b0d0e4a033c13a834701660f7c06c40b38166172a078c7350eaa1d3423d88a481671bcc39e87d50e6a1d5423d89ef13ae2c9435788a5040e0a6c05982fc81df0fb423a86f481cf11640878275043e08840a4814100ba2d3c180832f07b20ba41c484d2819f033c129872481cb01ac58682a11579036622c810f0bde283c54082cd01a22c8407c84b28137043c13a84d501360ecc25383d9005e1e145c740d187be2a04051860c819f033c13a8221008a00a4063883713da1c72067c0c700520a4445a851d0bc9032608787ee818f114c0358b0d0f0a02ee1868412817303c426c40b1894e1f7a057c65d014f2b24421409f87be14e44d7409b8952041a044c2730f5a14ec0a382a30f01021e21c8822810b05ac56382610ef9020e27f82e30efd01de244892080e312344bc406588f6220a02fc06b149e050c55e40578606103a028c56f00a21da2029c5570a3101462c4855f070e0ed441f404d8b420e7c46f403782fa055440083a9065100d608484c90b1a2c4a000c001106900760128a8d0fd90026004801d006a00742f68037001223bc1408008806f00241408009003a00dc3aa85e911aa23ea01bc04d037a00dc0288720806f007400480370a661242028c04d0e6a1d342b180530e32006400e8009006e0214392853316f2093402884050d1e1a543b387790bda13cc2ea81270882067439e81511685014e00480370a6624ec00e4037803a00dc39e844100ae014c3aa4037809a06f43a6875109ba1ca45bc8735003a0024191805f0bd22a6c2a288d50e320064390847b006e1f74361868f024e1e2c5de819c80bf1d44394804d0e6a1d343aa847b0ac629c2029c04d10761cd2026c01d0bda0074026844d0e5200242ec85d504f614fc29987210e9a0e2c3a884dd0e7a1d0c1918036809b007422680090bd2039201bc009050a09bc38c84330e49007600480370f92017c02987550e8e00243a880650e7a00743a6853f09ea0b4c27d872905d622c433f86b70099007602987550ea21374032873d00be0ff43a380090ac624443a183bb123a007439389b914521ca416b82fb022e2abc33782090e4901963a880530eaa1d1c004805f04f2152439483c90a7e1d3426e856302ee24441a2801d0b5628a40f987030b06160417a82ef0dba19b443a81b5034a07bc3268685004e0dac05d849f08dd017e02f8037014e002202fc05f00a61d543a380090a7e15243a68729030e1c241a2405f8e6a014c3aa803700121c843d787e9099620ea02bc97b0011014e004897b006f00240298533006e114421d80570e421bac06c405780ae07a40298009050214cc01b80890eaa1144394845500321c641fe884908761d1c107805f0e9a01c42b1887502a205ac36f87250cc201ec100824d0469017e02b8053006e022400487550a66114439483fd109210ec02f80ef09fa0c2c0c2893880bf15841dd405780a600dc00482810a66114422a80190e320ff4424884f0342067c392815100f6015c3908201049a08d4000865e80af014c01b8451087600240a380d880a700dc22884550032002414080530bd607f420e85bb03ca0d5a029c0370eaa002414084510e520ff442480530e42026c29f8a9880a700dc3a884510e521d543a383c907fa2124191800900a61d3429f84f509f60bac1a480010cf5014e01b84510e521d541fe8087109100de029845d088a00dc3a680890e321d1c3aa873d013e1cd201bc00900a600dc5ca872080a7015c224805280af006400482810e6a29ac02b853f006e23bc3908b03170a01944d540578e521d1c004874d00ae29043aa4057850217ac0fe8545083a23540d0811f029d01363a38911139900de01b804d00ae014e044805280af1c9453587350a7e2e6c38c8051049a137c4f681270d2613f438485610bc101365358735006e083c29f826f009a207438c8051037a100c349870901f901364c38052806f1144222845d0e6a29ac39e86070e3100ce3d288888003017c3ab80010ca60a5c1018083042a1c7c42d8b6d009a1f544ea88a30bc9000600087d504250006026875503fa02e402f8757000219a4101820f0bde00cc124825b16361c6402b8ad1054a00dc1458815022a06c406080d0806701343aa8001024e194c14b8203042a0114019874d00ee1c640288735015e104429d848f0f0102be019874d0ca60a5c101821500ee1c640288735009a1d5400081270d7e1f5402f8757018e006407d87250a7607f40cd8151086e1cf403d8a430cca1bf442f4077809a1d54019874d0a760a5c35f87d50002049c3298203042a031c39480450bde07f405c81770cd21ec4087827f0c0200dc0cc82a50ff60a2c07a8115036202c409c844f088618f439a896d146a1862019c2970002049c02f8757009a1d543298203042a033c01985ef03fa02e409a812d01a201dc38c827f0c0200dc0cc82a515a205443e2872480ef080c02f8001009a1d5405c812d0ca60a5c10a80cf006604d406886bf0faa049c3ab80c70e5217bc0fe8177013a014400c87350b9a06840cd86f104ce05443b38725148608c40648077054e1cf4057843701ce179c08484a913cd031e02281fd1006151c256856114c6179c38c847300a21cd4063844b0e9a105c59682eb159229b43a840cf8ca6))) (q (q (ReplayFast.packedGroup 6 0x4d20c8c109055a0b42085c26707a2006442740b784ea042c03380b682eb2b44109411f84be070c08287e5060e2b4447c8174811b078c08f8a5280972b44025408b811a08640458245032108662238758826b09a409a894081c7127c07184b881ab1ba406a86a88403127410c418d84c20632068c20101a102062c48a86800f001c04041b1875606c202ac79b00a9088e02e8222845f0bcc17680630c2107be0f7822f0b2a1832117c1ef15ae0d520f7c3370c4e1834387411989ba2d14191811882c7280439e40938f2622fc19b883d012a21f443084b10126005c56a40ff8b9e1bc440d87290e7a0c7c25188fc81e70e340f740c3830a0092021c02101fe1054183809316c2010c07980c28167058c059422b82da02ca10cc49f0ec1085e29383371381066618c842c827b00945a7822103a204f20cbc1970332151c00c41059556003a045c105011502a647980a90a1d085627684f309c206dc09b408b8116111c48541a7870a0f82092c00f072a04940d3855a84272cfc5cf824080c7018c1f740d98a4603620f2c1f503ca16da108c78507ba2d2a104c739172e2bd2102c30f060a1e142e980ac84070c2c27d400b87b6002a100c48305cd055619282f1056d02f635386a912e2082c05e40d1809226ea034c0d100d2051632488ac81a305140aa857b01a1026603f8098826b02343ac8135129507fe0b687d083f310fc3068a83005d078e52981e3052507de306860e806f0c8c2624005800a00da094c253025107ce23d82c082ff09cc0bf40af8a5a02ba0f7c3e307d107b621e8624803b112c00e40bb81760d6a089c52d022507ae29a863883d3097c5ab41e784c22f12034c45300d107862c7864e83bf112c1d841678c1e18340b3808d04da090a067c1f50b69002600480ce822f002408b403f801200fa00ac00900290776004890683b7002422f41d38012118a0e8c00908c9073e0048552839b00242a541cb801215520dec0090aa106e620782eb14d906ce09d8b308077247c1f9803b12fe170c356846c82bb057447986ff07521612003c0070c5904b626e83f30ffa0c8c354812c83631b6c2c2404f8802100c02789ba834b0a440938b0e83470a443d441938326077a0d0c39706f5067e1cb83890abd067600487568337090c52289f6832b28b430a405b8c2a26ec314805a83230ccc017416b82d61c045688a3081fb097c11f405780ae03f20c4c2ad0fc1061e2b486128203038c080413984e604e2076c8bf0f2626dc2548a8e81af097c56882c901ae03b45ab417f838612340a785ef12f213440bf82b3149606163ed80fc82ff070c0fe82cb15a20dec5a04071821e113c03887851619052e00d81cc81bb07f439d40d589ca17ea02dc405166e0152029c527100e0c442b0875d1516114c02986970cc615dc0bf805b0852296c06a82a501b9035602d8527100e014c2bb80d50ade0c44545845115d213fc2f8814a80b7149c403856f06222f042ac805a8297198c2148a5b01b6052a0bfc0530a4e201c2ab892c80b7014c293831109fe0cc402d81890a35052e1668191059d037623985e10e1219843bb40d581ba038452d40538a4e201c2b785271516114c00b805b08a22ba41888ba709fe201c029814108ce155c2f8806d082a038406d80d50442010c28c823b15d62ae4167405b95d20c44293880700b62f041d68b6480a7149c1888ba709fe052c2938053100d05f60fe8385038505d619c8ac482e70e04369415b887e056a0b0c25d12b1056e19b852d10f60c840498430828b14e4188844b07be05541b28145002d05562258a8d1305053e12f83dd07ae2b443f0413d81be136a09cc7ad0d2e0c3c3c241358772090c07c87fa82470784091411f823e05ca099c579170504be012878501be0882096c72f0d9208ac40041298026173208cca850b361dba08bc7570e521d4438c871f0e4a05643cd4115867223aa089c33507aa0d8a088c951028e24343c240518a460142065c4cd099e077a052c96f0abe144c4fa4027814a009c06586d4820f024c4fb40ff827627c207ec00f082103ee0ec8586815b02b458840f5838609cc18989a681cf097c48a857681cb01b45b8802481b320b45648a73005d034629c8502819f1d5c3a686c70ea102662df86f10ece094c0098099057502ee22c8bbe8167090c3c7823e81372a344db407d8a8e0d6a001c07d0006026c19b876304ea02cc0b080cf0176095407840bb866e036204dc27500fa000c04d80b3821e111c0688a0e813701f40018161019e02cc3c280bb0136039c078409b888e12f4260809a8177033c392807d02c2000c0598785005209d42e480f501ca12641ce8737017502ce001807d021e05842238725019e00a41ec80b309a612642e480e501eb19cc3ec40e58de61a9c38f8751037a19cc2368207050e02fa059c0cf00fa0584001810f07b2008c2e28447005209d423983930fb20a440ff84bf01ce15345c880b281b3111c216400380fa058406785c90de602742e2800281772adc01240b38b921be436684ae80fb02cc39280cf00520d1c05d82a1161a027403e40bb81661c940678029013a0d1c05d807d8b961bec35c86f110361bcc35387b112da247438f874706861cd439e8479094201f419540bb88a601ac05d8b4e81671c94067834701b217bc07280b281b303d41ec8725019e) (ReplayFast.packedGroup 6 0x4ec25a8105024a1cf43948b250f7a173419182ed0de61be437886050cfe1b3440d811b0f2a23f45a684a5006203a4003406980020014044871f0ea203d4392820700ea1cf405f806900e21ca438c8037111102fe39e83f30e8e172409489cf0de2141c515407580021d44044871f0e4a05641038599019a03f400b80df0b9202fc37c86f1054e0aa4302867f0d9a1d9c03a8a5881eb1d44002810901ea1d1c39e80b70b92246c1f989e50e51045e41c8170816b00043c28950815300040878275088602d203ac7290ea21c7c39281590e32045c0b08075002206d40f880a907520e841a6413d8e6a081c3a38a6b0b9202fc3ec889f0df21bec15382a905360a6436686b90da60df41c084b7115e06c431a413b80021cd453585c90fb2227c379829105360a643d88a21008a05cc203410d8002097c48a80ad00430c4c0118575003a00041de8501028e073a00fc0010042007c08682a302790496000814f04be022429c8115002e049401082a30ba61f841828ad1065a0d7a092c0010a72238c0564109800217bc12f814f122a19240568313091a2aa420a8399001e0db42808ad1043a0b34165810903e902de000825f122a0512043c00104be286c05b8649015a13ec1848816801714e408a81d3002e002c0008115002e14e412f8785015a174c182836514be021c27d41158002097c29c82088227000441881670295041e29c81d9030d0416000808904be053c0fb8a57033628bc08380950ade061c2c684f9162604540fa40878b5a035a02dc0010622266402d808681fb000421b83950ab6008c05682a1029217bc32481fb0a2207245b38b1d024a03943068781081a210441485ae81eb0004044825f122a02b4324802306262aa4083820306e204540528ad101f903be07a800081a300040c78a20819b000413a843d0019016e072847302ad00163a6805b000a1d4439e872509ba081c3fe40578002112c02b405b8e9a1d4404c800509ba172437986f10d7e1ec43ea81b7019a25b439a806f0c360be401a820d0092016a066c001000a1cf42e486f30d7e1bc440d86f90d9a19fc30287d509ba013c06687550ac61f9c0d285e2819b000412f89150e7a17bc0a780710c3a1c6403c8795019a00f60c8803c819b000403887190bde166425a873d03fa07ec38f8a8d019a0744394404f8b920a243a3403589161aea002c74d006a00143a887350e4a137410385c904321bca01ac74d006a1d42024c3ed08f627b40378049009d00d6000825f006a001426e85c90de61bc435f87b10faa06dc39a80d10ac61d540fb83ed08f61c6403786a9041a013a061c001029e17bc12f81910185034623d889e8187158401ec58d0b6d00d600285c90de61bc435f87b10faa1d4439a803f0e8e1d34535859909ba06dc1f680ef03c601bc06888ae801317bc0008437072a124c0048ad10556129c4208b17105e123409f8b10801300040a7825f086e0e5407e87e10046068441781e50c19001601a8005086e172437986f90de21afc30286cd0ece030c3a887250e9a1c7c2578105040e13740ac829f0ee6002411a888f0d520aa41d482dd007a07c4310817b0bf5030e01a85c90de61afc00284370ea21d340828755000210dc24983950bde18742c681c1022606f2021c001028604ec54680c2806b010c00284370b921bcc35f87510e9a041401a8754820b22942b18473037100d6000807103fa00d2021c0050002098421b8493109a070c306802f091a010c21683cf06722d44082403582ba103c2398a8d113e0a842b080350f81057600085c90de61afc0fe827309ba0bac53684f10ac2049c401819702f205445b385150d8d0016002874d0b921bcc37887670df21b34107829905361d44392803f0e8e137410385990426002435486150c320fe436c815c800b0004123808d0b92097c107829105360a6410f8221024e01143a687190e3e001432b8728800b0ff41a386f90d9a181437986a70d7e10643a887470e3e13743bd896508ee084c3d3815f0c2a19dc1008671000a0bec1fc846a811b00040468706848f0004130820f05220884082800103860c1c08a8ad10fc9083e48887d88133083c000401382b21bcc37880130d521d9c2c080990469091650b846d018217d211ec29b08fe1792118c32f06662b445b140df8a7210e404383111332037c1b283db0929074619180e881b7148c564884314e61a340e8802f06760ee455f84d109b216c406d864883030d9c23541578ac2227a074c0e90022055c0c0850e83b304242f783df095210fc26c41878ade0702066c44b07be033459680c9142a043400b84b30772187443285ef089628541ef80cd165a032446c810d0b1a005c0ef8b4882bf15ac0c3400983b2057c00442138ad2121444f41c784621ca20dbc56b0bc606dc27741c18bde16342d885b307ae07d2089c3df0ffe084a05cc44b0a5a0f7c089823d151a071c0e085b91592042405c42418aca11f444f423f87f21aa2048c4370a5e0c842c4883f14221f5c4b4860d012210ba11ec5ef0a5a044c1ef89851519044e296844b01922cb400b8ac90226239c0fac1f5005d08ee1ef852d0b6103561f680d483ef17bc08783e503ed0006000819c84631634256400180021c8210cc3ed0d51084e21f83df16b6136c261860c83c7171c41086f282f704ac0bd4135887a)) (q (ReplayFast.packedGroup 6 0x26dc07f871f0e321cf4392829900f20fcc103861101f60132008c0e70001003e00080990066001c021800d000a005c016822d0b9a1bec31886f10ece1bcc3ea84b507fa011444f85e308e611fc23e8291001e288414c86150bfa1c7c39487190e4a18a431b8011040e040402c40338002001c0218005002e00b411685cd00020034022831300662a3418a82248067000418982eb0df21814006800f163a1d54093871f0e521c64019859d1225003e00083130f0a0c2c036840b001e00940a081ab043e0b141618818808b000455484fb0a02255c5468415081e003c072821b043a0dc4022400d800209d4227800c808b032c4ce4043807e00b6003802d000900de07b81e88063000412f80310036148c043804b105a076a018c0010a460442016c52300d201444b78080804f000412f82430f8e10d4156816e800f001c00b80570002001c01385c90de61f540168755013e178c1488b0d015100b60008027002e00b40e580050b921bcc3ea825f03fe2c64022806b0eaa027c2f182910062087a016c007002e17240278001000a001c01080270eaa00fc3a680a9114a11cc59d40218002040c358884d0386164c011836f0abe04840d787070041001e01380f1000a00b401380170396172437c867f000e00fc3aa843703320c6c3a687290e3e1c644528ae50ccd00b601380f1002e009c002803f0eaa00b4239809f113d00b60008437072a010c058827315de103c00c80f30afa00bc0b48ae2804f00b42b080a7000200b42b887850c3a01b45108026805b00b400b803700af1734027c6f30f6200e639a8b7900ca1cf201bc039004f000400b8005006e00b42e486f10df61d9c40d8631009e12d403887290e3e1cf4392871907e6081c442807b00f2004425187f103aa009a027c5c90df61ae4378881b0ece1bcc3ea87eb0e8e1d3447a8477123622f4109873d0e4a15ac45484b9040e038c4924039800a00dc0168053005a005c2e486f30de21fac3ea86a710361d1c47a847712361d34394873d0ad6247c1e2804f102600e434840538002097c48a85890bde01c40a7822b0b22256c58c81af004a003c1b8855e806f0004297817c805b00b400b873507da11ec3a68a090e5100b6000802d0ac218742b9806d0136244444f402d8f76001400b802d006e014c00385990b9217942f086f30df206ec302874d0e521c7c39287190ad2081c14d80110c2a1864328818309d604ac11f4053802e001423984770e8e00040168589086e02c44db840f02f2157c09187a10a422b741a9800f071a15f455340378002001c00b825f001224442f282910442087c0228031824e1ca438f86570e3100b629781fd012220b40d388b2802f00140168053002e1584053402d802e15840538001005a000c00b8561006e0014049889f08e603b4054402d800a005c2b0889f08f61cd40478030802f00b40028057002e01d404a896d012e270c17589ff0e69025e01b80a8812b000401b800501e2149c27e8141042d01d600080370b961bcc3ea800502721d5404f8074802f015c0168037000a014c04a80170126025c054c5c90de2206c3b386f30faa1cf43a687550e321c941f988a5048201ec10388a9084a11fc0ea82330d5e03aa04bc00108960cdc45f87931022077c30684a9072a007404b83750b2a06a204ac00501260004225853504e6070c48a848d061a0f640c28043073205942ae87d6812700dc01f405780020014016825f0062015c29382051385015e01b80f08063000400281eb002e097c01b8053006200fc22580930456015c58c8a8d091a003c20682a116220cc41ae84c70992064a049c0010896014c12f81ff00ae2c64007840d06620d82018c79303de02545668092805b0004002800304ea1974025808f005a001404e8037159a172c55286f30062027c053c673113d027e2b1874c811f000413a804b066a19740148053161a1c1c1508a3d159d01a65cb8000806f001401b85cb0de61f542f780690b1208ec042c56100eb19cc2f04069800202e4081880280b700042f781eb017202bc12f815b01b61ce40c440378002001401b805b00d201d409c852d0b1201444a9856f0ed2048c09083a506a2033a03ac5cb0de61d1c3a687250e6a0d0c4b684e880d32724002405b800214b412f81ff107e07840538331011e07a201bc001000a14b402980370006272438c873d00b601ec3a3874d0b961bcc3ea84870de21d9c52c81510d7e162400a851b0e3e084c18d815313b60fdc2de81b70c21016e0028725006f0004296803705221e1438283db0ac2162415f4037800202bc296825f03fe014c0428b0f03c205340df80d680632084398402180020984059400b816e002a009c001022a000a003c00104ea07b2002c0050ea2001c3aa85c90de609043d887d50d4e1abc009873508f60fb411c89ef006a1a14148861501a21c9410386e90eb6035427280c1048a0af455a40138ea21d542e4803f01de1c7c0868725040e008439e83f3002500860008437072a119c010805b039d001e0008751000a139c2cc80890e3e01a439a847b000e1c9409e85ef00621cf42e68129006e15fc04f872880631c7c39281590e6a0fb408387290036173437986f10f621d9c2008a590ade0bac2808073024e02a43cd8718800f0004034873507da11ec3a8800501121c7c2cc84e70452) (ReplayFast.packedGroup 6 0xce8007000a01840078007000a00b40028249000e000c004801b007e00040878a388013031c0004007800a004c11b8001001600240bb8029000e003404c80030b8e1bcc35f87b10faa1cf43a6896d0e6a1ca45bc875501a6158c51a8016801b0004014800b0012003422180150a52004200ac001013200a4005817700061d3439a8b790eaa158c2e389cb116e1bcc14d84890d7e0852005c00b002700040098009031a07ac2e386f30f6205ac01c401380020024358800d01620082004c005002608dc0018013002a0064004801d0b8e1bcc37c86f10f621f54366876710361d44392873d12da1cd4394875501a62d3451a82390d5e184c03f8116803b00140068019049200042218147021e02d42ba8501071a0e4c18484d3044618340d681b28033000400a801302ee000c00282370e6a00a439485c70de61afc3ea8035117602642e386f30faa1afc3a7874913ae0bdc2b18017842a272a00ac01300170034002800b046d004e009800f801e171a009c013001a000c0864013801a05dc00180130e6a005439e809907d6171c37987d50f621afc37880d30ea21d343aa87e709ba01dc0db806f026d00564268033005607e439a85c70de61afc5d640138002000c0e1800d091a00141248915004600740e680130032079c0c285c70de61bc440d86f90d9a1f5421b873d06ee1c643a8874d0e521d545a286af0b06160411e80790c3d004e00080290226017c39e87350b8e1bcc37c86bf0cfe1b343a8874d0e5204643aa400d800600fa004c6750001000e004800500c2005400140098002000c0028249001a17bc0a780090026005c291806900b6007c0128649026616c40ee858f006e2b2200bc01300060014124800d00122b6c39e802d12da1cd4057804b0b1e00e4347881b002e05b443e88c90485005e00080050492012c2c7814f002e01cc474895d06760dcc24c83be802f0004025858f021e2b6c0a785ef0486011c033805d0676145c30e837312b60292009c00100060014124800d00122b6c08489150c3a014a004c00103ee002400981750056163c19f84a701b221f40208026801b000c002800d15b61d1c01680af0b8e1bcc3d887d5002e00c41cd40178002068c131400d80061664002800d00261c7c39a825d03c5004e29780ab03fa042a006cadb026a00b2005c05f0001000e002800300c2000c002802d0002002c0a78003002e17bc0028249013a01c4087896d07ca0034009801f0c9202b401187510e7a1ca439a847b005e0e4c0998aa9035e00ec2d4819e807700040a785ef007900be19184d70932216415b869d05d61a9c0c08398802706f43a8873d0e9a1ca439a80390c2e1ec40eb400d8002005c005807112da043c00185ef000a092442280130192126423987510e3e1cf43a6873509ba0554006802f06ee010c14d8299017a184434e806300761af4098404389ba179c0c587090e061b0434f866d00de0a7c536803b018900be000810f0f0a125c0338047044e01cc093891f144e13ba006c001000a0924017807101921cdc239810f0bde211424c8459029e15842b58569001a02f457f83890d3a25744b58073063602ec2d4855f12de090a017c0c9021e17bc42283e503221cec01780e11681003600080710e6e04ba001c005001a08dc000800d0112005c00187510e4a1cf43a68729040e04b2006c001011207f400b800b0bde001412480c3032200343a8873d0e9a0fcc021873508f621540e3404380021c643a880890e9a0fcc26e814f096a1664124817f122a070c22583770e520c8c0218b450f561e7c5bf86cf05de128c106820b0d021a8c2fb88ab0d1602841e5834c808707f44fd400d8002022400581fd0186005c014807112da1d443a68729001a1cd200bc005002e018400b800b000a044c0164017801600141248017046e0004221810f0c02037402180f9055e1e141ee80a312f1010e000821101b9005e000808903fa002c2f78005049200240618191109a07e43a8874d0e6a1ca41f6800d88f62152005c0050016010c030400b801a010c00b800b0b8e1bc440d87290ea2058c3a340438002003404480178ea21d1c39e874d09ba0a242e3400d800a00340308001001a00140448237013a000c2e386f30faa08f400b80990d7e1f543d887510e9a29ac3928b790e6a13740db83f1080e0be40ca400d8b32001400685c70de600b404e808d10421cd2016c71904ba1c7a006c001011200342e386f30f621f543a68747005a1ca43ba8734805b000442680330f520a442c5811f1441005e000843d0386288c1c989e8801b00044268033011207f42a382310116003438c80170e5a1cfc2e386f30de21ec43ea83c70091005e00b802c806700045cf81e8805b0f542c585b4802f15843af400d800210e40e183db061a01f2002c00d0b961bcc3ea8085000900460e281470105001e000852902210016006802d0e6a000404c8017000e00145b585c90de61f5401a847b113e27bc0dd87b107da1bc435387550aca285c34286150e3e1ca431488af13da15b4176822f03e6049c2fd811d00a9003e37987d50f621cd44f7829101a10036000800f000e010c0068005005a08b40088001002e001c00285cd0de61f542b085e3113e11f423f84730de2206c3b386f90dc214142bb875500da)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470529 : (runProg 6 (evenMask 217) (s2470529,get4 s2470529 0) p2470529).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h52 h58 h59 h63 h64 h117 h122 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u126 := (R u125 (R u121 (R u117 Z3136 117) 121) 125)
  have u127 := (R u125 (R u121 (R u117 Z3142 117) 121) 125)
  have u109 := (R u125 (R u121 (R u117 Z3148 117) 121) 125)
  have u93 := (R u125 (R u121 (R u117 Z3149 117) 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3937 u63 63) u127 127)
  have u66 := (R (R Z3938 u63 63) u127 127)
  have u3 := (R (R Z3977 u63 63) u127 127)
  have u67 := (R (R Z3978 u63 63) u127 127)
  have u8 := (R (R Z4013 u63 63) u127 127)
  have u72 := (R (R Z4014 u63 63) u127 127)
  have u29 := (R (R (R Z4089 u63 63) u93 93) u127 127)
  have u96 := (R (R (R Z4101 u32 32) u63 63) u127 127)
  have u45 := (R (R (R Z4139 u63 63) u109 109) u127 127)
  have u62 := (R (R (R Z4167 u63 63) u126 126) u127 127)
  have good : Claims4 f s2470529 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z1220 57),(R (R Z2138 u44 44) u58 58),Z3331⟩,⟨(R Z495 u3 3),(R u96 Z1419 96),(R u62 Z2341 62),Z3658⟩,⟨(R (R Z763 u8 8) u32 32),Z1720,(R (R Z2592 u113 113) u122 122),Z3868⟩,⟨(R Z976 u52 52),(R u6 Z1924 6),Z2812,(R Z976 u52 52)⟩⟩,⟨⟨(R u70 Z278 70),(R (R Z1318 u89 89) u122 122),(R Z2192 u44 44),Z3385⟩,⟨Z535,(R u96 Z1518 96),Z2389,Z3721⟩,⟨(R u65 Z824 65),Z1752,(R (R Z2646 u113 113) u123 123),(R (R Z4062 u63 63) u127 127)⟩,⟨Z1003,(R u7 Z1968 7),(R (R Z2881 u52 52) u64 64),Z1003⟩⟩,⟨⟨(R u65 Z396 65),(R (R Z1371 u89 89) u123 123),Z2255,Z3509⟩,⟨(R u45 (R u29 Z599 29) 45),(R u96 Z1629 96),Z2469,Z3778⟩,⟨Z880,(R Z1794 u67 67),Z2689,Z4141⟩,⟨(R u70 Z1099 70),Z2011,(R u57 Z2928 57),(R u70 Z1099 70)⟩⟩,⟨⟨Z453,Z1403,Z2271,Z3575⟩,⟨(R u70 Z679 70),(R u1 Z1659 1),(R u57 Z2497 57),Z3829⟩,⟨Z925,Z1849,Z2753,Z925⟩,⟨(R u71 Z1148 71),(R Z2059 u72 72),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),(R u71 Z1148 71)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z1232 57),Z2156,Z3339⟩,⟨Z506,(R u29 Z1434 29),(R u62 Z2346 62),Z3670⟩,⟨(R u96 Z775 96),Z1725,(R (R Z2615 u52 52) u59 59),Z3876⟩,⟨Z980,(R u70 Z1940 70),(R u117 Z2833 117),Z980⟩⟩,⟨⟨(R u71 Z311 71),Z1322,Z2205,Z3415⟩,⟨Z554,(R u29 Z1546 29),Z2415,Z3735⟩,⟨Z847,(R Z1768 u3 3),Z2677,(R (R Z4112 u63 63) u127 127)⟩,⟨(R u117 Z1034 117),(R u7 Z1977 7),Z2892,(R u117 Z1034 117)⟩⟩,⟨⟨Z425,Z1375,Z2259,Z3515⟩,⟨(R u6 Z642 6),(R u96 Z1634 96),Z2476,Z3786⟩,⟨Z889,(R (R Z1820 u44 44) u52 52),Z2693,Z4147⟩,⟨Z1105,Z2028,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z1105⟩⟩,⟨⟨Z460,(R u96 Z1407 96),(R u45 Z2283 45),Z3591⟩,⟨(R u7 Z703 7),(R (R Z1687 u105 105) u113 113),Z2547,Z3837⟩,⟨Z931,(R u45 Z1857 45),(R u62 Z2770 62),Z931⟩,⟨Z1163,(R Z2063 u72 72),Z3307,Z1163⟩⟩⟩,⟨⟨⟨Z161,Z1275,(R (R Z2166 u105 105) u122 122),Z3372⟩,⟨Z513,Z1481,(R (R Z2376 u109 109) u126 126),Z3708⟩,⟨(R Z787 u72 72),Z1733,Z2626,Z3881⟩,⟨Z988,(R u70 Z1947 70),Z2839,Z988⟩⟩,⟨⟨(R u1 Z370 1),(R Z1344 u59 59),(R (R Z2220 u105 105) u123 123),Z3437⟩,⟨Z576,(R u96 Z1615 96),(R (R Z2432 u109 109) u127 127),Z3758⟩,⟨Z858,Z1775,Z2681,Z4119⟩,⟨(R u6 Z1063 6),(R u71 Z1993 71),Z2906,(R u6 Z1063 6)⟩⟩,⟨⟨Z437,Z1383,Z2263,Z3550⟩,⟨(R u6 Z651 6),(R u96 Z1638 96),Z2482,Z3792⟩,⟨Z898,Z1826,Z2697,(R (R Z4157 u63 63) u127 127)⟩,⟨(R u7 Z1120 7),Z2040,Z3095,(R u7 Z1120 7)⟩⟩,⟨⟨(R Z469 u66 66),Z1411,(R (R u45 Z2301 45) u61 61),Z3635⟩,⟨(R u71 Z721 71),Z1701,(R (R Z2565 u52 52) u58 58),Z3858⟩,⟨(R Z945 u67 67),(R u117 Z1884 117),(R u117 Z2782 117),(R Z945 u67 67)⟩,⟨(R (R Z1187 u8 8) u32 32),(R u57 Z2074 57),(R (R Z3311 u126 126) u127 127),(R (R Z1187 u8 8) u32 32)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R Z1294 u58 58),Z2170,Z3378⟩,⟨(R Z522 u67 67),(R u62 (R u29 Z1490 29) 62),Z2382,Z3715⟩,⟨(R u1 Z802 1),(R Z1744 u66 66),(R (R Z2642 u113 113) u123 123),(R (R Z4031 u63 63) u127 127)⟩,⟨Z999,Z1952,Z2859,Z999⟩⟩,⟨⟨(R u1 Z379 1),(R Z1348 u59 59),Z2251,Z3488⟩,⟨Z580,(R u96 Z1625 96),(R (R Z2458 u44 44) u64 64),Z3762⟩,⟨(R Z868 u2 2),Z1783,Z2685,Z4128⟩,⟨(R u6 Z1076 6),(R u71 Z2002 71),Z2910,(R u6 Z1076 6)⟩⟩,⟨⟨(R Z446 u2 2),Z1390,Z2267,Z3569⟩,⟨(R u70 Z673 70),(R u1 Z1649 1),Z2486,Z3824⟩,⟨Z907,Z1839,(R u117 Z2729 117),Z907⟩,⟨(R u7 Z1130 7),Z2048,(R (R Z3101 u122 122) u123 123),(R u7 Z1130 7)⟩⟩,⟨⟨Z481,Z1415,(R u45 Z2333 45),Z3652⟩,⟨(R u71 Z732 71),Z1710,Z2583,Z3862⟩,⟨Z965,(R u6 Z1912 6),Z2791,Z965⟩,⟨Z1202,(R u57 (R u45 Z2081 45) 57),Z3320,Z1202⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u57 (R u29 Z1223 29) 57),(R (R Z2140 u44 44) u58 58),Z3333⟩,⟨Z501,(R u96 Z1420 96),Z2342,Z3660⟩,⟨Z769,Z1721,(R Z2593 u122 122),Z3873⟩,⟨(R Z977 u52 52),(R u6 Z1925 6),Z2813,(R Z977 u52 52)⟩⟩,⟨⟨(R u70 Z279 70),(R (R Z1319 u89 89) u122 122),(R (R Z2193 u44 44) u59 59),Z3386⟩,⟨(R Z551 u44 44),(R u96 Z1519 96),(R u45 Z2393 45),Z3722⟩,⟨(R u65 Z830 65),Z1754,Z2674,Z4069⟩,⟨Z1004,(R u7 Z1971 7),(R (R Z2885 u52 52) u64 64),Z1004⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R (R Z1372 u89 89) u123 123),Z2256,Z3510⟩,⟨(R (R (R Z630 u69 69) u93 93) u109 109),(R u96 Z1630 96),Z2470,Z3780⟩,⟨Z882,(R Z1795 u67 67),Z2690,Z4143⟩,⟨(R u70 Z1100 70),Z2019,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u70 Z1100 70)⟩⟩,⟨⟨Z454,Z1404,Z2272,Z3578⟩,⟨(R u7 Z691 7),(R u65 Z1670 65),(R u57 Z2502 57),Z3830⟩,⟨Z926,Z1850,(R u62 Z2764 62),Z926⟩,⟨(R u71 Z1153 71),(R Z2060 u72 72),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R u71 Z1153 71)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 (R u29 Z1234 29) 57),Z2158,Z3341⟩,⟨Z507,(R (R u29 Z1450 29) u61 61),(R u62 Z2348 62),Z3690⟩,⟨(R u96 Z777 96),Z1727,(R (R Z2616 u52 52) u59 59),Z3877⟩,⟨Z981,(R u70 Z1941 70),(R u117 Z2835 117),Z981⟩⟩,⟨⟨(R u71 Z312 71),Z1330,Z2214,Z3417⟩,⟨Z557,(R u96 Z1565 96),(R (R Z2429 u109 109) u127 127),Z3737⟩,⟨Z849,(R Z1769 u3 3),Z2678,Z4113⟩,⟨(R u117 Z1037 117),(R u7 Z1978 7),Z2899,(R u117 Z1037 117)⟩⟩,⟨⟨Z431,Z1377,Z2260,Z3524⟩,⟨(R u6 Z644 6),(R u96 Z1635 96),Z2477,Z3787⟩,⟨(R Z892 u66 66),(R (R Z1823 u44 44) u52 52),Z2694,Z4150⟩,⟨Z1110,(R Z2035 u8 8),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z1110⟩⟩,⟨⟨Z463,(R u96 Z1408 96),(R (R u45 Z2297 45) u61 61),Z3613⟩,⟨(R u7 Z706 7),Z1693,Z2548,Z3839⟩,⟨Z933,(R (R Z1875 u5 5) u53 53),(R u62 Z2771 62),Z933⟩,⟨Z1170,(R u57 Z2067 57),(R u96 Z3308 96),Z1170⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R Z1291 u58 58),(R (R Z2167 u105 105) u122 122),Z3373⟩,⟨Z516,(R u29 Z1486 29),(R (R Z2378 u109 109) u126 126),Z3710⟩,⟨Z792,Z1736,Z2627,Z4017⟩,⟨Z990,(R u70 Z1949 70),(R u117 Z2844 117),Z990⟩⟩,⟨⟨(R u1 Z373 1),(R Z1345 u59 59),(R Z2221 u123 123),Z3439⟩,⟨Z577,(R u96 Z1616 96),(R (R Z2434 u109 109) u127 127),Z3759⟩,⟨Z860,Z1777,Z2682,Z4120⟩,⟨(R u6 Z1067 6),(R u71 Z1994 71),Z2907,(R u6 Z1067 6)⟩⟩,⟨⟨Z440,Z1384,Z2264,Z3564⟩,⟨(R u6 Z653 6),(R u96 Z1639 96),Z2483,Z3816⟩,⟨Z900,Z1828,Z2698,Z4162⟩,⟨(R u7 Z1124 7),Z2042,Z3098,(R u7 Z1124 7)⟩⟩,⟨⟨Z474,(R u96 Z1412 96),Z2329,Z3641⟩,⟨(R u71 Z726 71),Z1704,(R (R Z2567 u52 52) u58 58),Z3859⟩,⟨(R Z947 u67 67),(R u117 Z1890 117),(R u117 Z2783 117),(R Z947 u67 67)⟩,⟨(R u96 Z1194 96),(R u57 (R u45 Z2076 45) 57),Z3317,(R u96 Z1194 96)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1309,Z2185,Z3380⟩,⟨(R Z526 u67 67),(R u62 (R u29 Z1491 29) 62),(R u45 Z2383 45),Z3716⟩,⟨(R u1 Z806 1),Z1746,(R Z2643 u113 113),Z4032⟩,⟨Z1000,(R u7 Z1962 7),Z2862,Z1000⟩⟩,⟨⟨(R u1 Z382 1),Z1356,Z2252,Z3491⟩,⟨(R u45 Z584 45),(R u96 Z1626 96),(R (R Z2461 u44 44) u64 64),Z3763⟩,⟨Z873,Z1784,Z2686,Z4129⟩,⟨(R u6 Z1077 6),(R u71 Z2003 71),Z2911,(R u6 Z1077 6)⟩⟩,⟨⟨Z448,Z1391,Z2268,Z3570⟩,⟨(R u70 Z674 70),(R u1 Z1650 1),Z2487,Z3825⟩,⟨Z911,Z1846,(R u125 (R u117 Z2735 117) 125),Z911⟩,⟨(R u71 Z1139 71),Z2049,(R (R Z3102 u122 122) u123 123),(R u71 Z1139 71)⟩⟩,⟨⟨Z484,Z1416,(R u62 (R u45 Z2335 45) 62),Z3653⟩,⟨Z739,(R Z1715 u2 2),(R (R Z2588 u113 113) u122 122),Z3863⟩,⟨(R Z973 u52 52),(R u6 Z1918 6),Z2792,(R Z973 u52 52)⟩,⟨(R u96 Z1204 96),(R u57 (R u45 Z2083 45) 57),Z3321,(R u96 Z1204 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z1226 57),(R (R Z2141 u44 44) u58 58),Z3335⟩,⟨Z503,Z1421,(R u62 Z2343 62),Z3661⟩,⟨(R u96 Z771 96),Z1722,Z2594,Z3874⟩,⟨Z978,(R u70 Z1935 70),(R (R Z2830 u53 53) u63 63),Z978⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z1320 u89 89) u122 122),(R (R Z2194 u44 44) u59 59),Z3390⟩,⟨(R Z552 u44 44),Z1534,(R u45 Z2395 45),Z3724⟩,⟨(R (R Z840 u89 89) u113 113),Z1760,Z2675,(R (R Z4076 u63 63) u127 127)⟩,⟨(R (R Z1027 u5 5) u53 53),(R u7 Z1973 7),Z2887,(R (R Z1027 u5 5) u53 53)⟩⟩,⟨⟨Z421,(R Z1373 u123 123),Z2257,Z3512⟩,⟨(R u6 Z638 6),(R u96 Z1631 96),Z2471,Z3783⟩,⟨Z884,(R Z1798 u67 67),Z2691,Z4144⟩,⟨(R u70 Z1102 70),Z2022,Z3052,(R u70 Z1102 70)⟩⟩,⟨⟨Z457,Z1405,Z2273,Z3579⟩,⟨(R u7 Z694 7),(R u65 Z1673 65),(R u57 Z2503 57),Z3833⟩,⟨Z928,Z1851,(R u62 Z2767 62),Z928⟩,⟨(R u71 Z1155 71),(R Z2061 u72 72),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),(R u71 Z1155 71)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u57 (R u29 Z1235 29) 57),Z2161,Z3351⟩,⟨Z510,(R (R u29 Z1451 29) u61 61),Z2366,Z3696⟩,⟨(R u96 Z781 96),Z1730,(R (R Z2618 u52 52) u59 59),Z3878⟩,⟨Z984,(R u70 Z1944 70),(R u117 Z2836 117),Z984⟩⟩,⟨⟨(R u71 Z313 71),Z1336,(R (R Z2217 u105 105) u123 123),Z3427⟩,⟨Z560,(R u96 Z1566 96),(R Z2430 u109 109),Z3739⟩,⟨Z854,Z1773,Z2679,Z4115⟩,⟨(R u117 Z1043 117),(R u71 Z1988 71),Z2901,(R u117 Z1043 117)⟩⟩,⟨⟨Z433,Z1378,Z2261,Z3545⟩,⟨(R u6 Z647 6),(R u96 Z1636 96),Z2478,Z3789⟩,⟨(R Z894 u66 66),(R (R Z1824 u44 44) u52 52),Z2695,(R (R Z4152 u63 63) u127 127)⟩,⟨(R u7 Z1116 7),Z2038,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R u7 Z1116 7)⟩⟩,⟨⟨Z466,Z1409,(R (R u45 Z2299 45) u61 61),Z3620⟩,⟨(R u71 Z717 71),Z1695,(R (R Z2562 u52 52) u58 58),Z3840⟩,⟨Z939,Z1879,(R Z2776 u53 53),Z939⟩,⟨Z1176,(R u57 (R u45 Z2070 45) 57),(R u96 Z3309 96),Z1176⟩⟩⟩,⟨⟨⟨Z187,(R Z1292 u58 58),(R (R Z2168 u105 105) u122 122),Z3375⟩,⟨Z519,(R u29 Z1487 29),(R (R Z2379 u109 109) u126 126),Z3712⟩,⟨(R u1 Z798 1),(R Z1741 u66 66),Z2639,Z4021⟩,⟨Z992,(R u70 Z1950 70),(R u117 Z2845 117),Z992⟩⟩,⟨⟨(R u1 Z376 1),(R Z1346 u59 59),(R (R Z2222 u105 105) u123 123),Z3469⟩,⟨Z578,(R u96 Z1617 96),Z2435,Z3760⟩,⟨Z863,Z1778,Z2683,(R (R Z4122 u63 63) u127 127)⟩,⟨(R u6 Z1069 6),(R u71 Z1997 71),Z2908,(R u6 Z1069 6)⟩⟩,⟨⟨(R Z442 u2 2),Z1385,Z2265,Z3566⟩,⟨(R u70 Z668 70),(R u1 Z1644 1),Z2484,Z3817⟩,⟨Z902,Z1830,Z2699,(R (R Z4164 u63 63) u127 127)⟩,⟨(R u7 Z1127 7),Z2043,(R (R Z3099 u122 122) u123 123),(R u7 Z1127 7)⟩⟩,⟨⟨Z477,(R u96 Z1413 96),(R u45 Z2330 45),Z3642⟩,⟨(R u71 Z729 71),Z1705,Z2579,Z3860⟩,⟨(R Z950 u67 67),(R (R Z1900 u69 69) u109 109),(R u117 Z2785 117),(R Z950 u67 67)⟩,⟨(R u96 Z1198 96),(R u57 Z2078 57),Z3318,(R u96 Z1198 96)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1312,Z2188,Z3382⟩,⟨Z527,(R u62 Z1499 62),(R u45 Z2384 45),Z3718⟩,⟨(R u1 Z808 1),Z1749,(R (R Z2644 u113 113) u123 123),Z4037⟩,⟨Z1001,(R u7 Z1965 7),Z2875,Z1001⟩⟩,⟨⟨(R u1 Z383 1),Z1365,Z2253,Z3495⟩,⟨(R u45 (R u29 Z590 29) 45),(R u96 Z1627 96),Z2463,Z3775⟩,⟨Z875,Z1786,Z2687,(R (R Z4131 u63 63) u127 127)⟩,⟨(R u70 Z1089 70),(R u71 Z2004 71),(R u57 Z2926 57),(R u70 Z1089 70)⟩⟩,⟨⟨Z450,Z1395,Z2269,Z3572⟩,⟨(R u70 Z676 70),(R u1 Z1655 1),(R u57 Z2490 57),Z3827⟩,⟨Z913,Z1847,(R u117 Z2742 117),Z913⟩,⟨(R u71 Z1142 71),Z2051,(R Z3104 u122 122),(R u71 Z1142 71)⟩⟩,⟨⟨Z490,Z1417,(R u62 (R u45 Z2337 45) 62),Z3654⟩,⟨Z752,(R Z1716 u2 2),(R (R Z2589 u113 113) u122 122),Z3864⟩,⟨(R Z974 u52 52),(R u6 Z1921 6),(R Z2805 u126 126),(R Z974 u52 52)⟩,⟨(R u96 Z1207 96),Z2117,Z3323,(R u96 Z1207 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u57 (R u29 Z1229 29) 57),(R (R Z2143 u44 44) u58 58),Z3337⟩,⟨Z504,(R u29 Z1431 29),(R u62 Z2345 62),Z3666⟩,⟨Z772,Z1724,Z2606,Z3875⟩,⟨Z979,(R u70 Z1938 70),(R (R Z2832 u53 53) u63 63),Z979⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R Z1321 u122 122),(R (R Z2195 u44 44) u59 59),Z3412⟩,⟨(R Z553 u44 44),(R u29 Z1545 29),Z2413,Z3733⟩,⟨Z845,Z1763,Z2676,Z4110⟩,⟨Z1031,(R u7 Z1976 7),Z2888,Z1031⟩⟩,⟨⟨Z424,(R (R Z1374 u89 89) u123 123),Z2258,Z3514⟩,⟨(R u6 Z641 6),(R u96 Z1633 96),Z2475,Z3784⟩,⟨Z886,Z1799,Z2692,(R (R Z4146 u63 63) u127 127)⟩,⟨(R u70 Z1103 70),Z2025,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u70 Z1103 70)⟩⟩,⟨⟨Z459,(R u96 Z1406 96),Z2274,Z3589⟩,⟨(R u7 Z695 7),(R u65 Z1679 65),Z2541,Z3835⟩,⟨Z929,Z1852,(R u62 Z2768 62),Z929⟩,⟨(R u71 Z1156 71),(R Z2062 u72 72),(R u62 (R (R Z3183 u58 58) u61 61) 62),(R u71 Z1156 71)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1269,(R (R Z2164 u105 105) u122 122),Z3352⟩,⟨Z512,(R (R u29 Z1453 29) u61 61),Z2368,Z3707⟩,⟨(R u96 Z784 96),Z1731,(R (R Z2619 u52 52) u59 59),Z3879⟩,⟨Z987,(R u70 Z1946 70),Z2838,Z987⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1339,(R (R Z2219 u105 105) u123 123),Z3432⟩,⟨Z574,(R (R Z1586 u93 93) u127 127),(R (R Z2431 u109 109) u127 127),Z3756⟩,⟨Z856,Z1774,Z2680,Z4117⟩,⟨(R (R Z1051 u69 69) u93 93),(R u71 Z1991 71),Z2902,(R (R Z1051 u69 69) u93 93)⟩⟩,⟨⟨Z434,Z1379,Z2262,Z3546⟩,⟨(R u6 Z650 6),(R u96 Z1637 96),Z2479,Z3791⟩,⟨(R Z896 u66 66),(R (R Z1825 u44 44) u52 52),Z2696,Z4154⟩,⟨(R u7 Z1118 7),Z2039,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R u7 Z1118 7)⟩⟩,⟨⟨(R Z468 u66 66),Z1410,(R (R u45 Z2300 45) u61 61),Z3632⟩,⟨(R u71 Z720 71),Z1696,(R (R Z2563 u52 52) u58 58),Z3854⟩,⟨Z942,(R u117 Z1881 117),(R u117 Z2780 117),Z942⟩,⟨(R (R Z1184 u8 8) u32 32),(R u57 Z2072 57),(R u96 Z3310 96),(R (R Z1184 u8 8) u32 32)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R Z1293 u58 58),(R Z2169 u122 122),Z3376⟩,⟨(R Z521 u67 67),(R u62 (R u29 Z1488 29) 62),(R (R Z2380 u109 109) u126 126),Z3713⟩,⟨(R u1 Z800 1),(R Z1742 u66 66),(R (R Z2641 u113 113) u123 123),Z4024⟩,⟨Z998,(R u70 Z1951 70),(R Z2857 u127 127),Z998⟩⟩,⟨⟨(R u1 Z377 1),(R Z1347 u59 59),Z2250,Z3472⟩,⟨Z579,(R u96 Z1623 96),(R (R Z2456 u44 44) u64 64),Z3761⟩,⟨(R Z866 u2 2),Z1780,Z2684,Z4125⟩,⟨(R u6 Z1074 6),(R u71 Z1999 71),Z2909,(R u6 Z1074 6)⟩⟩,⟨⟨(R Z443 u2 2),Z1389,Z2266,Z3568⟩,⟨(R u70 Z670 70),(R u1 Z1647 1),Z2485,Z3823⟩,⟨Z905,Z1836,(R u125 (R u117 Z2728 117) 125),(R (R Z4166 u63 63) u127 127)⟩,⟨(R u7 Z1129 7),Z2045,(R (R Z3100 u122 122) u123 123),(R u7 Z1129 7)⟩⟩,⟨⟨Z480,(R u96 Z1414 96),(R u62 (R u45 Z2332 45) 62),Z3644⟩,⟨(R u71 Z730 71),Z1707,Z2580,Z3861⟩,⟨Z951,Z1905,(R u117 Z2786 117),Z951⟩,⟨(R u96 Z1200 96),(R u57 Z2080 57),Z3319,(R u96 Z1200 96)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z1317 u89 89) u122 122),(R (R Z2191 u44 44) u59 59),Z3384⟩,⟨Z528,(R u62 Z1500 62),(R u45 Z2386 45),Z3719⟩,⟨(R u65 Z821 65),Z1751,(R Z2645 u123 123),(R (R Z4047 u63 63) u127 127)⟩,⟨Z1002,(R u7 Z1967 7),(R (R Z2880 u52 52) u64 64),Z1002⟩⟩,⟨⟨(R u1 Z385 1),(R (R Z1370 u89 89) u123 123),Z2254,Z3508⟩,⟨(R u45 (R u29 Z596 29) 45),(R u96 Z1628 96),Z2464,Z3776⟩,⟨Z876,Z1789,Z2688,Z4140⟩,⟨(R u70 Z1095 70),Z2005,(R u57 Z2927 57),(R u70 Z1095 70)⟩⟩,⟨⟨Z451,(R u96 Z1402 96),Z2270,Z3574⟩,⟨(R u70 Z677 70),(R u1 Z1656 1),(R u57 Z2496 57),Z3828⟩,⟨Z916,Z1848,(R u117 (R Z2749 u113 113) 117),Z916⟩,⟨(R u71 Z1144 71),Z2054,(R u62 Z3178 62),(R u71 Z1144 71)⟩⟩,⟨⟨Z493,(R u96 Z1418 96),(R u62 (R u45 Z2339 45) 62),Z3656⟩,⟨(R (R Z760 u8 8) u32 32),(R Z1718 u2 2),(R (R Z2591 u113 113) u122 122),Z3866⟩,⟨(R Z975 u52 52),(R u6 Z1923 6),Z2806,(R Z975 u52 52)⟩,⟨(R Z1212 u72 72),Z2124,Z3328,(R Z1212 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470529 ok2470529)
