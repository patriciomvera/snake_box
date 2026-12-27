import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2471394 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 16577781943) (lf 286727) (lf 286727)) (node (lf 55528894341157) (lf 12080685108) (lf 55528894341157) (lf 55528894341157)) (lf 68723570860077) (lf 16980353243)) (node (node (lf 1695889) (lf 1157564759124410608) (lf 1695889) (lf 1695889)) (node (lf 8560118009301034107016) (lf 12214255633) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 6644392003) (lf 57731139264549)) (node (node (lf 47830836387863) (lf 3162411) (lf 47830836387863) (lf 47830836387863)) (node (lf 91882494582086001678942224) (lf 12214403126) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 7315497035) (lf 132506789404841)) (node (node (lf 14832345243) (lf 3309923) (lf 14832345243) (lf 14832345243)) (node (lf 9076653868811560468630) (lf 139654889193596) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6241820741) (lf 16175194319))) (node (node (node (lf 303109) (lf 8523833435) (lf 303109) (lf 303109)) (node (lf 8412526037914533249156) (lf 15436128358) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 851282596235411612) (lf 52232909938767)) (node (node (lf 1712273) (lf 3178761) (lf 1712273) (lf 1712273)) (node (lf 4094009387) (lf 16107044881) (lf 4094009387) (lf 4094009387)) (lf 55530505183301) (lf 1062977070778040516)) (node (node (lf 2214797335) (lf 3424567) (lf 2214797335) (lf 2214797335)) (node (lf 3959840787) (lf 131953878499386) (lf 3959840787) (lf 3959840787)) (lf 15906611405) (lf 16040878251)) (node (node (lf 4228112407) (lf 3285391) (lf 4228112407) (lf 4228112407)) (lf 66524279119897) (lf 5839052823) (lf 62129856946281))) (node (node (node (lf 40134926082057) (lf 139104060407996) (lf 40134926082057) (lf 40134926082057)) (node (lf 127004935774371) (lf 12080021511) (lf 127004935774371) (lf 127004935774371)) (lf 69823216705583) (lf 17248805085)) (node (node (lf 12013756563) (lf 3490067) (lf 12013756563) (lf 12013756563)) (node (lf 15906218149) (lf 125354526933016) (lf 15906218149) (lf 15906218149)) (lf 56630687899719) (lf 131407277777063)) (node (node (lf 50031738724379) (lf 3457347) (lf 50031738724379) (lf 50031738724379)) (node (lf 11363464596172608782356) (lf 126458065109076) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14966972619) (lf 13429788193594314162220)) (node (node (lf 2214846489) (lf 3375481) (lf 2214846489) (lf 2214846489)) (lf 1116994424628740248) (lf 52233044189267) (lf 132507192074417))) (node (node (node (lf 1679505) (lf 140203773386943) (lf 1679505) (lf 1679505)) (node (lf 89462576903014139050622984) (lf 15435874311) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 4228358193) (lf 6778806339)) (node (node (lf 99516339626131) (lf 3244321) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819243183) (lf 136350717116456) (lf 12819243183) (lf 12819243183)) (lf 1663051) (lf 66527500754985)) (node (node (lf 837756402579759250) (lf 3424597) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 31339772698647) (lf 138553095848026) (lf 31339772698647) (lf 31339772698647)) (lf 6107603027) (lf 139104127590605)) (node (node (lf 11208532131) (lf 3408255) (lf 11208532131) (lf 11208532131)) (lf 105015911276715) (lf 120410684874907) (lf 811091)))) (node (node (node (node (lf 1335429) (lf 141303956300009) (lf 1335429) (lf 1335429)) (node (lf 95119098552483) (lf 12483338298) (lf 95119098552483) (lf 95119098552483)) (lf 8389107765) (lf 121510733455517)) (node (node (lf 1433759) (lf 3219847) (lf 1433759) (lf 1433759)) (node (lf 11745468587) (lf 589841) (lf 11745468587) (lf 11745468587)) (lf 14161584323) (lf 13134568226422340206660)) (node (node (lf 47832447049751) (lf 3309867) (lf 47832447049751) (lf 47832447049751)) (node (lf 797232803100295312) (lf 125356540198966) (lf 797232803100295312) (lf 797232803100295312)) (lf 6241755205) (lf 136904835899561)) (node (node (lf 12684861589) (lf 3457381) (lf 12684861589) (lf 12684861589)) (lf 31339772813337) (lf 121510330785989) (lf 132507192058031))) (node (node (node (lf 1351813) (lf 68726792364093) (lf 1351813) (lf 1351813)) (node (lf 30239321546787) (lf 16644087928) (lf 30239321546787) (lf 30239321546787)) (lf 1135011022027194524) (lf 69825364451359)) (node (node (lf 3422724115) (lf 3195149) (lf 3422724115) (lf 3422724115)) (node (lf 7315267629) (lf 16912449553) (lf 7315267629) (lf 7315267629)) (lf 117111747289283) (lf 1062977070777794724)) (node (node (lf 84626873552489231146975240) (lf 3391803) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12148170899) (lf 14227767368) (lf 12148170899) (lf 12148170899)) (lf 5436465223) (lf 130857723052202)) (node (node (lf 10805829787) (lf 3408241) (lf 10805829787) (lf 10805829787)) (lf 101717107974313) (lf 5839167561) (lf 13577312605488510992464))) (node (node (node (lf 756683911430455428) (lf 69826438225983) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 100617059360931) (lf 12482723847) (lf 100617059360931) (lf 100617059360931)) (lf 105015911309487) (lf 17248805025)) (node (node (lf 29138736029715) (lf 3227925) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288719403) (lf 138548666662936) (lf 3288719403) (lf 3288719403)) (lf 98530627489893313900199942) (lf 8781695141208057757862)) (node (node (lf 10404224882845128286226) (lf 3211591) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103916265447603) (lf 139652204838996) (lf 103916265447603) (lf 103916265447603)) (lf 16040845519) (lf 16175177933)) (node (node (lf 10805829789) (lf 3473785) (lf 10805829789) (lf 10805829789)) (lf 94902964506261946789871642) (lf 104576584825608357357961242) (lf 141303419347153))) (node (node (node (lf 1417373) (lf 1153061708313116862) (lf 1417373) (lf 1417373)) (node (lf 89464347826477860678582280) (lf 16643981319) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 11806195463340117327904) (lf 13060754226330580041762)) (node (node (lf 117108525703317) (lf 3195173) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040452267) (lf 102266661453876) (lf 16040452267) (lf 16040452267)) (lf 113813212455107) (lf 62129454227497)) (node (node (lf 2214830107) (lf 3473751) (lf 2214830107) (lf 2214830107)) (node (lf 11437260579666835947558) (lf 136354743648356) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 5839151171) (lf 69826572574823)) (node (node (lf 11476983971) (lf 3539327) (lf 11476983971) (lf 11476983971)) (lf 855787295844221098) (lf 990912328639266970) (lf 2023651)))) (node (node (node (node (lf 1597575) (lf 140754200477928) (lf 1597575) (lf 1597575)) (node (lf 125905692565667) (lf 14228168788) (lf 125905692565667) (lf 125905692565667)) (lf 68723570810909) (lf 16980353237)) (node (node (lf 1187857) (lf 3293443) (lf 1187857) (lf 1187857)) (node (lf 102816082649251) (lf 704529) (lf 102816082649251) (lf 102816082649251)) (lf 15235342531) (lf 130307766132963)) (node (node (lf 100615985488019) (lf 3375413) (lf 100615985488019) (lf 100615985488019)) (node (lf 3691421747) (lf 138550679928886) (lf 3691421747) (lf 3691421747)) (lf 13758980293) (lf 1080992019110461608)) (node (node (lf 1302559) (lf 3424615) (lf 1302559) (lf 1302559)) (lf 8120639543) (lf 120960574963908) (lf 16040911055))) (node (node (node (lf 188423) (lf 14020088513050138345532) (lf 188423) (lf 188423)) (node (lf 56628540153895) (lf 17046741118) (lf 56628540153895) (lf 56628540153895)) (lf 4228341791) (lf 14967070927)) (node (node (lf 82814444134824463330082835) (lf 3326221) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879686315) (lf 92369177608216) (lf 11879686315) (lf 11879686315)) (lf 954875284410613892) (lf 56631493189671)) (node (node (lf 101715631349909) (lf 3350935) (lf 101715631349909) (lf 101715631349909)) (node (lf 12550824099) (lf 15435874376) (lf 12550824099) (lf 12550824099)) (lf 6375989319) (lf 68727060930661)) (node (node (lf 10671579287) (lf 3539313) (lf 10671579287) (lf 10671579287)) (lf 136901614297257) (lf 5839069209) (lf 13577312605488242360368))) (node (node (node (lf 368645) (lf 14093884496544365527102) (lf 368645) (lf 368645)) (node (lf 6715398561535624495238) (lf 14227767303) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200551866527) (lf 140752388325584)) (node (node (lf 29139004497941) (lf 3162395) (lf 29139004497941) (lf 29139004497941)) (node (lf 3154468903) (lf 102265856147496) (lf 3154468903) (lf 3154468903)) (lf 126457663250566) (lf 62129454243941)) (node (node (lf 120407194837147) (lf 3195211) (lf 120407194837147) (lf 120407194837147)) (node (lf 101716973625493) (lf 16107044950) (lf 101716973625493) (lf 101716973625493)) (lf 62127843434569) (lf 15906676909)) (node (node (lf 1335331) (lf 3375485) (lf 1335331) (lf 1335331)) (lf 94905178115550791936065562) (lf 122610379350219) (lf 9445818464107210014896))) (node (node (node (lf 253969) (lf 17249067261) (lf 253969) (lf 253969)) (node (lf 128104447402121) (lf 17046683655) (lf 128104447402121) (lf 128104447402121)) (lf 1441185969377509408) (lf 15369789603)) (node (node (lf 7822122132367603810436) (lf 3211559) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8781505959783715651750) (lf 119858847760436) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14698520779) (lf 66528037642313)) (node (node (lf 4093911069) (lf 3391835) (lf 4093911069) (lf 4093911069)) (node (lf 11437260579116744491030) (lf 136354877866086) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 14698586323) (lf 69826572574767)) (node (node (lf 8338730055520019054755) (lf 1187845) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 855786745484361882) (lf 68725718605901) (lf 1859763)))) (node (node (node (node (lf 873787397950718084) (lf 140754200363192) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229469349) (lf 14630821978) (lf 125906229469349) (lf 125906229469349)) (lf 139100906021037) (lf 139103053717709)) (node (node (lf 663569) (lf 3449251) (lf 663569) (lf 663569)) (node (lf 837765199746654370) (lf 15301640209) (lf 837765199746654370) (lf 837765199746654370)) (lf 1613893) (lf 130307766132933)) (node (node (lf 819742003734659206) (lf 3506485) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3959873587) (lf 12482953274) (lf 3959873587) (lf 3959873587)) (lf 14832771277) (lf 16040960203)) (node (node (lf 6375612447) (lf 3178861) (lf 6375612447) (lf 6375612447)) (lf 3825639449) (lf 120960574849172) (lf 140203773452495))) (node (node (node (lf 1237127) (lf 141304224522429) (lf 1237127) (lf 1237127)) (node (lf 88859811084653856798556166) (lf 10200743943) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 8523341879) (lf 17114587295)) (node (node (lf 14161191059) (lf 3260687) (lf 14161191059) (lf 14161191059)) (node (lf 11879686309) (lf 10201137176) (lf 11879686309) (lf 11879686309)) (lf 1026937276964839556) (lf 13208364209916567142438)) (node (node (lf 828750302635278472) (lf 3473729) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 33538661834789) (lf 17046683720) (lf 33538661834789) (lf 33538661834789)) (lf 14027448519) (lf 68727060930605)) (node (node (lf 14966579351) (lf 3473779) (lf 14966579351) (lf 14966579351)) (lf 136901614280857) (lf 8120868889) (lf 132507192107217))) (node (node (node (lf 630829) (lf 141304358887615) (lf 630829) (lf 630829)) (node (lf 8486322024707295297670) (lf 14630469639) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1144019321196298414) (lf 140752388227232)) (node (node (lf 83418980732527781374738436) (lf 3293467) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449468967) (lf 119858042454056) (lf 7449468967) (lf 7449468967)) (lf 5436416069) (lf 66528037642343)) (node (node (lf 102815008776339) (lf 3211601) (lf 102815008776339) (lf 102815008776339)) (node (lf 828761849185206420) (lf 125358956118106) (lf 828761849185206420) (lf 828761849185206420)) (lf 16174948557) (lf 132507057823949)) (node (node (lf 2886000675) (lf 3473789) (lf 2886000675) (lf 2886000675)) (lf 105016045559963) (lf 121510733373595) (lf 9445818463007429755056))) (node (node (node (lf 647199) (lf 141304224751857) (lf 647199) (lf 647199)) (node (lf 8560118009301034123428) (lf 11274616849) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5033730115) (lf 1859779)) (node (node (lf 1237015) (lf 3408169) (lf 1237015) (lf 1237015)) (node (lf 3288703017) (lf 136351522422836) (lf 3288703017) (lf 3288703017)) (lf 14698504387) (lf 132506789404901)) (node (node (lf 6241624093) (lf 3342685) (lf 6241624093) (lf 6241624093)) (node (lf 9076653869361651925158) (lf 138554572243056) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14698569875) (lf 13503584177088541343790)) (node (node (lf 55528894275619) (lf 10201636888) (lf 55528894275619) (lf 55528894275619)) (lf 8389107771) (lf 12839352759550854397980) (lf 16712130791))))) (node (node (node (node (node (lf 286739) (lf 1144050661371723958) (lf 286739) (lf 286739)) (node (lf 88253503491431971867082756) (lf 12214255621) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 68723570860061) (lf 14832853149)) (node (node (lf 1302663) (lf 3162371) (lf 1302663) (lf 1302663)) (node (lf 1400875) (lf 12215001142) (lf 1400875) (lf 1400875)) (lf 97322144410151951708749891) (lf 59930162520101)) (node (node (lf 47832447000599) (lf 3195179) (lf 47832447000599) (lf 47832447000599)) (node (lf 132503030849709) (lf 116560447045686) (lf 132503030849709) (lf 132503030849709)) (lf 5436448837) (lf 136904835915945)) (node (node (lf 10805813397) (lf 3375461) (lf 10805813397) (lf 10805813397)) (lf 1515577) (lf 6241820693) (lf 16175194287))) (node (node (node (lf 565253) (lf 8523833403) (lf 565253) (lf 565253)) (node (lf 8412526040113556504708) (lf 16107044869) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1135011022429913260) (lf 69825364451415)) (node (node (lf 1204243) (lf 3211529) (lf 1204243) (lf 1204243)) (node (lf 7315234859) (lf 16107315312) (lf 7315234859) (lf 7315234859)) (lf 55531042054213) (lf 1062977070778040484)) (node (node (lf 18143619751945) (lf 3473719) (lf 18143619751945) (lf 18143619751945)) (node (lf 12282405043) (lf 136351925076026) (lf 12282405043) (lf 12282405043)) (lf 8707854109071898132676) (lf 15235375275)) (node (node (lf 6375596055) (lf 3309935) (lf 6375596055) (lf 6375596055)) (lf 3825541145) (lf 52232641470487) (lf 62129856946225))) (node (node (node (lf 79790579942186610048679940) (lf 1153060608667254972) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 100617059377319) (lf 12080701492) (lf 100617059377319) (lf 100617059377319)) (lf 69823216705567) (lf 14967087265)) (node (node (lf 14161240211) (lf 3522835) (lf 14161240211) (lf 14161240211)) (node (lf 15906349229) (lf 126454038577176) (lf 15906349229) (lf 15906349229)) (lf 56630151012419) (lf 128108608413863)) (node (node (lf 50029859659795) (lf 3195205) (lf 50029859659795) (lf 50029859659795)) (node (lf 11363446580124630417428) (lf 131955623329876) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 16040714443) (lf 13429788191944442740780)) (node (node (lf 2214830105) (lf 3408249) (lf 2214830105) (lf 2214830105)) (lf 1116994424628641944) (lf 52233044189211) (lf 141303419363537))) (node (node (node (lf 1286277) (lf 1153061708850118878) (lf 1286277) (lf 1286277)) (node (lf 89464347826477860678582308) (lf 15436144742) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 4228325425) (lf 6778806307)) (node (node (lf 117108525670547) (lf 3277089) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040468655) (lf 138549740404776) (lf 16040468655) (lf 16040468655)) (lf 50033081278531) (lf 57731273269289)) (node (node (lf 981871590655615122) (lf 3359063) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 34638307680295) (lf 139652607492186) (lf 34638307680295) (lf 34638307680295)) (lf 5704933443) (lf 139104127590573)) (node (node (lf 11476967587) (lf 3441023) (lf 11476967587) (lf 11476967587)) (lf 105015911276699) (lf 999920078253867210) (lf 811059)))) (node (node (node (node (lf 1597573) (lf 141303956299961) (lf 1597573) (lf 1597573)) (node (lf 99517145063587) (lf 589829) (lf 99517145063587) (lf 99517145063587)) (lf 8389107757) (lf 139103053766861)) (node (node (lf 1695903) (lf 3227907) (lf 1695903) (lf 1695903)) (node (lf 102815948431523) (lf 1187912) (lf 102815948431523) (lf 102815948431523)) (lf 15235326147) (lf 13134568226422340206628)) (node (node (lf 84023517438318590189256710) (lf 3178801) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1080961229026328720) (lf 126456051843126) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 7315497029) (lf 136905372803241)) (node (node (lf 14832345237) (lf 3539301) (lf 14832345237) (lf 14832345237)) (lf 66524279136309) (lf 121510330785941) (lf 140203907735759))) (node (node (node (lf 1613957) (lf 1711436586065690716) (lf 1613957) (lf 1613957)) (node (lf 56627600613411) (lf 16912449541) (lf 56627600613411) (lf 56627600613411)) (lf 1564735) (lf 69825364418639)) (node (node (lf 5570207763) (lf 3244301) (lf 5570207763) (lf 5570207763)) (node (lf 4094009381) (lf 16912621692) (lf 4094009381) (lf 4094009381)) (lf 125907840311491) (lf 1892455)) (node (node (lf 88520954929301) (lf 3440955) (lf 88520954929301) (lf 88520954929301)) (node (lf 12550856883) (lf 704584) (lf 12550856883) (lf 12550856883)) (lf 6376005711) (lf 129757540335786)) (node (node (lf 10805829783) (lf 3441009) (lf 10805829783) (lf 10805829783)) (lf 101717107974297) (lf 8120885333) (lf 13577312605488510992432))) (node (node (node (lf 237585) (lf 1720444884832075870) (lf 237585) (lf 237585)) (node (lf 127005338427555) (lf 12483354682) (lf 127005338427555) (lf 127005338427555)) (lf 105015911309471) (lf 17248788689)) (node (node (lf 29139004465171) (lf 3277077) (lf 29139004465171) (lf 29139004465171)) (node (lf 3288719399) (lf 139648178307096) (lf 3288719399) (lf 3288719399)) (lf 127007486173379) (lf 9076843046387410583718)) (node (node (lf 10404368998033204142098) (lf 3424585) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103915996995733) (lf 14630469718) (lf 103915996995733) (lf 103915996995733)) (lf 8781650092566125297862) (lf 16175177901)) (node (node (lf 10805829785) (lf 3539321) (lf 10805829785) (lf 10805829785)) (lf 94905178124558541550665770) (lf 104576584816600607743361050) (lf 141303419314385))) (node (node (node (lf 1679517) (lf 1148553160883421374) (lf 1679517) (lf 1679517)) (node (lf 89464347826477860678565896) (lf 16644104312) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1441185969646010416) (lf 15504023779)) (node (node (lf 117110136316053) (lf 3227941) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819226791) (lf 12080185396) (lf 12819226791) (lf 12819226791)) (lf 13893214411) (lf 66527500738633)) (node (node (lf 1946378261) (lf 3490135) (lf 1946378261) (lf 1946378261)) (node (lf 11437260579666835947542) (lf 138553766936676) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 5839151123) (lf 62129856897103)) (node (node (lf 12013854883) (lf 1105925) (lf 12013854883) (lf 12013854883)) (lf 855787295844221082) (lf 999919527894007962) (lf 2023635)))) (node (node (node (node (lf 1335443) (lf 1153058410315186360) (lf 1335443) (lf 1335443)) (node (lf 125906229436579) (lf 704517) (lf 125906229436579) (lf 125906229436579)) (lf 103916399665325) (lf 14832803997)) (node (node (lf 139273) (lf 3326211) (lf 139273) (lf 139273)) (node (lf 11745452195) (lf 1187926) (lf 11745452195) (lf 11745452195)) (lf 14161633475) (lf 128108474425541)) (node (node (lf 711652314142883974) (lf 3391797) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3959857203) (lf 139650191573046) (lf 3959857203) (lf 3959857203)) (lf 14832738507) (lf 1117020816129425576)) (node (node (lf 2214846491) (lf 3457383) (lf 2214846491) (lf 2214846491)) (lf 31339772715033) (lf 120960574963860) (lf 16040911023))) (node (node (node (lf 319495) (lf 1711436585126035516) (lf 319495) (lf 319495)) (node (lf 56628540137507) (lf 1187847) (lf 56628540137507) (lf 56628540137507)) (lf 8523341883) (lf 17114587355)) (node (node (lf 10134659219) (lf 3162383) (lf 10134659219) (lf 10134659219)) (node (lf 11611234469) (lf 98966247473176) (lf 11611234469) (lf 11611234469)) (lf 1026932878448541828) (lf 13208364209916567371846)) (node (node (lf 720660063086346376) (lf 3375425) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12550824083) (lf 16107044936) (lf 12550824083) (lf 12550824083)) (lf 7449731143) (lf 62129722662989)) (node (node (lf 12819095707) (lf 3359091) (lf 12819095707) (lf 12819095707)) (lf 136901614297241) (lf 8120885273) (lf 13577312604388730732592))) (node (node (node (lf 630789) (lf 1720444884026638398) (lf 630789) (lf 630789)) (node (lf 8486285992611741450374) (lf 14228185172) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 140200551833775) (lf 122060556337312)) (node (node (lf 46732801155093) (lf 3195163) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243499) (lf 11274879016) (lf 4228243499) (lf 4228243499)) (lf 44535120453701) (lf 66527500755045)) (node (node (lf 102814874558611) (lf 3293515) (lf 102814874558611) (lf 102814874558611)) (node (lf 103915996881045) (lf 16643981398) (lf 103915996881045) (lf 103915996881045)) (lf 62127843418185) (lf 16980484301)) (node (node (lf 2617548835) (lf 3391869) (lf 2617548835) (lf 2617548835)) (lf 94905178124557991190806554) (lf 122610379350171) (lf 8892402629997261095088))) (node (node (node (lf 385041) (lf 141304358969585) (lf 385041) (lf 385041)) (node (lf 128105521160357) (lf 17046757502) (lf 128105521160357) (lf 128105521160357)) (lf 1441184869865881632) (lf 1892579)) (node (node (lf 7822230218758660702340) (lf 3227943) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1450033) (lf 125356405981236) (lf 1450033) (lf 1450033)) (lf 120410416439491) (lf 66528037642281)) (node (node (lf 6241394717) (lf 3440987) (lf 6241394717) (lf 6241394717)) (node (lf 105015777091763) (lf 138553901154406) (lf 105015777091763) (lf 105015777091763)) (lf 14295916739) (lf 69826438291535)) (node (node (lf 1351717) (lf 1089553) (lf 1351717) (lf 1351717)) (lf 1548349) (lf 68725718605853) (lf 1728691)))) (node (node (node (node (lf 1089541) (lf 8523849851) (lf 1089541) (lf 1089541)) (node (lf 125906229502117) (lf 15301640197) (lf 125906229502117) (lf 125906229502117)) (lf 139100906021021) (lf 139103053717661)) (node (node (lf 1187977) (lf 3482023) (lf 1187977) (lf 1187977)) (node (lf 1417261) (lf 15302008932) (lf 1417261) (lf 1417261)) (lf 55530236715075) (lf 130307766132901)) (node (node (lf 1253401) (lf 3522869) (lf 1253401) (lf 1253401)) (node (lf 3691405347) (lf 119859250413626) (lf 3691405347) (lf 3691405347)) (lf 15906513101) (lf 16040960171)) (node (node (lf 2080595991) (lf 3195245) (lf 2080595991) (lf 2080595991)) (lf 8120639541) (lf 5839151127) (lf 140203773452463))) (node (node (node (lf 1368199) (lf 140754468831452) (lf 1368199) (lf 1368199)) (node (lf 88859811120685952352403462) (lf 10201653272) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 8523341871) (lf 140202699612367)) (node (node (lf 10403111059) (lf 3293455) (lf 10403111059) (lf 10403111059)) (node (lf 12685025453) (lf 116558433779736) (lf 12685025453) (lf 12685025453)) (lf 1630279) (lf 13208364209366475784230)) (node (node (lf 828750302635262088) (lf 3522881) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 29140480991253) (lf 14227783764) (lf 29140480991253) (lf 29140480991253)) (lf 14966989007) (lf 68726792429645)) (node (node (lf 14966841503) (lf 3506547) (lf 14966841503) (lf 14966841503)) (lf 136901614182553) (lf 8120770585) (lf 132507192107185))) (node (node (node (lf 9887797121271134814212) (lf 141304358756543) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1384489) (lf 14630838362) (lf 1384489) (lf 1384489)) (lf 1144019321196298398) (lf 140752254009504)) (node (node (lf 86321931657363) (lf 3408159) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449600047) (lf 125355600674856) (lf 7449600047) (lf 7449600047)) (lf 44535120437257) (lf 62129454243913)) (node (node (lf 120407194820755) (lf 3342673) (lf 120407194820755) (lf 120407194820755)) (node (lf 846776247694688404) (lf 126458467762266) (lf 846776247694688404) (lf 846776247694688404)) (lf 1080978823360118928) (lf 132507057823917)) (node (node (lf 3422871587) (lf 3539325) (lf 3422871587) (lf 3422871587)) (lf 103916399648939) (lf 122610245066955) (lf 1007715))) (node (node (node (lf 9961593105864873607174) (lf 17249050873) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560081976655523119240) (lf 11275477032) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5570601027) (lf 1859747)) (node (node (lf 30238247673875) (lf 3424553) (lf 30238247673875) (lf 30238247673875)) (node (lf 62125695672361) (lf 138550545711156) (lf 62125695672361) (lf 62125695672361)) (lf 981897982156300482) (lf 136904835916005)) (node (node (lf 10805813403) (lf 3318163) (lf 10805813403) (lf 10805813403)) (node (lf 9076653869361651925142) (lf 139654083887216) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 981901281160872082) (lf 13503584176538181550126)) (node (node (lf 29140078370853) (lf 11274616837) (lf 29140078370853) (lf 29140078370853)) (lf 33539064504365) (lf 12839492372788570325020) (lf 16712130743))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 2039929) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88255274378863047984037892) (lf 12214902838) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4094074925) (lf 121510733455565)) (node (node (lf 1433735) (lf 3187075) (lf 1433735) (lf 1433735)) (node (lf 1342097980676988962) (lf 12482723857) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 13356277955) (lf 55531981545509)) (node (node (lf 30238650327059) (lf 3244331) (lf 30238650327059) (lf 30238650327059)) (node (lf 132503030849705) (lf 12214517814) (lf 132503030849705) (lf 132503030849705)) (lf 6241787981) (lf 136905372803301)) (node (node (lf 12684894365) (lf 3391845) (lf 12684894365) (lf 12684894365)) (lf 3825655861) (lf 51132995510293) (lf 140203907735783))) (node (node (node (lf 1122437) (lf 8255135803) (lf 1122437) (lf 1122437)) (node (lf 8412526040113757855876) (lf 16107217008) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1135011022429913244) (lf 52232909938719)) (node (node (lf 1543675923) (lf 3293449) (lf 1543675923) (lf 1543675923)) (node (lf 3288703013) (lf 16643981329) (lf 3288703013) (lf 3288703013)) (lf 55531042086981) (lf 1044961022799544484)) (node (node (lf 2214797333) (lf 3522871) (lf 2214797333) (lf 2214797333)) (node (lf 12550840499) (lf 138550948364346) (lf 12550840499) (lf 12550840499)) (lf 1695823) (lf 130857723248842)) (node (node (lf 6375858207) (lf 3342703) (lf 6375858207) (lf 6375858207)) (lf 8120639529) (lf 47834326425623) (lf 62129856913457))) (node (node (node (lf 79791760533807327459983364) (lf 2089087) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005338443943) (lf 12214255623) (lf 127005338443943) (lf 127005338443943)) (lf 69823216672815) (lf 17248805073)) (node (node (lf 7748434236364146507923) (lf 3178773) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8707709976289488486564) (lf 131951596797976) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56630687883331) (lf 9076870068535266394310)) (node (node (lf 50031738740763) (lf 3227973) (lf 50031738740763) (lf 50031738740763)) (node (lf 11363464594523139899412) (lf 136353669906516) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14966972615) (lf 16175177957)) (node (node (lf 10625473221738958618640) (lf 3424633) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1116994424494424216) (lf 51133398278171) (lf 141303419347177))) (node (node (node (lf 1417349) (lf 1153061708850118846) (lf 1417349) (lf 1417349)) (node (lf 89464347790445215167578120) (lf 16107044871) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 4094107697) (lf 6913024067)) (node (node (lf 117110136283283) (lf 3293473) (lf 117110136283283) (lf 117110136283283)) (node (lf 11745452199) (lf 139649252048936) (lf 11745452199) (lf 11745452199)) (lf 1486230763086635074) (lf 66528037642341)) (node (node (lf 981886983952621714) (lf 3408215) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 34638307581975) (lf 126459138850916) (lf 34638307581975) (lf 34638307581975)) (lf 5704933395) (lf 9298240007367613317292)) (node (node (lf 12013838499) (lf 3473791) (lf 12013838499) (lf 12013838499)) (lf 105015911211163) (lf 999920078253867162) (lf 679987)))) (node (node (node (node (lf 1204359) (lf 136905775456441) (lf 1204359) (lf 1204359)) (node (lf 125905424130211) (lf 1089608) (lf 125905424130211) (lf 125905424130211)) (lf 8389107741) (lf 139103053766813)) (node (node (lf 1695919) (lf 3260675) (lf 1695919) (lf 1695919)) (node (lf 11611234467) (lf 14227767313) (lf 11611234467) (lf 11611234467)) (lf 13624729795) (lf 13134550210374361710628)) (node (node (lf 100615582834835) (lf 3211569) (lf 100615582834835) (lf 100615582834835)) (node (lf 1080961229026295952) (lf 131953610063926) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 7315628109) (lf 1117024664621465828)) (node (node (lf 14832607389) (lf 3359079) (lf 14832607389) (lf 14832607389)) (lf 3825655849) (lf 117112149942421) (lf 140203907735727))) (node (node (node (lf 1105927) (lf 1711436586065690684) (lf 1105927) (lf 1105927)) (node (lf 30239724216359) (lf 16912523388) (lf 30239724216359) (lf 30239724216359)) (lf 4228341815) (lf 69825364418591)) (node (node (lf 1812127763) (lf 3260685) (lf 1812127763) (lf 1812127763)) (node (lf 7315234853) (lf 17046683665) (lf 7315234853) (lf 7315234853)) (lf 125908377182403) (lf 61029942616103)) (node (node (lf 84122774184073) (lf 3506491) (lf 84122774184073) (lf 84122774184073)) (node (lf 12282388643) (lf 14630469704) (lf 12282388643) (lf 12282388643)) (lf 7449747535) (lf 130857051963562)) (node (node (lf 12819112095) (lf 3457393) (lf 12819112095) (lf 12819112095)) (lf 136901614297269) (lf 5839167513) (lf 111225344864161882050265136))) (node (node (node (lf 368657) (lf 1720444884832075838) (lf 368657) (lf 368657)) (node (lf 127005875298467) (lf 589831) (lf 127005875298467) (lf 127005875298467)) (lf 140200551866551) (lf 14832771233)) (node (node (lf 46731190509587) (lf 3227927) (lf 46731190509587) (lf 46731190509587)) (node (lf 4228259887) (lf 98967321215016) (lf 4228259887) (lf 4228259887)) (lf 113263053914246) (lf 9076870067985174806694)) (node (node (lf 87421711769747) (lf 3457353) (lf 87421711769747) (lf 87421711769747)) (node (lf 103916265447589) (lf 15301640278) (lf 103916265447589) (lf 103916265447589)) (lf 1712209) (lf 16980484325)) (node (node (lf 10805813401) (lf 3187075) (lf 10805813401) (lf 10805813401)) (lf 94905178124558541550665754) (lf 104576584825607806998102042) (lf 141303419314353))) (node (node (node (lf 1679533) (lf 141304359002361) (lf 1679533) (lf 1679533)) (node (lf 128104447402149) (lf 16912449543) (lf 128104447402149) (lf 128104447402149)) (lf 1441185969646010400) (lf 1876195)) (node (node (lf 117110136348821) (lf 3309861) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040452263) (lf 116560312827956) (lf 16040452263) (lf 16040452263)) (lf 120410282221763) (lf 66527500738601)) (node (node (lf 6241361947) (lf 3211609) (lf 6241361947) (lf 6241361947)) (node (lf 11437233557518980268054) (lf 139653278580836) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 6107586627) (lf 62129856897071)) (node (node (lf 15235080355) (lf 1089543) (lf 15235080355) (lf 15235080355)) (lf 855787295844155546) (lf 1810525) (lf 2023603)))) (node (node (node (node (lf 1597587) (lf 140754200477880) (lf 1597587) (lf 1597587)) (node (lf 99517413531813) (lf 1089622) (lf 99517413531813) (lf 99517413531813)) (lf 103916399665309) (lf 16980353229)) (node (node (lf 270353) (lf 3350935) (lf 270353) (lf 270353)) (node (lf 12550791339) (lf 14630469649) (lf 12550791339) (lf 12550791339)) (lf 15235375299) (lf 128108474425509)) (node (node (lf 819738705199775878) (lf 3424565) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 3557187619) (lf 12482838586) (lf 3557187619) (lf 3557187619)) (lf 15906480331) (lf 1117024664621465768)) (node (node (lf 2214846487) (lf 3506535) (lf 2214846487) (lf 2214846487)) (lf 66524279136297) (lf 117112082825364) (lf 17114718415))) (node (node (node (lf 581639) (lf 141304224653533) (lf 581639) (lf 581639)) (node (lf 56628540203047) (lf 1105937) (lf 56628540203047) (lf 56628540203047)) (lf 4228309039) (lf 14967070879)) (node (node (lf 10403094675) (lf 3211535) (lf 10403094675) (lf 10403094675)) (node (lf 12684992683) (lf 100065759117336) (lf 12684992683) (lf 12684992683)) (lf 1026937276495052932) (lf 13208364209916567371814)) (node (node (lf 828750302635278484) (lf 3408193) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 6863008549520194945170) (lf 16643981384) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 7449862223) (lf 62129722662957)) (node (node (lf 14966579355) (lf 3391859) (lf 14966579355) (lf 14966579355)) (lf 101716973658265) (lf 8120868937) (lf 132507192107241))) (node (node (node (lf 368669) (lf 14093884496544365527102) (lf 368669) (lf 368669)) (node (lf 8486322021408760414342) (lf 704519) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 140200551833759) (lf 140752388325536)) (node (node (lf 46732801187861) (lf 3244315) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449468971) (lf 116559507521576) (lf 7449468971) (lf 7449468971)) (lf 40136939708425) (lf 57731273498697)) (node (node (lf 120407060603027) (lf 3342667) (lf 120407060603027) (lf 120407060603027)) (node (lf 846777897163571364) (lf 16912449622) (lf 846777897163571364) (lf 846777897163571364)) (lf 12396576851988690042896) (lf 16980484269)) (node (node (lf 2885984291) (lf 3416479) (lf 2885984291) (lf 2885984291)) (lf 105016045559987) (lf 121510733439179) (lf 9445818464107209818288))) (node (node (node (lf 647185) (lf 17249067257) (lf 647185) (lf 647185)) (node (lf 128104447385737) (lf 10200743953) (lf 128104447385737) (lf 128104447385737)) (lf 1597507) (lf 15504007363)) (node (node (lf 7822230220957683957892) (lf 3309863) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3288719401) (lf 126455917625396) (lf 3288719401) (lf 3288719401)) (lf 13893198019) (lf 62129453998121)) (node (node (lf 4093878293) (lf 3490139) (lf 4093878293) (lf 4093878293)) (node (lf 105015777091751) (lf 139653412798566) (lf 105015777091751) (lf 105015777091751)) (lf 14295916691) (lf 69826438291503)) (node (node (lf 29139809902627) (lf 1187973) (lf 29139809902627) (lf 29139809902627)) (lf 4094124085) (lf 68725718556749) (lf 135255098540210)))) (node (node (node (node (lf 73733) (lf 8389615707) (lf 73733) (lf 73733)) (node (lf 6641602578041397330052) (lf 15301910628) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139100905971885) (lf 9298154428528259072156)) (node (node (lf 1319057) (lf 3547567) (lf 1319057) (lf 1319057)) (node (lf 3288703019) (lf 15435874321) (lf 3288703019) (lf 3288703019)) (lf 55530505150531) (lf 128108474179749)) (node (node (lf 18143619768341) (lf 3359031) (lf 18143619768341) (lf 18143619768341)) (node (lf 3691405331) (lf 125356808634426) (lf 3691405331) (lf 3691405331)) (lf 14832738501) (lf 15906463915)) (node (node (lf 4228112411) (lf 3309933) (lf 4228112411) (lf 4228112411)) (lf 31339638497305) (lf 6376054855) (lf 9372026984762097385646))) (node (node (node (lf 1630343) (lf 140754468831420) (lf 1630343) (lf 1630343)) (node (lf 96218610196643) (lf 11274616839) (lf 96218610196643) (lf 96218610196643)) (lf 8523341855) (lf 140202699612319)) (node (node (lf 12013723795) (lf 3326223) (lf 12013723795) (lf 12013723795)) (node (lf 15906250925) (lf 10201251864) (lf 15906250925) (lf 15906250925)) (lf 56629748359235) (lf 128108608643239)) (node (node (lf 1269787) (lf 3547567) (lf 1269787) (lf 1269787)) (node (lf 33538930286629) (lf 119860995244116) (lf 33538930286629) (lf 33538930286629)) (lf 16040730831) (lf 68726792429613)) (node (node (lf 8191210140627843104918) (lf 3539315) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 833265998702641304) (lf 1549304248150851608) (lf 141303419363561))) (node (node (node (lf 1286289) (lf 140204310388927) (lf 1286289) (lf 1286289)) (node (lf 26940786663461) (lf 15301640199) (lf 26940786663461) (lf 26940786663461)) (lf 1144019321196232862) (lf 1859683)) (node (node (lf 99516071190675) (lf 3178785) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702699) (lf 126455112319016) (lf 11879702699) (lf 11879702699)) (lf 4899512329) (lf 62129454243881)) (node (node (lf 120409073901723) (lf 3375445) (lf 120409073901723) (lf 120409073901723)) (node (lf 846777897163456660) (lf 131956025983066) (lf 846777897163456660) (lf 846777897163456660)) (lf 1728595) (lf 139104396091597)) (node (node (lf 3422904355) (lf 3359103) (lf 3422904355) (lf 3422904355)) (lf 103916399648923) (lf 122610245066907) (lf 1007699))) (node (node (node (lf 1302673) (lf 17249050865) (lf 1302673) (lf 1302673)) (node (lf 8560118005452542083208) (lf 12080021521) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 6644342851) (lf 1876069)) (node (node (lf 47830433718291) (lf 3457321) (lf 47830433718291) (lf 47830433718291)) (node (lf 7583703085) (lf 139650057355316) (lf 7583703085) (lf 7583703085)) (lf 1679437) (lf 128108608659625)) (node (node (lf 10537361557) (lf 3342687) (lf 10537361557) (lf 10537361557)) (node (lf 9076626847213796245654) (lf 138555109113976) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1744981) (lf 16175194343)) (node (node (lf 55528357437477) (lf 11275378728) (lf 55528357437477) (lf 55528357437477)) (lf 33539064504349) (lf 14832853205) (lf 17114783975))))) (node (node (node (node (node (lf 1204357) (lf 206716307046456) (lf 1204357) (lf 1204357)) (node (lf 88255274414894044026257412) (lf 12482723845) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 4094074909) (lf 139103053766869)) (node (node (lf 1695879) (lf 3195139) (lf 1695879) (lf 1695879)) (node (lf 102816082665643) (lf 12483436602) (lf 102816082665643) (lf 102816082665643)) (lf 13624713411) (lf 59930430971941)) (node (node (lf 47832446984211) (lf 3260715) (lf 47832446984211) (lf 47832446984211)) (node (lf 132503030833321) (lf 119858981978166) (lf 132503030833321) (lf 132503030833321)) (lf 7315529805) (lf 132506789388457)) (node (node (lf 14832378013) (lf 3424613) (lf 14832378013) (lf 14832378013)) (lf 31339772813353) (lf 12544200348022960848916) (lf 132507192058063))) (node (node (node (lf 1220741) (lf 2072701) (lf 1220741) (lf 1220741)) (node (lf 1368103) (lf 16643981317) (lf 1368103) (lf 1368103)) (lf 1135011022429847708) (lf 69825364451407)) (node (node (lf 1812111379) (lf 3178765) (lf 1812111379) (lf 1812111379)) (node (lf 4094042157) (lf 16644186232) (lf 4094042157) (lf 4094042157)) (lf 97926090784102505085681668) (lf 1062975421309026468)) (node (node (lf 3825410069) (lf 3359035) (lf 3825410069) (lf 3825410069)) (node (lf 12148170915) (lf 139650460008506) (lf 12148170915) (lf 12148170915)) (lf 5436465227) (lf 130857723248810)) (node (node (lf 86441664369572614550798358) (lf 3375473) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 8120639513) (lf 12617996332616565440534) (lf 62129856716849))) (node (node (node (lf 684626317392527492) (lf 69827243663455) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 127005875314855) (lf 12214919222) (lf 127005875314855) (lf 127005875314855)) (lf 69823216672799) (lf 14966988961)) (node (node (lf 1220629) (lf 3195157) (lf 1220629) (lf 1220629)) (node (lf 1433647) (lf 136349643374616) (lf 1433647) (lf 1433647)) (lf 56630687948871) (lf 9076870068535266394278)) (node (node (lf 50031738707987) (lf 3342661) (lf 50031738707987) (lf 50031738707987)) (node (lf 11363464596172608667668) (lf 138552693194836) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 16040714439) (lf 16980517101)) (node (node (lf 88521357631641) (lf 3449251) (lf 88521357631641) (lf 88521357631641)) (lf 1531963) (lf 104576584825608357357961290) (lf 132507057856721))) (node (node (node (lf 1679493) (lf 1153061708849987774) (lf 1679493) (lf 1679493)) (node (lf 89464347826474012186542088) (lf 16107233392) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 4094042145) (lf 6913024035)) (node (node (lf 99516339658901) (lf 3178789) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226795) (lf 100067638165556) (lf 12819226795) (lf 12819226795)) (lf 1486237360290627659) (lf 62129454227529)) (node (node (lf 1286173) (lf 3424599) (lf 1286173) (lf 1286173)) (node (lf 93694038668630720082395158) (lf 131956697071716) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 6107619411) (lf 1957999)) (node (node (lf 15235063971) (lf 3506559) (lf 15235063971) (lf 15235063971)) (lf 102816351084699) (lf 999920078253801626) (lf 1666398938913718322)))) (node (node (node (node (lf 1335431) (lf 141303956185273) (lf 1335431) (lf 1335431)) (node (lf 99517413499043) (lf 14227767301) (lf 99517413499043) (lf 99517413499043)) (lf 68723570810925) (lf 14832804045)) (node (node (lf 927837191354318982) (lf 3285391) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12550774955) (lf 14228267092) (lf 12550774955) (lf 12550774955)) (lf 14161600707) (lf 13134568226422339960868)) (node (node (lf 100615985504407) (lf 3309873) (lf 100615985504407) (lf 100615985504407)) (node (lf 1466419) (lf 136351656640566) (lf 1466419) (lf 1466419)) (lf 14027432139) (lf 9150666052579048063144)) (node (node (lf 8117414157133615939732) (lf 3408231) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 3825655833) (lf 121510330671253) (lf 17114718439))) (node (node (node (lf 73735) (lf 1711436586065559612) (lf 73735) (lf 73735)) (node (lf 56628003282983) (lf 17046683653) (lf 56628003282983) (lf 56628003282983)) (lf 4228341807) (lf 12913148743045081579550)) (node (node (lf 5570256915) (lf 3293453) (lf 5570256915) (lf 5570256915)) (node (lf 7315365933) (lf 17046839422) (lf 7315365933) (lf 7315365933)) (lf 125908377247941) (lf 61029808365607)) (node (node (lf 101715094462613) (lf 3522875) (lf 101715094462613) (lf 101715094462613)) (node (lf 12282388627) (lf 15301640264) (lf 12282388627) (lf 12282388627)) (lf 7449731147) (lf 1941613)) (node (node (lf 14966595743) (lf 3482023) (lf 14966595743) (lf 14966595743)) (lf 101717107875993) (lf 8120885321) (lf 13577312605488510795824))) (node (node (node (lf 630801) (lf 1720444884831944766) (lf 630801) (lf 630801)) (node (lf 127005875364007) (lf 1105992) (lf 127005875364007) (lf 127005875364007)) (lf 140200551866543) (lf 17248788641)) (node (node (lf 46732801122323) (lf 3424537) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449485359) (lf 100066832859176) (lf 7449485359) (lf 7449485359)) (lf 126457193447558) (lf 1908841)) (node (node (lf 102815008792731) (lf 3162443) (lf 102815008792731) (lf 102815008792731)) (node (lf 103916265447573) (lf 15435874390) (lf 103916265447573) (lf 103916265447573)) (lf 62127843434573) (lf 15906676941)) (node (node (lf 725166411895472272) (lf 3219847) (lf 725166411895472272) (lf 725166411895472272)) (lf 94905178124558541550600218) (lf 122610379350227) (lf 9445818464107210014928))) (node (node (node (lf 918828892453732484) (lf 141304359002353) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104984289447) (lf 16912539772) (lf 128104984289447) (lf 128104984289447)) (lf 1441185969645944864) (lf 15369789635)) (node (node (lf 6641530511650192507012) (lf 3162407) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040583343) (lf 12080300084) (lf 16040583343) (lf 16040583343)) (lf 13758980291) (lf 57731139051561)) (node (node (lf 2214830101) (lf 3359067) (lf 2214830101) (lf 2214830101)) (node (lf 11437260579666835849238) (lf 131956831289446) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 6107586579) (lf 69826572574799)) (node (node (lf 12013887651) (lf 1106053) (lf 12013887651) (lf 12013887651)) (lf 846779546229620890) (lf 68725718605909) (lf 1859795)))) (node (node (node (node (lf 1597603) (lf 136905708339384) (lf 1597603) (lf 1597603)) (node (lf 125905692598437) (lf 14630469637) (lf 125905692598437) (lf 125905692598437)) (lf 139100906021045) (lf 16980353181)) (node (node (lf 401425) (lf 3416479) (lf 401425) (lf 401425)) (node (lf 12550758563) (lf 14630920282) (lf 12550758563) (lf 12550758563)) (lf 8338874188302428700867) (lf 130307497681093)) (node (node (lf 819742003801809030) (lf 3473717) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 3557187603) (lf 116560715481146) (lf 3557187603) (lf 3557187603)) (lf 14027432133) (lf 1117024664621449384)) (node (node (lf 4228128799) (lf 3539303) (lf 4228128799) (lf 4228128799)) (lf 3825639465) (lf 990909030104334484) (lf 17114718383))) (node (node (node (lf 1122439) (lf 141304224653501) (lf 1122439) (lf 1122439)) (node (lf 88858040197222780681601030) (lf 1187975) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 4228309023) (lf 17114587343)) (node (node (lf 12013707411) (lf 3244303) (lf 12013707411) (lf 12013707411)) (node (lf 15906218155) (lf 102264782405656) (lf 15906218155) (lf 15906218155)) (lf 8412670172895966150788) (lf 13208337187768711561254)) (node (node (lf 828746454143238280) (lf 3440961) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1482805) (lf 16912449608) (lf 1482805) (lf 1482805)) (lf 14027448523) (lf 68727060930637)) (node (node (lf 12819095703) (lf 3424627) (lf 12819095703) (lf 12819095703)) (lf 136901614280873) (lf 5704851481) (lf 141303419363565))) (node (node (node (lf 630813) (lf 141304358887647) (lf 630813) (lf 630813)) (node (lf 8486322024707362447494) (lf 1106006) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 860289795624386718) (lf 1153043565163184288)) (node (node (lf 83417800140907063963435012) (lf 3277083) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228243495) (lf 11274993704) (lf 4228243495) (lf 4228243495)) (lf 5436416071) (lf 57731273498665)) (node (node (lf 120409073885339) (lf 3178833) (lf 120409073885339) (lf 120409073885339)) (node (lf 846777897163571348) (lf 17046683734) (lf 846777897163571348) (lf 846777897163571348)) (lf 16174948559) (lf 139104396091621)) (node (node (lf 6644080675) (lf 3441021) (lf 6644080675) (lf 6644080675)) (lf 105016045559979) (lf 121510733439131) (lf 9445818464106941382832))) (node (node (node (lf 385055) (lf 17249067249) (lf 385055) (lf 385055)) (node (lf 6789194545579406164104) (lf 10201735192) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 4765294659) (lf 15504007331)) (node (node (lf 7822230220957885309060) (lf 3375401) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7583703087) (lf 131953475846196) (lf 7583703087) (lf 7583703087)) (lf 14698537163) (lf 66527500509225)) (node (node (lf 6241361941) (lf 3277149) (lf 6241361941) (lf 6241361941)) (node (lf 7010591510958326464662) (lf 136355548954736) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14698569923) (lf 13503521126143398363182)) (node (node (lf 55528088969251) (lf 10200743941) (lf 55528088969251) (lf 55528088969251)) (lf 4094124077) (lf 68725718556701) (lf 17114800375)))) (node (node (node (node (lf 172037) (lf 8389615675) (lf 172037) (lf 172037)) (node (lf 8412490009117514285188) (lf 15435874309) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 139100905971869) (lf 1826911)) (node (node (lf 1450129) (lf 3383707) (lf 1450129) (lf 1450129)) (node (lf 3020251173) (lf 15436226662) (lf 3020251173) (lf 3020251173)) (lf 55531042021443) (lf 130307497435301)) (node (node (lf 1677910037) (lf 3408183) (lf 1677910037) (lf 1677910037)) (node (lf 3959840803) (lf 126456320278586) (lf 3959840803) (lf 3959840803)) (lf 15906480325) (lf 16040878283)) (node (node (lf 6375596059) (lf 3342701) (lf 6375596059) (lf 6375596059)) (lf 66524279119913) (lf 6376054807) (lf 1974385))) (node (node (node (lf 1122313) (lf 140754468700348) (lf 1122313) (lf 1122313)) (node (lf 100616656707747) (lf 11275395112) (lf 100616656707747) (lf 100616656707747)) (lf 69823216705591) (lf 1144036915530023070)) (node (node (lf 14161207443) (lf 3424531) (lf 14161207443) (lf 14161207443)) (node (lf 12684992677) (lf 119856968712216) (lf 12684992677) (lf 12684992677)) (lf 56630151028807) (lf 135805726957799)) (node (node (lf 32437539397651) (lf 3391811) (lf 32437539397651) (lf 32437539397651)) (node (lf 11363464596172608782372) (lf 125358553464916) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 13893198023) (lf 13429734148748914294828)) (node (node (lf 1318945) (lf 3252619) (lf 1318945) (lf 1318945)) (lf 1116994424628740264) (lf 1794139) (lf 132507192074449))) (node (node (node (lf 1417361) (lf 140204310257855) (lf 1417361) (lf 1417361)) (node (lf 57727649128485) (lf 15301927012) (lf 57727649128485) (lf 57727649128485)) (lf 1144019320927797406) (lf 6913040483)) (node (node (lf 117108257235091) (lf 3211553) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702695) (lf 131952670539816) (lf 11879702695) (lf 11879702695)) (lf 99135754491495030974873608) (lf 66527500755017)) (node (node (lf 120409073868947) (lf 3391829) (lf 120409073868947) (lf 120409073868947)) (node (lf 1499191) (lf 136354072559706) (lf 1499191) (lf 1499191)) (lf 5839167571) (lf 139104396091565)) (node (node (lf 6644129827) (lf 3383707) (lf 6644129827) (lf 6644129827)) (lf 103916399583387) (lf 122610245001371) (lf 1007667))) (node (node (node (lf 1433745) (lf 17249018097) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034123400) (lf 12080783412) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5033746499) (lf 59930430972003)) (node (node (lf 30238650343447) (lf 3522857) (lf 30238650343447) (lf 30238650343447)) (node (lf 7583703081) (lf 102266795671606) (lf 7583703081) (lf 7583703081)) (lf 5167996997) (lf 136905372803303)) (node (node (lf 12684861595) (lf 3514795) (lf 12684861595) (lf 12684861595)) (node (lf 9076653869361651826838) (lf 139654620758136) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 51132995624981) (lf 17114734831)) (node (node (lf 55528894308389) (lf 12080021509) (lf 55528894308389) (lf 55528894308389)) (lf 68723570860085) (lf 14832853197) (lf 17114783927))))))
set_option maxRecDepth 524288 in
private def p2471394 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd0c489889711f2322440887f90fee287c5178c61846210e46304c8b8efe302a644c021003a1b3c6494365944e26144ff80f914260d9443d887f10ea28ac5118a2f191210ac21c84331406281c3fd8c8a86cb26144ff8cb513ee008400f83b30776202c4078a0313f60c441a189111226227c44b89b313ba23e449a8365145e33dc21c85a318c221343f3822704621d9c32e86c7143d0d96010801d10e6288c17f826106ca21b466e846a99ef10e44274c5d8042007411886e304cd259e4e3896692c7277c4b14985942632d44fb83b918ba261460e8a2e98bb0ee467a8814930b284c07c8c5d130a280a62eca130b3e008400e8439109e277444f88f7130633dc3678ced144631744fd8c939926099a67bccb513ee0ee440b8cf5984a33ce5078cf18b52282a612c7ed13e2006c0758c2506ae0afc1ac4ceb85fe09aa62ec6cf0e121c0c6758a1b143e0d9432f876918ba30fa677cc27130533b636786ff0e0a33a66748a1e99d71b3c38487031436287c61f87691312213444d89e499d330fc50d4ce7844e1ae2672c54d0cad338e3a3883a99c313043594cdf8cda1fd266ec4091455336e10c87070cda33663a286a2994f14ac653497d913a272a45ec97d112b01ec44a88bc997b1fec40a4c0387fe0f324c2c875145e21fc511887b14561fec0118021003a31f461683ad102e10ac11386cf18ca27ec1338c0311f2287c44b86fb130a32f266bc7f10e4d3356188834299a70eb440b4cb5996a284a668c4171081333e0af83f0999b1d6403748ff913a23fa665c773109523ee4e388fa999333144174c3f8046008461f4cc78eb21f62650c75d194133165d1891499871da4660c65f0d6532fe32f86b6997b286c398868e9977197c3b486d10d6932e612386c6996f0cac22683ea996b16c45054cb3994623e2658c2eb011d32be3828810995b1bfc4084cab875a2052654cca51269329e296884a994b27544894c9d993a212a651c9d5130932863af806e98972e7c3b48c4a923b24744ef8932993f22644e24c9d98922e7a64dc90b11a327344684c99938a271c49b4c978376117a64ac84f0a6a2132469c9cf11a5324e3678021003a08c41358a1f05fe1bfc5114c918e621b4460f4c8d991a2442647c76f1095323644f89dd109d322e195837a9913008400f8409068e24444898c89122923f647e846b113624e2632c6cf10ea28bc1238709143e286c5058c650982197c4f28bf30d6d322644f88971132277449a89d7109a11ac3d1882c990b18dc6424c878aae1f52642c79510c5320e4e48c8197e61ad263fc4af00dd31f63fd8323075a0dea63dc3f9105d31e644d88fc98ef1f9c48889df136531d6254859098e71d8c0374c719222227c4ee884a98df1e144324c6d905e31ae4e18c6993aa274a633cc471221300e010801d075a205c40a86cf18ca099c60189dc98cb21fc42687691445318e439881098c3008400f831106860da462fcbb9122131764c286b5112e263a61ecc3d11f9316e3b386c698af15c462b4c5989f217aa62bc5fd0bc9315644e891a98a7227c4ee884c98a3270c4ea89130685257e4ea895e989f0edc40b4c4d97d6245a625c84d18932704623c9df13b931163988a1a9887309c4e04c41938a271c4d5488f911e052a61fc65f0d1930f64d789c8987722144808284987321d443d8a2f103628aa479c9bf11e530de3be86c6986b0f2c493c89f124d30ce4f889eb089611240474c318042007c1a14c2f8df620425fdc74d107922d603d88b5111322244818284920f2fec489488f91ae223c4838284985b0c8c3fd83ad06f930ae43f881098530c4c1ff833e984f277c4c64c258fda1fac2c9859506ae0634611c51d00dd3086251868c983f197c3454c1d8fee21d440a4c018a26300260dc31113ba278c44f8899122224cc490834108da04741b54c198d4a1a8c28f875b00dd305e35286a30a3e12c2606c547181930563cd8547011d304e14b872c9823090438186ca981f1fe43fa4c0d85de023a605c7f710e6218a604c5150bd1301e1c286d10fb60bfc11881ff0d6a3016131898d1807277c47b4c018a2a20ea1eec7f307ba17925ffc6710fe92ff64c28bfb93aa270a5fcc109020e2eaa5fbc3690d6a2fd64918bf3935e264a5f8c1f30d4d02f605e87f497df0fac0dd85e497db057c2f24beb913626225f4c10306d52f9e118836897cb14843924be3912e244c1a04be18e4221925efc7fd17bb19cc3fa4bdb8d4e1a84384821c97b31b3c4084bc1800a08045e04bd78c1601ba5eac41b17692f4e393872d058614540374bd1893216525e7c2eb03e12f3611381f303e12f2e45a88a980b622244544bc9910a033c5e3c88300092f1633c84f90e552f0e0028bc180b6220c4e688a6977f27344414bbd86d22eee4e08bb993be24725dbc6e50d152ed63aa875300dd2ece27b863b0bc52ec621f884c975f1cc45d6c40910592eae11982351753001403d8887139e22d25d3c8b500f52e964158ba39132275a5d0c48b090e1c925cfc6d9100d2e7612386ca97371b944034b9981ca16525cbc4ad0b292e561058358972703ac2ca4b9195ea1b6457b4b8f874a2b3a5c6cb410db22d0a5c5c0ed01d601bc53b8b89871e2a0a5c3cb010b5e2c125c2c39107362b9a5c1cb8316d22dc43688b7697072e0c5b286d916cd2e0e36986e516dd) (q (ReplayFast.packedGroup 6 0x36ee37e86a09b571f8c1b448b7916e01ea6d4c77f10d1358e37c86a097c31ff43c78862977f24d42364a338fe613e45e283e70bd5226e43a889691330a5c1f848979b5a2a9a048c64101222a0c44b8dad19562a9a44bc091150636a46d68aa70fee36ac02f805d14fe10a444b8a87196e0cac22685d31ab619043fa8be107d1225e6d58aab081202445418da91b5a2a9c3fb889b154617b463d831313a6275c44b8899126a2454320881507060ecc1d8834114ee29ec17f812508e50246320809093e3027404d83b91b2d227e3ed86b6812317b430f8d63152636ac5558dad154e36a43fb889b154620541c18dbb14ee33c41dd8a7f14f6102418882ff0bfa2a5c40e882f13a2274c4eb889f112e22644b789b3126a24542358473067e0d042b38a3313e202442e485c70fce067424081d702d2029c0028bbf038936ee54985b1151536ce39786a29b63207c1ff882e9b5b36c4549489b8c82226a63dc81f18f5226e6d58aab1b522a4c2f680a1013e017c02e889b15061ffc6d88aa71b5a1b3c37f87050e162a7c54d8a7b0cbe36ec6d989d71132261c3bf88650faa113439784271b0e1a2c53f81f31a7136ee6d58aab081232ac53f4dad8142027c6d6489b8bda2a4c6d48dab113636e66d88aa691371dfc3fb8aab0142027c3eb87d50d9e1bfc382870b0e5e2a7c54d8a7b151608c432f838d0982219435b842b131a264c44f889b13a2248c4158db78fbe0da26d9c0a1013e36cc4194db58efe21926d9c72f0efe1f526d8c5af151536be44b89d3105536b63bf87d69b5718446b14bbf977e23726d4cd63010201f42fe863e938b2e6c39889c49a53197c6944da7984e27426d2c82f03fe368e4ed8c55067d36864ee8d9f93be269a6cec79d0e49366e5418aaf103601fc03e845f19ee277444f89d1105e0fcc20483f914fe2a1c6ccc32507d5365e075813a9b2b31744174d93905631744254d91938a201a6c7c76917ba2a7a6c6c311067d2f460638bd09b1710ac3d5876710c936261df80eb0785361e0ff8c1e8e431c841f84d8584ba1eaa6c1c673153d360637d879c9aff1cbc3444d7d84621ad26bdc43919ee35e61b48d7793c624864e389209aeb278c6b9c9c7132135c60ff833f189a30826b7c6730e4935b6191866b0fe935ae1f9882e9ad307fc1a34d678462359617f82689ac72a3c6aecd5d152535863c788649abf16ac5494cab8ff632aa6aec5a91515356e03e805d1ab3030c0b14d5780fa28dc05f81129aab125427d4d5380fe01f420b8cab08ad354617f87aa9a9f027c04d83b11a1935362bc81609a970ec41be4d4987e621026a3c3b7102535165fe868a9a8709343664d418c0220fa69fc86f107934f6437883a927727a4236889d913a24ea69dc31906d52e8e5d189869a730eb419183549a6f130435b4d358ece1ad2699c4a10d1134c62b488849a5f040c696c42d06d534ae39788409a5308c435b4d2797760daa692c00511e2221e4e7888697972f2c03d4d2386220daa690c3f508d9347e1cd831307ea0cfa5d2c1f30e5e307a453c8a700b527165d289c4978f128c3444885910a2f1a68ec409105d346e06983409a3301ec3bb88bb12f6268a68bc7f5092634242ea883a9a2b31343454851886621424a7c9cd129d10962438511096d108e21280690845344e2b885e49a2320fc41e861b1941343e40d882f13a2227c4ee8bb0998f15646634d0d848e09fa685c78904961b1a684cc0109f5341e28e84b09a0b1b8c36b8b2e9a07147425b4cfb99f6340c56986e9165d340e37a86e715b533ee67d8b669a031b3c014802b141a1b8c3778cff9442287467ec66b0d4933ee59986ef15bd33d667a8b310dde2b7267ac6d50dae2b4a5ebc60d17ad32d63be86c492fb2724403491b923625f44034c89904233da630c2e30f9d25364d7894c98731e143634989857e01ba489c65d044e1b1a1b2ccb513ee289c1b28913070630e440a87ed0ff61fdc5018a2f1046206c5038a2b19120e144ff491386ca1f7c3ed8a27196a27dc010801f1872244c3f687fb0ff21fdc5018a13143e28bc411881b140e28ac64489ff0686244448b889f113626344c48c6110321b3c6768a2314161da46704c61877631844fd4c8993e2006c1dc8417107e20f41ab818b1769244e3ef8021003e204467889ff0686244c44b881511f20ecc1dd8a03191227ea678c3b91029314e1dc88129873289c61c8364984b19cc3624365944e0d94612838319e21b3c67d87fb0ff2280c5098a1f06c233d44ff838713f61c246298a1a99eb284c65a8cf513ed33ee1c1881499f3089c1be4cf187062062612c365144e309467887fb070a280a678cc930d9e0e5c4fd87090e061c2c50d8a1f144630fc4c3889913ae2ebc43d8a2a99bb31744154c938706205a62ecc4713a130961b28383196a27dc4ff8c5d184a31965078cf1142531764ff8365144e284c1c18817196a27dc07c89f113d6006c62e8a0318fa30b42158c651416012409b80eb0b52283a632c22718c931763678361071a27ec38487031436287c629ca0b0cbe130461f8cef0d6d26163b48c5286cb289c1b2898513fe32d44fb8021003e324c66e87fb0ff2280c50f83110686244c48b8897113623e44c488190d9e30fc50d8709141631744fd4cdd996a27dc4c289ff102a324e010801f07660eec50189fb0622) (ReplayFast.packedGroup 6 0x381a428c82310a131be3fe8c6e9c2300f47084e1b865a386a710c8011d2535b64008e209a1720046b64c158cee342a608c03d1829042e018810a8603025c18041c5812a071206cc01f01b12ec64118bb0840f008410342038042080a102c021040908e60198238846f00cc11b423b806608ea264c0350991129e01184a68aab02642aa40458cee304200ec01d0089010e00e804281af007c06b4e9b90362eb274cc81b1099393e1598e4e9d2b027c74a4d078056341a6a7c7031a9d340e0158d02899b00f426644cf807a133a268c03d09a112d601584b4809300dc024455b8142156a077c02701dd03ce01380f281e3009c07840f5804e03d2184c09f06110c3604f830c839f02740e74047806e011a606c03d1819044e01c8112822f00e408b41158072045212bc03b04ad094601d8250823300e408c44b1805612c207bc02701ed0c2e04f830a844b00a411242558076095212cc03b04b1094e01d8252896f00ac25b44b3805612ca25cc02b0971088e0148222843f00a410f42218052088210ec029043939460138e50884b00ac21248838cbe19943338005040a220c4e688e69d2f1f8c18d82030d153a56158830a9d270cac7104e918cda1d3c3514e8f80da10a2746c4f70bc53a2e38588189d1336844264e878a9214ec3eb4e858fa214f43ec44d389a61ea2741c4f70ce61e443924e818e06205a73fc709102d39f61c48be89cf70cfc48ac9c7122939e63118b3c9cef06d41f54e758ace2cea739c7490e9601ba738cbb5107939be14783e8916722cc03d4e6d89d61c92735c51d0d4d39a6208882e9ccf0b6c16c83689ccb034420883409cc705dc1a048af80b625ec4574e618fe60faa72fc72f0d4d39763e8851b0fad396e40d882c9cb3197c59f4887910e001272bccd707d125164df89449cab0fcc1f44e53818e0d024a1c9cf1285394605a817d01e9393e0f182229c9b07ac0f483e89c971cbc724c66d0d45391e0818aba9c8b1fe440b49d393aa274c4164e4385660fa2720c78f10d538fe3b3886a9c7b08cc33386b49c770a5c1f44e39967616cc55d4e378e12204a6cfc7311c5d26366cf898c9c6b16c45944e33967616bc5944e318ace2cf2717c7ab105a38b663489a89c570fc41f4817f17a538a639787b29c4f1d343934e258e5e1c9a666c75b1999388e345868f0cc2129a710c24706f126464e389910d69387e3748d509c3b0c6421f83cc9c3709341c0445b8ae2181c41f8d1308b3178c161817f180201ba1bfc45b011211621bbc37f0fda0dda65cc801197138662238e178c5a213a70ac7df0fc637444264db78d72264e4c88993138e26bc4f189231b6e21326acc32b0fea0fa41f7844b1ab1384e26685390a8e1f4a708c44b1819383e483833e9c1b186c30c806e9c17185430b806e9c1301ac03684209c0f1b4c4038c430d6d38161ac8355031203c260bcc171c0700ac3524e01871a37fe18c8dfd885a0da26fdc70b1a8d26d64da87e69bf308343514cb1807632c26fbc78d089e21926fac027005616526f8c31306222bfa6c3c1ff1be2361a6f9ca6b011d22ce4e688b29be3313419f4cef8d6633bc3444def804e00ac2cb4ded86260cfa6f5c44d0701318e3fb8c629bd3206c4154de785fe1eca6f2c5ed18f5378e36886889bbf1fdc43143d595162a4c6ef83d492c3271c4b04de187ce1fd26efc5fd0b522a3a4c3c9c7130d233e4e388ce9ba337444f24ddd887237626edc7230bd537661888d1d070a374a6ebc705102d375640d87311986369c415494b938e252a6e9c9d712420daa693c3110716349a492c93d124937465f986b29b9f1c8c1f840c181820582519c74d1465373619187f4978f197c3988bc69b5f1d9c3934d5f931e1cc46d743d58122028404e805d00c20f54547861d1b86357c5534d539892212a656cd53109d2a5e3fc8cac87ab18441ea49dd9aea212a1eac3d5152e0244050809d0bda19646d68aa71526159c555881d1536017c030887f10ea2a8c3b28aaf0e62188c41589d113be25bc4ee85c7109613843b387691ade2a7a6e5c2410d8d36e663d8d9b98d6201a6c7c7671099356e21583789aaf0c9466f489b8656337a1eac0910142027432c83d511362aba1eaca970122028404e805d00c20f5432c861d0bda356c1f98a930c4621142b38aab103a017c02e882f13a2277c4b789dd0b92213c425813d08562a2c2d78aa710fe2a8c21384291b360cac4f887fb18fa355c6c74d5b95262a5c31188450ace0244050809d00ba01841ea86590c3a2aac40e85ed1ab627844ea89d312e2172409e8d9b18f62a1c1958d1d14fe36e43fd83ad102e0d5c1aa858b0d2a1fd26adc845152e2aac40e807d00ba0204030884f109633dc21584330ece2a0c543832b07d6058c6ad801509f619b439287f50e8a1fec4404d539892201a1eaca8b07aa2a9c30885b5151d0f561ea8d529b9327943d889ad935e26b26e1c87b0cb1354e03f805f13ea0204030874d0cda1c9c39284fb002e121c24982990d422f6c19284170fea202441e43d5812201fc0408dc30cda3724553874d07aa1e743fc86fb1a2f21ec40843d580be0174040886d0fee20f44338d5308420f5c1ea8d170e5537263088d5f151d371e19487f49b8b13ec3954dc38122028404e887d0cb1370633582190dfa1a926dfc433109936f600980170af5))) (q (q (ReplayFast.packedGroup 6 0x3dfe65483409efb19ec7bdc28d0e4d3de60818ab0997b0e0c1c28cbd159d3dde18983fd1eeb03541a04f738022003401d4f3d8d4a1a840f08f3c9ee3234c481828507a2029c0a54f6f92062e9a7b4c66b0e8a3da27b6c66d0ea21a9a7b5c66b1ed31be43514f678e9a2db248dc1ff0dda246c6f64f658312164a7b1c1ff0d1d3d861a08f5b818e164a22cc83f107611642f24ec59eb60f3222dc607107e20ec16185711bde116c7af818900de30042f480b51d893d7e2b886070b253d76332866717513d6e49789e89eb31d343534f57873e0fee18983fa9eab317c5214f538ade222a656c433074a32b27a8c83d107e3d3e30d8bb49e9b1d0402d899e9e972a745308bca9e9307fc5e84f478dee2cba5e8cca3194a1a345e883429e8b15b44b74f43845e08ac5d44d539aa6201a7a0c39b100d3cfe35286a11e7b0b0410e4f3b95c23cac5bb4f3985fe11aa1fdc3fb1e6f07ec19f4f338e9a3ccc706883a9e6b15bc2b6814517513cce3b1866d107a0afc15a86a70e4e1cac25685431a113cc6128801703c2305a797c89d13d13cb6336874d0d4620ec41e82bf1c193cae17f839708d53ca637d8b309e4f232446a4f25887e0daa791c38506813c864b789e110953c7e2a384cc9e3b19ac37d87f90d893c6e07485989e3315cc25684969e2f19ac3504f15888611045e54f138fe20dea788c0d9111a232a787c3191ded3c363fd83b310293c2e0a38bc29e1302b42e64f079222290a782c2ff14593c0e189896e9e031fdc4334eef9dde052277fc823104a2d8a77ec52f174d233646688b69df7089c1344ef99d823bde4b789e09deb197c4b74ef392de197c5a74c8184623202778c78f169d32362198c8d14853bbe4698ba69ddb0e941cd8acc9dd73bac1ca839f15cd3bae566838b159d290e1fa8a429dd3208c4108b1a9dcf208c7614ee586320da2771c2890e513b8621683f908d53b7e14b8e2a9dbb06d40b14edb96da1bb45724ed9999a01bc76bc4af0d4d3b5617482ed03e13b4e12586cc9da30a5c73987269d9f39cc3924ecd811a1504765c72d146e0a62764c5450a82125a761cec31d8f10cc4274ec5836a0582761ccf715fd380e0148e029d8310fc4274d2996da2b945ba8d2916253afe014802706b13af633d83270fe93aee3de87c50e493ae640f881b164d3ade2b98eb58cf21fd2759c1b902253ac60dc81189d5f19d4362404981360122756ceab159e0e3c5584eab87460e3455a4ea99612297c5734ea7957e040c5834ea58cf219ec00c4ea38b2a062c2c84ea1865215d43fa4a53812218145294e9f903a207c58d4e9d85621c9a74bc487095229ca527c0130652293a74ac73115e5393e1ff881f0e62297c662882c9c3701ac0b04d878052009c1ae4cc3807a00ec36645a58cbe08c44b786b70b4a0db2539c725146e1d9251ac1e3146929be379880694d72acc533c3b315cd298e33687270d4607bc51a4a5f83fe30a252dc6d115b9295e58483b31581294e2e88609146e01ba527c0e514970d641ab82bf043d291e2b884f909e21744259859094870c4c1cb81ff067d28fe216838d08d528ee27c8496946f1c9415b872c946b0acc10e4a2d863210b41c6823106d2247648e846a943307f460f49f586223a5a4f7c6d71b0d27ae3688cc28033289400c49cd942a27324e3ca11138d26fe50289be937b28b44de49bb945226ea4dcca31137126de50689b6936b28044da49b393f226ca4d7ca21135d268650e89a0933727f44cd4981941226024bfca1912fd277e4008e1a808b1fe4022408f93ea023a4bdc9f512f525d64f98974806f009401b402d93da00b2498c01b126127560148e4e939f0b7474a4049804a0122023c025008d0076049801c8087024c021401d805e0072021c02f0085023e4f7808e80230044047400f801e023a006c00d011d00665338018939b295c00c49c794a600624dfca47003126f65378018937729ac00c49b994e600624dbca4f003126d65218018936728ec00c49af94c600624d0ca5f0031266e51f80189303292c00c497f94b600624bdca37003125d651a8018810b021400c40838106006201ec03d003100ee01d8018806f00dc00c402d805a0062498c9eb0031021e0438018807300e400c405b9262016a002c931000901ee4bd807a912325ec448495392f6254a472c97b11c922964bd88a491b325ec46c48ad934222b2449c9a1112522364d0888c911726fc44548eb937e23aa466c9bf119923264df88c892e3273c4cd4951939e2542481c9cf120523a64e788e8918f273c4634901939a2402477c9cd11dd230e4e388c28163271c058496f93aa26d245dc9d5117525ae4ea89709253275449448c193be230249ec9df12dd22e649e88b8925f24f449748b192fe22c24a0c97f12e924fe4bf896a890726bc24147e7937a1f9a46dc9bb0fcd230e4db87e6918326cc3f348bf93721f9a334c9810cd1120e4a08482917724fc24141a791b6069a058c8bf016122e646180b091632304058407b917601ea456c8b900f5016e458805a915722ac02d4893915a016a002c893000922464488004911b2234002488b91160012749c6d90dbe2cca609c67b182537563688dd498370e2460d4d718dde35c2677c65f19dd2fe60188bf8975700cc5d54e13807a384a5e3c6db178d2e2e0138b8a910700844414e078cbe) (ReplayFast.packedGroup 6 0x187c43d83c7210e2b64830c62315ad414e17b846a9a370e6468d4cbd90f632f456b8adf07ea10cc4118313109e278449483cd079627a444e89e3122a21ec51e83411bda11b423580c702d6029c0ea829f037e064c17b8f7115aa157c06988c3156207144418f0d11ba2b3c47782391af53dc643d86110b32196c32a853b0a2e156a4c2c8e510460c4c830898514da2aa45bc843307ea0e5c8294985a11a21ec30f83c7210e0e5c4c28f6f994a24d483149859ee221ec4c28f6f14862d327b7c6290c4e0fec43d8823062630bc21983f520a237b449a893303ea24a462383cb20f621343b4828514c22a747b749859046413c2199051185e24cc4c28b5a9ee3208c189862d0c56188c52c8a9508660fd41cb9051126e24d449989151252311c6f6834107f60f3483d81f502d63dc2846c87b0c3e0f1c843908b96ba42263118b50a10f180432a883b107e06141618420917b15c42fe85928c5f22f43174c2f8ff230ba830c8e520c241745bc5085891a420e29f84cca0c3418482ec39720b9418643d882306260f1c21983f5072e32344278b6713c627a448a8921113a37b41a0846b04ba3b945868a2515463c3456280d31686116c7994f3b8c1e12ca472c82306263cec5718a79147a2b8456f8eed08660fd4472884f20f6213464a87670ed22b74339906115b61d343938ad305061bc4466c3cb119a201a830c3f506262e6c4e18ca51252347c1e583cd03f2080483048e587ea0c4c4f189e113d2245464f8929113a347c1a08b9b07960f3423681d5053e05ac0c98125040a071447288ec9e770e5c41183131e75414e8299050a1032fac45f507f83fe099a83ec099012e1ec283dc82308821dc44264c738ec231ca83ccf9503fe2a6283bc1830cb541c62da8b2ea0df19b48384091812241ba83ac0270056284430885988123027405080910cb541ce59985af16ed41c6014802b1eb141be04e80a10cb141b6308883ea0d722cc450c8a1003941a62aa805b12b53ec618983fd1f612f265e488a6a0cf12943998f62a0bf2d0c2d58b509e77416c82f906714d22a942198f3aa0cf29bc4e59065913a418e2199050a0c3067c45a505f872e208c1898b7714ca2a84599843307ea1bdc40389c3138232944948c4707f6409468f505b872e416c82ec82308664144797884ea0b7208c5bb8b330dee32b282ccb550b5e2cda82bc4f10ab541565aa8b370b5e2df279dcf3b07ea414e49b8935126624544948c4707f637b4812c3cd204a0f2a828c3f51e71413e5218b58a09b16cc5a84f3b87ea3cea825c7f90dfe205a7f7c32d1fdd412620090478e7220b26c2ccbb0e62361460f5045859e0b641345043855a20b2820c5ed1a9140fe1188ee48457199c11586b4a07b4004393503b8b2240e624390378a2212ca81ac943115207f47114f7b8fd23dea819c6070b2139ae3368e6b0cda1a9c35187bd174212c2818c0c70b2d40be16682689fef3fdc0e2502d91ae24243368bc50e5613c480f81f3068a033c2bf814b118601dc815c1df050940a648a8340a04f07fc7d78fa09f7b22bc48483ff06263ef2812cc95109a07d40cf82d51169408e28885e8a04331a448f501f89621a9a80eccc51b61406e1ce8d1a9f9b33141a04fbd98523f347de4dd18ee612fc6e88ccaa0171ce4398900b1151406617d87390f55405e00f80210689405636786dd201a205a809c9670b4d404614187670ee20a1448488af1f162a72807c99d0e7d40363fc87fb1615402e50d86fb143d3f460638fd0a01310cc795c3f51e553fe67fc85e2a00f1d1435050058d4e400e51a872aa00328d43514fff8cba1ad27fec579065e1fd27fdc56716a52ffe1968bfe9ff306d42f44ff7915a238a7fac32d1fe719ec3fa4ff1849e1b327f7c24906f130965b2880118493fb60be80b501dd3fae0be85969fd324a449a4bbb8dc208c44038bbb1dc93f961898fe49f7b3ef41e84fe78e9a21027f2c3fd1cc53f8e28688a89fc300041424fdf880220b415183ca94331cf450c4f2586323c927eec3cb079e0c840a54bbd8dc208c45de88069fb729fc0068011001e26d2531ca630fe93f667868abe9faf13843964fd598ba213a7e9cb410ed22d0a0cdc19b015a052a7e8c5ed0b253f3e32f86d70d193f360ce8fb49f970b4c1424fc986260ffc6d8882d0a1a30d42fc816d02ee0f341a08fc7922a24aa2fcc5f9112625da7e2c00f13353f0e00789ba986b0c4c61a4fc183aa0a7c1424fbf974620b27dec1f505093dc67b88ba69f772d142b885929f7307d45e14fb7895a16427dac31307f60d0444980a711ae052a7d7c0cf06893dde18983ff1f6632544f189e1122a31a44948f7707f636c41e685f51f5e23444534fb386260ffc45688b311ae3ecc6d8882d0bea17dc4538c3587f60a8c61a89109f670c4c4eb89d1122a249c7d783cc9f6303541a24faf86263ddc1a080cf02953eb65f988be9f57197c6b84fa9850a0f427d3c7f90d993e9657b876915e93e8e41f883d0ec62f5a7d0c6630cc2221a7cec66d1f393e7e0f482989f3b1d343514f9b8abe2d5a7ccc42d16253e5e196832f13713e56049809704d53e4e1e68f91827a17927c7c2830e4d3e3616782d904c511f623e896e919b327c495410b86d6399c466810a9f1719cc3934f8989461a3a7c3ca1d1f0b19b43534f838e9a28727c0c74d1075)) (q (ReplayFast.packedGroup 6 0x2e0486089110b5a2ee45a4836b0b2a3a8c2158fed218610b459350c38fda0fac1f882b5085143063fd8b1306220e0c2048340a17f130459c50bd8b2a16447f68e0d21770fac15a83f0a173031c0698595169142de2d68b48a16b0fe478250b38f52310440350b18352194a857c2190d4542b617f86f30f6142ae204839703fe429a6e9c4390622374c74d5035994626a24acc555206a2562854c40d038611ca850c36b214210dc4595069905a20ac206840b0a0a41a2853c987122a42063458f718fc60cfa6eac571117a17f47f685e5148e17a265ac611107620fc1618cb500de146c0d7c6510cb606bc0e74cb5830a06247b84bc1889a0fa24abd0810d11252633183151185250e0fc8bc08b3b19cc65a44d3881e1cf441644c98cc60c544b744a190361cc432f86d10ed2134c25086b319de37544c78d73004614246518c691356307c416907d0f5205e4155805b194e256c26c855489431da440d84d310961b4432f8731094214c44ab89ab1352261c6348689105611dc4a189490b3a13224a1c5091286160425350a5875a0de26c2c0352149255e40d876909a6212c29884a1006a213485381a50da2197c398907d0f5222cc4ab8d850d122fac4ec882b0a0a15526c2c5310a061552269c7690da2197c40d873113c627844f289871ae631a44d68c1f0d1230fc65d8d85105620b483e82ab03a614240bc88af11da3a6c10144a18ed21b4432f881b0e62128442589e313ca261c4d684d30d1112862608a910ed21b4439884a109ae1ea2250c0350ed21b4432f881b0e6226ac4d489a7130e31a46238c1f0d1230fc415882d109a0aac2508179214e429645490a4a14f1da4368873105ae0b3465d898d0f55429629890a3834a2e9a850c36b05ae0db284fc247076209f284ec0c9062e0d0284dc409073224544c38347067e034406487e3062a1a2c346873b0e7a126c5e14c7f8b2616540c68c7e9d971fc4765508d8dda201a845c00f002200e2844c6271995246e1cf891aa0cb1bdc403505b804e00ac2cc45bb8b76416a831c6e1100d418659a905b8b622d4a816c5b31655409e7e7902589321642800c343189a3f3a6b1c4af1ac53f863118b4c8eaf1d5c7e4c87d10753ed62b085c89f6715643284ec596c2393e3118b5494c7270c40348e590fa20fa45ac8e50b062b7c2198a3d14f20ffc411831314c622d45708ec5109e41ec4268c950ece1da456e8fb313ae274448a89270796393c1e64fb38ce60ffc411882d0e5e1cc456d87270df64002762c57d13f629e41ff831313c6278448a8c69125236c4416904907960f342f785f50bee1cbc398828315b2224c457902d15b5393e0cf8ba711a6240c7e083451f62033c830814a920f241c1a048b5916a298e51e89fb14f20ffc411831315aa3b145708fb31c9e278483d884d192a1d9c3b48add14c6275c4e88915124e0f2c1e6819f115a01ec46589091f8230a41a280a702d60e6406c4a638ff219cc51e89fb14f20ffc411882d1f6a1cbc3988ad915b615c437d8a629f6727ec53c83ff10460c4c42789e313c2245463489291b6220b482483cb079a05b439b87310bf2224c45785c5119623b446181df040a30a41a28127211d3dbe0eb82049d8b2b5c2d78ad2986b2b5445ac5ab15ad160e47288b51d8a30d421983970b053a268138ba69c9f0ffc411831318d224a46d8882d20923ed41e687371b6705b42fc45839b6640947448e4f1ede24442c14f6f9b6217dc41190490bea22bc48483ff0bde0c4c4938c471f660f2c83d8fe08b073a242c18db09d13393c6d98fc89c9f0c4c7b78c309b67393c1ff882315323a2454e86fb20c624dc49a866b122a31a4614882d03e636ca744c6dd0ed23a2483e4fc99f92409683289da9f93208c7e4862314aa3ed261acec508662a845118a6520b60e5c1ff8823062640941ff8823062636c441685f50bee30d445788a9133a1cfc52f8911124e311c1e583cd109a32540cf82d5174d416e1cb8aa114ca0ffc411831320b640964eb89d1122a249c6238c2907f6409282dcaa11446208c8448fc89d8b417476250178e621eca7d4c66511853b161ff88230626288c5508433109e278c4f08c69125236c44168fdf079a0e5c0b6850d115e267448a8a5f0e7d22d6472905b072e10cc8458fa9154a29a451383ff10460c4c76286270c523ed44eb89d1122a249c6238c2907f60f2c83d81f511693ed6314862707fe208c1898db12092170c2f885f3079a22a44978ba713d241ea762d08b1f522a945348a2707fe0c4c5af8ec513ae274448a8fb306822d147bbc0c711793b168458fa9154a29a451383ff104636c44168fc90e6e17dc7d989111d8a18b45a94ec587fe208c1898f771f6a3b1483d4fb387fe208c1898927188e0f3483d8c95033e3eca808c9570b5215527dec7310f513ea61ff882306260e7c3798a6f138627244e08c69194a24a44d68c471b6220b48249017067e41ec7f2872f0e6e07d47d483cb109a1da48084fa99fca0c4c1ff90171046212483e88a71f7a24042e18fa8a117422c5bb458386260ffc2c18340a1170e7c846905f073e0c4c1ff8341018e22f484550998a1a425e457900ea12b17c42f98f14a127274449e85c6a12324bc4ed508f828e050406c4985930a2d42846cc551396201c65ec6f7166526162d78b3291cb23944c28ae3197a) (ReplayFast.packedGroup 6 0x1eaa887c63310cd4366015802921b144361008405067d442e2228e67109944262ca89c6a20f0a5439351059366440e08189cc824306fc07c8027004a048409989f8a20310e41b44dbf904636fa87bc58506850d260058009000e1fcc1a490f6a1ff206c68e50fd8dda07fc6a2cd45100d0d260058009000e0d2487dc9bb21f316ac4e650f79bea271a87ac7450d4d43ae3c6878b011d43863308663110943160328025005209f414082df0615380e1dd88149bdf08c41314d878d9e002c004800710ea21fc5188019103612843988bad1442275c38190ab1335227e40d87691c5d0d260058009000e28548628a1121e20024003800b21c226d48628a111b0e0d244de87ed061e009c01280671bde0ecc2048e031022438c00c889f037e04cc75881190cb2022c2ad50e38e0a438c50e489f8fda380c40886cf142a37bc1d98a050012001c00590e1136a0d244de84090776266c8628d87061e1fc4033802905fe11cc49b8935122a35cc634833f03fe287480f86fb0e5e28344d7882d098208c444f4e038012001c00590e1136a0d244de8def08120eec4cd83b3140a361c3f8887510fe203c51880191c0610e450e873121e537be0048007001643844da8349137a1fb40138025102a307409d8137102e21fc51881cb003204641958a091bde22d2870c34921d643844fc50eba18a43ac50850ef85fe28fa875c5ad1429361e1a4806500c60e0c8758a01064a361a875c383000e00240058349137a1fb460e8a31102a205c43f8019072e27f46f7c7090e06287425089ae86931fb443d881510f643bc41f83f310761cbc3f98def142228543f6830f001600240038383069226d48758a1d0b5a27e41dd881113361b3c0ff833f122e2fac50684a31ec543ce0ff86e905fe429c49b846a9913188c64450f18b5a26ca877c00b0012001c4db8611142243b62d48a14a1d71fc40058067005219f47c1901ea1d328743a6901ea1cf0bbc2288795011d43963988018a1c7002c00480070dfe1c2c4d7899b1f562832870c06500c60c941dc8d87884e361a86fc0d521bb129424f8bc2a1b70bfc4cd50d98e5e1cc43538a1ca1af23044e850d58a8217a2869c79710c943163f98df4a1831e3c51050b78ea21d3c037506b846219941b6810711153d461dc8f2d81d60d5a748c4c5098e2ea26fec41d083e01ba611c83d1076107420f8c2281b71fe43fd8b57101a202c1c18dfd01b63a4456583bb1e5a42f459c4989907a20ec351818d13113cb624c8aaf146241ac7968b6c9d23036c6fe87f916ea1fec5898b57101a202c1c1810306223a4485b8b6d0cbe2abc5188f6116c6159c8608b271ea240f620c841b207943062168eff06d642e649287e6a07b3834037851f10753d8622d8607107e20ec20c841b0a3e01ba748caaf146216b47968b4881b72d5c86087e9218a2db440680db0e5e1a8c0f98b810ff62c4c18883370ff22dd43f6838307762b9451a823108120cfc4888bb906d210ac2168b2707e20fa4516c2bf2171036e8628b6d17021fec58983110ff22dd45ab880d0fda1fa41c18aaf155a29c45188a2f207a2dec7b088f9123e24d44d490d107762b9411886dd08120bfc1b68369145a098c3d5826908e603e40838109085610d459381f303ea1d9c3b5803f037e38ac3518e911dbe2e9c09982b7110e01bc23a80db137143468608b569ec32e043fd8b1306222d5c3f5838321a22b2c7b090b6a1a33294634903d16f643145b68b811bfa12643fd8b1306221fe45ba8b57101a1fac3f48383155e2ab45388a31145e0eec572840905fe3d8419f8341145a20cc4168b4903e607ec0fa80cf01aa2c9c2f685ef0bea1f6c3ee86a316c622ac28f888b0ea2131445d806f09c2433e0ab85e8a07b43145b68b810ff62c4c18883370ff22dd45ab880d0fd61fa41c18b39098243341dd8ae504621b8c81e898f1ec242f62d48b48a07b1ae43b3874520793d862048c69194a42f47b050cd8b622b2a865c5ad159543260e6865aa18b0e0c3fd87f916ae37f424c906b0776430656585b1167142fe2b388c2a17b17b4419506b96ea197c33e8b1306222ab45388ae5046207fc36b8fcf1306262c6138bb911fe34a435a836d04ce13042638e670212040c8354dfd8ff62c4c18883370ff22dd4406880b0fda1fa41c18dfd170243041dd8ae5046242f4204833f122e244463c8bf317720da4215842d164e42fc5b6865f13de1b5c397873104c61ad45bd82f30ece1f4285fc6a51e7e084451a83e907e242e60bf84289bfb1fec58983110ff22dd45ab880d10161fa41c190b915ca42f48628b27217e1cbc6fe8bfb16da0fd44f74dfd84620c441f9833f12222ee46fe50bf95ca42f45ba8b13062220f435083f316da0cfc36b891717e642fc69450c590162abc51890c5107a20ec20c8e0aa18b42e457287fb16260c443fc8b7507062abc518872f218a0fcc20d89ef18e62db2862c7eb16ae202c5578a31218a2d247518e70a1731fec5898b5710161fb43f58383077642e2862c5a9167142f60f981ff218942e61888337155e28c456581032172432459390cb123e0dac21590bd216d432e56590b9066e2abc5188ca506820fcc41e883f216e16547068fed056e0fba864c311085a0fd4863c36b17c72f8c48f50c58d4a2db2860c7eb159642e45ab87fb1626040c18883370706)))) (q (q (q (ReplayFast.packedGroup 6 0x272c8918a2906b20d6c1db83f3133611ac17f8a25144221fc6808a97135e44f450e865f225e1ada89ec02b00521c1489e512f8016001c0048a97135e285426089b6a2470d240138029024228041ac800b0012001c403912313fa0ed4882d12f1365440e502800b0012001c1b59153126e327c88289bb024228041a4802700160024003802906b2440c4fc83b51336201c891c6ed22462872881ca05001600240039102a20b28141b5812114020d24013800b0012001c0148359077244128abc5ef103a20ba8a9ca0506d604845008349004e00a41ad83f3222928860908a01140a0d24013800b0012001c014835906b60edc1f9899b08d608c417f8a21144a453643f8a96a28b19cc3644f37880a3cda898c405067e0a96152846aa1d3033c45c46438c8622da871c29f1785430647582049d1314c43594dd9926a31a468e4121800e002c004812113992fde17287268c8723cc11c457b85de117a090d13113f22814188800b0012019c00380290242456c8a983bb13363a2451887f710ea3764873857b10c62fdc32e90c121d115ee5028311226227e48ad800b000e454c1dd8e891462376443a87f71022048450883850692009c01286331d6215ec09991650fea190c8a2883b21c61a4438850e7940a0d24031800b0012001c215842d10ce21944c086370c7218cc8a64f838692018c0058009000e18dc31c86331dba023c4bf88251302370e14a844f07e12fde43a87f710221b3c033886310ce1d9c1778bf714422a5c3cc808f0ab6072c6e14dd9a2b63a2451888750fee0cdc03280630016002400389bd08523e0c6ec881f103a26044bf863310c6439c4334f83940a0d24031800b0012001c215842d1302219c1f586331db93766204915b1d1228c443a800b0012001c89889f922a60eec4cd81211422157c5028311070a009c0128f8308da06fc09980f91d623764805c5ed0ca93e0e204800b00ce00a449b8935122a230c634833f0cba2eb40ff872f203e2872744d15d00160024003913113f2456c8a983bb13360484508855f140a0c441c2833700ca018c21c8f83137a10a440d9169109a325470c8e8920160da2744c9f313da2e9c4b8881b0812006c48f892118d232944b789371d3620bc19f8e8922be1e8c15685f50e7d402e0058009000e44c44fc91530776266c502823114421fe411389f313da206c21c9169192a386403d89a3174e21343b384090abe0c441c28027004a455c09981bf08da24dc49a8915118631a47ba865d0eee3a6c3638737201545a6204843906220e144f189e9122a248444e833f06d2459e12e915e9fab206c2f786231faa43fa7c1ca050872002c0048007226227e48ad91530776266c0908a110abe0c441c2806700523e0c4bf857b104245944d7823106d2247c4b7865d0cbe43a28b2c34922c71fe45ee4f83a2b621ec502843900160024003913113f2454c1dd899b06220e14300914510761cbc7c18369046228846178a97143a43cc00c4f8390f6180441d9145123e329419f81ff1f0545760058009000e44c44fc915b22a60eec4cd8a0506220e1421a82f5045a0da4490893722ba28c48af89bd22c625fc300914508d5458e0038009001628141c2913113f2454c1dd899b062208b48b0c8210c4635ea8afc40908d54576003913113f2456c1638027004a1fdc43a915d0266046475881b710cd457643a87f703963214047515b824228440058009000e16ac4dd515986220e1421b810906d53ee60fd8fb89eeb101c7ba4d21870a10b46905157940a0c441c283490016002400380f9023206c41b581b7085a0fac4c0412180160024003857d20ea26f482d85fd12fe20742b381211be9455634088068243416c2f68409140a0c441c28cc902420cfa8a9c027004a001c8a8c137027644760d58118824328141c28311223a28a43f587ef081244c44fc8d1d13ae276c49088c3113a048450e81ff0cbe27f451083bb1d0104865028311070a00ac0058009000e00a435287050df61c2400c89af13360bfc118847302420db288ec7ef081200ac0148d1d13ae245464f88c3067e201c3678681223945264278c950c5d44c60058009000e452489889baa29f0a541f8514d9dba023c17483f0a29328548a485ad20e945260038009001626f40328063066e10a45028a1502060d240158027229217b42d689c70b2a22f43f5897f103a3764215842d0872260451883eb10ea3b74433514b8e160ef28a4ca150056009c2cc85ad1421451e40a88110e120ef28a2c00b0012001c1f98409137a21ec41f51438e6220ca8a0c9b30b5a273289fc9b3142a16c4506513d8d4a44ee3f48810a2733f34416513784a21b32891c02b00521b3c3709122888f111c1b581a3109d44d60538148a08f103c8235133888e03fc1b5513180160024003912f8b662732896c66d0d4944ae2b88596a25317d441551098fd64422893c92506d944268848a14a24b1fac4314cff8d9e00ac01486e50db233fa891ccfd1441447e0058009000e1fa43fe911f135d448631e85e2a21300ac013800b0012001c2d59108a23f00ac01486cf0da644763528a1c9ad735ac1ad511b900e446646089c0990708c41ca8c8314dd2fde1188bf706920e0c1c38ebf1401445e3b7862b10a54456090846c82e311c40b8846aa22721c443150c18cbe4302888c2f71cce) (ReplayFast.packedGroup 6 0x26ec4e689438b5e26da364c7670ed2330c4d741fd86ae0d6c1db821e83ef18b421e8852805321c441d4025894a127c4a1401b8ce61df4364400b83fa07dc5e1400987623a2a003c01b001600240038025140200a41d683ab069344144dd4029869200960058009000e00a41c1839b14520e644fc8025142243b44db402980160024003897f21f627f40144a098b522732014c01b0ff600a450e800b0012001c40b881510f6361c4de49fd92fe006c0058009000e0ecc8a0497f8052287400d800b0012001c4e3905b0bda37d44de85fd12fe20744fe882b13ae35ac5148a090762266c68090aa9413006c3fd8ebf102927f6003800b0012271c6fa89bd0052287400d8731144a28240ff89fd141a28c469a89ba94631fec50ac70b1855282600380090016271c6fa89bd20b628245188409142a26ec003800b0012271c82d8df5137a28245188029143a17b487f89d7193e201c3758a0c9beb184482d4a098bda00a450e8731144a37d4504901da03a30a26fac77f00361ffc226887710c92856003800b0012271c82d85ed0052287400d8a151bea15742b8897f0c4641d44de873121fe28944eb887f122a259c786912f068e26cc8b2c11f0b4d45763398793220d456e41286231959454e4378864a27f20b43ed868aa27b06c4089512d8362058a891c7b90cad447e3808cb8a22b10141008346a1eb0be40fe8262a1d70fd418989eea13f18a4427506f8c0220ea7c3c62b19953e16250801886930d245004f59893619843464cf981f233e275fc01b0ff60024003800b069226d42be8029143a41d44de8d87102d3ace21e8bca804f2084311884e804b006c01380251e1a04ec327905a86930d2475f4e878e06427a67fc2471ada023c13b4cfd8cca199c4454c0b8bc62fde2a48724940b1e5431d886a86c7065c0cc884e811f0b84185406784a60bb45fb406590d61ef44334029a0de00a2031c2eb04a500a60048007001635ac5148eb3136a26f40148a31140a0d8c00c8f5919fe1b3c38486fb133626bc015c769218900a600d8d6b14521fec032802b0052018c51288730e0a204c3528cfd07623e1c22984550612023c8758e871815018e033842b00c5019e6b58a290f3e00ac01480671f09431617f84091c5d3ace00d8349004e00a41d6835880cf3d6437d90c500361fec1a480070d221fd4033837907020ecc4078eb310cd019e005800900ce094c04682ed05ca21ac87a872ca18b431400d4063800e002400589bd19fe1e7c6b58a2900360d240328063004e00a4226842714120d6c40f89b5175a276c44e8f2b13fa43161d8870921894426235882d220731a449a50f58bb613ea873c4cd0d99436614c872c9f0f1fa400d83490012219443390eb0f1a06e47c1c25307010d8e3368362940b002c0048007103628127acc02b005244b26b5c009000e002c5068d358b5e2732682c8f1046d288616b8a2083b7076c0e9833e94430b2c2354a05a0de26f24f9c66d1eb127b618e856512dd20ce0528bc286c700ac01490f482431804671401b800e00240058121140228147c183191302440c4de87df0692009c014835906b60fcc00d801906c633fc4164363940a0d8c518843922a6048450089d713b6327c44e912308d628a417f83b713f9006e0908a010692009c014835b07e60d645028363146210e4003800900163e0c18c8981220626f418d831d0fc61f7c8a989f313da006c419882f13ae27444ed8d73193e311c44e9123192a2134427846d08d628a41678199076e21fc54b913d14422e9c4cd89af110e341435b84bd141920ce0908a010692009c014835b07e60d644198a290772002c0038009227d20ce0038009001604845008a051f060c644c09103137a17b482d8a110bea17dc1b18a3108721f7c8a989f313da006c89189c31382272c6348c47113a20b44268c95109e11b423582cf03320aa45e54363800e00240058121140228147c183191302440c4de87e322a6018c6b585ed20b628442f790d912fe18cc88a83f3221226ec89189c913962fcc44e8f8708560d8c4198a2510ee31bc8738869135e447c69a48339f06001c004800b0242280450283191302440c4de8d6b0bda416c50890d90bde25fc88a83f322a6018c31991091376448c4e5889d10663e1a884c7f710ea33c4433865508a2073a7c3c0070012002c0908a01140a0c644c09103137a1f7c416872f0c6600ac01491091f0d44560908a010692009c014835aa213001c004800b0242280450283191302440c4de87df22a620b42368731037e289443b8654a2070d240138029082e0d6a6b5cf830fbe04845008349004e00a46b590d9a2a604845008a050692009c01489d713b6248464f889d224628a48ad835b14420fcc88a836e9f07281488184391462001c005800922ba21c443b89bd003220ce4198cff8e6243643368a1c9067002c004800722b626ec8a99123138631a44e48bf3221204845008349004e00a41ad83f319fe26b45028439146210dc21a842b13e627b400d882d10661f6c7c185ed10d6416c3b3878f142242cc3d589af0bee17d417e86b3115214a45d3515d80160024003910322b626ec502843914624424873515b940a10e451887f710ea439a881d10322a70484500834907063afa881c12114020d24013800b0012001c0149103124624844928bf3126e)) (q (ReplayFast.packedGroup 6 0x1fec66940a18cbe1ad204ec3232149026e0f0821e81230e9484640818e6a229a03fc38d0872197c36b823113261ad203ec2311321017602e8a8a80c31cbc5f8405d80ba482a02fc17308d90176549805d150e024443a8aaf086602741ea80a11aba2a3c329861f10fe2a8c44b91db15560fe440f884f13d2227402f806114f60bfc795846b14fe026c4f88a7680c3024443f8aa31a9e0ec454f8e7f12f5017e02e8a87012221d45578433013a0f540508d5d151e194c30f91db1556207c42789e312422454040807d0c7e22f406383f900fe2a0c18c805f1e463f6a02fca8300be01844f88b8b23b229da44bc0911b5a2a9c40591b1152616c453b405d812248340488d5d151e476c555807f00fa02046d68aa710fe2a8c02e8383013629dc4f891b11fb6205c1c2839715362a0a04dc09b171101766d68aa7112e01742d88a929b070c943fa4a9b94f6353c38491e892f7471c54d405d813a0f5405086530c3e476c555881b1096476c555808100fe01f46ae8a8f14ee27c47ed840900ba017c214809110fe2a8c04e83d50142194c40d88451b06278c4f0891518d22ebc74d8a9b0e5e18fc2b888bd0b22031c06f84ad068225ec18782972305483e20491e386220d0244bc09123c621fc44b51e38122478c906caaf10ea482a8f1caa30ece02441ea8d5d151e476c6c180a1013a01f404088450ed2220454f87f90ca618fc2b888bd0b221fd405b8e9723c5482e55385af152548262f985f111513a5e2568e96a40f1e743935205881a480e2fb882ea403227423951b18ff646c28ffd16919ed47f61d98816a3f71ce417e87aaa3f3171c41584e123ef1cbc39251f588be07a41f851f38aee1fd204fc38f01a610241888be323b1026e04f809b07060e8c1cc8a7b14fe353c54f84a1153608643848280a3e31dc42228e98a3df034c1a34bed8af22fb28f6c21306b547ae3ba8e98a3d32a6c8e38a9ea3cf1bd4675c041074633aa8f2c81b1095478e198897aa3c3207c8efc3f910594776205846a8a5714ac29a87a8a3b7024443d8896a3b310e45f451d789f2178a5cec6fd1739362e6c5846aa3ab0bfc23951d38de635428e8c2a908d5473e438883ea39b1cbc3d1884107e611aa8e5c15f07dd360e6c18896a37f1cc48df8688a393440c2364d838122360c43f8aa29b0719b454d80911b06471e43d88751556128455751c5891612da8e1c15f0bd147066ba884ca37f2fac4ec882aa37b16448ddc48b096546e62458df4a36f25bc48f8be8a36b159c77b8026817b02fc05e51b38ae21fd28d8c09d013601f48d551af888a1dc442951ad8ae63eda8d5c13b027202cc08c51a990021fd28d3c0eb0b25469634687e30685468e2468724a3431d3c25587250a8e125a8cfc325064646761fc8afea337105c19283e89ac31ff46b05037974240da8ccc9e9113a11aa031c37d00c60dea7f4c01501e128fe2168319147e3fa41e55197852e1caa8c7c35906aa06248c75195864a0d548c9c413082a01ba8c8c3270ce20d641aa86a30d4a062428f918f858601ba8c6c89513492f3e33d871905822f3c715518b86620ccc4df5189889e0a543cb886b0fd21c9a8c2d1850bc6179427b815d2282461e14a83e905de1c9a8c2d183052a46142ef84f707d606ec8a051858e4a17a42a4815d2281460e1f785df0e5546063818c4ea2ff20ac41787370806229a8bec7ed07d60fc40c682b500dd45ee341873e93cf25044f3517985fe29bc62087aaa2ef19c435351758a4206340374f538ada3d4a8b9c17b02c532868b886171c16328420c883c9ddf17342e3819d02da3bba8b8c83f1076106c650516f976a107c41f516d930e24547b8868ca2d709143634d338e7634ca8a0ca83001e003400889bea25f213464a8363059e2e9a6e0c3290ce61fb41938cc306460c947658515090e123436286cd04a237043808764a20b008c010868ea1f727dc53a88aea1db1a0c7b850d581ca03b40b150b78ae2435468950a394ee003c008800d1365422e188838506d141d63f987eb06f20df40db8112a0b740fc1b4836b0462040c561503f969e40fc58c4c2386b202e47024007800e308a7b0c0071ec140f6003903c9bfb001c6fe4fa3800e422a639c00718e53dce00390b69ce3001c7384989800e262263fc00718fd32d60038cb488b3001c22c4f4f800e3e8a799c0071ee53b660038ed89dbf001c7994ed1800e3b42767c0071dbd021600380849d7f001c7674a53800e294a041c007010500e60038038810f001c043403b800e00ea01ec0070079330e0038cc29c1b001c7064ccd800e3332705c0071c1538ae0038e2a9ce7001c7394e05800e3812688c0071a2132860038ca097af001c5eb4c19800e30625edc00717b501be003806e97a7001c5e94bb5800e2ed25eac00717a93a2e0c6818107d937d628f84b286970d2c3f98df50b22147c259874d0695383e4108623109537d6003834b12f63d3a1a5c611107621ec4208a2900320d2c4dd4d878a2213ea50ec2bb06150d2e00387ed0fe61fc401d803d0b260d2c6c389b5194a0e6c4e18b9f143a201a6c3c3f3061e031c1a589b507360d026b5c17f02c1340615a872a945318447e44a2585660a62364c0070d91287636786cb135d28460c08162941b0e2c1888e0f100d280629590a293fb19cc40086cc93f319cc3fe86cc92ff) (ReplayFast.packedGroup 6 0x45c602e9170a32301748c8400780ba001a7b0c05d1ec140f602e903c9bfb01746fe4c7380ba31ca7b9c05d1ee539c602e8e70931301744c44c7f80ba31fa65ac05d1969116602e84589e9f01747a7445b80ba116a76cc05d1db13b7e02e8ede9da301747684ecf80ba3b3a75fc05d1d7d003e02e800e801b0174006401180ba0042706c05d1c19333602e8ccc9c2301747084e0b80ba382a715c05d1c5539ce02e8e729a2301746884bd780ba2f5a608c05d1821306602e8c18808f01740234c0d80ba3032037c05d00dd2f4e02e8bd2976b01745da4bd580ba2f52508c3ef14220fa2968c01303c60fbc508c1b314214b3e5b0802717014b3602e8f33001a0044007803d22894b2e32f86d30d114b263a38728a58f0174304860500dd4b163f985730aea0d641058038a58703ac0c281871e5a1fcc2c952c187362e7a88cc313073644645cf52b5875603ac95a52bf8732427295ec2c106b53f0e02e80111f8537ce02e863b0c7a37ca95dc7ef0a3e14842cb52b980ba086485786a50a3e463a95bc43916f507661c881d88a33195432c85190ab507660ec8806a32701748c952b59e5a0d64959c2bf2563063421352af85860b041ae52ada2064782321cbb10ed241ec7608535087e0c644118ee5088e190a463c8c711bd48de02e8bb50e4d448e3db91229f8b01740088fc49cef0174400837d0d9648dc3634e2d9c5a1ea24c5c1bb1ced11861c382310dae197c0ff868d1306262c5dc88ff18aa0da41318461067d4aae02e860f0c2601ba954c8531aea0282953c6050bd14a9621c8852a5474a842bc8577137a206c4dc52a1a5422e0440e8b62a543206c4108b60a53f2de440d8b7a9a8b1b946a2529980ba45bc94c883ca53b1cac39282e905314a6e02e800f001a00444c052958e4a4a54394529180ba45bc9489299883a382a94bc05d0efe3afc3948865252b19ec949c2e705314a4602e916f0c2e39c2947c05d0c1618346fe8e70a2df01748b7883a9d031fe4740528d84621b8c35b528b8a7e123427d48b980ba13c4037860302a2179209fc7f90e061b1a066c8a9110e033409f88b8a5130ccc19889b4a50f005408947c98caa1f24329528587ca1caa941c183039d4a0617782e70e4d49fe2f78de8a4fb055c1f7527b851e1c9a93cc5af15d549de287851b0e4949d6623802691df23bc473527395d616bc577527188160bf4235526f914e22ac45988eb13ea444261dc901114d07664e5889d13822ee44e1892918d2207c1fc831918f647848248ee5079a0f2c286816d114e28840ec8c3aa26b172c2e3819f226949b63c58862a4d706dc062526993c22ec21b8c43f06320dc2933c55b0ca1364e40d8d92a4cb206c6f48c5d19ed498e2508af6a4c336fc62e91e0849f093c363525f814622120eec1dd05094976316884f0342169a92dc05d09f213c40ab815f00de2f3c042525995d2495e8f0925598ba3b1a929c4a319df130436a8ceea4a32ba418c8ae69a5b0e14696524fa1ae20aa926cb1d03fe2b42754cea9159d492e1c28397159d49262f585e303020582923cb210e622c72922c6d50da22cca921caf715da2bd45e38aea9f4701740068fa2a483197c9204de38cbe378a920c6b30dae1b4456f523f84860de291ec189085148ee1d883f103d2094a828ca4319524142869c45321a52f8e5f18be8a47301740078011001a26f291bc1b7181948d65a68b5115ae1024398839713dd48ce1768f3380ba3cca8ecc7310efe2d422d2c6d70b49160e12d858289d319e427451a1871e476287ec05d02fa01ba4acc09912b143ce1cb90f2991b208c646400b8042002a012c0210049320e3708c829d2300d474848b5866e22d27efc81f1fbd39ae3a28e6a9e8700cc7a144e989d246826e9c3851ba543ae1cf90fc9d2f122c74b4f4b943e3d2a773c3c71dcd3b1e4118ec69e6f0e5c8754d63872e3cda3acc7591ac5419e3749066a093207c8244ecd8a923b328edc81f23b5286636b8a1894030264500508990424222769c6771da53b064118ec09c3b208c70e51b98cf6465a4fcc78f13f12f061958bc081b71fdc06d502b854640aa78cc66f1e313e7e1728f9e8d2f1a5c8dc4a2583c62892918c05d001e003400889aea27b02ec89e522f80ba0034008800f198548b6570824716e132c602e8cb09e67003c799522b802e0872914c32306ae0de41f9842b08d5489e2049225870a3632911c4390462422a910c3310fe9487e19f8347062e036290ec041074609aa90dc49309f548663ff832b089a0de290bc70518c5485640f83ff2271484e0698389068148461fc90eea41b306c67b520b81d647a61da8358a3b70ffc41651c78ffa1fd28d8c4392115463615582a704c5449e0f5825098b7089c62d5081a24e265a722c6fb1c893c8e1fc91e1220643ba73ec38703fe3d8c6268dec9b5b07ac12c4d5d83c6087a6a7c0eb0b2d34ee14b87269a4b041c1b64bf181d60d6a5c5c40903fe42ac4eb913f12fb2fac4be4b89847e0de2557c42d1a752aae6518ca521010b362368473059a0c02553c01303c23812551c31106d92a7e33181d30d152a6e8c6877a9527349411b4a8f91662a2e3ba8e9905ae0282543c5990b2615cc2594a83862239f253fc01501dd29ee6ca884c94ef23c411d49f1994a0d1a4c9c2a9055e11ca4bdc2a70601225e451801c87ab))) (q (q (ReplayFast.packedGroup 6 0x31cc8c686a70d460ad42c481f1107621f46c6c6cf178234260148b56979b093411f871497830e6c1138433116a201c11f89c1160a2ee4845441f9782107420f918c97831fcc1ad92f70b1631cc4204a8f8ae22d2c3f792e5138627046348ca5188e2a3c5a68bc1179a2d5c4108d0907e6363421583d7109a32843b38b551c4a20b26c6d2e5138632944e08c47151e2d345e08bcd1a1215d42b989cd0fe636340bf88989b1b4b944e18ca51382311c5478b4d17822f345ab8d0907e615c45a5882118d24b842ba8573139a1fcc3f5912d07e232840b18edd16aa06c40d4882f0bda4b440f981e104260e045778d8d16094b463f78c190f97194c3e58654a25b1fbc9684d098aea15cc4e685710fe61fbc684912d07d24b460f1828b1db144b614b83ef0366058a684c57116962d5c41085750ae627343f98069225a10ac427861f19424aac5aa829707de06cc0bd92d103e6084c5778d09001e11249138b04a5a31fcc3f781f105d63424007512d8aea15cc4e687f31c7534262ab8652979b15d42b989cd0fe62f3471d8a8f169a2f0468487f30ae215d42b989cd179a4c2403792e5138632944e0842b089a2c1489681f304264b4457792ed244a10245aa512d977215d42b989cd0fe61fbc14b912ca5ef1fcc076835aa25b0fbc0f8817d044e4c2a5e6ca8f169a2f0468492e513822ee44e18ca50aea15cc4e687f30fde0fcc8c98aef225a10ac22683d7160a48945e6908aa25b0fcc5478b4d1782342497289c318d215d42b989cd0ae22d2c3f987eb0fde44b420d818d02fe06145aa83f1103a20b40f1872f0d4621dc43287bf0cb544b64e68ccd260534262ba8573139a15c43f987eb0fde01ac03687591db22d3c0f981e103c6084c973930715de0fcc5068b05089a0e0489683f097832a3c5a692e5139622744e08bb9139231e44e18ca518d24b842ba8573139a15c45a587f30fde2d4468492f716aa207498093050e5e20b41f993090e9e01bc14b81f107d20fbc5e08227085605f4582930b86b6422c577530980d20a2c983c3e907de11440b153058ae215d42b989cd25c24b944e18c69194a272463c89cb113a2a3c5a68b511a124bdc5aa93010fde1a9c2579303852e1c9c8dc879509f54c065a58a91142607cc106821315ae2bbc379881d208e2eb417f84091a3a1cdc135846b08e60d1c2f98893032e048c47181c4a5ef342454792f716994bfe3f786a7095e162497ec84125f7106c97cc41900dd4bde43892ef8c2220fc41d841b18e5389e3f78e26a3371bc4595518d8fde01bc76bcc731dad34265ab8571169620845a88a8f169a4b944e08c47139231e44e18c6925c215d42b989cd1522295450987f30fd61fbc14b8d090856213464a884f0ece1da43b8862918261c9c5a788b30e5e3dcc3a6874f02ce2d54945882d1bd21b342f8822704824bac453918d15ad34264e6829707d20fc471583f302fe058c7b9808b011206c48dc879d1b0e277c35386a1160a07cc10986cf141a2bba547d2e51382311c2ba8573139a15c45a587f30cfa4bbc6848b5710422a3c8cd91d90ece213421583f102fe058c045808903621e744ef92f388722c128ecc7ef18261c9c5ea82c30a2a1d928cdcb510ae22d2c5ab88210aea15cc4e687f30fd61fbc1f783e9036610ac0b1884d00d61d9c3b48b4f18264a2c3668ed3049a117a547cd0916ae15c45a5882125de4b944e08c4713922fcc4e18c690aea1fcc3f78ca116aa2a3c1f98a1107de0fa40d9842b22e6213442787670c3e1fbc3e48726951f20845488a55142620b4417872f0e7a1cec2f98727114e1d9c3be884d10962d3c0d286270da62a3a684d1d916aa342443792ed1a2210647064d09a3b22d5497792e513922fcc2ba8573139a15c43f987eb0fde2d4437292f30e5e1c9c8dc87670f2e1e547788d09001e028442c822707d20fc48cd81f107e606c457781f30702283458252f3a5de1fcc8ec8b550ae215d43f592f307d20fc420d8edd10e2219a97ac0c70b314bce5a886e525de47645aa92e5139622744e08bb9139226b44e18ca519464b842ba8573139a2a4452a8a1308561134228844f160a003c29292f307e6106c20b841908da11ac0378aef05fe0bf427e831106820dac0b7819524dd4bce2ba87f30ae228448e751d9a5de4b944e18c69194615d42b989cd0ae22d2c3f9881d23b22d443728731105a20ac1f985ed07de0fa40d9816302fa2ebc577835b03e61a3c978c4990b3147665a5881d0fe64bc43c5878d23b2003c41684511ca94bc63f787270e92304c27d854110ee4492977c5750ae60a5c4e652ed90de45c26c4c3551b120d6a650c87d19414b9697286cf25ce2d3c3f787eb25d61b2c2b98f1f0d8d4bae9738b4f0aea15cc4e6824115ae1bdc59552e9852e07c2973c6df16554b969708806a5c71fac3f7879910d6151436652e1a5c20e4458252e1a5c20e6c57752e1870615d42b989cd0fe61fac970837d20ea03ac96292dea5c308fc96fc3a515ad4b762608623165934664268c951a31474615791d0854b0aac15252db871a0c6c1149100a5b32ed442052d78f021e0c00652d5a5aa19e433d899aa5ab1c9439582e90f023f12969d2d315b61b845b252d38da61bb456e4bcf96d61bb4571405d80ba2f3a8bac05d22e945f602e917ca31f01748c7519580ba4652650c05d1941) (ReplayFast.packedGroup 6 0x1fcc3f5855d0fde2a3c5aa83f91de6213442787670c3e3c7c8418b510ed223345a7831906263d045828aef049a0eb483a8f5101d637d416191750b31420e1a68b530fd621fc40887c70ca2184c73948cd8e5e2d2c412884f0c5221343b38c9515222954509907b0ed22e9c5a78f41169a20b446689d7079a230c0a38fa09e831d3c37d8f1d0d8e4a2c0f4872c9e3f15c45a588251de621343f7855d151e2d541fc834d16a61fac78f8825109a1d9c64a8f4116a221fc54b8811169e1c145a6865f0e4e230c141912c9e831d9c4128a9114aa284c4668f8f07953c7e3b3834d16a615d42b989cd0fd61fbc18c8313160a2bbc655887f16a21da45a78725049a420c3664ef38fde15742b88a8f16aa0fe45a58825069a2d4c2ba8573139a07445488a5514261fac4f189e11ae631a44948f410e5e3bcc4178f1f0c52189c2f885f30b861f8c18c8313079e2c1457782a3075a32ac454881710fe2e9c3678b5105aa0b4439886b5169a39145a74f4193c231a48ef4ef38fde15742b88a8f16aa278477983f9069a2d4c2ba8573139a07443f992571e3e0c641898b0515de0eb4655887f16a21cc45a682130d4e16341ac4f1f969617cc2f889e1125231a44f188251522295450983cb079a230c7ef8283028e22ac445872b0e4e19843328543169a2d3c6c386fb0d413bce6348c7a9de30f2c141872a951f2a3c1a68b530fd621ec40a4edd8a221caa6c6c20b06a92a3e1a68b53151e2bbc43d8611077232d4684c83f10761d763ae8dfc951f0d345a9887b062615c45a58825069a2d4c3f5855d10222a3c382870b0dfe2d3456b8b4f1873290c32f8c76951f0d345a988b5077632d2321c6c71e3e1b2a1a6d2e125ca272c44e89c1188e270c634864316ae0d345aa8a8f163215c45a58a9114aa284c41283f9086631ec8f0846d08d617c42f991d1115244ba5e0c825138627046348c4720f62f0461c876f0c4e212a61cc4432092209484a88b322fd2f064e08c4720f6270c6349049104a213c64a862911662e9c904917e919b2094494892f13c2276c83d884f209220bc31485f10be62f2a3abc797001d190e1a68b550ae22d2c5478b19104a15d42b989cd03a22a4452a8a130fe61fac1fc92e10c8621dc5a8919b03b22c143ab8b9f138627244e58c69194a24a44d68bf3113a20b441790490e621cdc2f988ab115e229c47588f312122334215842f086222cc3b58bc1215a15445954bc183a22b5c102823f18520de41d48aee919b11ac17b82ff0f4608dc14286b50fc60f2a3abca1315222a3c58c834d16aa190c43b8b512336076458292e11b361d5a0ecc42d03b11d5e2ba8573139a2d3c126834d16aa2a3c58c83f90ae22d2c41287ef105a1cbc7788725210627f2321d2e1069a2d545478b1907f215c45a588250aea15cc4e687f30fd61fbc321872f105a275c4ed8915193e22745e08c3916a21d5c5cf8637169e358431c88cc98734b8440387eb0fde1b3c97392eb18722d3a5e0c34d16aa15c45a58a8f163220941fc872f105a275c64f85750ae627343f987ef2556162c16082b7058607c41ad92eb1e822bba321c34d16aa2a3c58c85750ae6190c4e648cd801e32c422982e7160a07c48778d0915ad1d5e433886305de1d5c007853d0ca11d5e0d686548c872a4450987eb0c861e5c3bf87951de2003c5a886d90c72219c215845503b22c12321c7ef224a1c9c31b863907ef0a4c007434d869a1d5c5a68a2916a21b942b88b4b151e2c6441285750ae627343f987ef07ee2d5c3218aef06260e6c1fa8bc1119a32b614181f08c872a3c58c83f716ae10cc1a68757169a28a45a886e50ae22d2c41285750ae627340e88a9114aa284c2ae8cad100e270c4e089cb188e2ee444e8ec71b7e41ec64a86290ed222cc5d38611169e23746c68b050632190c1b5896f05fe3e84238817101f607126c6c5750ae627343f9824d1b1a0d6c1ac83f3075211ac17f8ad69b1b15d407580ed20ea2ed41a78840995b1fcc76e43f78ae615d45478b190ae22d2c4128757169a28a45a8834d07ee2bbc656841d1c1a21c48b74cad951e28a45a8834d0ae615d458c8571169620943ab8b4d07ee2bbc3f992f706b6162c96c43f78dca27343f9855d0fde0c4c1cd83f51de607c41418d8d100e24ac4e183cb12de10ac32f8b4f25c613344fc434d8eae2d345148b51151e2c640f9834d15de0e6c68f8ca513862e6a1a6c5750ae627341058ad7041e38340f081f30eae2d345148b51151e2c642b88b4b1522295450987eb074a0fdc5cd8b57139622748e782ff07e60d341a990ef24522c121fbc3a505fe1b944128433100e32b44e189c91382272c3148627194626b4623889d20f621342358171116647341fb88a70f66140c3474a298e8e28a2896c92b07953bce189891b100e2b5c4e182411de53b761c183a706b203ac55e4d8d993e2454189839b1a3e45544614d0983e6082c68f8aee8eaf15d42b989cd0eae0844706874d1076342443e8b509a132a3c58c85750ae627343ab821315de083456b839f03e60844706874d10820fcc6f68ca5138629ba3abc7570e9a1fbc42085890d4d1d5e3a687ef151e2c6420f8aef1dba06343ab8b5123360e6c1f983130ae22d2c41285750ae627343f986a31b1a07c41418d09119b10cc4664edd883e2bbc5478b190aea15cc4e687f30fde)) (q (ReplayFast.packedGroup 6 0x1d9c2a4931d07ca004491c881b0e5626dc32e8673246221544f18d7319c24c22a05ce1b280a2184a05540d9c360bbca05d03927fd50265868adf22d22bda8ffc81b23fd501e5ab85b3159550169fd85712072178aa01c391100d4fee70d8bf7084a4e348e1928527f64ffc2a4801109694ffe39287290fde0f942f453fb85de2e8404252858bc6179c3f792849c37386c9fd93a10d264a049ff845ca803003469a53ffa7f64e849fec63327f136063828d80a7f7386c349928117ee4fec0dd8ecd002240da9fdce1b0d262fdc8eb90369d1b15e4746800ca7ef06cc04185790bc940de9f293f70961386e81b8bf71c364e842b893fb001a4f2485b53fb97ee386c9d08571207217a40b0806b00d246ec94e53f98ae24f242f2503785de40dc9fa53aba052278a94acb6916fe2df49d58b709c3710949c693f51c364ecc2f18ecd0a92471403692949c37109470d80110bd212dc3f793f780da4a729fac2ef1dc64a529f9c9bb21f343e44e353f1801a15048e1c57923854fbe0ed8fe2a7db4f2c40353eb86264cd29f4d39127254ede3188011001a4c242d589c6a7272c8c5bf939315c138ce9db8e32a7bf4f7c59253e7a7ae2d229f2c511090e12c29f1cb1f0ed22c829f0cb2517024f7e571858315f540fe582903f15ad4f765918af906260f329edcb19116a2bba9eccb5126f2169a9ebcb390b522d5a9eac5b3156d4f4e18983f507994f460468456a79f0c8c1ac524da49a2ba29e6c5712792179a9e5cb1307162bf29e4d3850b254f1e1d88814a78b121426653c38176044a9e0c3b506ad44de38187f9226d4efe0068018a77b00e403153bb87360e1458753b99242327c4038d23161d4ede2d585b516554ed640487f4a76715dc2bc80869c3700440068e1b096d4e1605a9384a7631a244ab8beb270e27648f053af8aee15e404253ad974647829d5c4a116ed4ea65a393a78b562d529d2c51709714e8e035806d084d4e2e2048af2a6e3083c1624bf797ee4dc49d0938b001d4e860dd81b31a254e2e33d9280a6e32fdc00b938b26e219c434e939f001e05740dd85e709e212c29cfc33105d64e7614881f0a737113c228800ea6e34dc49c553999de6201a9cbc09115c94e2e5fb938aa72b3ae44118b24a727160c57c53919dd6201a9c7d35116914e2e00b84b5096219c434e806b0a224e2c9c6c1bb0366179a9c5c013001e32c40b082e70bd21fcc0f8538988aa114c0074bf797ee15c433d84f70e4a4c642f1538582fa058269bcb5716ea34dc59c4c038626300a9c0c7fd0d9a07ac3fa4bf789ee2fda9bbcb430abe2d425fbd377270219c45fb9384a70f2c642af8b16a70b022c00b80130bce4e0e0b0806b09614e069bb808b084a004c00b84b700d6058403685e70a924a529bfc8770ca136361db8d8ca6fb0edc1aa446196d62dcc5718b1115f60c44230537b8cee303a9bccb6f09822cca9bbc4f723714dd640187f4a6e70d541ad83b501e14dc621291b8a6df106c037536d8a2e12c2364c6c90ed219cc4d7536b87060e2c1be91409a6b021c69a8fc2a6d3055c0c483eea6cf01a40c3818b0022003401b8fa30266428c2dc92ab138d4d965d583689f0b3e144d0536380de13c475f5361864a1c9c3a48e7324fb464c93e535f836e06c41f8535d85d6117a9adc1b1017604629accb730bde2d6a9abc13b1cfe01229aac1ff072e099a621c6d30142310c403535386660fc29a8c5ab16ad475e2bb91d6a637003c98d534f8a2e147432d475f883a1d7c41e4f7796fe0e2c1f98b390de2201c4e18ca51eee0d027c0c6071f014d363ea87cf05ba0ac43838308a6971fa475f8e73206d4d2638392b8a68f1fc41ac5345841a305a9a1c21506b947e6634896b23f14d0633586fd0d8d3c2e0a08f0aa67f0e9479c533d821a0f1299dc32f065a0d2a99cc1971fed4cde22a863910d54cd61ff91db266742441e65331865a020a8a9c78d22a54cbe2298455002103be2ca8ea301dd4cb61d7932ca22718dc889532d88aa043c1bb532b89f21c92994c5b90b6a2ae2993c40908d94c961d7804902654c7698c931ca64748cc3654b9d8cd62e72990c55b0cb54c7e17087d4a63b06ec2a482ef2637003400889b8a63315240dd82ef001d4c5e1be86cd262b1e4c3c88fa2a6271e1c3c48fa2a62323ac455530f89f24a72986c323075235b2985c2ff1c5d4c26008800d001e2732983c323075248227c8cc7b079a17b47c8530586460ea491f530380de12bc2c853018ab6194a976c6770cea00e2975ce0501e24b9e034821e8a7314e42664e138612384a972d2ab0b254b8e1098358a5c331ac63d52d18436463c35348ef889a21aa45cc63511710b460e982d1053e23ba914c0e706ad4826123880106f9477e2f785caa337466c2f251cf8ae2344c8cdc5e302ae13c40374fe388122884235833f22620974477c23911de0812419c81b08721abc33288328553102440d893713ae278c8af846d1d363474154912f02e63f8a805c409126e275c2368d1d037e402a8c6c7ef22ab1cb451b8f9ea25b11ac654833ea12b106473750838c22473a78fc3b1102d3bce1d3839115691d76688875d151f20f441d86191bf920ce2048385062221344f189e113d224544908c69113a0da41b58d1d175a44c41a081db02ee143441948cd886615c45a58825069a2d4c2ba8573139a) (ReplayFast.packedGroup 6 0x15c4a584c0b89ee302aa5ec3f727e952d67618aad296951764008e8327ca40dca4f872b065a277ca2e81b90bcd51f61968084a6630e6c57e5283a8fa4e12095d1211102514c3498bf725063a0c40094bd0ae212bc3fa855b266204aaa5ece83096240dca4f851713be18d40d58656a507448444094530d262fdca468571095e52aca58855b0257164c32d92830262037c0958377179a00eaa5dc32307520d52a5cc0b70b2552a67f285f8a91b4f9425890370e4a1caca45806b00265234045879c818305fc0605375a952514c34986cf2746108c9ba8e83096215c4a5994b8a96b3ae47618a2f164e52d45bd54b38fda0c9c1949413296552e62b887f50d7e1c9c15a94b780de03b4972537588464e8ca54912128a61a4c36784b10ae24dd43f683270652504c04394b2a6eb15c49ba54b583b22c4aa59c085294d52bea5787f4a96352ac31a947d0bc952be7cb832d065e52b64c088b5136952ae27b86310bc54fd6393923327ea1e72a54d4532746108ca548d0b0ae212c2a54c42306464e8c89094530d3a1a4c25887150ae25014a2a818901ca13dc21382b52906481aa51c3cb033a052aa32c047078209da9c1c7f30fd60e0479994a300754ca62d88ac4a2434e0c89085710af25192900c2ff2402272a71cd3291c7147568ea8adc9f970f447e583cca8cb12c49f2806b0a2e51c29fec81f28c944869c1863d0bca448428893fd0352022c98053fd8c7a2fdc03287eb22421794288877f28a14e0e9fe9382a8f300340aa947900dd529e7e1800f253648e48a08019126225d40ec54a589824a3281fcb19160a10b481f53838c6652942bc938327ca179aa52c63327ca178aa51c7f30fd609241c054a196462b845b88b77216a2c3aa4fd3e5206e522c007549da622080aa4dc42d161952662168b02a92f0bfc56d549586322c3aa49d22f1da6330a483c907100d524681c9454a91f02cc01c5453a8a61fbc2b885791a0612dc9d2842500d601b4392872b253a5234a38c63528e152360b083f70a92179aa2bd48b09e2518c393828928ad522e39282e90e5551ce58e8bb11611514ea2994730e195226a438769161a3b045905487963e3b045854f85801a48e4918800f1f0a4c6aa41c28929060212a42c7971dc5520e11e81f0a9032c3457b838b068151fe00692392462003c4d080190e624b2a104c20903e151f6044879d28a151ee044879ca8f31e5c1448726a8ef056c0415331865e4cc2a39ce830ce651cc81c84b328821c94953806b0f2606d4a1d5475a8ea39063fe8e40a8eb19cc7418d610c7a215c4fc87fd0e4e0b9491754738ce63a0c68184b7084a01b43958ff907ee4a72a38c5e70ca606a40b053c384860de41c083af278551be2d78b38a8db2c242508b0ca8d70ad41ad546988722bfaa29d4530ae212d2a33d0391ff151961ff83d0a8c719ec1fb8726a8a74a14a2954618cf60a343955453a8a650c428884b528bf51542c9545182a2056ca28806ea8bb06c40ad838103d2020aa2dc07f22814cf61c08379267a00e2621c231188551665fe8fcea8af01bc14c80e3010951562f1944b0bd1514e81c87130efa35baa28cf7d0105513e9c2835aa4a337c4928544d887e2c0aa25c1b52709512655e85af1571511e1c893bb15cd447609d8a4f223a04daa22c5e70ca606a49e6544388662c72a20d039096614742f1543f88662c92a1ec1ff15f550ee0068160a87317f46814bbb964a2df45718b11072a10b45dd454b8c62152aa17c32b0ff61fd2a0fc325285d4e8638284b297ef2fdca0f848b090e15dc395928117420f942f581bb274150de584838b15e550d619591a8a8670a3c39554318e0e12ca5eec80117b950be1988220a85b1fc433d9076a8571cac39384f70ece3a6498d542996aa2bec5888a8315914c76192931ca84f4a0414794258e4e1caca11c4f70f3950861f285ea9b0306dc7d14bf797ee36043499281283e005c70d8ecd03760042a0fcbf70bfa341c5fb53dba7b62d5aa0ec5d10e4a15243ce541b8bfa341aa0ccb231b622be2a0bc00d214616b44e354158d261ff474186fd17be1e3c9e291270d99386e2bb8e1a977b0e545de54138fea3af41948082a8231ffc6e64e1b802a13e470d540f8c0601baa06cb17169222d4576540b831606341ad540587524f3a9ffcc4920c94fee58c8103156d4fd60f88084a63f0eac9e74d8197ee36040dd85d127ea4c7c5d093a18a92004298fcbf7250b14742594d819b022fda83bc0c501052eee5928b1116e62df45dd8ae29b03147425c9039096615c430485eb002a3602811c2ef263d386e2f581811b0306cc0b04bf797ee386c81186930d3a4a046c084ad0ae24e84257928527f64fc404389b728021c1437d855b0f3a1c9c14783e100de4ed483b8592a7f74a142b8928117da473c6898087051e0f641f18727058a337c3e086bf0f394a162b8928510c2217c39383e10fe94a162b891cf1a260a3c1f1872710ba337a76ecfe70832106c1eb8edd00dd360694281bb1c36408c349928127e24fec5fb93e527fe152400889b71b0250029fdd0230d26386c942886110be4ffc39385db07c2337a942ce1b20461a4c34e91d7250a13c480f531da3260d6a811ce1b27f615c498e88410832106c1ec902300dd4c76a0593fb1c365014a068bf70d9e4e849f8861f0ae210ac81c93ff0bd2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39bea1e8ae29c874adc5864a0988722c2a212c9c7141226da1a4c1ef17ee0c9421283490a3a163c96391931c864c721a4c1ef084a15c41a4832522c610941a488bd01ca03b45fb910f0ae2469c0f78e6f19a240e42598517237252bc43f81ae9cdf0c94349869d095e1fd440691948f9b1d9c6a94349884a15c42c980e501da469c0f78bf71cde5384a719039096651047fc8517069218c4a6e87cd035d538e5fb81ef084a53842b885931cde039481c871728823fe4318897f064a19dc1058241273953862b885931cde03948d394e120721c4c02394411ff218c44bf83250416003c148823d060a0fa41a78276a9c31c34737c0ed064a12bc8c98e6f00dd109668384250969537e0f9868ea9bb0c9433b800f04960a4417883f10d7e17743fa54d9801e09249ce537382ba18d42f34ebb968216ac5a7442583de2fdc21286931d761c1437d91c3221e535275dc1ef17ee10946688ebb0962145c9b9869d1ed6220437e869303de470c3678651297e187c31894d8a73b4e7400754d98e4a522c3b38fc524723f0ca6c931aa6ff206c6a953738c66390275dc1ef17ee10946689373096201ac9bf851700da1c1c3498ebaa9b72cc42d78b4e9d77470c36793631d76522c8dc87670f021944a5f8fc524723f0c4dc861f29b3206c1d28d52a6ff12c428b863326fd535e3bf9362a6e707bc3498bf7084a470c9b994d5a372021ca5854d38c6252c6392948b0f394dce0f784b100d62fdc21291c30e2a1a7419293730d2618cc2f3949f87be1caa212c3250a2210948c9869d07d2366498e828f21f94dd69ba811283df07bc060949ea95f021404380831f0952b65b98b6b16f22b8c588876900fd3aae3f6880d1d560afc1ab548d89422c72a24d4cf1701506ea478062a6532b94a0d8afc83df12d4060c0c103de523443d8f80a5072c9c5ba8b7b15ca3c1458941efa91a17f40f74eab8fda20341ac433596664ca45a841efa892523425780c10e121bec382869d0d264b842b894af24a2302c21185932506344c30f94ad016e0cd40f787270f3a0b8c162806f01d252c45b98ae317022c441188eab272a35eaa58ceb927b6533c76189e3124252c4a68cb15299b16c455b54b1916a2bd45668e0115cd52b62b88c0b0b26156c9da8571181652c432d8183039e037ca5e94ad137152be3fd94aea89352342b880c10df61c1434992e1289236729e6c55b011614ec9e64d9da916302c6ce544981821a4c38286fb291a533425787092891533e5938b7516f62b9485a8b12a89315c427b855b289220242c991a701da06baa24cea11d7a5122a66c5710ff63732a46c0c10df61c1434992e11a0e5232a65c57128bd532638f87f4a93f15c481c84b30a3a517aa3ecb6515ba290c57a4f238e623c8aa38cadb216a2c22a2ec323075a4f3c3fa81e71495514e2168b0aa893266c4c08019137e26bc85a89bca8371cc479b533b85fe367a970cbf7221e030292ac35b06aa0ee4078510f8fee21d488751a9a4aa31ea890cc7b18ba36fa7cbc7691b7d3cbe9708f2e9eef512458b4f2f900e3b661d28c349c0308c4700429f87f2102457440c1a8360302095cf2f1b7d0306a29912102561a4c5fb80c10df21bf414f8ae116ee2dfc591882310820fcc17f8ed90ae240dc7cb8b0e9db32c8c9f2945d0e562c3c1418a3e853f0304a2986fd0df2448409586930d9e21041f98ed90ae212bc6fe8f77206e0a7a7cbd0ef147e24cc1418c4729921c9a14fceed28ca201c4e5889d1f2e0a7c568503790024cec3fa4f97916a2b34219933e9eef15c45938b7b15fa0c4c7bb8b131f2e46a276cce8327ca12c481b949f00d6145c0099470853f2bfc21c933e8183514c890812b10820fcc34e869317ee1b3c76c825b0e0e52342b884af1bfa03045348b23166a2dc45bf8b7715f22d4c4118769062610cc2608dbf13c6278448a89671ae624a467093dd07961f8409e85e50c3e169c7af80ad018e0d1414f88828183531c0609447962a16bc58c40c18ae22104a588dfd28fa511c40188070fea27040608c470bca187c773547d8ae2302ca658807205a0e0c7af80e901be52cc037947d2905532e60589c1188e3b1c30f85e502fe50ec0378289246e53263b38dbea98f2ce4a62c5af16ad3b6641d88410d3a1a4c38a87bd1d761c9c9f282b51db206247af54498b562c62097c379025e0e02816d4490b7640b2a60c433162952d60b98472a9673ccc7d18376a8cb2c8445a8af6817702ec01c4f999f322c9aa2bc7eb1ff150062198b1ea6eb06e40d885e69f373e6c5a452d7a912212a095d4530d264dd4890812b0e0e51942b88c0b25ae518c2c99457001a4ffea0089b6a5af1d9c3c192d7001e4a6c98d8fc51f8626dc6df83a527fd5196a299375095e04ac9f4c6351a2651440d487bd0f7e195a9bad45302561a4c9f284b1206e1c943958ebb0a2e1e04a5f83f69a6b34d44db412b8d9e514c349869d22424dd409594650dfa3a0ca6284af0ab615c4a5993e927c24e4c4e08eb9188e530430f94b4a96752cc6c454c5a7ca12c4a4f8517110252fe31a85e70352195aa32d12102564dd4a29869d0d261b3c38a948d095e5192a5ccb3516a616c45635465a97e5192a53c0e90b2551962b894ab10061fd4a5994b90ae20cd4a5381ef03d6518c17182c528ca01bca61c0e925c953064408650a97f) (ReplayFast.packedGroup 6 0x173c3f883330e56522c4dd8083051e4b1c9db45cf8a3a174c8be85cf07e20d2c14792c71a0502763fd809ca1e318c431a8010a1872d0c5a885ad15893fc67758f65965616dc55e4eeb8b5216b455c4de1965e2cfc2db8ac09b6b245480d4d6b9ad6513a104c2090916121c1ee4d35885a2c72605c8011fe12e3e57681ff15a9266642084a925f122662048d7090af464c1f447cd88722c3a3e0ccf716111c7e12182f087bf0e445c743dd8aee3fe460583bfa91600421a5c6930fe90c363fb88731bed0826104943d03de2fdc1a5830d17da178c2f2919b26d60f740ae83df057e0efc3fb886710d61c7c9da43bf8a224e8427b81ef077e19eca7094bc877f14449d084f7010a1f0439386930f990c36104830d069321ec41d430d97ee07bc8f2830d069608248878bf703de4794a1e8349077e470c44c87cd8ce652ba1dfd03906932fdc0f791e5041250f41a486930df6302c44c93e51a6a177c1f88cdf051e430c0c48c7e861b0d2c104943d03de1c1481c84b50bd20f7c394877f0f7a3d84186434b841250f40f78bf71c760d2c42083bf17da178c8cd8085010e0a3c72b910f0f831e7437d9038877f2fdc104910f06962fdc0f78e3b041250f41df9039238617a4a5787f90ce6378439543bf86962fdc0f78e3b041250f41a486930df61c24605942f1b3a177c1f583ed06660a5404191fe86972fdc0f78e3b0412210418687f710e636d2186c2090e0a07bc81c91c313421c2c4cd86ff135e12641a489b503fe3f3c4c18c47137a021c0428039007650f4a20861f1ff24e84036806b17ee3d943f487f1070247fa104c34b287a07bc1a48bf709321b3c10487c123ca26643e6830d1b9e470c2f48ff9137626d404289af0032021c1ef83bf173e1ca44e1879d1946215c41d947e8f9b0d2c4cc8bf703de08248f2861f06921b3c3e68dcf1082470c3198eea8f9b50f4605834b13322fdc0f7820923ca0d2436788410f9926665fb81ef0412479430f943d06921b3c8788999286214448e185e9137626d41ef83bf0e521d9c3bf87bd137220ec6a9881b137947968dc85df0e1d373e3f885df1b9d43c6104861f287a07bc1a48bf70d9e38ec4cc943100d601b428891c31ff221044dd89b5007600e404289bd010e0efc40389c1188e3d943f487f1070226fc8788633137143c640d8cf69ecb535c9b1931b0ece479271dc3311c7526661a587130f8308241a5943d069207bc5fb86cf0d261a7460587c10e0e2664186c8990a224bec31988990bbe1c3c605861f1a6a0fc4147829500de0624775830d27e13bae4dd89b5135e00644dc89bd077e1da49bf4d3586660f6c5fec085240d26667f38bfd0f9b18cc30f94b10bbe0fac3f68333251226ec00c89b9137a0efca7447c18d3a1a4c104943d03de0d245fb86cf0f9a3f9c3e0899917fb0cc414b8e4d03e12666319861f1332177c1f583ed06660a540418d349333470c7fc872525aa26ec4da89b9137a1d9c87847cd8d260824a1e81ef06922fdc3678633113214442ef93e50e1e4bec30f899906660cac1ed89bb137226f4775872710361f324ccc8990bbe0fc4147897f9eca01ba44cd49f0bd11f061a587148e1f0cc444c430d83720312104c34b287a07bc1a48bf709322fb42f185e523364dac28884f702ba0a3c104830d28621f041f48331251226ec04289af00320efc38747c1851e05745f683dd057e1f049fa867b295d1f060ae9189001e3f0c9188fdb00320e6c387d47f17fa2e7a186c209069207bca1e919b051e17940ae85e309ee0d2c5fb84990d9e1c3c18683e91cae507c3e082c4861b2fb41ee82bf061a19ec7678ed5001d0c364dd89b5134226bc4cd86bf03fe5162104c1ef287a466c1478bed17ee1a4c34e830d04120fa4198897e8413178c27b85e502ba466c147872724662fb41ee948304124ffa186c1ef287a466c14786930e4e1a744cc82c50f820b8c186499983de50f42f184f70bca05748cd828f0d261c9c919869d06924dac14d8bed06961b3c1ee94dd137626f435f89c3138231a462389af010a25d40168349136a1a4c39387670cfa1c543cf877f137250ac21d881b21fe3a6c42581a50a1a1cfc4cc88b31f0e273283bc23d05e11afe776880684e708fc1bc827303e10efe01c803b07060e2c1bb89be869707bc5fb8e8322ba0d2c1988297001e05741f8434b877e19cca1e81ef17ee41dc35f9415096a0d2c3fa46bf8ce61fb435f8841212a1c9420d851100dd4daea1e81ef233610644205077a0ee0efc0f7915d0ce63a0ca1e83490d9e12d481c84b328824a9c8e18ff90e4a1cac30f89bb136a00ec01c89b9137a1d9c35f83e726d64dfaa0ac3330fe943c640d839f1aa541de7418bf7099a51d21dfc673287a07bc5fb83bf06623b3c35f8cde877f50f40f7915d0ce650d437e80491d060d2483b8fe71076106420d83bf233601bc3248635095e4fc498491ab21e2271a83bd43d03de45743399435282a1bf437c8e8306922fdc36794e50c3e539c28885df29d61fb41f583f1056a01bc0c491ff037241da8ffc61f27e23f6c98d9141247247fc7e254eb99be0ccc4dd8019137226f477594e98d924dfaa73d1c30e4a26ec4dc89bd0ece3bac9bf54e583de2fb44bf54e38a8a152436654e18cee4e74125800ea9bb0a2c0f8543d8ae215e40f793e5237210928b1d0cd16ad)) (q (ReplayFast.packedGroup 6 0x508458783110f9a4eec15493b91186168c5a954e98c5e53a459a55598c5e4fc2a8bc7c72a2d0b5e05082d710990b163a582c4aa5754ac2f550f988260854192835488031cf42008e5a8c5f18bc3a587c70f8a187ca86462f8c5e07bc30f90f90ae2555e963944f0bc613c487e912aaa9f134c45354f18cf64b54aab800ea61f005c33c930ea1f318bc0f7861f0a464be403790f90af253c287cc61f25f2475c0f7852300de43e4aa7867b25aa518c0e487caaaaf1e0ca3153e98ae21642317c61f0c5e38cc9e4c57100da17f462b91d727d24f22aaacaeb0b6a2bb2aa7c7bd0f7e1942a8cc0dd23d118be30f862f0f8a1f1ca69c74b1ce6055c97c94d3030a195a317c61f29ce18bca8c91cf00da15c4aa885fd27d22fb4a55954f13415466a73862f2a314ede27891b88c5f550471985710afa187caa886cf0b7e17f462b94ab17da466c0ae829b058a553c4d7802d126226d44db8975137a0e6c6cd881b0cbe3a6c1cd8d1d0e76201c2fc89c900be2fcc42481a508761acc67085310c5d49ae19993b724d60032aa9d27d09e21caaaa8c67909f24b5488385cea4fb0c9493e806eaa9f19ec883800eaa9b1fbc2ea94328a47156429142c588260c1c147821505894fce192919327e5508619585712842552c99587810f063f0c0ae90bb289d4cae76789bb0cf24caaa10c44b08923f0c27b878128421ca2767c67b06623b3aaa5c333276d552640d89d705523ace21d8eb2aa8f245415455458ee6131c3595543889611247e1552ba372057c4dd4a1994322e8ca955541a9ce1c4a8e7d2c7239d4dc61469370aa7f07bc2c8553d864a464ca97553b83de4a22a9cc095012e11c2a85d50b0d193f160068fc4aa6f14a4359536faa5e42549b755359bfa2102a99ca8d2a6316ac548552f87d60fa40ab9524aa5b1d240f78522aa571cf42058e5a947719e451d5529845e1dd405055278a1a1a22a92c28f00dd148e3a484f10bfe148a02fc9cb113a270c634840d00be20baa91cc6919461cec96585091bd1548601a80330d6d547e300951d90fa338aa8dc4f10a45477617c91dca40710449015519a0e22cfaa8bc6510e964be26bfc6cf093235fc0604d5d85663572759d2051d655456252873b0d11544e203846caa2306a4a87c17b039d543697c8650aa1716141a352d180da4b42a84c3a5074e2ac2a83c0e522555416586933f159d540e5908bb11619540659c94c5a98a2dfaa7fc5ab169153be2fb85f5114d539ea738b3529ca53bc5a9540f8cda13e4a0791d729fb17ac0c08f72a6170fe498554fb821a00e2a7cca9114aa18baa0dc3230d4e0d643f4866f0ce2506aa76c69b0e9e463aa12c6650d652e4e2b88b928493019ca7682492849539ea7294e6a9ef3a8c7b954f5830217aaa79cca518d2476c0308c289b5f1cbc6d753f58ae203b49fa54f182aa1792a77c5a925122d1284cc177213136be49589e3079621341418daea9db07a403354eb87fe0c4c1e5506b8cce41aa817c22f205d53a65a985bb0b522b1ca748b448387070c5e554e98ae217f48d354e7a51238caa72c699018153862d78b54a7e70fbc38e91c30bd21fcc2bb857107de0a5c9f954d3a336179c3f9871d07dd527ea3f929f10362dcc5888769254951fe427884b1c861da45045475856e0fa2a2ccc6917591f363e68b7ea89f4b1c689543d86222baca528acca4db18ec9365439966e13045aa543188322f5aa15c44b0892003a8e5c3332395507e2bb940f89f2125c392854729614ffe8dc829703e213dc39382ed0f39337666e884ca7eb4b1c2cb44ed8aee17942f1815709da01ba9dbc15f17da42ec97c4209946a082410e4fc3801a3f0a4a1c00f002200344a19308a6c71fcc1f8518b8656462a883c783220d4be62ff940ea5ab13dc3c08724a51315c42fe85909cd70afc963448b857e10a2104c2bf07d907be06081ef041214742fe848a8b9f15dc008815d0bd507be10486010412147494482090bfa030437e869303de082428e85ed0d9e4f9425885770bd6060497c8e6b0b9d3cbe58285ab160539ae79793f081834b5406082090a3a12e25fbc40915f103060608bf7221e39aa060c2090c0203021a5c4331f3103069b180c1090e15dc96a81ef041217b42f5813d1cd62f1414186cf0b9e4fc47bb93b707f2207c63d87ff13a20d2c493830f07a14fc65a28b350b522d4a9dbcf7718f62e1c63594029cd74d8c06084870aee07bc2f58015041206040b0808b0d2652c49b180c1090e15dc0f785eb002a08240c0816103524b5434e8e6b17421efc32c53a196fe44845914f2f9e5e3dda9bfc7f30bae42ea9b5d193064a49529b1d2d5041214749f281ef096215dc2f581810d264be6a19806ea5c32b541188b028a97155c2a552d58bfa08228e2c21506b1215e98e83250566215a25bc65f19c1122e37d84b8877f1c1425c41ef83de18f431d82090ba2147424592d5238a0efc25b52d5841214740f7848b0c7a18ec2e886930d3a0efc80f448b83de0824963863d0c762fdc2e985d109164b84a428010891742ec3f8943283df07bc10485d1091650e20f7c1ef0df61a4c96a82090ba2534a96ac20903de1c1428e92898bfa12e2903cb1515a62cc47008b00a3ff2c548f2d4cd1631340e85589d68b9f4ea45be41ef83de08242e8848b8916522c87841ef84122fdc0f785d123ca) (ReplayFast.packedGroup 6 0x30443886010caa56643ca87972876179c38c8028ab331804438912508b1223e235846d0592064c4475527aa6a13c439254fd8a12549a9d4caf30cbe2bd29b3c3f515ed44ae2a38543092e021a746c5fd225538e67b987190c063a323e2c0650f8a1c526b5d2f91172178a3e2c0c12afe19b4a72958f25f2475c03294fd0f8a35ac2bc8e390f2e250c041820d0d4e3dcc38c8e8d82a2179a71ccd6b0fd60304abf94e52b1e4be403294fd0f8a21ac8a995910e9e156c71c8df3839a194a6b5c0c12afe5394ac792f900ca53f43e285e30bca13c42ad8df300dd1f16a72808b011a1e54a5584f726ce36a474687f30bce21ac397869b027a10ac6b593a91eee1f14aaa54fda9ca555c38a530f89f2475ca7e930eaaaf15c4ac79556a6cf1fac045808d176636a49b38f729b5319b46d45479a8c651e404255978426020aacac609258e3dcc7b682b30e4d564e27b8a36ab233dcc8a9558f842e3db2abfc0650e1955f63ff886705de55faabdcbd3056a109aabbca1b15322d9c58e81d91611545e0d681b702714fae415882f07f2491a872c00d001e43944d0526da6ee562c5864be589e22f928c4c5fd27f137ce0bd86529a7b478459047c5903e4faa3dec06b0a423532165cb470b5a2d52032c0c12a2e01946f980c105960194a8b87bd0cda1dfc3a291888f7b0b2ca8b80c100ca1ef43c5926c8f7b03043e287bd1a7a19b48c4d1892aa21c9c7e1829729d50196060863301825644a8b8b2305962cd43838ae116e253940608b7d2aee2d4c260957b00ca2c3c18c8b7129ea5584216865d123e1dfc51d557b8f164cac4345561ab1e2dc2a95c4c129e901963ff952b00ca11547e1552b8ffe114c03254f59c022fd494654eb88a2552c041543b835205eca1d538583524e129facb1725c23b94581532b8efe1d148a952d5903e53aa95ac323256944ae689912b03664e1269fcd3f1a25454e33692811b531c9c51286a685970b2ca8b80c11b5237ce6f991530f8a39cc0ab957ca2a70a543c6844f220e4fd43944da9aa2e030416591532a9636a43e287bd2655454ea8b80c10596113c2288fc30f16454c936d26d224a1fa427b957b29ea2eca964c4f72ac1454e06095170596113c2288fc31a7b1f1496a87ef09ee5544a9542cbaa2e030416592c92b2237cc8a987471a794b26a8b80c1059621bcac98df310c20b9c96485d119c5564e060959190de1dfc3a38d3d10c555ee73992d48597545c5be8b2316e22da432f80c10c6621dc5a982cb168a157c6d483f9103e10acabd8b0f0632230c49589d7079a31ec09e85ed0efe44942f242cb818221dc31995170595563e7008b0eaaf71ffc22a845324da3f0a51dc3f9103e31a449491e107961cbc7c742cb8efe2c8c5be83f9103e21a4431957b08561fa43ff8e730e4e1c949408b0f14760a0c27c82cb06320f2c2f6892f13b620baac6c4531f85562e18c896e94bf0e7c52f558982123a42ac3c00f00222682477c7ff11dd53a65948b2b15d6157ca74558596822cec25b8b28ab07022c046878b08ae21a2ac0c45310c955fe22a9238a6cf06042f584f7001e4d9aabdc6092af555f66e187ed1bed55e62278ecf0109545eabc87c5018218cca8b50d38ffe434aabdc5710bca05449fc5579aa7638ca64dc14b19360c02267c491099d55de43b80c09a7f4e148954a3b80d601b451d4d3d9a7e34f21eec67909f20f726edc7ef02be376c8e54d3d97ae34f2a6bc7270fe20fc269fc0690efe1fa491b82b51a7d4fd63f48dcf00c94a5e03493f49477535c94b806e90bf15dc51d42cb8fd6217c3ff82cb0bc955d6228939b002200344e352978fd213c494b42cba8a20f9422b40a197e626b43b680a105961eaaab9c28f2ad62f144dc4025819e0092ab8c195038955bea2a912aaadb197cab6460d976a18345ea883eaadb307c0128688aad70a3c8e5556982be021a781c8231e05182e305883aaacf13e4042556589e24beaab1c0e911794a3e947916eaac328dc8e7555fa55e4b1aaaec38b1a45539e33d81f081830304a73870c9f2f2de47cb8b24aab7060c0c28356aab32d0c2508b46aa032d442508b54a06715c481940c181825402a9fc749276d079e10f81e703c6554aa6ec33129b922ee26288baaa5b0cc41f74c4d8d1a3134912551f85ce0faaa74c313118135362f18d4d0bcd508614383e89aff328c6bf49f193e2270a771ce730f063b8a9f9c8c30abe2d4a060d51f01812e261fa839b08d5168e0b982cc858b0cb45c440c1858a168c5b894e716d2197c83b80c116463b1c4f1898727710b16a7382c527932cbc2d78b4c858b41dc16289e3130e17f4a6d865f27e50b1606085a327920b129f4cec715d14f262d78ec71631030683b94e70ae217f49f480c12072433c73942c5a0ee168c59b82c510362cc432f85fd2792278c4c393f39afe4fa29e4d4c1109d0b16aa09077058a2cc432f86cf266a201c4e18ca3277335fc944533587362baa162c571058a4b1c99a87492a7d4cd6963953d24fa01bc1f293f527e6030283bce3327e118be2ac952c8b4718bc5be881b29ce2da45b8865f0c3e5504aac857129d22be42d18b2306264ee4963944f23ae178c09e84f109ee01bc0a881551f8626ec3c18305052641dca78842b0e5e4cd29dcc61f0e964f222d1caf916fa206c5528a69144e187c36791cf0e96))) (q (q (ReplayFast.packedGroup 6 0x230c15455d18552248469655cf8732034c814d029055157362af8f039d8e3c0c4f05075857e01ba702c3230af215dc83a959f1c0956ee060881881e302d40be80f0ab2f0eec40b54bf8ff647f2a22ca250e554f361ce8aca97f32c5c59f8b3b0cbe2fe2843c6e315b53d56a338aee9e9f2b7c5908b6f16ce2bdc7aa93d08f7b2bcc70f8acc822f3d3c3058dfc8183030408b87bd10f6421a947c1850ca91ef608b80c110f618046a0883b1bfa145428d94bf0f791f2e43d928e822f045c3e594e525111f2e3e581170bfa4a2481c81ef0a3e4f34a22550785fe44b2a41c7091169045e08b95b0a7f32d3c9c4c5a91661045e9fc94e525121f2c06093f9022e53949c49596a82f4c240079416a71321d478687f710ea218c8878455181a0bbc3ca885f26124e24a0b491d923a422a997d32f10c5045e9fc94e525121f2c08b80c127f21c24a0693db28ce55fc38488b527cd519e2d48aea9f5b3eb467053f9a90615c42fe928928ce4fe2a41c7cb2a0e520cacbc0c10fee443c43a84f310c61e5c22b957d835a1462a83d48301821fdc08b87cb0d9e443c43a8bc7978e218a997c7952af948d691a855f103e0fe4398865f23c238bc4eb89871ae6230c64886b5062609745664bc7ab8611542298bc70f2a4cbc9c494e9801a26825e3c76729d2541c3988bc71632494c58a55078cbe2c845a8937716662bdc40f84b706263eb2a74cda7168548d6577831324692f1e398865f23c2207c4eb89d1130e2f1ca7454838f96570ca3dcf072b7a56fc9d85329a9064f84783947b26522db2a41d46516f551ee2509471916a2bcaa11cb790ed22e02a0dcf072b7e0cd2a09cb670ed22db29ded5bf16f54eb6045947aa48716a45aa51c5a4862bca165c2cb15913db6290876482c32d248658b56822f045c2b8816129ca16440b094e5022e4b1c71cc21b1ed90586add816101820edc60e4161ab76045c06083b70ae21f2c0b09039288207bc2f184a90eca163c957416181820edc2b887cb252e058471c94af0cf60c9c1058d8d0b221814963918f29065184a11957a9c73541c19480e5238a4b1a0b0c85f02c2134234ad47116391a4634a86912835045e9de811701821fdc9d694e50cda443c43a88630f2e1e54268885f08ae38e4a0986a70af2565aae5c00d2612428c2d889b6ab6756cc58b53bf801e4efa9dec11701821fdc9d68709075a0c8ca72866d29da5044a0d85790aee084c9de541f8ca2503e29b850f0ab5045e06093ad29ca1f2c08b940f1b8e2d5459b8f730b6236a4564540f81821f2c9d694e5022e371c7b98da921a2030408b94e51b8e3dcc6d483350ed21cbca0792611629503e6d491e50ed249826d4c3b901ce07349ab4117818209243368709009253943f587ed101a503c96894ed0d4e084c94e84f709e236a40378089010a556c07081552356045c0624dc78cda1a9ca0f821b04264a7427b8da9275e371c0424da98f3a36a2124c66d0e1253943fd83ad06463734a7685790aee1a9c12482132b9300e4616548fa91e292aae3c4a31671571615c82bb06b54eb69d695c3968e57065aa85a9166d4eb69d693b0ab0b2d342d48b2ea75b0304add83b7183a5702066c731103e4eb45058a4d15122cac58080cd07f20bf46cf53ad8e624eb26d3c731162e56146d391e0ab831f2c78395bd2b7f1cc42508b49275a2ce2adecb51168616a45994d4d80d601b427885ff1ad635324c6c98d1af938b6716882aab771f2c3884f079e0e2c9aadcd449094256d2852c3230ff6092461690a5036e4a0422e5587801a561a9d6d3ad178d56de006800f261200444db85a9138d56d656f8b0d24da247c70055b396862b5485a8b02a91b07cc06393ce9e0f523459047cb8f963c1aaa3caf5153a298450f8add163e5004a3e83972a8d3c1e78395b196622d042d48b4eab4b208c4ab88c31b5d3c1e3e580c119164f9c3e58f07168e03043828b6b0cbe2cdc5928c8b272a1c2c367887f16aa157cad28cab2a55569657d8e6f06265692783c7cb1e0d447607583b9223956be5e8898eab5b16c455855ab8ff6555a783c0c10e0a3c1c9d8cb2f167e16a45a64f078182322c9ca93b12b3a197c38595ab15a653a47838aeaab571c2cad383f90cbe16a4ad4cad715de0e5c1898d70ab4f283c5468a5115aa2bb452183970866551a9d8d59d01821c2c43f8cab19164e5432f86cf27622ca459592071602157cac5891ea763197c64593952b4e2b5c5488a5516762c14251831929ea38049d884bd123e1cec6518c6913da3084902800aab4f197c2d48bf8ab4b23044c18c20ab47180c07a55a18b5216c455d559f83c200eaacecb19162e55fe2d48b14aaaf0eb475e832328ba1fd40318679291d4e164eb8e5a8f9715c42fe8c570f964e142c9544da89a2c5aa95cb25166e2b8ca958b1097f32ca4581952b15a9033618c865f0abe22fc3f3895717e6129424f86b30d6a38f4263823517f203345d347618ae2181c22c460b8ec2182a746ce8d10d155067d6928ca18f0e4c1b640c1aafe5394aa0955701824fc2012c0d500492f9608380cf218d17563f785d517ca29ca999c319103e0fe48f0842d266556363ff93372b1a21aaacdc2f70eda367aaccc76304221a9aa1dc21b0d4d50165b793d1961a380456f47c584325012279c08b27a10586045801509e605842f540c18f8a) (ReplayFast.packedGroup 6 0x3e6c5898319217234ba7b2cf65162d391e7238b3a97eb2fd435c5191a3221b8c36d8adea3232ccc36e8ad2a0172cec71ace351575373610c94ba9a6315ac6984be58cda37325f1c21323212266069838917c5223e0089416819b0334060888f164a2dcc5aa8be511322e0480594231b7e278c490921507aa2c4290acd2f1c022b2457183b921b74ca4627500b96aa21fc6878f93966e16c45644be5911e2dcc5aa8b47164a030457d831307ea506c5f294bf1592346c4888c471f263e5c5c04f938ff621d49974be5964a2bec1fa8313168e157c5b98a6d16222264216838517ca2e049ca8f970b06278c4f48915118622746f691311105363e9229002911f030444783d5019a223c44c92151d7203046c78b1f164e2c8457f8769087221344f189211ae6402c56886dd1b5708c41c68dab1af9363e06080cd111e226490a8eb90cda402ca2495d708663e4c5858b6f15ba0c649088935126628ec6238d8e9f2710cc33690db0706205c3f58f930fc60c6418f83212b6a280c5408a45159e1da436e92612242385439b87390bee229c4429235898a2c1286dc4330cda0fe492f8f930af215dc91a843307f236fc93089e313d21cbc490889d0d464f44235821321b5497e21987e3063256d4567876905fe46646df4f9388663e4c91ac7670ed228ec48f93d09f270fe47c9500b876e402a90ac0c1261d343e1dc8818911f030444c888f297e55646878ab70b5a2c5a687c8990182223ca5f95592836343c5768f1f8b5a2aca687c7fb297e343c78f88b49a1f432c5a4488fa836226475c80cd24a2223c5038a85163e29249c38b2715d22bfc21c95a4911f0fe433680c11a1e223c5098b51152229545828aef16ae1da4216838524c20aa439789150d4607cc9124d0f87f219b49288a1f14c22a745a08af516ea2c2ca229401116a0e14561869505520eec07c8915244a0d040f980c70d4604d40e68f72911f0fe433692511d7203042df8d0f0abe223c57b89ff148229f457e8ae70ed23c146df926122422b344f1872f0e6e1ce42f685f711861a8c8eb88a70cca199c106925f1369223e2df8d0f0abe0fe49288eb9018216b4a4c87eb111e10cc90a87691f2736fc89089e10bda24a47c952159446299455095a51619223e06092510b7e343c2af866d07f23ae45bd94cf16263e641c28be5111e1cbc91a488f870a0fe48f092152666275c4e889db01aa230c493889d0cce223c1e554999d72526421988b52b2e2ad44fb8a3914ea56961c282a91242230c419908aa933533cacb8aca9a1f0fe45078a8d14a22d245768b0329322d0c3b48d0f070a0aa4930850d122a1ce4a54550f8cae543c2f3541ba8360332aaccb3b1632284c5488a5515de2d5ca228abca00719b43a286a10d464f94801541b8182506aa3dc3bb1031506ea0d8c2aa88b10ccadd541b8fd61fa43a292451a9a1a8435184b1146a2f12a09c385071e2aca9bbcc19199a0ae43ec53298cda1fb495c530f8cda1d1435086a327ca086c109929ca48b19b43a292358d421a8c9f28217041a4a72871d3e50d41402e10c866d2015406e1098c16a0174ae48578c170fe61d449874f4fa7ca369ea45944494af13cc435488fa4e2223a066c0cd2b85226606095468d2b0c641c295d0819b369c0668b4d0abe2d9458e83f911322d9c40f8a99143603042df869510ea2db4a099443109a498489089e313c21cdc39c85f71252224c45788d71212066c58487fb2b4d066e49083191c3a230c1e5819b205608d41b84695963a0fe444c8b67103e2d94060881907061a541af84570762556452b8af315b6443c189901b08562454805469587062c7440f8b090d2a0c6469a83bb076e2b045798be91bbf248480540cd913203040668b1f2a8e3c1a066cda7019a4fe25e3d1e113a2249c1fc881f085a4ccc1e580a721c5033644c80cd248a2f1c43a947a978f2264a3d80c108ae1fec5e3910e88af1fec1d68812819b197c6d388990182033443a95bf28364ddcadc8b7b161a526c59983bb07f20c6425186d5102e1fa4ad240cd9b4e226406080cd10320eec1dc8f4f19f648d499487671bbd033619a84a10da243443fb910f10c61d9c17780cd0322115aadcc65f103e56e2addc3f90626573a697c319071e34baad3d559102d4dde9bb84a11f3555661d883ad2651551e3fb88751021369e44c8b41167e2d0caac86d116921fdc43a88630ece369a44cc8990ff621fc6d7c0c110212266add95a7070636bc58f8b1d0cbe3d941dc83bb15d24944568889916293d9658c85ad156d36beadd95a707063d945858b4f085a0c642af8daf17d22b0c1dc83bb2a8e322c5ba4daf87f2207c48f892118d225bc32e8c8b16ea36bc72d4f65ab76569c1c18f651436297454c8b09085a57641dc83bb15e62b6c70089210552322c5b655d9969a16b45604f65ab76569c32f95d907f23d941dc83bb2b522caaaecc65f103e569c2af8eeb07720eec928896f123e16a490355a7962e2cfcaed8b172bb22cfc58b83b90776569aaedc3ad0762569ead395daabb316fcaec55bb90fe56ea70cc65f123e248c490896f17e6278c2b4856b2a8a32fc70c8baaabb7322c5a455d9903e2d045078a8d167e2aeca4c8b0316522cec32f83f906320e3c36a8be9123e328c63489291a6631ec6d9cfdf1b660f32aebd5b316815756aac8b3eaba7)) (q (ReplayFast.packedGroup 6 0x27844f18967124203821b8c709240d03864948c690fc63f7c3f0865d0c3e16fc63d91e107f2481451d85ed0bea1cbc1e583cd0f3a0f74a5886a3027a0b1c2ed84f10436084c815806f010a242448080e101460ca406288d901f2052c2d380710d62229c1b88a0297f3159406686330c62187c6c78ec713c627846b98c6917f21fec75a8f0f0b52371c5aa4f0f966e371e8f0872f1b8e19b4af04eb596762d0cada8b2897f3363c066861f0aca3b1c4f189210f96523c5aa8b0524ae38043978ad70cda2f9638490ae8f972d1c92f95b307721c2486d4565819a18cc2b2865d1b1e0924a2483b70e124c1485792b9008e3dcc3f68da88acb03343198b4916ae187c3e5856504931fec1d6824917ca52fc70245659df2159458947cb90fe1c1468790ca8337519c0cd8bf90f962dca5fccb4116ca03343198b7510462d3c2af86350c6248c454e8a1f14c2187c8d492570bda17d42fb872f0e621cf44538b6f10fe53c41ee80851956028c8708f0e8337519c3e580cd0c6618c431a861f03362d5c5aa8b4d2612495c76395010e5e278c43f89210f0656946558ad71c022c120cdc0cd0c663be45fc86310c6a187c2df855f1d6a19743f1865f0cca199c5b58b6d1532286c52e83f92352495c2198ec70bda17d42fb872f13c627841ee8c6912523f7c1e588ab114e016c141888b11a224044cf872b0146066c39f85db13422c243cf95ab064e082ca5e4ef9903e208c5c04eb597f2157c06686330c6218d430f92451df249b42d48b37075a1fec7c291a924ae17b43978eb507ba0bac1778c2d28c652bc0868eeaa4db03343198b81277a2db277cd26d2b2a3be458884a1161156565c08b6d16260fe4398831921ae20b2922cbf9019a18cc30f887f1956157c922948f8abe3be4a43c5a91601491643f8b13248a0c64687896f0e16247c7008ae497f31f2c06686350c6256ec3198b490c3e2d1caea925710fe1e0c39795a519562fe2a33caef28ce2bb277cc82306323be2982c21917c60a0413e82df04b13ad6982832306f63fbca4793af1d69401e33690069e1f2c7c5858f0f290d56164c7928caa570edc73f456586321592936cb7b104651fc93689e08f1b1fdc229878ca61f54ac5aa4d8f8e0a4c3a4c6c6d1131a387a2b1d5950ac6363cace4db38cbe56126c7c631066e363c300887b1a8220ec1618e090842061467193209b1f1f8c3ed86330c6218d430f85bf1b66363c50f8a9d24622dd45b982c7280246a492b884f0bea17dc4f08c6912523f7c96a95e3915e24248154d8f8b7e187c3198db30cba18c419b865f1b1e4f9c45a95850e12570476389e118d2478439786a12bc34f94a584d8f9b1e5612aefc83322015776385947a8ac7158cace557faafe2c62adac7692b69158eaca86310ac621ec300883b107e0b0c19b8e09084206140909320abb7576c40855d9902220643fd83bcab6b1b6c670412190f604822b2c55f2bb1158eaca86330c3e0c4c2df8db32b6a2a445ab8a1314aa2d5441191a908660fd42fa85f71d8e278c4f08915118631a449485650ac615fc7ef83cb068a22ac0ea888aabb7036c40c55b58abe0c4cada881f2bb325bc4f085a91d8e2ce2ad2c3052b4936ce1898a8d141e2d245a383f5104646a421992571d8e14344f08c69125236ca6c7c7051b1d575e5128726aba3278476355bb801a0044add478d90e61e3443255cf801a004400789b6ab9b0e6455a55bf877638daaddc00f138d3c461c29225068207e478855b98cda1d1494055b596aa57345c055a996560fd4ad455a785761f52ad2c70b0fa1566e4f08dbeab33229c455888511d6033c1a08345072e0812acac0cd27e1517621893d2833710fc0cd4bc780422f1aa16c4092b9d45fe824917e9e831fe47a04b8b872e2e2a76ec74d1db9477e3fd945ca2f30e948bc51b5904246d265ac87b1969226618888988d231a4c348405d8662017225bc6d5096d43a633c942c9f0315848ef4edf862e43a26a1c8011a8534267c08ede8ebf21f43af8e0b1a1155e63c787f710ea218c31986730c6e21940dd8cb11f4e48bc173872d25021454945536586d604240839364a4df44149374bc786322f1a759c81b1d6525668828958a0d30264834469588721a528bfc81f22fd49ae0af926a906700cc4194f418cee3d025c5c6ed171544be04b912e9c474414711491d870a2472a1ec7e328794c2e40f930aa2f31ba48bc49f5a20a27d2aacc6d12b351a46335869081431b440504273865a09ca9e1c08927853e160088f84a70319dc9c051d9852e476292dc71d24b5017614b805c95171b4c5454583866e160a872c01121c954a63369594a9b31b5ca94485780da215a9fbc1bb27ed50b63f7942ca73b0cb4a6c532586624e7209ad3250269477e40e91de9a5b0c4469650e98aca43a2771c0691dc5533e3cb9578a7fb0c4c9fe4e1b9c36475a601c81f180536361938d8ca66f1ffc99b4d438cee350a953c571254d3b4633d8ed086970f1c1a554bb8ce25662816c80520592e764008b9ca5c70c9c97147598cd61d629cac845272945ce0d491729b0f121c6c35175858645d2a4cc095012e11caa0dc76d14421ad2a0bc76b174d11660538fca819b0304066887b0c0211649e8c7eb10214e1e336874d0d424cbe7a786a2a6531fbc2bb8c16a4bf2cec55d8d2f160549165ab8b271596) (ReplayFast.packedGroup 6 0x26bc4e6897513721b6c3b484c10abe10e41c287cb106636da6dac4f923ae4be48ba943297fb03dc90a8bfd1b6a584408b95c11bb61fbc3f985770af252bc14b91430af6117c39691d90bc2547a8a1c5790aee1fbc3878ecf1c7617843b383f329aa1cbcaa6881b1cb6274462384391099376e08b95c11fe63814199815f2a962fb43fa842b0bda376caea83f32286031c06280f927ae206c41789d7130e248469191c49c0b52bc33c84f923ae17fc25c8a7310be44ac2684db5865648545fe81172b8215946da87ef0af252bc14b9383085657ac27b94d50e5a1cbc3b3954d103621349c689e1075a31a47028e5b297e0fcc6c68710aa9b2dd45ab8b3924a62db29c6c81b109a278c4f0898718d22eb48e253838af252bc3f7870f1c76055c2f094d52bce02741d6823f1c0a1c44a5f4db5865615947f994af02be552c2f584f72bd52ff63368bfd0c064be47b9954d28660a3ca13922109ee176427c94d72a9602143ce4bfd8cda2fb48eb8bfd1b6a055c2f08f7329a936d65fe87f3283a475c2588bed0cda03dc90a85e709ee156c36489b308be4a04a8f8f73030a194a619c36308d926ce336870f2a7a42ec1f8871d17b51b263f99383085650ac2248c332b9226dc00c802d138e26bc4e689bd12ea26e4af286c91fb6130436d838307620ecc20482a91c2a3f146da89b2a7071c3c01c938297fb475c5f6866d295617948cd922119be0f9c3a88bfc81ef057407b87e90fd61fb42f285ff25f245f49bad427051e45d41f745d58d4a0b0435040f7a6ea022c044879d242a5824b05958f271a17542ff860325f23fcc14794af239649ac8c980f6a71b58240ae8bed271a17949fb83710fe647641f7558fa42a582cb049375022e57045fc9611011602243ce90570bda175497c8ff3051e52bc8e5926b01ba0fcc0639142a0af06b4045938d20ae194a8a1c1172286275c4c391c52b1e583ab08cb1303362c2ab07c311070a3f32ac7c81b27ad450e417881b253e450c5b65375a42a2fe49ba808b01121e740ae8191283a5824258958f04ae582c215960f010615e41998cdeac1f3ab4868866d0b7e0cc414b95010e4e0fbc0f8872f07e607cc7c9881b1cb6275c4e889db122a311c44e947f109a32542358fa5059e4894a7c960d960616b455a4f939f262d52b05d60902ba552c3878082ab1f58243368709182e563c10692f917da020ab04c0890116173a9bac1cb26e9581e1dd8e7ea6eb022c044879d02ba19b4a0e855b0ca6180c97c8f73051e509ca6b4bf982ba0224195844b17f20fc485d954b021e4be41b89374a42b21ec3008d41242a4bec28d86509abf2dec5b68d5f1a5158165bd873116d9498e57a8afd15f6498c579560380d601a43b2560185da1cb2affca1b14ba2a645e554b388ba52caafecb2515c6380458852218ce24882a8fd51f07dd488e5b98afb15c6488c58847d98fb21f3c171830888c32d1c5b58b3709461182afdc30504fd3fce1988ff2abf3102460d542d862250b2a02d405164157de5848e0115b557d65688b1d00fe2bfaaf9c43906d55226a448ee728d2214aaf8cabb071e2c0a982c709076e4c12af7d19116de2b7437a8b309c6f0ec471b523f8656112491f55ed870a0e345664d23870a348aaf5c44908963e12af4c82710363654a4f55e7858610a2604c2c31811579601c803b06f9578e3368d9d2bc617a26bccd7910993f367e6882eabc335741f4541dabc25072af1c1571ee55076336874f09e250749d994b0abc31d3c9db553f863a222a9b0c3250cf60a5caef93610f02003c0ae83ef2a7e464aaeac15f0fde376caea85eaabbf1e0c14a9360822f045c5a055d589e2464a604c7651eda3022ae4c7fb1ffa159401d95c8aba719b4192821325d156d6034821b183156ce8e189b8ab570ee4aba541d8cda1d3c278948b29623674a0e84e90bd6057ca6a55958e120edc95c5575864a464c8ca83570436039c03755018cda0c94109829727fe1d443a7927ca9e31a9c0f786a2a14b3c3c50290a52461462e16782db05b224726f5cf3300223e8c8a0918b1bd553ae4778b0ca9d31cbc0f98e48a99f1fec1958378a84b1314a124fff844e3ffaa5ec7fb076239faa47c705200d51b618883852bbe1f2aa33c63d2863114443353bd8622230a936cad5072e2c0c97083112201182e30592faa48b0c4421c838526c918363069214a4770bdc3d55215907650c441e51f388a2429286dd0cb214a561c787cf0f0666057c6e150a582ba1c3c85250cb889e4e6c228801129d14296044863d29d6173e27c85ce9e1f1e5c14a94cf0cf23ad627c872c9b8f113caba4d8f9ae624841889159118615a42b58e9111161acc3b588b697f31fec195837b24760e0251dc84f1096236621587671d9d1f2e40d831108720e14ae945658cf247ca1b8c4f9052e020a124d5011699066ea368b10822f57545a440e1ab3a033431986310c3e519c0cd81171df203845ba8b73086646a492b884f0bda1cbc4f4889d1b1e2dbc33683dd296213c480f821915ba42949088b0a822f21ec08b40e1819a18cc6c7824917f2363c066861f0aca18cc76389e1125231a44f189210fc63be4318863506961f2c0708a9114262d549848c7b23c20fe49028fdf058e17d4af183ca81c3187c3198ec713c6248477c86310b520dc40709215162103861a5861f1d8e)))) (q (q (q (ReplayFast.packedGroup 6 0x8f607b887f013e07b465584b502c208f42ac87c706e2117ca9e4371a3260c940ae837107de0a3c97c423d90fe08f2158c2c126d508f69b0862f29a6464ca9e87d52aa2117c184956b010507b607b84b502c221fc0f6823d0f7e0ac422f81ad0cb10ac607b84b5047a21fc7868bf90f02223a11ec1ed01ee027c25a823d08be05740d685d90ca629ec97c82bd05760ac466b83ee8bb3027c2b180f7194212d40b0823d08c2331c0f6845f036e05743e383710bda4be4230881b051e1c9c32e87f121d20fbc06383f30ba2175cb078aec8baf148c40d960f0a9716a457744cf969a286c52e8a99099e2bca291cb2b149a2a245058aeb099f157c3e5437182ba2fb49b985e506e21fbc393423d90fe0cac7868bf9111e155c26787d506120aec03482b10479133e2ab887f29a508f60e783ef0ca617642eb854b099e50ba0f6c0f71942158c04f84b502c221fcaa585230ece1efcb05865125f24dfc0f68461198e1e0411e41ed8ff60cac786942f02260e040f682528a4703dc04f852318c20c2415e82bb0562395a663cb7516922ce45b68b1315fa2b9420495ed06223eaa630cc610aae56da630c4b514f721fca6987d48a47582c25ac6310c6a56da0b0c56301ee21fc0b0845714f6117cb049361096a4fdc041852325f2464cab54a7b81ee21fc0b08d0f064a027c2768a7b2c161e042e94a7b9cba54f20b0c09f01ee21fcaec809f009203dc650856310fe3c3440c881108c21fac0b0842b08be05740e581b70bca04cc2f6860325f203d4ab58e7307e60aec3e887671caa26ce40d8a7a8ba32c14a438b0282c31fb40b084ed86120ac415d83e882c31fb40b087672c1613b411e931a89db155c742865125f245d4a3a423d9f8a561ca2d923082c339743e88dad02ae39ca04fc0f710fe1c2c4d980f7194221fc004870b28f6027c3188635111e0c14023823d085615ec9ae82e72b4a397413d872f0582204403787ed02ae0fbc1f9816109da2c0c5a38aed1c8e374a276c4ed18c21742276ceeb160908f63858ca110fe08f4408427f8582088a11ec3050e161fb466395a51cba38143f6914e813f03dc43f870b28f6011c004809f01120c1473083b704fe0a049ae823d042a552c04292f909d9398607b809f060a022443f870b28f6011c0048e610af64d74ad2827b05824be49e8919a9cc303dc04f887f0e1651ec0238ca11cc220427c2c60b26c61792730c3050e161fb466395a51cba36b4702c15700de579ca104dad8fd645f42f24cc781120234174923307e20fa413d81570915027e07b887f0e16027c4d9c3b71031027e07b887f0e1651ec02380091942331c22f809f0aae26cc30192f9060e3a1415b82c12bce09ec6d683e8998f03dcb05842b02ba21fc385947b0012328466387eb0fda17946b585ed051e0fbc1f988191c0a395606d8afc9c0b38142e8881b18c22bb47238ddc98c33bac6304e05ac1a2c12663ca1501ed31865098a9114aa2bbca168abc8ba32d545a38afb11322b222b1c0f710fe1c142b185d10c6218d47028e550ba63984630857b05c20b9c66387d10eb649f2630cf8502ae03c4666885700de15646308cc69f0b0c946cc83f123260b746634e618e0a21fcaec4e559c0a03dc382887f1a1e400a71bc0171e7d381607b8ca10ac6174431a863110fe1c14a3d8047260a027c3a2866d220d26ce32b9511039e17940c28e608ba3174407b460b97da0a4414384ed0109174e98495cf0b62428a04fd239261256ec98d91412146027c7ed45d190fe523c3a295511a0e3ecc258456381ee1c1443f87fb1c6e115c80140f7900a03dc070c56301c103de07b86350c62187c30585ed0ba6180497c85d11f0a045cae093d71c0a57a44d983f3064a547a702c32b2bd642ea2e8c60b25f203dc30185d11b6719b41478f730e551b2670186498e222042305c6c90c1603dc31a86310c3e26bc7c28117052a57049eb824913660c942d689b5077219243f48db3232649f48ca82c1230536ce192806d09e2554c396872f0af63954702464981ee187c30586c9135e045cae093d7136609242d689b507720c9431a8565096a33c43228649102e46ac388827526fa46541f9951b0e5e38124d9d611022e527c124881b13c627842af898718d2471418888c31b662d945d78b6e8d930cac3fd860b01ee18c42b289af2bd61b246e7867b238652ba4d7c87b0c19182e4d787fb0fda1fac3f4860b01ee18d430f941d2bc64f942ef89b308be4a04a8f872f07e638149f3514392224892702d49f13c231a472d95c2935f182c07b86351c0a50744d783252a0254f466f93af08bd3816305866d0d91182e43d860b107d26be7028cdf1fe6578c19984f9135d38162bb85790bba176c4d78c130af61c3a364c0f70c6a18c4195942f1ffa15942ee86c89bb7380c3884db58baa1a8428a806e97fb206c66e49cd936a16b4124c249169d271e1889212936b2b0c56284a1158103de90a80f717fa1fec4da87ed0fd61fa44e385ff25f20a3c4e6857b08be509c9ba925b14e527363f687e92a5e45f48ba85d90e55271e5f685e32956466c702800f00ba461c15f93fe936b2ff43fd87ed0fd61fa407b9215136926fe10d936a936b26d422f92810ea226de97c919a936b5074aa5952f2a7a36d44d7870f02ae3dcc245901e935f26d44e389bd137e26dc00c8931005a) (ReplayFast.packedGroup 6 0x26fe41787312715148e04f81e7008a1fe431a82c7181a148c158c793052a1cb415884f90079148e31a90f1001a00ea171c2e305be1b1a25ac2e505d21b1a0f3c045013e1fe4a7181e7011a022c3f993b30bba09348fa41e7813e393404f80450a8a15243fc86c5011a50bc89b4045813e19cc04f81e7008910965ab8afd16262a0c56541e79c9a13dc3c8959327664be42f14045813e453402240e1851e1d2c3934045813e1fe40708013002e1334022800f0f26524a022c09f01c2148c4db86fb0e064854212942b052e0cc400b801302ba0fbc1f991d90ece1b0402281f1096a104c0f349b786624dea291c09f242a0384212829706621fe4606844b02ba0fbc1f989b70ece26fc29184b5276e464a291c09f0ff2303400b801300890b2e40d8e5c808b06b40db842b013e011402482cb20ae568c09942cb8596148c40d884d13c250246348e5b0e622cfc5a68af31612226456049bf813e1fe400b8013137d26de3fc80170c8f13343624425ac16331a070c0e10aee15e421244618aee15e4041899b13424ebc39890c505fe3f6c6cf83f308c1038604f8c610df61c0c36792150ff2191c4db8dad0ab603847478bed2ad600348ba915c9d1f3a3c3b387931fb64c6c91c80111f8a206c87290c500313a3e66184f914e50386b0480e1010606b419993b50cb1318690a809f0ff2377c32389b71d1e3034aa58c6100761d4427c80110f2629ca747c09f0ff2377cb049415010539860358e8e9cbb45a44264e4d89ee1e446094e478a8614fc6a14e059e722b926efc5770af200ea606c2c7196230343634dc7aa3e49aa01dc03b007a1b2a6d6c325181d335e17f891c999f2bcc1888b0898c3552cb05915d0022003c01e8c60998f3b3c3c9800e98c34c8ca494bf9887235e2163c6cb24661b12022c7030ff2133402282c6937f19ac26689bf182d2f162a1853f0d8929ee36385470d9526feacf86ca858f133401d86ca819b1e54228844f273637ac0089587001a48c491c8fc50032197c398898c813f027c3198c8b013e18cc0669215058e1fdc43a88630ece443c3ca8451089e573c9cd8dc70022561c006923124724c2400c873124a5223ea0995cc858f027c1639217111d0b1e04f8633019a443c228844f0fee21d4431890d0ba6150c29e950f058e17fc30192f90af226fa486c3b91839223e04f8633111e0332163c5eb02be0f8c16387f4911f18cc90a910f089a113c3fb887510c6204438494e504ae158c29e865125f2223c3f793b304225372447c543244217ac0af82c72255158e228844f08563f6c9cd8deb0022003491892391f8a158c00c47d790fe5772323c06d0bfe466a317c9b51591176636e8d508baf2dd45bd8b1315fa2b942b1c40905fe08c448e454b96e62e045bc8b1115f6488c57194232bda0c4449186dd04622fcc35a87db1af1148e5a48b5716262bf4565840911311346a8f91cb06620212267c6dd218912e61888ef685e33c7c57742c78cde19c404342b18666333a143c23104bb1da46bc40e18c6a582a04fc805013e03820f6ccf504ba2cba0b0c28305e103de5a68b2f16ca2c24a528ada813f03dc0b0878301ee21fc2b1809f03da058414382e105ce0b1c15844b5a3260f648ba85150bcd0b1eaef93610c5e19e48c991cb01090ac672e87d1232649f48e5806905610a1e04684d1050e11848c98559058d11861928d9907d2055c0af8d5d24a90b1e04684d110fe152a12ed08716c907b60b080f70f06058404f80f71942158c43f879f03da187c2ec842b08920b8417582e708c2331c40d85d70d9e213c4f189e1130e24846348ced096a174425c82c701120234a318727178a19743f48085102a472c1c183bd07e6046c12e44b9968249b4576425d8c16206c42789e118d220bc28689e9113a278c49089870a46133c61085f70e7a54e4235846d1152237c48681c50602065412e836e896b331c04684d10e5e396c1f991cb0c5e12e425a45d79942118430f804910fe1f5c3e886470e5e576440887ed0bae472c42fc3f30c17206c4278c5d1cb517660b0808d09a203dc2b1887f050e0efc40845d79d6204cc72880f50312547a1dfc7ed0fd20dc614a8e2a850f0a543178287077e535c0af83708a971f5c3e782dd050f1d2473984b902ae4d4c1b8423da27a0fc20f6c161013e03dc650856310fe07b411e842b08920b9c2308cc7050e4e943e385d110360234268808928c6217c39393af010a19743f487f102be2fb48e585ed07e620541c1854b16822bb46ef926c8a97148c2eb80c7018a03e440d8ddd0a950a1ea699022847b058404684d1013e03dc2b1954b047a4e941b8423d90fe194497c828706061f5417891751c9a0fa4195825483db058404684d1013e012407b856310fe08f42ac84b903da0b8417587d11ce61d2c25a86030af2466a25ac089011a217c3a58085044a19ec99241ed847a15640f68089194221fcaa58119096a180c32680f50266576225ac60b1f0a055c03783030fa20bc4af38e4d04a90dc6767885f010908f643f87d7060654320f6c089194221fc3fd832b1e1a1124aa5811307020b9416f83e907e21f440ab95e682c3027c2b180f710fe12d40b081ed064a32ac11e87bf06e2117caa586510bfe180c8c995e126d50dc63da81ef0f7e022cb0584d1035a4d84317885f0ca6464c041956b25f1)) (q (ReplayFast.packedGroup 6 0x41a46f35249842653c2917c2ff045a3fdc238491392de244c1b4522387f22ba290bd40b24a93c9e24684cc81af3c9c06b521592524f4a909c75b0fa547d633586f90d890f2618983f5079145fe82494ef22fd47ce0f48250a3b3052c1e851cb8cee292a8e3c219076a0d5287cc32321f130463fe8b9d048e47149968c10a38b091c9a050f9821e43e28e1c2d1079534d669a8b08a3571bc43798ad294a71e6c5bb8b670dd62cca3cdca530f362cd28cdcb3509462da28cacb4116062cfc36994029f230fe47c84a538dca294a8c4cc19042e01ba873c66b21cd45de37d866b058d45ae1f9933ea27b1d347ce86970d4d44ae3ff9580a16340f459886eb16c941e6ad48aee92370fd448d4bab8ad61f941c88bab26c9058617981609e1f3a4c59886f116dd3a3696988069bd729f483c8a788e3f0c1438f4d6babee2c726a6d3991386328c965957716d534fe5b58fcf15c531868ba92bc98af2dac6608b7298a34eec5c28af89767084c8bb463d98a2201a319c66b238d056e57b86e515e5033633a86770109019631e877f02b6019431980cd0ae217f462b8d4d10ee2ecc8eb916b10c63a347e187e928821d14a3c463d8c6615c40ad8d4d0bfa2ecc2ad8c57216218cc2b8815b1a9a17f45d980cd00ca18f45be8c57027a475c5918fc30f2e56345878c610cda51e4397933298c3033403285710bfa2ecc319863d2b1a2c3c5be8c57027a2ddc0ad8b2316d21cc4999415b80ca03347878deb23e63f0a032c63318c203342b885fd18ae2ecc8eb85e309e2056c3bf887700ca45ac43187e91a7e44f43a29479225534fe07091ce82b734fc31985fd23ae315c6308571232a03048c48d6b02b61d448528082a31318cc8c491958c6617f42b88bb318ae3c3c0ae89429a7f15c42fe8bb30c66178c278855b18ae42c469f5183962a2c7425b8b189a7f18cc2b885fd1a7e17f42b88bb31e1e250a8beca2528d545ae8eb85e30bca13c40a88e7328a144f62b88d3fa3ae510469f512babae1a8a6f5c79509ee304c6f54d319a6225ba887d03d0dbe1b843368745215e2b4a881d049220649c287cc3ab06f543a60c48ffc975710dc5d550db808e09ea852c67104221a8a81ec6d30dbe2cba7fecc7300de210415f86a29f0b0c1c14082c10fa53b2e1da92b89c3740f441f4cc396d62bec8758ae298c315c42fe863318ae2ecc8eb8e410366133465889f894a71bc4597479b8dce2da23ccc6750cee020a3c6ceed120d1d865bc8d5115c51a5e34c81ee8c7b21c43b0463b960243bc569403b8cd612b491087f5066600ea2e7c6eb0dda2b4a066c0cd0fee15c43c686730f1e173c3cc863b0c7a1e6c91793c518c23c7434b87268f331e3c33987f71c821e6470d84cd13f21b149c082eb226d1e6e2e780cd0ae22f7c3c786730fee18ec31e8a530f3648bc2cb9455016e559a2e7c0cd0ae22f7c3c786730fee3fcc78783331bd6330c7c285ce94af123475747998f32295a3c6c0cd0fee15c484386730f1e2f7c7fe942f198613e47658a3721a61e34963886d1d2e55ba843c32d26f541465718b6b164a414457d5081a27a0e02066c8750199400e1cb8ab09f0b18ec31e80109e3f1024b074deb8ae218ec3ca84f7259217ac33c95689b5f197c188928d03fe56ba5c9c5b11665281637491be8eaf3f148a08f052535183606f85948ba715c48d380eb0772557c1dc8b9303de205a1b9c9d3123d03361b987f70ae23fcc7879467019a380c31988630f2a3c7a1b9c7f70c6636ba066c7f7019a0d7c869837328ce11345028dea86e715c43fb80cd21a63c341b98867140a18f42e945639f0a4c221b9c7f721a61154319886301821e54409800d06e6532492440cda21e03343ab860d0fee400c84088630f2a158a840c63b0ac503363fb85710eae3fcc787860d28ce400c19287f51d6e337c32e80cd10ca281485287671bd648e40068fc521b643944c68018819b03343198862819b1d9c066475788b6400c3fb8811018218f4843863b10ca1d5c84050878fee2044060900310c215c4408871129ca54a42c8508190ce2194502863d0f2e48e4918800d1f8a004494d9141216a006282bd0390d2e1ca2801c63319151a5e81c86970e593ece1db90f89f574c3c5b94fa7a8fa2c7a7b0cf61206503be25680ee9f0b16c4ae74f1f8022572a77bc4c104620e4c08190812519365637f8d949da71e4c8b54eb1899a0b1a60bcc171e7e087403684b09d1f091c1d88e771ad939369758a4a9bbf1e4c3964d958f0a4b323cdc017001e13343cd8ed2998f19cc01d4c09a92e11aa2efc1e70bbb55e404f41e7813e19cc0f3459d9242348a291cc15001d0ac640d8d951095079e022809f0ff2079c37f8461056230542ef800e8563027c3fc804503ce1bfc230877d0b3a18d415844d188722c42158cc0d05624b32230c5450a921b120f3c9af03cd0a465bd8b6d0dce2ce20f3c1e7008a027c26887f30aee177423085230ff2003c14883f105de1334769446189a215e42bb87f303ce011404f87f9275e377c9518cc3137a020c00c86cf0e061bec3b38cc708c2572422f44d1813e26dc26845df82ba148e0dd870e89a3027c29186fb0e061b3c6d681e7008a1fe4663915d0f260a5439685df09f230242684cc78c6a43c40068fdb245e4c6c91c8fc500321d9c40d90e52189318617282e91f4d) (ReplayFast.packedGroup 6 0x21346bc807d93c61f8c03e41018e121d34a10938681fb20940a281c1086218940809215034d00f61898567028e03f4064909d1162246201bc313187100b6188932280231c1466c400d9f4600440078f33001a250c01e927d0ac6428c01687fb1e1a0eccaf2837710e60cac22e402d8ac6428c01e927d001a003c0088943261226ec8a0802d26361fdc6ca887318c6380c67892312b9e1c147e28fdb046213044d08cbf03fe197c4c78997194623fc34684dd26a900b68a08943006e158c85183b91fb60c441dd8fc5070610e4006800f002256dc01e927d12ea24c4016887f152e48c4118836912420aa416589bc806f45042b190a3007a49f4adb8011001e003401b8a2913790b2e3088ce2807b250c98495cf007a0b2c2d890a3183a21ec98d92391302450401bd5b70022003c0068975006e24c40168fa3026e03ac06387571fb52606008800f001a1fecaf2832b29651d5e21c8385062240a2165c03d2b9e1e7c4a195b713760044007800d006e3e8c7998819102a1fa43f687fb0ff21fdc8a0923126361e7498484c10ed216c48518139026e03ac0df80c708be3f6c21c83851b6e08c47bf899b13021c244ea8e2a807b573c3cf89432b6e331c01e87eb0ff61fe43fb914124624c6c98487690b62428c1dc83bb0eae3f6c7e2923908720b2a01eccc72b9e56dc008800f001a00dc7d193090b62428c95c803d137a18445da883a8eaf18447e1859102624d3c990403d998e250cae7800d001e004498485b121460eec7e282ff07723f6c1c1879f137600f42048757246245dc4d090e503fe51443cc89371356362c98d47579fb656dc4a195cf001a003c00893090b62428c2048fc505fe3c348a08fa3006e4ae4408879f0d5608c43ab86c9123a4b342158163041219b47b986a7095e361c66bcdb300dd331eae793090b62428c4a188752636202c407800f00220034663923110f648e4a5f83b9077645047ed8fc5046210e42048cd6a57303a40e681329f8718442c9494392863f0a4ddc9bb24624ae47e186df2b9d4ae64dd9231001e004400692b900321b6cae752b9ab9e26ec9188011001e0034371899b261216c43eb90a29377003c008800d128626ec3fc86cf002200340078cc6a4f7208431187691b92212a833c069051e48da32bc75124f5145e28b851d0cad27564ea89cf04ed35ee19192b897930e5c17f81ff087233dc1888d7b13c644b41148987122a230c202840720ce0d0c3308bc8a55b4ab4770551b869a164a636cc6d100d34068ba818d0cf23402a88d175031a19e43538d018a3a121c680806eaa1f15cc256859722ea1a9aa86c3dd2b65540654a806515594e1640e8b1300ca2c1a966c697251139366f48ba31ec5295e28e85928f33429c9c2464793a2311c76140cd94ae03345e28646819b19dc3cc80cd010e4b32059ca4b016639327cdcf9b00ca38c2a77c72f1cb551a63be87d0a33b467458853b787de0fa40d9857a9f3310ac1f4834a9c6338c49db8b3a86973e641a59468a9cb3a9c5a554e38ab21f62a6bc439160d38c69db8e30a9ab4fb44f1892108720dba7bfc3111efd534e9508b812846212a25fc231097e1dac35c54c9881244e291ed0bb247a0faa70dc6111c3552be67b84390b3b16744f14f7f87ea3dfc69053ed9b7e51a44264d379c862bdc6918b0c8e670d7c19b8b6d193e1ccc5bf86eb27d91cce1888b6d170235cc48a873320960e142048b7506820cfc32f86d5018e07cc0ff8ae50e162d5c69b8817217e089c3f582790b260c1c963460d8aea183285fcb63254242fa399d3e716da24541dd83b315ca2c4c0ff922507e610245c0906d122a2db41dd8ae503fe0ecc5899225081221ec5c040818e660202a52c83f0eaa382aa49c409122a48940f9838506220d0406391630e12581c3f487eb0b261a8c3a892aaa8f342940375475844e2a8aa35c21b00dd519e0f08642a8b707cc1a3545183fe1ba439890a6a88312f425f8ba8a84f0d342c8542190f6507641e883b0832382a814c40920512a3e8ba8a8ea82b1fe43818812a7ff19cc9f8c7031d1d4f5e6a88da11b7d070e235846d05ea070a9e8cf9f2c01125e3f887f3092d4efe2d593a4a76f15842af8b4aa74b09245ab539b802a04629c6c83b0a36196a9c1c53d0a9219629bfc5730aea26e29bad37526fe43429c0c0ed075a334c9e783570d3a06342cc53758fd21fb4aca937521a14dfeb03937580924b0e07683b9258604ea9b5c5b116ad4d8e18482dd05c20fa2602c38d046230146be53618ac22d8a94cc87b25314d7630a8dfca6a70eec740489991323a0404f489987624d4c0f38f99076e2bf45898b4907762b2c59383f511322d5a9a9c3b715fa036c5a483b116260eec56580d316c6345c5c092a1081217bcb07532d8ff219ac37d8a7b21cd4c963f98fb69bb3102417f8dd908d5459e204843921fe0aa44ed89151242227419f916722014c8e1cc843923424c3e49082a883d707ac3f687f30fe229ec36387930e323fe400752eb8cda3dcc353821b04264a74289806ea597062463952a3832e06541b5519b9692571c5b64c49a3362d122eed40318924a92032c0650bba4a8a964c38f158d4a8e951806527e13a763a58e9d0fa14af610d86a2a5470194719527d80224efa857c6fd215d3fde0c981691fed49ae2d58b9f169d44a639b9128a4a7))) (q (q (ReplayFast.packedGroup 6 0x19b435086a31b4e28d49cbcd870a861c9a713c66d0e9a3e743508da7146a361c2a18e2681df0cdc72a8b6d01de49c42b8937f272e54dc7b38b80aa6f0cdc72a92710ae24dfc9cb8b63070620741b95397852e19b4350958f1b0e46e21b9c4090e5e1d147b98b7b175a276c44e8e05085638ec0bf870e81df0cdc72a838316da581c1d88acb06e63fcc66f833301de020a1b9cb130cda1fcc2b8937f16ae0a5c10681031f3a1a8c0f88b8125421cbc113840906e62a8a938c66d1fe6337c79f8333095a020a891c03b1e7d38de53d86cb0c864f1471b46c1802e004cacf86c10d45424e3c0878300193cde45c8ff89dcb21ec7864ea7835a06ac1c049d5a12620aa368c6d10ed654dc3d449438cbe198c11c4813926e275c938920512851eee04589d48f6f2bc457e8ae715de2bb431185ef24c912767538dd3160d115e443849d115109fe3a287470e5e10ac3b387830e361e043be87b50f6e1eec38c877f001a06cc0dd959308ae09fc5b58b7306fe0fbc3f987ed0bd64a8440895a48e670c941f7427f8efe1df43a387450f061e0400684571dca0dfc3a387450f061c6c3be87b50f6e1eec3bf8781001a06cc38c959308ae09fc0dd872f07de1fcc19285eb15fa4a84aed8afd16260f045d68b3913ae1ccc9f3427f96ea2db432f872f06fe52e41f782590fda0c94409827f15fa2dfc13c90eb15c93b963c18781001a206c8914d9b863242e4772445788561cbc3b387b50f6e1eec22595a91b3656bc5ba845716d9366e22595af164d115e32f844b08561cbc3b387b50f6e1eecad495af1b36115c5bf91e10da6275c4c38d73193e307c35a8807272e07cc11395a29b372bf479b8ae500122dfc8f086d32662366aad7c44b1d72448e0d681bb0ece1cbc2158cdd0bda448aad4cb8116d62dcc59293952b4a115c57d8f3700122b8aad2c65f17022df442686d313c6261c6b98c9f183e1ad4048880703e6089c57195a3870609e2ac9c1ad037645d4891558f8fde1c9c2a1872a8a2b1c9c396851509f512e625c8cf6a3df10248f7434f8fde464c1a785932b1b14742ca514f8892453aac3c0e9031a164aac0c2ff0dd2098a8b8d2fb10f218648b85479877203ac09b4fb78c262d224dcc5911f6e12bc7b99479137155be045808d08b955ae5998b37165e1284598433b930e25844618c210676161aab4c3ef07d206cc22f54d38ed2383a9ecc51325154dee1988dbd26f54e26228844f001949563ca800ca2e74c0c2c98fb701c6020a5f6d1d717da020a72dc4a126f232fa138d4bf10fe0cac3fd9569013e4a84427884b147610ac3b3837906f603e40868e31010619e49da8e2b09260b9439282530e5e39fc138826d022e0924539806b22e649541f994d31cb6275c4b393d90ed24e22a69d4d316e545ce728813b1cc245cc1f5556986561fec75b95692542213c51d842b2bca04341bd55698ff63adca5f9289259a37d40f74e519ca248f2ab3c323263e0d5c525820f084d54b63fd8323075a018c04481b704a6027262cc57718b152e614b952c9e8b19947a253a1a7422df2826d04d15892e662598b99010540b681694b8a6074aac981555faa9a554e7b995518d461a8410d84af00dd5536076954b8c26164aa9ece0b22dd54a698a872522ba13ac0064c238fe6308a86cc673011a1e4486c535d8ce61454945935caa2f441450d54b39d3e20b2a52c7ed06a950863c88793001950762bc857701054e1e3f98590a6bb1c64362534f82a217a2991ce6d00194c863a485590f9d4c6e0768596a61320041238701186d49f65a285ef16bd1e1e3c48787001930de3398c36a473208c4128b5700ca2d2a0efc81d125625cc4eb83cd0796171c41881df090214041518f0aa4632af459585b71675485e5be82b116fd48565ac86e915b1310e5b78b0d18862b7a8bbcb1906322c128a0c0eb1f8543962b0924ea1474b1cab740ef8fe603ba827c03100662a8c522502f90960b6c42750058dfe1c0c45a5001974e1dac2ec4fdb990a00327e2c1ff0c223f0c2c880c70932400220dd41d18e6185c20d883e9f472c4c7078b049d571fac68791a701d63aac9554f43908a21d4aed49898cda1d3441d86a10a3a2622799c7a308e539c643d8d8b07e6158c6f88d1b122216dc58a8bb90b6e2c046978b2a9b2b009c5a74d8b907e185c7384d6ba09e2b626aac5a9160933663948bd30faa12542ab84fa998f2484461865f1ad530e601487270e5218546aa4a9789e621942a488669423147c2c849d5811a117a4dec3ad06ad26ee27d8728810f21ec04341e78d3e16620f1c5910b26147c87e4087882e20fc0f1808700ca181c0f341e3882e20fc4cd8325002639c4034818b03f9021e20b883d107e14844cd832514220adc706806f242e062c0f181fc810b3a047228d5c8107021c042808300192686a8b845e9337105c5fd49818c86123c365497596562ae42d68b28928744a4454453199961dcc29886b892631f8c18a831711163d0c45b87750d692466438802926ba20f2450c74d0cda40120d0c9c1177208c41ca89c917e61b8435a87e306da0da40d086650d7208ac63c85af0206041c7488885114240ba458c7fd0dfa19ac365430b83f23d4c4b742bd857a0c2a2b1c563283921ce2e5850110550f4e1cd82a885430f4c70e82a10509006e380801a8ac72f54a5241a78462) (ReplayFast.packedGroup 6 0x2b3457e8fa50872069aa28c31125420d7c355924b0872152c6bc840925c208c44d985ef15b1393637a84a31c994fc61889355872e459a9a2c311087244b299dc397175e1024a2889d69c9b1cc472652239f2e2dca90ecab10b6e2b4a0e7d57d039d452e2f78dd8a00724d48044e5f95ee488c566933b15e534463f987ef27e118be3178aca996b034caf78d1d13ae258448a858723de16dc24c81f316622ccc59c8ad30ed255ac72f90c4913f1ce4205889e98ab29dc8018ab294ef0e641d18acc931328b41f841cf8a32499c0e748799022452c40a475d8f2a1e5c006439d8ce24d12165c67305ce302c7938dde84b332d401bcca1059621e4acf803702432c6478694cc806f0b2cad18d110242096437f870b131221e401b8b3d104a32aca3d4037ab3e0b2c09088791e1a00dcad28b4a806f2094acf875d10f20b2c786835f1a22096437f870b0d9e2624a9e8037143e2d945308add158651f457a804103fe0e7448b8c5507ea0c4c63c87e7007a4d5490e86631f420bd453b40379312096438586ff1a222094acf875d2a7a21e41658f0d0b622b04558803715651d7643c875cab3f568c688812104b21bfc385898910f22cb45948b15104a1d74a494ef795b2188c57242cb85963bdc12c42cb8596568c12c870b13122cfc5948ad51606197c59d84c129ea328458b4ef79dee1c2c02489892b3d3bde77b82cb84b21bfc43c82cb2b461d745a04ef7859621e43ae82cb010e568c12c870b13122cfc5948ad516062aec58b865f06323bdc59d55c196022c14addc5b1156956b656995ad15ad56ce5978ac10b622d32ad1d5a32b6615f42d49230ab4721e4ad18f0d0595568e48695a2ab67568c688812104b21bfc3858989165a56cc6508b15104a2434a4955b7885a366aad9ceeb1655568e12c81212b462cb459c88210dfe3444385898919421d7ca4955a38ebe0b2c2be812110f256ccad193e6ab6716dc7ec55a39942208412c86ff1a221c2c4c495a29a2304846888e309f8b2aec2b08abe9a2321e43ae88791a223c343fd812104b21bfc3858989102a0e0c7e295af8ace56a659695a58b622afa7e2c7e50aba2d3456b8b4f1f8a2bba688c2590e1601244c48d112b3f44741654d1190f2096437f89890d9e1c2c6888121289a2d345958b0515ae2d3c58c8e0109aa1d74577544d8fca1f842b38b2d15b22afc5838ef716b54ec65828567160d41e65ab856716c539f6a268b489ae30ad415d8cd889ab248c5f98c79123e328c32f8231251a07fc9aa84d51f9d0b2e43c82cb1942048412c86ff0e161b3c4c4959f2b3a38c473e8d71165a2094a494e7d967a2094a3d4d71a76235c432f85a920f135c6251925115ea2d6c5858add1f4e514c41295ed07ea24446b88e7d124e197439783cb0efe3e3aacfc1211c62096437f870b1312567c774947b2926568e2d4953cab3f2bf45b68b2715ca2dd477f8036aa7b2d3458c8aef15ae00dc5a75493965e2bac58a8ad3006e2cc2a3dcb3f162e2b545a0803715d94d8691891719dd6402a688c87922e2344212cc74704b144ee2198b1a818b03140414111964e0c4c57e4039822200e286dd36116913a161db835685bf361c395425990f220ec30a947b0ff61fe43fb913b10f220ec41e818d131201bc6fe92fb056a0afc15d834b24a21f4474287670c221804718881907063954774825905be331c4f188551b8a3f8432f87e712de24944c79207096e40fa7f0cb4f0c462d6a6e2cfe116b1331e9288915198e3e9a16fc7d721b5096616f8259002e3712a3dc879102144ee43c913a93131c1443c898885bf0bb416f87d0a8d72a14524807aa4cf1464035818724cd4f365bd8b2116ba2d443118ec6a6271d9c5e952ed90f64a64a9e82c31b154bae43d947a91432284600501b802e19c480d49e793ce171a6a3c7091a8d48a619383290105266e073899aa443382c014499b87560d5a003c99b0e9a45bc5fd8007031a4baa3b1c763257939de31b8e76a1d336f49105001877239127dbc7e90fda56527c2c7371e1533aea35835491fb1bd41d182ff07f210cc47e8cea9ecf0ee491440118cda0042600c66d0e9a2fec41d818d00de0afca88901e91431d4c41d8c010a3a228273bc63900190cce19980828a73091c3808d6d241206dc73b931325da19dc8a2810d0a72011c7c2822304f9381600b86770c8526e643f95da884b381459383130cfa109457289b90e5e3d9c7b9875117020ffc8ed89d7122a4b9406380e9279a0d024dcc4250cda0cdc35084af13722e04ac986071ebe43a47f349b98cda1a8c0f9842515ca38145938fb715960e5c80e85ed0b2603a406f89b89f6f2c9c1ff866d0d4607cc2128ae52bb62ce4189839d067e245c63c8e2790fe479c5bd44259c0a19b42be84250d421a8c25784ad042e0834037808301c63edc2c9442596722c9c33e872f1ece2e048ed89d712422e0421287fb29262c4a212d6071cfe0cdc1d8834b08493816593866d0fd615c49bf8eff16ae3814b03820d15963e743518b810e5e0ffc80094bd13ae2c4c4908d2e9c0b2c9c2b883371c4e2e047029592a00320b45c04e059ee6059c3a28b7b0e5e0ffc57285711dfe4dfc3f58313155a29c45178b39102e1bd41c18bad13ae27644ed82ff218a24544d6889d0f661d9c6b184731c0a154c7a08197085e22a48008b74ab27)) (q (ReplayFast.packedGroup 6 0x1a6443a8061095a12bc3fb85bf00324aac6428d87290a39dc00681cb0a3100663fb88150b7e01841948131039a164c037857500320a34ac78d8728c10ca632a865b0c6e156a138c1ab021a166c4108b0d0872211457b838506222dbc5a885670c46009c9da89e115be1c2477a8b6681b71d9c677406180c22de40868271009218342cd80db22a203a443d8819102a1c443f48c7325de1a9cad1883c81b701845bc827103562bdc086859b01b6247c652832881b72c3456f838716de08c418894052116440495b80db10da4bbc324432980c22de40d58af7021a2c341388adf070e0c441948ea30b2a031c1a0834326ce07cc0ff8b2116ce4bbc639880f0d510ca60308b79206606ac57b810d161a09c456f83870c1a0c442b980190652166406380e906820fcc96c43298ae61864706875528c20a34ac784fa80c309c42cd8b6f232218340d58af7021a2c34599882714ae0ca454380c70b2a16645a887ef0ae617b42608019081223644e889111062018491248d9961a2dbc56f8231184e2ee435c940511b2422a543ca8703562bdc0868b0d04e22b7c1c3859b16de08c48c8831117321fdc2048341122e24445f98bb9211610ac43287670d724de45a84b9994ca043458681ab15ee288c550875716f52a1e13881ab15ee0124306810d161a2a845328a231732203c72d8b7b150e454272dcb99101e30725ccd54704e22b7c0d58af7021a2c345508a6514462dec5cc85ed27e136bea7b86a0973306ac57b810d161a2a845328a230b322a1e0638756865306ac57b810d161a166c5b78adf046246445998b670e220ca426a908b10ea4ada194c38710221fac5a884c11b5d09c613885910b2a17b4063861116f2209c1948a5796f2207494f806516b90ca60d58af7021a3c7c58642718776043458681ab15ee0c442cd8b6f15422994511855d0fd615c440a8e7f16a22d745b3865f04e22de443a87cb16f509c64368b7b1c8646d20d5c10d01d604640d582710b2a1fcc2b98b95003109c60868119035603ac1dc82710fe61fb419391a7189e020c28e83291a020d72194c21504ea4b0c037427181d60ee49058f2d172a085404184890952561c03741ab8026005419485750c1a54648d382190a3a2e6208cc0eb077201249618d9728f206ac1388119223a0ca42578f2d20ea0d62138d4790772365c0d5860d023104362cd87fb0766205c086860d04e22bdc075832319f216542b9801904262e54388427196a2295c5bd8337021a18343fd83b3102e3c34772928916f22d74311827113c231a474d872f2b8e2a1c384946484e33b945bd83b30b3609c49e64a5787663072086c3b3183a1fec1d9881714ae1a7467c8af70e122dec45a810d164133e6075931e821b166c3fd83b3102e295c34c8709065604345434a5786be51ec1d98c1d0b361fec1d988170e223c0c5bd8b7920722d9c5a88a57285e33e430f86232811295e75291bb01be295a67ccb3316de130436a8b21086646a467c85ed28be2d7267cc5670cbe009c8da89e3061e259c6b985a719f2396a781cb7b16f21fec2cd8b6f16ce197c2ae87f30aea15c42b9858d16a22d742598019172a188c0358e61047e2bdc6a58f03021e3c1c0b194b8ab8f166ca5f871107661b2443a8b7b16f22ccc5b792890c1a2d747528b510982188c2b395c70fe615cc00c82c5047e10ac6a5802701f2404e80989e2ab8f16442f691a9285e3c1aac4d0391d2e37d43924f498622197c1c386d71e9141fe11883870dae41fa6d2c38d1b494c3e987908aaacf197c01391b513c60c6c18e89211ae60dbcac48cbeaa530e3418895cea1bf437c1a34a8786560ecc3fd859b1e1a3adc5434bc38b92171c0b5847917852e965d281f0a81303045ae53b596f62dbc5868e4328fe3fbe6bb8be6821b004c0868062950f0cac3fd8ea501064ed414b958f0e4e1e74a158fee883341b420c8bd51c1a20ea25cc8210971166e2cd8a4f10f62de2527d5bd0b36209c9a9804928122bdc1dc900101d6293c88e94792586365cae38323021e559c3278a4b0b322a1c00b8df52a5150269a9957916f6206c5a883372baa51945b395cb0df62d74a5f862328111dde03b80790eed575e3038f5f01d24b62aead35315be0e5c0ff957916f60cdca328b5110361024ae58b5d0c465754a04cb0d281233daaeac7f9076652fc19586cf0f321cbc3398eb7285e15d4041824d052e0de4ac7942aab9755e45bd8aa114ca288c2b888bd018e037c3ab95c7285e2c322cdcf0d2af22dec5a88aa114ca288c58692b7185e2d9cae5838307760ee456f8af7062207fc73d8b79166601242b18b2110464d9c52189110b52311c5dc8927168634dc1e580f90b3e166c14192b910aa450c3b3865d246d573e0ff8e7aa2870c440ff88c1228557362a08c12ab971fe440a4da588120c446d253c18c9e365a664ccc9067d39ee15484091cf530360dd8c0c9cd70edc2b885d301d6469c3f693c11cd60d62a09c4390812182a7dfcfbf0d1d3a1e3c3914484471c0c1d882229b47504c55a839915cd343621c8afc84473a1c68682b90445223e5d68409111e368a8c0c7f9230157261d88e80ab8f19d433b8082972b0edc5ca55a383120afc1a98420a82b0eeca0a441b90f6106aacfc2eb04ad51f614b87f30fde07c434d958ea8f700dc7728b0c97f31da45fc41a78d56) (ReplayFast.packedGroup 6 0x2b941cb837326fe1922267c74d0af21cbc3a280f3008a57bc3d784d1107a390c95084ce8f5f4a842a585d70f5e288c5328aa116de006457b8adf161a3154118930e8f5f175c3d78ae7159e00ac58547afabda09740d38af484bb3a6c20489d10c16311c12e884c896b57bc95086a90f5e152c25a8afd16c62b945898b49070e452a25ac54b254212d45838ae7159e2c0c925914a896b57b442f8fa50ed20c445308a9d143e2b7425a916690bf4a84af68cdd096a51440d347af8f5e13462688b808f5f20f495087af099f133c504483d9a1a2b9a267c7690872133c56747af94e228bc5568b7515fa2d8c5728b1321b62d242f786dd06223c7c21b90c5086a493c067876b1eb91aa65118a6515422de45bd801915ee2b1458692b7285a2d0a34bcc1709123cfa31dd431001904564ed80c7113a4d5c0df8472817b02f408a46398bda16622bcc7f710ea13a42bc8455a1a611547ed45798bc213a443a87f701e63dcc3a787450cda2a5c2bc81cd0092499c1948e770c7221840c582e70e5a04cc9cd84fa8af3011443a87f7228d01163a88f730e9a1d1402287f70af21fcc1918325064e54ac486863b0c93184c8b9463b92ea56845a8860d960a2d545a78b19216a2b5a2f0c7f710ea13a4228844f1fb515e60228f730e9e1d142bc869b29da203ca058329030a060c1ad45db8c762c522cdc21303e115e6aa3804489d321d43fb8f0110ca0dbe3cb8e7683933a8475b8082808b011419281c9075a53b41ea41c98cda011419295950e9e56ac0798f730e9a1d1439781c906de4344a6b84e90a33188c97944e986de390c2328769254213a4a3f436fa542430c28c8b8116ea2c4c5a48b6315ca2b2c5ab810304623ab42f7836f204220aa28cc4650ed22134274c9e113ca31a44d685d915c62b5493f8ad888cb2dcc5858b4126b23f8493241e78dba379a0e4c0ed0c26079c98e4045808a07240798f730e9a1d142328323270111961a5937501da1cbc309952b0b325534af784250d321a7c40b92f707060fcca59860b13ae27447f08921188e13a4013903e808b07243a680f325423dcc3a2872f0af20c8c1a585190d9e1c24a24842508ca12d46d484e90bde57c40224519aa56146440b457983921d3407987450e5e19b4aca851929da205a2bbce27159514a65ae8ad916c62afc58d88fd165914669508383075a0d2ca24842508ca12d402285ef16ba2b6436e84e8808b4b8402244e996ba2b6458d876927ad12d69ac8b4088cb20ac66e89d713b6248444e94050ed22c7c585921115b907263a680f325423dcc3a2872f0fd61fb43fd8fb7039217b4a05869f0696512475184e9084a12d466e825d8ed23f820e4c7ed0fd603cc7b9874f0e9a1d1439781c9231e1a7c98d87ed2ab63edc3fd92a10696512421284b50c3e3f84329854d09d209743b493ed13c2279463489ad105a11943d744e98032430a25ac7fb0fda4b5c30589e107e631a47b391e11ec907267db87fb0fd61d3407992a11ee61d14397866d07060ee4406880b06965124aa690c3084a09742a686510cb6406c76681c90c7d10965b995fd1aee488a12ec25d163e3f8492b425d8ed24fb44f189e113ca248463489ad27ea1ea493f86dd15b1038e04180e30b2503ce7b980cd01e6558c816424ba5f23cda0aac155010507ae29486b8831b3be475c8b24808b2c5c5a18b491cfa2c0c5a08ef906320972007c0f3008a1d4497c8f730cda15c4a55800f269e0632007c75125f215c4a55804511721c74007824b0b2219b434b869f03d607c2022c751008a3dcc07984250106038c45e44258ae213e425690a281e741dc066c75125f23dcc33680cd002600542bc81550bca52ac8b98635013e1fe437d8eb0819b1d4497c866d019a020c2bb91d709f243c48b9809f0ff21bec25a8dde819b3dcc07980cd084a027c07688bc884b084c193866d181e1bec2b8932881e71d4497c80451ee61d3c33690fd02a222f404f87f90df607ac3fa85e1031a1e448c68a7a819b1d4497c866d01e61fac2b8809f0df610942f387190199109631a86310bb6063600683f71bbd03ce3a892f91ee617a42f294ab11721c6430f800d084a063404f956301e622f20c6c01704964cb2079c0c70ea24be4a55804500ca1d343a2872f01e64a2496693c51e3a06040c6925915f510963fd8bfe831b4e5496b8df10696368c4f194c9124250a20c0c42515f9011602281810bbd01160228f7302ae01943a892f90c6a18c4006829509d213e40d59369031a2dfc5ab85ab117a2d220c6c0450c6a18c47b981570ea24be400684e909f206ac14a93690e9a187c0c68b7d16aa16ac45e8b4689d30ccc9d785e886671c3c98c8c12831b1cbc27c871d03560fc41f7842b10bd06067b981570ea215c496385e909f21c740d583ef26d231fa022cf7302ae0604a5c818d00ca1d343a28751289e0114440928e83033dcc0ab8c5903561d445f68181010645d40c585791b8d06065f693b309ee17ac0c0815f00de13a404141ab86620cca086c3f328b50066ade810d161a06ac57b801916ba01945bd8aa114ca288c45e80c70eae2de4138c87b1ec100660d58af7021a2c341c283110b362dbc5508a65144600647a18b7b10422d442b3862328fe4ed44f18adf12424baca368b78803309c45bd801900c30eec60e401984e22dec030859b0e22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ed48ba816703120094432842b16322e160328e9f164a349c57f8b1d1b160fcc590929115d22e1459195790d922adc12c8e71162d2e161c287df0fb6281c5428a490ebe2e6c6a289c31382272c1008ca3177222748ac8be92aba11b408381c508ae237a012cb1d16422ba43ef87db150a29243f587f70ffe1ff45918b8517062e6c6a289071386328c3448499004a165c58b46179b16019441d92210c2e0ad461c92370fd2444a429c0650e8e1dfc67186171c1618546b88d8a8f4b06245da475f8dd62c521d3c0e50fe906564118f7682b7208c5908ee9272a1f7c3ed85710c0e056c42081950cda44f4ad18fc2832b181c42083f30ae22c743728f5f28aa0e9c278839b03290e9e0639455120e13c40cad53515d1056e39780f3176a2c74ab186e5156e0e9c5cd89c319461a2424c9032820b4e5477486012a3a10e4429875f15d24e54774860107221f7c3ed835f164252248d786730f4a2c740ad8b9b138632946518bb713962274372876f0872281c5428a491d4223c447a946b239a04140ca951308ad1e9689e8fe703e60fcc89687a514193a863b484390dca2e6c4e189c11396328c5dc889d2202473454f90eb04711d7e9ca8ee90c0221141c887df0fb60d7c5038a8514921d7c590834b29124a9433987670ede549c397800f176a2c740b386e5173635144e189c91382272c65189ad1772227434495f322020a9424c8a9f252e2c5c86e84a501f604146d4926e9d271beca788f4f0d4139f629a82cf1165107e20f821301e9389e3ba8e269797548c5458bca976f1cd420282011ee22eda70bc43d1c2d396e3b88e2788762132635c39b173631ac5d7486788aa219a69bc317019e0d0a693c87108aa434c73b8866911323d411c44579f421a2c34481f908ad056e422834b24a22e147138d27111224ac49b89e3100e056c69b955d123e329472d8a6515422c84a8193671a4214d470e9481231604947fb4e5b908a0d2c5cd8b1d28e61e945c44d3796121b9458648899c4e278c49b892b170a21141a59251138627046528bb91a6e57cc57f8a4516122b9c4118d1f171241ec1fa913103f211b41e58889225d349e71389e3170a21141a58ee727d22c8458e8aff1a4e2e6a713cb8524a221144908c9f1a6e57cc5cd8b089be3476c0a6d09125a900e601c814d018937662c991ad01bd1af635e824d1b8f03d43fa4da9871a48ba5e1c01f1785070e1d181c29b3b207c7c84d77870a4c3a447c337111d2eae2b48baa9adf2114af44cdd86be535265ac84528fd3216072933c98b31f8c835469781ea1a5a609c38526891b4632f86d097330194a86478d866e1e324c6c65f13192e560329572950f01946ce44d58dde135252bc0f522e528ce1cb8dd8934f0e147bf464981ea19221cec0170739266e1cc91ee9133019444c4975a21e3a4a47eca330355166e193859a91b30c9c5ca48b98646266a2bac32b229d0cbe3c78d6e81eb15cc19740e5865a03d2041c0e50105054e0a98082829b0534041415982b2020a06fc0df0105037606e808282bf057c04140b7816e020a061c0c3010502e605c8082865f15d404140b5816a020a07ac32f010502fe05f80828147028c0414015802a03d20b1c01502c5004e009816282cb004c0b241138026044a3dbcabb157e455c5644761856a1ca22bccb9f100e1b8456f44658e9a4154022c0f30e9a1d1439780450056097429b95c30e124d8400c94bf0f6e4f9c95084650ed22eb44e88c47109a10e47d194d68a6f00ac3849546896b311ca6943738356337a12ec3730ea23dcca61837300561c2402280f30ea23dcc3a687450e5e184c324859303c652f4aa3818929724a847c9825d03010dce01587092a8e00ac38487eb1cfe52f4b03804501e61d343a2872f0cfa4a847c9825d15fa03be077818084bb0dcc5778b0516a210e412e437386e6188c24e8af086e751fc4f08c6906e616c45d68aea86e72eb4559402b8e8a1d343a78f730af212d401581e701e61cbc33695ef06e614dc5b994231f2e36843b045378cda1d143a78f7301e615e425a802b06e61d340f392a1008a1cbc9ed85370c46217e57888b5163514de14f84cf13c231a4a5944cf90963b1c9f143738c261fec195942f1d6e15d4041817b06e6194c2ad85370a7a304a1b9c29706560dcc0bf814f07d218fc98c95cc86e71c3c1998541285505ee0c2817b297100ae0f3874d01e615e43a2872f00562de45b98b6115c6508c36e8761134e311c7078b548057079c07980450e8a1cbc0158af715e22bd47d28acd15da49fc4ec89ad0bb100ae0f3874d01e615e495087450e5e57bc1b98b43168200ac56a43738e8a57bc0f3874d01e615e4950872f06e6133c93f89d1188e4fe43d787690056383c56b47af80322b12267cb5d15b200ac5ad43738e5e1d143a680f30af2079c95095ef0b6e2ccc598802b15a5079e25a874d01e615e40228f7302ce1d14397866d06e6436c5a48b63170217bc57e92a1170220ac4ed889d13b226b45bd8b7515ca1b745568a7103ce1024862839705fe3764296876d196a4ce42394373899e1a647b9872f0e9a03cc5c08afd1d464dfc57292a10c2616642048397018e44e41b98110899f1fec40b8afd0e9a2e04a9b8180850f2b641438b5a896b1d340798579254201143a88f730e8a1cbcaf784b50f5e0d2c41e84d1099e) (q (ReplayFast.packedGroup 6 0x46261cc35104361a7c9558598983b1a8caa8821b04261922107c061041e30742c68b16983b018458d8c07875a4f3c1918357057e46047228c01043d2c6e19193531e1a33e47a88049057e4b0c037887b2745083e1d68b1b1e1a03ac2cc820f0b2930061d683230ff209346004b1b80c20eb46558861041e165458bc3230ff2421c3fa86750105083e19180f50b160d5c9e78839041e4ac2430c3d5075a0c8c3fc8591180e03d2423c0610ff217b4abf8b17108e21841ea8323075a2c6c2c8859901ea03ac603c6bd18030de46168be3836e044a58dcb1b00c255fc58b914d1642211c4308cab10f62c941ea86fb163a1cc458a86cf06465724568849909664e8c69c8f5103e62adc8f38cb30d1d2c6e58c957f162e218458a85ed0ae6469ca66486196322ba4a68884700c24534590802526a652fc7728ad10df62c9499d8b1c908f55fc58b8061140e2a145248aff10c221ec43a8b25164e0d2c4238ae90eae0e1406382a9117a248458d8b191a46009c9fd916926a62b425c2c6fb0cd6554a547cebd0105211e58c80612afe2c5c8c0884690c30184abf8b170ff2204458a870310c201845479579164d2a3eabf8b1700c230bc57487f910221c0c926925115a220541c1914d164221145478b2520da0d2c1f99506951f01843fc88110e062b446178b1d229a2c84012933a91ff1bd46f347978c56323a26ec6dd17ce1f8c6be412183e60042030cb15163201842d48b1680c313743cb87fb10ba2c84090887b164a009458f8875164e1da40308ad10dba23fc57490c50e6e0bfc44f8397053e19b412e8a07150a2c5458c84c1151e2e14a788b1b0ace188ca6985b10562278c4f485f312ce227445485a708e6237cab84b858d3a52fca664a8f96322c540308ad111fe2ba41cb812110f62c9414f84dd0cda097458f87970ff621745908875164e1da436e92890d4e2c6c0f994d313c624546b98f7119c123fe26e812110ea2c9c3cb87fb10ba2c840308b1f07aa2c5402492cd16362c6426085670c46534c2d889e3156e259ca3c80f90b4d11563fd845509d104863cb8121162921763828c2a8f2f018442e879690c304648f24797963e01845688aff0f2e2c845748861164e0dfe3b486dd06fd218643a806115a22bfc58f87970462137459082ff15d23424592829f123a10ac274479789ba1c14631879715d2018442ecb19108f2c5408c94cc8f2f00dc5928b1f00c22b4457f8231164e2bfc5038a8514920d2c6bb46b19af61f145f1852b8cde020a26ec4dd00c32c5403091e489bb47fcace84dd10ea009458f8b1d15a21b5c32f890d1e1a2ba49268aff0d622c9401b852a8d630a7c6d29143189a17b42ae90248c2f41b4547916e89bb1ac457f8b190c2e00dc5928b27140e2a14524887f09ba1c2c3eb8819156e0edc0168ae88ebf15c445e92890bfa524226ecb1f163a2b4436b959d0d622bfc58c865f162a13042d8928d156e263c4cb8119194623fc574924d20fe137434646b196322c9c30b8b1f2b3a21fc01b87fb020a2c9458e8a07150a29246558f0d00122044574924d156e315456886cf054a286458a873b2136275c4f182a91a3a3e1c70b843b174e22a42f98dd51635185e5938b1f1e0e2c9458f8b210ed2567412c8b1f1dca0184afa461590fe2062295c7f72a8e21d46ed45038e121a8a030c50316362c7c01287d71642018459387690a562c9477292eb27da1c244f18d73230514ae41387d7164a2c8401283bb140e2a145248c1d164e3c1c3b494bd2c0e4fb457f8fb713c62c6457489210ace51b2281cb1f140e2a145248065013e130c5938ae90a062c943eb88bd1e0e031ca5e875715fd140eab195d70c0e40cc7af94cb176a568c0f78f9d2071130e735809e88b71f8c358836c86ff0e5c188843904622f9c6bc89230fb63202152cd03175900960128105964a06340328e9e804b04141528b2710e2214c0ca929116422bfc574837f164620ecabc87f7004a18543088b1f0ece300458b8b1d1ce2301c55b8e0315a10dfe1528b2710e20194082837f1c16185422d8b1d0cda2fec01282b5057e1e54395951109f5116e1bf8611162e0a94593887110a62c849488ae9032a2bfc1c287df0fb6281c5428a490ebe2e6c4e189c91396328c6528bf3113a3dd46c5802507e61d9c3c787970f2a28344838b1f253607e406786b32ada506c0c880811166130c442437f854a2c9c0828028854b3ba4300810506922c8c1bf887d05490dfe082906f1dd104160828195164e3ba41bf8b2310f63b9422d8f6486ff04140ca8b270e8e0a960ad8f76832b1ffc6934105976a059c3a68b1d0e8e1cbc57f837f16461d7c1c8810510e206542158025163221745c241058fb62c845cd89c319461a244e5889d13822ee462389c9135a351457f87df150a2924593834b02b60414af982a5162e068c423852b094a354493741958e5e1d3458e87db06fe2c8c3af8aff07221d1c5908b9b1386328c34489c1177227245f989ad1a8a2ed40b38a8514924a4457490eb040206545938d61163e2c64368915924de140c8598767004906560ad819486ff2ed43aa8e0b0e9a2c743a38b210e5e21ec6c5929107e606240c28ae906fe13a4593834b1dd243cc45e8ad1162e027c7389415156d0dfe1bf802510c21952012c0651d3e2c946c583f310a64a4430b872f0e9a) (ReplayFast.packedGroup 6 0x57c2ba85e9216e00349fb8dce9d531bec78b4ea58efa1c9a5f7cbef2a3e17942f4854100192fbe0ae8bee9d43103c8218f70998f3fb491e4c7f86ba086c63f859506ae12b4914435d86b2331c1ae445981b2000c22c4e9f8c42189445b4e8f8bbe1fe48d94e89908a009c3118a3b069539ae410876f0c4e354a4dec32313791e9e3b387a71df61b32663c7f12a1e48a230dce0d083a186a295c6710a55186e30d8e0d18e6086c663835b0fe248a46c0c4ad0d4d331e706821b0c3631cc2c786a7297614aa31dce770c75322e41081a6917f2acc45f8aea834f2bd4566884515ee1b740d34c3b8dae08c4a6c95669847271c57e4a9789424cec56e49c797022db443acb7b26762b922a5c54b16f517869508b8116da2dd48cd8b630cbe17bc8df454b97022db45898f2315c914de43d8562834f2bd457395ed034d13a6268854a88ab01840c69449116a2bd40d38ae686df17cc45540d181a221d422a8f0d0fee30bc42e85e109d214dc3368a9725020dba22ac0d110ea30bc3fb885d0bc213a422a85370cda13cc9408e77039d24363b6941686df39dc486800c81a303441b780d110ea3c041778c8b24aa2436045957c8adb2c1c2f78b0285eb0bbc6c040d185ea21d40688cab160a243455a85b116010bd606888750fee20541db83832a8e32ac4868d3505ea01942b695790adf2cc44e38b4e8adb018418c86cf0d56197c3888037085a3eac74f826715b22ac46118ad684cf0fe474f842d0cbe1aac18c823120b629dc48f8923289a328c4948c7916962cac5488a55157a34cc1e6856d0ade01040a082669847159c8db4bc78e6247820efc3f913ae276c490889d280a11ac17f8acf18462ac2068d57901a22d3cabc80d11662551c3fb887503be1c2c36489c78b622b0a0efc0652af203445ad85671cd62c2c3fb88751a6a018457a83f528a60bd47508a9d143e298440a95471d121c441de8add198e00dc8a1892b16e6197496a8c8b0506187c39381df0f8e39cc2f690c881a30bd432f88750fee551c7358d3500c203445738aeb138e1c2c56694f509822bba4e3caeb2af21fdc43a86c9156622fe2d88aee81a30bd432f88750fee20541c195470d9e39ac74495791a6a018403288bf0e161b244e38e310fba09649d895af16962d4455e8b2b152229545aa856d07ea1cc45d789d72272223c4c380d103f234cc5e349c780c20cd4ae0865f10ea1fdc40a838300ca10b44e38b2b165a2ae475091b6938f10b41fa865f10ea1fdc40a83831d1e48e455e8a91142625bc4e38c3b123e497c12c8b549d1f10b40328e8f104a5692747c8c3236e275cad08baf04b22b2245fc2f510ea1fdc40a83832a8e39ac74495791a6a019445f80650fee21d469a80611d4a20541c185671d1d3a965968b0715b213547004e8f965640fc58284d515ad22fe32f8711006e3eac74f86cf00c254f446188bf12de2304a49892b17d631e45f9891f122213047d68ced1a6637aca908d6b18523aa416c81f9040210b48ac93d302823c2c454849b1dfa120a744c7f710ea34d473592509a6b2194431844f1ced0c36431912b1ced0bd643a84550fee3a3c17a830d1a4e1e2c86542f59a6a01847448e8f006e2dac9c58af316120e14667806516b23a8450d8a5d10ea1fdcaa38879229a1c2c08d8b6515b657dc48f8921194a24a47a28937244e358c96a93d303aa05040a28147110e222c46f8905038a0a1417a8468826304c49c64e8faaf23a3c5b588750fee1b2412c8de09d4320942f080249d1f3a249c585e11a6a55e45b385e100c23a245798b09070a440c0328b59103a333c50d8a5d15322d947828e8f187619943338ea1122a24841a0833f1a5a02944414ea1903a24ac4eb93d31f0a2eb261dc3852206366c4b788c3118208d411989351256275c4888d2107962eb41a0816f050a1cdc61d4e8f80ca2d642b38b4c9d132434ad94c2386322fa205ccc0f1496308c05c92e71fd139ae43a84549cd30e8c79c48a18bde31ea003c0071141398e5968b01104a562a72fcf311c6d29de11895b6861b21d41868e771e010f3e2db8aec83bb5194030884527c251c439891e100c25194a3888b515de2b343748a7d1482208c4e889db188e249c44e907b053e397c21982ff1c2e1dbc235846f11662e9c53b8ff711ba240c1e683cf038a01540ee414d829a36c26edc673065650bc8ae80f523720a5c723942b001a4d7c4ef4da59aa236866d08e0e9afb2cbc56982a515d504de05f80b9026d0b6635b82d90d6530ce21e8c329af70eac7964d71a39220ba133c00b04cd147603585590a3a06ba63bc5f31cd1271e1888c77138d349e43b8df71cee218a681c701048e4512671c78719624512665d243168d323e43f8f0c90d339dc43440bb817606c400940bb817606c40b14c818fd61642631c7e91e25313666587731d112ba6188838b0822398c63643d388720f4a524c629087a213a19cc65f194631a44b78c91067220b2423c40922ad1a1634290f6841f1c0c74794bf065a0c8c082c04704450186ace91ff041e01849a9884707663c348258e4515d22c745908ad110f62c94082933a908f2bfc030935315a2083c574914d16420bfc4238b2510f630bc9268a49164e304c1f9906c949355e40304847804a211c0308a07150a29246d293f1163a2c9c43a8c2e841f018410791ff26a6))) (q (q (ReplayFast.packedGroup 6 0x4f9c0888cab0232458a08ac559035d044659c8ae5001e2dec8a68b750dc600dc5c0887f15fa26e43828b6d03fe2d5c260936b15963c345898d29131e329491340159e2e2c4a007d3e70f3e0f245b68007170215dc00a8afd08122b941cb800f05fe19b409d81e7022a07cc51a81e103ca07a40889449030244b43fd880f1ab507a60f291b90e4e150c3ce82ef230e28b4387413b95fa2db437d80ef1c890456007801707922db433694f10d4e12bc08a82971eb904561e48b6d0f3e19b435384af0aee1a8c40788090df653c40078017000e51241968f5d052607a41bc837d036e117200ac00f0aee0f245b680070cda2ce400a8213064e1a8c40792e306aa04540759162822b19b43538017203e4f948dc93a2801f15dc1e48b6d0cda003c00a93e701ea4dd460e9303101e086c63f86a7095a020a00ac3c916da2ce40f38f7320024dd42138aca801f2b9417f83c916da001c5c0866d16721bd457e8409002a1cbc0f38f730ea2003c3fc86fb0c924a8460b8f3f1c5e12143b38eae802b15dc5728afd072e0bfc1e48b6d000e2e0433690d1002a045409d854b16c6177c10488bc82770f245b6866d000e15dc57282ff15fa0e5c8688015022a2e0420480490276031c10492a114663c7c7e6842b16260c3c2f08e508413177c2fe83dd01bd04ee09d92a1117a177a09dc409072e0bfc5198d1d0856276c44e8473037e04ec099880f07664d6c10486a2822b2e0457e8409031a044415986a329e220244078b630a96347408a8fcc8a9717b42f78b4901ea12b422ac0df0b250ace0f9869d225a52fc1a540158f3e0f245b690d116ae046c0038b810aee2bf42048ae5072e0bfc3368b390dea012479f8ea917b61a9c404880f16ea01a415f82b303e613042a5806102221154a79901d225a23e449a85ed0856098c2398227037e0de409d80e5264a00522a5c06916ea2bf45c08ae5145e29c45ca872725422d8c6ac87671626175c6028231086e152c35c4761a6d62ce22bbcb3916ae15dc78690cc8bc31fec7a7457796720f245b693e7185e2dd45ab84c10f3e079c0038b810cda2b9437a8aad145e29c4589823126d62b2c08c8afd2bb60c4496692a116c641e4aa086650cce512417f85d7085610dc21a854b097e1ae45d38767110e1c943938ecf01460a3c2438bda8a9710241c3898f132e31a4492889d1a3a316423985f311c20712213c5b71691001e43d8d09000d0f2659c8ae50dea01245178a71084e2e0443d85371b164a4403083f315fa0bfc0ff83971486245c4888ca517d631e45dc8927126a3d648f3826315963b94589834b16ae34b4114822d08d203e408381bf02662214448818911ba24242109571053605a414283c8884f109c9f340b9875a0c8c60080b8884f1784030879f16722b9437a87311d72209c33e8577093240e44e3854b07f24c2c57e83d5075a0c8c7df87670e2207cc58d8c0706aa03b49d18427056a463c39440db893219f459c87e90ff2562406d8b748aef1e7c33e8b5716722b9437a87311d7215dc3fc87fb19022dd42f684c11abd15de94485e100c21e7c59c8ae50dea1cc475c88270cfa271c2a591e126162bf41ea83ad064632ac4eb89d90ece1c4447d89ad0ce62c6c2bb88ff159621840f983a300824aac3078355231e1e9c94587608bc31e7c59c8ae50dea1cc475c867d1a2a17843fc867316ae42f443a88270cfa4a244f783251eca072475b806b00d20a5c3b28f5c93df209c33e8c228bc3209c59c8ae50dea1e7c5ba87110bc23c1c4f78afc9e0f0f5408c90d090eb1e7c59c8ae50dea1cc43b3887516ea2d5c25b8d7313563c1a2f0cb490bbe178243acb390ff219cc3c88b57217a1d9c3cf8b3915ca1bd43988eb910ea2bf419281c9052e0bfc6cf83f31e6e4eda68ad3e709321e7c59c8ae50dea1cc475c88270cfa2d5c7bf828f052e4aac07a85931a2a2dd467787671d2e020c6114d15852e03d43398d149eff19f45ab903909322ce482b876719de2dd4339872b1bea15cc68acdad286a2bf468a8b129eeb126433e8b39052a415c3b3879319de2dd275cc8270cfa2ce43ed8eb92542177c2b885fd29564a2424c903916ae1a249b98983001a309c14a90570ece1e4c7b3c4b716e906be30781ae9ecb0c940e48ecf1ebe3d860d980129ebf0c940e4829717a652e24f7cae5072e2dec5b68b81138e1cc420487df13dd34565bd8b8115ca2db44e381ff0e621ba43ed8d15244d3d76393872b0a8613ea77fc0d11dfe4a840128f5190f610627a7c32b285e3adc07a91b9052e563c27d8e611e6d3b5676a879c9e87361ca194f398bde368631182b0884b36843d842eb87d24edcab482eb0d8d0ade7b0809e83bf1cbc3b293a500d20b0415b82c306b63e640ef83e9276e55a41f7939f146e022405a925b02c5077e0309449084a077c8f04f3787d2112c798c44900193cb603685210fb13c8e04680890c7d3c76422835f15ea2bbc578883d159a3fbc0134f1786222302789d3bd16253c1e6a88b7a9e07021c0304f01811a4f1277ec7f10cee19d404191ca9df7047499341c1887a0704993413190f620543088e1b20da09642cc813125f53be60b78f4a97472e8c6f44ef5aa76205a58bcb1723bd373e3fd832b0aca373a766d03929953af6a118b72953b298454e8a1f16162824a944dcf8ae21feca178ff517da) (ReplayFast.packedGroup 6 0x30c461483411fca0ab444988af11ae232c484812505a6029c754814b22ae423c7508b3a9d5301dc218830b9f824b52092cca5062631a46968e53073630c440f83ff105e3f9409091db0a1a30a4156805b133e22ac2be85f9024a2994185873e824b31a440f83ff105e3294729839b1fca04841898c3123b6143461482ad0afa17e4457890911da224c46583411252116416985c512de049431c920114dd0b4e40f83ff06260f349fe82d31f813a862d98e539ca631a440f83ff1a5a26e441791db0a1a289c0328b5f0be604845bb9047115e242444988cb22ae24a465283130682418422c4e53937231a440f83ff1a5a20bc0328b5f0be6476c2868121144e2ddc82388af1212224c4659157125232941898397073211641a28e531cf3291c4b74d3196861cc459f4d2d9d4239e463491db0e5e21dc3bf8d311a593a8673c8c69103e0ffc41791db0a1a1e7c0908ca506260e6c4b78c311fca3a8487690969cf331a440f83ff105e476c2868065137204844948ca5062639e493e839b1a3e30c41a08fe5055a15fc2fc88ab14a22fd273cc57d1ca701944dc8e5318d2207c1ff882f23b614340908929194a0c4c1cd8d1f18623f9415685f91156159c52a8bf49ca73fec5af4dd7967e17bc5ac4d9d8cbe2d325d4ca69144e2ea26b5d2ab206134c63ff830c9a5b26e4494881f06262c3c4b7842d0cba3e3c96a4d1b8cda1dfc3934c0f9b0e1a9a606c0c70aba164a5fac5c51ea607549fe430b994a207c1ff83130736347c876830a937303444dc4a47855a4c4431c49b98d06140c6348b6d0222476c3988b7b0e1626e244cc7810a0631a41ff80d116c6455c5a447818a06019408887810e062264281806502221e0438187f91a5a32941ff83130ae2291a3c0c6830a0634b41e3809f0ae23b342c8446188c23032341c5030d0652f43c04683994a31a43418bf5102e0e0c8ed94e918512fd628187090f0121465f3823117e91e0606881108d07140c6528c690fd21fdc0888b130e12476c39786a303e6489a2e1c0770295140e4948c69103e0c4c74d843321fe1cbc96a8c030506140c2e1867d0d061edc3c08b41013e197c73c8b3c8f0310cc4948c690b861e0418985711b3a300c09e90ff0bda21442f44a47902e164c1c18e5290a319f4523478198d243fc74d872f125210cc96a82830a06170c3db85ed1806303c42887e90fd61c9c39587811b0e1642607c67d194a207c1898337078e35ac7548fa690a328542814683994a31a41ff83130afa346c8ab8683013e1ede3398ea48d07329463483ff104e35ac3eb87b68b87140c3cf8c6921fe24a42198c0302da3a6c28683131fbe048465285c31862425a2e1c50307060e5c2e1924b15b61fec6eb45c398d243fc74d850307321e7c4948433180605b428683131fbe1f5c87d900e8a0731a487f89290866300c0b68e9b0a1a4b541898fdf0242329440f83ff0a06007c05388af1156229c4768909119223443418851175e170c6f6839901b222842bf814b00ee40ac4b745c383aa170c10248519686346c3d745c3a1fe05b42198337078e096ca328f2b1f8224cc03b8771188e052c2e188508d0731a474d90ff0a1a24a42198c0302da0c4c7ef812107fe207c65292d50a06007c45588c9115e23b445380a70afa03641cc8c2903aa160c10286390e6229946988b508a070d041a28397073200840ea87af115e2ebc6074121994a31a440f83ff0626025404b8683151a357c5528eaf1d3610cc090872f08de2a844998baf188e2a64783866d018e0d041a2839703e6140c53c41218d062a346af8aa5012e025465283ff062610cc2378933188e048453c870b1e0e031c1a083830c293c1e5488027117a2a52090ca43072e2a640908c289d732a2454885b114e93abe0688aac9d53197c73cc5c512dd3956063834503e6394633694f09b6310945484d5f9512269e2d78a908d0731a46d8857d194a17bc54a95012a622a9404f87f90d06034c53a89a715322174b0388b4934f329463489a7148629e24d3c7d7178e293a341c57d013e01d40398071009e0254025804d07fe0c4c1a0834507063914aff81ff14f2083c4d38a80841f19cc10746398d063dba23ec6391a3911ee23d847c9ab717cc6364d4f80da01a430e4d2d8bfa0194088809f0e062262694c111076e395268ac3f918d9344e8ae800c98ff0444572839f16fd31767db952a988331043d94c238cda03cca784c17883e186c6a7431f8cc60c7c4604c0f91da08125c5c7311715301e2fe815d0c6a344a602c0df0b292f6e00b867b1eb92e8e15f818900dd2e56a0e815f0bd255945f746478c8e4faa562c84b0a322132516d4d90eea10ec8e04a058e762e8ca8a49efa74a37147f08623138f12845b049978b5a1eba492cde913aa274449e85c90e6237a44e88c4713ae2584425884f205e1dbc0ce8ba712a2249427f849f09c924965028587014e3e82470d2a10bbe063243acc5d24fd21862f7862323511e9e5628b0d1a5e2d4228cc51929ad175e33680f324920f222bbce791675152e2d68b4a884f19b47ce874d146a1a849cb872a8793027ca0e8c0e856707fc1cb84091a3a0a9466489d70e7a0c5c18a891521be45b2108c1ab0fe90826108806e83d312b41b941e78ae6164c2c880e9176a26620d7c0eb18fd0606a198bda82232ce40078b7b10fe)) (q (ReplayFast.packedGroup 6 0x676088813b102e0ec45898c4f15fa005443d8b81024e04944eb8915244e07cc724801510f62e04088813b102e0eec5658c4f15fa0e0c1d88b130622275c48a8e650812427491389d9135a24844c380af024e3bfc5bd825b145e29c45568b6d05221cc4100845716ae41e488888f102063c4c4a18aa28277005443d8b81015e049c77f8b7b1672044436787090e062db45ba865f0e622d5c83c816d15fa04ec4eb8761130e42fc5658c91061e03ac0f991e88277049c5bd8731022220b45e383f3164e36341928eb701063a1200acb39002a205409d8b56802b02bc0938eff024a2dec59c81110fd21fac3fd87f91a522c4c5ab907916ea206436d870916da197c06d8afd002a0c444e88fad0ece1c9481c819d0b21036e3fc8b7516da197c0938b7b16721b6c5ab80af20f21fec58987eb1dfe0494088929917021cc415180db063216445938fb32555049e088887f0e1620446948818824b02bc77f812702222ce40578b7b024a19f41488b5720f209ec57e83b716ea197c260872f057a2c4c3fd8cab064621ec5c082d3184e32fc2d882271596352c07592c5255e4b92169c98313a21a2c41681f307e64df215ec1250cbe19f4397811105460c6459385371f663db43b2851f0b3203ac86642a39182255c4c184990d1616c40f98acb01d6482c3f9859484f704945ba865f0e5e04ec0b688150ff62c4c00a831113a2255c24c8c81033b18445d78b8082db197c260811104b628bc538887b17020ce45d68409131e275caac8cbf130e42fc4a4868906220c5c24d8a92827704441dd90cc824f2d5c0578eff0e5e04443fc93530e06572474091810ce63b4c68b8acb008e2c4c1c18afd057a2e040818311175a223c4eb81f3124251d413d412596da3dcc0229375027502be0578b6d019a04442fe8e510243083410b8a56815f4a242b885fd0cfa40e4a5594cb1ff200345ab8f750e5e46e45cc40ab89f206aa03bcccd0eb6530a000c9b9024a01dc5bf8001194a0ffc1898c7f068202ac5728f5714be0084169812118d2207c8ed9099105d000609289b900ee2dfc19b825b015e4cc400040af824a01dc4dc8b7f194a31a440f83ff066e20bc9988fe480ef31a48ed881f07fe20bc28680ab055a0084169812112520c4c21992d5180607540b688af133a02bc4b785c500ed02be156917a80ef02ac63491db055a207c1ff882f0a1a048401088af1212224c46b892906263f2c057814b00ee06741854001903e0c4c09080ab004231a41ff882f23b61434523896f055a22bc4848929194a0d042bf85f9024e17140008fca824f02ac63491db055a207c1ff882f0a1a00840908bf506dd032607a92e48157329418983ff068a007c169812118d2207c8ed882f0a1a05dc055867d212e329468f8313125231a47ef8125137210cc5bf40ab994a0c4c1ff834518d2207c4178177003e37b4064857f01560a8c09380d8854731a440f83ff105e476c2868125024224a418988c51196234444984d305463f7c5b683d1088617140a540c9994a0c4c1ff834518d2207c417817723b6143400f8ded137204844b78441074203245348b6921c2553a220c81f062625bc63491db194a0ffc1a2882f02ee1434482801f1bda0b4c09289b9024224a419b845916d229745b69097286e0a8c7ef8eed26120f445b280a70cce1994446889111ae232c484844122ae036222ccc69103e0ffc417817723b6143400f812112520c4c26984c9112622bc46b88cb121211647e585ef0b8524161698b51137241cc169c12112523294634881f07fe0c4c8ed882f208e143467e857d120a17cc1698ded068a007c44988af11962424093845885a724144948c6907fe26e4092879f103e411c41791db0a1a04842f98021115e242416985c511da224c4658cfd0afa3294189896f0c72096c2c18c7f068211642dd8b38920b33f42be8c69103e0ffc41791db0a1a411c0908ca51ada2d8c0108905073e52a2482cd6d16c631a48ed8731103e0ffc4179047125224126b6cc691372476c3978731103e0ffc41785ed19fa15f4652831316be2da472a8fba99fb31a409089b91ada289c092879f168a45fc48088d1103e480c5bf8e5307fe20bc8ed8929194a0c4c2c18cfd068a15fc06785c312de11041e64d6d9ca631a4092879f23b61cc440f904707fe20bc4948b631ada2d242c1890599fa05b49fe82d303aa43044824cfd804231a48ed8731103e0ffc417850d208e04844948313112622bc52388d711da24244b7820505a602bc67e4d6d96c6008463491db0e62207c1ff882f0a1a411c0908929194a0c4c901917f115e234448088ed05a6170c1a0839f040a000c67ec1d52945170e634881f24060ffc41791db12520c4c2bf80cf12de052c0ce85c296c731a440f83ff024a20bc2f691db0a1a1cbc82381211252329418983371bda0d141c183a1003e05dc7768893115e22ac46b88cb121211642bf80cf12de170c215844114e22d8c9e583dd01ca35b467e8b7488831104221902b23b1170e96a8c030b8640aa729cc69103e0ffc4dc81250f3e20bc8ed850d208e04844948ca5062616fc8ab85f324fa2d245078a51112622bc45588cb1212160c5fa8ded068a0e8422c4bf598d2207c1ff882f0be6476c286812112520c4c5fa8e78824b04844948ca518d2207c1ff831323b620bc2868e530736) (ReplayFast.packedGroup 6 0x21453c87f710da380a04bca9100e201cc02680750096013c2138f4b012e026493d45c3abfe12845504427810a29e46af8aa51d02109c0428a791abe2a9404b809507060edc1dd83b114fa29d45408439062211c449b892123422a42213cd5f1d5e2a921e8c7fd06dd0f0e3f78980874321f4429436f90ee349c6fb878b0c750d660a9806e86171fac97280e9260504a60948269a416082c07a412981d6482c10a92e4810b0c2c0948aa910f6021415b8a9500e201cc02680750096013c7a580371542034455687690dba025c04c8db082532a440948aa100e201cc02680750096013c0428f4b0dba2a24049c07100e6013403a804b009e3d2c2608097012602640688aad0ed241f421289ab152a252c04f92890932137a0cec5b1152104a609483a3071a29d46478a808253067453e808504b604a4a4c953907e60fe42158a8504c22a0421c8eae84c30c9469c809d03c2094c04682e51e6d04a60ce8a7d00e201cc02680750096013c0428f4b012e024c49b88fb02521b3c36b8a9900220f540f98a8104620982094c8fb119e29f40388073009a01d4025804f010a3d2c04b8093012a3e5413481f3044e08c45408323075a30b41ac80f9018e04a453a80eb04432a2454685a9152106760388073009a01d4025804f010a3d2c12d8337072e1024a4c893711f60674aff86d71bd506762048397293224dc47d807100e6013403a804b009e02147a5801103e63e543718a888123102453e4085810a19cc1108aa5074a024454c819d15421d147b581f307861bdc544419d812e0264379836f14de07cc4e486a3135a38a2048c221154a067455480970132024437689c9135a0e8480b8aa08743025c1108aa5074a024c37680850122272463c8269044e30dc1e887fd155908863fc8085229a2a8464985c30442453455080d1155a1fe4042819d155219cc1d094992a720fcc1fc842b08722a1471d8a81233e07244de94bf01e23662110c19d1552025c03a807300e2013c0258099009a109c55082212bfe1cc437487b3033a2aa453e842715420134027807100e601d402582212bfe1ba439886ca84431d1c2138aa1044229f40428673012e02643fc86a3154a1cbc1cf86f3188229ba3a3c427154229f40ce8aa9012e0254204839708e60e842e1c6f51511109e11084271ed22a62213ca7d04b619f421387f9154a1bb41cf85c3187a37aa213c19d1552021461b8227084e102463c8939072e52622e1c39f2119109e0ff8097012609943778a88844329f4339825b00ea01cc038804f009601340f98a350b8657fc110822503c20b042138ea51541109e0ce8aa9010a19cc04b80990e621ba42138aa50ff21b1c3b387ad0d9742ac4d545c384b628d40f9819d155229f40428673012e024c04a8409072e1164550842708e62a9449b89350ff223ec48a89b904c2489c19f8a85044e2a0418786c714f61b2c79b8e11131111663a287b6884f0e7c1b7c6f306de29ba1e1c80706df30f47ca419d833a2a6433980850e9a096c0038aa506de0f0c668861b2a650f0e7ce87630e9a1a846d3851127ca3834a9a436f84b602140ce8a990ce61d343508f9d14fa109c51a85bf1d061c9c39595010efa1e4c2888583001a2a14300863511fa3b749b7419d810a067455287f91926067455292ed06dd0e860428673012e024c49b893911f626b41348c5b20f90dbe042819d154a1fe41b78aa10dd219f4339825b012e026453e8deb11f231e447d8ca5127226ac52194990f6641f454283f30e5e1d9c83388410d8a1c945eb93d8833b20141b78aa10dd219f4042867304b6025c0498099074a2e6c1d089c907e626b463c87b320fa37ac7ca82690e5e1d9c0f982270e4a1c9c42086c7228a144c3f587ed10025294246928b0a7e0d6c1e1819d01b90dbe042825b006e2a94376836f10de2ab41e8c3a5010a025c0498095100e27244e58c79113a09a42388227087230dc4008a8086df19cc3be8747057b1c9c3e88e9d05ba0c22042c25b07a2021415e8aa510f64bb462a8f0d249629f215ec3a507a10216554830b009a013c038807300ea012c15e95ff07a20dbc367809701321bfc55087310f6626a46348085072e29f2042c0d1002a206c41683f3070619cc1d1838d23c229d4540919f150a34e445c8e8f010a35621e8c04d009e01c4039807500960af4aff86cf012e025404c8d5f154a1bfc55083d125da2aa439880d1002a1ecc40d89ab135226c447d8c69113a3e54416847103e60fcc21c8d3915010f4612d8d5f154a1bfc550804d009e01c4039807500960af4aff86cf0ce637ac47d89ab07a22aa42208097013241f43d987670e5e1c9c1a482b51c15110643d8d8a87a3025c04c901687432e6c64c949886df1fe4185cd5f15490b4e3399316857b2a2437d89a715490a8e3fa848f099a14fc51b90d8852329647078a5484f751dc31a85e4833b3df412583f682db19b495e412780020e7c53141258106164a088c28f07dd03be33c84f907ba50cc97c40db96720054a6240af815e17cc2f888ae815f20bc415840d0e7622ba00ad3e716720444057812716f6049477f801510f62e0407787e90ff220245ab907916ea1b6c09d8b6d01b61cc40b68afc82771a8435184af041a085c324806e81df005443d8b81015e049c77f8b7b022204ec627881715fa06745d780ef16d9)))) (q (q (q (ReplayFast.packedGroup 6 0x1d8e3fd865915ce066c586864d160a1fdc00a87eb0fd21c2c382953b159e2c245808b070c4656ec646806102660384a6186ba82671fec3fc813321251aee3f4934b01c24aac64046598ff6066c586864d10fe3aacae0428b8e0a3334aa8419b8c9a209c3fd8b05201a1fdc00a87ed0fd21e7c0cd8b0105162b9caca81192b750a2e32687fb0fee005480688270f3e066c3b4881b0ff21fb43f583370cb22c1c3b088bd25124b348d684af0d762134425861f0bca02d487e817d06960a2c85295e71f311aee3fd8827201a1fdc00a879f0336193432c8b07251212bc45e87f90ec21fb43f587e913c21e0403080cd1ca22e8c8c246598c9a1fec3fb8015160a4034413879f03362c0440d87e90b7e188c2b394d30b62278455a896b0d060c2c030806d0ea250cc14784e11eba171c2f691ac8c9b1fec58087fb160a16a4581463b980e2b1216fc6e319c106e69c1863f0ca9061e43f87052bb204cc0688187270618fc0dc41878fd219340c38f2d26ee01ba0dcc87f0e0a57640998819006e1fa49c18659001a1ee417486a10d4606e46a7922b1a0d06e60f980d1002a17b43a3811b07061d9c3f692ab057e4edc7cc925100c206e45718b1116e650e4371885083730e0c80e8f1d14d504ce024887f006e03443b387e90116072c35d863b0706203409986590caa1ee43b092a1037200443508a3505bd1d862fe809e837300dc068801510fe19542f686f70eb61d1c3b381b88eb7012c0078a1315de2b5c5aa93f116091d1e025800f15d62cdc5058ad327e22c0237bc04b001e2bcc5848ccf14362b6c9aa8b6a837306e4365caf515ba2a745b941b9896e2fcc4f28ac48267200c02481cb002a1fb430f8635037606e40da92a1026648f41a5806110aa278c48a89211ae640fc90386cb0056564a365cfa7096e57da31dc1cb10fe04e431d88188d77072c43f83b91a1e04e431dc7bf037219622e7c5cf1e8e2b6a2e1d1b90a262f6a2a6c1870cb10c263ea9023061114761be8be306f1130e2618590861b1ffc3bf830c89871474259445da92a2c8a213c72d0a821452165c82325ad0a866218b668523012c007892906322ec4760843f1e4a442c2238535021601ec056890905410996116823515b908865ae85ef168500d611085ab0069088656b86f316a106760ce8ad714de2d420cec5ab100e00d656a86f3168500ce40d93848063012c00785ef0ac2206c3988924805f1cbc2708728801f29340078a690b5e2952007ca4d14aa003c5308033005e088414885b1147206749a98a3d05fe00c447b8d6504ca0e5c1c681f3148233e4522403194aa16c451c8221001e29843fc80d114e200cc5dc80310c4629642e98a41236229141d98ee51c8a0b2a018c963188e03445388a55001e298401880351d8e169c03087dd0aba19cc67b942f14890b2e52e8221001e29849a98049147a034453882910ff229b440d933b0ce629042e98119258651e458d810f01764c547af419d844203445388291001e29843fc86cf0dce1bd468b8a5d147a29b4335813b0e5e0672148c00f14c24534532422194aa16a4528419d801e298401895c9230229146e98a40801f003c52a4099895a0392007c00f14e203440ce8098801f0264007819d94d21b7c526400f806a088452c85670062188c2d3896713c60a441108099001e1aac3b3876914ca067452e86d51499067643f866d008a523c3e785571b0e1c9204cc22114b2159c00786ab006600bc0188035013229a40ce85a712d225345f98cbf0d6e1ae452e865d0ece0114350849901a229c43b48a6510fe1f3c2a684df149909c680994d28443088404c8a6884430194538800f0d56027c2b885fd04e229941658220856f21ec15b42cb8ed2003c0198035234e52fc5208a45070a413c1888bf912461f6c5f986ba84e3027c45e80c70bfa15c401b861510fe29b41c188110ff6291411091a71482413c62f920e844328e42d88a4c801f1aac01980350d9e003c52e865f197e263c6518a4d0b52294411093b914b1088604c8a69006a00cc367800f14ba32fc4ca893f0062159c2d3819d8c46053e0688014801f02645348a4d0e0a299438486cf006600c401a80d1001e1da435c8995127e16a452892cd14b2159c31185a6813316bc5264097863654fa04ad56f08ba0bbc1654093852e0a3c0ac814f09de01ba048c08901163cdcab4408596ba00dc5af4075a51629ca039c071175e375a038c9bf1bd1013e56285df27d90136ab5801480972a240ce8099155201c4039804d00ea012c02784271e962a446af8aa5010a29e453a83bb01262a3404f8a950bde025455686230fae2a84250876915320ac473f8fb7012102566af80d11549024e6af8aa51d5e024c6af8aa5012a025c43f8aa0812f01c4039804d00ea012c02784270c763d2a04ac0931abe2a940428a7907762064aee86cf012e2a82049cd5f154a021453c83bb01322aa40388073009a01d4025804f084e3d2ca8080931032577438485c28127109c6af8aa5010a29e454a84c314fa15c4a808a91012a2a04a5f887f0d9e2a240498aa0812b02645548409103602541c2843904423f446b8422181322aa42048385293232a490740999abe2a9404c8a9504e2088204cceb91abe2a9401b8aa100e201cc02680750096013c2138f4b01322ab431dc0970db62a2204ccd5f154a) (ReplayFast.packedGroup 6 0x10e44f08c69031a498c4068311295e0e142f683650b26031c4c0880a831b1fdc19a87f9002a03ec9d287eb031a469c31785b12ad50636419818d0fee0cd43fc80150ff6033407d80af293e278463489e312424e94950819b0bda4aac2c788ad0c5e34bc030883f1f6652b2456c7fb0fda04a408c483f819a1fdc3fd87e927d6215c3dd8f42906706343fb83350ff200543fd80cd01f602bca4f89e118d2278c49093a503361fb43f587e9190216542f692ab101a03ac3178d2f00c2104c14791872ad1203621c9263062243fc405cb7316d62d8423dc65f236906363fb83350ff200543fd80cd01f602bca4f89e5135a278c6b9892113c2066c21c93a525421fb439796030f4a0b04161818d0bda2034931880b06222a0ca09802308f61ebc5b98b6b0da222ba406c01526fa4994a56418d81f60cd4b0187a505860b0439787f90fee005406680af274a066c3fd87ed0fd6164424c880b234e4df40c6480b802a527c4f18921130e10e49318a8328261ebc5b98de316d51e963f592ab142201ba19ac7eb1f8621ec308883b0f4a20fa07dc7eb01f63f0c43d861117f64b2c41d40fb8ff21fa407d870904f7011409d40fb8fee0334950819b002a1fec3fc95ef01f62d3c5a88ad70ed210e41c68231158a35e4132c9e30fc6264207dc7f92bde1fdc06692a1033600543fd880b04f6069c27489dd01f600643b48ac513c624846b98e3d2362099411889fb106622b207dc7f92bde1fdc06692a1002a56b419a80fa84f703343f687eb0fd25534981806d25a2086c256827b06aa0ad47ae480b8fd61fa4406955f101a202c1c187f90fee0334950819b002a1fec0d395d909d20c4400c89dd0ed22b144f18915186210e43b48311050e35e441991b493bb282456e8b5b22d2009a2d0cb5108b72e4c3d74393956216c456943358c4656a207dc19b0fee005407d8769066903ee118884b13c624846b986b51c7a1ae43f185a114262cac55e83931af244cc22d844501f626522d0c23109822ae42d090c6815f4e9431189ef16b9025e9508b731d8a3af4a1c89dd18ad003e00780968097012c0574a5980962ea2523c04b148d295e025909687a7003c02583d294ab003c0258e9e94a3003c0259148949b012c61d42b38096003c159490d801e012c48644578096003c22b4a458096003c73e4a418096003c5e54a3d801e012c5e14a398096003ca944a01801e012c6bb49bf8096003c73d49b18096559a040c04b0101204e0258812934f012c0078fb8932b003c02594408343003c02581a09263012c00789309317012c0078a9a9313003c02590dc8eaf003c02587569303003c02590288387003c02581c2805b012c007802c92d3012c0078bc892af003c0258ff6929b012ca4e493f80962eaa492c04b001e36a2491c04b22fd24160258e1891fb012c9b248cf801e012cacc48b7801e3c42459c04b1e9922be0259244915b003c0258d8e8d2b003c02586948f97012c00787ca9157003c025946c9153003c0259444914f003c0259548912b003c0258eb29067012c41948938096003c68c4891801e012c78542a98096003c154488f801e43820ecc04b03b12236025800f1781222e007804b1ddd221e0078f52910b003c897400b801e012c0054883801e2802437c00f0096426a42ac00f18b12146025800f214120260258e908fbb012c6c247c9801e3e823dfc04b001e3c522fcc04b0bf1042e007804b02151ee60078890800b003c00247b7801e221a3d6c00f00963cd23c5c00f11151e0600788848ec7003c0258ba68e33003c02588b68d3f012c00788b28cb3003c02588948c9b003c02588ac80f7003c025807a8c7f012c449463b809622ba02dc04b00b50b2e02588aa856f012c454424b8096229a0efc00f110503363fc809f25121d843f587e9049603340ef9039150d077e066824b0ff21d843f594ab013e4a2415b87f70fda147c3b282c303be1e7438c82ef2a5e532a0efc24b0ff20adc066809f25121fa4ac4418d8fee1fec3fc87ed0fd2147c03782c3058252941c181de819b092c3fc87610fd652ac04f9289117a0adc3fb80150ff61fb43f480cd259a12bc09d8e51183a28d45d187270f3a461c030818d116a069a125c7f9013e4a243b087e90596033496691ad095e004409d8c1d04950b2e3fc809f05961f5c3858615076e3752165c7f9013e4a24165956302664d2a165c7f9013e4a243b087eb0fd2375481c954d28ae424c75f429995ba2b6c2508ade84f71fb4257869f231d06e62d887ae83371fec3fc819b16220adc3fd8b050fee0054583862303720184806819b162200dc58687690ff20b2c4f18d7310f62c0425b85a91612342458141b98ff6066c29b8b1083371fe40dc8045037219643fd819b161a21fc32687f70fda1fac739874b0c263a8c2c980e90312060c3e4865b0aae1ee46fa8dd50c7e415c00b8f2313160a620dcc7630ff619640cd8b0d0c9a1fa40dc86a10d4604ec25784ad049728d43fc87eb0fd23d743938761212609ec852824a83731fec580876303362c3443f864d0fd206e431d93211d3a01ba31dd00d0ff62c2436a864d03362c3458284c10cb22b9c3fb801510361d9c8498cc1131e2fcc00089e50c7601820dcc7f70fda1fac3f4806b00d2184c7518593096640e40c4817d0306005c1ee8ba1253a0fac0dc81bb0ca9)) (q (ReplayFast.packedGroup 6 0x2d6a03ec011165a56fc56c80d1002a2c5c21c835f142e1b8c11881a716c228045788c5302321c1403e8b5c834f1aac56c838d06be20140428037155a2b141bf8061010e069a5b1c0bf06e52c5e5838b2d169616c47ec4ac5863210fc1434aad96be158e06885631dd20052554c49703552a9638c88f3046d2a8633594670d452a76522824a95374f048d34a9990fe32aa28ec32d0a3908f611e8c7c952b004419282971b8d2a4e1fc8a3e95230ee40d74a8d825e1662544c0eb1c1a20e453c4a8781ea165a542c7691b492a0e336955295030c8c5ee4a7d864635ea53cc3b5268529d62269081196d29963398a6494e3089c6ff41af81d606bc97180f494db2c5c60080f494d34f142ea4a658f221cb2530c08d01123ac241ac835294e2ed252fc72f29bd2976339943494b727b481b4a4d8b32165470694bb01e909a63f98268942328443748a5a94232b7c36b8b6e93db200407a824d07850d7607583b504320d724cbc7eb115a03d24c8c01110b925a659586e3169d22be5668aeb0dea2bda456c2411c090ae603492130572306241fce6713151ac638383a90d6120ce4ab846c903303b4295943b00dd20363708ad2831f03a40c747fb8cf61caa3fcc7671f151fde337867101b91f6640091c48d97464ca8f46bb82f217e20f4c57103d118563b6923a8adf0a5ca7344bda83a057c2f444b98ae22fba1cac7e313822ee41ca81a110aa399c38c427b8f161c62133caef0ace2bc20cdce59168104ce6ce8b4e82033bac55e40fb870a0aa449088aa819b265c5a84011802203ec8b880cc81ef128c6108689055a2532066c01101f648c2008c0cd01f638c40cd87f7002a1fec3fc80110fae006407b876902022d2c4108439109a278c09993a5169a21ec32f88c30ac645da099c7f7002a066c080843900221f5c00c80f70ed203345a58821109a278c4908a1301f638c43f687e90e1256549758aef1156570a080c0110fae00643fb801501ee1da406680fb1c62066c3f687e904ce283c59e8b290872383c36d84c113c63854490813302025654ae188ab15d9099e00887d700321fdc00a80f70ed2033407d8e3103361fec3fc87ed0fd216a459684390c46383c4f082670e1256549758aeb1faa570a133cb2d2ad62cbc32f84b91cc63c0c57540f781f61fe4ad8401181f603340cd87f7002a1fe400883b9051621fc40c95b103361fdc00a8439006e570c0cd87f7002a033413d82310e0a1b3c01b92a11c62099c3ba877301ee284c5a58b3b16562d342f7865f143228142b78cbf097a185452489e313c2261c63489ed1842481400546158e321d8c00782b71186275c902456f931e2fcc63489e5240a29241c440f783361fdc00a80cd04f60e343fd87f901ee2cb420dc5a916790e2634f824a81ef1c1401389e3130e24846b98ced17ce29343f180f684cf21344f189211ae60e246d5826687132b5c03f8b4c85170064af795b1087201f63b4828b16962b5c4108231071a2fe403e884c8517099c0c6c76904620e346db92dd254a278c4908d7309b9004607d80cd03361fdc00a87fb0ff2004400c8389031a0a2c5a78b5b1682282456e8fd50b062dcc20d806085170a2c00a418d831a0a2c7188a1f16b63f845a08add104225a21c4cc8b15e10a2e1bf827b95ae099e56985a915a906365b28adb06fe2bca008c0cd01f638c40cd87f7002a1fec3fc8037254200440f695c3030e087432f818d15d6282c3e5418d831a2bbc2d48aec843b375c37b418d862238c432f88c1130630fc3e541878d962d92099d1b50b523962008c0110ff20114382887f01f61fa4350813305721f6410e8559002e12c2099c87f0e0a04cc3e840fb819a1fec3fc87eb0fd203ec43f818d0e0a099c13d87d700ee0c2c35086a3214a12b415c80df0fa2061c2c9427b84ce03ec0c6870510fe1fe43f4827b2bb1099e0c680fb0fd61fa4aa6828a831b1fe407d818d04ce21fc755856e84cf03ec0c682670e160edc30a426781f621fc0c68eab2b5a03ec43f818d1d5656cc0cd82310ff203ec0f687fb10fe06347558ead0fee033401b92a1002a099c4058b2d14160e22133c7f901f607b43fd887f031a3aac75687eb2a9a00dc066819b0fee00545aa807f0ece1aec13380609017197c1188ead09824a344c78ca3187e16c455f8389887228b44d8418d8fee033407d80372542066c00a87fb0ff2202c2f6818d0fae1bdc3ad81ed0e8e1b2c1c48af113fe343456695ed145a08c44d843898982197c066819b0fee00541c48ad91dee159c25c43898cbe1fac7a49584831b1fe42b780fb101617b41c4803703361fdc00a87f9031a197c9d48a1b16d600b4560418d8ff6202c2f680fb006e1fdc06692a1033600543fc8037117e10e4188818d236a53920c6c4391bba06321c4c0370fee0334950819b002a2d545778abd071210e419a8ddd081204746b8480b81f600dc3fb80cd2542066c00a87f90fd6164c0638103806e0cd40818ec50c46285c3ab8af0866b284c5aa875715dd040e21c8103109e52bc4f18af115ea259c2b385a709822baa0c6cb7316d62d8457d865f0ace0c4485c8d228207040c4028365087200dc42789e31ae606343ab8af115ea4ea455991b50fae50f20c6cb7316d62d8457d865f0ace4ef207dc0cd03361fdc00a87fb0ff220143f580fb066a4a849d280af293e) (ReplayFast.packedGroup 6 0x201450b807d010a2d8489d809b15e207fc1898397137d026e03e8b5d10fe00446788a9904c901f603e81cf157e026c0488061077a005407f8ad9005a2d6489d83a3088206c20e7c79f0136024400a80ff005a2d642208b610942217c1178b5a83632d841fc82ea81370fcc048806101fe2b640168b59100a026c58381b1010a43bc49b891525da290c57841b181fe2b6404d8b07071a024400a913b07e60ef40168b5900222d8421182eb16ba21fc678826481370fcc04880ff005a094c21181cf0362027415f809a84a7024400a913b00c203fc56c802d16b22014042887b1dca0bfc55f83a308d624dc48a8a4325222bc20e7c0912ade0fcc07f802d08464e8c19183ad03623574ad182bf1496026c00b8c2d09f60bd454c802d0eca1ca20d8c3ad002a2d84048913b077a03fc56c802d16b24f3c54c8b5d05d60e8c55f80eb00f902461de801501fe2b640168b590a6e2d840488af103620a1c99d8b5d10fe106c152872f039e112c2249093001a155cad38308839f0ef429b8b61005a2d6400a809115e203fc56c933b16ba106c152872f10fe0a1c19581b11cc200440e7834f04a601bc14790bb19b22f6c05d87831f05094e29b8b61002a03fc56c802d16b20ef40488af126762d7443f841b054a1cbc0d88287039e0d3c39d873d165a07fc50b816702fe1c3c2ba8253299e0ecc55f886f13ae43fc2db85f8839f0cac15d84ed085205fc2ba41b1802a14dc5b0809115e20a1c0e7841b10fe03fc56c802d16b2024457881ff0a6e2d841de8a17072e102459682a50e5e06c4215844b0892424c00685570faa0bcc23589371e1a21bc55f41b1865621fc0088e3b07d20fac147829526c60d3c12983810362424c643800c869f1bfca3441cf81222bc429b8b61077a03fc56c802d16b24cec5ae409181220ee455f81cf071d0bae39882ff2211073e04883ad077200b407f8b590a6e2d841de8ad904ca2d740e792150e620bfc1a78a9502f909965a58015160e0ef407f8ad9005a2d648a6841b16b6202c59641cf812203fc1dc83ad0706005419283bd00222d741328673152a0bacab483e9101e023479181ce812300b407f832516b214dc5b083bd002a2b64008807d102a205c43f86cf16ba1cc425082ff16b619cc54a817d06ae1ccc04890d482fb0fcc20a93131c5d01f659e807d165903c6192835706aa3574399809101e205f4009816301b9106e07f8ad9005a2d6436b914d16b50ef600a92a10a6e3ba2143c02d16b203fc56c8a17160e535c51c422f963604620d3c76f0ec5053e6f390351ec503fe0168b59002203fc55f8e0326a602c45ad870b16ba034443d89c7002904166889087020903fe08d802d16b2034400a814f10fe21ec5ae8b6125421cc42508b5b230257245788b0729ae102424e8dd3183603fc72d8a50829f034400a802d16b2004450b881510222cb41d883b70d9e1c2c3818b0715e22d745ad8311169612848d084c116c2158c48240b18022565a016c02d029d01f62d48b4a805b01f4016887f16b900b6143802d15b2069c2948b5b0dba02c41cb8af1165a2a4420d8b4a834f069c1438b610022285c3b387690cda2d6c37d90010d8e52fc5788227160e535c50040b1834e2114143802d25420ef46b9852916b609941d98b2d1696130435c8227016210aca67913a8163069c5b0802d15b20bfc422852916b60ef46b98287254209945968b4b05be227c26086b9045e089c3f187e1284a08ac08d8a17109a27944f489ad113a1ec46a8915f08d611c40b885070aa22bc41f98957049630b44de878101f2031c0584529850e00b456c81a716c2211495086fb200252fc5788b0729ae39721dec1a7005a2b6417f828716c224dc4d589d713c61ec46a890190a0e0ef45ad86fb200252fc57894d722bd0ef6143802d034e2d8442292a1142e1aac1328dbf109a329c0308895167a0dfe548802a850f00b456c81a716c22114950807d142e2afc1d1887f16ba0bfc1bf8b5b0dba1da41438e5b109a212c1de8c7911f624e44d590a90bb21ec480c8737056e220a1decabf005a2b6403e884506fe2cb4020887f16ba2d6c3b481a725420a1c426842b1b7e01841d182650dba2d848f38d6503e6089c04e94cf15e2203c72590c4850f01f40d3802d15b22afc1d1887f16ba0dfc5ad87690dba0bfc5b08a1713c627944f488fb1ae626b444e822b0bb21ec480c90a90e6e092c31d88ed050e07048af843b0d3e1544596428780fa21fc5ae867d040e479c596426596b61da456c86dd160e535c118828704ca21321bfcabf06fe0e3e2a58b3c86ff1bec335807d10fe00b40d38b61108a39141bf86a3183a07cc1de85e10a510dfe72286fb0cd600b456c8abf0746069c42292a100221cbc1bf8b07077a30e435284af2aa61d44aa680ed0c920f0c98e8f4129ca089c3b38cdc86ff391437d802d15b201f443f8b5d034e2d841d68af11d36276c44e900900c227b4335942e805719b401585e0805b52f40089607008e069c5b0802d15e24604982402d957e00b458341a790f601f6008880501a2005458b835f087201f46178b5b06fe021455681a70ed2351c42694e50b3a2bc21bfc01106fe32bc5ae402d942e00b45a5437f81a200545b092a1185e2d6c58b807d157e0e3c21c80110ed221344f189211ae6137456c8d472bf22bc203ec07d185e))) (q (q (ReplayFast.packedGroup 6 0x4e2038c57d00fa01c46f08f5504ae02142f785610446087443f800900e20bc44eb8961122a48740ff82b313362ae2159c4b9104e15f406888e10dde0aca178c0850bde034487f801484af095c111c07d01a200542be882704460bc42ef81dc85e301f41118cfb104e15f406888e105e22ccc59787311af90bc604285ef044601c403e80d1002a15f46f085b715662ac472687ae844701c4023821d00fa034400a882704462732038c21d00fa209c06880151e1a21fc03895c92ad616a41244071843a3c3443f8019297e01f40688015104e1c4403881dc84af15f48a6809e843b004412b887f10f2095c43f8f5500fa209c2be80d111c200548a695dd013e07b40c3821d010a197c2b085ef081220bc3a389d709460cea12bcf5500fa209c2be80d111c2005435482f109aa177c042807304ae27441dd8c471d0202bca4f44d580fa3d5417888270afa0344470801500c2135444c83bb13c23a04761809f015d0bc641380d10afa1aa447080151b460bc404f85df0ce60184928834b1132247c4f084ed06d22ec427488b489db2c2455a873101a65322178c8270afa0344470801505e20212274c767044e04fa080c01110fe21e203ec4e9020201f404285ef104e15f406888e1002a004440b82f1077613b43ad44e9820201f404285ef01a20054413870909d213b62d4874689d302142f7882701a21d6c00a41019eaa034427686fb0e121c14367807d010a209c2be88e1002a00440808061065614a43d784e90766211c4e88c470a962caca698f288a97211c4ec89ad13ae35cc2f785a915ae2d3c51982ff0ed210ac3d8837909ae339a294c11b1fe113b6a5f8ff089d32af4ad08ab880fb15f403e44dd92ba25846238813192a396c524876285e30bc426e8abd156a10e47ea44dd8bde034c78f85ad1609135603088b5002901c619580d1002a15f42ef80850bde158441388e100e22744623893d09aa188c0138e0f0b8e172421587670ce6138409e872507d6580caf344d595de2d3499d8ad684af17bc2b0807113ae258425c89d1188e209c3ad86f70c4600c467b8ace84ab095412b959f05da3b3a25cc023003e161a1e7ce3b052e0e1e7b083ee8693004440b407d813e19ac03e4259814e05ac0a4414b8296234c3b140f380ce027203ec5df01e63a4a003c097000e01f412c887b06924a445754349800e4bb41e78ab28203520c00a407d80fa025c003825900c20d2408080d1002a21ec01b8011278e22d2080c0071ce204021a4c007201501f629b8096800f001c43d801119e200dc30089af1a820d247048bb5039a195432d86310ab5001e01b8019000e21ec00886c9102a0e0c7728d171c0633c429b80d100fa005443d8061069640145668aef05fe362c01383f32331001e43d80111c06001a1bfca49205e1d8a196c23f0add088e9ff832d0445083e107809e831b06340e24097966e025c66542c78ee208b46bc4229911e1a320f7c72f1bb5063632688e28163155402d895a812f3e4c0c68b6b03de4d4c5b9865f01a202c43858ebd0d9e2cdc5c08b55012e12dc9448d7f131d07be11481ef1e1a00448fe818d10fe1c42114c1ef1e1a0ecc00891fd031a1bfc02482290ba60c8c11780eb19f251e49618d971536292c6ae80bb0c9e15cc1f88599285637d4ac74229831a03445c0801103ba0cac6ed86732c06579c6e38e8f052e35620f7c1ef02322b8c5888b73046203445c0818d16d62bec8d884d5166d07be11480d117022c44571818d16d6046437f8afb1cde2de40f787ef0fe615c407a857305fe4f7c609829707e64edc71d87bb0a2907be588811915f60c44571838704521bfc5bc818d16d639bc0688b810236134417f8c13080e07bc47c891f126a2784ac0847125462d5488b892483df1bfc5bc86cf031a2dac0688b811456328c652896b17a20d0c3ed87e1018e164c2ca85ed09323d8c397808103de223c03e8ec5014e1722114cb550022205c1dc8811070608a443f8b7884532c4457d8311031a2dac73780d109a22e045718a2b00221e7c17f905109d2304c20382c700fa3b1495092cf0ace45848da94af13c627844f282290cc2041c4908913135a1e043b380811c3d0b1e3398011251217f42b88c072956084424282c6831b03445c0801116aa063437d866b2b8626445bc8e4507063e4c80094bf2c0e2bec71b8f3d162213445718311044e12b417f9161123a29845b083f5224e3a3c592435181e630720c6d5c3008a19b40688011132206343b088bd0ae24b341ee8c231dea0d443fa813b03564f820c6cb3716e626445bc86db01a20dfc2688b1116aa2e040088f93031a581c571437f81a20dfcae18991297a4f845488f9286ff2d5459b84b90b5216c4a5e8b4706fe2b2225cc09f0ec2373a24ec7c500c50b9617291f288fb1134767444187be0672193c32723d9106e4db80110cd61bec891439f82fe02ea1c7c7b911110d3e3f987ef096e13043b38cbf0e4e089c5d240ab8ae2181c96c8157219e02ac25c4309949a031c3f7858b0d4e21040f983f313e2201a17ac0c725e10bce30c8e0d0c0e0a345ed41b1873e06c2143c7ef0b2509961d794fb06f9094e07a8592839f18ec48741b18dda07fc31e40ff88120d1c7b8833f018e1a343ef849908f9026e3b484dc81230efc434408581a201f60488061002a03fc56c802d16b2) (ReplayFast.packedGroup 6 0x182c2b389671292311c49e842b087628ec425837b01461dbc07c888b06fe169c23f87b682730024016828b02062d94068801510360cdc4138add152e07b41528b6f0e5e095c3f785e0820700b400480d1002a0cdc00888270372088443f8811102a0e0c081828b027201841958eb704ae1fbc07a85e1052e39cc3da87c7084e184c0bd865284af00441958eb7051621fc786942f0986183c30992ab237639cc14785951fda0fc41f7844b0576424c66c4139810a10cc4dc831313c23b1c0138dc515ae284c0ff89be8207002411083370202095c042801110fe20541c181b9005a07b40688015104e04e41888439020617b437b847b0eb504e6204881b16122b3c5018b01160a4ec432f8a19054a28b40ff86231ba21cec09c90ff0be6092c34f820f087a278c4df898712920c5c7ac87808207034400a881b066e04dc00f810284af004443f88112a76558c73942218372034400a802d0012209c1369611249608842fe825684db034401680150372209c124956b0e2252fc2d889b48373002409d80d1002a00b42048011104e55ac124826d2c220ec440b86cf0516021405782b305e2534c0dc42f1865602142b384c110360cdc008882713c627844b38d7318d2169c41685b101f21cbc3d78d4b0bc21da47ff42b39036018426789b913c10a2e2fe9289117a15c46e7949084db034400a833704ae17f46ea81370032128450d4257802a10e441382491036201404280af0ace52bc1b280fa8277004450a402d801200b4384825d0cda04ea016c0091322034400a8337104e00b445a806103d200aa111c683200500b6004899101a2005445a806103d200b458589dd169d07a600881e9251100b60688015001226442048337104e00b411185ed1ade188c3ad4223802a22d4030924b10360cdc0088827235a06ac1108b0d159e1da436e90c50e5e19b46e3829717b61c9c73093b6844310241888439026e0084511950713f504de21c8757181a03ea004c0d1002a013c507809f168200241118257026e2c0c97081818872280209bc04f04ae2b54068801510360cdc008828b0d9e1c14110940d00921da4862826d06561cbc1d98cdf0cda43a409b848909260602145d4bf04d909d642e8b4284db013c8054257809e034400a8257297a2c0a12bc04f141e10e471880fa844700240688015009e2d0404f8b3d0812283c40d8827167e045c32f82230fae2aec5188b030f9610e42e0920c8447013c0688b3f013e2cf400485f10be600545a08409141e206c19b8ad5171e33d41cb8a2d14322ca431f824b1196083c4f1891510de487a107ca4921121a7a09cc3970cbe275c4e88987122a35cc6238f59067e313452489308013034400a804f1682027c59e8409141e206c19b882721fe275c4e889871ae6311c5249089027219f408b887f16521b54107800915aa2e3c1cb8cc91eb224c2107c0d1002a43fc4ed889d13ae24840278a0f10362c0c93688ab1bba3c7c21c83850fae3bec7e24139809e2cfc068801521fe27446238b41013e2cf4008885d1686534c59d40cd88722c0a038cbc51e4d013e2be801100e204e402787f11fe20ee400c8817019a19ec33c867301ba027c388934704ae09b413242038cee19d406e91ca81e70bf444f40cd8cda013e079813900e2034400a857d009e0eb40668b51169a2cac10787310dce128c0428e3124fe17bc4eb898712c23e24a468586819b04e40668071009e03cc2be822304060212111c0d1002a04e441386230b52282c597956b00625724569420f809e03cc038857d0407027c2ef820f00920eb4068809d00fa02e204ec323012a0f24126809c809f03cc03888270afa0344470801104463fc408d83b9102e1b3c12b809f0bbe3a04030834b04ea521c413857d01a223842ef8061069609d404f8071066e00541018adb292e0e349088a93255a24cc141872f188e1fe402742038e620c642af83f9178e495c930933313ae27444ed862b0c5a1dc44ab8987124e0c7c44e869f0796484423785db11ce0a741018f8884eb2d345828ad707f20e341754257802201c41dc88170d9e034409c88270afa238400a80851c6217bc12b93a5169a2c145958a131d0210e439884a315ae49fc5fe9265237e0e344eb87710ede18a43f186630cc2137449087190f16161c130c0a506d5095e04285ef002201c41dc881701a204e4413857d11c20054311864704ae278401385a908722c0212bc3250bde15f4634896b22ae3ed41f9813d01e20d54a8f8d9904ea2682111c139019903ce079822300e240047f8422380e215f409c8c5d01a2005404f8ff10516355458040f3904e01c42be813918ba012406888e1002a0eb47f89001003252fc03e809f2bde021471885ef0446188c8d480612aea13f412b89e1004e28ec215804501e5095e2f780710646209c2be80d111c200544af8c69097249fc8ab92050b521cbc39c83f300b62b4c794918712b60bfc3b4800d084a14942aa422381a200540388ff1200204e400c857d013e02142f78e31104e3174af788e1169e2cac56b876905fe4484030822312be31a48ab83f3137a0984063842b0b0e213426c8dc88447034400a857d013e02142f78b4f0ed244840308ad700e2209c47089a913c21764426872f085650bc04e8dbd00cd087603694e282730044038887f19e23fc203ec1cb021e)) (q (ReplayFast.packedGroup 6 0x2d7a0b0c9cb113a27045dc89c3125210b40b0430d90ee0c32282c2950cda38aa276c1e701bd13a6182872f09bb1f4432287d282c30c641fc8dff1dc20f2c113816089b31024500831127dd13562b5896e898701b403592ab0ca6143c98191b901e90d66188910a81270a541478093001a13ac27a8358894f1cec15b44a38c1e01b43f587a50b2214443fd447b82e617e2237c0f518ea049221bc20b06a6094a213d07b0d3e248a1f7c65f189a290219ec68b067a20b21cfc4370ec50bb654f831b06d108e654f823885d32d2c2d78b2c83a750940ef86b50d66074c40487b722b2341216ac32b05d20bb42ba83e9073e0e020a5c3f5062624dc49a891512520d041e593d305aa067c053816b02950b261fa83130736278c4f089e9122a327c494889d1a3e0d0440383cb27a611b4898846b04be05bc1648193014e326a1eec7b10f560ab428382b68793242c18043bb8cce1e2a1d8c33125d10dae3958727275a150c91942f18ce6220400880f50b2602dc6e342b1916a2b32092c0f5024907a660383dd0356057c1f890b7052a0032051c4190c0e028c0d58b948233197c65f82d9154902ae2f882f08147181c055883707b900ceae0803306d62b9a019c1e9023207a45488b0901d60ac4051880f0d9e1c2c74088d9161a2c2c07a865f234e16542f68a8909322c4401991be86d70ac4051880f06d63a04110436b8562028c407836b1c8a08821b5cacf05622c241d88b1106d621fc58640a383d200440518816876321ec158436b80664cea158c01119e22b9c7018acf1022001c11080330dfe293c37d933b161107a6581804f000d028e1dd8acf07722b9c008881106862c440518065162600cc43f8b0d26762c2411181e900c1028e1dd8acf07722b9c1a18b1100660ac4586933b16122c1c110866b2a8e2c4c1118061014646b40088e37160a29841288e891542278439794588147004495585d50b1e16240514365a35a164c2c880df01d212bc3388ffc8687209c00341879042347466281868563004461541878812332480e83470fca0c542e485c7056205ac2978186867719cc6c142fd895e305a017c8250fce236c461892f1282275c1e585c710620a0c01742f1903a25cc4eb8872857708d421a83688567272c44e89c1177210dc951846c84db1e8c486819788d6065c2394257a3f61ad416581d3218108ee20694b48457071423942298be617c4a69876913c627844f28d7318d224a44b589ad284a08ac824824b112224044a787810b9a0c847e584e51052149c3d4414f8fee4d1a01bc25704b60cdc9698037194a270c35f403784b64b4c01b872f029e2d940ff83970bda423411489c316e6328c11d8b4110fa210c1f98f712a1508ee42083f31ee20d1c17a868c84530e5c84689c3194a328c0ff85ed143e102439e833f1ee20d1c18a83170d1a031c0bb8989093216645a04037829e17b45b281ff072e096c19b8229214e275c11d8917194a2fac4e1913f0d7e00da11dc1ff072e0cfc7b887df21d60a9401bcb71006e2dca114c3f3081223945b9414f96ca07fc1cb825b143e2dbc50882ff0452053c282822116e2201c4e189c91396328c6528c79113a2edcac0826b047605e402d894704da43ac7b187e30cc2136c34284a684db096c1cb81ff0a0a201c4e18ca5139622746518bb7139231e4ac0823b17161cbc8208b72829f2dbc17f8b6504b628440ff83970bda09b40a78917194a26b463c89c30f62379c5cd8f8d0e5e1cc4286873516e22dcc41d8841239a21b41f98b7523aa1dbc21e81731e95053e136822916de0bfc5b2825b142207fc1cb85ed05661ecc0a789ab0932261c34587e30d0a0d0c97a8b40856707fc1cb825b0bda1cbc398850d0e6a2dcc15989ab11f6560442083f30477288411d42b385fe07fc1cb825b0bda1ec46f3872f0a1a1cd41598b71100e272463c95811f1a352411dca1f23aa0d1c0ed816f047623cc16542b38e5e20ec42091cd10da0fcc16d8b7523aa0d1c3b7843d1df109b65b78b65072e24dc64f8b9b04af08845b8422984420c441af8397066e17b45b7825b143e2dc43799391138627246518ca5135a358c12b8b6503fe2e2c0d8922516e60fcc1148d2b1bcd08a60bb850500b6092c4bc85fb1a6e16141144257866e2dbc5b886f306be096c9c889cb113a27244d689c3194a17b433e826d267e489421c8435086e07cc159850504ad0ace5ba80650cda0bfc3d88de70ece262c3978525181e1c9212bcb6516e20c4419b8b6f0de60d7c12d9391138632946b189cb113a270462389c9135a25ac1cb8a1f04da4cfc8ea90ef244a1e3421a843702de07d431d82cb0c7e0adc7a5899d11ae14b429382591aa21d0c4418a1f04ae01945ad8887103a1732136c3f308123f9c5b9425796de0d7c5ba949f087245ac7f34221805a001a0dccc7301d22932073c0e70fee30620c3d0ff13a224f440d884f087a40bc204837f0e32234c44385c904b23f3418b814882070a5c71d8e6117b5028e5cb8372805b00240688015066e209c016810316ca287c0518187161604ec3ab8b6f018e1cc445e8fe12825028e081802d01a20054004828b010a028c0309401137227846ca4139922a0aa2051c009005a0a2c0428103143e2d9420480d1002a206c0088827078e0cac75b813902760ec45b78731175e27bc12489d713a2) (ReplayFast.packedGroup 6 0x3b3c07a87f103561cb424385908173021c063808500c6006401985ed1d16041403780b905862ed41f480970fe20c94068872d002a061c68681e081733b3c72b872723264bec3f88679016a48f2043c0b9010e041629085130e51021e03180b91d16021a05cc0631d9e094a043c0631d9e03d4008806f010e084491b80e11d2e1652043c06300de215c76780190fe219e4339866d212a034405140638032004403183e307ca06cc75b80b902be02d46e3815302fa0a1c0438105176a18643dd89ba810f0064043801900c60f9400883e31d6e02e407a815f016a054c0d9817d1b8e19cc66f83d9271205ec39492bb00de0b041ad80a282f713ec6c385130b2d02e603183e500223fcc2b883e31d6e19ec0d9801902fa1454043c0d10f75018e008806301723fcc33d8297297207b40438bdb237216dc940958f0a1e4c6400681ad0ca5021e05c94b917aa021caf3817b1cc2018c0f682970cf6005c00c80d10f7613ec28a833304fe4c020f6c29722ea170a05cc0110262004405c8eb707c219e407a842b0032025c0f6872d0e561d9c0be872f04fe022c0d681bb08a200545fe85ed0b2212a498041ed812e004405c8eb701ea021c031842b003200cc24384f5271200549c385950bda031c0f0c4e1010a20740c38aef04ce188c4f38026830f207478f40b99ea2034400c801101ea08443398373010e028e04b80f5005a498c08080b91e763012043c063010a021c04b881d002210ac00c80a30fde03d454a94b907e6464c20a8f5f0ece4c640be81ad08a2005442689e118d2061c2e191b90a1e194a0c3d4ef012d028e00883251d6e00647f98d831aae2a3c06281b7014605f40c3828f07ae07f20c3c7330e524aec8c9417d8eba15ea051c7230e66464c28985110b2d018e00c8065180e117c03182e70e66464c27892a680c700442b88ff30146025c03280190bfa17a427c8373042202e4339802d0202498a00cc063003217f46e7410590da1062081d5e7020500660688018817303d422a404da6a60412015c67b076100660038827002a0214031832b06be004400c802b2b92453402681e115b62d9c05c83ad1dfa40545a68da50ece376c54a8dc72c062f4c1c340b981722d9a026c0632b92004437d83d513da49c2015c063104e0134a5e802b297a004442e83ad19a61a44031832b0022097454a8dc706d6166a026c063005a00644138015010a0cac0088af316ca2a646698b670d9e013456d817d150a4e920bec06300221cbcaab87ef01ea2a542db958f05aa1e72026caf3153200540268129158216c412440198cfa018c4138085002a2084195801102fa07b400c914d149e288c5a88adf14da31543118af703fe10240f082a5175a182c30089d10856311c49e8e0f030e1d9c2f68ecf1d6e0bc20f0c1ef00c50066413867d04420064931887f1e1a22fa00cc82702fa07b400a867d153200645b780af14220eb433e801500c60cac00895570fde03d454a851d047a089c1b581e108564aa4b01931306a907b633e80630022572409d81ec82fb19f4031882700221e7c0be95c903db08849318fb325560cac75b812504160cb20bec0150f3e19f4413801102fa0884931871119a505f6398867d00c60214410832b002202e46698a6d0d9e35ec67c80eb07e6104c0f98fbf25564bc205cc79f104e018c1958ddb17ba580c07a95e7079d02ce70789e113ca31a44d68e9b0f79018e1a18097009e02e4031817d15d9018e05c80630022177c327863d06560eb4a9685c1250e2d8c059417d805a025a05cc063068600442ef864f0c7a02141958bdd0ce6453404b804f103a2d0c05c83ad03d902e604b881d009e2d0c1a486fb017207b2031c0d1002a0d0c04b80110bbe193c0278b3b0aee38c431e8ad5010a207419583b300c62f743398b2920962d0c17f86f503da52fc37d8b3f01e21cc41f9817d105a0f5c4eb89d918fa259c4d680f90b4e135c47f41ed809e2b54576933b167e1bec34b40638766034400a8343012e00442ef864f009e2cec2bb8e310c7a2b54042881d0656018c07c810f29f619e43fa84930912109484980e1291e1c9459f81ed043e1cbc3a482a5231e2bb2212c097009e2d0400a8ad516860bfca6987690dba278c2128b2912ce135c2d34685805a2bb2341c5df26f50b5622482d48c9f36f47fa40bf891e1b0c05f83808c9339b403746479dba1a8231ec343146218f2322d08906fd18f6a5e8097009e0344ae481168c0f007c0108346870f0e1c1f4460180222f622f0c0611645176e00a8b7e89db13b4a8d4543a30e1cac39395690a863cda2ecc39b2219174e0ff90eb03620cfc0ba80808b830c8c1be8aa700c516de33d8d3a89ab202418b84d484c302a413044678866221423388d3056e0a747ee459d87560c8c6fe88b919d50a4664a83190522000c085449d8ce219ac3f487f729f60eac24e458b8de609aa05dc3250ffe0eac22688b9196e02ec1bd45898cde36022c2c3170f1515ce0b783408adf11148f542f38e9a0bcc1099535095e27ca2b5ce3b0e1e06d40bf80128ac715443b587a88ab71ffc4334353a32612bc353821306a62a1a2aac6b90cce2a922a5c3ab035d14a64ca86b684e7200419587530ce62f7407a89ed23720a5c38b8e47285609ca293c06b01d216640f384b285d30c9c06440ff83fe03fa042c08505d2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2784490850317d22aca043c5fd0242308a03ac0d1002a0024030801100ea021c45a809728ca0ac4457866d013615c445e85fd184646b43fa81e5016d026e17f89ff01a200540048061000e0fe4219881f010a099c311802713d2227423583831c8a3e9404d8af4812f021c03a80b3012e116a059ca910725025e54880d1002a0024030800707f210cc40f801105fe025c66986cf0df64b3404286230ace009c4f4889d08d60e8c4fb8ac301471da404dc2292241025e548800900c2001c1fc80d1002a10cc0198ead063243bc49b89331242311c82d80270df619ac1a88084810f021c00480d1002a519456b800900c2001c068801500ea088c57740878012018400383f901a20054219807500222a440438cd315ae2d4455e86fb05fe0e8c5a7846b0ed204aa043cb5115ae002403080d1002a00cc466954d00ea001c1fc8f05170a2d3a03ac5a100ea00240308007103e034400a843307f2021c042809715ae0bac5a6409787f210cc311802724ae27a4398889d1811021e004875e80eb01d40088383102e1c4406880150012018404382b1045e29b475640878012018400383f901a2005421980110706205c3888827071a0e8c01981dd16362b0455e87310c16188c145808480eb1ebc1d18ade80e714340e14063800e209c068802d24c501164b48ad680330c4445b40098012011400c803300c6177c0428e450706034400a8439000e004437d80970d5619f40278a0f16761a0c01389e313d2245444e84d915da0cec1db8086808b002400c803301a20054003804f00c6177c1de80111682011456a857708720e3467b89e3124235cc04d8274808b0024022866d000e013c0318be50d090026003804f0a6e0344031801100ea01cc08b800910fe37ec5764073803200cc0688015000e013c03180750872283c2ef83bd002219cc381918115da2804113813f0ece30dc4268b4313c231a40394075800e013c0318b3f01a200542ef83bd003200cc0088ad501662d040518b4300ea10e499d838d05d62bb41f9833b01e2203c3418097010f09441e140758032018c2ef8007009e02cc5a080a300ea1d9c59f8ad516861ba439880d1002a02146d28b3a80eb006403185df000e013c0598b41014619cc59f853701720a5c1478295010e01d493b80bd0e4a3db4061848f099a151432840c38032018c2ef80a3000e013c56a8b4301a219cc1de8dad26762bb205ec4eb09de133205cc007009e018c59f8ad50032177c0598b4101462d0c0688673077a14dc393872d2c062f4c99d8007009e018c2ef801115da0c9419d8733070e124c06140a38ce600443be887f0dfe4c8436280a30d8d02ce003804f00c62b5459f8a0f003200cc06880150bbe0ef404292e10dae10e4516838d13622cea051c2e525161cb204bc673052a45749ae8dde810f004489b86c480c7018c04380f50e1e15c471d817f002606a40f6856b002204c432980972326146c28791b8812f1c3c71d817f0205021e0438063003200447f980bd012e0dcc10880b502b219cc3ae80b302624aac42b80a2816700447f980bd012e04141084097817a018c0088eb70cf20f9c04b872b090e02cc7458fea816702f40088eb707ce19e404b872b090e0c940778594812f02f40088eb707ce021c3b3806300321cbc0598e8b176a02e404b85ed01a222f400a8d930a322ff205cc063017a004475b83e701663a2c1928bb5010e1d9c00c8033018e29fc2c780d1251205f2059c5910e5e004475b8325095a02e45da8e730b26031c53f8325012e00447f980870ece006401980d1002a0cd40598c0717da52ac006861f0f26061a05cc0bd07ce018c05c40bd8022021c0318153017a1c6c1f682c322ea1644254897e817b0044031808702a63adc05e818b0b2a12a4080806e83170044031808702a602f475b832501df031c53f80111d6e0c940438767003200cc068813101de05f600a833501670214008813101a24a8400a862318e2004409880d1064a006401980b32bda0e1409d935302f902ce04280d1002a00440988007064a0c3c00c8033241e02cc78e813b02fb581c93140b381a20054003914d26a6293c20d8e95016502f60088063010e054c75b83250cf23fcc3b380190066552c0638189031603a40c183ed03d2210405e8295010a025c40e80d1002a05ec00681bd0c3e212c6d189e3122a483c45f417b8a9214f4329415383561c8410841018fe206ac2439432817301a474581e2810f021c0a981ab0fe2018c767828f01ea02e4064c725174213bc751806e8173054c0d580b9090a018c76780f502f6164205cc087052a02e4006871d02a60f9c1ed81ab064a1fc414780191e32125c254806f1ea256249558101038e063a05cc0b9010e018c767828f019102e60088131010e1c74397815303560c943f8801100c63b3c05c80f5003200cc04b817d1d2e3b24554886b0996005402280af030f504c931417d8fe23afc074810082a700440318ecf01ea3adc6e38cdf02a60fac0bd81250b2246ec7a88e6082f7021c14792aa82a7021c00880631d9e03d475b828f02a602d4037958d0022018c7678dc71d6e041605a828681730a541478c07239e4b1c0068541216e12f41f38564810f018c7678011010e02e43f88eb5035502e675b815f07e1021e0318ecf0022021c05c8eb7016a0fc205cc0b900c6) (ReplayFast.packedGroup 6 0x1e003827283df001c62841ed800e11720f4c00714b1079600393a083c7001c90b41e1800e294a0eec0071891071e003879a8387001caa141bb800e55820d6c00727e506ae00387cc8353001c5fb418b800e4eea0c3c007252905f600393dc82c3001c5dd4159800e50620a9c007294105060038d88827f001c642413b800e4e4a099c007179904c6003922c825f001c1e2412b800e2202092c00715c104860038a26822b001c1e04105800e2c3a081c00716ed04060038b7c81ef001c59a40f1800e2d4a077c007168903460038af88193001c56340c3800e200a060c0070e2902f60038b708173001c38640b7800e2da2059c0070e2d028e0038712813f001c5c1409181ea020c09292850b29021e0038b7d164a2dac48d8ae280e301c43624063a10a27e2024c661112100be3bf8087061a21dc1d0804900c631bc04d8091164a00bc58840918122001c3bf8087061a21dc1d0804900c631bc04d8b0f164600be216802e8123001c3bf8087061a21dc1d0804900c631bc04d88650fda02445848b050da6027c4e185ab100e4e645818c5102520f7a04fc30d0efe01240318aff10ee21943f587e910d201946348d2d18f6478457385ed0ada38948d3954d05120454037409190ee21a40278065010a0e44048816116322c742b3865f0da6027a048d03d28050126024809107a2026e003809a81231dfc43b830d09e6024400380490137536c5b8409180ca19cc5f081bb1cee32c417389f91bbe123428a404988561dfc43b830d010e02449c48853005f019404280490bda00bc5c3903d0136028c58c409ba07a026c051c5670722028c04f409b809e2d541c88d14805f001c0278a2708ba2d4c59a8b2316fa2da42b386d509820fe432f896f1182230c017898f1306274449586210c4a0b646998831079a1a7c39e8141049501260038065010a024c08d804f108a026c04e80b3144e11745a98b3516462df45b485670daa0fe432f8d9b009225bc46088c3046a08cc0848107126a260c4958d3307960f340a080b711ba092c0e2829d08d102de48087811f823d62059c093207a028c04f855d0ace3e6c5aa8b19234e099c057c8070002270a051c6ab0266197c2d78b2e813f027c2d78b151cc6298a04fc04f22ee446a04ec0070139026e003809b013b2e1c587409b8722001c9dd8c5100ca0214049804f144e11745a98b3516462df45b4856709821b541fc838d0cbe25bc46088c312ca263c4c1892b197e34cc1e68361046605042d380f70c3e2d1489291a6812f001c77992c9161d024e003902c812321dc31b85570ca21dfc18688770c6e560c43187e901c232842ab92ab0a9a1dfc032861d0a263afa043c8770cda1dfc3a28725010e01949a685571b0e0244adc800d08a24caa048c00710ee1dfc3a28087269a155c336872500ca156490d84fb10d20a240649076810f1d1468d407d865604bc66340758e4e024c39240739cee21aa030ce771c81013e0308085103a013a031c87701220dba030c06501b6206c027c00720a9013614a84490e3d012618c90b9155d00ce00385ba805b0004ae8401580ca0212008c7f10405002649b89e302e211c464a8a490319001e003804f005a01240048aed2302001c027882701a2004409d952b022d00260248007009e00b4507822100124d4c55d4009800e002403080d1002a140c49a891f07f210cc1cc846d009a5724019404d87323c9408e87568093001c027802d0012018456a804915da034400a8503126a40245a1914d044101260168007009e2b54507800900c2207c0688015167601341c1838d074600cc55d94bf1e1a1b3c43f8b43009201f4031809f168202142bb8e310145018e003804f005a3c3443f8b4301a2002403083f9002a10cc8008673013a2cfc2bb87310c150136003804f005a2cec56a804d006638d41918007009e2cec068800900c20fe400a8433103e3c3443f8b4305d60bfc59f846b2002175c4998b41096a0212026c02d000e013c068800900c20fe400a8433103e00440268cf110fe2d0c1758f05167e40045a0404d86320d7c59d83f90866283c40f925f1576247c4908c69125224dc4f191e118f63f7c64a8e1700e500b60048061000e207c0688015002201348a6899110fe04ec40888150d9e0e0c0168a9907720d2c031891f1242328c634893713c63b9c64a861f018202146e28fe10c4618a4200865f15ae284c5958abd1a660fe40e1406380120184019831920b63c947bc903e805b0044026887f102a001c8a6802d027600240308acd15ea018c8f089d71242380453388be80c700240308007009a45340168af5002221fc5758991275204ec56688150706204440f872f2a762bbc1338a770b6229aa026c00901a2004403a8087012e0134a5e960700660d2c6d1809a809b01d4043809700120344031804d1d024d4c019834b0706026e0038009053e209c068801500c2284c5778abd066a140c34a811d177d025e003882701a200448c0952b2749021e03a80090022021ca95875f00120184003882701a200540088075010e54ac8c083f92ad602bc2d8862f025203ac3f983230b2617b46b7408780ea034400a8007001201840438063009a3a049a98033069649441c1809726a63752043c07501a20054003800900c20044a5e960700660d2c9288da3010e025e042802713c6)) (q (ReplayFast.packedGroup 6 0x2ed41f98907018e164c2cc828701ea40e48cb429183c201ac0f7880713822ee462389c30126046c30882430696056c761884d0c3e09f40138629160a0a4458c427d876240ec1ed42438c22149c0f392d9176a4bec0bd88210486188c51d80f501be3f0a121c61125b24bec1a684ed052e128c7f9417b876e14fc05cd1b901bd025e2c88365095e1a6497e406b84fa37f430c8097012601ac121891880d709f46fe86190172024c0758097083a105c1f9806b22821514121846f0b320a1c3f58fc9207205ec6d38cf882f702cc1a587250ff61d9c7cf8e0529624a0c0bd815b27da06fc49d435796f6009c5a8435595962c4c5938d2f16ad0bf64be868e85e7391c53242818fbe1f942e5427d8c224b6407688411fce09f2121c0eb2282090c2cc421f8f4e2c8205cc0b90c2e087c20b8839012e20dc0498cf901d6166414390391b4d087e05c8a7d01920c8c07b8a29020618440ca884125b23f9c2ed875501da0d6c1ab80f103e60ea409280b3043e479c00b867b11ee164c52d8c470762534c05e427d8b32164c121c4891be902e603580b9016e185c51481030c2221c42ed81ab048603ac8a085450b321fcc1d8812519f603c424c802705fe278c4f48987113a11ac1f9884114be2fc2121c0c9006603da10ac32f0f1e01c205cc61b1fce025e179846f1bf901ae10a80970c220d5420b806b19f203ac14385990a22147c6d3406b86aa184417e9509086e0854035806d0706025c17e95090746011c1aa8a29064633fc981804701720a0413e824314390d56308821500d64b6210ac2fd012e0c8c1c18dfd14fa0d5c1aa80ed00de0854a844281808e02e414043a38fd6147217ec0970a9a0bf406483a3024a1f1410c8dcd0a5603b476b8dfc8a3b03d4134823f0a39153604b83230706024c308812919f203ac53e8599149635746fe8549a072147c3fd4097812e0e342a2c2692281117659c845d0bb514fe1d88592886b098406c439f886a0e7a0c4c06f1c1a164c0c488408a7b18fc4bb4539876e1caa29bc5ef21c914860ab851b1da2057a28dc3b90cf21c9228cc6771b95145e000926884e713cc1db929d010a0f6c0da82728a2b19ac6dd44b18a2e12c2289c8871f521e2a1fbc66b07ee0e7487183da8007000c0a4450f8c4603c2283d48b237200341d983d107b513be1de8069237213ba0d3c771034d13ce339879109e5140e39280e1076e01ba1fbc3b1093a12a41774273801a0fdc13941098212041c0f440cb82421a7c0f480cb049513ee927856701e113e632f87691e410cf66518c6906790e761ce83b284e3188c2b384c104e113de01380f089e70ef439244f18e6e0ada277c41f07660fb2275c1570109135e027810116e62de41058c9c85bf0b7c07b445588aa024a177c15f07b10b8617082ef09b912fe37c866b10021e1c88f91f5049e4f142658e12897b0eacaba441f87860f1403743eba7ca36d2182c15d07a20fac3f983d8821b16642c880c70fde107c353884101a207bc086422f8dfa19ac3c48245060a45143e9822f0d4112d61839212895319c46fc449d8cde12b4350449787e61024420810089270ec4a1a449182be021217ec2fd0b39123e2c4815e891b0f6ca258084890f19dc33a80de88d3034408281ef23c5088644382ca831703441c1818b072e0884092445f8126114e2a58e32852746ac65e8ade802319dc33a8323075653ec9048010817f1cbc3ff8449064619cc3c7872708be093c2298c0b052602fc5ee445f8e5e19cc3c78727065e1ffc19193371cee018400688ef0a7e391c9498a250d9a0ad41ba835488bb16bc1a6445b8ab6434c73b44578bde15848fc444995de49e4068439582120e52222c56121ae455a1c6c3df020a0e3409240118cd60042212c7ab0a0e1ec220dc9eb1aea534a20cc3c107db0f3c1de83da87cf0ec41e083da87cb0834158404b903a012a1f1c6dd15090dae3ff836a80eb16dc03a42c18cde0b02034c0691b65004e2df801282cb16fc0b241638b7e058a1f0c5bf1b790f762df84fa810b17a404243db8bc602121ecc5e50109057e0af808482ab055404243d78c0a02121eac609010905460a8808482af055c042415d82ba02121e8c63501090f3e3188084878b180c04243c38bfe02121e0c5fd01090ef627b8084877313e404243b789e202121d9d41d01090ec62b88084875b209c0278bae8743209c027882e8727209c02789c48717209c0278d1c84af008412b40fb887203ea1acc38b06b10dfe410837e870f00841ee42c7888a0b1a150c2a102050e16882845686e720744ea436f90421912107c821041d0dae1958a7485a7200416941c1873207021b0c8010d790d461cd8bb68693465407743439986040219ad577016d0ccea82810481771c1c8c4406580ca02ea198c6db0ac5099607282648073039401c432d90422922186c6770d810bc601089a685ab1b7425f42c380422532160d22909390ac6198832c853b0e14907428b8042291a144c7eb078509fe1958f36849f200412742758d9e25d2139c6731bbd099e156863882db1d440b6425d8ce2166a06dc02f01b5094e33590ae84932f3c080423d9db6176a11acb8d01dd08ce5c880d0845f12149b642298bce0212111c5eb0109088638082471002340c9a08cb909221fc429c420b95f60e6c08042038db21ad20fec823109d) (ReplayFast.packedGroup 6 0xbee5cd89c918f226b44e18ca30dca0aac17d868f0f66162c26d89588a1f0ec452e40318a1e00c2293c04f1cb61474290c04f1865147e2078201214d14760278763034e329c7de45158cce42b411b4511800e4efa1f7c04f07dd13e67198328882317d450240d5809e10442fb80d51f9913b620782010f310b5e027877505ad11fe02784c9151631a42699523000225ac3118c77004e092c520888b0f0211fc92e44cf809e10446368177120d023e0ab8e73011d12ee00393a68947001cae14497800e04142ed8101024206ac51c448d87a62c12243c4f30a3613340728d4307662f72237c3db07720902027c007009d11763e48688886f158473a44358c462caa116c2b70c760e7c3b188ed06d208b410243bb9e8a0eec4b7442f840210149124421967e2b548bc8b42883b19b420dc78f065e094c031c72705ca018a011c023003e00848d289fe882f1b3c65c8cfa87fb0e94831421d814608721f1c04120890e3e6238bb9065a442c449437d82ba0f441ec4379873655521b2c1c513250d5e238897b08d902c617b8a21080e02c21a7c7e90cf20992058c425016102065cd89c3194a328c34f85d3154a2a7c04081da869b03dc13cc5a901dd001e13c8007065303bc07b83098b5203c2179c3911bfd0bbe12d80c085cf15d4006429187a20032058c0b10f610096a7c802514a109e60038e32836f2d9461289fd048e02ca012cec7004902569869307036e0252120c3b305dd079e37e8515132e00ea0dec31307fa15ca0dcc66d0f1e1c9c19787fd042a421437e89f9146a0b942c480e506c1065637e88ac83130c542c24185904a0514a2e417b885e414a040c407010102e6224838303de0e5c0989218812f0edc042808f8a420574849406b847e0ebc16287e903e1006638082412289001e00c819514520064035857d000e04842ed810301a203c404b87ef0fe60ec407a88210c46023c2f0831307ea10cc763905d13c627840928915125208fc0be83cb028e0a0c0f881f3041a02dc8da8ded068a223c1cc88c5211d023e07a83b10fe61fac3f780f100d6034408180f70032184405c89e313d235cc44e815b0126023c09283970dea0bfc0bd80bd01821da4260827107c61ae407c872f044e191c1c0417b81ea1fcc3f589ed049a06e424b92ff08d61a742158a8c82b70ec4078810301ee02dc049815b017a130420d415b876203d405c89e312ce188c3f9855d13da093405983af1c42482422580f90b4e12ec16940b98c46208451d4097800e176c00c8611012e02e42f0843300d603441fa8823062603c430880931f8616440749039091a009c8da89e10cba24a45da8ef0812f18440ad80970125056e07881030bb603dc30880b701263f0c2c880e9037a126405e876919de1304397841b108226640bd92fa800f00640358007030a1fbc3f587f3076203d41a6809303ce06240ad89e3193e090c1d7823f041a0df41bc81f1021e55bc173800c831311740c2415b82b606243118767099e1d3439290851a85079e0498185069a03d400380190c2201ac0478eed0526090c4e08c4703ce2bf43a68fe723720c2428892fa83731a640dc408f81ea1fcc3f587ef075e08fc106837925fe537404781b90d3209e2121c2930d7d079e1d88623104228ec07a4185800e006430880b9812646b47e183650b22039406f80e90d321a743498133260607c415a8840800f006403581e1012602e41d8834d03ce270c4e489c119462fcc623800728de009c2d794c0800f0d3407a83b10fde07843088297030a149c12192fb17a62ce45b680070ece3d9a05cc0930c2201ac7e1859101d202e45da92d91c12108415a841683cf201c2d7933481731844049859120723f0c70d883503ce02e20dec487286906260ad8e0f109a10cc58c4185852e38ec13f842b05e6009c59c8b6d069e2dd2086c44b037900a61ab80271042312c5a740199452184400c802910e2420c5da8753030a0ca200cca29052203c4035829101a2024c0d585db03de041400c85e107ea208c1888103021a19b40c487f3076203d401391610c462784113905d125204941e5820d1959062603586111fce38243a6866d235a0fd4411831103de3f0c0c480c701be0a34393876727564fb2086c0d10bc20fd44118311020604840f080b70b0604342ae83b101ea009c8b08623236a07444f189e5295e13e43308915124226b4083838f21da4442086c6111f86164406390390682123493a8910803303c4082806b03de184400c8fe70e9a025c97d83b1095e009c633810c803318440f380d10622048408d857d016e149c96c8bb507e64bec0bd8821004e188c8da89e313d252bc3308915113a041c00c834102de11b220bd03923761caa148c09300d607bc30882911fce0fcc20b9251083a2bf459c8b7b0de2241c063845d0b25107630880930522105c1a5806b24a23f9c1f9867d03de056c20e83b1069a009c4f189e113d224544908c9f1252227404e85af06d22bac5998b15267e0cfc96091c2883b01ac3088fe724a20fcc0f78fc306ca031c367890724e5105e3a68fe700d607bc04b92fb076203d41a692ff095e16dc106876705260c2457e8ae70c461772148c093023601ac0f7857d03c2201c4e089cb177222741488afd16260c4420b834b164e348c1fa8d21120e05bcab888c70869105e308852725b2))) (q (q (ReplayFast.packedGroup 6 0x268c16582b7194a1024876800112d6188c2b3896f062e06240db8687068e16cc06c41b7809e201c6a989c10eee311c0a4837f09c617320d2c04f0e7a20b4155868a82d7013c36988071382311c4e48bf3138605ac2018d5a82d7013c63484010da6197c626952314821efc84f40a9a162201a040c04f0da6201c4e08bb913922fcc4e1865f09aa381c08c8311127e25ba01bd2730102008c96984f91d1a270c6518c69194a00dc07f8ae4806f001c27c802325a602049398e8d138600dc02b84a115be27044b18c4713922fcc9d2804f0cbe31346518ce902d60ec41e081ff204d015e02b8b6e806f008c74689c318d24b4c6518ce9139622744e08c4713922fcc27c8037009e197c62682d70f3e02a40278c6909a62b5c70b90ff14821a7c1e4823a806f2b7401b90fe82d7013c32f856712de0c5c23f4123809e201c4e08c47041e092c2068d5a8103001c027802316e6197c5c08e6f15c62bec51592d309f23a341a189c3139227044e58ca3194a31e45f98c47113a3f3c16b8c4d02462de475e9241189632ec6418d5308ee069449880808247013c0038b7315c639bc7e7850b0cbe313416b8afb0afa1e7c0918e1716a9048e32c899f0e82101417c8993222a05ac091826a80470924011802f16ce06dc0e38806836f013c0038b6b27161e3c339802f08921aac4e189c118d200045dc882d163a1cbc8fb915d210a01844fc81b70856089c5848ccf06d109260278449049231ac2a24247848e48641d7836a84930924011825f03c200bc011425f809e112400a8807138631a46528001005e2c843c78409175a2d44876872f0ace45744b78e77062253aa124c007004600bc5bc4225800e2d520d1d08513f9008e2a2802324e6015c9e44175809e1cdc2f88d9080b3013c31189c3138231a46238c77208e20b43cb84f106fd015e0278c6a8047015c9e48059000e013c5bc9273081213e401183b10782078440389c318d200044168b21027f1cbc1be812789e6344a02cc1270046016438084f907620f0409f837d0f0e19cc1128e7309d60ef40389085001a338c1df414b809e02740498311023610245d68dd32272275c4e880a51242042e623804f087233dc4268c950346167c085413f8e0213e414f93090efa0d2c09f861f07a20f3c30584e9001904fe1e0827c80b3001c9398023024e096c02c84f907620f041be8787166e1bac40389c1188e2ee4003804f0d562d5409f8e17162213441ac889280b3001c0278a2b164a50fc18983f5059236fc7638c9502962e24290846d059e2914485830100aa01648988fc708cd04fe3808801223e340c28c8675210a1242093c007009e008c93986ab09f204fc50d8b6b16ce2b6c0938bad13ae276c48a8c9f113a201c0ba823d0a1e2c2211ec43909b105d658e94431712097c68f4127800e2dac3978adb078208942e78127163904fe003927309f205d467d8b79027e2b7a0bac02302e9021e003808682eb49cc0ba823d0b9e201c4e18c691d3508f602784f907820ec42be872f0e7a1cec339877d044a146c14f823d24a2173c636878d099e007c2fc423d90020e9a0bac00709f20f04939824915c639bc11e834305fa1f8c0ba423d800e49cc04384f907821cbc112c77d09e6146c8ae85b7052209020fdc3b90e59008e9e4802300af036c5bd40238046201c0f08023100e1bac2a2805724e62cac50580930ace188c20481fb24ae182c58a842b087202741d78e2083f719fc98487cb0139008e2a2805724e6270c64f80010046288c59082a90856390c71083af2099008e01186eb14164c240d84023994a328c0119309036216bc24641b187a62c0202bc057279105ae02a81fb05f2358c1a38473062e071446380d880af49cc27c8057047a05aa0bac49925ea06c20b5c00717022b9409fd08d138602a66348ca3194a03fa02bd27300ae02a42e7804f100e51644e140a9800e015c93984f90afa28ac1248ae31cde0d0c40382fd0fc21f8c4e181b1194632944b58aab02ea02a42ec82cb128a538471140a9809e001c28484ff0a7d015e93980570b9e013c39d873d100e270c4e089cb193e328c6348ca512d60004623889d18ee008c31d82b70496243c46f88d108120aa4196843b0ec6189c6a9852f01520b340e2909d029217342b38ad68153013c0ff8d69067e09643f285cc80af001c93984f90afa28ac5bc824915c639bc4038087138627244e583c7194632944b58c79113a015c054800723a204fc2684057809e015c285850d0a021a348d287e10cc6198489a85cb11aa029c3c5413f800e200457182490e5e0a6c8e890f5044a10ac113802b0ce61df44fe91a3027d02a6003804f100e2704623832d139622744e1896b194a328c515851d0a9a101c8768d69067e1a34054816b02de1f9418a828108da172423c843b0c4e09ea2a6c007145622ca28ec007145614f428e4545800e416229fce4f0b8d14f60bb8179068d147629e85fa854f013c1c987311736270c634882d02f2270462391f1139226b43728e6b0be20a9c15b832d0a390a9e02783930be22e6c4e08c4723e22ee44e489ad138625ac39886e505560a9c6a287ab0fc21f8c33084470a3a1c644a887c911e613944a1836906da212478444db81be166217dc04f07261cc45cd89c318d220b40bc89c1188e1b9473585f105f6092c72d832d0d3d) (ReplayFast.packedGroup 6 0x1ee01185db0242040405b80d103521e7c1e480f1017a197c2f084f90afa0b9c31185670146097c0db812503fe0a942d08a190e7608742f9807b05960dbc46489e313d224546b98357113a35a4aa2831701b207043b1425f8bc2176c08085ed25560e840f1874b051e275c4e887670ee61dd43948357188e24f4270831708ce097a0dbc09309f2008c0908101016e03440d4879f0792178417380bd0cbe03dc026872f1ce60dfc27681670776275a026c3af065613e4026844b021e072c63181350aca06d403a87c30ca5013684981b70b6e00340268725057a40e478d404d8cf2013215ec0e10c91028e01180f109f2048408080b701a2176c0d4879f0792178417385670c4602f4137812503fe0a9450c873b043a17b4051421d874216244eb89d1062a0c5c48a916d127a15dc1a340a3804602dc068810109f204842ed81a90f3e0f242f0826f024a0a94397809309f20874051834f212616dc15e80f5237909be07882e70bb6188c08081a904de17b4955860f03c60c1c3a5828f0ece1f5439487270aae150633c83dc84df024c1a781b7001a09bc2ab90c91ce50d3e195844b021e072c09a8655036a1592137d093001a16dc2ab865b0faa19443e781cd04de15041a78ebe85cf0ec41e0837d011e0fb417343c986260004219893513c207f48af82c9137e148452282cf03fe08041e4419f833e0a7a29bc0b7017a1b5407b43bb930e34cc3458689059607e424d888703120d5a027c04f07750e3e027838e89af013c29b4007800e135a289c04f0a250cf6027833c89f7013c27d45c3809e31da222c04f0889115e02784568417001c1054009809e0022163c04f058d170602787968b7f001cb0142eb809e0baa18fc04f063d16ee0278d908b67013c62545a9809e442a2d2c04f24a5168e0278c4c8673013c19c45a1809e28b22cec0072565166e0278e268b1f001c75e4589809e33222c2c04f1c2d160e0278e5a8af7001cac44577809e28f22b9c04f26750a9602782a48ae3001c30644d1800e13422b6c04f1e89079600381e483c7001c0f14531809e14c22b5c04f18d91596003923c8ac7001c8ce455d800e4e922adc04f27d9156602791288a9b001c6a6453f809e3f3228ec0071cc1146600392b08a1f013c7d64117800e045a284c04f1475140e0278e2c89ff013caac41ad809e06b2278c04f27d513a600392b489ab001cabd44d3809e1f02245c0070915017e027805e8993013c65a44b7809e480a0c3c007030d05f6027817c82c3001c0b044a7809e354a248c04f1f951236003943e88ff001c9d14479809e224a23bc04f2269119e027888a888f001c6e04429809e28fa211c04f2409101e0278d9e880b013c8df4403809e43121fac04f22710f3602784468797013c82343bf809e446a1dec04f12910e9e0278fb48727013c834437f809e2eb21b5c04f1ba10da60278c9486c7013c2d24359800e29ca1abc04f11850d4602788c08687013c4b74301809e3b0a16cc04f19ed0b5e0278ca6859b013c42542c9809e2132095c00702550aae02785c8853f013c2e34287809e172a140c04f0b9909ee02783cc84bf013c4274101800e0402124c007168d08de0038b788443001c5b941cf800e2e020e3c04f079505e60038422825f001c21440ff800e1d92058c00716d502a6027882a812f013c4164081800e2b8a03ec007164901ee39e84a680ab065c115404d81be0a1a01bc04f18d20e2c74d850d1382272c623889d1f0e385c71387630d3e25c446e873f00aa264c2d981c480474f24027802309f215f401b801508920134369807b100e270c6518c69194a33a403e8c77012e134c0258bad11ea1cec165808101522d42040c6d301fd01f6011803708920134369807b100e270c65189c918f201f4027800704b61b4c40389c3194632945bc835119d2272c44e89c917e626b432f801516aa159c88c896f09922c94187831116221ffc22680871cee01cc71f875d096e080c62b8191098e02c40404087889a1ffc9e18dc280fb001c5bc844909f22b8c73780872b0234fc113823109322c443ff845b089a0cac90c807d070204bc08785990eba1904435407b805e00da02bc04f13a50136003804f16e600bc0264037800e008c27c857d0a8a00dc04f9263100e270c6518ce900ae025c03d8b7a812f013c32f8807138631a42698ca30e620e4c19c8c91105a53f40fc817904421aea03dc007274a16bcab5404d98d62dba01bc04f0a8a00dc01184f90afa025c369865f100e270c6518c69194a33a40d2807b15fa00045d6838b164e1cec2f681c70762023c2fc837d07b22ba484983cf1626013400641c7809e1b4c40389c318d22eb439d865f1946069412d8c7700960b2c47a80a916ad06de849804c8153013c369880713922fcc4e1865f0ace13244b783110312131470382d9046d01ee3cf825b009e1b4c40389c1188e27245f982d71386548c32f8ca318d206944e5889d00f60d8c21e805f039e0d5a03dc04f0da6197c62682d707de01ec206890f0b4631b204bc54500462dd404b89c30151025e027802315ea287c27c857d18d200042698e9b21fe2c7c397873b0bda06dc1d885f906fa023c04b816702ee424c1ec850300de1d5c1e787f121763cc458541b780462bd450f879f09f215f45a7804f18d2134c74d873b18ee18fc46588d70096)) (q (ReplayFast.packedGroup 6 0x1b6c2608ce101d241ec2e08554831b0c4c1ff853e815f2cac58c86f1015d062e14d820125560d1417a868e8287011c82f41398cd6124a09bce6b02ea0e2209ac231138627040d0834317721dac1ca836c8043007c0108cd5140501e62b380790c4a050c2728280825f0f2c2ac84b7056d04664e18001288d04565378b9f15b900361be83ed001903a6316844303f9037e023898481771ffc44d40a3881e28341568096813b0884026c5b3046d011e023804d013a1df40c5404d805e024c04e80f101a2011c1cb8125009a0d3438387450cda12740e086a301ea037c10b92e4809b027405e80f1008e07bc0688397024a13e407b84c1016e1b5432f81010352176c1af80a30bc209bc17385670c46097c1b5804d0e5e3a6c19e860b13ae263c21d843d077a2a9465f40a38cbe10cc1898001005a46d44c7861f0c5a18ac1e083e7023240e41dc81d109b50276939839b008f00bc023408b8ffa3584230886280d30274a238001123e0bca023c06927ce022c03480470146040406880ef01e206ac7ea40a380d238ca04cc66b19722e741d78e111c4102362468027044901a605180690272028c03487590df219ac4cb80bb0c2607fc049408b814601a4984813880ef19ac40089ed17fe1fd404c8f3e80d3011c0518077011a040406885db017a06a4336874501e2188c2b3806901de17bc79c88470ece2744392893d09c20a7a034c121020203442ed80f10ace03ec08286230e8a0454049844b01160cac33681010352072c087813501d215940da807509861d9c03781e300d217b48d683dc822b19b43a29107022a424c00692ab0b6e1c9407a84f508a9038e43a82cc811b011c051854524e638cca63809b0126046c046812f036d0236204811b025e201c36f8b2b0c46023407181ff075e04da046c60f0c26023209bc7eb01ea0704162872f0856182a097c409138627044e58c69194a311c44e85c307160dfc303832d0b36083c2f888dd06ca092a08ac66d21260382071ca0b160210e420481b1193e04dc0c088070bda1ab44d9408d8cda02ea03bc04700ee040406885db0bc200044f0843309ed022618480ee80ef011c93994c70a8a511c000809b138627844038ec70dbe10d2023c0a301c61be4335818d008e0f440ae808906fa088c1e08248808f01dc37c87870112011c1e083c5083e0824666808d04ca0032044c6f90fd60ecc1d88c15045d011e02387870df219ac044800d049e045409c82452bf5022637c866b0aae0f3c10883d90eb2055c15c806e80ef1be43358077025e02241e8815d045e0df41118249878a0faa117c39d045d04be03b86f90f0e0824046800d049204bc1e2841f199a099618187d10c961f4a124c7eb0a460eca097c7870cd61be4006824f04120844097815709d601c484287ed228a338c17283f0825f1be43358ccd09ba0b84171830305ba1fb409783e8811b1be4335808d0aae0f3c11782110572107a117c66b0fd60ecc144824d1cbd084633583d907b6055c1f542098f0e1be41ce8209001a09141178e87199a42141e284ea84131be42ab83cf041212d420f42098df20fdc1ec81571999063607180a301261be410880778eb20ec41e080770b263dac6ec80e90411038e05180e3031a0924080812101a2176c05e80ef01e2157c07d8105065619b43a2808f09de441c0e1800d21761c3c20f83b306f904362ba800d07a2072c087810c806f00dc4e1418d81c64f9c071824901a202f407785e1020200044f0893507fe0c4c09080d5115210cc6df852108da0da43ba818c8493038c719421d89760922108c7450cda4cbc80340e38146038c2ed82110202034409083c10762178418984331eb62602071c0a301c62dd40e78afd16721b7c40389c30002084459340e38146038c108c3c107620df4173866d0e8a424c061851b0421038e051867d0f3e038c0db92730a8a270c0008b1f006e2c62071c0e3014507fe03b81c11bb1038e38383c1076219b43a290070382127425780e30175070638384a8836f201c022c045013616bc406413988b228d47b440d987aa01ba051c02f014601ec367802301a202dc08084f903520364984813881b3048408080b70bb61e7c1e485e101b2041209cc1250dde03da051c0230a6e01ee01185db01a202dc08081a900f6040c0c3812b0e620eb427689d713b227444ed8987122a24844d68c47113a149c0518105035611a4130932702de0e12051c4f9004602dc06881010352040c398879903f20eb44e88c4713b622744ec89ad0a4e13b448180a30ce6178409c80f10bda0f049558da10c46159c1b9828f0ece3f5a09cc0230202034408180b70e6213b40d4879903f20eb44e88c4713b622744ec89ad0a4e240c05185e103e615cc09282b1094204c44eb8915130e048409c80c9257e1edc22e849b01ed04e61958801075e09941a7923f001a132c16940a38b0610cc1428df080f7008c08081a90bb6034405b812109f21e7c1e485e100f6028c0828497024a1c0406cc12102021d5c0638181044e19cc3be8c3701c21fac97240a380f6008c0908101016e03442ed81a90f3e0f242f084f90656028c09282a50e5e19cc3be872501c201d481c92ab0b32031c2b28d69085604e2051d30900f7008c2ed80d1016e040409080bd0cbe03c403d810503560c4407d82a90ad224846b9954511f9) (ReplayFast.packedGroup 6 0x2dc22d866d06fe0e2c39785ed235a070403580e5047e083442d885922a607c439284af051a503c6f9806e807b013c05e80470206029401e84f880f31414039403d800e005402780f10ace02f40238103020206a409087ff089200f4226832b00b202dc32f87310ae60eb427f8339024a275c48f898f010e0d5c853851f00e60c5c3b381d2807b001c00a804f01e2159c05e8047020604040d48121089217841898001126a25944c7817b00f2032401e80fd0232275c48a83570682199c289880914aa459208cc04f01e202f40238103020206a40908007089200541e5837f0716170c39b8037056e092ca1287630f02131c33386b280f3013c0808047020602f4003801501e2159c2f084490626027405b866d0352000449a817b135205e4090807913ae274448a8357124e30a43328667030a03ec8fd811502b21cbc3a88f731aa24aac0e6818f024a07040b281b300d504562f885f3049622440f140fb82021dac48681e91206051c7e093fc80f3046c0278101008e040c05e8007002a03c42b384490626027405b8001131e24d40d4812107960dfc1c585c30e6e00dc2f682b7049650940e088df1202253c0e888910f021244495892d122a0d5c4a08c2900f20a2a04ec65f178e026e1a889d0809f026c251809b1d76011c00380150892417c4228f9b08120e6c36c92c102ea15ac4e189c9139617bc2f98c69194a25ac5f9889d1676283c1e5837f056e092c165803711be253ca12818906860cfc027828b257e01e603c82ff0455026e2a2800708920e6c0118059013a026c22481192581027600384490736008c02c8047164200044e1807480b30cac22687ff002a3adc05d80f508fa38ec38787950a3a05fc1ee8cd6800f011c0038101024203440d48103017a176c0c3876900b207bc08281ab062203ec3ab81810a2e0b244d989bf0afe089c2f08c1b0bda07cc07780c90056070202cc007008e040c05e80a5000e03c402c80ef013a176c0238103017a1da408a89d913a226b4623858303ee0b242e084630d3e109480887b080b3001c068809d073203241cb81250bb6011c08180bd0ed2061c080812b01e206c402c89e118d20e2c2f683e5038102760038047020602f404e80ef014a001c07885db008e040c05e8769020206a40688121022a275c4e889151ae6311ca12858303ee170438c8189035a0d0433380cf0f1504560038101017a011c08185db01e603c43b484a10352034409084230ab204bc165811513c624546b99425031206b433388ce822b160c0fb85c10ec5027600385db008e040c05e8769030e04ac07881b100b2278404e80a58db603da02cc047059a383c02c409d8afa03440808c69194a0dfc1c5872f0bda19b404e85c30a7a0ec4277800d03e60df49ce848f0ae90276080804702060344634837f0e6e0e2c65280f30ed206a409085f9056e0b2c2b394d312da278c6b9942503120d0402792bf014a09c42de4007808e001c0f780230cfa02740e78afd16ea2dec5178b130db24b042048311138627244e089cb056615ac50684cf18d226b45f98bb9113a0f2c1bf82bb0e6e00dc16582b71c7a23ac3b18205046207ac856409d822a050c00381ef013a07fc011867d025a287c5a08b0b14120c441e987570b72245449080cf047a348c0858932825b10240f787690db24b0407985b3025a129c2b589c3139210e421d85f50bee31a465289ad17e6280c16582b70fba0dfc47588830d6642b41338f708287001c0f7809d03fe15f408a809b025b10240f786d9258203cc2d9856b138627244e089cb087231a45f98c47113a280c096873706fd045600381ef013a07fc0238a2303fa327c03acf0f100d016630f83c1283e0f9a003c007298d00de799826d02e60ada003c007043a001c1bc800706be011c0a18037100e49ac11a403780b2050c75d89c318d20f2c4e5889d1382311c4e48bf3135a329464f87690db216cc166840907160dfc2cd86070a1a04b4211812f114e220c01b4059808e27fc1198af515ee3e94576880701e616cc21d89c31392270463489ad17e6311c2ac8423112a0b2c16b85a30a6223cc28a40378b4642b41458f70800f011c01b820b044208dc2c780230b66001c246861f0656089431183b107820f6c1ec866d08ca0fb400683b902ae01d48c3824109163b5201bd2730afa0d7c1cd8201081200dc08a89c3139227044e58c69194a2fcc623889d07960e2c1bf86070a1a04b45a791d500b211ea096c4090a42160c3b486d9024604b42fc82ff047500de1cd80230cfa011c5b78b51006e15e2100c39b0046011c78788071386327c6348ca508120e2c30385ed055210ac0358092825b048c2fc84cf0fc60c5410185a3154901ae02383af235a0704072823f041a01ac1bb82c5139e1fac13b812d0b25027602384d1013907fe0238af5107a16cc57b41fd808e390c1544159820203442f083ff062619f405e804702b240744eb89d103e60d5c49386a30cce030412d81df040a051c47381e3920212420e5d2ab038303d46ec40e38e6e154c28140038bde158435580e3059a1cdc39c89e313c218ec31f835712d6115c46b83a7053e50842408191000619a203dc04703c201ea0dbc3c30cda1d3c1db84ef0a0d06d606485b101ed06c62ed8047020602f43b480d1020204ec2f0825b0002145c07b898f13c2)))) (q (q (q (ReplayFast.packedGroup 6 0xc4c00086cf126a05ec0788567004203bc8ab85ef01aa16b44e8818d203a0324493893d019e30440c2812505fe07d423981c511ba1a7c3c0862109c60a7a010c007004201da011c0070ffa008a027c043003e00ac2ed8015008e040c08081a901a2048400385e10626000449a89a902f6013c077856122ae17bc06a89d713a2063480e8915124e034c0c280c91822049417f83fb08e6071446e88df0d3e0e1c15b852f0a6a1cdc1b9404f803e17840218007003e04040d4804702060344000893502f626a401585db0d561e3c0dc87d90e5e049417f84031bce065c296898a809319042cc4043803e011c08180d1020202dc1d689d1124e275c00386ab0ae604c409287310056176c00a812101e2159c1de86730f1e27e420b90850a3e0d6439684fd0a3a0a0c12385e106264ff402483568057011c00f810300b2010c034802b024a1bd407b404380b219f400f80f1108a011c08180d10242040400386ab020a06ac3ab82a9122a248426c9159126a24cc6348c4706fe0e2c1e585c10b06013a015c059108a011c095801f020604040d480d10242001c034812502760bfc01580ef008627844f289e918d226b444e837f0716211c097819708e61cbc2f681a7037e049c3d883d119c9010e00f81010352211402c8069008e04ec01580ef0206049417f80d1116a03c409085850b82160c3b1812f13b227444ed89ad127a22748af8473085601ec31185ef008605a41d3407b8656001c335807b0f2250840ae810d1fe101ee32b85051d9e107c035c3b3001900ae1958007100219ac09c80770fea3adc1b080f500560a5ca3e869b04fe01ac3954069803e001c33586fd19721d9c03485e10132024a034c01f01a20404000959a80b3211403d404f8e6e05dc1c44043808e007c08081a922ae274449e89d7122a17bc2b0810301a219343b188d711c6010c1558849038a0e1c4cd4043803e04040d480d104b2052418b853e803f007c22440238656013a010c78f0fb1007e2a28e3300421024003839b004619ac023804301be007c3fe80590d9e0a4c378899700762c04352831103e616442f6858880b3007c003839b0046201c4e18c69007a0dfa00fc01f298d010e00f839b0046001c010866b008e01e43fe80431386201c121809300d21b3c0ca8037844e07044588a7b14d24aaa00fc39b0046001c010866b00b2007c36786f11602282c1888439137e07cc351872f0295007e00f805908120e6c00388070ad600dc4e185ed076231a409f837e803f01641cd8021003e1bc45808b1502961e8428b407996f628bc59c8b13164e1bc40ec4059908a0084204839b004619f400386ab008e288c7218b0d05520c443ab8181122a24840ed8fe31a460984499811f0215007e0109251108a0d2c204839b100e241c64f801f0551013e226878f00f10086719839b004600840278059298d01ae28e83dc809f037c010839b0046001c02380af0086270c2d782430126304459c40438736008c00384090002015c593803d8e5e06e2010c39b0046001c01088010cd6011c06f80370d9e0a4c45687d9173a151c9e285d50396024a01bc4090736201c2b589c31382272c2f98c69194a311c44e83cb0c0e14842c18136804338cc003839b004619ac02383b100420a4c36787d9173a151c9e28dae8043001c1cd8023027215f42048047100e15ac4e18ca50002015c3038b210e6e1ce45ee85f9061e133a003c021017a011c08180a5000e112401e8021020a0c4405e80470206048408081ef002a03c42b3804f006e275c4ec89151242252c6b98357135a489c14e82bb22b21974332866701ee13042d8804306621c6408488eb10aa2a8c10286af23f5010e07b81f3016e02f408181010e5e1cdc39c86a700d6032c24c88ed05aa1544452804309bd00de0108007089200f40808047020602f40828311002a03c42b3804f016e06a409081ef07960dfc1c585c30e5e1cdc33682cb049623ac07b84c1006e1994333878b020e01ac91289111772258c42886210b4d01ae0f9820505de1a8a01bc3570a1e24dc01b404f8cbe026c1d640218a8a536c02780070892102401e81ef004619f400a86d9258205d42b589c31392272c2f98c69194a26b45f9889d07960dfc01082b7059600dc46f806b0ada0cfc04382ff05e211cc0cb92bf0389021e145825680d71f8c1888189246a1aca027c0471e1e001c2248047007a2c341888a23081207bc011867d002a500c2b584cf138617c4634837f0146295a01ec047009e040c05e80a5000e1124027803d07060e5c09283990192021c2f0831301e202f40238103020206a400a806b01de111442385ef0cca199c4eb89d113b62454493893d030a038c07281471dbe167c1d340e58202011c0818001135247ec333866502421e040ef8fb104961cdc30a85030a9e07a2071c3130eda1dac07d8faf03d1021e3ff844d0656021c1bd8073021e1d72035c04f000e112401e839901920e5c092801501e2159c05e8047020604040d481210bc20c4c000809d135202dc07b80e513ae27441ab8927127a1994333818500d647ec08a80e3112212441558287121218844a984e480d717840238103020206a43b6876b121a07a44818147092205f414d842b255601aa072c04f000e112401e8399019203c408085e1017a00541cb8125008e040c2b38313013a) (ReplayFast.packedGroup 6 0x261412d8069004900ee719802f298e00bc00c807d0b9e201c4e0879f288e36e401d834b00b101f6000802f0f3e007c984870101b6265c1a5805913a2024ca238de5234d016600f86ab188e2ee40138059163101ee622951680ef281c17d8b1c804b078440389c1188e01dc012888d087e009c5094077940e2c741538afe8047007c3558b7b00462c8202cc0591609006600f801903c2201c4e189c118d2311c27885ed1c6600541d8804d00f20c0430f827c80eb2dec5e38b6c80d30254000402380b22c3200cc0191c65006e000851b24521c941db8727003601bc26a828d016a0d6a00dc51b02a2518c0aa4019800200642e7880713822ee4623801f0efa00541d8804d0782008c8d3861f06020d5200cc01f1c6600043be83b1003239cc3a580ed07aa165c6fa9057090a3e7c00d401980021df433987250e4e146c84292290032006c041824522fa3e7a02cc319087e16a41e6847880a7158c19940518e5e491c41487310e4e526c58682830632071a027c3b1009b2a04000404999f616ea021c3b10ce601b41eb82728083000433595b4803f007c2a2403d856e225a00fce3301260004020801f1e1e201c4e08bb9007a0d7490394050b5e15c2020c001008600f600f809f100e270c4e08c69177213c42f6803d066a010410f8731178e007c04f8b1f156e2c542a685b10932509a020c00101d6469ca8d82690b5e481a01ec01f013e201c4e18c6909e200ee2f68093005700040758a7d234e166423f84890965007e017801e80434d24000401f804208840e7848d009a0004010801f0056336c0b040218002007c01d803d00422dd45178b2716f61b640ec8db9162617bc5a4854b280d008601e803b0042287c58f8b6f111a01d2010c03d0076007c33e8041086616cc5118f0f004101065038b210db216cc0ba80f30876048a01ec0010076007c0248b75164e00f40208b490bde36e436786e1009e2b92020c001145e1e7c33e86b115ca1b841fe8db9138627242f885f318d231e48f0854b15962ce40208a5705f20ab413540498076007c028834b00922c7c5858319166200043cf8cdb071e2b744e0906480a300ec00f8049163e3aec00086b115ba01148ad8b4e809f000410c87c501ce4d82024c001003e1e7c01d867d04ea201c4e189c118d2311c844832d0b3619644cf94470042478402880530e7d011e00080438a96024a01ecb1306960c645de8cdb15c900ee0168e32806f336c000402d80020ec41e091a70125008621980208057117c000402594062234586401f803e088403e81cf0162123436985b3100e08dc4e08c471d8e36fc046861f0ece128c011c00107620f041f383b9076e52dc2c9874b151e3dec041401fa98e007c5b28b1d1436510c85880218b66201c6dc89c313960094634889d23c247442868a56803f008450f8b1f28022d3c85888071b72007c4e189c1004a31a4623840123c2009c39d85f88043197c3698807138627244e089cb194631a45f98c47113a33a40d28a8b0b4600840118f7680431b4c40389c1188e197c4e48bf30b462a2c4e18ca318d2069467489cb113a0084011c16b004603a41f780258866017a011c3f908661484012402180021b4c40389c1188e197c4e48bf31516270c6518c69034a33a4a918b190b0a048c1f783b1081a15ac2f691a727a9007e1fc88071b72270c4e089cb00be17d46348c47113a10047638dbf0a422a742354007866e000602380070d56007c08080d10352040c010838303de0e5c09280f1000202e471085db0856070c03484f9016e056c398860b0c461062000c01f0bc2011c003801f01a200840008015072e04940f78399019204040818c11016e1cc427c81e106260eb44eb8915130e06a40c589d1124e03c42b386ab026204841ab83bd0cba19843c789f9210a0d6439684fd050622449fe4001803e0344080800113c200841cb81ef000e03c435581310bb610cc0168dbf09f2009c30f876703460f9a010c01f0652008c33e801f01a2008408283110056176c00a8047020604040d4812101ee03c42b38037024a0bfc37a803b06fe0fd420189d713b2276c48a892106ae26b444e92271ac645640eb8de708e614b42a9816f045900ee003801f0056176c01e8022806f007c01180070056176c01b866b01a2008408283110ffa04040d486fd03ce265c397803b07ea17546b54037804619f400f8021020a001c01585db002a011c08180d102021aac2f08001085a247c49a8f2b006e03bc2f7901d029a0b448454037800e008c00f85e101a204040008935008e040c0108105085a3cac09286fd123e19ac01585db0ffa03c40ca8d2f1bfe00dc0644023803e034401081050622001c01585db0ffa00540238103020206a427c80b70e620eb41fa89d713b6031c48a8921113a489c0fc80230bc203c42b383570ce61e3c2bd86611a6a0124435842b271211ac691852505ee0422011c01f0202008408280d1008e040c05b83ad13ae24549138731062200ac2ed80152666008c34084fb0b8a0d5a011c01f0056176c00a8101008e040c05b873100420414999814701a20eb44eb891513b6227469081bd035205ec4e88927030a10b42178921130e0c441fa8573000e1aac1c288df11e2071411c811d06cd008600f802b0bb600540238103020206a40688121000e010c01185e1009e)) (q (ReplayFast.packedGroup 6 0xc2a00ec00f0e5e0064057804502520232007c72f003202bc0a18051001e01e490c844d0ffe0dec075875d0b6e019c33c94fa801f014442281470286008408d83df1d1a270c4e489c11396328c63c8bf31772227402c800f0e621ce4a4b8b4d16122d9456d85670b5e359c1188135003a098c18d88a311d202c2007cca300b231a45b38adf16de2c345a882a10e7a1cec02583630cbe08c44d186b70a6613143bc800f059e0b6c0b882ca80a3051c0a180210e5e0064057855d2c0a03643118051100e02e425389c10ece311c2db84c900f203320a3c021002a0254040414380420064057811d1a62047c09cc73120e1047e010905e81b300842888d308047201c4e08c47004502fe1578a0f16862c0c56a8b41081a1cdc01ec03d1acd01561ef8021023617bc2f885f31052283c5a18b0315aa08d4a01873905fe272c31f889d11c60152046c08d023e04e405f80d881db008404f85ef0be217cc5078b4316062cfc1a4819b16820e444e189c9138235146518c69135a2fcc5dc81a50da20adc076839f05d9012601083df0091037622580ea817f1a9c9f284ab23720372010c02f0041000625e8000802300440004007800e02fa0a0cbf1000104fe16080008277471c000406580ca000209cc14f000104de1a9800082630ba4000412f86760002096c54b000104a61ae8000824738e4000411faaea000208ec129000104660b68000822f14ac000410f94fa0002086cf5f0001042e54180008107020c000410984ba000206ec0dd0001041e914800081fb554400040fb8e660002079c253000103b600382c281d743e400040e998c20002073cecb00010396ae9800081c713a400040dfa9da000206dc857000103668f4800081af469c00040d5a63a0002069c14100010346a088000819f464c00040cd94960002065cd0b0001031e6cc8000818703b400040b981d6000205ac323000102c60038206815f0c9400040ab88260002053c4150001029610d80008137084c000408d8432000203cc3ab000101161da800080431514a63800100320c94046802100f2026c02240798032023403c809b9c660246000866b0df256d4075875923260ba203cc00100f20064192808d004219f43cf809b0122030c051c001064a19b412a95d3039102461ef880713822ee462389c917e602445078ad516522c0c5a080cd065a15bc11892db17ce1f8c18e852881370004229808c80f3000400c808d00f219ac37c95b500f501e600c808d0136030c03c80008137000400c81b7097901e603c83b31aad008600083b50432053c0104099838a06640c983a68123001c40389c312d631a44af8c9f023600641e385610bde12e493f9157055e108c52b80ab0a1614042c38477014e035a03dc41f00f502367198001011a0064075809900020c94955841318c2571414793712ad2150c04884951dc502668d3859901ea40e42448df52371025600083c10762469a046c0531c66021600083ab00320c940758cf914fa292c6ae82bf23264aac2a4859880f70004192808f00f201ea029c00100320c94029407b8766021400683b70d9501e6000808f052e52e433d91930e9214e202cc07b14450066049801900f23b640008019011a006403c8ed9000201e402c8018811b0e0c0d74087874a2b7a028c051074a0a6202cc3df19f2016453e407980fa0064043807880fb0004075826900fa04a2043ce3300020c8c09440818aba16ac08b407da452469c97285951a0229e203cc3911e5d01de1d28ad480c7000453e8cf90a9601662ce802a80a704a47194051874a0202021c3cf0521006600c8544803705fc11440199c66000402880190086006a00fc0530001006e000807900ee006c00f80190cd600ec0318f730ea203b402c407980ee025c1f9801b0032007c000854b06461ff4335878f19be4cdc0e48213049a0c9c08992f70b1a56441c04077800e000400f801b003219ac39780bf0835005e0008801009a01d41d98f73002e0934193825d03061c6c32d86550a76439a00dc01b1c6501d600088010646013424383b328420c3400b8bb307a23a9c258405381d60c9c0e0401b8036014400c803b0526201c4e18c6923c2511a01dc03b0001008e1968136803700040288019003e1cbc1298293100e272c44e89c11772311c64f801b0126046c0d783ab069601e401180530ab647c43d1800880b3000404b83f305d1010e4eb8c9f100e0a4c01dc35d0125006e00080510762006400f804d069601e400d8f7301da00ea00dc001003e0ec400c804d00a219ac129804309e60a4c02c8807095a27049148c471d320c0426687670c3e1c9c17291450d3a050400d82b50a320f62034c41d0001018e197878f00c5016600083b11c72206406c859680a30064012801e80770f542c940258df201043be84591ed2401c7cf8a251e02451200cc01f003200ec0f08807138631a449484f10bde009402c80512b3a2f1c59f40518002009400f878f0ffa00ec339805101661b1c0388215231a28dc9e8844717bd014601d81e1003e201c4e18c69125200943c784f10ce601a4a23833500a24782034c00107520e8ca084059800e1e3c278867316ce34f405f8050804b00ec0f08807138631a40128075164d009601d801903c2201c4e18c6909e217bc651898500f62234012807715a1009600f803b0032) (ReplayFast.packedGroup 6 0x11c01240299cd20082012c009000202f405b8187013e197c00a80250126005402a80e3005500960008023004202dc07781dd0bde1012010c0090002040a004c00100120ca2005c001004603bc16c845713c1002600580290cd61be4004878510ee022a004c0010052002c37c804101e2002407b80210bb600940828c8913c6248401980c902524b94048838d051229c42f040258052002c37c804125561d6403780210cd620044f68597095a190c12680390e8a12fa004c00b005200240124029812600bc014809500161df402240298002008c01a80950bb602dc2f083f90866018c08281ed01e2188c8da8c892352495c330866313c21cf44948114801700bc005402780460fe4218814504f5002e00083290002009c005866d0e8a03dc07885b100520322013c00101e20d3400085e10092002c2ed8037024a10cc078802713c6024c490812d03750126000802d0651002e00083290002012400580bd000203c42ed80b70cbe012c09280511c1e278c6b982de80a31d9c0498045815e02e402892ab0c1e02ac07480e1051e036c087804480a302e406b859901ea0a5c82b404b815e047404940498012002a022c7290f761502005c0930002008c01f81250bc202dc2ed811b008a03c403180ef10c2008c01a800101e2157c05e86d70cbe176c20885a10bc2002c0f291a918f61dcc31689d713b2274432c81ad063e2554190880903d2139c24f8482801700040118035017a1b5c32f85db082203c42d08a190bee0adc005862d0c561d8a005c0350046000405e86d70cbe176c2088a190bee092c4a780f10abe3b1c4f189e10b02261c6b981ad1f9e5514190800b09ce22ea022c023000202f409285a108660fe4082838d037601fc48f89210ee624a449b88331c3900fe0008329007b01f4049403580020482011c001020100860618117199a03f200fc78f015e14140304011815e18cc07a809b00921d3c0088f72803b032c1d9824d01c9006606780af018e0fa40ab95248023030c06a400f86e20182004c07b015602bc047811100f50006049854500120004367800f0042006405780110cd6039c01a4011800200840f040098002008400c80af023a0a4a000c019015e0004004801f023e00442d58cf31606500c4e189c918d226b404b83f3003a2cfc09d8ad523a6379c29685af0725007600e8001003e00442d5800916060e442dd85f319e6047c0ba9403138631a404b840b059623cc475824b139226b465184370046474c6f3852d00c9008ea0189c318d2025c20589c1177227244d68ca3072227d41df9111111e250c692401f8012000400e8021003202bc05c811d07be201c2dd89c3139217b46348c7901ae166404b80f509320fcc0a0801f03e6357417e80fb07d22d9ca4b8adb26b606cc2c58013007e4ae2008c009000200745828b3b072217bc2dd4009808a38ca000c00f00321cbc02580010012008c335802900d2003c39894ff002100a605c802900da029406a402982624aac09b402380320084007804b0e62000400480110e5e5814024802880231cbc5a6806916ad0026000804b0e721cbc00e800f00422114008800919e6188c02880f307be110425389c3007a1dc46348423004501460048011004200a62d58d308013000402587310e5e0074007811b169a2c1407983912806270464f8c4700110046000804b0e620074007811b003202bc05c811d07be201c4e08c9f188e19cc00880090c46383c284876701ea195c972400995ae2c142c182ff08720022008cb4d0c46134a000c019001e200406e80110e5e00a4000915d28424c8a014c0450052012e397801d001e008400c80af16a2047c08e8087100e27046238045161a32245bd80498ffa02bc339878f0b6e371a022c019015e04740968084807b1ce439b8c651382311c59d8b49160610e42c185c10b0a017c1c44029804204e4698401d812a38ca007c021003200740078053007a00a408f8045141e01dc59d8ad5168201640ce8055138627245818c69135a06842d7876b0b4901160148053003a003c2f785ab25be16ea014c021007a005402280530882047c61a802907be16ac0288b56805300a45a440458032012c01e8053003a003c0108019028e047c02280550092110407685f10be617bc4e189c905fe108459d8b41167e328c4d687b30ed601962d7895880ab02bc03c844d0ffe0dec075875d08fa01cca7d857500ca05fc0b140458042020401ec053003a003c00c80b9007a04b41ef85bb0bda007c2cc84af019d00f605c8053003a003c0108019015e021402483df0bda3a342cc89c3139212646348c79012e0fcc0a081f305fa2d9c5b29497161237bc56d401d80423c3a007c02102360074022800f07be11044e189c918d231e4632811f0e6e1ce461a80550ba23aec2da842300790156010801d001e0f7c022806700aa15ac22089c918f2046c59d85af017d019e0228021003a003c22083df002a047c61a938f004200a42d58051960a2d3c21c85b2805331945818b3b16823f4c0d0400f808a0074007872f003201e409f800109fa014408f87390052486405d83e100cd00a602c93511db2016408f8021033a39ac4e189c118d2311c63288950051016608f807716762d045a486230ed2129a028c019001e012e0db8000808b00740078021003204b406080a30232))) (q (q (ReplayFast.packedGroup 5 0x1b14030837501bd005e00080050046003c003800d0f1e4cdc05a85e107f21ff401f81250ce604b46e380c90226277c215802900ae24d2009c005001a003c3c787fd0ce60cbc10a87270026421405a89fd06c23e7c9f28122800f0014006800f0e5e001c0344013800a0034034800f8042008c01a80010bc2003401f81250bb6003c08281ed087e0e341fc82ff24220b1c2148937126a24cc141892118d224a462392db155e440470e8369079a03e4113813d015a109c08481e901de03d423a810701060312007c009004600042ed85e1025610cc1fc800f002603bc01788a08027008c00080090bc204ac2ed843307f2003c01f8125001a04b40648029005624ca007c0010046001405a85db001a19cc027804d00ea0ecc3978f730136093430583c503e2187c00b871d003500360028009007e19cc00687fd005a003c9c48013016629ea009c023004200140008009016e003401f8125001e10ac016844d071a0bac1f98451089e1e3c00a867305ca094439380fb0b7e004a007c005001a00b4057878f0ce6003a016c009000a00343c787fd007e19cc05986c700e24552006c0350002008c01080b7007e04942ed800d005a00c4077402d800a00040108023001200b4082800d0bb602dc398803f19f6049433980f10c46369493287670bda15ec04980b90b3100b60008009007e02cc07b802d011200de002880113da04ba006c00101ee00b40788279000200140108023006e10ac05b803f024a013c1d883c1071a003417583f3007100ee20f846e807300143c98005001202bc339915d052a547c0fd872d02be0edc02e80fe806f002400080050042008c01f812505fe33ec05b8019078600dc3b39421080e0fcc1824037800a00641e180af0ce638ac767829500d500b600083290046008400085e10bb602dc0168433178e00be4e8802b988e13da012c6ab000b000407b8089004600240008005004a00ac0a980c10216046406180a7026100ae01d8005801200d400080230042009408280bd016e061c04f87310cbe005401580ef0bde135c20280a9063a0c6c24f84a513ae27644e880051ae626b4050893d12aa1b440f484e5004617bc2b0819f1f0100ae00480230042000401580af017a02dc32f8731013e061c012810501e200f4092838d05fe26341188767005e00dc0f980d3019e183c06b81b4806f008c01087310d1632cc131402f801203d43f587ef002a3b3c2db84510b7e004c086402b801200040118021006a061c00a80b70e62027c0128105017a17840f68bc707f210b4999809d13ae27644e884ff130e35cc4d68927183e1b440e381d50f59009600080f70112) (ReplayFast.packedGroup 3 0x522009c005000200842ed8009035600fc1c6812505fe03c40078105191227a444e846b07e6001c057800d0ce6034c07b80a5013600cc6e3830b019100260008329000a00244008007015e003433980371b8e04cc072400f800a001c057800d003a003c3a78f73019e00640ab951f297203ec64b83b30e3a088a007c005001a001c00e80af024e45740ae81b70086033cab494b9051e0ecc01d40078002008c0128021007e04942f0800f108a005407b86f5000e004c08281ed071a484449b89351272248449489ad004e23fc6a88551107d004e0028013001a003c3c787fd002a19cc05a80d1002e0f8415189f91816)) (q (ReplayFast.packedGroup 2 0x227400f838d05fe10ac9c4847123ba149407b86f511fe35442a9805b056e269446f877b07c60262001c0010046001401a8021000e0f1c006867d007e049433985db05fe03c40078623001204140d5838d191227844f48c6912d622740b891dd002603bc00585ef0ab21d9ca1083a70c7e000c0c888d7063a) (ReplayFast.packedGroup 1 0x4600140008021006a009401f8125001a001c0018845002a004407785ef001201a43978f730152059c4eb89d913a2276c47d89ad127a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471394 : (runProg 6 (evenMask 217) (s2471394,get4 s2471394 0) p2471394).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h58 h59 h64 h100 h107 h112 h117 h122 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471394 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),(R u121 Z3040 121),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z863,Z3908,Z863,Z863⟩,Z1490,(R u112 Z2358 112)⟩,⟨⟨(R u71 Z303 71),(R Z3312 u96 96),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1003,Z3985,Z1003,Z1003⟩,(R u1 Z1659 1),Z2545⟩,⟨⟨Z481,Z3517,Z481,Z481⟩,⟨Z1186,(R Z4065 u100 100),Z1186,Z1186⟩,(R u6 Z1915 6),Z2680⟩,⟨⟨(R u70 Z668 70),Z3773,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1374,Z4167,Z1374,Z1374⟩,(R u44 Z2128 44),(R u117 Z2835 117)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 Z3117 57),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z895,Z3928,Z895,Z895⟩,(R Z1528 u96 96),Z2393⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3351,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1065 6),Z4007,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1705,(R Z2588 u122 122)⟩,⟨⟨(R u44 Z534 44),Z3575,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨(R u57 Z1235 57),Z4086,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1951 70),(R u117 Z2739 117)⟩,⟨⟨(R u7 Z703 7),Z3823,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1391,(R u44 Z2179 44),Z2860⟩⟩,⟨⟨⟨Z161,(R (R Z3209 u122 122) u125 125),Z161,Z161⟩,⟨Z928,Z3947,Z928,Z928⟩,Z1549,(R u112 Z2464 112)⟩,⟨⟨(R u65 Z411 65),Z3408,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1102 70),Z4025,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1754,Z2627⟩,⟨⟨Z590,Z3627,Z590,Z590⟩,⟨(R Z1292 u58 58),Z4117,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z1999 71),(R Z2777 u53 53)⟩,⟨⟨(R u32 Z745 32),Z3858,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1424 u96 96),Z2277,Z2892⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3257,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z972,Z3967,Z972,Z972⟩,(R u32 Z1589 32),(R u57 Z2496 57)⟩,⟨⟨Z453,Z3471,Z453,Z453⟩,⟨(R u71 Z1144 71),Z4045,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1852,Z2656⟩,⟨⟨(R Z627 u69 69),Z3710,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1330,Z4138,Z1330,Z1330⟩,(R u57 Z2070 57),Z2796⟩,⟨⟨(R u65 Z821 65),Z3882,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1465,Z2320,(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3083,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z872,Z3912,Z872,Z872⟩,(R u32 Z1494 32),Z2362⟩,⟨⟨(R u71 Z311 71),Z3320,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u117 Z1034 117),(R Z3991 u100 100),(R u117 Z1034 117),(R u117 Z1034 117)⟩,(R u65 Z1675 65),(R Z2562 u58 58)⟩,⟨⟨Z493,Z3524,Z493,Z493⟩,⟨(R Z1210 u96 96),Z4070,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u6 Z1923 6),Z2688⟩,⟨⟨(R u70 Z676 70),Z3780,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1378,Z2148,Z2839⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3178,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z900,Z3934,Z900,Z900⟩,(R Z1533 u96 96),Z2398⟩,⟨⟨(R u1 Z376 1),Z3373,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1073 6),Z4011,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1724,(R Z2593 u122 122)⟩,⟨⟨Z548,Z3591,Z548,Z548⟩,⟨(R u121 Z1252 121),(R Z4102 u100 100),(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u7 Z1965 7),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R u71 Z714 71),Z3827,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1403,(R u44 Z2225 44),(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3231,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z935,Z3951,Z935,Z935⟩,Z1571,(R u112 Z2471 112)⟩,⟨⟨Z424,Z3415,Z424,Z424⟩,⟨(R u7 Z1113 7),Z4030,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1768,Z2643⟩,⟨⟨(R Z601 u5 5),Z3644,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1296,Z4122,Z1296,Z1296⟩,(R u71 Z2004 71),(R u117 Z2782 117)⟩,⟨⟨(R u112 Z769 112),Z3862,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1449,Z2299,Z2899⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3261 u125 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z976,Z3973,Z976,Z976⟩,(R u32 Z1608 32),(R Z2511 u53 53)⟩,⟨⟨Z460,Z3489,Z460,Z460⟩,⟨(R u71 Z1152 71),Z4049,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1879,Z2660⟩,⟨⟨(R u6 Z635 6),Z3721,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1344 u59 59),Z4150,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u57 Z2078 57),Z2811⟩,⟨⟨(R u65 Z830 65),Z3886,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1476 u125 125),(R Z2327 u125 125),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3099 u108 108) u122 122),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z878,Z3918,Z878,Z878⟩,Z1500,(R u112 Z2367 112)⟩,⟨⟨Z315,Z3325,Z315,Z315⟩,⟨Z1041,(R Z3995 u107 107),Z1041,Z1041⟩,(R u65 Z1682 65),Z2568⟩,⟨⟨Z512,Z3563,Z512,Z512⟩,⟨(R u57 Z1220 57),Z4075,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u70 Z1938 70),(R Z2696 u100 100)⟩,⟨⟨Z686,Z3787,Z686,Z686⟩,(R u32 Z1382 32),(R (R Z2164 u108 108) u122 122),(R u117 Z2844 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3183 u58 58),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z907,Z3938,Z907,Z907⟩,(R u32 Z1537 32),(R u112 Z2410 112)⟩,⟨⟨Z391,Z3380,Z391,Z391⟩,⟨(R u70 Z1086 70),Z4015,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1741 u100 100),Z2610⟩,⟨⟨Z565,Z3613,Z565,Z565⟩,⟨(R u121 Z1260 121),(R Z4107 u100 100),(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u7 Z1976 7),Z2764⟩,⟨⟨(R u71 Z723 71),Z3832,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1410,(R u44 Z2232 44),(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R Z3235 u64 64),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z945,Z3957,Z945,Z945⟩,Z1576,(R u112 (R Z2482 u108 108) 112)⟩,⟨⟨Z433,Z3441,Z433,Z433⟩,⟨(R u7 Z1122 7),Z4034,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R (R Z1797 u100 100) u107 107),Z2648⟩,⟨⟨Z610,Z3663,Z610,Z610⟩,⟨Z1309,(R Z4128 u107 107),Z1309,Z1309⟩,Z2017,(R u117 Z2786 117)⟩,⟨⟨Z792,Z3873,Z792,Z792⟩,Z1453,Z2304,Z2907⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u112 Z3293 112),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z987,Z3977,Z987,Z987⟩,(R (R u32 Z1612 32) u64 64),(R u121 Z2523 121)⟩,⟨⟨Z469,Z3500,Z469,Z469⟩,⟨Z1158,Z4054,Z1158,Z1158⟩,(R u117 Z1886 117),Z2664⟩,⟨⟨(R u6 Z647 6),Z3735,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1348 u59 59),Z4155,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u121 Z2096 121),Z2815⟩,⟨⟨Z840,Z3900,Z840,Z840⟩,(R Z1480 u125 125),Z2337,(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3104 u108 108) u122 122),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z886,Z3922,Z886,Z886⟩,Z1516,Z2372⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3333,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1051 u69 69),Z4001,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1693,Z2579⟩,⟨⟨(R Z526 u107 107),Z3569,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨(R u57 Z1229 57),(R Z4080 u107 107),(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u70 Z1946 70),(R u117 Z2729 117)⟩,⟨⟨(R u7 Z695 7),Z3810,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1387 32),(R (R Z2169 u108 108) u122 122),Z2849⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3200,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z921,Z3943,Z921,Z921⟩,(R u32 Z1541 32),(R u112 Z2418 112)⟩,⟨⟨(R u65 Z403 65),Z3386,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1095 70),(R Z4020 u100 100),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1745 u100 100),(R Z2619 u59 59)⟩,⟨⟨(R Z578 u108 108),Z3617,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨Z1274,(R Z4112 u100 100),Z1274,Z1274⟩,(R u71 Z1991 71),Z2768⟩,⟨⟨(R u71 Z730 71),Z3839,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1417,(R u44 Z2239 44),Z2888⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3246,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z950,Z3961,Z950,Z950⟩,(R Z1582 u96 96),(R u112 (R Z2486 u108 108) 112)⟩,⟨⟨Z443,Z3447,Z443,Z443⟩,⟨(R u7 Z1129 7),Z4039,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u44 Z1810 44),Z2652⟩,⟨⟨Z618,Z3690,Z618,Z618⟩,⟨(R Z1319 u122 122),Z4133,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u112 Z2051 112),Z2791⟩,⟨⟨(R u1 Z804 1),Z3877,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1457,Z2311,Z2911⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3301,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z999,Z3981,Z999,Z999⟩,(R u1 Z1647 1),(R u121 (R u117 Z2531 117) 121)⟩,⟨⟨Z474,Z3509,Z474,Z474⟩,⟨(R u32 Z1174 32),Z4060,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u117 Z1895 117),Z2674⟩,⟨⟨(R u6 Z653 6),Z3749,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1370,Z4163,Z1370,Z1370⟩,(R u121 Z2109 121),(R Z2830 u53 53)⟩,⟨⟨Z854,Z3904,Z854,Z854⟩,(R u32 Z1485 32),(R Z2351 u48 48),(R u121 Z3027 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3050 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z866,Z3909,Z866,Z866⟩,Z1491,(R u112 Z2359 112)⟩,⟨⟨(R u71 Z308 71),Z3317,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1004,Z3986,Z1004,Z1004⟩,Z1661,Z2548⟩,⟨⟨Z484,Z3519,Z484,Z484⟩,⟨Z1193,Z4066,Z1193,Z1193⟩,(R u6 Z1918 6),Z2682⟩,⟨⟨(R u70 Z670 70),Z3775,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1375,(R u44 Z2130 44),(R u117 Z2836 117)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 Z3118 57),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z896,Z3931,Z896,Z896⟩,(R Z1529 u96 96),Z2394⟩,⟨⟨Z368,Z3352,Z368,Z368⟩,⟨(R u6 Z1067 6),Z4008,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1707,(R Z2589 u122 122)⟩,⟨⟨Z538,Z3577,Z538,Z538⟩,⟨(R u121 Z1246 121),Z4087,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1952,(R u117 Z2745 117)⟩,⟨⟨(R u7 Z704 7),Z3824,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1392 32),Z2183,Z2863⟩⟩,⟨⟨⟨Z162,(R Z3210 u122 122),Z162,Z162⟩,⟨Z929,Z3948,Z929,Z929⟩,Z1550,(R u112 Z2465 112)⟩,⟨⟨(R u65 Z412 65),Z3410,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1103 70),Z4026,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1758,Z2630⟩,⟨⟨Z593,Z3633,Z593,Z593⟩,⟨(R Z1293 u58 58),Z4119,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z2000 71),(R Z2778 u53 53)⟩,⟨⟨(R u32 Z751 32),Z3859,(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1426 u96 96),Z2280,Z2893⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3258 u125 125),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z973,Z3968,Z973,Z973⟩,(R u32 Z1592 32),(R u57 Z2497 57)⟩,⟨⟨Z454,Z3472,Z454,Z454⟩,⟨(R u71 Z1146 71),Z4046,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1863,Z2657⟩,⟨⟨(R Z628 u69 69),Z3716,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1333,Z4139,Z1333,Z1333⟩,(R u57 Z2072 57),Z2797⟩,⟨⟨(R u65 Z824 65),Z3883,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1466,(R Z2323 u125 125),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3085,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z873,(R Z3915 u100 100),Z873,Z873⟩,(R u32 Z1496 32),Z2363⟩,⟨⟨(R u71 Z312 71),Z3321,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1035,(R Z3992 u100 100),Z1035,Z1035⟩,(R u65 Z1676 65),(R Z2563 u58 58)⟩,⟨⟨Z496,Z3545,Z496,Z496⟩,⟨(R Z1213 u96 96),Z4071,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u6 Z1924 6),Z2691⟩,⟨⟨(R u70 Z677 70),Z3783,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1379,Z2150,Z2840⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3179 u58 58) u64 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z902,Z3935,Z902,Z902⟩,Z1534,Z2399⟩,⟨⟨(R u1 Z377 1),Z3375,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1074 6),Z4012,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1725,Z2594⟩,⟨⟨Z554,Z3593,Z554,Z554⟩,⟨(R u121 Z1255 121),(R (R Z4103 u100 100) u107 107),(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u7 Z1967 7),(R (R u117 Z2751 117) u125 125)⟩,⟨⟨(R u71 Z717 71),Z3828,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1404,(R u44 Z2226 44),(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3232 u59 59) u64 64),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z937,Z3952,Z937,Z937⟩,Z1572,(R u112 Z2475 112)⟩,⟨⟨Z427,Z3417,Z427,Z427⟩,⟨(R u7 Z1116 7),Z4031,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1784,Z2644⟩,⟨⟨(R Z602 u5 5),Z3654,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1301,(R Z4123 u107 107),Z1301,Z1301⟩,Z2005,(R u117 Z2783 117)⟩,⟨⟨(R u112 Z772 112),Z3864,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1450,Z2301,Z2902⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3263 u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z977,Z3974,Z977,Z977⟩,(R (R u32 Z1609 32) u64 64),(R u121 Z2516 121)⟩,⟨⟨Z463,Z3491,Z463,Z463⟩,⟨(R u71 Z1153 71),(R Z4051 u100 100),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u117 Z1881 117),Z2661⟩,⟨⟨(R u6 Z638 6),Z3722,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1345 u59 59),Z4151,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u57 Z2080 57),Z2812⟩,⟨⟨(R u65 Z832 65),Z3896,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1477 u125 125),(R Z2328 u125 125),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3100 u122 122),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z880,(R Z3919 u107 107),Z880,Z880⟩,Z1512,(R u112 Z2368 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3327,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u117 Z1043 117),(R Z3996 u107 107),(R u117 Z1043 117),(R u117 Z1043 117)⟩,(R u65 Z1684 65),Z2570⟩,⟨⟨(R Z522 u107 107),Z3564,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨(R u57 Z1223 57),Z4076,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1940 70),(R Z2697 u100 100)⟩,⟨⟨(R u7 Z688 7),Z3789,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1383,(R (R Z2166 u108 108) u122 122),(R u117 Z2845 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3184 u58 58) u64 64),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z913,Z3940,Z913,Z913⟩,(R u32 Z1538 32),(R u112 Z2411 112)⟩,⟨⟨(R u65 Z396 65),Z3382,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1089 70),Z4016,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1742 u100 100),(R Z2615 u59 59)⟩,⟨⟨(R Z575 u108 108),Z3614,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u121 Z1261 121),(R Z4109 u100 100),(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u7 Z1977 7),Z2765⟩,⟨⟨(R u71 Z726 71),Z3833,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1411,(R u44 Z2233 44),(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u6 Z260 6),(R (R Z3236 u59 59) u64 64),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z947,Z3958,Z947,Z947⟩,Z1578,(R u112 (R Z2483 u108 108) 112)⟩,⟨⟨Z437,Z3443,Z437,Z437⟩,⟨(R u7 Z1124 7),(R Z4036 u100 100),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1800,Z2649⟩,⟨⟨Z612,Z3668,Z612,Z612⟩,⟨Z1312,(R Z4129 u107 107),Z1312,Z1312⟩,Z2023,(R u117 Z2787 117)⟩,⟨⟨(R u1 Z795 1),Z3874,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1454,Z2306,Z2908⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3295,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z992,Z3978,Z992,Z992⟩,(R (R u32 Z1613 32) u64 64),(R u121 (R u117 Z2525 117) 121)⟩,⟨⟨Z471,Z3501,Z471,Z471⟩,⟨Z1163,Z4056,Z1163,Z1163⟩,Z1889,Z2665⟩,⟨⟨(R u6 Z648 6),Z3737,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1349,Z4156,Z1349,Z1349⟩,(R u121 Z2098 121),Z2823⟩,⟨⟨Z845,Z3901,Z845,Z845⟩,Z1481,Z2339,(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u57 Z3106 57),Z35,Z35⟩,⟨Z889,Z3925,Z889,Z889⟩,Z1517,Z2374⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3335,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1057,Z4002,Z1057,Z1057⟩,Z1696,Z2580⟩,⟨⟨Z527,Z3570,Z527,Z527⟩,⟨(R u57 Z1231 57),Z4081,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u70 Z1947 70),(R u117 Z2730 117)⟩,⟨⟨(R u7 Z697 7),Z3811,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1388 32),(R u44 Z2174 44),Z2850⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3205 u122 122) u125 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z924,Z3944,Z924,Z924⟩,(R u32 Z1543 32),Z2422⟩,⟨⟨(R u65 Z405 65),Z3388,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1097 70),Z4021,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1746,(R Z2620 u59 59)⟩,⟨⟨(R Z579 u108 108),Z3619,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1277,(R Z4113 u107 107),Z1277,Z1277⟩,(R u71 Z1993 71),Z2770⟩,⟨⟨(R u71 Z732 71),Z3840,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1421,(R u44 Z2243 44),Z2889⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3247,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z951,Z3962,Z951,Z951⟩,(R Z1583 u96 96),(R u112 (R Z2487 u108 108) 112)⟩,⟨⟨Z448,Z3462,Z448,Z448⟩,⟨(R u7 Z1130 7),Z4041,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1812,Z2653⟩,⟨⟨Z619,Z3696,Z619,Z619⟩,⟨(R Z1320 u122 122),Z4134,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R Z2060 u100 100),Z2792⟩,⟨⟨(R u1 Z806 1),Z3879,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1459,Z2313,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u112 Z3302 112),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1000,Z3982,Z1000,Z1000⟩,(R u1 Z1649 1),(R u121 (R u117 Z2532 117) 121)⟩,⟨⟨Z477,Z3510,Z477,Z477⟩,⟨Z1176,Z4061,Z1176,Z1176⟩,(R Z1900 u69 69),Z2675⟩,⟨⟨(R u70 Z661 70),Z3756,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1371,Z4164,Z1371,Z1371⟩,(R Z2112 u107 107),(R Z2832 u53 53)⟩,⟨⟨Z856,Z3905,Z856,Z856⟩,Z1486,(R Z2355 u48 48),(R u121 Z3029 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3052,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z868,Z3910,Z868,Z868⟩,(R u32 Z1492 32),Z2360⟩,⟨⟨(R u71 Z309 71),Z3318,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3987,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u65 Z1670 65),Z2551⟩,⟨⟨Z486,Z3521,Z486,Z486⟩,⟨Z1196,(R Z4067 u107 107),Z1196,Z1196⟩,(R u6 Z1920 6),Z2684⟩,⟨⟨(R u70 Z673 70),Z3776,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1376 32),Z2135,Z2837⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z3124 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z897,Z3932,Z897,Z897⟩,(R Z1530 u96 96),Z2395⟩,⟨⟨(R u1 Z370 1),Z3357,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1069 6),Z4009,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1710,(R Z2591 u122 122)⟩,⟨⟨(R u44 Z540 44),Z3579,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R u121 Z1249 121),Z4088,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1958,(R (R u117 Z2747 117) u125 125)⟩,⟨⟨(R u7 Z706 7),Z3825,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1393 32),Z2185,Z2866⟩⟩,⟨⟨⟨Z163,Z3211,Z163,Z163⟩,⟨Z931,Z3949,Z931,Z931⟩,Z1552,(R u112 Z2469 112)⟩,⟨⟨Z417,Z3412,Z417,Z417⟩,⟨Z1105,Z4028,Z1105,Z1105⟩,Z1760,Z2641⟩,⟨⟨Z596,Z3635,Z596,Z596⟩,⟨(R Z1294 u58 58),Z4120,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z2002 71),(R u117 Z2780 117)⟩,⟨⟨(R Z761 u48 48),Z3860,(R Z761 u48 48),(R Z761 u48 48)⟩,(R Z1427 u96 96),Z2283,Z2896⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z3259 u125 125),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z974,Z3971,Z974,Z974⟩,(R u32 Z1598 32),(R u57 Z2502 57)⟩,⟨⟨Z457,Z3473,Z457,Z457⟩,⟨(R u71 Z1148 71),Z4047,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R (R Z1875 u5 5) u53 53),Z2658⟩,⟨⟨(R Z632 u69 69),Z3718,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1339,Z4147,Z1339,Z1339⟩,(R u57 Z2074 57),Z2805⟩,⟨⟨(R u65 Z826 65),Z3884,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1468,(R Z2325 u125 125),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3087,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z875,(R Z3916 u100 100),Z875,Z875⟩,(R u32 Z1497 32),Z2365⟩,⟨⟨(R u71 Z313 71),Z3323,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u117 Z1037 117),Z3993,(R u117 Z1037 117),(R u117 Z1037 117)⟩,(R u65 Z1679 65),(R Z2565 u58 58)⟩,⟨⟨Z503,Z3546,Z503,Z503⟩,⟨(R Z1214 u96 96),Z4073,(R Z1214 u96 96),(R Z1214 u96 96)⟩,(R u6 Z1925 6),(R Z2694 u100 100)⟩,⟨⟨(R u70 Z679 70),Z3784,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1380 32),Z2152,Z2841⟩⟩,⟨⟨⟨Z88,(R (R Z3180 u58 58) u64 64),Z88,Z88⟩,⟨Z903,Z3936,Z903,Z903⟩,(R u32 Z1535 32),Z2401⟩,⟨⟨(R u1 Z379 1),Z3376,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1076 6),Z4013,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1727,Z2601⟩,⟨⟨Z555,Z3595,Z555,Z555⟩,⟨(R u121 Z1257 121),(R Z4104 u100 100),(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u7 Z1968 7),(R (R u117 Z2752 117) u125 125)⟩,⟨⟨(R u71 Z720 71),Z3829,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1405,(R u44 Z2227 44),Z2882⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3233 u59 59) u64 64),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z939,(R Z3955 u100 100),Z939,Z939⟩,Z1573,(R u112 Z2476 112)⟩,⟨⟨Z428,Z3425,Z428,Z428⟩,⟨(R u7 Z1118 7),Z4032,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R (R Z1794 u100 100) u107 107),Z2646⟩,⟨⟨Z607,Z3656,Z607,Z607⟩,⟨Z1306,(R Z4125 u107 107),Z1306,Z1306⟩,Z2011,(R u117 Z2784 117)⟩,⟨⟨(R u112 Z778 112),Z3866,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1451,Z2302,Z2903⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3291,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z981,Z3975,Z981,Z981⟩,(R (R u32 Z1610 32) u64 64),(R u121 (R u117 Z2519 117) 121)⟩,⟨⟨Z466,Z3495,Z466,Z466⟩,⟨(R u71 Z1155 71),Z4052,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1883,Z2662⟩,⟨⟨(R u6 Z642 6),Z3726,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1346 u59 59),Z4152,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u57 Z2081 57),Z2813⟩,⟨⟨(R u65 Z834 65),Z3897,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1478 u125 125),Z2329,(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3101 u108 108) u122 122),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z882,(R Z3920 u107 107),Z882,Z882⟩,Z1513,(R u112 Z2369 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3328,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u117 Z1045 117),Z3997,(R u117 Z1045 117),(R u117 Z1045 117)⟩,(R u65 Z1685 65),Z2571⟩,⟨⟨(R Z524 u107 107),Z3566,(R Z524 u107 107),(R Z524 u107 107)⟩,⟨(R u57 Z1225 57),(R Z4078 u100 100),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1941 70),(R Z2698 u100 100)⟩,⟨⟨(R u7 Z691 7),Z3791,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1384,(R (R Z2167 u108 108) u122 122),(R u117 Z2846 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3198,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z916,Z3941,Z916,Z916⟩,(R u32 Z1539 32),(R u112 Z2412 112)⟩,⟨⟨(R u65 Z399 65),Z3384,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1091 70),Z4017,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1743 u100 100),(R Z2616 u59 59)⟩,⟨⟨(R Z576 u108 108),Z3615,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨Z1263,(R Z4110 u100 100),Z1263,Z1263⟩,(R u7 Z1978 7),Z2766⟩,⟨⟨(R u71 Z727 71),Z3835,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1415,(R u44 Z2237 44),Z2886⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3237 u59 59),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z948,(R Z3959 u107 107),Z948,Z948⟩,Z1579,(R u112 (R Z2484 u108 108) 112)⟩,⟨⟨Z440,Z3445,Z440,Z440⟩,⟨(R u7 Z1126 7),Z4037,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1803,Z2650⟩,⟨⟨Z613,Z3670,Z613,Z613⟩,⟨(R Z1317 u122 122),(R Z4130 u107 107),(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R Z2033 u48 48),(R u117 Z2788 117)⟩,⟨⟨(R u1 Z798 1),Z3875,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1455,Z2307,Z2909⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u112 Z3296 112),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z993,Z3979,Z993,Z993⟩,Z1640,(R u121 Z2528 121)⟩,⟨⟨Z472,Z3505,Z472,Z472⟩,⟨(R u32 Z1168 32),Z4057,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u117 Z1890 117),Z2666⟩,⟨⟨(R u6 Z650 6),Z3739,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1353,Z4157,Z1353,Z1353⟩,(R u121 Z2100 121),Z2824⟩,⟨⟨Z847,Z3902,Z847,Z847⟩,(R u32 Z1482 32),Z2346,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z3111 57),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z892,Z3926,Z892,Z892⟩,Z1525,Z2380⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3339,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1060 6),Z4003,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1699,Z2583⟩,⟨⟨Z528,Z3572,Z528,Z528⟩,⟨(R u57 Z1232 57),Z4083,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u70 Z1949 70),(R u117 Z2736 117)⟩,⟨⟨(R u7 Z700 7),Z3816,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1389,(R u44 Z2175 44),Z2857⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3206 u122 122) u125 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z925,Z3945,Z925,Z925⟩,(R u32 Z1544 32),Z2424⟩,⟨⟨(R u65 Z408 65),Z3390,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1099 70),(R Z4022 u107 107),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1749,Z2624⟩,⟨⟨Z580,Z3620,Z580,Z580⟩,⟨Z1280,Z4114,Z1280,Z1280⟩,(R u71 Z1994 71),Z2771⟩,⟨⟨Z735,Z3841,Z735,Z735⟩,(R Z1422 u96 96),(R (R u44 Z2249 44) u48 48),Z2890⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3255,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z952,Z3965,Z952,Z952⟩,(R Z1584 u96 96),Z2488⟩,⟨⟨Z450,Z3469,Z450,Z450⟩,⟨(R u71 Z1139 71),Z4042,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u44 Z1814 44),Z2654⟩,⟨⟨Z622,Z3707,Z622,Z622⟩,⟨(R Z1321 u122 122),Z4136,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2064,Z2793⟩,⟨⟨(R u1 Z809 1),Z3880,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1460,Z2315,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u112 Z3304 112),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1001,Z3983,Z1001,Z1001⟩,(R u1 Z1650 1),Z2541⟩,⟨⟨Z478,Z3512,Z478,Z478⟩,⟨(R u32 Z1178 32),Z4062,(R u32 Z1178 32),(R u32 Z1178 32)⟩,Z1905,Z2677⟩,⟨⟨(R u70 Z664 70),Z3757,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1372,Z4165,Z1372,Z1372⟩,Z2117,(R u117 Z2833 117)⟩,⟨⟨Z858,Z3906,Z858,Z858⟩,Z1487,(R u112 Z2356 112),(R u121 Z3036 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z870,Z3911,Z870,Z870⟩,(R u32 Z1493 32),Z2361⟩,⟨⟨(R u71 Z310 71),Z3319,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1032,Z3988,Z1032,Z1032⟩,(R u65 Z1673 65),Z2554⟩,⟨⟨Z490,Z3522,Z490,Z490⟩,⟨Z1202,Z4068,Z1202,Z1202⟩,(R u6 Z1921 6),Z2686⟩,⟨⟨(R u70 Z674 70),Z3778,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1377,(R Z2142 u58 58),Z2838⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3158,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z898,Z3933,Z898,Z898⟩,(R Z1531 u96 96),Z2396⟩,⟨⟨(R u1 Z373 1),Z3372,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1071 6),Z4010,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1715,(R Z2592 u122 122)⟩,⟨⟨(R u44 Z543 44),Z3589,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨(R u121 Z1251 121),Z4089,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u7 Z1962 7),(R (R u117 Z2748 117) u125 125)⟩,⟨⟨Z709,Z3826,Z709,Z709⟩,(R u32 Z1394 32),(R Z2196 u59 59),Z2869⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3225,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z933,Z3950,Z933,Z933⟩,Z1553,(R u112 Z2470 112)⟩,⟨⟨Z421,Z3413,Z421,Z421⟩,⟨Z1110,Z4029,Z1110,Z1110⟩,Z1763,Z2642⟩,⟨⟨Z599,Z3641,Z599,Z599⟩,⟨(R Z1295 u58 58),Z4121,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z2003 71),(R u117 Z2781 117)⟩,⟨⟨Z766,Z3861,Z766,Z766⟩,Z1428,Z2297,Z2897⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z3260 u125 125),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z975,Z3972,Z975,Z975⟩,(R u32 Z1601 32),(R u57 Z2503 57)⟩,⟨⟨Z459,Z3488,Z459,Z459⟩,⟨(R u71 Z1150 71),Z4048,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R (R Z1876 u5 5) u53 53),Z2659⟩,⟨⟨Z633,Z3719,Z633,Z633⟩,⟨Z1343,Z4149,Z1343,Z1343⟩,(R u57 Z2076 57),Z2806⟩,⟨⟨(R u65 Z828 65),Z3885,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1471,(R Z2326 u125 125),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3096,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z876,Z3917,Z876,Z876⟩,Z1499,(R u112 Z2366 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3324,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u117 Z1039 117),Z3994,(R u117 Z1039 117),(R u117 Z1039 117)⟩,(R u65 Z1681 65),(R Z2567 u58 58)⟩,⟨⟨Z506,Z3550,Z506,Z506⟩,⟨Z1216,Z4074,Z1216,Z1216⟩,(R u70 Z1935 70),Z2695⟩,⟨⟨Z682,Z3786,Z682,Z682⟩,(R u32 Z1381 32),Z2161,(R u117 Z2843 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3181 u58 58) u64 64),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z905,Z3937,Z905,Z905⟩,(R u32 Z1536 32),(R Z2404 u48 48)⟩,⟨⟨(R u1 Z386 1),Z3378,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1077 6),Z4014,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1736,Z2607⟩,⟨⟨Z556,Z3596,Z556,Z556⟩,⟨(R u121 Z1258 121),(R Z4106 u100 100),(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u7 Z1974 7),Z2753⟩,⟨⟨(R u71 Z721 71),Z3830,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1409,(R u44 Z2231 44),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3234 u59 59) u64 64),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z942,(R Z3956 u100 100),Z942,Z942⟩,Z1575,(R u112 Z2477 112)⟩,⟨⟨Z431,Z3434,Z431,Z431⟩,⟨(R u7 Z1120 7),Z4033,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R (R Z1796 u100 100) u107 107),Z2647⟩,⟨⟨Z609,Z3661,Z609,Z609⟩,⟨Z1307,(R Z4126 u107 107),Z1307,Z1307⟩,Z2014,(R u117 Z2785 117)⟩,⟨⟨(R Z786 u96 96),Z3868,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1452,Z2303,Z2906⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3292,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z984,Z3976,Z984,Z984⟩,(R (R u32 Z1611 32) u64 64),(R u121 Z2522 121)⟩,⟨⟨Z468,Z3498,Z468,Z468⟩,⟨(R u71 Z1156 71),(R Z4053 u107 107),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u117 Z1884 117),Z2663⟩,⟨⟨(R u6 Z644 6),Z3733,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1347 u59 59),Z4154,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u57 Z2083 57),Z2814⟩,⟨⟨(R u65 Z835 65),Z3898,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1479 u125 125),Z2335,(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3102 u108 108) u122 122),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z884,Z3921,Z884,Z884⟩,Z1514,(R u112 Z2371 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3331,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u117 Z1048 117),Z3998,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1687,Z2573⟩,⟨⟨(R Z525 u107 107),Z3568,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨(R u57 Z1226 57),Z4079,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1944 70),(R Z2699 u100 100)⟩,⟨⟨(R u7 Z694 7),Z3792,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1386 32),(R Z2168 u122 122),(R u117 Z2847 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3199,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z919,Z3942,Z919,Z919⟩,(R u32 Z1540 32),(R u112 Z2416 112)⟩,⟨⟨(R u65 Z402 65),Z3385,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1093 70),Z4018,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1744,(R Z2618 u59 59)⟩,⟨⟨(R Z577 u108 108),Z3616,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨Z1269,(R Z4111 u100 100),Z1269,Z1269⟩,(R u71 Z1988 71),Z2767⟩,⟨⟨(R u71 Z729 71),Z3837,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1416,(R u44 Z2238 44),Z2887⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3245,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z949,(R Z3960 u107 107),Z949,Z949⟩,(R Z1581 u96 96),(R u112 Z2485 112)⟩,⟨⟨Z442,Z3446,Z442,Z442⟩,⟨(R u7 Z1127 7),(R Z4038 u107 107),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u44 Z1804 44),Z2651⟩,⟨⟨Z616,Z3689,Z616,Z616⟩,⟨(R Z1318 u122 122),(R Z4131 u107 107),(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u112 Z2045 112),Z2790⟩,⟨⟨(R u1 Z802 1),Z3876,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1456,Z2309,Z2910⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u112 Z3298 112),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z998,Z3980,Z998,Z998⟩,(R u1 Z1644 1),(R u121 Z2529 121)⟩,⟨⟨Z473,Z3508,Z473,Z473⟩,⟨(R u32 Z1172 32),Z4059,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u117 Z1892 117),Z2667⟩,⟨⟨(R u6 Z651 6),Z3746,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1369,Z4162,Z1369,Z1369⟩,(R u121 Z2107 121),(R Z2829 u53 53)⟩,⟨⟨Z849,Z3903,Z849,Z849⟩,(R u32 Z1483 32),Z2348,(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u57 Z3112 57),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z894,Z3927,Z894,Z894⟩,Z1526,Z2382⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3341,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1063 6),Z4004,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1701,Z2586⟩,⟨⟨(R u44 Z531 44),Z3574,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨(R u57 Z1234 57),Z4084,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1950 70),(R u117 Z2738 117)⟩,⟨⟨(R u7 Z701 7),Z3817,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1390,(R u44 Z2177 44),Z2859⟩⟩,⟨⟨⟨Z141,(R (R Z3207 u122 122) u125 125),Z141,Z141⟩,⟨Z926,Z3946,Z926,Z926⟩,Z1547,(R Z2434 u107 107)⟩,⟨⟨(R u65 Z409 65),Z3405,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1100 70),Z4023,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1752,Z2625⟩,⟨⟨Z586,Z3623,Z586,Z586⟩,⟨(R Z1291 u58 58),Z4116,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u71 Z1997 71),(R Z2776 u53 53)⟩,⟨⟨Z739,Z3854,Z739,Z739⟩,(R Z1423 u96 96),Z2276,Z2891⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3256,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z964,Z3966,Z964,Z964⟩,(R Z1585 u96 96),(R u57 Z2490 57)⟩,⟨⟨Z451,Z3470,Z451,Z451⟩,⟨(R u71 Z1142 71),Z4044,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1822,Z2655⟩,⟨⟨Z625,Z3708,Z625,Z625⟩,⟨Z1322,Z4137,Z1322,Z1322⟩,(R u57 Z2067 57),Z2794⟩,⟨⟨(R u1 Z811 1),Z3881,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1462,Z2317,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u112 Z3307 112),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1002,Z3984,Z1002,Z1002⟩,(R u1 Z1653 1),Z2542⟩,⟨⟨Z480,Z3515,Z480,Z480⟩,⟨(R u32 Z1181 32),Z4063,(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u6 Z1912 6),Z2678⟩,⟨⟨(R u70 Z667 70),Z3763,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1373,Z4166,Z1373,Z1373⟩,Z2124,(R u117 Z2834 117)⟩,⟨⟨Z860,Z3907,Z860,Z860⟩,Z1488,(R u112 Z2357 112),(R u121 Z3038 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471394 ok2471394)
