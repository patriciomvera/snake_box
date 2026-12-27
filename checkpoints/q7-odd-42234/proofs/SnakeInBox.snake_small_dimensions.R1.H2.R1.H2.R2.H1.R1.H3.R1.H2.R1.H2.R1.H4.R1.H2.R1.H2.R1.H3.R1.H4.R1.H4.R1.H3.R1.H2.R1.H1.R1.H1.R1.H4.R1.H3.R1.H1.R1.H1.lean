import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s2474796 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 139104127639725) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 3342663) (lf 1368103) (lf 1368103)) (node (lf 105015911276699) (lf 138550948364346) (lf 105015911276699) (lf 105015911276699)) (lf 52232641470487)) (node (node (lf 1433759) (lf 132507192074417) (lf 1433759) (lf 1433759)) (node (lf 129204361732267) (lf 3424627) (lf 129204361732267) (lf 129204361732267)) (lf 140200551833759) (lf 69825364451359)) (node (node (lf 6715326495144419672198) (lf 17114783967) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106114751783085) (lf 1187975) (lf 106114751783085) (lf 106114751783085)) (lf 127007486173379) (lf 128108474179749)) (node (node (lf 6375858207) (lf 3227927) (lf 6375858207) (lf 6375858207)) (node (lf 101717107859607) (lf 17046839422) (lf 101717107859607) (lf 101717107859607)) (lf 14027432139) (lf 136905372803301))) (node (node (node (lf 303109) (lf 69826572574827) (lf 303109) (lf 303109)) (node (lf 127005338443943) (lf 3490135) (lf 127005338443943) (lf 127005338443943)) (node (lf 11658617006051033448476) (lf 128656283091016) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 189124053745688)) (node (node (lf 5570207763) (lf 2023603) (lf 5570207763) (lf 5570207763)) (node (lf 3288703013) (lf 3473789) (lf 3288703013) (lf 3288703013)) (lf 5033730115) (lf 140202699612367)) (node (node (lf 720660063086346376) (lf 2089201) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3959873587) (lf 14362402902) (lf 3959873587) (lf 3959873587)) (lf 99135754491495030974873608) (lf 135805726957799)) (node (node (lf 10805813401) (lf 3457321) (lf 10805813401) (lf 10805813401)) (node (lf 66524279136309) (lf 98967321215016) (lf 66524279136309) (lf 66524279136309)) (lf 6375989323) (lf 1925227))) (node (node (node (lf 79791760533807327459983364) (lf 132507192090831) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727649128485) (lf 3162467) (lf 57727649128485) (lf 57727649128485)) (node (lf 139100905971885) (lf 131956025983066) (lf 139100905971885) (lf 139100905971885)) (lf 122610379350171)) (node (node (lf 10182728842672787832836) (lf 206716307046456) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 15906349229) (lf 10201636888) (lf 15906349229) (lf 15906349229)) (lf 55530236715075) (lf 6778806339)) (node (node (lf 120407060603027) (lf 3195139) (lf 120407060603027) (lf 120407060603027)) (node (lf 31339638579237) (lf 17046757502) (lf 31339638579237) (lf 31339638579237)) (lf 1663051) (lf 9076870067985174806694)) (node (node (lf 15235063971) (lf 3424565) (lf 15235063971) (lf 15235063971)) (node (lf 101717107875993) (lf 12886376500) (lf 101717107875993) (lf 101717107875993)) (lf 8781650092566125297862) (lf 131407411962059))) (node (node (node (lf 1679517) (lf 9372026984762365821102) (lf 1679517) (lf 1679517)) (node (lf 128105521160357) (lf 3391851) (lf 128105521160357) (lf 128105521160357)) (node (lf 11732412989545260630046) (lf 136355146301546) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 14832853149)) (node (node (lf 47832447000599) (lf 68726792364093) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819243183) (lf 14630821978) (lf 12819243183) (lf 12819243183)) (lf 43435608825923) (lf 15772442787)) (node (node (lf 6241624093) (lf 3260685) (lf 6241624093) (lf 6241624093)) (node (lf 103915996881045) (lf 14362484822) (lf 103915996881045) (lf 103915996881045)) (lf 129206509461699) (lf 66527500738601)) (node (node (lf 88255274378863047984037892) (lf 3195197) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9150449853405433495704) (lf 125356540198966) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 5839151123) (lf 68726792478765)))) (node (node (node (node (lf 548899) (lf 139104396091597) (lf 548899) (lf 548899)) (node (lf 56628003282983) (lf 3293515) (lf 56628003282983) (lf 56628003282983)) (node (lf 855787295844221082) (lf 14631305306) (lf 855787295844221082) (lf 855787295844221082)) (lf 135254830145734)) (node (node (lf 1187857) (lf 16175177905) (lf 1187857) (lf 1187857)) (node (lf 102816082649251) (lf 3408249) (lf 102816082649251) (lf 102816082649251)) (lf 9371810785588751483038) (lf 14967070935)) (node (node (lf 7896026205551422750854) (lf 17114587327) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106114751766697) (lf 11275395112) (lf 106114751766697) (lf 106114751766697)) (lf 8486430125394151096454) (lf 1044961022799544484)) (node (node (lf 10671579287) (lf 3277083) (lf 10671579287) (lf 10671579287)) (node (lf 135802505322663) (lf 102264782405656) (lf 135802505322663) (lf 135802505322663)) (lf 14027432133) (lf 136904835899561))) (node (node (node (lf 1351813) (lf 69826572574799) (lf 1351813) (lf 1351813)) (node (lf 127005875298467) (lf 3342681) (lf 127005875298467) (lf 127005875298467)) (node (lf 106115557187741) (lf 139651399532616) (lf 106115557187741) (lf 106115557187741)) (lf 52233044189259)) (node (node (lf 82814444134824463330082835) (lf 16712130791) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7315234853) (lf 3383707) (lf 7315234853) (lf 7315234853)) (lf 6644359235) (lf 9371950412022486253726)) (node (node (lf 828750302635262088) (lf 2072825) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12282405043) (lf 15301927012) (lf 12282405043) (lf 12282405043)) (lf 128107132035271) (lf 128108608413863)) (node (node (lf 1335331) (lf 3244331) (lf 1335331) (lf 1335331)) (node (lf 31339638497305) (lf 109962437656616) (lf 31339638497305) (lf 31339638497305)) (lf 7449862223) (lf 109412288176133265261609034))) (node (node (node (lf 7379454313395251101828) (lf 132507192058031) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 89464347826477860678582308) (lf 3375461) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 9298023808194401697948) (lf 126459138850916) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 999920078253801626)) (node (node (lf 99516339626131) (lf 136905708339384) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719399) (lf 12080685108) (lf 3288719399) (lf 3288719399)) (lf 112713432342723) (lf 6913024035)) (node (node (lf 120409073901723) (lf 3326211) (lf 120409073901723) (lf 120409073901723)) (node (lf 31339638464533) (lf 11275477032) (lf 31339638464533) (lf 31339638464533)) (lf 50033081278531) (lf 57731273498697)) (node (node (lf 12013887651) (lf 3359031) (lf 12013887651) (lf 12013887651)) (node (lf 106115288703129) (lf 125356405981236) (lf 106115288703129) (lf 106115288703129)) (lf 12396576851988690042896) (lf 1071986469458690250))) (node (node (node (lf 385041) (lf 62129856946225) (lf 385041) (lf 385041)) (node (lf 8560081976655523119240) (lf 3211631) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 106115691405487) (lf 138554572243056) (lf 106115691405487) (lf 106115691405487)) (lf 1810637)) (node (node (lf 84023517438318590189256710) (lf 14020088513050138345532) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16040452267) (lf 15436128358) (lf 16040452267) (lf 16040452267)) (lf 56630687899719) (lf 59930162274341)) (node (node (lf 14832345243) (lf 3211535) (lf 14832345243) (lf 14832345243)) (node (lf 846776247694688404) (lf 15302008932) (lf 846776247694688404) (lf 846776247694688404)) (lf 1053955576194228418) (lf 62129453998121)) (node (node (lf 99517413499043) (lf 3211583) (lf 99517413499043) (lf 99517413499043)) (node (lf 33539064487979) (lf 136351656640566) (lf 33539064487979) (lf 33539064487979)) (lf 1802436) (lf 68727060930637)))) (node (node (node (node (lf 1597575) (lf 9298240007368016167116) (lf 1597575) (lf 1597575)) (node (lf 56628540203047) (lf 3457359) (lf 56628540203047) (lf 56628540203047)) (node (lf 1548349) (lf 16107700336) (lf 1548349) (lf 1548349)) (lf 1108007568553853078)) (node (node (lf 1187977) (lf 1007715) (lf 1187977) (lf 1187977)) (node (lf 837765199746654370) (lf 3506553) (lf 837765199746654370) (lf 837765199746654370)) (lf 12953575609) (lf 14967038159)) (node (node (lf 3825410069) (lf 1148553160883421374) (lf 3825410069) (lf 3825410069)) (node (lf 8855234388183685070992) (lf 12214919222) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 44535120453701) (lf 61029942616103)) (node (node (lf 14966579351) (lf 3195173) (lf 14966579351) (lf 14966579351)) (node (lf 9076653869361651925158) (lf 119856968712216) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15906611405) (lf 132506789159081))) (node (node (node (lf 188423) (lf 69826438324303) (lf 188423) (lf 188423)) (node (lf 8486322021408760414342) (lf 3490139) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 139100906021045) (lf 128657222615126) (lf 139100906021045) (lf 139100906021045)) (lf 52232909905995)) (node (node (lf 10403111059) (lf 17114783959) (lf 10403111059) (lf 10403111059)) (node (lf 11611234469) (lf 3506559) (lf 11611234469) (lf 11611234469)) (lf 13624713411) (lf 1827025)) (node (node (lf 50029859659795) (lf 2072769) (lf 50029859659795) (lf 50029859659795)) (node (lf 12550856883) (lf 15704580202) (lf 12550856883) (lf 12550856883)) (lf 114912455598217) (lf 135805726941383)) (node (node (lf 6644080675) (lf 3178801) (lf 6644080675) (lf 6644080675)) (node (lf 11511308765289750265880) (lf 126455112319016) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 14966989007) (lf 109412288167125515646877738))) (node (node (node (lf 368669) (lf 131407411994799) (lf 368669) (lf 368669)) (node (lf 89464347826477860678565896) (lf 3539301) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1564735) (lf 138553766936676) (lf 1564735) (lf 1564735)) (lf 1810525)) (node (node (lf 10537345173) (lf 8389615675) (lf 10537345173) (lf 10537345173)) (node (lf 4228243499) (lf 12483338298) (lf 4228243499) (lf 4228243499)) (lf 125907840311491) (lf 15504023779)) (node (node (lf 981886983952629915) (lf 3482023) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11363464594523139899412) (lf 12215001142) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 12175328513094859710530) (lf 62129454243881)) (node (node (lf 29139809902627) (lf 3522871) (lf 29139809902627) (lf 29139809902627)) (node (lf 136901614280857) (lf 136351522422836) (lf 136901614280857) (lf 136901614280857)) (lf 132505178595529) (lf 1071985919098699946))) (node (node (node (lf 647215) (lf 13577312605488510992464) (lf 647215) (lf 647215)) (node (lf 1400875) (lf 3375473) (lf 1400875) (lf 1400875)) (node (lf 106115691372703) (lf 139654889193596) (lf 106115691372703) (lf 106115691372703)) (lf 16980353181)) (node (node (lf 118207768879251) (lf 2089087) (lf 118207768879251) (lf 118207768879251)) (node (lf 8781505959783715651750) (lf 16107217008) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 98531217785703672605851654) (lf 13134568224772871192612)) (node (node (lf 14832607389) (lf 3326223) (lf 14832607389) (lf 14832607389)) (node (lf 34638441930775) (lf 15704662122) (lf 34638441930775) (lf 34638441930775)) (lf 6241755211) (lf 128108608659657)) (node (node (lf 125905692598437) (lf 3490115) (lf 125905692598437) (lf 125905692598437)) (node (lf 94905178115550791936065562) (lf 109963645616186) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 14765555860) (lf 110016382146554406048989228)))) (node (node (node (node (lf 873787397950718084) (lf 9298226494919463764140) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 96218610196643) (lf 3359063) (lf 96218610196643) (lf 96218610196643)) (node (lf 68723570860077) (lf 117661166649416) (lf 68723570860077) (lf 68723570860077)) (lf 8120885273)) (node (node (lf 1204243) (lf 811059) (lf 1204243) (lf 1204243)) (node (lf 3288703019) (lf 3375485) (lf 3288703019) (lf 3288703019)) (lf 12953559201) (lf 17114587295)) (node (node (lf 101715631349911) (lf 17114833089) (lf 101715631349911) (lf 101715631349911)) (node (lf 3691421747) (lf 1572999) (lf 3691421747) (lf 3691421747)) (lf 4899528713) (lf 13208364209916567142438)) (node (node (lf 106113677910169) (lf 3227943) (lf 106113677910169) (lf 106113677910169)) (node (lf 9076653868811560468630) (lf 131951596797976) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 5436465223) (lf 8855486620552901755048))) (node (node (node (lf 1237127) (lf 110621361578709332567638062) (lf 1237127) (lf 1237127)) (node (lf 26940786663461) (lf 3342685) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115557138589) (lf 139652339056726) (lf 106115557138589) (lf 106115557138589)) (lf 104576584825608357357895706)) (node (node (lf 1220629) (lf 16577650871) (lf 1220629) (lf 1220629)) (node (lf 12685025453) (lf 1187845) (lf 12685025453) (lf 12685025453)) (lf 15235375299) (lf 122060556337312)) (node (node (lf 10404368998033204142098) (lf 1974465) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12550824083) (lf 16644104312) (lf 12550824083) (lf 12550824083)) (lf 8560226109437932765320) (lf 9076870068535266394278)) (node (node (lf 87650737709102135901454371) (lf 3326257) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 136901614297269) (lf 138549740404776) (lf 136901614297269) (lf 136901614297269)) (lf 16040714443) (lf 131407546245291))) (node (node (node (lf 1286289) (lf 140203773452463) (lf 1286289) (lf 1286289)) (node (lf 128104447402149) (lf 3457383) (lf 128104447402149) (lf 128104447402149)) (node (lf 69823216705583) (lf 136354877866086) (lf 69823216705583) (lf 69823216705583)) (lf 1567320846287601692)) (node (node (lf 1237015) (lf 8255266907) (lf 1237015) (lf 1237015)) (node (lf 7449600047) (lf 13422862408) (lf 7449600047) (lf 7449600047)) (lf 15369576645) (lf 15772475619)) (node (node (lf 4093878299) (lf 3227913) (lf 4093878299) (lf 4093878299)) (node (lf 99517816152213) (lf 1573009) (lf 99517816152213) (lf 99517816152213)) (lf 120410282221763) (lf 66528037642341)) (node (node (lf 55528357437477) (lf 3440955) (lf 55528357437477) (lf 55528357437477)) (node (lf 7084382990303170461848) (lf 12886392886) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 16174948553) (lf 62129722712141))) (node (node (node (lf 1695889) (lf 13577312605488242360368) (lf 1695889) (lf 1695889)) (node (lf 10994736881380318609451) (lf 3482023) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 140200551866551) (lf 52232909938767)) (node (node (lf 100615985488019) (lf 1720444884831944766) (lf 100615985488019) (lf 100615985488019)) (node (lf 11215841098488869093392) (lf 16912523388) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 118211393167559) (lf 128108474425509)) (node (node (lf 4228112411) (lf 3195157) (lf 4228112411) (lf 4228112411)) (node (lf 11437233557518980268054) (lf 16644186232) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 7315529805) (lf 132506789404841)) (node (node (lf 8412490009117514285188) (lf 3342661) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 103916399648939) (lf 126456320278586) (lf 103916399648939) (lf 103916399648939)) (lf 5839151175) (lf 139104127639781))))) (node (node (node (node (node (lf 548869) (lf 139104396091621) (lf 548869) (lf 548869)) (node (lf 30239321546787) (lf 3457353) (lf 30239321546787) (lf 30239321546787)) (node (lf 105015911211163) (lf 139650460008506) (lf 105015911211163) (lf 105015911211163)) (lf 47834326425623)) (node (node (lf 1695903) (lf 16175194289) (lf 1695903) (lf 1695903)) (node (lf 102815948431523) (lf 3473779) (lf 102815948431523) (lf 102815948431523)) (lf 7084410014100092207262) (lf 69825364418639)) (node (node (lf 7895918115861830975622) (lf 17114783935) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132503030849709) (lf 10200743943) (lf 132503030849709) (lf 132503030849709)) (lf 127008023044291) (lf 130307497435301)) (node (node (lf 10805829787) (lf 3277079) (lf 10805829787) (lf 10805829787)) (node (lf 105015642841255) (lf 92369177608216) (lf 105015642841255) (lf 105015642841255)) (lf 13758980293) (lf 132506789388489))) (node (node (node (lf 565253) (lf 69826572574823) (lf 565253) (lf 565253)) (node (lf 127005875314855) (lf 3178841) (lf 127005875314855) (lf 127005875314855)) (node (lf 11658900734477227884572) (lf 131954818023496) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 189124053631000)) (node (node (lf 1812127763) (lf 1859763) (lf 1812127763) (lf 1812127763)) (node (lf 4094042157) (lf 3506557) (lf 4094042157) (lf 4094042157)) (lf 6644342851) (lf 140202699612319)) (node (node (lf 828750302635278484) (lf 17114734785) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 3691405347) (lf 14630469639) (lf 3691405347) (lf 3691405347)) (lf 114912455614661) (lf 131407277777095)) (node (node (lf 12953329821) (lf 3522857) (lf 12953329821) (lf 12953329821)) (node (lf 31339772715033) (lf 100066832859176) (lf 31339772715033) (lf 31339772715033)) (lf 7449731147) (lf 61030211084387))) (node (node (node (lf 110512261243017) (lf 132507192090799) (lf 110512261243017) (lf 110512261243017)) (node (lf 57728185999397) (lf 3195235) (lf 57728185999397) (lf 57728185999397)) (node (lf 139100905971869) (lf 136354072559706) (lf 139100905971869) (lf 139100905971869)) (lf 121510733373595)) (node (node (lf 86321931657363) (lf 16712130793) (lf 86321931657363) (lf 86321931657363)) (node (lf 8707709976289488486564) (lf 11274616837) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 55530505150531) (lf 6778806307)) (node (node (lf 120409073885339) (lf 3219847) (lf 120409073885339) (lf 120409073885339)) (node (lf 33538661834789) (lf 10200743953) (lf 33538661834789) (lf 33538661834789)) (lf 50033081294923) (lf 1908841)) (node (node (lf 11476983971) (lf 3473717) (lf 11476983971) (lf 11476983971)) (node (lf 136901614297257) (lf 109963242962996) (lf 136901614297257) (lf 136901614297257)) (lf 1712209) (lf 131407411962027))) (node (node (node (lf 1679533) (lf 9372026984762097385646) (lf 1679533) (lf 1679533)) (node (lf 128105521225897) (lf 3441003) (lf 128105521225897) (lf 128105521225897)) (node (lf 11732696719070832541726) (lf 138554169589866) (lf 11732696719070832541726) (lf 11732696719070832541726)) (lf 14832853197)) (node (node (lf 47832446984211) (lf 1711436586065690716) (lf 47832446984211) (lf 47832446984211)) (node (lf 16040468655) (lf 15301640197) (lf 16040468655) (lf 16040468655)) (lf 47833655337027) (lf 8634112179769926238370)) (node (node (lf 10805813403) (lf 3293453) (lf 10805813403) (lf 10805813403)) (node (lf 846777897163571364) (lf 14630469649) (lf 846777897163571364) (lf 846777897163571364)) (lf 129207314800843) (lf 57731139051561)) (node (node (lf 95119098552483) (lf 3277117) (lf 95119098552483) (lf 95119098552483)) (node (lf 9150449853405299277976) (lf 126456051843126) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 6107586627) (lf 68727060930661)))) (node (node (node (node (lf 9518817198302440767492) (lf 139104396091565) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628540153895) (lf 3342667) (lf 56628540153895) (lf 56628540153895)) (node (lf 855787295844155546) (lf 15302393956) (lf 855787295844155546) (lf 855787295844155546)) (lf 122060220711062)) (node (node (lf 139273) (lf 16175145169) (lf 139273) (lf 139273)) (node (lf 129204361715875) (lf 3424633) (lf 129204361715875) (lf 129204361715875)) (lf 9371810785588483047582) (lf 14967070927)) (node (node (lf 1253401) (lf 140204310388927) (lf 1253401) (lf 1253401)) (node (lf 132503030833321) (lf 12080021511) (lf 132503030833321) (lf 132503030833321)) (lf 8486466157489772093574) (lf 1062975421309026468)) (node (node (lf 12819095707) (lf 3457315) (lf 12819095707) (lf 12819095707)) (node (lf 135802505322647) (lf 12886147096) (lf 135802505322647) (lf 135802505322647)) (lf 15906513101) (lf 128108474212521))) (node (node (node (lf 1613957) (lf 69826572574767) (lf 1613957) (lf 1613957)) (node (lf 127005875364007) (lf 3359067) (lf 127005875364007) (lf 127005875364007)) (node (lf 139101174472891) (lf 119861129461846) (lf 139101174472891) (lf 139101174472891)) (lf 52233044189211)) (node (node (lf 10134659219) (lf 16712130775) (lf 10134659219) (lf 10134659219)) (node (lf 7315365933) (lf 3408255) (lf 7315365933) (lf 7315365933)) (lf 6644392003) (lf 14967087313)) (node (node (lf 1269787) (lf 16980582593) (lf 1269787) (lf 1269787)) (node (lf 12550840499) (lf 15435874311) (lf 12550840499) (lf 12550840499)) (lf 114912455614601) (lf 131407143526599)) (node (node (lf 2617548835) (lf 3309867) (lf 2617548835) (lf 2617548835)) (node (lf 66524279119913) (lf 117659019165736) (lf 66524279119913) (lf 66524279119913)) (lf 100949364644900102929465414) (lf 109412288176133265261609002))) (node (node (node (lf 237585) (lf 140203907735759) (lf 237585) (lf 237585)) (node (lf 89464347790445215167578120) (lf 3391845) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 9298023808194401632412) (lf 128658162139236) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 122060556427418)) (node (node (lf 10537312403) (lf 8523849851) (lf 10537312403) (lf 10537312403)) (node (lf 4228259887) (lf 12214255621) (lf 4228259887) (lf 4228259887)) (lf 13490495683) (lf 7181459523)) (node (node (lf 120409073868947) (lf 3350935) (lf 120409073868947) (lf 120409073868947)) (node (lf 11363464596172608782372) (lf 12080021521) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 58829979639883) (lf 57731273498665)) (node (node (lf 15235113123) (lf 3408183) (lf 15235113123) (lf 15235113123)) (node (lf 136902151184565) (lf 126455917625396) (lf 136902151184565) (lf 136902151184565)) (lf 114912858317001) (lf 1071986469458690218))) (node (node (node (lf 647185) (lf 62129856913457) (lf 647185) (lf 647185)) (node (lf 8560118005452542083208) (lf 3285391) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 106115691405471) (lf 139654083887216) (lf 106115691405471) (lf 106115691405471)) (lf 2072797)) (node (node (lf 84023517546408279848181766) (lf 16980484317) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12819226791) (lf 15704342533) (lf 12819226791) (lf 12819226791)) (lf 56630687883331) (lf 13134568226422340206660)) (node (node (lf 10805813397) (lf 3244303) (lf 10805813397) (lf 10805813397)) (node (lf 846777897163456660) (lf 15435874321) (lf 846777897163456660) (lf 846777897163456660)) (lf 1053962173398221003) (lf 66527500509225)) (node (node (lf 125905692565667) (lf 3277119) (lf 125905692565667) (lf 125905692565667)) (node (lf 34638576115739) (lf 138550679928886) (lf 34638576115739) (lf 34638576115739)) (lf 14765555860) (lf 68727060930605)))) (node (node (node (node (lf 1335443) (lf 9298240007368016167084) (lf 1335443) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 3178833) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 33539064504365) (lf 16644571256) (lf 33539064504365) (lf 33539064504365)) (lf 1108007568553853078)) (node (node (lf 1319057) (lf 1007699) (lf 1319057) (lf 1319057)) (node (lf 1053937981860438178) (lf 3539321) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 12953575585) (lf 17114587351)) (node (node (lf 88520954929301) (lf 17114833145) (lf 88520954929301) (lf 88520954929301)) (node (lf 8855301943827497320592) (lf 12482723847) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 4899528773) (lf 13208364209916567371846)) (node (node (lf 14966841503) (lf 3227941) (lf 14966841503) (lf 14966841503)) (node (lf 9076653869361651925142) (lf 125354526933016) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 8707854109071898132676) (lf 136904835670185))) (node (node (node (lf 319495) (lf 69826438291535) (lf 319495) (lf 319495)) (node (lf 8486322024707362447494) (lf 3178845) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 139100906021037) (lf 131955757547606) (lf 139100906021037) (lf 139100906021037)) (lf 52232909905947)) (node (node (lf 12013723795) (lf 17114783927) (lf 12013723795) (lf 12013723795)) (node (lf 12684992683) (lf 3539327) (lf 12684992683) (lf 12684992683)) (lf 15235326147) (lf 1826977)) (node (node (lf 50031738740763) (lf 2040049) (lf 50031738740763) (lf 50031738740763)) (node (lf 12282388643) (lf 16107044871) (lf 12282388643) (lf 12282388643)) (lf 128106595131529) (lf 135805726941351)) (node (node (lf 2886000675) (lf 3211569) (lf 2886000675) (lf 2886000675)) (node (lf 106115288719541) (lf 128654135607336) (lf 106115288719541) (lf 106115288719541)) (lf 16040730831) (lf 109412288176132714901618730))) (node (node (node (lf 630813) (lf 140203773485263) (lf 630813) (lf 630813)) (node (lf 97318121824421) (lf 3359079) (lf 97318121824421) (lf 97318121824421)) (node (lf 34638576148527) (lf 139653278580836) (lf 34638576148527) (lf 34638576148527)) (lf 68725718605901)) (node (node (lf 12147957909) (lf 8523833451) (lf 12147957909) (lf 12147957909)) (node (lf 7449468971) (lf 1572869) (lf 7449468971) (lf 7449468971)) (lf 15369543875) (lf 15772459235)) (node (node (lf 981886983818403986) (lf 3547567) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11363464596172608667668) (lf 12482723857) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 113813212455107) (lf 66527500755017)) (node (node (lf 55528088969251) (lf 3178809) (lf 55528088969251) (lf 55528088969251)) (node (lf 106115288604825) (lf 138550545711156) (lf 106115288604825) (lf 106115288604825)) (lf 16174948559) (lf 1941613))) (node (node (node (lf 9961593105864873607174) (lf 13577312605488510992432) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831861283) (lf 3408241) (lf 58827831861283) (lf 58827831861283)) (lf 140200686117047) (lf 16980353229)) (node (node (lf 100615985504407) (lf 69826438225983) (lf 100615985504407) (lf 100615985504407)) (node (lf 1450033) (lf 16643981317) (lf 1450033) (lf 1450033)) (lf 113812943986883) (lf 13134568226422339960868)) (node (node (lf 8117414157133615939732) (lf 3391763) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 34638307581975) (lf 16107044881) (lf 34638307581975) (lf 34638307581975)) (lf 7315497035) (lf 128108608659625)) (node (node (lf 125906229469349) (lf 3178821) (lf 125906229469349) (lf 125906229469349)) (node (lf 94905178124557991190806554) (lf 117660227125306) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 14765555860) (lf 132507057873125)))) (node (node (node (node (lf 1089541) (lf 9298240007367613317292) (lf 1089541) (lf 1089541)) (node (lf 100616656707747) (lf 3408215) (lf 100616656707747) (lf 100616656707747)) (node (lf 68723570860061) (lf 119860189937736) (lf 68723570860061) (lf 68723570860061)) (lf 8120770585)) (node (node (lf 1543675923) (lf 679987) (lf 1543675923) (lf 1543675923)) (node (lf 3020251173) (lf 3391869) (lf 3020251173) (lf 3020251173)) (lf 7121298999747529801888) (lf 122610245099727)) (node (node (lf 88520954912905) (lf 17114800369) (lf 88520954912905) (lf 88520954912905)) (node (lf 3959857203) (lf 13422362631) (lf 3959857203) (lf 3959857203)) (lf 5436416069) (lf 13208364209366475784230)) (node (node (lf 10805829785) (lf 3309863) (lf 10805829785) (lf 10805829785)) (node (lf 1515577) (lf 136349643374616) (lf 1515577) (lf 1515577)) (lf 6376005711) (lf 9150634525732254580904))) (node (node (node (lf 1368199) (lf 110621361574202983892762670) (lf 1368199) (lf 1368199)) (node (lf 31339370061863) (lf 3318163) (lf 31339370061863) (lf 31339370061863)) (node (lf 139101174472885) (lf 125358956118106) (lf 139101174472885) (lf 139101174472885)) (lf 104576584816600607743361050)) (node (node (lf 29138736029715) (lf 9372063017957162926262) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906250925) (lf 1089553) (lf 15906250925) (lf 15906250925)) (lf 1017924579749298371) (lf 1859683)) (node (node (lf 102815008792731) (lf 1144052860462170304) (lf 102815008792731) (lf 102815008792731)) (node (lf 6863008549520194945170) (lf 16912449543) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1044945627757707400) (lf 8781695141208057757862)) (node (node (lf 11208532131) (lf 3227955) (lf 11208532131) (lf 11208532131)) (node (lf 106115288719529) (lf 139649252048936) (lf 106115288719529) (lf 106115288719529)) (lf 14966972615) (lf 130307900334283))) (node (node (node (lf 1417361) (lf 9372026984762366017742) (lf 1417361) (lf 1417361)) (node (lf 128104984289447) (lf 3506535) (lf 128104984289447) (lf 128104984289447)) (node (lf 69823216705567) (lf 138553901154406) (lf 69823216705567) (lf 69823216705567)) (lf 1810651)) (node (node (lf 30238247673875) (lf 8255266875) (lf 30238247673875) (lf 30238247673875)) (node (lf 91277957943850287122169894) (lf 14362001413) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 15369609413) (lf 15504007363)) (node (node (lf 6241361947) (lf 3178765) (lf 6241361947) (lf 6241361947)) (node (lf 103916265447589) (lf 13422362641) (lf 103916265447589) (lf 103916265447589)) (lf 129206375243971) (lf 62129454227529)) (node (node (lf 55528894308389) (lf 3506491) (lf 55528894308389) (lf 55528894308389)) (node (lf 9150449853405433594024) (lf 109963377180726) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 8855378520966094717072) (lf 68726792478821))) (node (node (node (lf 1302663) (lf 13577312604388730732592) (lf 1302663) (lf 1302663)) (node (lf 10994736881380184383522) (lf 3539313) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 140200551866543) (lf 69825364451415)) (node (node (lf 118208171532435) (lf 1720444884026638398) (lf 118208171532435) (lf 118208171532435)) (node (lf 11216124826914795126800) (lf 17046683653) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 127007486189767) (lf 130307497681093)) (node (node (lf 6375596059) (lf 3227925) (lf 6375596059) (lf 6375596059)) (node (lf 11437260579116744491030) (lf 16912449553) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 6241755205) (lf 136904835915977)) (node (node (lf 8412526037914533249156) (lf 3162439) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 103916399648923) (lf 128655343566906) (lf 103916399648923) (lf 103916399648923)) (lf 6376054855) (lf 130307900350669))))) (node (node (node (node (node (lf 286739) (lf 132507057823949) (lf 286739) (lf 286739)) (node (lf 56627600613411) (lf 3162443) (lf 56627600613411) (lf 56627600613411)) (node (lf 102816351084699) (lf 13423345736) (lf 102816351084699) (lf 102816351084699)) (lf 12617996332616565440534)) (node (node (lf 1695919) (lf 16175177961) (lf 1695919) (lf 1695919)) (node (lf 129204227498147) (lf 3252619) (lf 129204227498147) (lf 129204227498147)) (lf 9371810785588751548590) (lf 69825364418591)) (node (node (lf 7896026202252887867526) (lf 17114718431) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106114751783081) (lf 10201653272) (lf 106114751783081) (lf 106114751783081)) (lf 127008023109831) (lf 1062977070778040516)) (node (node (lf 10805829783) (lf 3162395) (lf 10805829783) (lf 10805829783)) (node (lf 105015642841239) (lf 98966247473176) (lf 105015642841239) (lf 105015642841239)) (lf 14832738507) (lf 132506789388457))) (node (node (node (lf 1122437) (lf 62129856897103) (lf 1122437) (lf 1122437)) (node (lf 100617059360931) (lf 3227993) (lf 100617059360931) (lf 100617059360931)) (node (lf 106115557187765) (lf 136352864600136) (lf 106115557187765) (lf 106115557187765)) (lf 1794139)) (node (node (lf 5570224147) (lf 16510632114) (lf 5570224147) (lf 5570224147)) (node (lf 7315267629) (lf 3539325) (lf 7315267629) (lf 7315267629)) (lf 5033746499) (lf 140202699579599)) (node (node (lf 828746454143238280) (lf 2089153) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3959840787) (lf 14630838362) (lf 3959840787) (lf 3959840787)) (lf 128106595147973) (lf 131407277777063)) (node (node (lf 12953329817) (lf 3162411) (lf 12953329817) (lf 12953329817)) (node (lf 66524279136297) (lf 102265856147496) (lf 66524279136297) (lf 66524279136297)) (lf 6375989319) (lf 59930565173291))) (node (node (node (lf 6198790635083801870468) (lf 140203907735783) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57728186064937) (lf 3260771) (lf 57728186064937) (lf 57728186064937)) (node (lf 7084401006900703232156) (lf 138553095848026) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 122610245001371)) (node (node (lf 99516071190675) (lf 136905775456441) (lf 99516071190675) (lf 99516071190675)) (node (lf 1433647) (lf 11275378728) (lf 1433647) (lf 1433647)) (lf 55530505183301) (lf 7181492323)) (node (node (lf 102815008776339) (lf 3227907) (lf 102815008776339) (lf 102815008776339)) (node (lf 33538930286629) (lf 10201735192) (lf 33538930286629) (lf 33538930286629)) (lf 50032947060803) (lf 62129454243941)) (node (node (lf 12013854883) (lf 3506485) (lf 12013854883) (lf 12013854883)) (node (lf 136901614297241) (lf 117659824472116) (lf 136901614297241) (lf 136901614297241)) (lf 62127843434569) (lf 131407411765419))) (node (node (node (lf 918828892453732484) (lf 1974385) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 6789194545579406164104) (lf 3457387) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 11732696719070832476190) (lf 139653681234026) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 16980353243)) (node (node (lf 47832447049751) (lf 1711436586065690684) (lf 47832447049751) (lf 47832447049751)) (node (lf 11745452199) (lf 15301910628) (lf 11745452199) (lf 11745452199)) (lf 56629748359235) (lf 1876069)) (node (node (lf 10537361557) (lf 3326221) (lf 10537361557) (lf 10537361557)) (node (lf 846777897163571348) (lf 14630920282) (lf 846777897163571348) (lf 846777897163571348)) (lf 129207314768067) (lf 66528037642313)) (node (node (lf 99517145063587) (lf 3309885) (lf 99517145063587) (lf 99517145063587)) (node (lf 1531963) (lf 128655075131446) (lf 1531963) (lf 1531963)) (lf 6107586579) (lf 62129722662989)))) (node (node (node (node (lf 1204359) (lf 139104127590605) (lf 1204359) (lf 1204359)) (node (lf 56628003266595) (lf 3457357) (lf 56628003266595) (lf 56628003266595)) (node (lf 846779546229620890) (lf 15436611686) (lf 846779546229620890) (lf 846779546229620890)) (lf 135254830145686)) (node (node (lf 401425) (lf 16175145137) (lf 401425) (lf 401425)) (node (lf 129205167055019) (lf 3449251) (lf 129205167055019) (lf 129205167055019)) (lf 9371806279240076607646) (lf 17114587355)) (node (node (lf 3825410071) (lf 140204310257855) (lf 3825410071) (lf 3825410071)) (node (lf 132504104607913) (lf 12080701492) (lf 132504104607913) (lf 132504104607913)) (lf 8486466157489704943750) (lf 1062977070777794724)) (node (node (lf 14966579355) (lf 3522851) (lf 14966579355) (lf 14966579355)) (node (lf 135801968320663) (lf 109961363914776) (lf 135801968320663) (lf 135801968320663)) (lf 14832738501) (lf 136905372803273))) (node (node (node (lf 1105927) (lf 69826438324327) (lf 1105927) (lf 1105927)) (node (lf 6715398561535624495238) (lf 3391835) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 103916399665325) (lf 125358687682646) (lf 103916399665325) (lf 103916399665325)) (lf 51133398278219)) (node (node (lf 10403094675) (lf 16712130743) (lf 10403094675) (lf 10403094675)) (node (lf 90673421238059478307651620) (lf 3441023) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 97322144410151951708749891) (lf 1827037)) (node (node (lf 50029725442067) (lf 2072817) (lf 50029725442067) (lf 50029725442067)) (node (lf 12148170915) (lf 15436144742) (lf 12148170915) (lf 12148170915)) (lf 128106595147913) (lf 131407143526567)) (node (node (lf 2885984291) (lf 3522861) (lf 2885984291) (lf 2885984291)) (node (lf 66524279119897) (lf 119858042454056) (lf 66524279119897) (lf 66524279119897)) (lf 14027448523) (lf 109411845445267746617638954))) (node (node (node (lf 368657) (lf 140203773485287) (lf 368657) (lf 368657)) (node (lf 89464347826474012186542088) (lf 3424613) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 9298010295745849426076) (lf 131956697071716) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 120960977551514)) (node (node (lf 12147925139) (lf 8389615723) (lf 12147925139) (lf 12147925139)) (node (lf 7449485359) (lf 12214902838) (lf 7449485359) (lf 7449485359)) (lf 125907571876035) (lf 7181459491)) (node (node (lf 837756402579759250) (lf 3416479) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363464596172608782356) (lf 12080783412) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 58829979607107) (lf 66528037642343)) (node (node (lf 8338730055520019054755) (lf 3424567) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 101716973658265) (lf 128654940913716) (lf 101716973658265) (lf 101716973658265)) (lf 14027448525) (lf 1071986469458493610))) (node (node (node (lf 385055) (lf 62129722695761) (lf 385055) (lf 385055)) (node (lf 8560118009301034123400) (lf 3309935) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 140200686117051) (lf 138555109113976) (lf 140200686117051) (lf 140200686117051)) (lf 1810589)) (node (node (lf 87421443301523) (lf 16980484285) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040452263) (lf 15704563818) (lf 16040452263) (lf 16040452263)) (lf 56630687948871) (lf 13134568226422340206628)) (node (node (lf 12684861589) (lf 3260687) (lf 12684861589) (lf 12684861589)) (node (lf 1499191) (lf 15436226662) (lf 1499191) (lf 1499191)) (lf 1679437) (lf 132506789404901)) (node (node (lf 125906229436579) (lf 3350935) (lf 125906229436579) (lf 125906229436579)) (node (lf 94905178124558541550665770) (lf 139650191573046) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1802388) (lf 68726792429645)))) (node (node (node (node (lf 1597587) (lf 8855504637150434525356) (lf 1597587) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 3211601) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 33539064504349) (lf 16913006716) (lf 33539064504349) (lf 33539064504349)) (lf 8120885321)) (node (node (lf 1450129) (lf 1007667) (lf 1450129) (lf 1450129)) (node (lf 1053944579064430763) (lf 3187075) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 12953559225) (lf 14967038111)) (node (node (lf 84122774184073) (lf 17114833137) (lf 84122774184073) (lf 84122774184073)) (node (lf 8855301943827497287824) (lf 12483354682) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 5436416071) (lf 13208364209916567371814)) (node (node (lf 8191210140627843104918) (lf 3309861) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9076626847213796245654) (lf 126454038577176) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1695823) (lf 9150666052579048063176))) (node (node (node (lf 581639) (lf 69826438291503) (lf 581639) (lf 581639)) (node (lf 8486322024707295297670) (lf 3195229) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 139100906021021) (lf 136353804124246) (lf 139100906021021) (lf 139100906021021)) (lf 104576584825608357357961290)) (node (node (lf 12013756563) (lf 16577781975) (lf 12013756563) (lf 12013756563)) (node (lf 15906218155) (lf 1105925) (lf 15906218155) (lf 15906218155)) (lf 13624729795) (lf 1810641)) (node (node (lf 50031738707987) (lf 16712081601) (lf 50031738707987) (lf 50031738707987)) (node (lf 12282388627) (lf 16107233392) (lf 12282388627) (lf 12282388627)) (lf 1044949476249747652) (lf 131407143297191)) (node (node (lf 6644097059) (lf 3244337) (lf 6644097059) (lf 6644097059)) (node (lf 101717107974313) (lf 131952670539816) (lf 101717107974313) (lf 101717107974313)) (lf 13893198023) (lf 131407546245347))) (node (node (node (lf 630829) (lf 140203773485231) (lf 630829) (lf 630829)) (node (lf 101716168335525) (lf 3408231) (lf 101716168335525) (lf 101716168335525)) (node (lf 34638576148511) (lf 128658296356966) (lf 34638576148511) (lf 34638576148511)) (lf 68725718605853)) (node (node (lf 12147990677) (lf 8523833435) (lf 12147990677) (lf 12147990677)) (node (lf 4228243495) (lf 1572997) (lf 4228243495) (lf 4228243495)) (lf 13758963909) (lf 15369789635)) (node (node (lf 1286173) (lf 3383707) (lf 1286173) (lf 1286173)) (node (lf 101716973740181) (lf 12483436602) (lf 101716973740181) (lf 101716973740181)) (lf 120410416455883) (lf 66527500754985)) (node (node (lf 55528894275619) (lf 3359035) (lf 55528894275619) (lf 55528894275619)) (node (lf 136902151184553) (lf 139650057355316) (lf 136902151184553) (lf 136902151184553)) (lf 14027432137) (lf 62129722712165))) (node (node (node (lf 1302673) (lf 111225344864161882050265136) (lf 1302673) (lf 1302673)) (node (lf 10994520702001000833058) (lf 3441009) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 105015911309487) (lf 16980353181)) (node (node (lf 118208171548823) (lf 1720444884832075870) (lf 118208171548823) (lf 118208171548823)) (node (lf 62125695688745) (lf 16644087928) (lf 62125695688745) (lf 62125695688745)) (lf 118210990497987) (lf 130307766132963)) (node (node (lf 1302559) (lf 3473683) (lf 1302559) (lf 1302559)) (node (lf 11437260579666835947558) (lf 16107315312) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 5436448837) (lf 136905372803303)) (node (node (lf 125906229502117) (lf 3195205) (lf 125906229502117) (lf 125906229502117)) (node (lf 105016045559979) (lf 119859250413626) (lf 105016045559979) (lf 105016045559979)) (lf 1761367) (lf 132507057873101)))) (node (node (node (node (lf 73733) (lf 1957999) (lf 73733) (lf 73733)) (node (lf 127004935774371) (lf 3424599) (lf 127004935774371) (lf 127004935774371)) (node (lf 68723570810925) (lf 125357748158536) (lf 68723570810925) (lf 68723570810925)) (lf 189124053745736)) (node (node (lf 1812111379) (lf 1666398938913718322) (lf 1812111379) (lf 1812111379)) (node (lf 4094009387) (lf 3416479) (lf 4094009387) (lf 4094009387)) (lf 1597507) (lf 140202699612375)) (node (node (lf 101715631349909) (lf 2089209) (lf 101715631349909) (lf 101715631349909)) (node (lf 3557187619) (lf 13422878792) (lf 3557187619) (lf 3557187619)) (lf 44535120437257) (lf 128108608643271)) (node (node (lf 12953329823) (lf 3408169) (lf 12953329823) (lf 12953329823)) (node (lf 31339772813353) (lf 138548666662936) (lf 31339772813353) (lf 31339772813353)) (lf 7449747535) (lf 9150666052579047833768))) (node (node (node (lf 1630343) (lf 132507192090855) (lf 1630343) (lf 1630343)) (node (lf 31339370061861) (lf 3342687) (lf 31339370061861) (lf 31339370061861)) (node (lf 139101174472877) (lf 126458467762266) (lf 139101174472877) (lf 139101174472877)) (lf 104576584825607806998102042)) (node (node (lf 29139004465171) (lf 2039929) (lf 29139004465171) (lf 29139004465171)) (node (lf 12684992677) (lf 1187973) (lf 12684992677) (lf 12684992677)) (lf 1613893) (lf 6913040483)) (node (node (lf 120407194837147) (lf 3162371) (lf 120407194837147) (lf 120407194837147)) (node (lf 1482805) (lf 16912539772) (lf 1482805) (lf 1482805)) (lf 1044949476249747592) (lf 9076843046387410583718)) (node (node (lf 11476967587) (lf 3375413) (lf 11476967587) (lf 11476967587)) (node (lf 106115288719513) (lf 100067638165556) (lf 106115288719513) (lf 106115288719513)) (lf 16040714439) (lf 130307900334251))) (node (node (node (lf 1679505) (lf 9372026984762366017710) (lf 1679505) (lf 1679505)) (node (lf 128105521160359) (lf 3539303) (lf 128105521160359) (lf 128105521160359)) (node (lf 69823216672815) (lf 139653412798566) (lf 69823216672815) (lf 69823216672815)) (lf 14832853197)) (node (node (lf 47830433718291) (lf 8255135803) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879702699) (lf 14362386518) (lf 11879702699) (lf 11879702699)) (lf 8412634141899923931268) (lf 15504007331)) (node (node (lf 4093878293) (lf 3195149) (lf 4093878293) (lf 4093878293)) (node (lf 103916265447573) (lf 13422960712) (lf 103916265447573) (lf 103916265447573)) (lf 129207314784459) (lf 62129454227497)) (node (node (lf 55528894341157) (lf 3522875) (lf 55528894341157) (lf 55528894341157)) (node (lf 9150449853405433594008) (lf 117659958689846) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 6107619411) (lf 59930565189677))) (node (node (node (lf 1433735) (lf 16175194349) (lf 1433735) (lf 1433735)) (node (lf 96218878664867) (lf 3359091) (lf 96218878664867) (lf 96218878664867)) (lf 140200551866527) (lf 52232909938719)) (node (node (lf 118209782145171) (lf 14093884496544365527102) (lf 118209782145171) (lf 118209782145171)) (node (lf 11216124826914660876304) (lf 17046741118) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 127008023060679) (lf 125909316706469)) (node (node (lf 4228112407) (lf 3277077) (lf 4228112407) (lf 4228112407)) (node (lf 105015777091735) (lf 16912621692) (lf 105015777091735) (lf 105015777091735)) (lf 7315628109) (lf 136904835915945)) (node (node (lf 8412526040113556504708) (lf 3211591) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 103916399583387) (lf 131953878499386) (lf 103916399583387) (lf 103916399583387)) (lf 6376054807) (lf 130307900350637))))) (node (node (node (node (node (lf 548883) (lf 132507057823917) (lf 548883) (lf 548883)) (node (lf 30239724216359) (lf 3195211) (lf 30239724216359) (lf 30239724216359)) (node (lf 855787295844221098) (lf 14362869846) (lf 855787295844221098) (lf 855787295844221098)) (lf 122609976533143)) (node (node (lf 927837191354318982) (lf 16175177937) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167038635) (lf 3375481) (lf 129205167038635) (lf 129205167038635)) (lf 9371810785588751548574) (lf 12913148743045081579550)) (node (node (lf 7896026205551489900678) (lf 17114718399) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 132503030849705) (lf 11274616839) (lf 132503030849705) (lf 132503030849705)) (lf 7896134315035445444742) (lf 1062977070778040484)) (node (node (lf 12819112095) (lf 3195163) (lf 12819112095) (lf 12819112095)) (node (lf 105015642742935) (lf 100065759117336) (lf 105015642742935) (lf 105015642742935)) (lf 15906480331) (lf 136904835899593))) (node (node (node (lf 1220741) (lf 62129856897071) (lf 1220741) (lf 1220741)) (node (lf 127005338427555) (lf 3293529) (lf 127005338427555) (lf 127005338427555)) (node (lf 106115557187757) (lf 138551887888456) (lf 106115557187757) (lf 106115557187757)) (lf 52233044189267)) (node (node (lf 5570256915) (lf 17114800375) (lf 5570256915) (lf 5570256915)) (node (lf 4094009381) (lf 3359103) (lf 4094009381) (lf 4094009381)) (lf 5570617411) (lf 140202699579551)) (node (node (lf 828750302635278472) (lf 16980582641) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 92484965266054652776169490) (lf 15301640199) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 110514274869385) (lf 135805324288167)) (node (node (lf 7084274890716363292816) (lf 3195179) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 66524279136281) (lf 12886278184) (lf 66524279136281) (lf 66524279136281)) (lf 7449731143) (lf 61030076801067))) (node (node (node (lf 7379382255801213173892) (lf 132507192058063) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 89462576903014139050622984) (lf 3342691) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 9298023808194401697964) (lf 139652607492186) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 122060556427466)) (node (node (lf 10268876947) (lf 16712016057) (lf 10268876947) (lf 10268876947)) (node (lf 3288719403) (lf 12080021509) (lf 3288719403) (lf 3288719403)) (lf 11953832472922519257092) (lf 6913024067)) (node (node (lf 120407194820755) (lf 3293443) (lf 120407194820755) (lf 120407194820755)) (node (lf 33538930286613) (lf 11274616849) (lf 33538930286613) (lf 33538930286613)) (lf 58829979623499) (lf 66527500755045)) (node (node (lf 15235080355) (lf 3522869) (lf 15235080355) (lf 15235080355)) (node (lf 106115288703145) (lf 119858847760436) (lf 106115288703145) (lf 106115288703145)) (lf 62127843418185) (lf 129207851638955))) (node (node (node (lf 253969) (lf 62129856946281) (lf 253969) (lf 253969)) (node (lf 8560118009301034123428) (lf 3309933) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 106115691405495) (lf 136355548954736) (lf 106115691405495) (lf 106115691405495)) (lf 14832853149)) (node (node (lf 84022336846697872777953286) (lf 1711436586065559612) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819226795) (lf 15435874309) (lf 12819226795) (lf 12819226795)) (lf 56630151028807) (lf 59930162520101)) (node (node (lf 12684861595) (lf 3162383) (lf 12684861595) (lf 12684861595)) (node (lf 828761849185206420) (lf 15301640209) (lf 828761849185206420) (lf 828761849185206420)) (lf 981897982156300482) (lf 66528037642281)) (node (node (lf 125905424130211) (lf 3162431) (lf 125905424130211) (lf 125905424130211)) (node (lf 34638710399019) (lf 131953610063926) (lf 34638710399019) (lf 34638710399019)) (lf 14832672917) (lf 62129722662957)))) (node (node (node (node (lf 1335431) (lf 139104127590573) (lf 1335431) (lf 1335431)) (node (lf 56628540137507) (lf 3490125) (lf 56628540137507) (lf 56628540137507)) (node (lf 855786745484361882) (lf 15705047146) (lf 855786745484361882) (lf 855786745484361882)) (lf 135254360244374)) (node (node (lf 663569) (lf 8892402629997261095088) (lf 663569) (lf 663569)) (node (lf 129205167022243) (lf 3473785) (lf 129205167022243) (lf 129205167022243)) (lf 12953575613) (lf 14967070879)) (node (node (lf 1677893641) (lf 140203773386943) (lf 1677893641) (lf 1677893641)) (node (lf 7084346957107568115856) (lf 12214255623) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1646665) (lf 1892455)) (node (node (lf 12819095703) (lf 3178789) (lf 12819095703) (lf 12819095703)) (node (lf 7010591510958326464662) (lf 117657945423896) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15906480325) (lf 136905372803241))) (node (node (node (lf 73735) (lf 61030076833839) (lf 73735) (lf 73735)) (node (lf 8486285992611741450374) (lf 3440987) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 103916399665309) (lf 126458199326806) (lf 103916399665309) (lf 103916399665309)) (lf 51133398278171)) (node (node (lf 12013707411) (lf 17114783975) (lf 12013707411) (lf 12013707411)) (node (lf 11879686315) (lf 3473791) (lf 11879686315) (lf 11879686315)) (lf 13356277955) (lf 14967087265)) (node (node (lf 50031738724379) (lf 16980517057) (lf 50031738724379) (lf 50031738724379)) (node (lf 12148170899) (lf 15704342535) (lf 12148170899) (lf 12148170899)) (lf 128107132035269) (lf 127008828350631)) (node (node (lf 3422855203) (lf 3457327) (lf 3422855203) (lf 3422855203)) (node (lf 66524279021593) (lf 125355600674856) (lf 66524279021593) (lf 66524279021593)) (lf 14027448519) (lf 109412288176133265261412394))) (node (node (node (lf 630801) (lf 131407411994831) (lf 630801) (lf 630801)) (node (lf 89464347826477860678582280) (lf 3457381) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 9298023808193998979228) (lf 136354743648356) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 122060489179290)) (node (node (lf 99516339658901) (lf 8389615707) (lf 99516339658901) (lf 99516339658901)) (node (lf 3154468903) (lf 12482723845) (lf 3154468903) (lf 3154468903)) (lf 13758931139) (lf 106993846205060452603936802)) (node (node (lf 981871590655615122) (lf 3449251) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11363446580124630417428) (lf 12214255633) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 12175256455500821782594) (lf 62129454243913)) (node (node (lf 1351717) (lf 3473719) (lf 1351717) (lf 1351717)) (node (lf 136901614280873) (lf 131953475846196) (lf 136901614280873) (lf 136901614280873)) (lf 14027448521) (lf 1062978719843958954))) (node (node (node (lf 647199) (lf 62129722499121) (lf 647199) (lf 647199)) (node (lf 8560118009301034107016) (lf 3342703) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 106115691372719) (lf 139654620758136) (lf 106115691372719) (lf 106115691372719)) (lf 16980353229)) (node (node (lf 100615582834835) (lf 139104060407996) (lf 100615582834835) (lf 100615582834835)) (node (lf 16040583343) (lf 16107044869) (lf 16040583343) (lf 16040583343)) (lf 98530627489893313900199942) (lf 13134550210374361710628)) (node (node (lf 14832345237) (lf 3293455) (lf 14832345237) (lf 14832345237)) (node (lf 34638441930791) (lf 15704342545) (lf 34638441930791) (lf 34638441930791)) (lf 5167996997) (lf 136904835916005)) (node (node (lf 99517413531813) (lf 3547567) (lf 99517413531813) (lf 99517413531813)) (node (lf 94905178124558541550665754) (lf 12886425658) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1605780) (lf 68726792429613)))) (node (node (node (node (lf 1597603) (lf 9298240007368015970476) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 3342673) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 68723570860085) (lf 17047224446) (lf 68723570860085) (lf 68723570860085)) (lf 5839069209)) (node (node (lf 1712273) (lf 811091) (lf 1712273) (lf 1712273)) (node (lf 1417261) (lf 3219847) (lf 1417261) (lf 1417261)) (lf 12953559217) (lf 17114587343)) (node (node (lf 101715094462613) (lf 2089213) (lf 101715094462613) (lf 101715094462613)) (node (lf 1466419) (lf 1572871) (lf 1466419) (lf 1466419)) (lf 44535120453641) (lf 13208337187768711561254)) (node (node (lf 106113677910173) (lf 3211559) (lf 106113677910173) (lf 106113677910173)) (node (lf 9076653869361651826838) (lf 128653061865496) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 5436465227) (lf 9150666052579048063144))) (node (node (node (lf 1122439) (lf 110620845065368920025317422) (lf 1122439) (lf 1122439)) (node (lf 1384489) (lf 3277149) (lf 1384489) (lf 1384489)) (node (lf 106115557138605) (lf 138552827412566) (lf 106115557138605) (lf 106115557138605)) (lf 104576584825608357357961242)) (node (node (lf 801725406134829203) (lf 16577781943) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 11879686309) (lf 1089543) (lf 11879686309) (lf 11879686309)) (lf 15235342531) (lf 1810593)) (node (node (lf 10404224882845128286226) (lf 2040001) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12550824099) (lf 16643981319) (lf 12550824099) (lf 12550824099)) (lf 936859236700815496) (lf 9076870068535266394310)) (node (node (lf 6644129827) (lf 3309873) (lf 6644129827) (lf 6644129827)) (node (lf 101717107974297) (lf 136350717116456) (lf 101717107974297) (lf 101717107974297)) (lf 14966972619) (lf 131407546245323))) (node (node (node (lf 9887797121271134814212) (lf 140203773452495) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 92919941079177) (lf 3424615) (lf 92919941079177) (lf 92919941079177)) (node (lf 69823216705591) (lf 131956831289446) (lf 69823216705591) (lf 69823216705591)) (lf 1567303803656044572)) (node (node (lf 6641530511650192507012) (lf 8523833403) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449468967) (lf 13422362629) (lf 7449468967) (lf 7449468967)) (lf 125907840344261) (lf 15369789603)) (node (node (lf 1946378261) (lf 3178761) (lf 1946378261) (lf 1946378261)) (node (lf 103915996995733) (lf 1572881) (lf 103915996995733) (lf 103915996995733)) (lf 129206509478091) (lf 57731273269289)) (node (node (lf 29140078370853) (lf 3391803) (lf 29140078370853) (lf 29140078370853)) (node (lf 136901614182553) (lf 102266795671606) (lf 136901614182553) (lf 136901614182553)) (lf 132505178579145) (lf 68727060930667))) (node (node (node (lf 1433745) (lf 13577312605488510795824) (lf 1433745) (lf 1433745)) (node (lf 10994736874783114616866) (lf 3457393) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 105015911309471) (lf 1826911)) (node (node (lf 118209782161559) (lf 1720444884832075838) (lf 118209782161559) (lf 118209782161559)) (node (lf 62125695672361) (lf 16912449541) (lf 62125695672361) (lf 62125695672361)) (lf 127007083520195) (lf 128108474425541)) (node (node (lf 2080595991) (lf 3490067) (lf 2080595991) (lf 2080595991)) (node (lf 11437260579666835947542) (lf 16643981329) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 6241787981) (lf 132506789404873)) (node (node (lf 6641602578041397330052) (lf 3227973) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 105016045559963) (lf 125356808634426) (lf 105016045559963) (lf 105016045559963)) (lf 6376054867) (lf 132507057873069)))) (node (node (node (node (lf 172037) (lf 62129856929895) (lf 172037) (lf 172037)) (node (lf 100617059377319) (lf 3473751) (lf 100617059377319) (lf 100617059377319)) (node (lf 68723570810909) (lf 126457259802696) (lf 68723570810909) (lf 68723570810909)) (lf 189121771929624)) (node (node (lf 3422724115) (lf 2023651) (lf 3422724115) (lf 3422724115)) (node (lf 7315234859) (lf 3441021) (lf 7315234859) (lf 7315234859)) (lf 4765294659) (lf 122610245099679)) (node (node (lf 6789122479188201341064) (lf 17114800321) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3557187603) (lf 14362001415) (lf 3557187603) (lf 3557187603)) (lf 7047094345) (lf 128108608643239)) (node (node (lf 106113677893785) (lf 3424553) (lf 106113677893785) (lf 106113677893785)) (node (lf 31339772813337) (lf 139648178307096) (lf 31339772813337) (lf 31339772813337)) (lf 5302214727) (lf 9150666052578913616040))) (node (node (node (lf 40134926082057) (lf 140203907735787) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786647049) (lf 3514795) (lf 26940786647049) (lf 26940786647049)) (node (lf 139101174472861) (lf 128657491050586) (lf 139101174472861) (lf 139101174472861)) (lf 122610379350219)) (node (node (lf 29139004497941) (lf 8121032761) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906218149) (lf 10200743941) (lf 15906218149) (lf 15906218149)) (lf 42336097181763) (lf 7181475939)) (node (node (lf 102814874558611) (lf 3187075) (lf 102814874558611) (lf 102814874558611)) (node (lf 33538930286643) (lf 17046683655) (lf 33538930286643) (lf 33538930286643)) (lf 1044949476249731208) (lf 9076870068535266164902)) (node (node (lf 12013838499) (lf 3391797) (lf 12013838499) (lf 12013838499)) (node (lf 136902151184567) (lf 102266661453876) (lf 136902151184567) (lf 136902151184567)) (lf 16040845519) (lf 130307900137643))) (node (node (node (lf 1417373) (lf 8855513644349823500462) (lf 1417373) (lf 1417373)) (node (lf 128104984289445) (lf 3359083) (lf 128104984289445) (lf 128104984289445)) (node (lf 69823216672799) (lf 131957099724906) (lf 69823216672799) (lf 69823216672799)) (lf 16980353243)) (node (node (lf 30238650343447) (lf 2072701) (lf 30238650343447) (lf 30238650343447)) (node (lf 11879702695) (lf 14630469637) (lf 11879702695) (lf 11879702695)) (lf 1630279) (lf 15772442819)) (node (node (lf 6241361941) (lf 3244301) (lf 6241361941) (lf 6241361941)) (node (lf 101716973625493) (lf 14362001425) (lf 101716973625493) (lf 101716973625493)) (lf 120410416439491) (lf 66527500738633)) (node (node (lf 88253503491431971867082756) (lf 3178813) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 9150418326558640242840) (lf 119858981978166) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 5839151171) (lf 68726792478797))) (node (node (node (lf 1695879) (lf 16175194345) (lf 1695879) (lf 1695879)) (node (lf 102816082665643) (lf 3391859) (lf 102816082665643) (lf 102816082665643)) (lf 140200551833775) (lf 69825364451407)) (node (node (lf 118209782210711) (lf 17114783983) (lf 118209782210711) (lf 118209782210711)) (node (lf 97318524526761) (lf 1105937) (lf 97318524526761) (lf 97318524526761)) (lf 118211393151171) (lf 130307766132933)) (node (node (lf 6375596055) (lf 3211543) (lf 6375596055) (lf 6375596055)) (node (lf 135802505339063) (lf 17046683665) (lf 135802505339063) (lf 135802505339063)) (lf 100344827939109294114947140) (lf 128108608430249)) (node (node (lf 8412526040113757855876) (lf 3227975) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 105015911276715) (lf 136351925076026) (lf 105015911276715) (lf 105015911276715)) (lf 52232641470535) (lf 139104127639757))))))
set_option maxRecDepth 524288 in
private def p2474796 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d14713c0f7024d338e5808abd0db6338a712ca19150d388e29e8b5c9c4320743894e1f904223d270ec6650c8d386e6cc86ec9bef0254048839b074e37da70cccd90dd9385e11487409c2b08a439e4e13922a2e02708c6e31149383e4168712992332445264e0d905a1c52705c4c50dd538262ef893e9c0f23343ed88e49c0b082c38b4e038fb624bc5be4e018d7e1f543ac86ea92832a5c4a0496992d201ca6ffc31906ed37f605f834c9bf71dfc5ae4df98efe1cda4adc95b00ad324e6498a8a9bef09b41118b509beb1dfc1d78b489be724845ba4cb588a2101a49fc93f196937c63ac8b74940b01cc41b896f147629b2224ca951409111e224805f088d0e060dd838106cd255646588e7153225545538c9c9bdf02cc0804ded877637ae111826c887b10fc21e4de98b1616243824de79092089c39c4de587760e426f1c7690ea2309427e8c589b8f14146e347638ec6378c5d4875d1839378e3b4875b175d1d8e3b18c4c9bc31b44384476398461d8c5da4ddf9bbe307c3b18bb09bbf1d243a58ba89bbb0f4c6edc1a5024d376621d83649baf13ec39b4dd583da00624e3c0d30245254e4e389531181374e26687089ba30c241374dcf843209aa6e6c21b0729372e43e8736940729e45014dc98d2213e43084dc7908e1cda6e2c2010e81370e35685ec9b8313642f94dbf8d76080439c4dbd89b217ba6ddc5ed0d5a18326dccdb511c536de1cd88c89b6b347c54c4db3824e1acc3064d279a4e0d4a6d8ca8d143928665548a189b5f33fc5244dad95ce34545714dab80e611844f5c96d14d627aa4f0ca9713c136a627487129b4f1b4c4524da583e61e1436987f30e0d35e62cd8d7892a7254c5494da3860a126a6d0c32b084a0d8a4b8ca3d129701cc4a589709b3f105c1f74d9d91461f2a6cdc4af0a11361641988f49ae30c641a74d5187722322086cd850216036455c801b15b6043469a8afb1aa2235c46588d511a62b3c57b8adf15d619940a581430bda035c4008d69886223ba086cadb1afe2bcc0868ad286e72014032410d81b234d457d861b15ae043449c8aef1ad222e445a8d7115962b9c1b98c890e9a208c543895514a62a9c38c88f509be19dc3054d698c1e35a427e882315cd268e4a989a2933f2a344cf4d999a3e29226cbcd9311cd345601180211a29365626c8704901720244054d93992227026c8c8231b1f1af43894d8d8d7a1c5a6c5c6bd10461d1438a4d5988ce35626c4c2230e71361e19884790811361630c8d839afe2bca6c0ca4b133935fe49b8ad29afb13f439b4d7b85d6021a6bcc59d11e935de4ef8422937f2a744df4d698c1e183427e867715ce35a447a4d758d121832525ca9d1495202e40580649ae722ac3064d71916a22ac5738af312722bbc691cc891046348a6b7c82d0e3535b63348d6b89aa17a24a7c94f151535a66908c88930b2a544c24d678f2634a26b2c1930915358e47c85a911ed261e54b89869ac31f8c3a28cfc9abf348447c4d5d905223d26adc955154e23e26acc3310725355e5478a590e29355626d806492a325444d04d538d36158c3274d519196235457b8adf0cbe353e344864a9a9b203c0324d35916234d26a5c9bd12aa2a9c47a4d498cee23d26a3c5030c2535164738d439512350654e8a9a9a7f123c1b14d3d8d2a183269dc46d194125364a68a549a7319dc3064d3786520ecc1c94d358d261832689cd13134134ce40e87389a6315943274d2f8cb6192a696c953138d10f621e80649a572a2454e89bf069d34a61e788c89a4f293c4e14d258cd617a2691c8f71a432a1c68fcaa9154d34763f18ae29a3733fc5434d1990f2345e5458a8d14e9345635e86ee9a2729e45474999950a2662688c3ed13ab25544ea4d0f86363436010801f069d342e27e860e9a13136429f4d0789fa1cf24ffca8513fd341626c870a9a07137c3894cd799ae26fa680c31b082e0d2a67fcaa914a533f635e86ec99f703342f64cf9886e019267bc2c704e927ce5028a9513e533d638487070b1e201c0324ce58b7a3392679c8590b7a021a678c28f0fa133be35f87d50f5533b641e87d099d722a44524ce98d7e1f6c3d44ce79532297e5548a5e99cb0bbc0434ce38dba0062670c587056a019266fc5870c9933761fd864a99b71b5c4524cd99496335e54e8a8894b329e452c4cd58696073c3854cd3916211f4353891099a310240c9864a999f052c3254ccd88d61022527c951149d332e07083769993082c1ba4cc7915e331636c88a4998710d44004cc1866e0ce400c4cbf8f961f44160858700c932f625e85ee997702e42f74cb985d607324b4c96912bb015c4a1c94312b932de40f8714996b24f40054cb38dbe15943e74cb18016015c49e8a9512b532be1ba8cad950e272655489c899571d643764ca9899e17a2653c4b10bd1200640087ff00c932962b18ca38d42191a650c32b084a102264fc8a31142321a64ec45711ed326e27e86089933083c1088c97801601cc4a08a9712d132564b480729927238c648c94f153d323e25984b10f9132361e08126991703dc3074c898e9a2302643c2230e7932163ac88c09907034c2f74c8183e61c2263fcbcb0e9a2f3a63ecbdb0c2a2f7263dcbd918f30e845e04c7798ea313c62c874518cd31d663a8c490e9a313263ac7470eb2315a639c027015a05940a6807500c9) (ReplayFast.packedGroup 6 0x230278ec8cd1e371f5c4724ee99dd221c278cce1f1b6a39d278bc8cb11c925064a0800a92870be402b8943136536766ce840693ef2a144fb4f1585960b241ba4f1381720d324faca9713e93c460de81fc823f010c08f459d8b3a21ea787c1c50386101a786c4df0e6d3c2e55388729e13010c0934f078562101a782c6b309353c0e10786c90e293c062ea86b893d72094413807313d6119277fc82d11e93bf614784069df722ac4644ef983e6368277bc4f50c113bd60cf81289de71a744884ef180863772777c5c30a6d397e3f188e494a7397c5294eed8bae223a775c8731dd32394773cd4114e53b9626b87049dc7103c2038167197d204e3e9887a86e7201c1b948119022018c4094ee1919a33ba4fdca9513f53b7e37686f30d82131a76ec22307213b6e190845707dd3b6664e8bd89daf08a41cc448780c2017c40a4485831e064c3064397890e0204242438f872e22841c74d89916e362276ac45f0d0a23e2769ce611939385636e88b71c293b4644a88991d3a23da338ccd7069519be337867100c93b3e24a848f07213b36030806308893b2e0c984889d931d1c4608d1b0e2d3b1e23880f3072529fe53f889c9d8b079c3834d7b807635ea761c027005617ba760c2b908893afe18d831917ad3af60c786129d771af435f8c5492cf2a544b34eb9896215a26d7c7131b5e1baa75bc027005617c275ac31b06953ace18c8cca9d6323343ed88e29d5f232c4714ead8e8a1baa755c331114929365468a4c9d3b3a745574ea987b22322753c8cb0fc6364473188e29d4b1b144168e3a9d4703341b249d193de274274eca590e253a6626f86089d2703dc5a84e8f91a623da746c7c7081d3a26411882116da1b645b84e79816a0532737c6d11ccf0ca44524e658cb60162718c65f00b138b645a8e8880b319ac02c4e298bce04826fdc8b5193537560ed834e9a7f025c0488b0100f214f429f84cb0a19330669088f4951739bc3064a57903a38b250ece3511e901667488b7d0d5a01645b4865116ca233c5458e9f16ea1f8c4718a9f151a295c04a80910eb228745b08e5916b22d4449288b91c622e043048b4509be0ebc6c88b490c362db46fd8dec943b01645b4809701262a2c74f8b7516fa19445b288cf0fc6238c54f8a8d143a0e6c04885dd0c2a18645ae8b45024e04a406c85e70a6e137c3028b590cf624945c04a8b95163a4254dc21d0e712a2e02c8b6916fa19445b288cf19263a824d0c8b519890166749866b00b201745b28b7d119e3a343568093012a01dc55e80790ca223c47478b7919822db473289a1169a38a44608a8915162a745468a9b155a238c4738b590fa6104449c8b7510c6208c73a88f716e2114436987c90936159c00a84b1096a17bc305811701ad26865bc86510d5a33045b68e6516fa025c0488abd160234fc44f88a111722d4472c88c115122a3c54e8a791536268447188e70fa610447338b5d09b214dc2f7870b09ea03346ea4e6796da1ab47338e790bce034c3858b45039e07cc5a4820b007e093273cc5ef0e020da2733cb6d157a2c0474c87050e0e182c26981cf03e607b45a48019041603c4126803f168939963a187531cc934fe6608b7911e22df458080790c12183469f893b1cce14243c18d089a7f24e45ba8d3f1ccf12bc27a85ef16ba034c74e4d3f96da2af458080790a12136468485ef0f1603340698e79169200645a283b3065207b41d78363191210446a24cc196f22df445a86090c1a13f42818b5d198234fc5a64cc1916a18242818cc1153e2a345458e291cce3a8674f8b749c5339647148b5099832af45808e6916b22d5449c8cc116ea369c73a8b709a7f34fc74fc93916b134fe5bc88f1127622d455e8b011d3e3a8407e8329003208a40f68d3f07213a8604980911cf204a474e4e9f87923a7630d8b449d3711441c84e99960201e46848d9b0e093a5e1958da69d2b1dbc39c4e8d9d1a3a4e7398b809d1b3a34748cb791d1f24dc5ac4e8d8cd62d945be88cf16c219ec74688f11a123a3c3a187870f161e0c47a8b79169224ec5568a8d1516230473583ab16993a3e68487710f062db44118b749d1b18545ae4e8b9a422302744c5030c113a1e557887914ef29e453b4e8591621822741c6d103e61dcc3844e818faa39fe35f86ec92d725ac0394e7d8eda1c1273dce3706ed37de1d78df7169139e603a8b0101a603340804e7786562292733c8c11912399c3b28b6d16c2326c5ae4e75919a1f5c4714e73924a2d62738ca89191132ee0e78cbb069d39be06c83769cdb1f8c3754e6b8126024430c8b4501a60f240944e6991a2105c4734e67990a230430a8b690e8639965ae8d09812e02446844c93990a1f8c6494e058d7a3812731ccff153139864388aa7954e397e5548a709cbb218c3e44e5b8656102272cc09301220e6c1d083a7169a2d1472bc0d3025139566da88e69ca736d447a4e5199262302727c81f1c9b1b143894e4b8662101a710c4df1c4132f605c8cbc9c9303341b44e4787b6034c1f04e4583b633f2721c7c3081d390611c88729c3f234c70f4e3f8fa61baa71ec4fd0ef614f271dc20b0e292536105889d0e2a253453f4e3986ea38de55689cd951a273271acaad1c672a3452b4e3181260244717c0f7077a049a714c09301220e6c1d68e289c5b208c4108b6d16e238ae36c87c89c53)) (q (ReplayFast.packedGroup 6 0xba417681cc9ecb089c3a04f63851e3cbc3e54f619e5e1f227afc0850b6e3d763e88a8d05213d6e46888cd17f53d662dd85b709753d5e01e80390c1d3d562dd850c9ea7233c4668c3e9c1b1b147064f4f9e9e2fba7a8c45717b13d3e6398bd89e8b3d147a6cc650fb6314a7a5c81f0f513d166328d9118a53c4675d8ed78fb61baa702ca431462364635f86ea961b2c3462f87db189931ce22b88f89683314c5dd8c5d1c0a2fb259ec6e116730cb44524b3590fe22143e44b3191a2232c6014b2d8dbe2292594c4d50a6d2c96265853696431b6c39b4b1d8eba1d9c6274b19865a22940e08362962b0d941b5832d03f12c460488048961b1f5c3f18c4a96132bd45bc8064960b1b4c26985650be21f24546864d0ff631ca580cbb717fe2f4456e8c4e956f2f8455b8bbc95ff005c0e485670fa100ae01584d315b12bf62f7816f0bd12bc619788a495db03f41c94ae9919e23445fa4ae58962133c5604ae191a239a447187e317912b7620b88d10fc62adc6c988e495b30cec01c803b071d2b463268ac100c20532566c03d00761d02564ca0d0e2e180e301837895831f24546881a957b1c2c542c1bd15092aee3b388c0956f076c6804ab586ce0d9415e81f8955315942ae863f09ba17a254ec77b11912a5e2b284ba952b1e1c4644a8d8f920ad43e84a85856207da541c1d919f92a063a28d9080332bc400c4a7f95ba2a0253ecad514fd29e65668a7c94d72be453c4a4795ea29aa522cafd148d290e5768a4494832b645214a3f9592290251dcac1147d28d65748a3a94632b9451a4a2d958a28c2515cad11459289e5708a2a944b22dc76b49ed957a289a01bcabb144900960128036805b2adc016401b803627b2014c0291e21021e16e8f44809300940244045804a0112023c025008d0076045802f003900460088086801f003c043400d801a021a00ccb3500312a06590801894ff2c6400c4a7d9622006253ccb3d003129ae59c8018948f2d0400c4a4596620062521cb1d003129065868018947f2c1400c4a3b965a006251acb29003128c65848018945b2c5400c4a2b964a0062513cb010031289657f801880fb01f400c407b80f6006201ec03d003100ee01d8018806f00dc00c402d805a00624f6cab5003101fe03f8018807300e400c405793da015a005c9ed001526e64f689b880e728ec03949479476251a510ca3b144d282651d8a0892eb29ac4ba496194d625824a4ca6b12910c9e5428326928b2a144a24a11950a28924c9ca8513252606542898092f72a144bd4959950a2562367ca970d9d283e54b8a34940f2a5c50349a7952e269a4c8ca97132125e654b897893172a544c549e7952a279a4d2ca9513492276546889c941b2a7453f40a9953a02a24f8ca9d1459275e54e89d6935b2aa44d649ef955228aa156c9ef055925be4f7896e93bb27bc4ee4973947e25ca256ca3f095925b651f896c937728fc51849af947e28822d5ca790b5515fe53c857e85b729e416d41b994f206e244eca81113926b653e889c931b2a0c44e46cf94861b3a4c5ca410d9d25de52386ce92eb291436745ab942216aa2bfca0d0afd25ce507857e895b27c4256432793760c9a16dc9af05b50ab64d682ac8373262c0dc496f931a06e2054c973015125b64bb80a892cb25d4054407392de01ca4b0c96d00e5015e4b2805692bf257c02b494992c2015a005c9490015251e4a3800a928b25140054f498e9a2dd457887430eaa2ed40f987531846136438486d5166a1b5c00c80cd0be2228c1b481710e1a0b042c8806499e31b846784ea78e8a3a9a4f5c82313d536be35e8dae993300cc64c493d804224f2764c6bd1d910e0619983809adf1b146b74ed786663b5a7a1c3d71e113b7645b8f429d8f22dc76e4e6f877a3b1a722c8b71cdd379e3a58e449bc71b746f34cf38ece378a676c03d19e503a601880e885f7023417d4c9d8db233b217ec08d05f9030600f80c08b93235c64e42f9811a0be20efc02103bd078601081e081cf00c407340eb806203aa10ac0330429084e0198212842f00cc10b44ef806a13ba278c03509e1131e01184c68083023c2e4401d803a01027a3c8cb11ed33a64668ce89e230ac47884485915612127a2c0951e893be61e38ef89b3700f46cd4def807237ba2edc8b51a15143601e850c8a0f00f4283450b807a142a284c03d0a11012601b804881af025c2ed4027804e035a188c09506210c3e04a830e862b025418a41a78126069a022c0370089011e01b804699ef0a6467b4ce5807a3392080c0390201040e01c8102820f00e4083410580720412119c03b046508b601d822c821300e40844313812a0c4a0ffc02903fd08c601d8230846b00ec11a422f807608ba26ec02b09b907f601481fc83f300a40fc41fb805207ea0fbc02903ed3ae62c18eb8927b1af436386c90016078449e8a95131d3d1615783129e870cc476e4f4180c6113a79fc5630c8d3cf628287408a2314444384f3b8ac61b6442787c89e731e244644a6594f2299279bc6770d713cd602181289b8f22d46e34d7d916a35f24e0ca8d13813cce45a88a494c32a745304f31831a1022797c7f50fee0192796c287080d259e4b380729e570ad41494e4d89d23932794c41f11cd3c9e16c82d706e93c9605f841f06993c8e0af834c9e4316d43e4496380ae28ec4b14f1f929e) (ReplayFast.packedGroup 6 0x20ac17a8e86a0f30ccc83c50d3883243463f588e49c83362c3f18e4119f93a1e74388f6a19f1b241028714a11f1b643fc8771211e1f2a866c5e9219712c4864c58309b9431e4fa895d03b23b7a7f6c89f1fd9414e3b890529fff073c7ff50c5817217c2861c6bd18b932ee26c8cbb1fc94306165824ea17f19942f650bd81a217b23d2c1b70f4940fe18d86510c5617b41f780b9207d422e4e0834ca087258c4d584170636410a015c6d30bda17a445280c7066600aa270c45908b6105c18d83a920663c94680834d20b640f44af81d1017617144a284e12115419664a882120c942ee2c1864c95a32ed456288f51c3e20744118bb317621b64452833506662b4456c4d939b2639a2854cd930699410e6809043215142e641984e71d3a361285bcbdd186230b445686d3114a0cd41998a7f00562af465950b585ee1fac43950b3803e00841a850b18e861d4485388c8a15f1da4438506fa0de2e62856d00117cd42ae6d886049ffb09c440e882b04ee26ac4b18b6f1ffa2daa854c3f103a209da853c8a9115a2f8a852c7ed098d428e05c9046a1433e045ec44f1895213c284fc335066629f284ec8a9153940ce1d48dfd1f662572209c31b082640ca84dc4110699426646b8b8b20e23b6284bc5ed20ee192a582c5b50ad12b46582856515a241f683e8646a12b13643c190938fe61c12848cd431cd1423e5428706a11b1db436888030e0d422e4ae895b192a24fc41485490b55422663086bf189d32b665688c08fb3171c3ec8870a10f0ccc842c6e11149420e31b85710c7942062788604a0ff154431e507d831a193283dc22b0e8141e61128390a0ef05940568026a0eb05942f84cf399e6182275bc6651d6e17a42f6864b0c8e02e40b280ad029a12c42c1834d010601d42088569100223ba834c31b20d141ce45a860ca0e34004603506f97ce4004619506d8ee235f2835c7f911dd41a620a8f22a0cf3254832c9a704ed418e13b83f2a0c309dc0d9824c9bfb0c6c20a8dfca0bf2a3c52c8718a0bb0fc413887ca9f3720ac7cd505b88b6116464a50598fde2a0a7d5c3211f553e2654f8a9913de18dc31a813507d6168c7c4889c969b2d340068011001e28fa82bc5450c6941566a08e68a0a71b446ca505189b23782827c9d7014141361de904b81ee22e41c950498e861c1a0bbc177014604e2823c6510bd9411635e874b0ddd410e0bc9026a0830c6c7ec40a1813a02841f88a0d05a21e92688c31b082e39a4472857d1a2240f40ad815f07de40fe1a689c113b140f632b8949146d25d62be831b082e195c5198a39146e261402b8fb3053e1f844de8d2d07e22a4c09c88c1000a001c053875512ea26b281dc00f145940e60e68081046540de0078a469a230c6c688497b92f6030281acc9111c91e9e4b087a712fa0014060503383ae0d42818c8b901ee0e4c307838f06660cd42f484af007540be5bc8af5189e17b43698b0501a2031c2f487cb148e136c14280648f4b1e9413b502d89b21c323d3c961192a25f47f480c10142027444e87a707e140ae26c85e899630744658502989a617a2813c31b1f660d344a4809d131204e2688cfb3053e34444de50258f4e09da811ca591319408613b83f0a03f22a43a0501d8d7e2f3280dcbcf10462f2a80ccbcd10422f3a80bc7771af9405636186c11281404e36182169f5b082c7d688f6a023070c148500f93962aac1bb88f91a73036469c500d935a2924376500b949e1bb2804c333066a2912685c8b701ee342a803c2290a0a3faa802c08b011a0942801c2cd05ae09227c8c3771e4e3e44074500191723efa7ffc4bd0e153ff636c87ca9ff7208c6064ff998163f2c3c0882318213fde626882118953fd66078ff3904230427f8c6bf18610906438824110ed3fbe3708fed850a1f2a7f5c011001a00ea3d9c7ab0ae61eca7f4c987134e09dc1f88fe7813a04e27f0c6d10fe63f827f2c6d30ffa1c2a7f1c6d11fc31db43834fdf83b61d844a98eb49fbb292c7edc1db0de53f661a680b90bd93f5e2db8eb89fab1b1c3648c969fa720f439b4fd1904217227e7c3ab1f670c6c7d94fcd904617227e5cc0b0ede30327e4c0f702453f1e7de8a0d1f8b17944a24c8b9172322a7e1cb6b165625a27e0c76b183932f652589bf0dde32f41a74fbf81ee18327dec6cb04e7178c50641b994b20c6c3628a0d0bca178c7de8715105e25ac4a2827303a206e27dec209040a325a7ddc82d198333044604fb9839e1c1a7dbc7090e0a0afc0fb4fb581ee0e4a7d9c41303ae0d2a7d8c251049e06ac10b4faf8bca178c0998c969f5b38dc7c04fab88ae0dda7d4c6c5105a3e9e5068fa5955623d27d1c5bd0a0d3e86368876f11521cda7cfc4d309753e7636887049f370bd443c4f9988b611644b44f97826a32c24bdc97b12bd3e56051863c96cb2d94008800d001e289a7c9c31b14193e2e7c581369f2326044b54f8f866608ba7c6ca0d15553e263608f889f17261c64a4f898d86325a7c3cba707562f027c2cf85074a0eac5de4f8597420e845d14f8391ae3d3a7c0c32106e93dfe14087cc9efb16c42dd853c9ef73d5c25b860e9ef32e9c3ae8c109eef0a3c7714f7581aa10e41b24f739ee62e8c1d78b869ee70e9c1d28b829ee32f943ed8be09edf06340a74f6d875e00fc1284f6b98a61d845dd4f6986e6019426d870a9ecf))) (q (q (ReplayFast.packedGroup 6 0x39a454f8a99113a27bc36784ab0c6943fe32986551f312c261d5839d17d20ea45cd839b21da196c05c80d1018e17a41a881cf03b6313c86b84d309b6291c58486d721fe2aac6a088e50fa61f5c3838c610f3a440e45b802aa1ff313c47a8e1f103a31843fe902e89c3417427050fb953227bc31a509193ba2a9282ec41711ae0c6c1f289bd1a5a275468f8aa5152623e447a8e1f1cd223948698abb103a20a463087d30fd22bcc59b8b7716021b4c7cc815b20b9138620b88d706360d3405c90ed09c223e4712caab13b7350487d44e18636105c1a680b91a0207447d98d0d11ae0f944ed8aad15562abc4a78d41157639a44728b3716ee2c04621865120d2194c2f9895b129213644d2897d184a413c27080c093b7116422b8d0103a23ecc18d8417069a2b7446b88f51c3e208c41490ff212217744ed8997042e440c82d803500622cdc3028e251575440e045808d16ee44063b38abb1a26093a4edc979134e09dc87c83f113b2276c44e89bb0d9e12ac31e50f9826a04bc06050919a0207447d9831b082e0d3462190f9157641a484850ff91ae23d44148e1f08b2116c68081d11f660c6c20b834d1a1a3c9405d90f90bba43fc54f8a99129e27bc55d8b3716ee25ac7cc89450ca6415a87fc31b082e0d3487ec0b921f7411c73450f988b2116c46b8c4316462d8c55d905b1512275c7f450f7a1ee319a7e4c3bd1f9143de1d584171fbe313418d90f71e3f0d3405c85ed0bde194426c8e6918462a7c3b58f1ea1ef0eac6968aa5152639a446086510ed640ac61150f1926e43c287ac52521e712bc26e50ed8cb617b24b8c75d1d011a1e4b88686837306e487690f192523052877c4b50b6a141a876c93703713a060ed8e80a1d723d470f882318a906e60dc8ba7037224c45dc50e98d2a1a447f550e79c0243966cc8e1ea1c7293c4c650e1805e00cc59381db0499437e047808d10f1436646b845921ab20ac47b4d4d901a3532850d00503b62d9a847c3a9073a2e6c7178be8a0e32934376506d8cd617b2717c1a51c5d255e4ab801ca0c71b1450650618082015c50b50139556387a545c7d50dd51056368906c837306e420a893b1d6e404c6089061182619dc46b831b15762a2454389c91a3e418c47b8c051716208c6068615180e22d48008a8b17b1418e33b8f511716423c83850619c4e304a809ceb711ae0f946088c1315aa2d646028abb1c4e2a1c5c58d1f11f223d470f8f4f08a220744118c0f181a22dc8098615180e03dc281909f073208ac3068695200d404e45b86d90e821cdc11582290f3e1fe43e58291056619ac8354e278c36301220acb1111ae0c6c4988b3b16f631b46349013184e0eac5448a87137e275c4e48d1f1f66105430d8b9d034a389c61b8e2f17d6115c1bb8f810b92080c6b1817f05ae20840398f911356028c8314e278c2a309a308c65b0c8e1ae42b1855d01ad10568098a871a3e309c6368b1111ae31cc5f5861b173a06941de84151c4e30da20acc270c2a31b20dcc415037224ec6088eb70c2234b454990d89d6f0eac60946119822418486a867711ae3adc86f881d1042208c86c8a8713922e2c6078c0d180e1b6445a84fd0e82184410080f72141437e47b8aad129e436655d8c12a1ab19dc7a88c1317160eac3b3907111822a24847c9bf1d6f19dc18d83e50cf63ada830cc110752418484790d51182304a86ac3a90cee235c18d8a89150e292c4df8d1f1a1a358c47b882b21b21a0486d8b57162e302c64a90d5206543766068dfb180d436e335902aa1b30ea418d83e51d6f3adc604508f8ece304a830c3a90cee3d44609876711822a3c52c8619180e22e43358dfb0c12303481584df1502302a7e7c67b21ae31020dcc67711ae24c46368c6920260eac3b38a89151e2a1c4df89d712a2272468f81b91ac623dc40e8821104620ac6318c5b0db2423c5ce8fcf186e22d427e87410c22080407b8f8117d53f3e7e783ab16f62cec33b850f11ae0c6c342867b12d632546228959134e007432d90d70c96314409581db20c20fca847c6770c3232ee6fd8c36837329dc33b845717d606e45ce8cbb200230da65dc45717d62e741de81a511e611443b383ab0cee19ec622865b21ae1ae462885c31fbe2be643c8411147b0bcc24d41b988b2116c4df8fcf14b2292c3b383ab16fa2bdc57c8b7b1676235c18d8dfd211e316c86c905b12963e6451e856d21aa314430c86870372318c26c8cbb15fa019286cc67f0b4a311454090d718a1423e22b8beb0cee22dc30c908ea1af196c815508f993630da20ac8d7082a23e4556894f202624c460983ab211d105620a8aad129e404c4988c131f0e423e55d8c10a02731b463483ab1575105622c845708b6143c46b831b11ea207486b8c1518263e1c6088ad316ae2c5c3b38e1f104620a44608c0f181a416c4b58a89151e423c4ac8999149626fc4a88c0b1f9e076c7ef84151f3243543f2801d0dda404c12650d791ae23d440e845908ae116c228850f063624c459d8b7b18da31a45f583ab0ece387c41188291182318c62d905b12d62a2454786d9116e25644cc89bf12a2435c5ce801d034a0ef47d882f3093610447ef834d18a202e43b881230e721cdc077822909ee29aa86bc9bf14961d9c1d58af716f62cec18d903321aa314430c906d186d43560ed87e5069e1bb405d90149d0f) (ReplayFast.packedGroup 6 0x1d740ed86ed0d82225c7ed89c106360d448598a9913de27545508a77192a16ac4bc8a071f1243e42bd907e8b5729343ae81db0dda1b043618fdb13820c6c1a890b3133e32544b589f5202a266405e82170f4e015417b84c710f614741254243821e0e6c22c8457082e235c18d8e6911ca434c3f487e30fae21a46bf84130486195487f896312b620a44d588f52162055c5568aab1c66275c867827707e2152609a862f127e1b1c44e424388ae235c20b88e50fc61f5c3f490d31cd2043c22c845b048512a649b8c0a8487104c6bf88690736235c18d903d02be056c8588157104623d45568aab138238cc4eb8351219e0fc4121906682af429c1cd8156848708f40e88243075222f446b831b105223d45558aaf13ae29dc1f8887904ee17144d58a210c45055e46489371f95043e22c845b082e235c18d88691afe104c0878a9f153227044ea89ef1a3e34041a68fb311ea387c0e88829192a269c13b83f102ae02744ae8fe91282194c7d79056882724dc5ab410f91ae105c47287d70fd239a486984571afe21a422c831b08263e644a4895f12c620a44be8999135623d45568aab155e267c4e089d71a020d3482181d1209e251406085e30a92227425486c70b56085c436886f021e093a434c937162d104e22c845708b6235c18d906902b6270c4de895113aa347c1f888f5104620a4434886712e609dc4d589a9082601ca4b9c1d103660922270c937182101260dc804909c225cc33b8a1115660ea41ce8b9b17d228dc33d9001186928de27089730cee105c46b831b188628dc54c89d507de04ac6974a3798863adc20b88d71cd2239432887e30fae313c51b8c6095672844270897316ee2cdc579841711ae0c6c57a867f0d02277454f8a991382275468f8d011f660fb486c88f703a241924eec6810cfe105c46b831b1cd2434c31586530caa0fbc4ae89dd192a2acc86c4af589c225cc20b831b18862bd454f89c116030d3405c90ec95eb13844b98b7715e6235c6884a1189c225cc33b845717d228441d48b9b200230d433d84e112e60ea45cd8af5154229dc60981a511e619dc5808c42848b21c412288769603196c35c85c31602313c58e8b098fc621c2580ca3721ae318461287d7215d2bd65bb8b3715e6105c46b8e6911ca434c3f187d718c233cc57a8c4e942313844b98b77166e2bcc20b88d707ca2c045088d2d154a39a447290d30fae2c24679cc430cfe43fa584cc6115eb19446098677146f17b432590d720ee06943084a1192e6115c5f488f316ee2cdc33b841706360d3405c8a11154229dc51b867f0cf6416c61a88b916ee2bcc8008cf3173617bc81984d90fd230942e38870946f0c6c1a680b921da310a508cfb316ee2cdc579841711ae39a447290690fd2276e4a48f99146e19fc32b4973882e235c18d83ab0ece2aec5448a8f150e35044df89d714ee347c73488e521a642cc1a590d920d21f4c3f487d703a225cc1f688f710463ff24b9d0690636105c85988d711e6437c4ad9043134a18ac81046cf9512350473488d7082e23942be89bf075641a44eb8fdf08b63e6433f897489c3319c1d58b7315de105c46b831b09c21b3c4de8d2d13aa2a941f78e690c563442367cc670756105c7ef8c4d06363c7a270c3ab082e3f7c626867708ae2f9c2708d2d152623043b587551846315c7e788b7193630ca270c3ab0636105c1a680b908ae3f7c626867721da310433d906f0bde136425fc61b184501260dc804911ae3adc608905d18262d5c55d8a871a3e23e427088f4814306947e440498372105c46b831b21ee028425f88f9155a2aac4cf89c1129e35044eb8e6911ca434c1f683ef0fa61fa43f187d70d9e0eac1d4839d16f230d46278c6117362fa484786d3034a01247e480b906a2073c68246cf82b60c6c20b90b311ae0f94680834d1576073c0e88b77160231844ae895b12921b4c50a89a512fa1c1c13b874300da01c417a8e87059e409c020824f007e43e225fc45108ae12fc1cd83ab07522bd45bc8c3517d22e6c84788b901ee01241c9838f06660cd430784f5007512fe20b831b20ba0d3405c8e250636105c82e834d0172235c47a84bf16ee2aec4ed8a88897f20a4411881d0636105c1a680b91a020744686845711ae0f942708b37160230d45f48c5920b610545888c251c5e2e6c05d903312821fa42e384bf21da23942f68c43154619442a2897289c320a44118fb30636343422c8457082e235c3b38abb15122a3c6a089511cd2239483487e910d2257c7cc8413933200bc7d840a1837243dc20b88d7063613841d583a9073a2bcc59b8b771736069405088f9155a2aac6a089d71cd2239486983ed07de1fa40ad895d12b625fc81e8db10bba04cc09a889d01ce06dc30284a9127d028627083ab07522e6c5bb8b3715e6105c46b83e5014226f46968d1f154a23d470f8e6911ca434c40e882918c219443e987e321fe40bc62140a188a213841d583a917362ddc59b8b7915e60e6c20b88d706360f945848c430bba104c5568aab155e22746a089d714ee1aec73488e521a6194c32a87d30fc643fc4ad8949189e20a44d2897d0d9e0d44060800501411b3e0e78243047a1c2c43c84d90b8a3092209c5dd08b2116c46b88f51c3e208c414896b1422104c05c81290092143c3114413a0b6105c46b831b08260d440e881db21fe)) (q (ReplayFast.packedGroup 6 0x13140b08ab312ba288a568c7450d7a1f8c86f8a7514e629346a086eb11c612f4562c6510bd12ace41187450fc60b541658d8b14a621ca549c9c9135a0ddc1ba86c701b6037c64c4a678312040251bc6db0dba290a511c5a51443060464a4a1186ee0b541bc49dd84460f0c13549db8bda17bc0b88d5492f33dd467c49758f16010c29d49738d8a32da437c8a31eb9219e3b088c08fe3003c00880388f4719fc6c246cf87563f7a254c83d0e710a6e14d841708b600ac43288d70fe23adc56a8b5916ae2c5c6098ad31fbe302c4338c050f4e1dac5448a871a8226fc4eb8d1f1cd223946808fb320d225d487f87d30f46073c36790b90951219e3c184d9205619443368e6906e62a7c38689c1039e34023f8c93900551e9e3b588c08f4715f446b896313b6299c47a87a30fe1188e30785bb1b35187e30d86171869187625e85e88c23136c73e457f8cfe23d22a4c67b185915160d283bd025112a67f18c0c894702ac013429b805606e649689391829055e335865b188900ae0dc8049176a00ac0ab41d199ae0d320abc157036f2edc49b8ba6836306b414d827682af2c1c5618b47082e235c18d815711f2436447b8d630cee128c4118a89176206c454f8a99138227541f683ef025605ec4b58993036e3e141d688b717063efc5d5867b1a5e2eb20dbcc85069606b414d81e083632c1c5618b47082e235c47289dd0fc6219c5d68baf1182435c7c38f85075a07445c14157882e0c6c5568aab138235044eb8e6911ca434c1f683ef0fd21f8c0ad894912c640f44be89950c5e22740db81e106960d441d690f880572e9c49b8bb7005623cc33b8ba708ae2e8c5da841711ae055c1d68b8320022eac33d8bad034a2ed432d86b90b8606c44728aa114ee074443890d704831d645d741b1976a1f8c3eb8baf1766435c3084157882e0c6c0ab8b0715862d1c20b88d71cd2239486987e90fc6276c5d790690caa34b45d68a9321ae23043b28ba8821f1a2480040e783620782015cbb7176a043c1d68b8307362e9c22b8ba308b2116c2288b0715862d1c46f88d707ca00ac54f8a99149a347c47a8e1f104620a45d98bb1129628a40e8850f01ce2ebc3ac861f095209045d685dd1f11090632d824089532ed45d787e3160e2d1c46b88f51052416c4fa84571746114456188df07ca19441208bad21fe194c0ee8ede84832ed447a8823176222dc56840e7958a2d2407390530cda19a43fe806483a32c445d48e2f0c2a2eaa073cac5206240ac5d58615175100ae5db8bb5021e0eb45c1839b08ae2e8c2288ac5082e235c18d83e51cd2239486986510fa61fa43f187d7175e2ecc0e888f5155a40c45d580e7138200aa073c8d711ea2abc53b8aab13e22ab46d8845908ae116c5838ac3168e19544ae897f13660be487f85dd117e21e42cc85970c0a18f409a80e680571b4c3288ac3168e2eb481e802b21ae057c45b879d1f720d420e8c65108ae2e8c22883e51046440c5d8410f882e0c6c0878157953e27044a7834b1182322464281cf0e861d945d88baf20a22ea2087cb0715862d1c20b88d7063639a447290d30fa61f8c3eb8baf17661b4c08788f5155a27044a7834b1182073c824410f8fd220a44338f991182335c83440498372012408784e10482055c1cd839d1afe104c434841711ae0c6c2518aab21b223dc6b181d103b61d743f188e5153e2a6452689c113aa1bb41a883ed07de06dc360817b013a325a251c41711ae0c6c6a089d71cd2239486989dd07de1fa4122c15b2079074641190a7126e3fe446441579afe104c20b88d7063609140ab8a9f153227044ea8d1f1a023ecc1f683ef21b223dc0e8817b104209dc4d5886900e5091646b867f1ac636d4688424189c2043c120841310d223cc20b88d70636128c0ed875d0fc623947758a9f15422a6417b8a4d138229dc68f86ed1fb642cc1a882451af215d482d895d017a4052251c45707520e6c4798677082e235c18d8549216212a454f8a991382347c2a2867b0b5643b432d80b906a208f42518eea8953105c46b8e6911ca1944251c7d7126e11441f28c0b1ea2303c456802a8483043c479845908b6138433b88bd082e235c18d8add1afe21a420984a9153e2a8454c89c114ee347c680834d03a202e487682410b5619fc33d905b12ce288c2a290330fd2128a2a2c9372131128e05d89410a8a178c44e861d0946171c2bf45ab926e3022120cfb31a0223cc83489db0fd215dc12044a9882621a46bf84590cee105c46b831b1cd2239486986510fa61fa43eb89db02aa1954834815b137a27541f884a90d06416c4d38277036e17dc4d64549926e2e2a254c45708a20f9425488ab0bda35cc05580271f7e24dc7a844a9980e30ac5ee83bf216d055e20b88d71cd240fc688410f882e235c18d84e1021e23e45568aab155e27046a089d714ee42cc73488e521a60fb41f787d30fd21f8c3eb841309520e74434815b0826256c71988d70636055c81e87511046433c2a444a993820c6c20b834d1a0207440e7815b2166267c46b894912c625744be89ab142a09dc036807110560bd416790270c5e43e444e86bb09521d0c43c824f007e0102254c7070951090e3f1887a821f138412188d71532347c47a88291046387c5508a77021e0ea422c845708b6105c0ab875d0fc621a42d5808f011a21ea2d5ca9f149a) (ReplayFast.packedGroup 6 0x45de47188e70fd2106c4ad4ab1879e0f4402249bb93762ac28bac85110aa2f8c24f8beca2e716440b880649f8b178c7e24f8b8c7a18d40bc815b1f1545c62f8870306d145be11087389c171fb4705516d882e107423089e712b545ae5a8800f001a004453c5169865e1b64450832d159a0ca4195886f0b0e12c425a87370e8208b474191678ef2206a8b2c02300421bca8b1cc8519b238026e2c4570b920dd440e8dc49fbf3f7c3255157968a003c008800d14753b0e0b680269be324546f849799d8625e27d9cec31f6543a676190e88fe33b0c3f84d4d9d8635327e9cec31fa52bd67618af493b73b0c4ed50319d8640c2803cec3200d3fae7618fea9ed33b0c7b44f639d863d8a7bbcec31eed01f6761807c9ec33b0c7b0407b9d8601ea01ccec300712b667618ad880ff3b0c03f403b9d8600ea7abcec31ead00f6761803c959b3b0c5664f7b9d863dea1b9cec306e519be761866e9dc73b0c7714f2f9d863cba405cec3101510f6761843c99c33b0c6704cf59d8633d2032cec300c932fe7618cbe90033b0c4004cc39d86330a74dc17102d2102a401c39d1d3510ae2c784dc805b3b0c4018a31085627b48ab880b100224a40168a46a2af3b0c8ab88a11eae29fc2f680d1147618644948a4690073b0c8ab842b00fe27b44018d4d101a40ac06b85ed22c605ac35c51639d8601fc21587f9101a15a44f68d4d22ae228403d8f570bda059432689170d51458630a8a40a2bf235433d88f4805b00b448b8a44a2bb186451d515791d610ae33588ef085629f282ec5830acd3f1e159905c9ddf0ae4189442b9d8610ec247849508562b6267bc167029932d6158829094433b0c8ab467187420c6433888c0864b166c510402d8032290c41088d30fa600b401b801b0dca1afc3ac88111dde387c47b8181196a23047438a89151e35e45258a6114ee1bb437587a919de21cc0d6857509420b444a58073192a25ac50589ab1282153c67b83251f8d32d67618a4311a6208447b8451007600e41cd838f14f2115c1d08a2b14fa28fc195842b19693bbe7618759007a00945568aaf149a29dc3758871097a146c777515b8db222dc3a051598db222bc3a05157903a208c5668a34a2ab0d941b483cf03f1454e36c9151916a1d0265acec300fa290c7958cb51d1d453e0d98214a29b1b6441e873aa29708248018714a2930eec2338edca28f075418e834ea28b0eec1c74d939b2634028a1c6d910a2410a8a0c189020544fe33d8e1ea27b1de46c4513b8d0223e289cc0ff073144de20f80bf06a544d63418d84a267127c00c5131905a3a3a897c4c10d821bba896c8d50cf623e2777ceef148127763be89dca257088c763912704c944a632385bf0f91449e1708312a24b0ef4891c0f71ab14486175822e94a7294c43c511f877a069424d511d91a2239288dc19d0d7144664cb8212936b26644da5063919a418a88bc28d081d44564c981e0a2271694389511193320852887c2ef09154436146847b081d32c60eb8cb0a217208474751098efa2322883c8f91ac61a1a882d0a911c9440e1168740a1ef168c31e50e388be0ddc0bf88f8a1a31fb47ed857b11c5431e04e8136a173107486850b788be037c1bb49e3884625244f150b38942153a858c94913c61082857c6a30c8d42663898a59151e3222847c8c120ff26b45434d5784160e946ab8abaa0df21c428a8712a0cf10942035065873609924a6c81f0d8a253282ec3f90521415e1109051860a0bc2827c21f08de0e3a824c45d1e4e23da821c28d0f95405e41e9016a07f176429f50338ec2076c70cce19118140be0c9818d0815409e36086c3127d40862748e4e9ffb247c53e4ff98fc600627f4c9ad15313f7e2db864c9cff077473f4fd38ffa1fec0324fcf84161b1c1bc80e312893f2606983649f7f018402f88189f7313ac2768c969f67110422180649f63050c3264faf8bb214f27c4c4af0a193d760708b9e9e3f0ad42064eb79142102420782b3089d3a9e20482b3081d3a6e18c87450d7a379c1058a4919fe272438a837906ea05f44f54e8790e2345c4604e7d83061ae2167c2cf036609d2720c1f30e0d389635d8d7f8c3a1baa6aaca4b14e5344602090c71429341652689c119f31bb444c834a955343b432d90770c962aa43264cf388f2101a66bc56f098d32de87186ea95eb07cc3fe87fb06c60d9c0b6806495bb1b0c18e889c95a3080474d4ab38db23f4a511c41d0fde2392288c6c3063a283224fc8cb0fc61af43a28823144623dc47a81811566127c3898daf1d4e295471980230af6292c6a08a7519fa239486f887110e60584153896312b635e44db896705f200cc11e8ec910d22cda24fc8231196288c47a87450d7a1f8c28885a515a229d45398a4d1a821bac471849f15ba27f42fd84ee95bb15ec4fa84c695a3232c4118a2311ea1694288803511ee2acc0c087450d7a1f8c86f887112ce284c56886eb149e2a844718ad58aee0102568c5a50aea0102511c8230e8a1af446587e3155a2aac5578a4d1c66350453b8cfd0dd634546c58e4111c6239486f8873054e15ec16481611285144641187450d7a232c3f18a2311ea2ab45578a4d14ee14443754a239046232c56888230e8a1f8c511851510e1288e01a88230e8a1af446587e314ea29cc5388a4d1a82347c67e86eb1a2a238c47288f7054e)))) (q (q (q (ReplayFast.packedGroup 6 0x1afc70386ed082201e60e7836280ef06ec0fc40758fce256a02ec4b50a11016e415887880b33a440498e65012e01dc5ae86b9012201d403c8e7317020164354902b16d2016c72c8b5916a2466c7178b6d168a37d46fb405b9d4201dc5ae8e650126025c35c8e7300f201d45c080590d5240ac5b4919716fa232c33b809100b60174432849f190a206c5b68a8709fa347c59288f50ace295a5aac5ed06323c4a4f6c8b91d5501de732919716fa01dc04b809301222d64492893712722e045bc8b7511961d9430d86150d7201645a28b610cee38bc5a88e5911822a1c68f88f51c3e34fc639881d16e22d544f688a495ff1954329895c93db39948cb807700f2017457f83390bd227b4572c4d315c93a7e43187ca9d27004c0a64e89878a2322740c3931f1e0e3a718c6930d71388e415845d1e8d384e1dd8ec69c0707b41b44df1906a3d1a69fc8b511622db45c08823119623d2671c59b0b5221c2643c5650c8d2d263b98c8680b3025c04986b90d1201645b049158eca2302397cd1f139223e444a8cca812b12dc2844089896e143203bc72f16f246cc5b4808916fa38c4451889f0d76025c048807700ea01e402e8e23097a12cc8d585ed0172245436c86e116da27b43a380ab018e03345a28b4d075a23045448a4b137e1bac37787d303b623bc5a48411069a0c6c18c8b5516a2025429e860f16c201645c0847904bb0e6412e8392812b46cc5b4807900ee01d40448b7d1c6217b471184b3122a1b844f680cd169a1aec3978b790db22db43a384bd018e2d141d688c11512292c37781db1692016c0fe805d2356025404884df0a4a3b241008268922b2dc402e91b31c4646ac25e872f16f22da404b8091122a2d84671853d09be13f45b687471a7e2dd440f8ded8faa36ba69fd1b316d21cbc5bc805d1c4646ac04b80910a7a13f45b6874709be12f435d8d3f14aa292c3758e0316b134fe8d98b690e5e2de43a3808916fa1aec7094ce3922a2d845b8808916fa46cc71885ed00ba388c8d584b3097a227c292860f0156338c4f681c1038e37c4044892d16f924565b88e23096612f43978b79236602245be8059170234fc6f686e30382071c48a8df1a3662da43978b79012a02445ba879720ca458a6f6cd3f23662da43978b7901122df402c8b811be2017471191ab097a37b43bb8a8916ea292c7004d3f8e5e2de402c8b810bea01748d98e23235612cc25e8b6901122df469f89151d3e458c5ba4e2381122df471885e89c27383c70940899cca02226f9c14b0819022604b809301121ae2693c7db0dd902267508d2716ba1cbc5bc8089170201645b08677012602443b28e89155a253c460861b07362d140938e591d25349e6938b710e5e2de40448b810cee17a481584bd16d2439c7504d2781122e0436c86d316da2da424f8ea0811317a43498088953b1f8c8d686ea81132a745b48df30e5e2de45b084b3097a228c44f86bb0eb21f8c3758a4f151e230430c839b0bda2d1404480c713da24240e38390953b1cbc5bc8b610966025c04886d10dee3d5430a8e228e5f399444f8097012a024403b807500b601e402e85e90bda12cc05c893316ea46cc5b484dd236a1b6436e8ce30ef62a745b880cd0a7a0e6c5a681fd0e5e3e341348b490eba3a040ed8d26a36b2db48da8b81123e2d628dac93316ea46cc5b4849f16fa24ac5ac51b39cca17a425985ed113e01e436886d7205614244f68b5d018e02ac5a2860f0c2e2d82744ce891c3e23d45b888d716aa1b8436f89ed114601dc03a807911ea23ec46a845116ca052c746864ca363052c32651af9a8239d28d6ca4f1542238a8d5c4b309b946a6259842aa34f28344e58cca9f1b016c36e86d10db201dc1498e6519c6104402e8f8d16fa23bc40a892f16b13e364518411082e2d5420680ad0bd934262ee8f8d22590226049809100ea468a02cc05916da18545ae8d0916d2399404487591d4134263b88d08a34b117441588faa34704a409380ab02111cfe44f873ea34322dc452519f83b62ae274fc0950126024403b807500f20e6c6fb8b45024e04a4055810901a627b41148b4d04da0eac5a4405991e217d404b809300ea01e430a8b5d1d3e2da486b86a900b21ae2044c8f10bea01e403a8093012e1ae435486250cee37b45438d1f15123504525808916b1467606985ec9cd708741344ab98dde22641a740898c322d1404a8093011201dc03a8ab900f239ac4988939169a2df45ba88cb0fc6288c47c88e51d5e1144208841f093640f41e990d1169137b62fa80950126024403b807500f223041cd86190c2a2d145ae8129024e034c0638b4d02120eac5ac8b490efe37b27c4c53d1f1214fa8cdc93112722df424f8b74a333266c1094e9f9d3e2dd424f8b7d232f24c45ac51958ff613443e485bd0975464e233919102ca32828c8c3b306c9459e3b99166887f10fc400518f8faa1ea2301c89b0c05432664790c8a2430e548908392a31b0a3c3e7518586ce0d8c0b69184a3170cac1b19189885a10bc0325187865a1b5c1b383630e0e1c240b6858f230b0b040324cb98dc21edc15f8cb91dc5460e23d828d10aa244444f87caa2ff45fc323864b0ac605248b59181851a101c17787caa2ff45f4146917f0c8a158c204819322d545fe3e4864d0b7e05248b5517d881a19143e7517b859643528bcc77d1a51) (ReplayFast.packedGroup 6 0x4a460d386b8a51f10a42138064a51b10d4945c43300c94a262a38968a50f0d8c7238368a50b119c1c8528389d219ec60d4a0591ee358c5025281829e01940c5843324ff0a0c203527da4fa1b7c3708a2ca4fb1f243e782e9108240ea93dc0c70bd949e693c8baf0eaa312293cc7470ec22ec221fcc510ec22ee202cc059087d45ce02c917295630164558518580b246128c5c0592315461e02c91869f6701647d950e980b243a23f8c0590fe1353602c8d4c9fa701647e94af580b22bd24edc05913b5401e02c90069ed301647b44f6380b23d8a7bbc0591eed3d8602c8f60801f0164007400d80b20032008c05900210dce02c83728cdf01643374ee380b23b8a797c0591e5d202e02c880a887b016421e4ced80b233b2670c05919c133d602c8cf4808b0164022404780b2011a672c05919c9019602c8064997f016465f480180b22002661c059198549de15590b0995f1d541058caf118149d63a381dd19fa0aac1a552738eee211c938c4fb0e7549be02c8feb001a0044007803d0e7549b635e87470dd5199e02c86670cc6019283fd07f191125e606989789a4f1afc693526b857a07f2934c05904ca341c0234f31866222c469a869301fa03fc48886090b7a476c79882e9081e059c0a7526787823ed2932c2bf06d140de02c8011206d498e2c785910be1498602c81f31c821c242c79184a4bf227c91e518980b246224bcc0591f920d9c4bc925d857a05c4225525b85820afc1b54b15819e0f2458a525980b220043e5503b80b2004481d51cb80b222dc1ca873d23961ce292bcee710e14956306914b81560402798c47b080e0ba44884d7783263cc2696c39d04161d2c35e81db0dde29245288cff1392268c69680970e2e0dd41bc914b04920d2c1a785a702fa0a8c0ae89671aed494e45088a30e7a2c84928c2ed0459493e02c86690cda0192926c6630c99492e9248c71119e311a924c8cb11aa3112923cc69119631aa70cc7591c3149163e787c905d20a42921c059001e00340088a2aa4831f243e686e1247f0b9c148523d80b2136481587050e122bf42c882bf00c944264549108a477082c3ab8716a47316d425a8566a46f005c2b08292a46b01642ae80650cc204f43254d078efe341a919c0fd073148c60f38f66a45f0ce419b8a3ea45b0204042922b8a0e48a600a8102a44f216448851dd83124772912c8870d71488e0e782c2a44305ac0d3521f8fae2f3290ec7710e71486e14387caa4331a44800521792722f3a90ac691242713e43045211905a2f32907cbd1178a18540d28bc30086468a906c9391781482e1d38bbca41348145e152078416083c0ef52058c2a2f12863c63b0c6a05ec86340fb81f601ea901caab0b91480622b832106f547fe076807a9ca7232c7298eaea3fb127c5e751fb855e0c3a6f2c21f1bc947e610e826aa3ef08ac39c51f5941a2aac47e51f3919a394c75851f1857a101a8f7c68511f205f430251ed905a36ba65cc0590aca15740a1814b00ca32e403e51eb9a3e27bc47c88f50c6a0b642d18a04a3d324dc5e051e7844e073276bc6bf1dad1d2627487491b5d47965df83211779478e2c28568a3c33fa44714ab7956e2e8a8efcbfd0fc62fda8eec0b10299476e02c800d0fe13ab635e8eaca3b30a2420351d781ea18328eac8d92046393a8e9c21f072147460b6844ea39f01640078011001a29aa8e6c7d30f922c328e5c18f19c946a6021826ea32b0bb47f5c0591fd537161908dc490071f8c401429b867a0a6a4a6c7511299012611b8048805723c40154f7b8dbe4652788c7a11e213ace1cf8eb29cff1f7473f4aed913e3dea42ec33515d91cfe02c816500c91cee39f873a90b7216c042885c9a23023c688516d883e45b214dc2370535012647880489aaf1d546ab4fb9806a3ee2015c33d00553ea64698fa8a32b154c8ca5033875640ca572c4b315c93f0e5738fc29f070f947c14ed991ae3b628c7c6bf231d18464028610a1a723448694a838e962a0a7dec8d91f793d7e2df8f5e9edb1dac7b64e0f8d8a383a748c8d11d2141663a59058a31b1d3c8104325811e0c923d1c8d50f453d9636e8f6498e7235c6394aed91722bb276dc8d71db54566370918ca09f21348ac4cf38776413a66bc4a119ad1e961988cf2853f0a7c3d24f9f8daa3e7a808c2e5202101762da805c8df71bec8d44fc783923f1a65ac1bd1969299e0588a66946f1b6451b51c98a7616bc29f51c780b2003c00680111469471602c800f001a004453e4dd79bae470a8a0c0b12281470e02c800d0022003c5664d7b80b235ea7f5c00f1fd547061908378a37f0ecc23983909f03115c7c051bd8e861c128ddc7851c8146e619b88a4a36f22c445251b581760d3a02dd17b00b546ce459833108f20e428d6c56b0975466e19488b901ee0edc1ca51978026009a832c01502993e3e4ae83249f1b24043234f1391a2105c8824ea181a60f341b34e91882e2392739c8af114939961988da69cb307141164d33840234ca6fbc76f1beb22a44644d3f896a21ba681c1bd03f133e6681853697030a3c3e54b7d81a60da25bcca4f151e23025bac21b07212dc61e680d31e692db652589bf19f12da618c837896c31b0c0d586ec96bb20d47a382d5012d2d6652586ea96a300540134b459caa23da52bc8ad1aa1025e35e8714812722e430440918fb6)) (q (ReplayFast.packedGroup 6 0x234c63153b187923f2295cd38f1fbe0fdc47789210286100c00b801308a212f43a186470aaa158c26e80650eee1e4449c92b9039e07a47a6d3ab1e9a4f047c393b118a2318c9df8c5aa7634eac4608a89150e292c68f86ef277a4ec29e0cc61189e316463691311b323c429dfc6ef1b3244c29decc4b105a31229d8d3a911ed3d367a68c70a72722940e6838911753d366378bbb18a63d348198bd4a71f0cdc04293931fbe100c9db938f0dae1c043c493b1114928761058a1ca7670f3c87f51ed961a31ac62b8c5f189a30cc9d991eca777314459d8b7b18b62ee45f58bd31a5b0c6469653b996fe2cfc5dd8c5318ba2f544018beca76f1b7467553b5984e30dc30b8b9ca767315c2748c22a76322b49d7c23303994eb64698a1ca7573aec62586c518914ea646588cd18c94e4e9c9833701064e3c36b87011fbe136426d840307ee050c45281cd00ca1c9c94a937305860c243ce538fa726005c7ef93a10aaa19142d684dd0d72124c9c753a78dba07a4452872703994e9647c93a39b321baa9d0c68b0c8d4e7e45d88a4a73b31a46388c6d18c6439c628539b919623e29cccc35185a30cc7008c30a7270cdc35093992726229c66d86a127324e4c453846d066e004c7ef840307ee050c32388a50aaa07048d5879325714e663238555272f4a344775393866e4e4c36b87011fbe136426d840307ee050c739879d039a019412d82c2a72b18545e15391a7222f429c9c6a10e86191c481846d0d4211e419b8083097a158c2d690ed114a1ae491080d318264e4460a8b0d2726293c7128c0aa7272a3c46083a117b14e465de8bcf179a2f2463c9162a71f155419b80130c96100c1fb814311de24ec46187870f2622940e092b8946f136429d4a219442208c4108a3714694e361cd83a1072a45aa9c5c07d00f601fc81b803d00724e1c9c4c61514fd4e1e45a860ea70b232c439887111ca3abc2e3816127070a8c81e53819d5e21c49bfc57720794df61388625006e006c03f807d1e560a4c521829700c60acc46988210ad223bc32391cf0cee1f5c47a8aab1a8229843d788e51d5e05842b8903c9fab050c0b6840c95272a4c4d6845d1fa9353e0a18d4ea6f30a1c146828f116a227c030855d26f24ddc3e487fb0b222004326814902964c1400891c7239e44ce8998a30a6f31574143869b26f24abc9bdc5910f914de62ae8287051e354c34d85bd02964abc03f858d09754dde032855d1ec14dd60c78189081d4dce175848aa6e306240588108a6df0184031844ca6db04a479c8b10a6d71d1c04b8d1b9a3623029b4c7831b29114e229845519294d9e0f983c706d54d965308a54a6c70cb419b8bd5082e300a9b0c6d126bf183c30685bb01294d76104882f0e294d6e34a8691260b003c9825359861a1de413653579fbe3ae43265355a5820da2580c66518de0e8420885e909b230a43b288c1151226fc58052bd80ca4ad495e53538b1a4ad29a8cb870c322f729a7c84d12214d36452832d065e00f29a5c8a306cd4d260f7836aa68f03d48ed53458e821cec368879ea6871b443b987389f2f04bc7cb53419bf6176c35386a523b54cfe07783e2a67b0cd4199802ca677120434c8910a6731b443b8923ca66f0634198840f1aee0acc1495335882e3a4484883eea6670ccc03d5331924a3032997c0f7265b0ef41c7532b808e0992994c21f07314c9e2f78afd004d4c9610f838ea6471dfc27b8c9ea6431ab42f4531fa49e17b496e8026a63b0c14132527190ae49c298dc0f3071d4c66281803ca273120489c531787822c440905307a6064c1a5a4c6d116914bf6282847108de4bf298accbd15114c4e2818740a6230eec7da530f88ce1022986c22307761de4984530b8bb603f496c5309a396384a983c1930b7e0bbc982c00d00222912981c5bf03260bbc00753018836250a97fc4711af60ca41d9846f23b60e5297ec00f25dd4bee428884f23b54be6423884923b54bde4c9895ea5eb254412752f38d4e03fc39a8612a5e30ca41da8ec6a5df140c282800d00794bb6008800d001e29fa975c329076a3ed2974d26f23861c7430952e78456401c30952e58ece2ec2189c26d04d60adc18952e386520ed48e952e180ca4b7e26d85e8a5bb01840b592db81ae1ae296cc6dd0db600e296bc2b706214b562d78506a5a7493c2f652d183da0d9a967c47f07214b3642b885923b54b2e53b887aa59313e430552c788f2244291ac68f24694b164218307111d4b0e1e981a502454b06197832d14894afe1de8d58a57b033c1b24fb5844622dc1ca4dc9865222e48cd80f71f6a39bc6e48d7aa577043c5c952b9810a020c032814f0ac64adc18a881105854ade446888505854ad621c843700c94ace2f685e902da163c03252b181a20192957c64b0c8e050c2ae8064a55b0f141e18044a55722ac30452a988663cb2953c79307862322952c3b506524612951cb8b074e2f62950c8db11b22fd294fc2b305294a763b38e86a537079c3844a1d905a287470650ff83ca0d8a7d1c7391f461cf257fcaad1556298444e83e90f5515fe46e8a89150e350468f90d915fe43fc414857ea1ff116c86988dd21fe259c8bb4aff950e347c86c8a891a82434c46e88f91ac61a044b38c9515fe45da94cc28b001d4a5e54488c0a0ff1b1483f52958452086c3ce488b91161ae2949c5d30d71) (ReplayFast.packedGroup 6 0x134c91183890dee11443a1846f27aa19dca29944d286e4fec47c868b155a00348e392ed1c66006452190211481514e23788b728a5392695a832f1c914f3619493cca8b3123c161533586364cd2a2bd3c3120551569118a89150e350468f88f9180631c45ea93c11d21514e345945190c2470aa27ca7f22c2291aa26c46f284950eea1d8c00a03340645ea544b97f2208c5fe544992723b5aa21d1db1b36184a481cbff18de00ac5e840b59ab6136c9ab890307124ae476b84731ab61c0437b8295114a02d419d92b509220daaa18d2b506d13b5e1c48ed70912021475c944328621932a23cf87118151165ff8bd106360fbaa21c3891dae122414a82e105ce356c38084d309b601f42f69441819a032c223943f85860192a1ecc0118e250ee0158bd2a8732fcc0158bc4a86f31bc6308c25186a316489884e91c6a383a9e0cc650fae31aa76bcd5b0dee0a5448493c111663b5aa1acbf3281718645c45405980e3014606918d18210e260418eb90711343e6878acea793303c8988c0ca783192c323818b1d724e9604284829daf22943258647016a50ca6adc29508a21d0c9ff940b26ae052c1fb88ef2866191c6ad846908da4f7c33b84bd2749356ea05829526ae052ca19864707ee23bc200814308064ffc22884bd0e8650d4a1b848b05c201f426584cf09660194161868927e2073c33b87432782356c3cf81ef27e63b5a6adc6770e861de46ad53c1a7be4f249e04d5b839e07ec8ce8d5b280a31b2a1bc68d0c8d50d633b8451097a11d423c93df274b1a2c9828011239e290c9d28a30a8673ae4258807ea8634ae485f542f899e0192a16cc3918521854637542b86520d9a9ead3ff282a3ae42d693d4a78f293471986eb278d48469088bcaa8532fb41d08bd4a74b1afc3ed93a4a84f0ecc55a54258d3622e4008800d1ead508e45c860d0c12476c07e84ff007950862929412a83f2ff47898bcea83b4d5ca0dd2b921d9506660394178c2a3012a0ad4090c91504e2578506a82302c4081540f98c620b462d540d97f62fdc5ff916317f9502e9ab818b28134ae42f651038efa22a48815407801a00629fbc68b00213aae4568eaaa7eb082c4b953f398f6304a63ccc6518d631e461c8c5d1852292467f918c9daf4f7c9ee8c7911f22ab44a788c11dad4fc646188a4a7cf0ca46ec53e582ce47729d3d3a711ae234c5fd53a79806236c6324e0198a631946358e0118dd4ae605692b8a4473d6c60088db18c53d360588103257204a2545cc5118c62a2c6344b0d961a23926ccc49f18cd31e67a28c7096330184031844a852b0a549ff800f27ee31e49f98b1898f31b5c38093f096334fdc14a93ff001e11ec9ab83f711de3ae43238677066e0f9423a846908a212f463c93b716324eac9ef87431b321e3c7a68c5118e2318c63488f90faa4e8a7a6cb0d182e23e45568a4d0dd6302a6ccd3df2776305c47c93e7155a29349e24d5f83d20b0a58cc8c711862c6263cd3f726ae0fdc47782951d72191c33b814327fe003c23a847b08d20b841738451097a1d0c6cc93c11ab6467463c93e50f2a135403281e3058531e63a18c790e8612f426a879100ca488c7a64c79897a4f049ef86770d124fec47c8aad18fa253c63c88c09ab74f7c6ad8d5f18e1356e95193e927ba2a1c6ad8f449b334fdc14a93ff001e11ec9ab83f711de11a49ef8eb90c8e19dc0a1833708ea0b9c22884bd0e861b749f881cf280e13543bb877f00ca305c9d393f511f23664556894f2785501e9fb829527fe003c36e93f108f64d5c1fb88ef1d72191c33b847508d20bbc00b8451097a13740319407039e4f7c3a18c1727ea23e48e68aad149a1bcc6055407839e19dc22887430ef207fc34485ed01a65014a008c6ca80b4f7c6cc8c171abf357c9f44d99989e31bc63088f91b32349a9fbc29527fe4fdc0075403984a30d430b8b9aa803309c30a8c36a7ff064c0c5864aa7ef4fcc9fb53fd8fae3a429e4d3ab27f623e49e48aaca7f730a49fcc61518714fde04080130bda4ae49ab53eb961a4fac62853f598da314463190e718d14fce37093e0a7e30cdc17593ef851207329f6c47b08fa003a9f2d3df27564f949f388f9155a29343758b0d27d7318c3ea8c68a7d34a8c46053e7975e31246258be1226238d475253e5977631c462e8c6518d62fb47a2820b149233fc4b953dfa7524f7a9f1cb3111ae30029f0c2ef05ce1f2a9efd3bf18e14f069e08c6ea7bb29245278d1f151e23e44608c6e8713064c0c58648852b0e2414a852f0106004c7ef814d02c64f6e34586b8a7270ccc9e680d503d2019295cc16502990a561c493db25721c043458f3f0106021424686d727ba0ccc0098fdf114a053445688b900be0a549c953dd8666468295cc0830712005c00984dd00c2160c0a692b8a7b70e2404180130d42191c7ef85ad029a058c35c4d9f8636367a9eccbcb178a2f348c68bc2a7af22940e688b304654f5624986b8a7a71b1438a53d18d8a355a9e7c43d11dd4f3695a93cb87660d8a9c7c48f11dd4ae634586488713021419b938f1fbe100c95c86d70e021e143b681cd114a0e2411952b9a71e005c95c878d09ba160c9d053c9949a38cc37793c6a78b4eac9e253c7989630b46248c1d09d2383a9e2c6ef1e222f340ed8bb2a5731a2c95c53c39f0a230276bcc61189e3b5c63653bf9196))) (q (q (ReplayFast.packedGroup 6 0x52fe42191c4a97b1f2ca5c929929760a04a5991cea977019414880cb00f952e606a80cd00ca3fbc53e54b78c8e528c32654b5a1961e6c41e8e2aa967003481d9243206e2d34518890d0d9d52c63258d5b0e7e02b4a57cfef00f552b62f680cb14f947962f680d101aa032c1f194aa9d7f3afc8f254ab87260e4401c822523b552a61e48126a94f076c5d154a5a6ae42fca51c18d25711c7e45b88a50e3e0e62a50c939182d5256a4a865b2935527e5c7949d8c2a2e329fcd3f918dd526e3458eb90d1e506c32647f1801a1fc47f58398a93322e430754979802115c5f54f7197c22f947b88d90a92b196ca4546498c921ae40c19414a9273e1c60788c11512292c6058f111829524686584dd0b1a191aa47c1db17a55236006814ca917191c6ad80831d71521ea43882310423152a44cc57184630cc7268c5ea90f315c4168c5ea90b0f2c1b25483915a2292a40d3ab153e2a845268a650dd6312c6268c49119a3d2aa34c32b28d151fe3c0878d09b951f660787d7182151ee45a8608a8f32f841d08bc8a8ef0cc48d05475850e1f3a736cc5318d639b463854738f0a1e4426e54719bf6176c34d91daa8df22d44528339066e3d5a7f8cff1185951b603e848aa8d7299c3055469866e07eaa33ce632319519661b8bd317d63acc5ce4b59a7d6305446088cd15122d6462554638d3a3a12484c32b121151860c791daa8732f943eb8be69cb350e461c4cc78dee22bc79d8773198e2134a108e590e8132be1d28caea8bf229459e832f00f551764598e66852b00542b28294a8b72284196832f1ead51667349455979e39d45e6542b9af61d02a13c81d22a150961da942aa7b339d45fd53b9a7b22f3a9b3d2b526cd45760e6807ca1770edca154f5f8652509a6a7c18f031601ec19a80b6921b105c5e0490b816e01ea05ac65b0169241e95a83648713088c3a042958c9e05a40c5814c816b0a5405a8389120e1bdc38093e109a64ffc26c890b121a408403f8a411e7e1e043b788630f960ffc9f8490d92164f8466792af0c9601fc14383f708021f2c1618da711021c84431490b9216243c48687cb07fe2292485d2af0c960a1c20087cb1216369a484d18906d1241e1c4890711de10cc21a83f721760192483c90927fe0e248ae8907204202d414a84510e863d7c29984d5099628c403f8a4514d6353c53f939b0f1a1dec00c849f238d4e6e5228a6b119600e403f8677206e23e4556894f118218641cd8a3b024e45f60d291c49a9f408401c94251eae2bb424588a11a9e0194143842722f93d7e9ff90210cee11448658f5f0c9a20742df9307080600448e788cb0f9e290435d889f0db2471c47e8aad1c6636a47ab92ec921324248ae4907a2ba19dc9ff838907ca02d414a8451097a0bbc234847b05ce11d49f09143120e3d7c44f88a302961574865840d0a4a49ec20891890bda452c065860f00ca10cc9cd878d0f264eec9dc88cb11f22aac6a088e528a73044a26c7e318154ee69dc8c6aa7371d0c49d87912776304c9f48a871a3e4e6ca24cc39288318645cf515da7fe0e2405a8295190e333c957864b0c8e01f4518807f007200f414383f7219623bc29791cf0c1629fca208a4528921f2c36c91c7093e00643c68791206e4adc0fd919d22b9512603e807f21921ae4249887f1275510614a80b50712333c643846d14f943263c6877b10c53d7e3e684030c99241e1778c8f00f90e261c484d3052a13649ff80b50dee4f8438084db120e3d7c0068a412192122449b8f3f801a50ca483d3e108a2192c3238f3f025605342b18a2b00be059c91f88ef0f9629ac40e88d1120e12242468a45279a2d346cf89d7287f2aac7a34f3f9e7e00321c4c38927fe356ca1f800d28123f7aa1fc389052a02d49ff90c9091a1224a1f85330996509403f803925da124449b90370c32376c51d543fa19619340a6806100be46ac92250c9a7fe24246add4090c950e2614a80b527fe12f417782e705c24f841c48c8f21921aec44f88a30db2157403e853324f617b495c80cd0c9619dc4848d5b0f2607ec49b89292881356e2f680ab019a02e417584510e86356c47793cf125a10441cb839507364f74609508ba1162ab29eed16111822a2454389bf1a3e23e444a88d727ab0d345df5161980631746358bd519120c6c0e84d5b819a0b8417584510e86356c1cb893909221e5c13281cf22c236666278c6f18da366462c5161a7aa2ab48b093e311f145866018c7111a245829eaca4d129e1bbc460924197c20e9c5c9516198a650a49ee86ee9ab702ac06682e105ce0bac2378395288209841f1438985de3dfc92040b5852a356c38080b522c20e2437b84510e86134c26c93572446052c2008a41114a2434a1987810ede1e2445693d4a86701fc52386150d124bb29eaca79148a290c00c8a2d146a4fd49c7ce352261488e66794330c8d458604282e705c23ae48d8864d00fa0fdc0a184d1287d408600685b723613b5e8b08a7e816b3b5c9c78ed7126e356c26d84d909a602d49118ed707121c0414a84510e865124810848d05d60b8403e8e4927aa19dca2a9457286e23e45558d4127fa23041cd85ed04ca031c02353fd97fe31846368c6727fa2f42a1bcc6f285223029eacd5b0e023b5c26d829509a602d41c494492042123403e80851d720b84173864902825164032502189b2) (ReplayFast.packedGroup 6 0x483ca5e9503248552f60158c731779483e75f8b7f18062f54a5e84171cd2056c9075445a1160194a8a948ca8133924a1880d5029a01f452094330c954d8e2998d5b06761dc426d893b1e76035ca82433b9ab63d9412285330e021bdc05a87432a121e7426d893b29c65024325868911762294a2286891176229433b91292a320ceca58800f103a0b8ca8a8065034653cc24d80b901a20e6ca01831729e254349b18c70aa332cf4520807d2865545e06892d2a253158c8945515850253ee18082c2a6574a648ae4f659ab614cc38086f7016a54247b294fb09b61e749d094e32656544c199929525320732a89c039007645127b2cd5b0a661bdc3b988b71c8a3d92a88c21f071e02c401c83331ece52c2a87c33300f93fee7fd8c10a9e74e6c322817300ca0a0417f82c295b30ca41da8362848b356c29986f70e862b64a7d82450ee21dcc79d84db256a035ca2b8903150e347ca87864b0cee53cc2f6550f9e76059c22682b30f962144a82948c848b53ec56c8d5b0a661bdc3a195090f3a136c12254f39d7e104405c816d089a0acc3e5881d2a1a53cca14550da9e207445ea4245a56a4e84a71850927ca22ec4528245288b02bc2f6520f96622394473857d207a1fac1548be70ce22f3a122d5070c9619dc9d084110c4a0ceca58881d241e2bcc5bb8bff184a31b46378c6717d2234447a845712aa2aac5578d4113ae29dc8699385288a15f4122520f9d7e10442f680b902da009c1e98c7d241e0e840e8550ba0d240f2a83c1671cf14f96344864b27ca182a56ccd5b0a661bdc05a94fb15b21dcc45b8f65256a0ca41d9858307221c943e44f65aa0e229256cd4fb1ab614cc38086f7016a54243ce950b26de4e84a71932b1eca22841998ad8a6570eec006821f19e60c14077932aa9c74e8434794e30c95542e95a94250b0652daa84c4d90a65541e8048333066a28ac0158a3ea743158c9d04f65a2ba4a641598f64a2bb1f2c8ca915d10c55416347911aa9f7356c49d54d98c9619343508eb8a9730fb40bc8138854b21e41528870a9170fc41f782d104ed4f764488da8a15f2344a5c4d5b9ab61a8c32590af0b0614cc9ee81830106136496d53dd8d46020c857864b0b063ae441f933e9ab71a346ad53d5a97617b28b0cd0d158d2b66733833507762b62845c05f02823d9603e82909c8f4bdc0ef489586422fa238fd1c31eca2b32299c71f0cca14cc83e90cb0a5e1a3c73e864a83a3074446045338e3e199472380b50e86522ca7d88ef1ab624c420886770d1643b405c94b702da157486580651f6614cc15c82bd056653643cb93d529624964a4a889f1146097475f889517fe31bc5e88f8327e6422a44aca7d24f64a8c44a93dd22c23d44a2553d5903a4654132839b182622568b088c119822a2444a88d7137e4f52a6cc71f0cca23bca458d5b21da52dc2ae8fb30d161044a6c9503001a003c9218b4d206e40ec3678a30a92b02ac01c548b8e3e19949cfd4a5291539b61f08ab48e3f196c38f868f2922192c2978e7c8e3f391ca4a94fb0cb602d425e87432a0219dc34586890e3e1e543cb8d99218614cc9cf86e100fa13542f6927b296e033406587c10f8e019417f82f1043e39b446094ff178a53d630c8b84a73f196c25e90c3273615746cc85ed2976207417682e329ea23041cd82652a0a01940f1807d015602bc1c7939eaa0b05ac0b6849b127552ee9cd855d29621f2c14094baa7371f2417487ce8e3f5254a7d95010d121a2c723865b016a1d0ca6c879f0a661354a81800d23b6003c9769243260a4e6c0158457147e29e4194871eaa071b6442894b10f960a04a5d85ecaa03196c6ad54ff87420eb45c354fd97ee17245f054fb8cb61a34a48864b0a5e1ae40c18d5a9cdb2a2454394f51496347c73694f9a9ee208c5f38c7317f953de5fc8c7317c553d65448a871496347c73694f3a7c623d2899c1e304c9430e00691329cdb314c8618e6ca9e34f8c6605133a39e471c0079133260953be140807d29db08640e654eb97ce2f3c1d0834ca9cf0034a7354e9a96201f2a73d1cf238e003c51880190fc649b2a72c1e30399538e0408863267d53860408862a9bf2ff47348bcea9bb051c03d5333866a4ccaa6dc7e31d2153663bf8f3b0db2432c26e94910f9249340308851031a5232a6bd4d7269f22bc9a754d78db23cec3518905209e22bc3e582e523851fc6a0887f0a9ab32447485411843e0e441cc83c12821534e34694d19222531432354cf83de0d8aa66c6890c11532e30a8c28a9932f8424f8be6a98f127c608549ba936522aa62c5b91d71530e1598368a9831a2c0074e47925a391aa5ecc0318e22f5459894b9882e0fc2723c9391c8d52ce30780ab1ead52c637092990f95391e32d8e4728e6160ca5b85eca95f41f42ae933f295b1a3c325533f827a051ca578064a13f0e641c8933f0071391e4909495296a1ddc2928533213e52b4a58907d0f8217b4723868f0c96059405691dd0306182c09388bb28be009aa58d4ad292a52d426a94b10bd952b6a4a94ad108621048e254ada92a52d43bb909f182a02d426a85ed296e158ca5c94bd0dc21f1ca5694b30462019418182f0a13f5254a5a84d50bda427c43f94b18d1e52c28f2ccd92089427ea4a94b5213e02d42f694b70ac61354a5f94b9297a111c44f86e10f8e47940fd92b700c9)) (q (ReplayFast.packedGroup 6 0xacc032842902da47140c8890aaa43369c19c8a47003229145358f852a232884a84548fa3621f245238a4514d620747c29508a71709143b88ccf2715331e05a88af109a3bcc6635451a8a20914a4787772922432c83e8743118a1de48d8951109ba018c0ff9520aa2312f45238a3f1462290c51686bf03b60eac5bc86eea91f514412280b526ae05240a5948f21ce549c3bf9511292154ae70f88211e1554a62dd85bf0e81544610e86dd066e1a2c007951d0512097ca885527866e4d5c0a1879f09aa0194a92c283080e10cca91c4271275439e25e92230cee439aa90c68b2a3f0cdca8ec6dd27de089c00750e7948e28c400c8a4321ce2912a28c245118a02d437b87010eda1dcc9ab84db0292052c0a18065291e3fcc452872729a65144a86c43311dd534e14181cca8a33fcc03f92230cee5142a47c8af29a53fce45083371fe551469ef94770e86229439393ef2a1a291c00c8a431f0a2084660425984b20bc28f6d48f17713f763f18fdd15113fce03e807f00f65142783cff3182d35a649c844e98f329843d54a3b851e103a462c245016a0cac462858d0bce199c8c48f07121123161228a3b065643b406688c5276e24dc53e48c5947643b406680d5016a24748ce8245118a35a425e951d2196524483e8b010d1631e4499933c98f3011c6b4832b0e86456400793df0512101c208836106ba24cc9f88799276a4fac0e3826523da0bcc63c94871dd5547619584d50f1a4624032927f2679231619586f70e02136c45288c5231554661958425276151c660587db181d4df640e8cc09f77136c4844a3b8bda03348ce82451ad202d49be8fbb14761ddc865949120fa2c04a389383148d51c6345888d2a3128ee05a82451ad23eec2f6937d019a28ec865879f292241f4345947127174e2c520547186561b740f2821d27dd28ee7dd85ed019a03548ce832b09aa462403284071cb609fc141814928e2291c51d861914fd3eee2f6937d019a4674a8e8fbb21961e6c023949120fa2c04345944f06560794007828904320c1c203835d04c93eee2f6951d019a03548ce832b0e8613543c8892123120194203828705064f7c5238a43244628ec51a8a2d148a19dc1d78fbaaa3b4df406680d506561e5426a918900ca101c1438283267a1a34911537d819a035419587430e02136c8c5918900ca0e6c2038e5b050e0a0c0a48a4714d6290c91188cd0cee1a34522937d19820064416876d1469546e0e786f2aa330cac36e800f044e0a24a88c2f10e422292788cf111922381aa87c00f044a4fbe9f7800eaa1b29149f79304aa13232c660550794b23a92a82cc1f0c2a30baa81c7c92736218aa7cc615186553ce4668f1b153e38cc4b98c0c918731f45f44245848a24a44614d2d96262d4c5fb8ba517f234b45eb533d80fa01fc03d90c2a523127c5fb48c3848a4a4432d90ed11861dec99e54a984560e42461c245126643b4948865b11864cf686594b69187091449b94a9048a1e4c461933ca9c7525489048c3848a43b406692910cb61354a5488c3297a538c9d08b3d00fa430a948c65b252153c622b8e390b9152fe4118718a523091449b9291048a1e243c094a9267b4cf460b54bda96e4d5c75c941d81064ae2948c245126e09143b787810dee52a49488e5d2839505606b80830b625052a0ed07d283939769cd91291cb94a4612286f7297a3ae404185b70b5a17b48ce80d5252152f64618af1167a29f2a5dc617171552a648e8244a93f2cc447353e59662239c9cfc90d17dd091632d82449ab703cc8ed4533a8fa238a122c533273e0912580c6890c8d24f64988c128a6724f429987730eda356c12286f711de24c426d8fb316024cf67b48beea01322dc99e88a49ed300ac5e04b01980631ac5ea831b16022fb480491a0927b14cc6ad824511de136438086f7016a1d0c7b4878509b610f460988ef225214249f293fb127a4d8e5f8861517e524f6477843d29c644a428493e51f664d8c49e8c0ca6c74fcc45d88c1114a2a1ca838d1f0c9619dc7c1493da25224f44609383073642fc06880c726c60194a8794ee927b10f47d99129046e10445448a8f150e26fc52c8d1f28ae19dc3258cf702ce5234a88809900ca0a041cd829724b220746038b17180a2f046d4893d1d69515e46b94459ff623d27b4c8ef09b21c0437b879d10fe1f2c1598f6902da42faa04c0e11f554f561c8811707314e0ea4f861f0c32306276bc00d1dad4b069608c0ea6c73fac8ed838ea58320b4606521f8b761422907c7d710e5458695a83c706c5422e29785250d121ae430581a323ba192a38fc1a52951091638f824528393d965fe802b179d3cfe3eb8f1b1cea2084439887102c215dc9c14e49816200e26e2d21f179d1c7e12280831d7241f219dd4f911e9091629986f7048a1e0c380833b127244a4a5f87cb29621c7c32585ed2976003479f8a408e3f422c7b4828129190cee29984db048a1a3c325887f267d09166ad85330e021bdc1228f6506761dc43b984db26c645843a187731e7624ec450871f28ae240c5438f851a3e27246e293d523853716428872322d6490c6e293048e3f22847248b3d25824d3438f8a2b148e28b453c881d074a3a2c2e451618e863cec49d8625114a1c843e594b104e2502475f9457287a240c5448a871f0a35044df89d71a3e4584a22864b0cee) (ReplayFast.packedGroup 6 0x3f1e6b486450cee45742078287051a1f140328429121652bc8104a7d9186091405a8efd1f8e51cc2c191b1127229f277ec3371df93f1e21a89010f36230c12280b51f8e228c2038409050e050ca5a4fc7886a240418a88c3048a231405a874311de12f47e388811246242a7e3c677097a3f1c3228409067224e44854901862a230c21a88c5048a02d43a186f70e0244a4480878523062d566b48583251a1a346b48645147644a433b83f9081e0a1c146806502da3a7c5aa90209d3f291c51f8a35003229145358525104654221fcc33907f201f474f5183a0d6479466cc68d0cee540c322840911420ce49178a470032291453585252a21240638086f7062a230c12288c5016a1d0c480906b19b21e0c8c191e5866e0a3c78781cca3071a3433b8fc70c8a10242058339051a01eca198a409f8f46c483e87c924fa291c51f8a4514d620749c549018dee0c544618245118a02d43a18cd9120235a42c1864514764a3433b8fc722bb0ce419883f9148e29145358f850f96232c9be4fc79ad21914207828700ca05b42f64d698c9a0ff43e749018dee44a4122883f0d4622043e594b100fa3f1c4808da699b310d426c879c94770cdc51d4b55832202da440c6a30672052c8869020862b230c21a8245118a02d425e8ccf0c8e192c9578a210b06158c0a48287062a43d4440947319b2101c19b922f148e01f451a80190a4a2d5266cc2870292333c66e8427057a33648ae86e1267933660a4918328c6003c81b91c71e0e006463d8b55a9ce33646444881862a23144618245255e0a1c32581490c8e158c21a80b5097a1d0c3cb8b55080e3674a34888105852d566678cdd084e0af448586e11eee3d9c007490b948e28fc5188a35145a511c0ed91e4862b230c12292af050e192c0a486470ac6333c21a80b50dee1c0418a87850f16242c20382c311420cdc17f9443289d242e32385630c96052495782870f9646546678cdd29de53948ae9037148246dc9c44315848a230c95782870dee1f2c38086470ac610d448582c311020b8c43189250629242e46182450c8e158c3258149255e0a1c37b87cb232a1c046678cdd084e534c53e48c3918624b45aa48c3848a4f147eb907d12160cdc05a948f16aa230ca398063118a09149e28fd70c9a050c6b453b998a631947888c709187230c4628245278a3f5c83e8b55086a242c19b80b50e8653042038f0f150a072c9dc54c1897a104449c8c0b292631847888c6ca78b2d5421a824512160cdc46188c5016a12f43a194911f1a1e4414184070866109ca498c129fbb316c9e28c489e8b071c9ea4b55886a230c5aa8245121602d43a18fdd1fae41f47a288ef048a02d421a88c312162d547ee8fd70c9a050c3ca874320fa3d1421994b589aa01927a2c677066e12f49ef939d1e8a2c34208948f880e0a24a604f45953e2a645268d1f1e8a5146a4388f49fbb0cdca928f8c96ab2484122890b118610d446280b50e861e5c3468b549e0f22cc3f84b5998c231b47888c4e96ab0cdc9d584bd0c8e53447c68541113e22cc14181e329a6101c10084110866109c9f593f31fba2d6460a94811619230e21a86f70e02242c461878516aa1e0c1228337114a231405a87431e0e3f5c83e8fd7066e4f5c345950ea7af2c0445d4f07866e191c7c68eb90506534c0428407040208cc21389ed1e0e304a9c6cc310c2a3082783d3fb181e3e1c4608a8f14b23834a824b55848a0cdc4528901066e191c7c68eb9050602149eb48c3848a1bdc4858337114a1c0421a88c5016a230c5aa88ef08663e3434586890d1e543c45d4b558dee0cdc452870116aa1e2c7838f8d1fae41f49c693b98d164fba9c6d295043222ec34d8fea9f1b191c325858302860192783c3370e860a0ca69840704024a5420884271fba4fcc4608a8f14b23c1ca438c0d27a6303a783cc5d18ca3c1c9e94b55a7be0cdc3a1879d09ae2d5433b8fd70c9a050c0328283080e109c60b948718263e1c6604b55866e192c0a180650506548c20348c3848a1bdc4858337114a10d446280b51f1a53640a186f7066e229445888b30e021d0c2c18eb900ca021414194d327ae101c100878b082210cc21388c31fba4fcc4608a89151e26fc52c8b5527713f766308c6729e631b2485c435048a231405a8743244619dc7eb91b1148e28fc51a8a430a4a1a34522882d11a63302292c03900760e6c1d0838f14f110d612280b528a23cec8a1890b0a4a10d419b828f001e1c860a4840e8a4b1ddc3bc94b4886b514436c8245016a149421a94d7005a229221ac6d911421c8447792a90f9210d42c1806494430914a8692ae8a4b5144292890b048a450c36c8f3b118a1d0c510877f21961374a48924d236241f43e487cf0cee291c51f803b00722914535881d0e4210149c6950894435144292890b048a1b6446280b5097a1d0c7ee86771442228445b8721291e1f2c2c18645050e01942f6816d0811288633b8a2129af0ce44524a21948e28fc00c8a45145a29ac510938b91960eac6604fdd999e291c51f8019145a28c453583ab1fba2aea292cf3b016a22bca6b884d0a4a3bcc283490ba8a21b6412280b512160cdc7bb87211b4d242ea288245121641ac2198435198f136c032490ba8a209148a186d928ee331c3b9876d1e76231405a8743271619dca4785830c8a54844508409081e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ae20fbca8514f207da761c3c925793ade00690369d3f003c0088ed69d1b47c40fb4e5d88ce4cb2702c1f5121135a64b389b105f533de00d8cdd8cb617a266cc2e5071d2d662af807e96ab396c20682e7052529f615e844e94f30af42054a6b802205243274a3f9ea2305a51acbab185e30c45ee820b27a528869e9871909d23082401c90906560ac44014901807a00e430548c585661f3a18ad28f081502d617482e522a1006e32d801b002a12c42598315118a02d448048c591de193483e93f107f633da05ac0b5118a006a50ed3ab278d246e2df886091871a2c347801084b3501460740b5803612c483e868b002212cc01b80b5062a24743268143123619dc12c42ff943a36445e64259896612bc25e874309a6132c267806514421df417f885b04b210444614a2184fe1e6445488a507f651a416182e305be407a50ecd911fb62eca48dc9330629242e4508406920312c43234315803612c4323801b062a231625884b3006e526a446c8b720f5191696088f4862b0c5400d84b10c9a050c264c8ef099e4a2a18ac68d003612c425980370c9a41f418a86450991200e8c484068c8b134c26784bd0cee4e749f593df0c8a104494788e5182e2a6468f87268c8b050c267806509a6132c3cf84bd27d64f7c05a87430c8a305c33b880318c2313c63390e51b21200e33b868b0022088413f82ff05e2101c40e833119820cac9f9464586121a2c008864504c23c123cdc4270c891c9e6078e1f1821191613f94fa89930c5400d84c909961e52264c01b096212cc01b831510b619340a1907d016a1334268879d0d16019400882ff04b209fc17883fb043e4f5c3c74315803612c4259803720fa193405a83150992223443f84b10c9a0ff41fd907d09661a2c00882f10e4e2292264c3150ef21db44468143016a1914267801703f6019440182c2862b050c26483fd09a60c542679188862b1d0c25e8411111a21fc05a8315099e4a3a18acb590cee524c18a868b00221e4e10f82f0899302d426486458656101c267880300c91326446887f016a13243458011285e096613f8259058513263c980170f3607ec2648644900709fc9fb47938e021344322c68b00ca004413f92b6886b2f641d28ba687f318546034315a7722d649ef93f325823302122caad0d8a38cc6d44037a0fa44a49cd801080370c5412283e5118a02d425e874307f200dc208801b199e191c32592231f1a33742a085831d720ff49db8433057a51fc042864529224fac3c985ed086a3b0c44f81c727aa4eeca4094d127be2c32322c6f70f1210d200dc3151252091401b83f91fae19341fe83fb028641f48d8831507ca231405a801b276e191445386a1001e246c3c793f1038e242c45384bd12021e4c2f68ec327aa4eec4668bcd16de2cbc62a8c4b17662f944018c5e9217246c1f293ab27d6229c20884bd0e8624043c984d50bda019476182b927aa0bc49dd881d161a2a7c5268e330dd63f747b88e3b175d240626e8063123e113a3c7c6f7114919161228315006e0fe47eb864d07f6104400d93b70cee12f43a186450f1e230e9ef93ab2772521c47a8aad155629346a08b0d15151e3e37b93f08c8b0fe412288c5062a00dc7eb864d028651fc0318935089d10d675593ae80373f5c8d88ffd1fae46c45218a6b119a19dc322801a806f0fe418a8245016a23bc01b92231f1a0cdc93f40379fae46c483e80370d423ff419b91d9001d00de3c7801b066e101c0e593f080374f7c7eb91b10cee12f43a186251486006c01b8a6b0032291441087d7086a4cf4702877b149e292c5208aa114e64e1221ad1b1148a1d0c37b876f0f1210d23c7d3df1fae41f433b8645066e523a322c7750f1e1e048d887430dc6290c5228435946a28b47558a1d14f10fe618a8245016a10d41fc8ccf0c8e192c9578a2119ba05241fe82bd0c8a229c48887c127e119162c1947f0ac6091432286e12a3a4caa322c58328fe158c03e8a3f0f961bdc32243f9862a24a44618435062a247405a8245121624041fc91b11ad2191636c933c87f3240405a824512160c5446285830b6e191444090cb251e1dec2f683f902da3adc4524901816a09144858315118a1bdc3b791291ad20fe42c18645081e369c94782871d6e05b44ed48c3886a0c5412287810f1a432c4804435862a091405a8efd086a23bc4618ccf0c8e4abc03e807f050e367448e8a3f90c643243b790ca91870c5448e88c2920b10143e748c3886a02d41228efd062a230c48291b10c9a4cf445486d90f9e101445249058c8a432c204877b06724cf2461c435016a091477e83150dee1dbc8948e5d0c8a10242058339051a01ec41fc937238910d605a82451dfa0c543c082450f1a432c8d8807f00fa41f449a91c4862b230c21a8245118a02d43a18315121620fc51f8b55110246c4326807d00fe0ff43e6890510c528fe21a883f016a09144618315121619dc4628743147e220447791b10d1a3a7a51fc8c3225210d441f80b5048a0c5448588c50e8623bc66c483f848a230c53e883f28e6160c480c64d07fa21fc3e6483f94fa02d412288c3062a242c4808435118a1d0c41f490ba2b2191451d483f882220fc44f88a3110246c45238a3f007600e45168a310732076c3388a789103228c3228e8c907f12f46b48583251a3f1c41f88810f96242c143842900c9) (ReplayFast.packedGroup 6 0x24e04984f5077622e442e8b752679354e5e485f511962c9c5b3862507a60694021810f0252049c5f09479017203d418c88c103a22a1c2088d1f13923d1c71190e308a21a1c24d8595060a476a0bfd553110a43946cc87950f2e1d0c312903716d62b9c62b8c5b0fc6232c0bf8d53185e54cc5e59539118218641cd83a10cb62e545f181a50086049c079955911ea2aac5578d4114ee238c78b8a2302c24e02aacc81d290e4e84aac91c6aa732f2c62d88cb18ae1f8c5448a871a82347c4718f171d2223d487588f90ca210445fc881d08a23ddca6c83d3034a010c09481270936525418288c3190d54ce87288850f2e554c81b87951b32316c62b87e302fe354c94594d9972a18646174d538e861a248458bcb1aa653644604d5398b6232c62b8a89150e350468f88e31d2223d487588f90ca22fe440e8c8708a2354a845c689211545863288aaf0d7229dc2e1887082ff19dc0bf8c2f0c32196caad8b9482ff1d0c0bf88c122c22f2ca6cc3ad07422e540878be2a2c319dc84550ad8b861ae2845d161211505fe2fa8c5b1196315c3f18ae716562dac3a1862515122a3c5438d4114ee347c4e488e31e2e338c3288411277e521c41588f3215a1a1c5e58b0102fe3a446ff855d17f253645f153bf82c2232c43988711e8e0a8c8bd85771f1d42b662d8c570fc62a246a088cb11c6194433b9487160215748455037aaa622148728d990f2a1e5c3a186bd206e31a4411955d290223041cd90ad2a9e186432d8b9d233a06940218bd3024e0e845f5953301e6010c0d2865b233a23d447d93bf27c611449d091db060a087c132849b24d6078c9478f5189aa3d42856c689215a2e741d6953917a542b6344839b18d2208c35e87432159557644290372aa643946cc87950f2e1d0c33b865b29022304a9c8bd3075a2e74aadc1a52aa31ae42978cdcaa734584945908b173a1864aa750ad834a010c0878129024e2fac05580f507422f4c8568aad155e29347198a771c7e2a046c584df040254e2856c5c9215a300427c84f5007a55448ed8219263954e61e381a5008604a429b80cf0b86175443c806505e654f2856c3c701262fac2e48c012aa2368281bc6bd2aa622148728d990f2a1e5c3a1849f119642b4a4088c12a720e6c32d881d290e40dc9d086890d1e553c30c8b992516069402181272346476caacc46f043e0c14178802904c942b6465849f0d7a1d0c33b9481118240dc8b090ad2a9e17ec2fb86190e262e6452a928b1a8228345e7831706360cfc7688bfd161a1144a97516189aa337281bc39b0cb62074a4393a1190e34bc323855d215a553c30c8b99034a010c094812702ca1cfc0c491db292a47749b88309043240da856d08b179e0eb41d090ad1731422e32d8ef722c23374aa8908aa9031af4a404d539eee354c99e4dff874237faaabc28f0399555637081ccaaa7221449d4ef791423bdca2d555183de07943338559199e4cf2aa7cc33093e30daaa6c61b1851552e100936aa9a70cdca695549897a3372aa3c337081955161738408aa870c6c4d6554194be2922a9fcf2f10863dfaa9ec3c703de099277fc8d31dfd544e45c83bb16ea2174a89553b97e60c6c5e25539aa6623d25bac33316e954cea998aacaa6f196c5809535a1963372891c8b9224554ce5269472aa635204460552fa51e5302648ce7f1922288aa96c09705aa23da7e3c7f71f8d549e0cd92b8aa4b10b40f7832b06c5548e3f784191e2d5486610861b172d54760f182850585544636f85651519543e2ae9158aa1b11442074fc7885a0c2c14381ef0585354e0a583391f8e354c207869f051a00327bbc6e1066e3ddaa84d1591dfa53ee2ae928ea9e70ce47e354ef906613b438952af8cce4aba6afc2851abd22164428cf6a9cf199ca71c0d50bd9536623383312981449645c9124a9af0cac8c494c0a077003481d54d19f6623baa60c409080e050ca4d5003a0063d1c16582d504912a5e36f8a96a96b15f437554af92722d5aa4dc28700c9524e6a08a4b0fda49b42bd8eaea91f15742c95481951251fe525947399ba38fe3a184bd1c7e006a681c2b11a0540de1418475206d51a626f80d90c15513e2d090b28123292c6a08090a887060c0b181a6a86727e4263542f88ce101a76bc1db1a4d2bfe5558aff1dad501662b8e0d18bd4fde97f8392a54b4a9458c8ad8a7af2ff42e48be6a78f29945574f1b97662f9471d8c548f67350453087b31e352bd60f986d315ea1c2a9e2c0ef00714eee194870b06ce227c36a86d729c54ee63638712a75f338c2d28a751c66383a9cecbf917fa2e945fd93d117ad4e2e28a8e0ea713191c327866123b94e1602e8608a6fb2f0c1d08bdaa65b22e4733532b864232ba987c41706360fb27e7c6c91f9d4b061d583af17094af630d8b84a183082486052b78c362e7a945c65b233949fe30d8b9c8f67106420d83e70f663e6293ec6ff003548be20b8954a3e34a3c65151e597a60e845f551d9a88a232c60a5183a90e23da8aec427056a101a872ccf70dfe3372864caad1c660962651c331261d2d665ac8ca2a0f711dc23a800ea06f0cdc20782f10292003a6f9c3391be540868c484089b7336e447b4ffd834a1ae22acc64b0c8e050c2ac80649fbb318c7278c689f8f052c6678ea70ccd3d4633385e89daf350478d4a79884e3c3ca6944998932)) (q (ReplayFast.packedGroup 6 0x494a798c4791e613c4e18d8f12aa7f017ca9f4ef590aa3bd2a9ec3092a791be638786f8a95322dca5450af863642ba14ac295190d367e4688d9ea7670cb49d9533b91664cea959c2c125654d8644f93609c2f1b7470b521d8da2487289cc8b1227148c636b9230a4cf22e49335227915e489a919c8b92465341e45a8d06a3270ca48c950078456401a7b1c6e11ec5203e36b880ea89f15bca2753e7867a4fca9f1c3b327cd4e0e45e9382969322dc5a4535b8d264d6a968c32d25a14a9e45692a6a46f021491b50b38ade42ca308c6d10c214c1e47893e2921f243c983505d896241728b9c2c122e546a61e991a8841b209c1068714a7a7209464a482f905e08449e95593813a522aac8c5b50a791d5eac887570e9e2ed2ac8cc230ea22ea256cc1f315b138262f08e08a30f07b48c3558f905a418c5558e8e94f7268c53d558d8c2e3012ac5d39b196a1f3a9c0d38115314e969d28910ab1306140d3548d873e2e2a744c8ad1d1150563ab8baea0c32f240158c528c934394830865b19ba5234865801b0b1e50543245023a04636a27b2cf6518d5561e1758234ab0b31a44118c70ab0731344118c52a9c3020ca7054fd8b22206a59cc6d716714eeea7e8c528df3521c40f8c648deb1be437a93baa80f003ca0355818b5a55fe2c080d6aafb24dc60b557ba92a2ad2abcc2b705720da292bd25711c555de9488c02a58f00349635291a5222ff2abac1bb007541864999060aae72a7c78b5571802a0402ab7cc39105a30c2ab6d3bd18a555ae1ce8bd0aad3196c323556781c20e8c1bc556583e20b0aab1d37b158155864928c12901f203c0f5870aaabf07d4385555d83e650929d2c083274951661389458a96b15eca5a485f8106020442f5061a1ca4182aadc667246a191aaacc1a10d71554e0f88fe4a73b4e745fc8bfd103e2feaa2cc12b07e52bd61e38af49e971b147a553d9a8b24f64a6f55518ac62a32731ce63012d54e665f82b3089554ce0c3818f024d54c660588e329e71f8c608465f8cbe0be29a3d3470c193fe6006800f1ff228c2a73c3c703ca0daa483c3c7120d4dee2ae937aa91f204467b5061a0c21e54a46cd2f0cb654040c19550a9030c2424d52139162484aa3fd2b90bd54cd64689334a8b711f4a79807aa77f060c0b1948ca4872d3420b9242a61f234498753858c9617c40c592b89e7f158c79f4ef391623bca9c0c8db2a852b2654389c9151e296454483a504160c8456452c7801e004451852bba70a191a88ec8b3258d418649080929deb11ec7bb807c921b243488e40378dbe159401b4df391420d9268ac0f1007133e648080f10c1924f652c8a77104e025c16488728aeb0a1c6f98cb31489024e04989310aea305a442d4b70be115d604990e50aea24c4605465f941226da2bac575127a024a2bac0930aea24c4606457581263bd467c865f0aea43b466e8599a0ee4d5a2bac88521ca1e540498ef519f233dc3e9880102aa41842878743257615d446083ad12622e2a2bac82315122a3c5258a7714b2345467e926d21be21c454081dd0aea166295dc6bd0e862e641d69530a0c324c45e045998b32418293dcbbf075a2e226f9c2871be533e6049893119f1439e17281c304693e9646b8fa51f27235c7c94cf99826303467b87d321ca22143ca80930cbe1d0c3cb8ef5257630440218cf921da49ec66e88c109aa132ca5e839b27e6205487382bf05764d4e10d8264a67b0af415c8264a577024c67b8e3f100144662ae928c9c7f03448764cf990461d0c5448a8f149629dc52c88710b861d0c35e88231c7e33e2845c80111dd40de06881729deb024c4988ef518253d4602f94e69deb024c4988f50819f033c77a4f518126439444287950f2e1d0c94590ed19ba035400d84d51ea223b440a93ab03de38fc56c8a4f151e4fa27a8c65f1002006c477865f1f6623b42ea948e9e7f2a349574093812631c44428c6b21ca314c62e8d990f2e08dc3ca87430c4a3cfc460839b127640dc5ea9437075a0e845cf81a50086043c0948127187203cc32d908b14aa44649ef8b312742119c982830509364a3c2138f50a2330e6c3f186bd167e2bec95d8a9f149a35840ea8341113a17e42f085df1b1a1c4c4a0882722314aee57d8b7f1d22288c47288e31806104420f903d08ce0cc4651856d080e126c157873ea117314c62e86bd28fd40de44290e50f2a3664049893b0f2e4a2c5cf8619211630e279fc09321ca314ca408c5c9aa7320c0bf84cb28b505fe641919d26a64ec2049d553110a43946cc87950f2e1d0c312817f15c62d9c6268c4918a2208c4658093185a354c47a8cc115562abc1cd8d4114ee186479f8b930cb6312c94581a500864e84a3c8129024e034407991db060a11bc10f849b04ca104493582bd11ca11343e995089aa705fc87288850f2a3664aa98c51119631246268823164e2d9c57187430cee354c5e4903717260eb44608a89151e2a1c6a08a771a3e196c32590770bd6006c3e988e3277e3c5a81bc1a50cee196caa84d5382fe439444287970f2a3664aa98093185a4a2c30c8b92812731444658c49189a208c3a180931982422c5e49479075a4aea049c6890bea31446248c4d10462c9c5b387430c4a422c5e48d5317260eb44608a8f150e29dc68f8f4708a206040498be11c461a1c67187d30cb634bc00d90770bd5) (ReplayFast.packedGroup 6 0x192c9c2818b24fa58ba14ac0b107061a749a786a3052a22bca48865b1aea34bc0c7947e8d47213436c869d2c9a3cfc66992e88d4331445e99033177102c61c1869d115e35d469794cd01620624282850319da00f49c493ed1de5120e44887ac87070e0c32d868d1a5e3294643934f0316141c6bd904e87071a84457868d0d46489c36888a50706196c48b93bf0c8d0e0e45788451222598c39c89230706120a9dfc6d12c3e3ae438295c12c05489e34686a1115e196c697864721964e1491389111242215c9df957f0d714e963b28c1c890722bc48893a509061b6cb174483915e244424193a505d6141c39d5663915e020cb3151c38eb6313a70ecc690eb2314212ac309093609541614b599f0e0742351c65b0d4649f42f446a38cb61a34a9a86468d4322bc5ac86d9109a3bd43508f3f269e11f48e146a1915e1a8435191c296b32484457868d16b246e432d92230bd12d663468b5919ba006c8658e1d102159ce19b802cace3109c180849aacdf1b4426991b92cde22925acc68d2c9a247432d8d2f0c8e333c0a48b5914824bb430a8eb696b322bc5ac566f867258a25acd61f0dba2d62b36c75f0ec22ea2b35c221268559a69478406a7134e242b491e300c24772b33c2210e7559961958909085a0ac420656639222062c8f1864f096a2c829d2c8572749598619b93b6acbf0ccc9db565da2820e62b2dc47f1221336e1998cda9c4b292c6a08e250ca23ac2aeec6d32479572eaee91952b95596686587cd2caf432c37d87d0a2df21448b74c9b9152326ab2ad61f096a5882b29c8510fa1594601e803b00fa58a439d86d910c1593e1e8909cac9b11ec913564b810201ec19c95b49bc7378c0074e559196395447a564990a23ddab23c5bb0b7e1cdab22c82119dd590e17282e9203d56d6ada840eac830b9417487389d6730e45ea8bed1d662e7ab1fc2870fee1f2ab1ecc23104230827fbcff718a558ee29186b8ac731cd44474f4180c23d02b1bc563109e33c2b1ac5b90b6a385ab19c283081958c628084baac5f58846bd8ce50e7158b61778860a78f234c9e3562b9042234c3ea86bf278f1ea49e38e8eac5300ec01e873cac4f1414a3d562597920c645f056238e7a1cdc1768860a4a713dc92956218e7a465439b561f8b7216d439b561d8e7216f439e561bac022e72b0cc6c50f55531e08986b8a82b531c6064ddf9bbe3074a0a8c489b6b232c47c8db51e2d585e450889f2c2b0a347714b4591962d12b09c2bf03f915663338558ac2303845c5560f802e3edab06cbf717f2300c5fe849f1801582e3eb952aac13068c0b956078da60a1c7e987ceac0b011c1375603abf21c142c38064a6cb4d943d44db9919636e2ad7d5af185d58065ca8b99093e2e4aad5d5ab181957fe08c86b8abfb1d3c9c755fba2e61032afcc709057e1c12afbcbed29922f8a79cc3d71e71537e57094deabeb31ac3f18c52a3fb2f2c5ea8bd323fa2f221e5c3cb119157ce030805f10352bae5758b2f16de25a2af8cae3164e2d9c4b455ef8b22205aaf6c1ff1ecd57ae1ea8f38abd322ac07b83c52b8a412aaf3c307043e09b2af2c20b174d46e636b91b8aa8b551420655e381fe476a842c337210957861b987049df70f5c77d55df87a23beaaeecfeb06251d5e3ab8c5717621da460f51e38c9e478c32555db981a4eb460751d3866211d48e9538fa71e383aaeccbe117ca1f545f355d78916101aaeac3191709574e6068eff181d57466068ba7181e082c9d655cf83e21c1aae6c2bd03fd572e171826cab930b042274dcd81ee3732ae3c2bd230157166bd83949c7338e447b50a9a152239aae1c5630c99337e40d94fd19bd3b964028ee4ab83018402f8816ab7f1b4c19581ed2aad56f602f81f519e956ee8c4806502862d52522d1b1148956e63c483cf24c156de385801b0e0d56d67538292a8b70cc41c853b989d64ee2886c8ad07863ce2535c47d14d53bd677a833902964432535c14914760204351945b0aca29aa77ac855051a3bd436f95b38aca1f42ad8c8f911ea114440e8f76ab5f553c61654c9a9922faaad6c8d111ae31c2ad5d4c7181556a60f9918705bf09bc13582df0469424e3699092ab4f05dc76d55a5879e3ce2ad1cba725662f62ad0c3c12649567e6da8c7294830034008800f1481567619988a4ab370c240f891a8ab33135c03255978b52166c43b55959242319aa52c7e703ba33f246dc7d711b545de8699176a503004c9404d0991aa342237ac6f70de93fce19c8ff2a7eb1994a5252e9916a4ba299bc193266d2c5621c8b14a5671d449fa46f990ca1be2919d1732565385e45b8e16a3d70cd49195193885e464a3d9c8cb0f65344646a91ea95ff459468848db91b62bfa8bbc8d122ed2b263aa8ac8a3ab1b148ea4edfa2ca3b7a7adcf5b0a654a069408152a4d322d4934429b91e20a6a769c8d71da51bd636886f4927b1d1449e4d69811a35a27f9c8a31fe52d561958b5494f30cdc53c4f4d83123d32a08c08128215296a528cdca1870044861537991624de2973c8b925cd4ba68ed92e8a66f020499b52dd82de4b729b6ca9526d932e63df8cb8962b017c58a4b5d8e8e2d72024c33d00910836364820c9ff300447fc4c91919a3242401c063100552f62f394bca7df0cdc9f752f38e664bca9aec6c526b937261db8dc8a62f4c5c0915253802e))) (q (q (ReplayFast.packedGroup 6 0x54d6110830504d954060428081060a09b46bd849aa9234ad49a48064a8db56bc61c53f583ca086c135411f802a0422076c0ed0332047a8dac3ad063e46d293eca4b1a4e075473f8d410d7e3ac470394b50686107c506895f1f8a40f28d8c6d10ee21c1285fc0d52167017c9694ff38f0e497a4dac32b06ca462c06a82bf00c906ae0d582c9054208544da82f88713228445183888a5b14b445180430a4e3eda676cbd71d222ef232fc6d31fa61c2c0fa81ed248a161403245978da23cca163c5970162189432f8c7127be318c5f58c6927d6314470e8821182a0b1c7f98ced173a0e9c30d916311823a1c6138a890b3637ec53089f32a0133b632d8cec9fe730dc32d8619173a33b60d2928b0d7252445e9465f8b2e19943258647126254d433280b119ba42fc75c8583099652f40b280ad01060214946967319da575a2cbcff30cbe165c7f9868921ae24c4a0045979fe6165c32fc93118d9165e33b80b10c4a165c6388c6318d2314470e82c68b2f24c47f942c791a6208470f93a30d7e1f546608aad15562abca958a4d14c229dc376918f19de21c411e82a10b2e42cc163865e9fe7304c60891b11fe649f43a6876521ae307a93ec67724fa574c556894f27d223049458c7aa4fb1a2405890d727f546c67f98c11016231dc33b8cdd097a5a427f9cc151fe61b44332932127ea136c9ab927d02863bca7f9cff327ea30527f9cc11182a1a3c345865b0cee02c499084bd1fae4d5c87691b11fe6470cb484ff3899613547f9928d0e7e23bc15a82bf080e547ca365691982e303c60593a38d7e1f549d18e1ead1f3fd460b568d83ea1c1aa03c011280d518e42a9462ad171dcc720568994e621eab43c74d1c9d290e008800d001e290ab42cba7075e2e2a6dfca0d1b7e0dd2b41c04105f226e450b56818da24d32b3fc89f2b6d59f625a8506a5e70e7c8545139a5e644e2b3dc807111d59e6368876d0e6d0fc609c81ad07e1025e4138096acef070c1165675a35206ec11a566797ba0e845e2566397ce0e845e7565b8dba2ad2acac2b10525025e1088096aab7088c9a155378eca1d9c5d454e98482319caca8c4c84832c741208bb6a74b470c6338c4d0ebe308a8e1d3a523863092a6ad20706e94e963ac93a4932333d40f8806483bf26440ef53ed8db21df48b7532587364c947c34f3f9e7e307c3af8c48a70b3de4605534f92e2302a99fc77f2ccd49c69b291e3983e1d9462b40b1924202c2444c88905ba1f2a7fcd27911813bd61119270994b478c3274a7f85261e92535c221008609a2181c3030f2208640f182668f2722cc23f822506660e62346c3c10086579a223cb4b21422d1a0a6c3070f2502c63468d2f016202b487640b1aa6e1a3432d86470aba247405890d7122e34bc6438ca5088e4a2c66e85ed097a053403d93ff167a3bd49a788ff18ee249499f87d3181a304c9f48a89149649b4605414d829a4ae4a6b846d2389111ea9b868d1a5e02c486b89170cb63294643814d123a337425e8a7f00f64ffc0c1934f0d7214c434689172a6e196c6528a6b016234bc0c18925088e1ae42e1891d21ae535463b81892ab6191c2f68ef5017241dc75f8c7b024e23041ed8a89151e292c6a089bf14ee4fb49c2881d0f6e547417988790f5e53aa53fcb4d23b63fac9638eb7239e003c69a8ff9004a00f453f904f238e1af430c903322ae28b46ee91c4829b020442a814d00fa1b84a7455958ec22ed2a6acc67189e31b43f194d4a70b1b847f787d324da2f245fb938518a153566338bd117fe313c6368c5929aa3ab2932d17324c955fe6288d8f18b53bd64599086829b020477a814ca9d3018402f8ac110361594a74529b8f164a6a994c47f2651482ea7f920b170954de058865b0d1a34bc86b89170c8e204466e8eb90036020c2e785b50d7214f44928163034e046c876550198c631a47a58c5aa98b07c413351e38b6a12d48f154c390be062c4884f0987a63c22695cd2b118152462e183a11d0d339e46687a919ce2c32a3fc6d11ce51ebe6348bcf082e2ff21c1c38317f1120e24187ae99af0bcc90749f399ae27cc859541b98c61afc62853eda836316a783c4f7097539f65e78759179119265e68bcf1e3a2f4a0a3c77f04cd02c648e9561124239f4783868d0cb6321c69780b127da1924a3f955b028e1ff4913807aa8ff1a349f69500a8c722ccb2d53ed8d1a3c1c32d8ca51a5e3bd40a491db1a6a3a7a73ecf070cb6329434686470aba035c6978e7d27d9506e62b8bcb17f2536c62453ed8d1a34bca0d95371e0e196c6528ef51d3d4efe65a94c2a71307d47f253859d2239a43e986510f92321c325855d267d3c1e34680b10cb6191c02e9463124a3c1a9b2c74d0ea6308a783c68d0cb6191c2a08917016224747838c2518c231646368c352b2a1b14466881f0fae4d948c64f079e0e196c87694bd0bd13c1e4908f0725164e0a783cc05123a1a3432d8d2f0c8e052478380b127093c1e4598331223a11e42dc94c5232a0e44783839907c6045c2f5538598f654143a988c1151e296412c52e9861607bc13752278dae07ac3834f3f8e8e1d4c60e42958e9a0a52779cd4d00ca23bc15e870699db0ff467088ee8f5b034c1b546a3861609bc15f888e8d3b0f3493043839796105c62d42958eca307a058c38301621a8c34e82950cb64d3c36c88af194a) (ReplayFast.packedGroup 6 0x44fc5664a438f0e009426c8ab10a7e1ad48154a41890200f203fc085091501f62f485ed0b1e1cfa03dc07f00fa01ec01e4a378b1e17a2518cc1d0faa3082516c7611dad278e3f0841d1e2d0aae1a7834b02ba0aac4f14a2b874a082c7c04a279b0a20cc2d28718938b226c44b87551c7623cc6574957950e272410583a5151e29643aa871511320de41ba817d0d8e1c6486789510c2a03840718fb9127e255c8604901915e1dcc368873c91f70abc134483f8bb21e4429e46af8ef24532158c96d138900f641f800c804b3fcc54a401981a20684090400f8baa2ca2006ceb70d5e003c00680110562006451b803d23b6009448093871eae19dc8e388b1260a218c4118011001e00344608cc1150e235c46a88d31a3e28ac5138a43218623ea012ceb70d5e003c00680110562006451b803d004a476c9768e9f0c32455c5188b4d238a230452381a515122a3c81d81270242292c4df8a59077a02e4068916b145a0c6429d8537069e17540e781db00ca4b1c3b88fe5238e4acc5214a318022003c006919d2516034c328866b16ca17bc8e788cf09b2324c5184a2d897a13648cf8a308d5f47140078011001a00f401291db0d5e28b4523949922d60e9c5204a478022003c006802523b64bb430c8a419bba455a357c39b001e0044006802523b60ebc6ed915685633adc0078011001a00f48ed82b1270e4dea158c2b11d6e024c5b291c7146e003c008800d007a00948ed86af148e290474f861b15da2404a4c91570cee4d6c8b58c8311aa17a42f78b4d249e19ac05c83190742473c0e88cc124862074416963f1485291e2ec85368d5f2d948e38a37001e0044006803d23b612f482e86af22ae186430d92ed14822bb448094990f061e4433b935b22d628c481d8f7311aa082c4608cc1275a2a2440e8a4314961f243e9926c8d5f471c357800f0022003401291db0bce45f409046afa0ba12f45b28011001e00348ce8b4d0d5e3a7c3c18791146240ec1d581db208a293c54796b68d5f46745a68a37001e0044006803d23b62bb448094990cee4d6c8b588d50bda0e840688cc1103a20b47b08a4285633adc51b800f0022003401e802523b63fac5238a411d3e186c57689012d72455c8e3860f191622848b59321280e136c35785ed233a02e40688b4d1de601947b78cf507420c648e782b1057a074420692428d5f1abc71454078022003c0068a411d3e24049ad868916ca235401e861b22ae322c8b591db0cee2bb451b905d09ba10ac334919d169a0e84660881d105a1f245214a47801e0044006803d2ca128de0078011001a00f40128743148e471c51b8eb70ea61d34a034a37948e471c3a1800f0022003401e8025126600643a2874f258e28dc5205651804a3eba523c00f00220034b5d8a47126622a43a18011001a003c48e9650ad7700347f5800f23b6004401e87432d72009474f937b0a7600643ac84d9258d5ae657688b50e795ade4608743001e0044006803d004a32243a99407a80e3ebc520537b801e0044006803d004a3a7c2ec87770a794de644f921b8ffa486a9bbc5df0d962832861c0b1260a228444f8451001a0044007803d1fd63b8c14396b726ee01942ae937b26f21f243238fd30ffe19dc86191cf11521cec8ad88cb1d6e1d0c8b58cc1074a0e9c1d091c5145a455c5a695d71d3d5ade450845100c254bc8e256b5882223bab59c4df0c1555ceab985ee99f7064467d8102ad6313f430556af8052021c1324f018cd23c02b56c32924c15aae07a80f11bc600e2b54c8b50c0e0644b10569b86520cb46f793192d354946928873ca463226c1d6834ca3d72d2428182230ee622d4368961d2ab647acb148333144a48c4af15171914203548b85021914240826a2cd45118123168b981710dbe163425888c500c95a9e26985f122e61c2ab52c3c72a49291601b8a4496732d8c0588b7e8cbf2bc459c8e771eae134c32f9028aae716342f64d059a0a55ca566c8f911ea3d3c6078451103a0cac36c8f77165a2bc456656a3a4e6476ab50c40d080e062c887569f88a2101c51fca3f17dd5a7657e8064ab8b22ac1e29001206203dc64583330b761214ae252779e262fba8e8cea723a210227b7c6891edd15ce4658eaf11ce15cc0ac9276ad370644304521f8c1e18240c8921e804f01840318027002607f2993d3272295139e94684e708115a660c8914a9db33b645f7567391a6235461f5633866e58cab1cd4cf00c9188e45586231ae54c9e04181911b364aaa90fd14b020217b400a867309b902ae45585ef264e02ac00a8d73243e183aaccca971c42544203ac7e500e955d65f68c5d04162da29acc1f500c94b260dd8fa2a363088c68344e7867259ca272c4e509ce325a8d4c6912591362626a85f2910f3fdc9dd45d7ab36566229cc26d04d60c240fe42558da236245a4847119c903b602183d32a6a0c349ac91a91fd6066407682bf05620af4a99825481db010caeb830d07a64d648d4821d0bae01940fe80ed2aea13dc2668539110e46c2076c3d3018603b22ebc06100c6175c0fe84d706e658e429c5697914612eab3ac3d3008659d413655d7abae3bc20cfc19f1e695a466338c5912e63182aebcd532bae0ca4b48569589e614dab49c3d3034a3cd2b48c0d30bde241c2c6919cabaf2dc406981990bde4674084858d065e241a049c0b10125)) (q (ReplayFast.packedGroup 6 0xc44214842701de22dc5d8849f25c22eba077cba11f0e0e6c7c283ad12622ee449c8bb5124a2eec0158ba52dca2e0c19881a506221044213928f085239bc95f839101de0804280814f0a4a2ecc78e8a9f153238cc68f8e1f0cee156403d822917621d344b945258a4a0cc459694aa8a4b199c2e693da8a03103c0e182e5045e56d4292803d0db24bec28085570b9a4ccc2e0858f1eb10c46198849b06220abc203431186620c4416e8406adcb11cc2338bbb00562e92b71c81d1689468636c91a0adc320847695251a4a21cdab6fc20b1c715b7671a8e3a937726ec31a44d18e0a1344032430f856e0c3a34cc32d065e01ea064c0c900f51a5e34b86990079580e3b7960286730ce403d52f98b76064401e52d584461de47638fb5031e472c97c92d90dba1cec07e80ef2dba4b5402386a303fa09aab6ec2230ef21cec939803d060e579c0a3852b2c26223a98dc3c12635032e382870709b6134c0f881e700ca01ec06590b2adb71b4c8428da71f6e0ce4269807aacdf59bc7db560fac3a1cf47d194132c1d48d64208843007941f691a907cadb3061c0c28398a1f743ec47156d78d7a1b0c10a407f810601fa261c94109862572b6ac32b08195b4e3e585b90f9d3cf64278f3cada31f2c3e885870acd5b3e1dd8d58ad9b46241ae9572ad9716342f7511788ea445ab64c8ab0a0a591c95556c7810602142444c9f993e3ed2b62cc23184e307424f8c1ead871034203818b09155b061eb9108ad7f208c8af447b88fa11ec01e56bd881245740b48064ad774b842f690292d73032c03d4ccf990e333c03d56b7a7be5142b54c6d11bc21c1c2c79184aa8f0a3caa355cb906a116447b42738d8e09ca189c3130102572a94dc4d9253523ee0f188fb29c95a6e27b9651899614d2b1ccb990c3230cab14c03d044e4a6442882f0a2371a5488d56058db6140cad4d47b0d22567e9c396a928f5500e9c19402aa5342fc032537ba6f62e6c99c8c2522b6187a970d24f25c1501e0c286b88ad716dc2b5537ba672456c9c1491b8e0e1c140fa8cc690c33d9c48d88610b7a51ea8adc8b50da2165c578915aa6cf2e7c4108b96845b00f41169528a6674bec3e491430aae00f297fc6d10ee24ba2976c2bf03f14ba6b2396209b971dcc6e5515bad36456a963d3d718d537666ec8c3aa5674594571526195d22392921c8a106c5476e10e81cca39f11ac20351c7909e4716428803ca33f11ac01e51518cf630da6e8d31922a237446bd51698e7258744305167973e0e9c5f6515b916a0cb498c860e9d7b2f9c6f9c3a7173137663ac8c409ba3064c75e4dcb8da2498248cc82118cd241e3bc830d04cd058e45b92ff25e100b6016803b00b3163c437403b878e3dd495a9638805b0f1c45188a1065a0cbc016962900b200ec48384d30b1e3efca4880d306b2058a483c03b005a0164450832f065a228cb1483c71d06204418689070b0e164478385f101a60d64b024907807600b402c8e8310223efc450832f065a228cb1483c72922019406992e9008e13dc6e5403b805a0164450832f065a228cb1483c7125e00ec741848710de2054a4882bf01a62054184826f04ce011c11084f71e0e1cdcb0f8861016215aa01dc3c709a6163c243881529220afc0698162805b00ec498877f0ee6163c26e87791022459c572802d0e4a034c023953c807700ec437c5910bd100ee3b987790076065e498881080774ad43be877f065e0ca4195832d11420f1c3e9802d01aa034c4008065008e0c24a9e82210e5200ec54b96970ac200f42f48651033a249424d81930c124e0c6368c4317d22ffc61a8c6f1d5e19ecacf4059805a0d6419688a101aa200406980cd0db20f1cb14816300b20194184826f008e13dc78387b70e6d058e2c784cb00ca011c6e8405991421b648b780630b0e45a425d8f070e6a011c135402d8db2058c0cb88a122de00b49318058832f0f1c1b2890722e6456a02cc3c724b64d9c483881b107a45a2016c163078e496c36c87f9100201643ff866f1bb20dac6f994e7136a0cbc0168cb50be2132c25796570e7a213c1299195032e05cc249c18b0935058e1e3925b0926058c8e38919100201643ff866f27c60dac0b989b504be126c0c5848c89271dcc3bc83c724b6214411091c524b61b6402c87ff0cde37cc3a090f50be1058e3bc8773233e0f1c01e884f238e200402c84931bb2058ca738e5b065e00b42b0886ea38f1dcc3bc83c724b64716a7e915b1035467e1e3925b032e2004a4894fd22b7163c2f54f219e42456a424c8b704461de425448479092211c01e517da1d2184a8b5c51b10e1455e61b914d8c322e72254c6d90951430e36c8f60a07731b472a8c6ea0470f0c88446a78d4a1a9c27e933f00793fae15783109fcb0edc8254f6f8bd217b426a80d500c93d5e328902a9deb1a5401e4d399a3e272469c8c729daf0c645e04d399a723eaa41fc043107d3a8675081ef25a53ade069906c92f3320c2c689789d3f186c5c5497b83aa00148a3834b02ba25ea714c8d711ba305c0588c08890311fc2408ef500791a761e680430f1607cc34e91872b523784450832f099a58a26edc8b52ab647ac1118b4919ca063c1ca850326652d9635386a5007922163338884969b00c40198b69161d0b6647a82d911f12ca63c58d9495db17748114acd97da457c5ee4a478cf6) (ReplayFast.packedGroup 6 0x1d940204969a9262d744b454278cee181ca1388f4adef1dcc12a8e12a74f02c49d356f593360852261d0150dda1bac0ea84c2ade72f843ac8be6ade31b6c36e9494812b1c7404a56ef9fa6246ab76d24f0bd142467489091261d39060168e40add713f4ad456e9a0da19ac06890291a9a5b969709227018d5b7e0c892faad6f1944b25c5ed2052031aae5c78b247956ee06b85af0d221822ad6cf4b0c52238aac6c4df0cee18222b5c50320523e7c30486690ad555ee13f840a8f6720843d94ce78f42339a84fc0cd213d3f3e44c8fcea98723c4b5b4a45816229125acc33d16b115d60588574853722f414d54a5831a530aa2bc6992af54ed60589502a64b235cae55323a64a31ea444c2e3111137361998dcca22f0514b2547458e8a5292861c32d27693f9641e90c2812f1d1404b4f3181623cc2715c331222d0cd61948fe482a72134715414fa6460336199814e80f7033403d413f827e01ea0a2c14500f503f607e807a8187030c03d40c7818e01ea062c0c500f5052e0a5807a815f02bc03d40b3816601ea056c0ad00f5053e19a807a8133026403d4015802a053a009c01302a54c9e009814e8203004c08041038026040a082c013020904260098108a633079c13282670f16011a93fcc8911821d545da5261a4fe309a6e0c0d10cda3702646c0431919396619c8da6815739643c493191fa64984a2b8efb01564434311866d264e17b2a2bc7fd1fa6545c72c9261263f24dc603958d171549863c495dc9cb356b449b87f9182a1b4c3f98fd31f422474add8eab126e1fe4af4924b26321ff43e98e592b22515c98f4e599cb2498433d95c5978e00ac5fa531f802619b42f695c525564c7c0b585af0d71515eadd86d30fe63e8448e8eab126e1fe4af4924b26321f4c33b9261a73e512c5558d4124c1512e47a9457289557a648e957cab7724dc3fc891d0fe63e8498c95bb147e11447e9866d0ffa48cc77e96baab77492c60b8ffb181a2f045d38bd906320e74b6f450d802e1432ad6c7872bb9564633696baa81f2e2c5d383a317b14ed60f681cc95d32ba44714af195e22cb403d53b38cf6301a98cd0bf1fa5375e8b78dd690bb22e442e8b7500f53e867e98f511f42435c71f9402a0fb199c83e4f0ba1b20bd47854141828201ea973d5ad166230027d0c7fd0cce1fec344864b0e7e17b27a8c7fd0cce5aec7e992e71ea23e82973c7fd0ff61cfc8764fa18ffa199c7e9864d0c961edc33b8689263238fc87680b90ffa199c9d08fd501621fe43f987d320563374a098fa1126e55f49738bc0a63322b466d52e7a60e0cec51f9251155a49dc4e69464a5b328ec9818cf09fab3f4c0a187fd0cce19342b287bf067210347ea89da86730cdc19c4dd7807a213c6eb5247805a5a2a855c4112115425e63488cf248e02c46205035a1562ab2806d0cb15ca10ac3e44f8d81a642ea7a1c31903b64032707c77b0bb6326c078c0f125b1374658883d1233a1adc72b4d979b2e0d2a6e7d6e50e3a03c49c34a7d91520f148008c8b0a0a29f40c98dcf114657a253ec85d14f9373e64585052002064caf48ce506660cd46e8473da5fa11c439e92e9070e4b9a694c439093529f698c860714491d260c9962e8b33199c2f485ed26ae135439f43cf926624a44088cf7079d0f5e77f90351c1d0f3e3a483d7079e16623a4ca7d21da337432d88c9114222b4a5e9357015a1d24a6793b32b76133c03d47499a52337432d935726e224a4b7380b12bee24dca3684bd21da4fac94491fd20ee0c646e78f8d0c8e1acc7a195ab18ca31ac62e8c531852207c3a44f8da1963ae42d680432b21373e9f593ab18e2318c6288c69281e316c3a293a31b5e17fc65b4a7d816224a4b73881119ba006c694946d097a4fac9d5928914fa31c46318c5118d2503c62d87451b9e47f49d18daf0e9217fcb628cb7254e425a6e7c9291022337400d8d2921da4a2ca5e918909aa4ed253ec9291022337400d90ed0cb652f49ab8149015a29f494583cf06c254948c48f8d09aa133c345804700f6373c01e4a7d9252204466e801b21da196c94496e727d610449ab89371a5205b483b8a7d089e23941eb82b9153e09bc719804304b1425e18c95f69a53196c45586891df634a484b50358cee137c9554ea3a06a1bca4eec8a31d465b921e1c77d07862772928d25117b15b9e8bc96c10b3343b466e865b0b31326e64d8d7c93bb27746f582b703f90cbe451832d065d45e64549178adcb1b6c36e807aad7b140c590567382da0af41b08444a5134a24058892927bd586e60788d3182d4a26b0d89131ea73d4c9448c62ac3759cc63288d9188d25365e08319129952ae1758232a91b24cc5f3494d974e253460753dbab563052999d61b173d4a865c58bc107522e9a944c8d918892156429885500794946a468bc09aef04ec6bb8409031e182a90fc21d1a0d0cbe194832f263249422a5c54b25113a0601e80f308e23a02838c6090c1e487c0c8914b0bdd407661c85dd188d02de05b807a9dcb40745e441c982d23a6c20481c9052503e6601831b17a900e607c803891bb4a845fd88dd187d15262a48c3a99371dec27e8c9b0b7e567a504c5a104ea26ac50480730d02513a2e0d07114e914963c18ee48a0316448b996bc81df2e841d68b831f0e3e141cd81a5126224e44928bb9176a5b945dd802b174a)))) (q (q (q (ReplayFast.packedGroup 6 0x9a2013c22d012a009c35686690cda35cc95584a321e617ba013c095125224dc1168047115624742f485ed017241dc05a84af09ba018403180271e82465ca4a8d730c4634f433b92ef0e3a1df481193ed044249449f58269224e021c20593a70f321c9c5558d41121a30523cccc711e262f5238ec5e9016a12bc2f6822d012a13740309197292a188c4558d3d25de2474057842b219624dc60b8937178224dc95088ab1a7a17a425785ed017224a448e879907b2232438e946f287a25349d34799926e24a44559007073211d467282e7182a4e9c3e694711e2502d611680950bda17a4494893711562474955860f1d121a4434a806102da00f48a591ab016a567c64840b59b6641dc05c92a10f32223405a88512c5a102c60a93eb1aa24e9a744cb51232e52ca6f4cc692c8a318a6a8cf131a162f52463d14b2ae213742f74095a17e08b402388ab012a4aac30786910d2a1ab4990803d0bda452c1dc83291aa2231c3cc822b29525bc48f4901e918f087c97182e104ca07bc0f28065099e03f204ac929126e247464880952c0a1a646f488c70bd937a6b0286990cd213742f788c7a76e01ea04ac22d008e231c6f493210bde17a492780952e823a24b8b87989d130ca4a67933d043e086ca11409592522474455893724aa020c04a8c910a061a649f84de9845a43d425786690b121a646f48691012a4fc26f4d0bf126e35ccac486b8845b22ac11683d12bbe467464180d30d6e1ab4334936d21ea4aaa3b1cdcd2dfd08b64948227123a1d8c49b822d1b671df4648d3db182d08b6113891d045a4e9ca1e8c17129b00ac685422d923a1d8c113879914fa373c588874309c222ac60a8c91045a36cc07a8bd9181630145d38bc10fc6076c1ce894d1a0a51bc97d8411210a140c7169103203e1a24359964326e604a420581652e6108b611387630f3229f4648822d17b1324648e8c16845b0e6c11387630f32373c60a874309c222ac11693eb181630144a6c8cb16ae2b4c58b8ba717823fd460781db063232444b88e951a0908b653e88ab28de4214281947b270e1a54116811725f6590c8a196570bdd1d8e49b8929182a24741138937115624a44648e8909c23bec4a68c0b0736305c5ec8763180a2f044658de906324f6c5ab8ad3162e2e9c55b81db1fea303c6828d2719223a5620f8a491496347c539900f0e4e21c43ec845d1f1d37a6a268c14956f58144e7c6d928dd25361cd84e111564e9c75f8a3f25ce50f44a6890d0fc641824a6ca9f1a82270455b900f182d089e27088ab123a3ce44e7893712523a244a686d12b5258142828de9235e1944356924f0c1a03d468a803d244e07ac11387d32a3e3a5451f881d182e36e460a51af915624a446486d12c0a56a4282839b126e17b48d780b901a2031c34a92e1244e07ac3e9951f178249dc60a51af915657fc306494d915624a449b891d288e2534344865b257525363ab8c1524965b6c60b8c0d1812303cad18bd92ba2253452a8627235d273e4558f39162224a449b88c71b66036407b89ce9f970ad420549cf923a305c3a1876f17821b947fd8fcb174e2f64105839d06320de48ec89cf0cee2964b8592aaa88f511c9d351d9a3b22ab44e683792bca3032a23cf69182d4f4e32a895ea78729843168f4a904f209c9e951e985de51828d3c5dd234d37a66f480d69a172f245e787e323d2243449b8bcf23d2232c5e487e311ca106c570890d2a4623c48fe88b517421d745a58b0b158e2f44a23970d178e15fc46093c31a164b02a23cba10eba2c445e1944711824f0c71792c0a88f1d743f18b4b16162b1c5448a8f0afe292c53b8a03178e40f4a66857b0b8e137c379887b047e14828f4ca9f129e2f245e78ba10eba23c48fe91e917a223049e1944725825d4e07b8e2f0bb62c42ba8d3a7126e3da2ba7caa722bd5d3636d80fc907341dc2f745a38b4620e2b28c4f52ca15d0645c9740ae9716348d542d78e2e0b5c3895749876e3f22ba3c0c702495d161dd88b923a53ca632a8f28ae8716ec2da8646ae8303fc69e573f9c2e22dc07e83870db61d0277ac6911de95cf60cd8126ae6f211c6bd873aa8e3237ca3845d18ba214f2a4cc777116e13f470a949901fe5cdaa4cc4fd29315cee1119273029e1ddc7638fb5031e00f442382e12bce4cfc295888eae731a7c34d803cae6f211cb5e80fc81e322d49c3860901ea03c497456ab8a06141445a96aaae6b10dc95a84d50be551c6a38893927d55cce237847100794fde19493f6a8e351c460a5731ae62062499357319c92062400a572f92b601d40ee86f2a227163426e4d859b0a20cc889572d8fda194c471572ba3960e42b94c77f01255c9e3b98092ae4b0e8418c90e29e470c641d0841f1e463512b91c4bd21895c8649c8beeae3f1af45258d41141a35841a188e4ae3b19dc6fd43d587aa4422b27d64f1ba15c6e1af81f50e0617ce92785f2ab231c1c48d81f503da5642b8cc6ad25555c5e19488a92cbe229436d807aae2b063c0815713a00e0e62b88cc8721da5c3e59e807a9abb1a0c6ae570d89fa1a24a3d570b89be1c62b84c0d90c095c1eb56955d230e5c1636a807aa74f24dc5f748dda74e2372983c8d7260e24c45f757039512292caa486eaae031a641b456ffa336400410f90e8adfb011471ece3d09fa1ac495556fb83e219bab7cc87310ee) (ReplayFast.packedGroup 6 0x26acbbe862f132a19444df831b141a039c11b80492eba3f6288acd4111a2105c4738e910afa42e471f89bf2972558401091150756542a88ad4b92ac2350474887e311a2105c47390b91e3a275c88a55b78da656daa5cc3e5067a3504bb98c7b10ca3a443e987e311a2105c4738651137e0c6c6218c4f12065c9c82a85eca22b52e40ad90af2efa06b488a89a8a97300846a08e910fc6234420b88e70afa42e478e8e3f13ae0c6c4a4896325ee26244ca89ab141a0784bbe80a7035a52e2ab0cd4111a2105c4738e910afa42e478e8e3f13ae26fc18d8eb506a20eb400f815f1292258c4be89ab1e2534066a088d1082e239c32a8e910afa38fc4eb831b2eee558264bc1b1261d31ee49089251822350446884171242249447389bf192e31ec8348e3f06363434748857d1a020aa44b189ab129225f41a680b913ae3c743f18f130c365deabbec8d1082e0c6c1f790af05a206c2bbdcc0b1b7a301263dc8d1082e239c3288e910fa60cf47c383ad18222e2c78e87e3181e302c63d86d316525062ab0d2f71419325ebb9956095e72cdc5798c96aef3493c86257778c5e3f140d690aea5ef0aa497b80e6aeeb5dc4058957c8e93591c3a45773abd25dc649b8933137e35044688417067a304474888e71e3a1f8c3e98651181e302c81486d32ee200ac3c4910d0e0e49440f39644aee30cf468081cf0e0e1e247b44e3f9c7e2d5abb6c93316ed38fe71f96e5926e2dda71fcb57009e012c034806b009a019c71f95f11a823a44ad1c7e3246324e45b950fd8c2a2d6a82ac0b906a2073cadb870d0da652f271fcd4111a2105c82a88e70ca23a443e98b63117a41041d583ad168e2d0cb9390291c7e5b9487650419a82234420b88e70ca226fc820505596ae41542ee8b5f137e350420b831b21fa0d3491883ab07422d0c5a39103169d41566a08e9111a20c6c50686bb0fa6415432894af2eda2d5c5b9808d00d601a4033804f0096023c02683ab07420eb45a38b4f16862ca45ad90290eca0334b7b8fc3124a2dfc41195a32edf440c5af576d937e105c820576b8c2a2d7a073c6e701cd5da66238c7124965d9e32a8d44aecb132c5a885eeaec72cb403d5761a28600f2bafc33908195d76abe8bbb075631babadd2231fae1932666c14919995d663bc8092820337ec2ed819102014f2e19493caaeaf11a49cd855d2a5d5d5668b887aae9f1c14afc8816ae971dc40494cd591460c5c66a4d5b916e52a46ad8392ae2f196c0a494acae1b031c2f7570b802e1b84aef5705857a05b40325483819a520a88cc14b0c9a446466845438d8204d47cb90150a863252b80c8f527674ecc60456ff8baa135c29f4fad974e2f646068ffb1f595b3619c88a499371dec64d52538652494c34c56b383d60192264c5ed0bd2034440084c8ad4f2914b47d4750ccd595e0698f8e918f22ac955860f0322231aac4d58917d9591606385ecac870cac37096cd00f60da2affc32b15e20a3c65f9546abbf1f2c3e785b90acd57467b38862ab475d3c43c5593880e11dc23a803c8d53021404086a8ab130c644d6448189024bc2ac2c70903763edaa6ac07b06c9534661c956717d9533645186dd0db601ecb2d54618bda5d2c2f74d7d9afa51362ed8dfb2de2370a675cceb21da511e36d86dd00f54ffe6208821187d4fc60638120a7db24dc48e968ea76f1be462e536d98b631a440f8c62910333dc4644453915a0cc4596888080f302c49808c7511822a1c68f8a891a82292cb0692e71926434c3f184530ca24acc4728e912bee104420d91fd06524db462e8c0d10524364a4383b3276e15ec03c86f2a76f0ecc0588c5d16562dac7e18f9902ea23e433b8685190e30bc45c93a10c965ccc9fb803d20f239229b6c6510162127c6b086bd0df22cfc5bf8c17039e52d41d9895d24860dac41394b702ea4e842b2803d2e664fdc83c9494a603561462d445391822a1c4e483211e4e0db468f8a891a82292c05886251926434c3f192b311ca3a4420d845316d62cac62e94f71f5620a48718fc3192a1a1ca5a80e32029114e190849f1ac2209435e8b3f16fe52d44ae895f08a6264ca6a409798ea23045438d1f2c1a57dc97393bb258e23045478a7721be2a1c68f8a591512350452585c915f631c462e8c9321a61f8c35e8097296a21cc4728e3b260122064568eab210e333c0a58e2b0c9a3f7c01e93ff11014aee5f38be51c9e2f8a950c8ab2556183c34a95709f3b1dbc7ce4cd199a25514325864d0b6e00f2668c14919a1463e4698821231d47668818c32a35f5ccc01e9481043e4cf26f5c77f1bd5440e07b9741200233cc348803ca1eb41dc8e850f38eaa1d4c3a68ba7180a304426c902b15fa0dcc38681f1249d418630c8b8aa03f18646034f8f992207d44ed85ef06ca134c34c4c9186ce32441b54f1381820014ac94efb8aa218d274ac8f1225a19ec51f95b10e4d373646a88290cfe330263dc39b233a17b48148c7b018e22e46e64db392664f6a6a8c4e9180934f619c947e9923228cb5386988f331e6433ac66f088219d23ccc7991a9a035422185f10e06134cb8047998f3217a24a6c6d72e091e6626d94d08ceb19d43378d4d03ea1e641b4890d91461a64407c4d30e151e6633781f50cea35342f3870b101e5c1238ec8b50bb603d497f947a8c475acc38c40b5955a253c9f4409583e2)) (q (ReplayFast.packedGroup 6 0x229403d91e711750d561c68fa111be0d5440d855d0b1e22121aac38d0aea043cabe8c6f1f42314c635805f057e0ad421b849307360f1c1e48c85173e2a1c4e483550d9e41949aa46cf831a321c9aa43559776300c5f68321296e4ae41aa85650f76020445294dd039a080411988b529a1124e15d843724b64ae40ce84928aeb043c46f838d06520ecc9d085750d9e0afc21b83628d9f0ecc1948fa1103641f40308e93257200f48ee8cf3156915d61d98fa12742192c66f9733086e0aec782410faafa31bc7d08c5318d61d6446f838d18062f5420b81790d9e2a245dd88c1286e0e6c1d68b9f034a043c61c861518523bc402193a101e63d348d78cde871b0e2cabe8c6f15f62dfc2ba87d31f42314c1c688a306620cac19c8bed28522f542b286e90ca2191c3268143080a3cbc3e88c6b103a1d6464288c31d0e2a2454782c52ca615dc52589bf14ee31743a28de71e46250c43946e9aafa31bc64984ac871b15d41c686df0dc21eec3de814b2bf619321c6c5751f42314c3e9838b2afa31bc390828d08d2101c2078ee30a0210442128cb9108621444728bd518d6317463a8a9f16021af4526894f187240cc65588c10c2a50dc5dd81cf0dd20e3461447218aea1c8448785012a5e333c2ae864d1186052a487c72108d64c142b1890f151a1f441fa8403148b199c668490f8ac615d4487864f255e29a40a54721851e1c84982865b27411c8623587208aeb15d419b86e12a124564bab846b0ac64c122bac5750b46199c19c814b148a53ec6684a698aca54448ae890f2ad115d621385748b471b7c2b2968f006d0e2e2d18bbb071630a4abe8c6f11be492c9d48b3114d23e84629875f0cb65c5c9d0803d08d232f446086150dd230e4b0b87b7160132f659888df24964ea41c58c292afa31bc5348fa118a61d7c3e988912e052a461e38da08b470e2c614957d18de237c92593a9166229a47d08c530fa622448198bd52a324ada1c5cb312752237c9258a690fa62244abe8c6f07162eec2d18c531ed640cc5ea9519173e0ebcb8188c094d329a436f86e102962a44522924d0cce4a3c2ba4a918dbe1b840a588a30f8e1574947840c94d329a4bab8a910aba158c9478ccd00792a468ac96a694d30ce419b85652d4d168e3698fa12e9636521c5c8df24964ea41c58c530f161b4c7d08d948717237c92593a9166255f4637865b2e2e168c9d0930508d20e2c3748a6918ba1b643bf916e94d31d1c4608a891496552493646e9aafa31bc1cd91d317da50a41d3928b173d0e2e4508d6d2a5d0d0e82a8c530b460d0c35e957d18de1d1c4508d6d0cb6337401d84bd17aa1bac5278a8f15422304a1b88e5075a10448208b9f071601922d1c7e302710d0e4508d6d068600ec60b4343a0aa55f46378c530e8e1af485188df24962f5465e9069117230e41c688c106862a245258d61095b5284635438d97aa35b4abe8c6f07360eb460b8b9f034a3bc40218f35071a0344132830900c90d0e0ee81d511be492c62386bd2afa31bc3a38afb167e2dfc4608a89151e2a446a0927d141a29641a1831f11ce5da447286530fc61ba44ae895b14d224fc27593b9095a0b5c2d14cbd97aa237c9258c470d7a55f4637874715f62cfc5bf889b203a22e45f69429286e2a245258d41137e32f493a8f2303aa3f14b96895ea147314cabe8c6f039e428c5ea90af1136407445c9429262a50da857cd6d214600a40e788df2496314c4509069215e12f43778a49135a03e460b928f285d42be45c8c391ada17a42f7924f2e0a42bc60b838b87820694778838b290142beabe944118dd428e85f81ef200d41a6abe8bd5286e562454350558f16497a820c8a10822105c601814319a140c64cb96d6a00f493c6b580649a03079c0f896ba948b45645224c97990e191c1f8c6990aba00ea1f7c56506710aa61b988072a2d05e663d8111182e31ec0738111027324e463541118222325c0bc833d1f0e4102088cc971a82234420b977302f2239c3288e910fa6044407389d7137e0c6c1f282370272056c834865507de42bc1cd83ad27ce302422881ad1716304458b97592062301c8519055181504e66a081791d22234420b88e70afa044415480211c7e275c18d894925ee26245068fd908b62c5c6808139000a0fc27eccd4111a2105c473811113ae4c3c6cf81ad0c5e04e264bd77302f2304a4c9d0070e7105e67ec977301ce24e463341398222350474882a911a2105c473857d1c7e00844b189ab12be264c4a4898913ae0c6c0f08e072916029c09c806d02f2325a7ecc9391fb2039c59980491a02039c6208b332ee60f9463d833d1eca350474888d1082e239c2be811105521f4c0108e3f13ae26fc18d903d02be056ca7590af23b206b48518c4d2e4e415682a90eca1470aa401089d71a82234470386e7291628344d585e10bbe251a7ecc0e72ee624e46338b33173201246808d411d22234420b88e70afa044415480211c7e26fc18d83ad1e4a40f2680c1111a823a4415488d1082e239c2be80211c7e34049e94f139c92184a75ac3a112722f62088c9bf0636105c1a88d4111a2428c47340e79c7e275c4df8d4111a2105c18d8e9111ce3c7485c857d222a19540738eb506a2007c4a4896312fa26ac0888f1281cf44544eb8d41082e31ec4328f1d11a242e44738e910afa38fc32a802112c6) (ReplayFast.packedGroup 6 0x91c4a88a8f0bae1ba61d58866848f076c046808b048e0eacbb645d7926a2dda0ffcb4b0db208dc035806900ce013c025804d039e2a1437495f103f607fcae681bf03760afc38185d716e51c0e1408b7b03461b64046808f0fc61d744428b7711521ce4b0e881d10a221d401e8a732ee62d5c8e78b528dd32d5c11b8a851696068c374870321262dca381cb4b046e2a1437481cf05022dec0d186d9011a023c4428b7711523edc7ce9585037e1f4c39c961d103a2134428957d007a21dc5398d412ee63c5c5a98411239d1ba60e7870305022dec3748b73110a2ddc45486d9046e31d4058807919665b345b14c758db21f2c3e7884f20b92d8e0158b52910b0eac21d46e98db2175e41e87ca88771d9c21d8aba8a8b230421dcd1320090a064988b56834715140d1892916ed068e2a286e90736175c0d186d9046e0ebc1d283ab16ae2d0c5a78b4b08764f8c58a832906c620047378d0305020b8c39192588a8b2dec37485d7009a013c033806900d6012c0d195f1046e104c5bb83af074a0eac5ab8b43169e2d2c58a95a3124a2dfc46583291cde1d0c046808f16c62a8453b887b16e61ddc4428f2f16220a042a24b638652239420897488dd31ba4534c41316ed090e1218b7a8f7b207486f46e98bae068c3a18237011a022c45e87bd151e2544223824f200a1ba410081cf169e22143cf8a6916be18641f890bb168529a636c84fd0e82183c487c0ff25f522163bb8b5b0c2a186c5af919b16851ef6026804f00ce01a4035804b0346219caf846e98346175c3a18237011a022c223824f04021ba466286990e522d7c30a8b5b0f77132c2f747298db2140c3a086092dbe183a374c36d0e86068c11b844707e22d7c0698b430c362d6c2ed96991bf5175e026804f00ce01a4035804b034657c43a18237011a023c45088a9116e22d45bb8b4f16be0e9430a8b5b0eee2dcc4608a8f14ee254443d8447200a1f8c0e78b7b07160da41f8c619071b034c5a1438b88762d5a0d1c76f0ee22ddc5ad81a3116a5daa0d1c1a30ee21db43b78b770e860e2c5a583ab16b62ddc11b808d011618545af86090c1e1a5497d88c1268a2a3c10092f487171dbc9bd80d31f1e0d0e1e48b5685c71b643a092fb07290a0636c8725045208ac062803d0ac21f220d1c72909be1dc45ad876d0ede1d0c36c8b7703460ebc1d283ab16862d3c5a5919b2ed5068e5b98b77011a022c04787a7151e29dc4a88a0310f6401429087d31ffd05061958af0819323dc47a81810192043c64a8b6322be2d7a087cb2322be2c7a064c6830cfe30aa04bd17b05f101e6abe8c6f021e196c01b8079113e1b8404b8b9f0c3217b461c94951ae9025e03c86e1021e196c01b964480f301e4087865b006e0e34601838b2afa31bc04b8bd502f22a2406481a318a60504460943707360eb40668b9f22525ccc8258e1316ea30e462e8615068630a20d1c1e72b6d03261c68c03012e2f540bc8a89021e55f463780c903462e7c1d688c12b6e050462941a38cb6043c894838d1806025c5ea8179151201e401b957d18de068c61c828118a60504a1b80cd2e66499a140c10f0cb600dc0d18c391a2a0324b3f8d74834703241c68c03012e2f540bc8a8900f2043c32d80372afa31bc2fa81a305021d0c0a08c530e1a175ca164281aafa31bca1b8615278a3bc461441a387a600dcabe8c6f03465ae430a8280828352843ac8c6a8193196c0879129071a300c04b8bd502f22a2403c80372afa31bcac5855d127231ac442930527c20c1406480650282068cb5c864b0d1230e430c8b9f07a64fe4140cf35185103265ea957d18de07c415e8c53190a50a41d6911f173d025e03c810f0cb600dc1c6809707e2562a04bc65b021e025c8948079078e00dc44293052736157495a836b2a2a0324032409780f2043c32d81e5006e1a6414093a1012d0a063478c96812f52c47b3930480f3043c32d8037071a300cabe8c6f177624e463587670e422f543de82e300f21f243e5855d0ac60a0203cc0370d3255f446f8c6b18de1b4c3708c5300f62ad47af839b00f2025a171c7bd18ba55f4637838d18062eec49c8c6b0ece1c845ea865b103a0b8c35d86d30dc21f046ab94b71ebe2fb2171c7bd12720e34087865b2afa31bc6018bbb18d61d9c3908bd52742218c17182e9006e1a649da855d256a1ba41618f670f751ba6abe8c6f071a300c5dd893918d61d9c3908bd50f7a043c32d94e127424ed42ae92b510c60b8c17482ef232a024c62e8037039e243c3748c530e8a1eea374c7bd12720e34087865b2afa31bc6018bbb18d61d9c3908bd52742218c17186e50dd207e2487d2b52afa31bc8618d5f18a6019435e87e3034634a41cd8e188f7b043c32d80372afa31bc1c68c03177624e463587670e422f5434c86d91e761ef4428803d121e41f444281e9039a1ccc452490f821e3cec3de8851007a1a3c32d87c50c8d1ef60878f3b0db255f4637838d18062eec49c8c6b0ece1c845ea865b006e1f243e5855d05034ad43de8885260a0a043dd4885a9ba52b23decfef20fa4a623ddc06501920504b0447458da65a32390c17907564a5a374c063006e4ad46af86cf80f617b22bac3292321124e34c803a86ab1b6480b410f8cb624e47d0957d11be043c2ba8355274219343258cdf0aca1efc3dd868f0d120afc34c803d0bda))) (q (q (ReplayFast.packedGroup 6 0xe4c1c88b7501fe268e10f90e9284521d6026804f00ce01a4035804b001a1144233847316a62dfc46b88751f862676691923090eb11cc5bf973308a20fc400681a3168e02340478223133a2dcc43a88c1151e2a1c53b8d1f21be21ec885881d0fa62dbc36c8f20933b0eec96a86db2619249e006808d011e21d464287e32ea9104e1da878b2e0d0fc60d18b4707e22d0c30d861916b62d7cba088b9242a00f4971973316ad0fc619481a3168e0fc40d18b47076a104a442c6d9044622dc3a091491c262dd469f80cc90eb068c5a387650eb21d345ad8b6716d61d8e0a796f6887b034c750400d801a2d5a1f8cb5f07e23a82209c8b90ec500361cd81a3168e104c5af800d16b6186c5a19103169e0e845a58343233a42fc3349490801b068c5a3800d169e0e841d38b4b2bae2d0a006c41316be068c5a3800d087a2d0c0218e2e887b068c5a383ad169635b4249400d88262d7c45c88bd03462d1c27a9741191618245a18691075a0034b9992e31695104e1cd81a3168e17d430c861516862d6caeb8043034a3bc45a58129074203445a780f3082610f4409924f235e173cb4a481383462d1c0218ef1034a04a406884130bd110f62099495043610f40328f010baa003c29f877f1ea910f61849132882713542658065292a0c2410d9132871b10ec066424783462d1c035806900ce013c025804d087a4a3c032970516f62d4c184933d01ce09bc4928deb040229543c58b7f1f86362caf841a388262ddc0d1824707560e941d78b4b169e2d5c5a1838d16be18541f88b5b0f7b5cd4ba44775925e2dea1c6c41316ee068c1d78b4316ae0e945a783ab16960e34050475d86624a120d1d4af06ce019c034804d00d6012c02781a31f86104c5bb8755046e2dcc41190df14ea253c93f45c18eaa23022a2c8b3065246fa1b3cb7f124a2d5a0ffc951151e49fa0d1cb57246224dc5bb81ff009a01ac02780690096019c0d18aeb06ce14964988b7a8877132c2f443cb8c362d6a125c503254107fe0ff8a69048f0eac1d28b4b06522d3a0ffc04d00d6013c034804b00ce068c575808d011e07fc0e783cb2be21afc2928b770ec2091c5b987d51956292cb444247848e2dec4978b56848f0134027806700d201ac02583cb2be214945bb876103fe073c0d18aeb011a022c21d8d27169629245288d1f13464014125839b074a0ebc1008b4f16ae2d0c45b83912336091c228847316be2dfc885861516e649cc5ad452583460134027806700d201ac02583cb2be207fc0e785250a8a1d744998b728a8b0134035804f00d2012c0338aeb011a023c802899d133e292c53a8d2716f6249c5b993ed0faa21d2292c04d00d6013c034804b00ce068c57583cb2be21afc0ff81cf011a023c29287430eea2dcc9f687d50b8221d2292c39b1be90f2e0ff81cf03464ce45ad852516ee22a43b7854516e64fb43b483cb1b6e40122a2d76d0a4b4ce45ad876b03fe1b440e7854507560e945a58b4f095322dc73343cb94f6437a123c08d01164014125839b074a08045a78b572e660e420ffc04d00d6013c034804b00ce068c57581ff1696104c5bb824716f610ec1e58b6688770eac0ed8761145a360480243cb809a01ac02780690096019c0d18aeb08262ddc0ff8b4b0756091c5bd836716e61db47f18de1009a01ac02780690096019c0d18aeb08262ddc0ff8b4b0756091c5bd836716e60f2c26c8b5a8797186c1548b4286cf023404787670fae12a2123c41316ee07fc5a583ab048e1d0c1e58b73009a01ac02780690096019c0d18aeb06ce1dc45ad86150b2e2d7a123c24716e60f2e1d5804d00d6013c034804b00ce4234af881db0ec21512123c3ab009a01ac02780690096019c0d18aeb0ece091c1b3c06b00d2019c027804b009a57c48508d8112e1091e368824683ff29a40ff839b074a0ebc5a78b5716860d9c1c6c3f106862d7c6e48b5a871703642ed41ff96ae07fc1f88b5f06862d6c27e823701a601146fd85db001e1a549e6914a8687186c1c641ff917a07fc3a1876116ce4dec1a196a883ff068c0ff8b7b07160da20ffc04d00d6013c034804b00ce2bac46688c1151235041b484111c0e239478e8b670fa63f8c5b941a3834607fc5ab843b07962ddc29288a1116e22d45a78b5f074a15140e7861507e22d6c6b694308a4b08dc0d181ff16ae0f2c2924703811a023c40e883d10f22dca292cb770a4a2d6c588861b16861ba61e485d7834a395a292cb7724a6111c5af83f10c322d0c1e497351f91111e36c960509fa37eca2f92e8879722a41e5443b96ae5b945ab81a303fe1b6411b88bd0ece1d843b58b7316ce2d6c3f992530a4a1d14761937a848f0234047876708762aec0e78a8f0e0e29dc40941ff85022dec046806b00d2019c027804b011e01341238b7303fe57c43f1875d10f60a045bd8b4b048e2dcc026804f00ce01a4035804b03fe57c40ed888516ee22a43ae81a30db202340458a7514e6267c71f90a104962d5c5a9839b073a08045a7961d2e66516a0ffc447048e2dcc0ff8b4b03461b64046808f11521c1c5bb87d307561d9c254d7551575111e1238b731696068c36c841316ee0eac3b38abb088e2a3c1008a770f7a1ce2223c08d01160eac880424783fe091c7f08b66848f2d2c11b86e5048e22a45bb876107561ba46898446848f2d5c0d184a90402) (ReplayFast.packedGroup 6 0xcc01a8d8d0e2e2c9c35d923c8347068c59d83cb92622c5a0d1c1a30487091c59941a390d22cdc0588b3f093e2c9c86b81a2811b00cc01a874304862c9c35e8d8d14aa292c0469473164502360468b37006a00cc3a18243164e363452d89af0062177430282818cf657a2121c08d166e1e045998743006600c401a891d2afa208c38c8a5b135e439459185dd0cf61812046c7430e1e00cc0188035117a024c59185dd011a2c9c6c68a5b135e181433d8b3f011f249458b408d8c322c0c30a8b1b04862c2c3c1878b09b2023404742438e1e22f42fa86150c322c6c5818243024a1e5c123c939162d04960698b71087a010c1e6819b0d320ca408f8124848718645818615163607fe26c8c82811f023c3c581a38c2a2c6a047cb330e1e22f43a18b070f3a0eac26c861916063704047870b01db1b5c36a970c811f00d47e98b2f1a36393a046c743039e02346418b0a811b2c1c019802f075607fc126408b8652088c97883b525d6472cb78836480d720b49c784a5278d01a61478287028a04ec2ad806480cf020404195932d85013e91c8ac0809b06648ff8f088097125c136826f043a49aa006cb572dca0134027806700d201ac025808b2be200343ac808c801b0034046d4af16e50036006804d009e019c034806b0096022caf888c1151e29dc046808f10f61f8c1408b7a8117022c123800d00d601a4033804f00960134a578b7301da068c7e1874d04862dbc3698c89151e29dc86f881d21ce1f2a121d4af16e6019c034804d00d6012c02781a31f861d340458201011a023c40f8a5312e5068e07694af16e6022c1008247169e00340d18b4704420874368968b16960c641218b5b0eca230454389c906f2036430a8b5f21d241ca121d05301db52bc5b982430eca2d6c076933916d50d0e27e871c84871f4ca578b73001a02340479755118103b63e994af16e60034046808f0e9a5d54644408b801a068c5a3808d00d601a4033804f0096023c026834316ae022c3a187790ee62dccaf88c85151e29dc498824281171dd45af83cb16862d5c1a181a3168e58145168a8901162d9c36896e91c822dec5a58e3f28de2d4a045ca2d151e280c1a1877516be0f2c5a180f109be58142928b5b01da022c047875f0a4212f448387390e0634945bd49078dba5c32381c52516b61d7c5478a771512292c0d18b4716ae0f2c5a183d3068601ac0348067009e012c026881d0e0626745758b731a4e073c4834a2d96ae14945ad800d11821d9491843cb8a4a0f2a1a1cb5700ce01a4026806b0096013c1a18fc28eeb43f4292c52516d652bc5b98775103a267499c8b66933b00343ac8c851a2e437a497c7590faa3a1a3bac1a3168e14945b5877f01da0034046806b00d2019c027804b011e013490e87392be21b643ac8c8515d62a3c3ea92ca8a4b0d0c5ab4367929a17c21a1c00d011a023c49c8b730e9a32245478a7710f2208c4928b7e82af1e2c0f983631146374c34c40ed86ce14945a9806700d20134035804b009e03b47e1815716b6068c5a38247169e115c4ce8b730f22235c19088a1001a01ac0348067009e012c02690552be21d1c35e88c116ae2a24543830d125e283468f8b7b1fb217248988b4b103a2dbc01d87f51dd9055e0338069009a01ac025804f1f86228444f861516be22c45bf8b5702ae2d2c1238b4f08ae26745b98753001a068c5a383c700763dd44608a871a3e1724898881d16de3d842c183430bdd055e4ce8b730ea600344608b57151238fc3ba40ed916a2d7c87e8b5703462d1c3bf8247169e14945a988af16fe115c45a8b5f0c32055c5a18b7324e603b2292c52508a2068c5a38a2d115e22d45bf8b5f0c2a18645ad8b430efe055c5b9927301da2d5a516cb5700ce01a4026806b0096013c7e1852508da2dfc918899d801a02340478a6882af00340d18b47011a01ac0348067009e012c047804d20aa35b4af88c850eb22a3c5438a771a3e21ec89687d30fc6055c5ab93cf16f51496006808d00d601a4033804f0096023c026899d16ae14945ad861516be22d449c8fc316e64d944118a2c94d3208c3a68a2d9a323222292cb570a4a0134027806700d201ac02581a3168e4154af8899d16ae22846b6928f081228b45af88b51f86127c9184a2d848e068c5a385f50c324dc47788b42933b22841238b4f001a068c5a3806b00d2019c027804b009a2dfc59c88b1115e2d7c7e186190c2a17745a18b5b087a2d2c18c90552be21d1c35e891716f6233c8474927881221d609f806490274b4c239c0d125c1091e1238b5687e30ad403e416f834a0eec3c58ef100863cd4acd80f32dfe01940b6816f2a0200f42e78f7d1ff9091e1238b5f07e2068c5a386190c2a2d0c5ad8dc10f16566c970424780ce01a4026806b0096013c1f881a3168e0eec6ed8fc312622dec2398247145911ce006845108ce11cc598899d16fd0fc6409824787e2033449381a3168e091c1c28ef116b61854bb7424787e20334493833303462d1c123887516bd249e5a1861b16b6132c57e976490eb03dc800932f19e643a2123c0cd03462d1c1dd83f11696186430a8b4316b6069449c804309960e3479a8b7315fa493c33482472901204e026804f00ce01a4035804b2be2068c5a383bb10ea24e45b98a2d16be186430a8b4316b6249c5bd866b102528b60d18b471172)) (q (ReplayFast.packedGroup 6 0x28b449989d0945b059481492e1244e02b24e8c8a91252229c9ed957c90c722a449488a72afa24cc431893727b5218e49988a90cb64e8466e90ed114e55f4450889f1ea2439426d80cb2b6e564454297050f96218c8c09750935f2ec45d7849f17692256456889512522faa44ac8ad291a237c45688ab17ba429c453957d1142227c43294c91fe62f6c44a8bbd2b72374430b8b86912b22b4453957d214e237c43294c91046232c450833d112a2f7c32d90ed19ba439481484db135e23dc47a86770c9624dc056873f02ca28fc14192272b925a7a4d7c8ad11be429c453957d10ca53244558bdd1fe62f6c44a8bdf19ba136c87688a90cb61d3c27488a1113e2ab45558e332eea4aec9d38f512b6e5c148bf4895915a229cabe88ab17ba429c46f886529923fcc5ed874f09d2232c454889f0c4a19ec2ee96bf0c2e2ab45558b871c6627c4bb9881325764e9c03187fd28ea0a1c2a095df0c6a21a632890288f7b24dc5ec47bbacda3f045d74735872a5c541c8471da49e3dba38bc89517fd1ba6a7b8c5c8b531dfc36c8dd68ad722d479e91c4888f1d5462b43cb833203d409142ddae62183a126c0c51a2a048a123c00d005e275c19085c918e6115c7d5904921c616a47c88073014a028c4d58a0d1db60fcc14e902484870b747f5417787da0fcc0ac817682ff00c49d8408f806205fa019c9252bed00c634c80d30f7500be017839b011e2c5c4348b3700622cac0198b1f0c322c0c0d2824316160eac1d08b07161e1dfc7788f35116e053c11196f123964f52121c869166e00cc58f8619160600bc0478b1701a6575c58383a5161e0ca43de4033805e023c58b8869166e2d0c5858d5316060ebc1d38b070e2e2c3a017c08f14d200bc59383cb16762c5c3f1871c805f090c5478951048e2c1c52e8b0b151235041e58b3b162e00bc581919d2a324a2c3288ae8805f091c5838b2704862a3c4a8802f006621a459b8761049a073c52e8b0b011e2c5c0188b2b021601144e88b1f09fa176c6fd800f0d2a4ad49e6914b1bde0da2123c08f04862a241e58b3b162e21a459b803116561dfc1238b330ad62c9c3f187590e6a2c2caeb8b03088e186458f4447811e0f2c59d8031165622d427e84472b523894597456b94d2023a121c08f10d22cdc0188b2b0486091c599875926722c9a121c86911822cda047c2431636023c58589af160e15ac3748b02935f21a459b87650e6a2d0c516473590d22cdc1e58b3b162e00c45a38b2a8dd321a459b83cb16762c5c3b2803116560eac3908abb16262a1c4e48b4d116e294c95f408f9636023c58b8031165600b4588856b0dd22c0a2b5c8690c362cda047cb1b10d22cdc5168b1b0486023c59f856b16161cd458d8243011e2cfc4d7839b10d22cdc2b58b0b217e2c5c334861b160606940698e5729222c424d7c869166e0f2c59d856b161642fc4658031165622d43b288c11512350439a8651192639d45938b2f0da2197a39ac869166e46744d7456b87962cec4658869166e2ce40188b2b116a1d944328a7b164e15ac40e8b43118233045438677139218343048b4d0a061cd4ba08b2301f92d0e4348b3707562d0c5834b2380622cac3688b2327de1c1c5898773005515ae53d8b27167200c459588b510ca2d3c3448695007a2d2cb35856b0056450c5894b4f90d22cdc0188b2b116a1d9430686090a062d2cba080f529fe32b45a64b4b94f62c9c0188b2b0da22ce445a8865007a59ac015946f162529ee4348b3707962cec3b28b1700622cac53d8b0716862d1e4608a89150e05e44e48b1322922d325a1cb1710d22cdc1d083ad161e440c5814a7b83b629ea59cc03116562cc634896269647073c0f381ed160e2c2c53dc869166e00cc017876b0756093468987a694d300c499c8b2a94bb2c9c4348b370ec2438252dc3290879294e4348b3701ee28b630a8b1e93a321a430c8b368e2f00c4595877f0446176c27e87171a0d1dd627e877f077646c464f87179c2a5d32087c3bb1bb502363498dfa806b1dfc27e80f08063023458f8033006221a459b877516162c5c1218a2d164e24c44928b3b167e232c41180350e2e297452c839b13a22abc47b88f508a219dc0878b071df22c4c9008b0f117234dc9718b7501fe508a087c3af074a043a516c243162e24c44928b3b093e2cfa50fc6d51ccd26be30d8b02920f48f426c894d0bdd1dd658b8775124a2cfa3bac869166e023458f8b170eea0e6c1d683a116062c3c8918b1312622cec0bc8a550e3a00d60198035120d267627a80cc920f1d34a5f4775962e1c5c38ec93916651c5e4348b37006600d43a6882320be3222140ccbf051e54e2087cb03066a2c3a046c10f167e24740878b3f011a2cdc3a6871683475bec816410f811a068c59185dd006600c401a867b0c0a287c52c8d6f165e043c59b874d0ea61d1c5998b1b164e1b4c84a410f806a068c59185dd006219ec3028db1155a17d438e810e811b068c59185dd006600c401a808d166e0a043028a1f14b21c6448e8b3f0e3b208c4998b328a4b40d4b5f408d83462c8c2ee8031006a185430c8b1b1606149452a8a5b14b226bc54786050cf62cfc0468b270d7a1c7448b8b3b119e3504460839b11ca2834208833f062e3f24585471d8e3a245c59d471d964e1f8c38bc9211665023604684d90e0703b491e4525811a) (ReplayFast.packedGroup 6 0x173c29885230d623ae43238f852c660ce49404f85917a50347c28e7d18ee1b74b118c171142476c0154f85917a50344608a89150e292c68f8e011d7609a417f8c0a9d773e1437582ff043a3aea7c2cbc9110e086c01545498d761b7437585490c893df65bf963922c63dbe6188f518c322e5a7a6d01b22bd3cee86d89312831002e44c831d063e1bbc00594329e43136407693689a570eac695419f87a6067a785c3c1278a0e52783c23521ce210c3e545d189f61742695c76103b634aa782c0f319193b0e02183c11d8601948e484cb1dda086c9e297469ddb09ac15b826c9d8713542e5853e9d570f0479a42818dc20a02750c82b1e153a4e4148a1c8787597c1e14e8d88ba4352733cf151285391e4ae83249c7f1e1c26c853f0d6a17a271bca851d1938c63698eaa9c135a5c19c4df58656419a109c96b1332084a090c19b23fe04826f7c6d125921c1a57acaf509b600ea6efc3a3281238dc7e84ddb834e38c449d4dd7887a37426e9d6c9043a0884874803d01f635ca6e4c3b903ea46241b14735967a5d8a1ebca7514e238cc68f83d686670ccc39a45af819a03f4890408989b214ec29f85af011248f26dbc3d12cad36ae68985509b471f5460541a38f16068c81546a58d4a484a6cacfa12b6d360636996ee9aeb0cb436e88a49adf0794a124d6986525d2269fc3cd269134a623c965d1b0d349619483b5299d346e36c884f0fa123ae47590bd10010f0e1e192a7008d068e47581a29a33134c19c4d178db63c1a689ca07143934462818f9e9a0f034c1e681f31921201626d880499ef183496e84a2812b0aec04a4cf380be59ec15b8cf48e7322dc39c4cdf81a60edc7c74ccd8f0a33161da9706997b4d649e64a4188fe2902658c0d5129a557c0324cad83e61e2c8164cabace61c2a652cdc7108e47dc01e4b4d8f0640b256ac1911bdd27ee37087ce8c530cac194949680071d342cf86c5104618a44fd8e1f0006298c5308e3314e641ba4fdc74d155a2abc7198a7720dd167e36288d310464ebc47a8aad155638cc53087130b3e3d2a314c8d30e9a208c4fd8cab1c3e000c5328a61154229cc4718ad510e1000e3a68b4d194a06044b589991296282c50e88d310463d2cb0c8003153e2a84719894f14ee3834460887306de06cc11d821280073c5c4718161053a15c4314895d0006153a655c74d15562abc6a08a6114ee238c7a588710ae201024fdc74d169a234c4118a13142e27ec4dc88f519824eb4a958aab0476350453082f91e2e0a74b0c4ca58e9a2d3436288d3104623dc6dc938f1a464f1c5568aab155e15c42cf8e331a82298453b8e0d1e2e58644398871053a08ec28a968293f71b144fd896703021a149c7806b09dd2d3636288d310463294557910b22f60b445a6920e994b208c53b8a5910e60b247064c9f90462a3c5438a771a3e45ec4394c9997863a445f84c9782965d6a48cd3ed1231325636a86d70189321e45b955a98eb02141dd97331b452016402870c83af075c20e8670976f07945484b7f97262dee30c8c2c96ef4624aa24b7382c2294a5b8d739194a4aaa5b7cc61179a2dae1d08be4822f045c2f74b67a4f239425b1d47111c52d7e6378c5326d6317248cc91918c12d6e8dc8e59222d2d5e2698e5926ad2d4e34586470b5a1ae25a7c28f2aa91f860a5864c8fbf1f843ef895a969b31e45394b4b9416106c02b4b479f0a2edcab58be895e7226454389c9074a255c5818f2712d528be142806492f322848ce951912f122ae5e285dd178d15ce5178a9f155a18dc31a8c730ae522a649991fc914f24fc4ad489592ce256a2a1c933114e55f445489370a8624a49ed48638d7a34223abd24f146e01922a1c9291fe624dc43188a72afa22ac454889f2496150c3c480cb01564fb486497008a8724dc4558c071fe622a43ab8937114e218c92588952afa22ac60684e110465c045568e332bca354438c400d801a2bca017c02f001a150a5a1c00d26fd2cfe006972e967700bc0069106904f00bc00688268a970034017854a8987003401784c2967300bc0068daa92d300340178968941300bc0068a0880eb003403a497b801a25ea59bc00d005e32c2272c02f001a13924abc02f001a255a2b9c00d0ae52cce006802f24f90aae00682aa965f00347234b2b805e38224a1c00d12852c9e00690b0964700bc6b44687801a00bc34347b3801a00bc3d94a05801a00bc5024b1f805e00347cb4b1b805e409a549c02f001a2a4a2bfc00d005e15fa58bc02f001a3442589c02f001a3e2a587c02f1f892c2e006916c960f00348bb4325805e0c92581c02f1f9d2ba60068fb894f700bc80a4a69805e003482d4a5d801a00bc7cc4a53801a40f2516c02f001a3e424a3c02f128d002e017800a928300bc4a04945805e251249fc02f127d2876017800d192925ae017800d12d5259e006802f12cd252e017800d12952586017800d12c101ce017800d00e52526006894892c700344b14057801a015a4afc00d12bd2576006895c92b700344ad49eb805e00344f549d1801a3262456c2bf2309218e45588a9114e22b4450889f0cb643b466e886326ae52f40a489d10fa601f416082bf056a101c50e9029126e02b49b981cc943b337425e957d079e52aca69814b2446132c46186771bbe11a4ae98a1d1559274666e865b10c64d5c8768cf7126e)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x17045fa41578b56310c3b38765175a306c1e38156a08324c46224fc99bf6176c2f68695229532565fa89c91a3e16ac6218c95064241224bccd3723265cc4650454587660ca47ba83a50b56310c82085451f9215d45c88979272632f403d8c3b20d2306c26585e90ca2324c81350698b56186c62149798cd22e442d589791885395e33480630eae17a42c189fa8a8b0ecc2d58c43086e4ad49278545172225e62f484d50c36306a2a2c437249e4ad40d280d31cae17ac26a8b10874b237c2d58c4307361aa46048545175a0ebc1d28b9117be034cb2b89791f1a0ca42ba82bd00ee3b3a2a2c6a9181216ac621854517be0e9c5c8902581a64b4c21b8d3e8a8b1aa4604839b065210f401d866919522edc6b781e504360d8c2a28af5129a4c648618305253d151635483290b56310c604803b0cd232a410d8545188e10f45c89025188230ec24f8c3d0c32186c45b81631856485460d4ca999521b3a782c3610bd93b7635e8d8512d11aa63548bc68333066478246a98b56310c1d68b9107422f7c1d58bad1812440c61590930b56310c60483a117be0e6c1d58bad075a2e44354817917ea119c76e8c3d127231043a68d41149641040b7906918761f8c851c6ed110b0d1447246a9a206410455590a3110a249435450a3a20630ac2d58c43214630f430a8c1b02de24e461d8c41093e4232851d103185616ac6218223212628e60d280430efe067c7808eed00c9221633b8697188e23d447c881d08a224e462093ff1046221461e469d8f1607cc51c96ad0d392d86888896a86472d841918374a1432d8410a45c19df22eb42e09519172117062d58c430c36170460d8a8909b240ac6a090bf25c219449c48e75187d424e30a8c1aa11b2494623507d8b56310c6448a891a821d3456f88231d5e3a1c839c57716e541be3c595dca0d31aec35e95cb1875419e3d68406a0bf1d94829505b987a414e99c8c1aa083237c81ec925249540d63648944a04f24e462050259272302280ecc5d016230f280bcc3b0162314a80ac3372aad0e1e1c391caa0131dc445b86d109fa03fc07e84cd2caa12ea802c7cf0f9653842dc91949fff1b5c94d4ff383ce1dcc8fc4fef907a223a7f5c191280d3f862f485ed09aa5ae40324fd9808609a4535821d007a19960638120872f19941cb8339223139063688e411a0e4a8a726c7531c99346634c8af099ab346466a42d78d7a363416b82129f9f24dc0554ea9926e150c75443978cca0e5c47680369f8b513464d4fc1a05217b42f480c701a2136c36b8ef29f730ca48d04fb18db239da7ced141081517061d785c09c632a24073857f178d32565c88bf5074e502422b8321216e2cea51ccc952695196602b8a390cb12a5618c8a108f1301cc4db47838f0613642ec85e30a7e07c4022471b924a31722f1d24f20550f5e54389c91a3e2a247c08203048d09660f8902c8157237c48e957d015624cc9ed8a95180a2474abe8c0d126602ac46f93db221a00ac9d38b571c62303c6088ba70ea216ac38d87d71ff6143c12c83d70bc621c238dc8df14b238cc557880b2985178e9c5957c815724cc5ec871b174e0e74606820b06322474abe88cb067a150c46f93db1ff600ac71c93a708a22d5c2d585e301561b4c3c48e592052134c336924f0e160a1c0fb87cb29c200523c4c28f1dfa3d04b85471b97b20c6448e957d067a150c46f893318224f6c79c878924a2303c3eb85e30b5643b45ab80b924ed178e6078ffb18223034569871b0cf6178c603471b8fae232ca288fa91ca64f0c55545e38d8a232c33b86810cfe202c3048e33113a137c38d85e30bca27423c4c78901561b4c0654b578a86196c66e8b57205246e40a54f99ac3e59f27cbc6dd0db60314b2d4f9181360dda7c5d62f2c82102a7c2c28d2a19049e0cd80f3024d08ceba8957c846308c411994ab05da3dda26bce331015055e0ab8e8309ae4ad2773c41b14b93aee5a8842a9cf72474abe85432556183c33b80d91cf623f2759c14508112d3e10d8b4e840f20ac1038e38942f131c37748818082015c50b46fb9102337437d88a49c7f064c6bd4a958a862a549568e3e9d2b24dc60a4e6b8ace1f32701c2e52ced06ee0dd822e9c031b542588704865b0cb47014d2f94ea2a7c90787d91cea3c741518b7299a359842a186d10ede59ba5a9cee711cd22f64d38a1c90171f5c4678a63153e56b23d6c1672e611526329895a8a5f251cb7a4523953e39d21f7c3c90f590e5e332908b02863ec41f78cd0833f03440cf42c78776053c1119308820b3cec33588bd058e0414a0180d12116202c9d288c11512292c30e88bd273218546108c1d22c6308a163c66b11dd05966298c6522c631aa082c66b0bd224b449887d31e76245c33584bd09960b1c40090bf01a25ae40b2816b16fe58e437095470eb232145448a871496347c4e486eb1d5a2244a6c9009147e0e5c0828eb31e9e3b6433b881d0d7234bc0ca85cf25325b42163c4cb0b1e12f449689310fa63cec48b88bd090e3df440a8eb7018e0aec15f82b50a460b1ca5e940d0a5e1d0c73e8c77182e00ac298c0431cd514be45e940d11ba23045448a871496347c9cc8e011d7615240e680cd2e023a549ff42c7818e19ac46f88bd2c660ce494082c72b261a2cba18b530c8e046cb1a80930a79148e26584bd125a24c448b866b0a5e) (ReplayFast.packedGroup 6 0x178450641418fd2338a064d08d1272310412f881d0b56310c0a08bc715be331c4988c4524920e9464a87e30fae1fac3f48c3b187e1b4c5fa8cd51072069448a8b91251e30ac61e884f1a5e2f7c18c8b2912ba03247a38aad139a253c6ff88c1157603643b28bad1e12306a594c6d302aa107c0328d451b2e51d43a181cf20ba1c32064c939126231146208c950fc630ec3eb8c3f0da616ac6218cc701921d9c3b28bad1652306a064c14104be207449c8931188a310464a87e318761f5c61f86d317ea16ac6219249074a335466388390fd61fa448a8b91251e30ac61e885111822a1c68f80c898570e9449c8c410b56310c12f881d02822f1c56f874d1a4632246608d4503022a3c543841f14ee296468f895d12b626cc6158bdf08ba0c944b38879144e082c04b4c2b927231042d58c4302822f1c1d28c89151e29640c0874d034a097c40e8adf06da0ef48918311161630ac0b782d525061c625c8c931188a325449c8c410fc62e4461d40c9903a213c01e8d2f17be11740644d2f877a0cc46ad40c9819222d48eb4b9180c6254e03092e0922b331c4988c45192a050412f881d127231043f18c3b0fae30fc3698bf50fd21fac56f865114a640a40aa8915124f018c9704915a936577a41cc5ab188605045e3825f127231041d287d7187e20743f18c3b0da62fd466a87e90fd62b7c5c88839122a1044947892709b6294c3858705039e1d0c4a99136924f30ec1d285ab1886351426d91bc907330ec369825f0282249c927828728ea102c2dc905d1071249e334928e922b050412f893918820e943eb8c3f103a1f8c61d86d317ea335449c8c410b56310c0a08bc7124e26fc8158a89122a306a66ac5ab188611442358d23109e30f2493c6d31dfa335469784d32bbe0ce414389269a5f1c2c2f881cf017241dc1a783170811335603084db0be22d4483b80af08112fd61d28c410b56310c5e38adf17ea57140bc8e311556230464485c90e861d9461e8bdf058e306a663c7d32082325649c8c410b56310c12f881d02822f1c64a87650e9a416c6ec4c9591960e942d58c431ca223045448a8f150e350453b8d1f2172239420f8d2e93a30bbc43ac1930b7e00f2354cfab216e036c4e845c18632412212fc25f204d15163aa935d0d8a361475291311dfe09860c08b3884bf41040a08bc715be237c64a8925188e492c2e08a891c6235044df8bf504c242e412f4261874a055420f88e711ca057c3e987e306a630ec66a81cf0da6369c3859379198d097e64a88df0d52050456f92490b822a245478a871c62350453b8d1f13922fd47bb85450fa61f8c61d86d30f921f2c146905311ce10440348409067238042b08c8f007a1c2c0ce81f704c2097c24d4069851a0a1c034803d0aae48dc43a505395be1fa452945459a82292c46f92490b56310c4328141178e239447186511a5e208c414882b187a1b64829857728ee2f7cb928073136e417c17c854510f5417e2d58c430ece434461d93391836186cb258b90a0a72b7c5b94d2f91be49242d58c43074a2b7c47a8f4720a625746978a1500e245ecb7c50538b56310c1d288650aee41f443885451879325646f8141178e30fc7a9908d0b822a246a090b91e3a107c64a4d2f8302256c4ae896713660c94acb929d012d325661f87d70b56310c1d2886515be17049ff800315122a3c61e8d4114ee39d45a1892f10e2417c61d49c7a056306a2e0c5ab18860e944328c890b811aa60a089c70d5241022e0c5c11879271e2d58c43124a311c4988c45249611440a08bc715be24e46208d23187a17045438e311a3e27245fa8f4711f2119c4158bdf0632438c6ff85fd1675170662085ab188623042a2c76520a63762235c469233d05060a0902682af1fb44ae41418b56310c4928c4720820e942e08c3d02ae23045438d1f11be492c4e3814108a223e433b8bf508d211ac01e854517be54645c88c951daa589c6154c958b56310c1d288c1150e347c71186191675271e2a28bdf0b56310c8208925188e0e942e08c3d02ae230454389c911be492c1f28fab192a03641e481a5138d05064928c470b56310c82083a50b8230f40ab88c1150e347c2a28bdf1c462a246a088df24960cf45fa8d2f1bea0a1c0a088b51856357476a896713be28cc83485ab188641044928c47074a170461e815711822a1c68f88df249630ac6ae854517be388c76a896715be1f8c3f587e91876256c0aa92e082832fd419e9041124a311c2e08c3d02ae34bc36c84251dfa0502834ce511e2e058421080550cad34be2d58c43074a23045478a77151235044328adf187e4ffc3eb8f1d1cea483c7438161054615dc593497999c61a1a2a2c5c1187a22dc2a28bf508ce25e22a2c5ab188641044928c47074a170461e815711822a1c68f88df249621948348f4711f220749ff85450d0a30ac69786d9116e11bcb9992fd1e7a385cb9f917c8a8b21944928c47208216ac62188df2496170461e9069074a055c4608a871a3e3d1c9ff881d21b20f941948b3b0bea15149788163005a4bac01d843d08e2155c0818063247e1f320abc8650b56310c0ab8dd8a0d31144697d2f10a8917068208925188e16ac62183a515be322424f88230e9a253c61d85c117be0ca42a2841315ea306c6978c3e8b8316ac6218925188e41041d28c89150e347c24f8c3b1f9a)) (q (ReplayFast.packedGroup 6 0x194ab983fb080611ee19c8e432d99100e1e28065099e5bb21fdc0ad165a1b7c2ad8904878b0e5c2a19085030e0a1c1fd85e90bda0f14200c8a3067212c4a3a43fb8a86061c1cb83fb1d4e228c19c9475096a0ffe356860887f7150c0c3839705ba109c219842d210a013c1fd8b2d1b4e273c0a28855077d0b7614384070816228c19c9475196612d416e43978a86013c0c387b50f721edc91988a52d9a102c0b88f2f1fa60e5c70484f5004d0e5e265802682e3017c74d807c809f013c0b8833911460a1c1cb87c9191e156cb4e439782e20ce41cb84af0bd2013c143924e872f013c3df81710672228c7cf9697099643c446f8933201905c62a181871eee013c1438b2d114a369c1ff840902e21b3c2f48b29235624a449b8f4082e3061c1ff8409009e0a1c0b880650b1a17bc0278543030e3ddc1cb80c9050e19bc74a88cf07fe10243288411114a1b646d38b2d004a1ef405c970f018e474448f893523fa4ccc18c92f287ff013c2a181871eee2cb4143813f015a0194b658543030e3ddc59683f7815a17b21cbc28d050e5c5c9578667007a16dc7ef87e1080a2cb2027c1871eee150c0278397114656cc19c4397965a052c207404f830e3ddc2a18397009e0f1659680ad081d013e02788a30672329c3e8404f872e03240c385430ca23a6c2f383c500ca0fdc16088011e5e3f4c203840b1d2a228c1959731123a1f4402789370c1e55f42cc8bc087ef3ddc6ce87cb23124a3494788a30dbe02b48e843978bda0e5c1e2c5910b0a1f321cbc1870bda3a6c1cb892b251e101c6ce83391e5e0f121cbc54300ca0e5cb6692592c7e0f1657285ee872f061c032880311461b6436992a9123a0efa0c3c0250a86061c200840303162cb41e2814b015a04fc1ff84530bda0e5c48988010ce601fc7354397804a0ffc1cb83ff004a061c201854308022cb41e2814b015a04fc0c58453114a1b646d383f708f612143e6926300ca0afc1b483be890b159c82e85850be10ffe2a1818708020f1445286d90d762cb40a580c91b4e392405683f708a200943de892b08d611b4a4283ff126a55f48fe83f528d90ffe8d4946087eb0c6468443c58a8642121cbc91d00fd061e0128543126e0fd459686df07fe061c24284530fa212c425a97190bd1061e494854307ea2cb41ff86df126e11440128e95072e1f443e7881d08a61f4c43e8083030e064c23e957d1b7219442f484cb099e4b6a1cbce9507ea1b7c49b83c5072e1144258856108f655f42f48afd0ca2150406488cf0b322f14455867b137644b22ccc541119e02ac49996031816304460387e30bba19ec87d43f59252247449b85432d9a1b6472c83c5077f0efc74a43c58a860cac59683c5084a5c3ca4243c58a860cac5968025210a39dc74b970f016e063c1e284530b320a1c1fa91548b335b543e692632311114e42a910e878b1f1cb6a91890b0a160c2f84397804a02c4b8b83c509160e5c17396d52312157492643c588d6570c2b186630cce193c947828713a210344519550872f150c84283971d2a02c432d864d0aca3964b6686d9077f02ac454402594fa009432d8452804b24a41988543114a166437d8025077e0f141dc877b21ea51823bdc025077229f41e2971708ea00f43bd907721d91dee32d8fde8df72d5c53e4599804a4ab41e283bf077229f449483310a8622942cc805f2eca1bec36b86d11b7a1e1c0a590f5011211d45b846fb94fa00941dc83c50b32017c37d919721d91bee01283b9078a29f42cc805f2eca4ab41988543114a5c5c371814b0ef63a9c23a837d007a02dc7ef85e72391009653e89290a861bec01288c90f1a523a37dca7d0662150c37d4a7f80be059c53f4f1382e2113a53ec91d14f939c642f8191223938c60e183a51e1d0f0eb6083c29c4b031c0914a7d94fa43c2700c6e1202937c6ad894509b2f0cc4596908501f926d68c489b499ab0fdc05b4a7d926e29f466a8d971815376619891a09b93303c603867b1e31365e3b78a572046334266ac937015633545e083b91b2e493cb5d92d101aa4b826cbc33100c6372266ac93714fa302a64dc9331936009a53ec6e5126e55f40648933182250548118f7919aa009c53e96fc99ab24dcabe8c070cf61f8c19894772342303c712901298df14543024bffa74e2ffa453d57d18dd151e2a68547114d2e063378b28922b24542f64ae9a3021f3c3e596c30b72564a516c6e1170120e6574831f1071027e04f8f908dfb358c1908247000a28b233ac94d0dfa3eea1b3c67509b60d9a128c76704a1331e328919c901f1b544074c95863e2512623c1db2005311645a87369887453c0bb4c41916a1b641118f3d2e66384c8a280cd01fe4bec98944ef8e2a1c6436384ee987f0b5459c4c3d88ba37c261dc42506560da41b283c703f130ae37086df0f8e16dc2da8f132da9306e1d983290721039e0738e709813059c9934bf5903a552a5e3c823150e347c5478a5927ba2f1a5efd18909b61c2c1b085f0978f208c6ae84e91b521b2638c86c904252eb603080d10bd6132426e4b91a49e2ca621d8fe084b31e2c12c4adf88761b3a4e3c28d0da63b8a48ac4c9018d1eb618387d30d62223a2d5c3312b260e963d6840e84bf1ab481540c9981216ac621825f103a24e462080c90cee249462389310d5a311492483a519821d944e38dd89073) (ReplayFast.packedGroup 6 0xbe361802e819728c461140ab81620322027c6991dee13d456a860e804f51ec56a9386804b228c7cb401b9266006c9d390f111a22474abe8543004a02ac0658027221a3ce43de8a3f1d7e4944603900f2ee22f02013c0250156032c00d93a721e2234448e804f078644243be87bd147e3afc1cd8c07004e13f46be881d1cf5032e87888df123a150c8bc8d672b4a009ca3640aba1e2237c48e957d0a86009405595a522f24f6a055c025123a55f4878801b274e02ac02783c322125b043de8a3f1d7e0e6c06596c10a8643b432d83cf20ee2aa4a5685a88157009448e957d21e2006c9d38543221a3ce43de8a3f1d7e494405580cb819244b45568aab139a5dc46658b848157006c876865b19ba34046ca94bc804b009460280cb00364e9c87888d1123a55f42a18171180e08b40558a3f281e3eb4015876f0da2092cad4934d178102ae8788233178202ac3b786d12c0a520a119c5430652295c1dc86f5114905c600d93a71ed236dca5d40cb804a2474abe801b274e009c6038c051ed23744a5d4025a1e2237c48e957d004a032c1cd81708197009487888df123a55f40658171a13a4f6a065c0cb004a006c9d390f111a22474abe854307720f443de8a3f09c205c46038ba717163eb46ef9409181e272c4e68d41155a54c45238f830ca2032433b971082e3032c558802521e2237c48e957d1c7a4f6a065c91d003608ca027d0f111be247405591fc804b43c4521933902e1006e012801b1f9e43c2012c01b0a862474878957d11be24dc5e0832b009e00946db8dd707a223243c693da809f43c449b8bc111be2474abe801b0a8624ccad293da804b24dc5c58bc1003630340658c07123a55f4012804f0f7a2e9c10583bf019219ec30b95db180a1d2c5218c0a877f43c449b88df123a55f400d8b571b650e760de9594844f22f413a40cb926624dc00d80cb123a43c4ad5957c830f34549b040cb8a86032c00b86d509a6089c6db8f391f6e1e1c0c342278196134c36a854315fa17bc73b8b508197150c8dc80ca830f1e0411340cb819652542f6866d01965254ab980651c0a032ca4a85ef1a2a0ce40128543030e1e3c75441878036150c49495eb1d2a05c60558bc08197006c2a18d730c1e16ec12f85088037006c3688025019605c40c38933004e427449b8e0f07b1006e00d80c9004a1ef448e957d009e24cc9f6854321e205c40659289073a4ce43b789371bee0e6c1ec822709c2583cb808dc904022ab432886530caa27044e685ed0172301c2ee8bc106322da4686834f113a2e9c60780e30d962cda1cecc9b030f006c48e957d009e24cc9f6817101964a2449b970109c22ab45268bc1174e4d3c607401b9266150c494891d009e196c66e8b572cc2488c64b88110d161b6c257801b2c4505c6027892906563a540c3817119d603220c3c7d328e21b443b7959082e32474abe8937125224cc02793ed1d2a0cf494483e502e21c9c5558d411ca6194c32a81870da21dbc6fb95912e361c2426d881711ca0a5c5698b26830f2474abe83e5009e032c19e89291d2a24cc49b93ed02e21c9c5558d41155e29dc72986530caa303c6058e07174e2b4c6089385216a2c9a0b8c91d2afa24dc38786770cf6437449b8c0712660094065964f0a86092c9559681004d032e8bc83d5125205c47e2877d2d82013c01280471266009c12586d11ba6032c02c8095102d05c649496c1004a49443be804f25121ef448e89332afa4fb40b89701155a27340c386d12672032c02395c125c202541008ed70789061e012891d2afa013c49993ed251205c4b808aab14c2350406489291d2a5b043de947116c63c5c3288411030e1aec45185ed20ee4744603840d08a209c41fa87ab1799061e012891d2afa013c49993ed251205c4b808aab1a8224a474a94711e2e10445b18651155a36c44e680c92d8249443be87bd0a8617b42f49077180e177433d839d2442061c2578b21072e58821cec0830102588c8b484df040218141e280e12ba9061e3be8543030e02147c5418786722474012848b081105c602796e6827f12ac4a2404f809e061c2a1908507f604fc19c8e592d9a02b40a286d90f86215420381711252493c2138803077d05c62a1908507f60fdc09fc3fb030e150c59686df080a04fc3e784b102e23a6c83a417187f6150c59684050dbe04fc3e784b1065612142f7413f87f6150c5968405027e013c40e81870fa605c474d8801073a24dc74a8651123a43b4abe93b31ca50e760c383fb0a862cb420281711d360cac09f804f103a02e45a885e7126e337420141718bd2150c596832b09a605c44008f2f0bda02e45a889371d2a04fc027881d123a55f4603839d2e2e4e8401e88512b5505c61fd8405030e05c21fdc543009e061c23d83fb0f72102c1609173198617a426784d310fa206a1fdc543030e013c23d8b2d07f616642f784cf080201922ccc543030e013c23d83fb165a0cac242c0b916a2150c596813f009e20742d189370807301c1cec0c912522474925957d0cf6352c49b90f106560c5c01287bd178202acb608cd1174e302c1ce8dd487f7150c0c3804f08f604fc85980d115fa132c98f43c586f2584460343978b7e16cc35c413f809e061c0128543210a0e5c1e2813f08f50f1657e805f00c2132c26984af2a2e231a1cbc3970a8642140278187078a))) (q (q (ReplayFast.packedGroup 6 0x33ea081c087116602c404284790b560ba488e89250d5a0cc4081941123a217b2081c01b11660cc404388a50162021423c85ab124a0b948d98289213e0f8c2598116810f0cc40588479010e046445981030396229208fd3ab1ff22a2453087ab1766312c8198bcc823356d408c9066810f020c23c8331116602c41cc80870446086cada8921294a384453f8014810f22cc1988479073222940e3822f0e5a0fd2041c479066222cc043839901063c3c3d282e5023e51fc117411f8036021c198847911660e640418f0f0f4a0b94795829300c6017c1578169073a361c1c9822304ba0f04a52870d023e00f42df85bd0c261364a014169866211e4459839902d209744c886d516b600f4425911d0b62223a041c33108f222cc04383990106070c17283fd2b69020e459833108f2021c1c983991242020c16088170b1e0724512822304be06f46f041c981620cc423c88b31242103ca5283d502ce005405680830582205c2c795ef0be1020e04380830392097e459833108f20e64392822b023d072600d808712420cc423c88b3010609742078399016252943ce83d5045e0bb412f911c8107006c490833108f2103c0b388b3010e0e4c1cc80832652088c1da83c12d9e5294227811f007a16fc2de861304b2500a041c921066211e420781671166021c1cc80b101060724a5283d5002a46540568dc32239072619884791166021c1c98a250da206f4383408388f20cc445980b1010602141ea822f10ae1b44b23911c837b0d6c71b4169916608bc42296790eda44742dd933724dd021e23c83310162021c1d28406810f22cc19880b108f2021c08c82e905ca05a42048ecf2366447413f86ad0d2606f497191d113b506f61ec801b010248a436783e282d3021c0588168823356d4149805f2e61021e23c83310162040c144808682074dd41ea408780360cc405884791c6246cc4908087076e040c9bd8e7082070cc405884791c6246cc04383b70205021e34b8925223a0a0c19880b108f238c48d9808701e604640e4803c810f248434b8925010e44740de828307ee217c081cf3102050fde00d8331016211e471891b307c6005c45992cd10ae44e448087731a52141c1348f130a563faa1fac697223905a6724973102d240a21ecd02927890f562038c09081d07261cb8f1303924c9c6c3401180223d4c05893de87a30ce475943cf924a3052189c7cb00d21f22008c313002240f2189c0110192233c60a423b82fa27aa08fc697122101e64a58a6e806f0804700401181624b9c1e7814900220ce40a5828f0dc200dc3e88ee3145a32e42b1846b20f6122a01bc03701624b9c1e781490476004419c814b119601e43708143023e4e8401e8f6705de0afc77e8f05089d08ee1e7823b01624b9c0a4801102960ce40a1811f0f6e191c9818efd058201f208fc6e12a1e44a4032803d2b8e3d9a01bc0b1079e0f6411d4011816200441ea8c708023006c31280b125ce0f3c18983f50aca1b7c00b8149028622444658c6d0476333c01b87d31e5e425c70e811f15122a3c5258a590dd612f425d8f5909be0044540828d2ca6316a08fc01b01624b9c1e7831318da050c11d80371e5e387400b8ccf023e159436f814911820f441cd8063050e54442df89d100224654a6b9653071e47f41d095f687eb3144465901687a302c4973855901624b9c1e781430c82019401b858f19b90f3e1e780b125ce0ce41e8840d050e29121e8c0b107a20f6646583d580f2305a1e8cc1507a202c49738427251e157467883d487a302c4973833907a2158c3e087c50f6e103c9f0971700790f4632780b125ce0ce41e892d907ab199c3f043d19d4e0bbc43a864e879f02c497385651a62193433395110b7e1b7c14394750582102c81782ef002108ee05892e70286190c1e7814b0dbe0c4c11d8f612ac508ee00d80b125ce0f3c0a5831318a21b7c321814918da48d470e823b00222144177939b18b61f4c2c8881b07a245cca6094d711820cc48f243d191222a245478a4b14b21bac25e95988477006c05892e7079e052c1898c6d029248d470e8c69103a314436f86430286224442785bd18b6024c54b84bd0b1a0194a3a82bb057e1f4c3758a49149e292c67f8a8f14e61c54460887304020e6c11d826717710f3e00d864301624b9c0a4814318e222446368337051e1b8467889fb103a48d43e9859122e63e8463480652982314470e82bf29a633941008d7b2c6e16cc62d80931b1629547198a4b14ea1bac43884bd0a3614d461343138292050c2b286df1faa581c9cd80651ef600f208fc01b01624b9c0a1814b006e3cbc7d087d3199e159436f8149112231b41e78c37023e48a430a919d2742230c61386a1051a5ca410f804307821f4429c8312879f1594580414d851a11d40a643c591aa18f21e1c677182e1914556894f1ff1070600d85ef06ca0da425981c103de345407e83e0877f088c45b814f0da25caa1dcc8b91b75092e638824b125a31aa125cb9f18e2229c1dc8bed1d6e2f5418c94290496314c83696e90cd602e4068874303a23534b5a43b98662400464588b913da12dc836935b018e11d47a2424b97aa229c3ac86e510ca2e7c63883190cd6229c2f685e90172034425e81d12156059211cc01b127508ce00d861e845b10440e793ca835743343e64171847206aa00dc9370035) (ReplayFast.packedGroup 6 0x5afc17ec65b0c8d02c62df8bc1075a2e2c1cd8f870086049c39b8c1109be322c60385f90d9614dc4ba85cf007a0c5c05882fc8d971cdc60684d918161af425e8bc1075a2e2c7c3804309be003c2df8c8b180e30442fd86cb1d5a29245278d1f1542216c5f78861002230544d6833f11c921863358917251a305c4778e1f11d6303a42dce292a851b2e60686bd18222f043e987e3182a19ac48b88ef182e4a347fd8fa517dd0bf63658c16812f025c17e413390c2216a017c133005d000618e80008cbf1b4c32f493b8dbe590a188c467062124ae3c7892a92531dcc494491d91662472189ca2d06250e161be838480071f5c0014729916a1ca2197c8a1065d215e45a88568c4b017cb0340138c4a004a326c625264d005631280148acf18942b341518c4a0542064c64d0191191e32380c88c97192c064414b8296032231fc63f0191157e2af80c88c87190c064413d827a03220a1c143019105260a480c88d3f1a7c064468f8d1e0322345c68b01911a2634480c88cc31984064465d8cba032232dc65b0191158e2b180c88d371a6c06445558aaa03222b2c565019115762ae80c8926f237c00888e6926b237c0088c9290c31b7443048cd919a2cca000c00112f517061d085c0840f11741034495802e37ba025c4950095130e8b284c286230ef418848cf919e43ea499c8b32b39191646e86449257506c545404f8062013a494ccc51c81247e20c8ee6923b0cc4694491387ca537a171c8b705c524460088de8920b0eec8d74903877a3a0239ec8b70e79240693083f68d431a841fb48d18e962d021c3c78513210e161c283868b5f22e42d748cba6720222464c8b71949231e0668f0a80cf473c03348c38efe29aa45dc021165d22ae031966491533bd4a11487d88de379219bc337169d21d6b998d2e8ba31ddc2e848638da2491a240c77f09010b1e3bf82c690af1b6c989456b8db215aa425c3312b2521161d993f68fc31b44a6647c7876a4fd23e1c8b723ed1f061e3949084ab1dcc12a468d8f221a323dfc4692ce11ef636c916e8e2f1b64b29469d87821c5a1e6c3cd0d3901a614780688f732dfc11747b78ce635aa3dad4d904bd1d163fe87448f4b1b7490f479f916a5af23ced6f307f91e5e368968a8f2b39f41ea4793acce0f623c7ce1d07ed1e3693d8bfe8f0f4df41fa4781a8f208ba3bed429114d1deea82825e887f10fc1fb474b9ed6229a358cc7d07f9133663f83d481df03bc0db447f899a25d2058c5bf1f0e2f041d68b8b043e010c1cd94630ef61ac459280cc812716fc7c38bc1075a2e2c60883170df6301c10f87370736024c1988bef0e96305c05880c908fe245ca3185dd071e305433b80d918f6286c302474b819a132c3a540938b7e3e1c5e083ad1716304418b86fb180e087c0218737181a1d341cd877b182e3fec049838f0722227c83793db2d5e19ac83685e901a2132c80394e52789024e22882e11da209b4049878b0192218c605477b91664b3a3a5d06f0d9717a433593da862f3e1c2df821f17820eb45c5874b09be0c5c603899d0d950c5e39b8c0d0e9a303c7278a59155e29547c385bf043e0b141cd877b016222cc064847f0722177418b91d48ef71cdc6068c0f0d8a2f042df836d0ef91d2e39b8c0d181e1b14162874d17820eb45c58f870b7e0db41cd8c8b180e1dec7278a5514b22abc3a5877d982e586c9c78eff226a06042fb8f9316711dee39b8c0d0e9a16fc7c38bc1075a2e2c6458c07181e0b1439b8c0d15a608dc1b6839b0e96305c2fd93ad09d617e42fd8fa9063e0c743b7c94723311d2e10f8085008602c4459847f20f20e3c1c893c51146132c00791ac8e6f2f041d68b8b1f0e16fc1cd87070e6e3012383c043024e1c1a39bc39b0b7e3e1c5e083ad17161c5c1fc47078446010c383471781ee1c5a396d2671c7e1b2a383c14f0efe3ed438395e72d451c5e45c82231f6a0e3c45180cd0a064c4c4e886128c9f193c06447078446053c6f58eed224e3b1a37dc0f72002322c77a821f2b421b2c17382ef1146033425a87d08deb3c8426c8afd06e51b2e45c80f707820e52333c6d50dae03f2331c74d0e29190646b88f88c3f03dcad0460f8db23112088cc7302222aaa00dc01b16dd16fe00d93f28b77006c5a345b3803653a22d8c01b16bd16ae00d8e6c8b53006c6ed45a380361c5a006c01b0019166600d90888b23006c81d455980364e922a1c01b280514e600d937a8a6b006cb48452b8036470a120c01b0481024e00d80928a0f006c6cc44e180364ff225bc01b250d12c600d89028917006ca16448580364e6223dc01b2721113e00d9294880b006c58e43e180360f821f1c01b07c5100e00d8c128803006c63043dd80360f721edc01b07b50f7e00d83de87fb006c5f443fb8036319a1fbc01b18d90fd600d8c2487b3006c61a43d580362f421d2c01b17350bb600d88ba855f006c3ce425f8036316212ec01b0f2908be00d8c4e8397006c3cf41c980361e5a0e3c01b18ed070e2f484bd24d906f60f294ec82d301ec36791130bdd04667cc8736822f006c9518c1282070cc49ea90f4810f006c719894f11825a42041c08308f20cc445980b1010e020408183990f260b941158407081e38440b380148207021c0428479016216ac174911d0d26021c058808508f216ac174911d0d5a0b948d98103076e)) (q (ReplayFast.packedGroup 6 0x1aec99c81a30f16232c328853309c20044044920b072a0e4c100821f04ae114481687d322e63cac206870314aa2aac8c196390f6a2b943314703802235040fe88e317a514ce3c584d9195a3204451894d0be24994af744e181564ce400881a3011216dc299870309c22ac43c685dd186230cc3468c890e9a2a249e18e5095634ce40d180890f691e3627087032672068c2db80890a66004456a8ab10106039c54b878c81cf317c0738bfa95ab0c643c68f6e95632f9ca1c902b0e9a1944728478da0fe58e2270d339034616dc044853301560044200899104be0f6436285dd09c2020c1fe83191eae4782270d33903460f642ee825f08021b140088089152e3fa42704703a672068c2db80890a6602ac55485dd1562100412f83a50d8a0e7c38180830f1a4e042704ab18b6e0eb4a7f8b95172e2e6404186c50fae1e349c08e9095530f641d68b8e81131e2c99c804301111c0e3c584d907fa1c0ca7f4a97863654eca058bfe8a6702ac00883f7186e318c62d8b9d18d217741d6907f06320c6c5f580831801068e0d1878b09b217a4328923d114636f44a68fff0daa02b482a94b309be13e4a4a860d0cee14cc54b8ab115522b54572d3b718d52b567ff8dbd0f1648f436a94951a692ac67ff8dbd0f1648f436a94951a6a229a554c1a30f1648f435d8dbd129a13640768fff20aa1b54a5984df0bd2194445180ad09f2525430686770a662a5c5548d3518d52aa65548ab11a6a3172558c74d0e26295452c8d41151e4f64a2a8e7519125b3c5b54aa987ee316c5e98b9d26da31a43a683ad21312a5e008948711ea2ab45558e331a822a5c1fb8c6318b65a1c6344a979caa4f642088a8b88d61022299d0551ffe36f43c5923d0daa52543068677034613642f4865100222a2ca4388f5155635042998c1495173ffc6de878b247a1b54a4a8d35182d2a1677a850901ae00f4a03860a848b457c3a7824494fb29f41fb4a7f990e58b48f54a7d9262100a309c8b90c2529be45c94a92bc60e4a535d001117216d42f697412052182491092930a11295e34888b90b6a17b42f490291b36291e66d94b28f8759142a145d38296192a187c847227a1f0c01e85d3061e223a464d7410da21db44644a458cba290e33080648b7b14f42de8f889463088c8a24a1f807e0e8c12749fb82921a3c32549db8d161ae24e8c939080526ee1cf83a4896b12d4582499d8d121832386c7850e19264620189390ac224c41fb497b86ca0da40f983e0929722dc1119168928f082cab346d78dae3b12497c2711be9089e16882268e0b1b54269870491fb1b443b995ce8e1b07cc8dd86750e1923660a580b69187203c03d485b9c8a22e450f85ae90a70ecc7ba92df197920fe2a086468d3f5b54aa2839c8d371a7c34d803c87530ea41d248079012201c2f448098c8e528c06448079fae3ae4a0e864a8fab1b7436d80c68f071b74a3746f5961e257a317c62f23e903fe49080ff122e4fac349946281ff248448b93eb116603fc99d86f481ff245c9f5885501fe34d239bcc111b46303a37ad08711511a363468c328d47337c2a14697aa6e2ed43b58c228d1b30c43eb8c368517245c14540258dba1b6c19483b7278a3ed4012428b85161a34368892127d51a36a2e85b68ac310043eb83fa85171f4c45985b706521b6442687cb0ac20a2c57845618fa61b64426815311664cec01e85612c6a346230fc51b125d178e3498b3119a6593401e45b7924a2f022dac6f50f06178c4038b4c8af322c434984f38c12396481484b50c4a493a1fcc61520562f0a1dfc7050e161e2c542438581ca2bca175cb6501fe03f474284ff007907f619e83ad0f1a05e45ce40258da20092045c7770652078c45b8395072249cc1c2818f0da21b6cb78803d28ae0d9423a973b0116202458c41e3916e1b74114972a824f21cc2bc887881170ed442483bf2e76496c03288190886022a084cc070806186499c85d9171620fc02181250a7e1354090924f00ca068400c80d11d561ae40c892f902120c1c0fe88c2824320fc27d80430bb25a6c1858fd9057e078c44780c70242211a058d19b05d60cd2049cbc10e6e16fc7c383ad181a2e2c04980b1024e301c37d900101ee0c5c60786770d261a24346932311b21b1460b8c0508a220b43a98e9d11f9049e2df8f870e6e2f041d68b8b01260e6c2fa8615180a1e44021883f0bb23e242de84f31eaa1a8c761924f2ab102c626f8c8b107e3544603409397820eb45c58737181a16fc0498c050162137c2748c8b180d02c60498c050e6e3034608874d17820eb45c58f870b7e02c40428127180e187c37d84511482303c9c78c16824f024ca0b40b197160c5c1fc409397820eb45c58f870b7e1cdc1cd80b10126049c60383179dea4002093c043024e00f42da84bd0faa13646068c110e9a302c2db8697182e0c5c4ba868a8d2f3034608874d181616dc34b885b103a214c4a345b78d7a16e42db894b12ea305c88e891717de004460a831b0fc632da4baca811c6a5afa4a5c0ab0ac61be44a3cded181d1f5625e8c0d18221d342ee80ab0cb61a2c26c8c1718163fec6d787d50c8e158c60745b58bea173c29b853f0b7a13cc2da8f550f16216c2ee88618cb617a242dcc0d18161af46088317182e447448b8bef182a216c3f186cb95323a4218bcc0d181630445408a59155e) (ReplayFast.packedGroup 6 0xfd43a792e100b20c242dc86ff0a9217a43288db88b73097c0d28063061253142a485b9040219dc9d64a3d8efa14cc7e989191a9a0fdc2df803307aa0e7c1d281a50fa616ec1cd8773147a018c18494c50a920874b5b8db8947b3f4c6a68533146f0194af78a369303017c4c045258cf617742748524930300cc1ea839f10260e92078c7730a0a03c23c5c5630c8d16e60d2967504be0fd43a7882311ee45846dc454988a2115c24d928f17fd04a62b187c882471b446e3403387fa00cc3c58be6806716fc0948123152e2fac2a48f47103a208c0198be2869301940a1864a809b1dcc3cf88b52686087467c4033806601343c383fd241616ec30a8793069222d4b354549952e2fac1fe920b0b7e0694026878700662ef42dd839b155605e430a8bd70f26143440994810f7e11ac1a48ef517c6000c00d84f30c4a16e49bc41238b7e24c45f5801108a22194091854892db29143c6c5630ea31a2c323454987fa482c2df81a500662ef42dd839b124a204c3be806329024a3c1608bd711fa05e4555833a82470ff490585bf034a2fac0088451009a1e1c43280330dca2ef41d685bb046e0e6c33b81810c2a1e4c492877d10260a5c03181f12902104494782c105663afc5eb88fd101e11645f180030036554c29486510cb6179c734867f02462a7c54c807312c234544e089d5132a26ac4be81a903c2522c87c83508a531ae406b85ad072e1f32286c42708524b82075c5150e3100ce02683fd241616ec2df839b00661e3441681a501d6114424d8931060a57dc1a4c5290d6103ae2df893107fa482c2df81a50f1a598c416877d006601343c387810ebe2ef41cd801117d657dc3f180eb11f236d43588aad155e0d1420b8a4d14ee1bcc5eb8b310a3611ac51e887a81d70ff43c696630f022fac3f1882d2bee00cc02687870ebe2ef49058acb0b7e19dc0758aab1a8218546768793119a22d4a3d8b3100361834281846b1dfa3452075c67707fa1e34b31878117d61f8c41695f70efa00cc9058bbd0b7e442c00d80eb0d0a05ec3c99335116a38b45eb947b0c1a3454282846b1df903ae1fe878d2cc620b43be801111ee20ac6b18bbd009a1e1c3c08beb0fc60d2456585bb046e259c0758a731a82185428688e31676107c2a4434987fa1d7c14b8a23083a077454f8ea3149a270425e86ed1132493c096d0c506a103ae47b882b1ac625ac4c08967136228743f1875f075a025c43d85c712ba107c4728a9f1546293430a8b3b01d6146c3758ea3112e226453d8349025a25b224bc55d0c8d00ce1fe8bbd00663ad45f340338b7e24c42df8033009a219412e83fd08221e1c3c0875f17d6143454f8aa1149a29dc492877d092e006c7b888210b03146c584449790ca01342df83fd0f0e1d7c208850d0c2a1e4c90589250efa2cc46e78a991a3e2a8453b8beb002216ec3a884970b86035c58485810b1620743e444979662126488d8ef5092e123c11091752c52215ca1380c725851d461fe920b1b9e22d48b9924f05661ab430487230f9500ce2df87510f1a00cc54bc9310b7d1e361fe878b9d6a2ef23a8c78107fa16ec2df839b0ea20c141108267039e00a449c96630b7e16ec208804d0f0e0ff43af8931091e00445f590570fc62074751851b1dd11d46026878707fa482c30a868d8f2614a677a88b516624d1a286c0111cbe2faa10cc82110e501361fe920b0b7e0134094c92517d901361fe87510b9e14cc2dd80430b7e37741cd88f1009a04a401a80f517c600f4182868c825323c402685330b7616fc1cd8931008606940948ddd04321434afb878b08fe09ac0f394948a1b010c6ee81a52346064451c42198b76010c1cd85bf034a0ff43a885d5025214a477692b0809b16ec2df839b07fa14cc3a889310b9e010c6ee81a5043200f407a804d1196143411a404d8b76010c2df8ddd07fa1d442e7839b034a14cc4988219007a1e343bf821d0a76132c026478d8b76010c2df8ddd073606942998931152e08660218081044208648d195f7156234523a8d20b0a6616ec02185bf1bba06941cd882d0efa1e343a88081044208648d18be31a2a24c4a648ab189ea11fa3a8c0431bba06943a881911dea468a3a8c043034a04a43a8893111962a5e11a8fff2bed232e0d28043006a087427b804d23451e360218ddd0f1a2f8c3bf95350a7a4be451c482d924a16fa3c6c043034a04a43468309126253243c596ff0a7a09ac29f806503ce12bc061468d84da1e2c346475180863ff42f385368d1b24c4a644533927216fa12cc7510e9a06da12bc2590346095c2708045267224c4465868d0e8623045438d1f0a663194a43915f0e07196c815453389c223045438d1f151e296400886d50a661f5c8a646d598ae1f5c62d42598346095c022933909b224c446587431ede1ed427088c1150e347c5478a5914ee004436282590e26137c29b85c310e214ce6358bb500561512270c33d075603ba12cc82d15c9095e49887032055068e86d902b0f1648f499c81a30a6613843818dbd01723ffc45186d5015a095c9278259056a0b043e9840d0f1a14cc99c81a3011231a45e78a97283d1e3699c81a30a661384381808922ae4ce40d1853309c21c0c3288011249e09643e98e510e9a2ac2381c65108020fec1fb88a707b23c6433d865a84af0e6c7ff86d51b7a525405688a3113e)))) (q (q (q (ReplayFast.packedGroup 6 0x8dc1cd87091662188444b8aa3145211344dc8a73155621ec3948097052e53f2448c13d04a61e044498891112e1af4467825e910b292c4424a33955a2aac52688859a82221437948cf825a20b43be813d04a60f543c080330b7616fc1cd870992620fdc0d287a10e120fea449c12d105a04f40b9855904a600cc1ea831907f61e043e985bb0b7e0e6c0d2893100220fdc2838cb716622a8c44947299662069488d86b90bd600f433b8305044223e439484512c52031a449c89711261bac54e8a4f0ca22a8488d94db11ca00f45ff8411060a11ac24d47ab8f5600f2384cb310e1222f602c881a8f574a6438b47098fa60a5c03183090582126c2a4846b17fe05e420b94db266a42445558db5153e1c246b1817b15ba22f413b470992620044746400d81ca038c00645b98b8a20a47308d5c825b16fc129882d0efa16ec11b8033027a1e041ea817307b224c42ac83f506320fec6c187d300220fdc4088507093e1b6428985b91a3e272450c8ed51aba3a344b3896b143a26c44cc812d068a07540ee8f17042a025c54f8aa11dd629dc43d8709113a177c2f0800c8e13225c53d80e306f623cc637412d80220fec6ae8967136228741fb855907ea360c3e9812d1d461bcc20e841f1496025c4ae8a730b8e21ea096c96714660fdc2ac83f50fa612f426284c10e12014432b812c8e13259c6c1895b083e3c5c54f8a4d13821bb41a886c3017b360c4b3800d017a256a096c0110fa60fdc4718a9f13820a5c20e94fd025916e65248a9914463abc47283450de613145b9458190560be2289c3f700220c641fd8d830b16194c32a851314922a645388a2311ca0d1437985811056250c28d887a8a2719ec2ee8d1f143244b476a8d5d234a0dc44b3860512b6144c20e81dd1d45162e33d85dd0f420fdc00883fb11c6394c8f088cf1532207441588290d82150468f8ac11daa15b46d541738b7e24942dd8253027a16fc1cd893102e6141a2b5c319141a26b44c68cb714e62aac5248a6510e6387c2e486ed1cfe1eac8c7917b03aa2822278c6bd10463e9a054c12b015111fe4ff84f10c0911365258d412145094e09e80330b7e16ec1cd83a10b6e094c54b91fd02e700d402181a51de2468ca99819102e645cca4094fc82e71dfc35c804b0baa520440d40c38286551c0b980c3073f15940644253952e0e6c2df85bb027a598c01983a10b6e2f545e98795002206941cf844d23fa204412988f511ee172433b8451177e1ae42c5881b251e5202129c033074216fc2dd87d3027a1e1c5e98aab155e350453b861510e21e4c2e18b3104a6446c8ca856a889b1f4c328917329fa36e42289480873f16fc01983a10b7604f42db878717a606948fe88110db2207430a879316622a8c1298a991a3e0e7c32d86690d5a51ec281856715810e7e2db8bd522361ae401e8677044231cc42b89cf177d094e59885b717aa1f4c7578651223600f41108857085617a20efc2a31286025c70584c513661b0c0ef86f282cf010c79a8f091fe6525427b847e827b16fc49c85bb006604f41d081670036482c2dc85bf0736598c49881a50b6e2f545e995c100062f2c3b986d125c20c2416094c52bf2126c10e84d31af6063c7124167827a482c4c08fd2827b16fc49c8a9707ee20b400883fb0efa00cc1ea839f074a16e43e985bb0b7e0e6c0d2813d007a0c140c98aab04a6126c228910b02ce3f4c2004253873616fc3e983d5152e004441683f700660e7c1d281a50b7204f401e85bb060a064c55583fb0efa0b041298bff089a115c0b34253905a2a5c3be87d307ee45cc1cd85bf07aa0044019839f074a06942dc813d007a16ec182819315560fec214928f1fa6162c129801a832735040bc88e517fe1044234849a82cf23e447b8677103a208c12f8773009a54d411083d900861cec33d90ef0cc2191a09ec03307aa0e7c1d285bf034a2a5c1fb882d00220fec3be83190b721f4c2dd823702ea064c09e84111e2e2a7c54c89cd1a3e1c243fd8fd3251e059c5ff84572122190486c8fcd1ac619dc4b58195133203648a7837a8e1320b454b877d0fa60fdc09e84111e2e2a6468f82c122e600cc1ea839f074a16fc0d283fb0036205c70f858b1e6d04f62df85bb006616e41ea839f074a20b43be83fb152e00441fb8193034a0e6ca40813d1fa628da129cf371c3d04f62df839b00660f541cf83a5034a16ec2dc882d0efa0fec54b801107ee064c24d80810fa657041298aab027a3bd455892dd079504f61ec813d0b92457c5ff866113f5094e01983d5073e0e942df81a51a8205e47578bff0ca204ec81b413d82aa05d46c18823105620a412f8a1d027a2aac6a0817921723abc5ff895d0ca2194c4fd413d8ee620741ec86d3027a115c4798bff027656c420483d111422c849a184f72826094c384413d91f244b433b8661027a192a0c9c17506321f4c228846b03262ffc0bc84171d224cd48488aab1b6a2a7c88588f71ac643647e689c1080220744b08a1d04be3f4c4c489a7009a05540d883d906a219ec7f34ab181ea3c22551c58b01ad16e62df89250efa14cc01985bb0b7e16e490583a12cc624c45e989811fa6006c0d180030f0e2f2c51ecb312409260602f95168b731df42998085006616ec2df839b07aa0e7c1d289811fa6006c51e825f1fa624646a683f7002206941fd87d30346) (ReplayFast.packedGroup 6 0x3a3447b809708be1e22075c3f7002242e41298a9880371df401483f700220fd41fd803307aa0c646c185bb046e065c2e285c700361e0429587e311c636e454f8aa108ba117c52689c114ee01cc4b38873136e0be40288297083a0a8459f8351097a5de200dc02907ee1df41fd812d027a16ec28f801b0e861d3c436825f1ca61b5c317401b80520fec3be851f0b8e17141fb801100660f5418c8d83025a04f42dd85bf0736006c47a8f190b222ab45558401083a107c71989f10a6a257c02b8f0304e6282c5878efa803700a41fd877d0a3e171c2e2803307aa0fdc09e85bf0022360c09685bb07361a0400d853506de03ac52a8a591a822abc85c8f291d1a391c47b436f86de08446dc8b45143a1fac20f895c8a6b1b9412f87730c41006e01483f707f604f401985bb0736006c4c88e751b722a7c550836f1c6629dc29a88730ee618bc179868c8a3f1714014803307aa0fdc9178bff027a16fc0d2812d0b7608dc1cd85330036264473a8f191b722a8433b845d08be29dc5328073136e147c90782f305f2152414c865d107e120a0cbc02900660f541fb877d245e2ffc09e85bf034a00441fa83fb025a16ec1cd81970e861d3c2ac875b0c42006c4c88e751b722a842288a7710ee0bcc286849a8d1b079c10e82668c43097c1fb922f17fe004418c8d830f4214cc8a186390c5e23d42c88e53155a2aac20e841f0fd227c44a480571312188231cc1e7043a3802310ca0b04be18bc31083d90bba18d431b889d095615444bb806f000a04da310cef50c4118be33b867b07b21886b0288b519f1065e9178bff034a360c085823724ae26443f1822f0a6614ec310819715562abc6a08a7715f2239a0cbce8d11ea1a0433f81968c43495c4c887e3045e1b4c9178bff0fae1fac3f483191b06114423588f7168a16545568aab155e107c4e68e3313e229dc4ae894912be015c43c897f1312282c4a182c900da0decb69828f0c421f24427825f041a09cc58789450aa2028c31d46218a8248dc04c813701d218ec30086388a770c2421382872ac914ce36981a5035611ac1f6842729010fb60d28a4507a2157494780c300c90f469cd803d0d1e191a0d5c5630c4a25b20cbd2570fd61fa40398a1d136e257417c841f16a621e20b3d4690e3104a68a186d9145a1f242b185650aba11ac01e928f07a102164158e92809b1b644278128805300a43c38033074201345df8197010a10442dd813d0b7e0e6c0d2816709360c1434680290c2a1e1a0b3ca3d08d500a601983a1009a2efc2dd8197010a104409e85bf0736010c3bf8035034a3bc407a816723464dc4205802904d6087446591ff099614ea0b3c043006a54cc8d140f5834a059a026c53300660c842dd83a10b6e2f5422b8a9717a600440cb8085082204b409e85bf0c423d1c639881d203219dc36c804d178a0fb489689d90cb6192ca2c87ca809b00d445a8b31009a51ec30685290a0603d468a83052a3a4a6492781aa8c4304f401983a10b7e0694b318085152e2f4c20d85bb032e104411b839b155a2aac5268d4107da00d445a8b310f0e14a43b283050442126c177966b10ae1e0457087e30ca217a425e84dd0ada05ca1f6c9cd027a00cc1d085bf034a0c842dd85b717aa115c0cb839b178a18543c380431de2468c06c819106f6080451c419780660e842db8533032e2a5c8fe4197827a065c1f6848daa2e01921f6c953032f16ec01983a10b6e0214208812d027a16fc1cd830903e20b0c0cb801b2a3a0a1c40780c7034a126c173848d031e4b0a0cbc033074216dc5ea85332cc62f2c0018196810b18841f680850b7600cc1d085b717aa04f42df839b034a24e480d862f0086067c77880350e13468c0c8818f1e02019402594808c5f16ec01983a10b6e2f542df80850c4224e480c901b027a1e1c30a8793116a2cc43de85288c4316fc49c83ed0f02021401983a1158e16ec2db8bd5025a04f42df96632032406c41588290efe1e1c498801117a61f8c4728a9f1532347c4ea86150f2622d4598852922863afc5df84571db631cc0bdc17b143a2cec09a863314f62272294cef5268d0fb604285bb00660e842db8bd507da1e143b9901a87db021401983a10b7616dc5ea812d027a1c1436b80c70a66406c47e92d2810b22fc2999663152e16ec01983a10b6e2f4c008813d0b7e0e6c0d283ed010a1e1c0218ef120561e048fe87e3006a3ba48d185c31fd502161cd85bf0b7600cc1d08a9717a604f40d283ed0a66598c008850f0c2a1e4c2948ef5130202121f6c5b717aa493c18483ec8a5304f42df81a5025a1ae42e18ee90fc637143c08813205217b403180c7050a14a21f6c651249e25545a28bbf08a2109c24d4085827a16fc0d28033074216dc5ea8a9717a60e6c0428651249e25543df8bbe810b00cc1d085b717aa2a5c5e986150f26143c09e85bf034a14ccb3180110736021403188130f021f8c472829f9dd22a642e182539a3e352435c4085858a0214563806501ae0a5c3df86b91d7e2efc33b868908ae31cc4aa8db50caa194c555895b13ae269476d83ed053e18ba0cbca9717a505ce37586f30d860a9c45d412d8b7e04f449c812c827b00cc90589bb07a904b609e85bf032e16fc2dd8173105a04b43be813d04a60fd41ea87810066224425e851b1262141c1fb80110bea15641fd810b0fa6)) (q (ReplayFast.packedGroup 6 0x4cc2218441200e04cc1e1892d1f661ffc3398367088610c42a1906d2ce60d5c1cb4715916a35d2353c8070bd90f0e09986a7125a04cc21888dd147e3ecc33983670ab20f0c9d585e9097a305c8c18aad149a190a1e1c1330a8641b445a8357288e2292099c66b0e2a04ca1becb790de50bc6b1a8d1a8267245c75b813320d909f63a38c52838303247eb864a826703543be87ab0f6e0194201821f0cd624b486d85e915be12f426581e902ca1a641b181330f322354406880f11725d046929215007a089413e81cd038223bc15d82f106fa0f0c306480f925a087c201877d21b619ac2f484bd02ca3f2451f81c7016a460a406c2832c66019c32647998cd617a43db80650d12201c3cc96330c8e299c8d48eb88f57100c10f81048f330a0cb1980671096510c32685cf13b51df6335877c8f2711f400a477d8e2a1df23c3ce8b1fea23d23c0c5892b751d466078c07227e30422afc55f0ea11df6201821f0f32302c6028c0f11de1afc3af87d311821d065448a4b1afd1cde33b883e8e6b034c6c44729865222e439a906c87730ca445c8b2d2e1e03f41dc4715a9c6422a1b3cfb30862203426d8367195617c2353c4410886401a1cbc5e91952432c3708b3d0f9222d4ae894e1034e0e5a170c153109a0462135cb2d2e1e0da20e0c5db288e07020a8c32903ca0b8205bc061065235bc2f884cf01fa217405b8d4f02a1087e75b87290cd63c1439b806100c60e6c35384032d0a401c0238729125a0ca489592e1008e097438a826b043e3bba394c66b0e6e100c3538329073635a41b187292d091cde20186a706520e6c7d98d6906ca0d8c06a806503de5a12394c1e519511c56023825d04dd0cce10d83328e1332a403242e184362dd41ca8265031e0b8424446a79d6e045a337ca4d129e227437683411181160e1148332818317b483b80c90c96160c990409f813e0302065cc1f183a032c936464398161cdc3754621902a1882317cdfb26822164353462180ca19bc2f6816d11dd0fae44d83eb0c6d1756b16942a8b7718545f845498996345a29ac0c919c2102a28fc0171ec633c40308566812b03543cb87731d06136c269806500f6087404a426784ca099c3c880468a271a6487f807a89cb228c37086df29a90daeac5880906d511ce0f9890d15e90fde0648647031a39e21bdc31319410dbe212804d228611ac01e81491cb50d1e0a1813d1ec6052a164c67b0221006e2df8939003504f62b286df0f9104b636e8a9a805305e4901401b8052006c41688a6806741bc0d1401b80522a5c00d813d0b7616fc1cd88f10066141c01ac19f006a1dfc02181a50e123bc2019c0330b76068c00d4033806619dc0148a9711e2006c09e85bb0b7e04b4283803507b219ec77893710cb6192a025c55d2a0500ce0148a9711e2006c09e85bb006600d48378506806700a454b88f1027a16ec00d80430b7e0e6c0d28ef12346063c0c880330ca21ae42ea812d0a0e1dfc0259481033e0192096c01b20de16ea019c01b0b7600a454b83f707f600cc3f1906f045d00ce01483d9152e0fdc1fd801b00660f5418c812d027a16ec2df839b1d5e394c54c881d1046347c12f8c7301ea1b645ff87810b1604a2150c035038d0a7e45186df0296103200dc5bf1262006a12dc04d0aba49140648647031a1eaa0cbc28728ea11ac3218314827f158c235406d9e0601b4363894480db3c0c38a87130422139200dc82d00520fdc00883f507f600cc1ea83191b0604b409e85bb046e16fc3be81a50036207448c8823105620a412f813f00da1e043f1829f032e096c2fa8b3105422ffc22b8179082e536c99a8aab1b6a05ec54f42a1a28614a212dc23707ea065c1fb86d907f61f8c3e4839b07b243bc28987410252157412d87cb17fe15241389090832f0fdc1fd87e30db222d43e583d904e2065a14fc3f70db20fec3f187c900da04fc1fa82370f9609c414f88b507b2065e2898129032d0a7e36c87bd0232587c294419797fe064e22b9090827f1564036c0eb11fa493a00dc02907ea0fec096813d0b76006c328806d0e9e156412f80eb8bda23f4239406d8036194409e85bf034a1df401483f700220fd41fd83d501d601b420e90b90fd60a7a036c13d0b7e1df401483f707aa04b42dd82a115562abc0bc8a7717fe01b409f887080db00a41fb83d50efa0a84555817917fe2abc53b8aad139a194409e85bf034a004409680330b760e6c2e185c50b8e065c1a390290d7201b409fc9910a76204a036c6771b0625244c4895f02f227c40d28319046e21cc1798943032601b422e82c91dea0dec1ec80d90bba038c68492c3026e031c1e281a9027d0d1e0148d8314a5065e11b841f0caa0d1c0cb42a18ca204f42df81a500520fdc00883d5025a00cc2dd839b1d1a23d447b85c90cee117c5ff90ad08a2147c6c1836f0541147e0d2856d251e146ea40881286e340a48dc85d286df107c32a8ee9068f14cc4c842a192ba287433f8a5281d7006c09e85bf034a1df401483f700220fd41fd803307aa0c646c185bb046e1e043f180eb1dd221c41a38345083a107c53a8a7314e229dc5268885089a347c89784c5112e1b0c47a88f716e6257c315837112ca2512075c3f70fc6194400883f51b06170c2e285c701d6065c20f895d04a6146c51942539d1a23d419288f6832f23947758a991a3e) (ReplayFast.packedGroup 6 0x3bd48cb84a31d1211d471597130dc50476b1c8c850f71032e20181330026032c08d866b0bd2132c83690db071a305c08e80d1018e401c0b691a12116200437082852ce640140e6416d819619ac2f484cb20da004c1c690db0266046c25e8c17023a031c3538751155a29340b681c70c8505b645b87d504524f54b63962d1c2e508439c411d8cd617a425e813300264c1c0b681c92342071c603867b023907260498f7c82db4c1c836813320ee004c33584430c96468433b81c7023b512c556894f0126230208dc66b0bd2132c26a906d21b60e3494688ef02da18c406880c7078610cc31082a1101a0afc15d85cf0d16191c35c84b5023a046c29e9353039105b62f484cb09aa05b483b84328197100c06580130cd6150c814906d1f8217a406680c701a21bfc38086f7089e4b840e682b311dd032e2a1866b026641b42f480d1097a432c065880905be20048458ecd088a0acc1c542df85be2ab43a88c1685bf2934a0b8484819719ac2a185e9219612f4836801305be0f0c06588eb09921372065c48b290e0fc45568a4d090a185406543f1a2be301a1e1c7d528ed0b7e33585430bd2004c19890cb20da04cc39480c90cee1a3c345803d08ea0a8494688ed099e031c11293d5116e16242ac848b290e586c0498cc0854323bc1f8884a849717c486580c8820b11dc0ca40c1878644b446a8d23185d02d65ea8f4d1789004e48b892d018202d43358133020a17b43db85e92056034425e84cb018e059423d8c170496004c51f86a709620ff415082de82cb19ac2f685e90996031c06887b700ca18c440086e1050a1f3c3e596d30ace1a246fd864b29c24ae2009c0b50cd604142f680c10bd2132c06380d10f6e092c353801302c9092e0328339251a0a0c40684070d1201fc2b48646820b100c60b80c1016a04cc00d866b21b6041412586311d7e19ac099906d1ad617a405c80d100ca132c84582bd018e104476081d10e86071c29885b28c6335ac4759396849704cc5e041058266006c3358bc104963afc3538751155a27042f680b921360412125c1330182006c335906d1ad64a3408240c1925a100c05a866b026603042f685e901a2092c84588010c623b3422282b3071640a436987cf2da6159c06b86890d72549c325438ba19646ac3e7424b982e02d4335824b147e04cc06085e90bda006c1c58fc109b61d0c74588dd1e9e460c33b8b31116a035ca63860c8717006c2ac88c1150e304468f910b181d092e33580b5018217a425e85ed021604cc00d88df0716092c2ac88c115122a1c5258d1f0e4e19dc3ca8643a756190a3cac7d528f612bca3746738d121ca2060c66b016a0304339838b026619ac8358ebf0822006c8368fc101721d0c0e892088ce7305c2ac81330036230454389c91a3e2a2406080b5021619ac3398a3f260e3d3c47b86770e5244b43408bdd0dfa2fca394d0cd0c8d19ce3358bad0c6319ac845928d122a0a3c72b45898aba17b426ed159018d030605a866b01824fec099801b1f820e2c3a186a71d161d421c5c5e91f82136c37f9396818304cc00d855911822a1c68f8c170cd61d442f490cb0c8e19dc39340b5925a100c05a81330cd60304836902b086241dc0b2816d147e0e2c55684dd182d0e2e4e6894f27d21e543ce81c7071637fa26eced909ce19dc6fd8ffa82cb04cc81585e9099612f43db801b02ca23542198a3f09ba2ab44a78c11190a302a26ec7272e3a460a219d28d0672188478f88ee818302d486d8c170266121c54380c11a3e137405a866b086628fc8968c06886717b40b6d0770b1205b4219919717011626845954700be2e02060cd1f09ba02d433581330bd241b426590770192192c2b186770d1e00f4060856b982e139e9838f4e8183030419c954489bb04cc2218f3b090e2a1c68f87512891121e9f487b90eb258e2221c66b0bd241b483b81c0816b24b405a840285bf08bc46a83fb0802264448c85992c564e8c318856a816b19ac22180b50a8641b42f482df20d61b4c3fc902909b605b403282b30f9e5b4c2b342df8bd202e4023813307ba006c2ac93e915122a1c4df8d1f090e10440b68b51232e13749358ecd139e097416f8bc116b20d4c18c94a72c49121e09985e9097a011c1ee88df211623bc2158017095e584c83888a1116a097416f8bc1182e2354a22802b0cee34b43058d77229512062e38e86816b04cc00d866b0902150c83680b90bd2136c05a841102da4a342518ebf11ba28fc9b08ef30e864fa40e88a8717aa347c27340b58cd612042a1813320da41dc24388ef147e2374099866b0902150c814906d008e0f746a696b90b1202d42738c168b134d9434b8ff323c5139e8c18727166222d433b8cf6890f19ac2f484db2052139c19c807f0b2e551454244818266006c335855927d22a24525906d017217a424084bd08f623bc20881d1063258945f295d91b2112062438eba888704cc2188542888307042f840c18cd6030494644318cd641b434490770c950d9e1138cee82673adc48b813286af076476f41a78b6612040e341338266110c2209007125a069c2a1421fa80a31aa0d3c1331f6619cc1b3855906ae110c2188403043e1ca42f4974111ba12f42c481a702ca1ae433b87868efb2e3c8968b9e878731ac8968c32872f23746268bfd18be2e645f38c3306421afc8d34357922e))) (q (q (ReplayFast.packedGroup 6 0x285a128c013127231a211fc777207d057e0af816106a5077e009870f17a62b1c5e48bd503be2ef412882371122004410a89350fc632145448d4111ca2a1c68f8e2313922a3c53b89d714961d6411f4215802224d43f18c851512350447281610eb237343298215002224d43298c85150e347c71189c9151e29dc54489f114961f8c3ac82a70546349c70c8873112e226436090e3110a25ac5038a7b13321544b6b837506f223cc7ca41218bb21de402181210a7e135424643e38bb603ec42342158022230454389c91a3e2a24525895d164e265c19084571f024124191821484a3077c5de8bc9112200440098bd3126a2e844338a891a821f8c4728ac717aa14745438d1f1c4627245478a7713ae292c3b0823f802205843f1888d11321afc36190e3110a261c4d389e1141e195c02a82770842115c0bb8faa83bf004c0088bd517922f4c44887e3126a32143288a89151e2a1c5258d4114c229dc68f88e5047e09440ef939f0c0e37645e641df802600445e987e311ca1d64009801122922efc86c8bd3083208dc0b087e3158e22345a186bb10f60b1c0ef8bc284a3004c5638bd30afe2efc8a48bc0847f2f54448801100262f4c5638bc91742147449a87e3190a2a246a088e502c22a3c53b8a4b0eb2219445b888d0d763b944498bc3039608fc02a90b51052094211fc93502c232145478a0314ee1f8c3ac8b73168615ec1f18b0906fa08fc40e8f0d0a41224e0098bd3126a19441c691a08a3b004449a87e3190a2a246a088e502c21d646e6857f0ca62c9c128cc85151e254453b8a8914961d6415382f70de621ec128851d15fd224690b8bc0911b058437694b5054e294a442c011143a02146bc8b08910334ac2a88877813a1a0431e486d802201c48bd812690bf004476e485980260e6c00d84e1075a22dc8a482c7029e088c21886dd0db6384c4638451173a2e7c0fe8b9926ce50fa050d2c3014203641bb83fc907f0c6c18c8bff224a0ff241ac41d03ba341239cc011106a54b2099c01102aa3ca420f8f2f0d12351409987388a2318640008b2a894b00442888b5d1a82288ca49817913e219ec794912d12b625a4589893f094a47ba0e8c011083e35140af81d09073050c7978132906f1a242ec86b90c9624e4a21482d802217046238ba2902b04f406691a0901f24e40494707878224e4383480d8d1237ea008c011002724c4009480983a609223c1ce1b0dda55043c145478d8a433c2a387a8900f1b0c3764801924a30e23ffca7b12ba02ec0ee834e819f0f2406747f987de4ec40df92ec8fbb1a4468c47d5ae6629ba0cbc6d3032e158c31247b7983e2f6c7e68bf08f5725ac58786868f335ccc6ad479581b2080472e478b8d361c9a3c3c6d9116a229434886988f07234c885882108a224bc677473ba88e3cca39cc6510c951cde46b8fcd1f023eac190845718851cb62b2864e8e4f1e2c325814900791bfe323864b00ba51aa37bc8b50db2273c45286918a06009a335c8a1009d190e450833909ee37e2318d2c101dd03d61e980f4872301241c88f808c4310cc2ac46079c3e1cdc8c745ff871a0b1c98896f10bd9175645a8b311bf633da1cbcbe71be631ac5f38bfd08ae0e5a2c4c273206a28322bec85f19a515a6533949511562d5229ec329076a372a298d507151d076635f87dd03b21bb2284c023003e008455c8ac689bb0a1c57444c98d12400225ac64d14750c5e198926708ea0c5a259c8b90d1227b4333860c88f72e9437d8b88889f060461f44438d1218221f8c3f10886214477a444589fa454a221c3f1121e5ac21f8c6d909fa22341f844338e86071c27e86d92b5110c636c88b70efe088c0a7972a872306d410a4127824e0e42150c5ff0541103e27e933f07e33bd46fd42e989fa37ec3d2877f0d2a3bd4b029387267e0ce472480fd05d2443c207439f873e03321f1c5c70afa21ea1e1c14300c90e56347803c8723220443c436786ea28346df96d7046e072a03cc079106d0bbe3688773190e47ac177894a868f387c885882119c606041b3431d934a256a173c31d19290b9630d8b9285bf43bc67842b38aca1522150c5111071089600384a51625072645a947b0c1a140c3c18d1483831b7c2ad87c882cb15740648133868e052491a411b8ef2087439d40cb838217a2030d07716a25d7a009c917125a004c33580cb20da22e4ba085e900c2322c90c80f7095e00f406680c7044a4f54173811b21b6204c9b081eb0399046e00980cb1172018407b866b0bd2322c25780cd2e82486401e906d018e08941ca839b27aa11d4800872d0266046c0b288dd0962072460b411b9b36072c3ea962e80c3032c836866b0bd2004cba088b90266488403090db20521e0406686b91b4e3bd4348811b0a12291a0b6d2bd1785046e45c86d1045629fc1f183950722181c2ea4061819641b40099741244204cc218866b0bd222e4030811b242a0e34265803d056619dc20188b9182e024c46a81c9094603f402f82a1038e05b2159d63b0c110a8627e87a50dba57b470b41c98bb618340e3867702db2304690944a823704cc00980cb20da5d049108061086219ac2f488b90f021ae433b8ef5080615640998c1711aa024c3c388c119822a1c40e8d1f2cb2512c17291a110ae0332030d06d20ee19ac2f4974111720cc408d89ed0f0212cc8d586b900c2) (ReplayFast.packedGroup 6 0x2ebc605801117ee2b8c4608a891a8242e47948a871392347c5478a771b9a143c15583071ca22394329841112ba28540208e8710f60214179972517c2119c1f8911f0f710c1e00886d915c621943e987e92286256c4ae8a1500823e6c4b381752e4a471c01e8be1239a0c4c2ab91f08557004c5718a871a3e2a3c53b886518964fac7fb8e1f22160424436868116710a6e00888c11512350485c8f29151e29dc5258dcd0fc624d48b2865312c625744af89b7142a27dc0208edf161221ec0ed858082bb004c0088c51000209044608a891496077c5dc897118c647b45438d1f13e2275c4df8865005609443508fdb16da225c44c86c30d8212f469580b902ba17ac328924f052e108c14d89df0ade261486342518022004c57b850f0fca1f9c155853f1132226c18c800b0dde2fac25083f122a218d2000c4ad04a2302c0008251182104864fd80cb809a5d82000c39504a200043b085f301961ca4a0c40cb8cb627ec4238779024217643ce868b007a0884183933f01960f741368527264117ce3bc939f0d4e1f6c424883d147e17cc33b868f0d1636d43d6803c8fb70044a3888e5153e253c460875f18091a9e3bc81210bb21a9c51f879d0cee1a3c3458db5007a1f4c96294708f3b196c35c94430c951a9e32d88490d4d1d86128840e8e531a242f940cb90921de42ec969b0cb627ec42388b7025a052c065439584a2302c1288c1104a200041ca46598cc21e2a2f9c65b0e51044e089888a872b077c20783950cb214d600888c11ca22a245258d4122ca288c4728ba721a22dca1cac0110cb61f4ca3887ef0fda1b6441e8395027a4e7c29a8ebf0b821eec6a28b5903a2007c52945c18db220f43e587770bb2223c44491fa8a6b22dc219c0cd1149027644c809c881f004c60a4395907a013409e9143145a0e542e9432380262402128c217081e000412881de856b004422b8f811ac60c8c5b042518cb6094449c8aef056a22d440686891662110c2ac850311822a240bc88cd17fa317c23585d32c921e2a15ac011002624e457782510cb630cc08e8a89150e292c6a08a6102f2347c4e48a2317fa45242198be71d5e239418c90492e4a2dcc2b685710af60ad43a18559006a2e64665845113f614d462f86d90252471c321915d103514d600886bf19d21bc43d8883103aa089a15ac011002635045118aef02f22ff42198eaf11ca2dcc2b6841114961c3c466888d18be281435d812908a257cc40d89fb1dfa14d415a91c7029613162b287d0823b230408e8743006a1562207c40f042d10ce3e9812928e1103e49c80130022000432d81df0b6631a45778f65176a23040ed8a89149635044df88cd1446434462f81290fa63abc0af8a52825304a48a191c70d1e1c9a000c0011816000410b4109802600446288a89150e350468f89c91e52238c4f185c12e4a194caf8867f106223d2000c4ad081e3044207843311821d7c000810907c63012084c40f086623043af8c05081e10cc460874302120002207c433098a000446087431272156401a811d0c42103cb0287a51bf6176c62f881d292a19dc82391f2806b0f4c0cf8ef1008600d4a9a80f31d8600f2219c4c50002077c5448433182217cc1f1865715a63014607875f1199195e3bc9605116a20f455987bd025a4bbc77a80fb0c1917cea0c854b8ef20422219c4c503be00040088a891a82288c7948a871392347c0bc8a610cae24e45778bfd0ab245243ce85c12e4a17cc219840f18be20742a58ce88caf00440098a891a82288c7948a871392347c0bc89bf14961424466893917fa317c8a486d917ce1704b9285f31662195c47186510ca6257450e867f19822074207900d0bd1195e00888b50fa61fb48a1895d007a3bd450e86090c1a19fc28195b101f517ce6198615184658e41e98034898b004c1288c14891b137cb8443e38ef21764b4d87a507c6103a000c00106a50d5649c8c0a86a7302c10bc9391899000600084ac813b12f48628d2a8003077c1a98355000216cc3b08939174d00063878001042e2e9a000c0111ca219544608a89149645943298d411446257c4fb8963136e266c4ad895d150e272468f8a8f12a227c44df81db20660004801889716365c946b88a1d013a19fc87b8cc086ab004c1a981df18d210fc5dc91ed0d4223041be88971132506c35f86c30d822a2425e8d2b13e22db41aa8013017210fc4608a871a3e2a244eb8bb9091a0a6a1aac011002615ec2b784c50c6a309c33d8355186d123614b85f28537004c008815d15ee258c4ad89ab13ca24fc211809d05360fcc47b82d304ed0d4e0ef83530cae123432cc761174d123638788c11512292c4df850900221fbc3f688c115123504794895f13ee258c4db899b150e272468f8a8f12a226fc5258ba700021704246465780260d4c60a453f80262bdc0af865886a7077c387842111820d4c5448a8f150e292c4df89511a3e27242848251105a123410b452181f60652246c0110fde23045448d411e521fb44b189b705f6257c4fb899b12ba1f6c54389c91a3e2a3c4a889bf1496076c00082490ce25c9410188e1143a2c3c33f8b16884324e42d9435380220db40ef870f11822a245478a87149635044df89511a3e14241288f290fde1fb44b1895f133626dc4fb8001042f24e45da400183b6400c17d8249042e002400086c31eda)) (q (ReplayFast.packedGroup 6 0x24844928c108003004c008870f03be00040308c7118a61d643f18935190a305c5448a8f150e292c6a0817914ee272485c88e51806107c08485770af64344a5a8b0910f61bcc5dd8899059a05c48a482f917da26c41ba8b6913ce05f423241098022004c6388c85151205e46018d4121722a1c4e48a8f14ee292c57d8759119a24d43288c170fc61c3c03a8bbb22922fb404ec319013a399c439409d92c629b479389430b3a20ea03acfdb013a40ca02dc01100b5018609480750002219416882ff04a21d0c295806102122fda030c01305661b6432d89fb0242471caf98d6d0eae17b456082c1050e0aec15f80610ac63f62084c00110ca0b44128862105fe04a408481df02f22a2408e425180220bfc57182d100ea196c0948237021200040ef88c115122a3c5438d4102f229dc68f89c921722fdc4fd80cb0fa639444728c0b083e45245a18be12c4a3a1c128887a85ff004c008807505a21b6409482370212000443281df0eb21f8c49a8c8515122a3c5438a4b1a8229dc68f89c9256642e4472888d083e2dcc5a1856d0af62c2443d86f3103a20ac41482f3012e073c56089b10aca158c4b38b1b02ea5c9404c803d2a3e58a49cf846f19d90b46094810900ea000443281df05a22b8c7fb82ff0a5620342118aad129e0472211c0130022077c0008075021204a41688ae310ca3fdc17f852b101a30b462593eb0cb6387c8858d5d0cee1a1421183e50c8e150429a8a891a8229843d484830d9a42e411345358002219408ec11d1815108e60585ff110d0bfe009801110ca4fac4608e511d0e2a242bb8d4121722dcc58642d18026004443293eb046e1d6449a8c8515122a3c5438a4b1a8205e453b8d1f13924acc85c8b0d111a2dcc46688990aee303c584887b084609464158829012e438c3c441298026042403a800110ca077c32d82510db204a42b2855f0c8e032434791c7007a1f243e895f3051a4192094c01100261b6412088c11512350485c8865005604a45718bf713f60ce48e380cb0fa639444728c0b16e615b416841298022004c36c824111822a246a090b91496219401587e3126a459429a88e516e615b42bb90d11d0e2e9440e812906720b46560881b0ac611ac8ae42518026004412088c11512350485c8a4b10ca4fac5868b632566107c5b98b430af63a1c17f8ff6821301d4084850f0c2a004c32d8673186d062602697331c2628c41cf88150312471a0aec01318a22194631892b1222463c70f910b05a21684a2781811a2504260088013021201d40008c51190a2a1c4e48d1f151229845258865184e203461b8d5d02ba305400982b30db21dfc406865b058e00d4a32949708a20ce4094915d117905760098c5110ca318c49589f3231d042600980750cb600046288c851512292c432878f03be2ee4a1d897113f6318c06587d300262ee462886a1013a3f6a03ac011000221940ef80750ab223045448a8f150e350453b8d1f04a205e479490b90a7e05742f98ae3183a2fdc4ae81090c2a30b46058011136608dc432855922920e5404b8be1103a094c43c45f38022057411b800110ca01d42ac82510a7e077c4608a891a8242e47948179150e272468f8a8f14ee292c3f180bf22ca2394466861512ba10444d9809710e6207404281752e4a1a0447c84510be62fbc6078c0717b23ddc598884b051a22a22f9c4230b0231041ca8bd68b032fcc8a48bdc88472fec8a48be482bb0944000886500ea15640ef81cb08460044000886500ea072c2ac82510a7e077c4608a891a8242e47948a871392347c6e68ae3175e307408486d912b618546168b312b3e05745f09625040e438c4b3453f80221fa43298e508213004c0088ae3150e347c5478a77151235044328c4b27d63fdc58681091c3e442c3ec920f0d0245ec5854423802223045448d4121723ca454389c91a3e2a3c53b8a4b1b9a1f8c49a80bf22ca194c466895d12b626cc21186d90c2a128404b8bab10e62cc4acf808502ba5c945d144a1802211244608a89149645945438d1f151e25444f881db2066400c897889711322c6c4408966884700444608a891a823ca4525916512b611245438d1f151e25444f88bb305fe076c81984c12006225c44c8b1b0aa22bac43b8d2a84a3004c60a80130002219403a85591182309c14d8251150e185461b88b5166231045f58d3918020c4c1ca88510e460f7677a8608872b004c62086d9201a1bdc99081c8862722d4b0287bd06723bd401e860d01f60a3c9ba429b802631445448a4b10ca318c49588210c3d09460098075184e314400088650ab223045448a4b03be072c5dc91ed287625c46318c1500261b6430a8c3716625814acf846b067205745f58671082210242038efd028a0a34977415d916a1b64ba091c7132501d600081df00ea057428780bf181505760ef80010a1e01d405f815d0efe00d45c982510db25bac5bd42518efe312c30c8c2d116a37ec27e96050f4a19dca5990471e3102fe3ac829a80eb103c0088013000231446428a871a3e0aac63186d913922a2452588650f1e37340ae877f046e077c3878035173a0b1c5f583191d1a5c944b5896700ea0ad46008619156e30da03ac013002227c44df8a4b15ee01d46fe80bf04a2451c3738307961e2832155c0131c3e44fc33b8cba82bb143c000886503be0904015815d0536) (ReplayFast.packedGroup 6 0x1a8600890e28ce7004485c46718022423a31ec01115b918ee0088a228c6f0044841463580263efa310c01121d5187e0088d628c07004480745f380262b022f1c011131916c6008889c8b4300444d6459d802228322bbc0111da9153600988168a6b004c57b452b802223d2288c01111ed08e600982388a13004431b44a580221ec2250c0110c69120e008863a88eb004431e446f8026318a225c01111f1108e0098bea87e7004c5e943e780262e721eec01318d10f3e0098c5a8783004c63843558026309a18ac013186d0c1e00883f285ff004467742fb8026112a168c01310310b36009881a8577004c62842a180262042128c01111c5084600888e4840b004447441fb80262ee20efc013180105c60088eff275a2aac1678c7882af1fbc0ab407580ea302c4928075179200040b88c0b0022004c6248c4d18a6560c6288c89150e347c47a86770006312c6918451151205e45fb81df185a5afc0af41df8022004c6248c4d038e314cac18d2318a232245438d1f11ea060433b800318961144544817917ee350485c8a8f14b2057c29f8f291b9a57c471182d52bee1c6445c8e9882bf196c17e87270aca1574146815e82e301d41aa4165802251c46a08a611e522d8c4f187a90ca6257c2a6862d05ce28320a6c839029a04fc064414d817e20e4947831508120a1c19c80650aca198406441399e4e08442d84121a24a2e7a05fc65d0fea059204ec6031d9101d600080750b6e4cc43a3809d017e23045448a4b1b5a04840a68c108243004c60a80bf924a01d204ec92100eb004c0008075013a04e40e391fd11822a245258dad017e053463581212b55053600886bd11822a246a08a2314961f8c49a971f1ac22394a5a81d502c21bd45b94121802602fc0e388c11512292c6d688cd02f258345438a191392347c5478a59093e317c090865b029a1a243c58647051a11a42b2855d02bf0ce4b34414d8022004c0e388c1151205e4b068a4b1b5a233424f8c5f137e3504a36814d083e3c8c6a28f172bee057c3e981cf2c72185419b81a52d8a32349e285650dbe157c1e8414d8022230454494930d7a35045118a871432347c5478a59137e217c4ad895f0a2228348f784eb05cd04860088013038e1af46c281792c1a35045118a4b1b5a0484794954f029a217a05fc0110026071c4608a89149636b446681792c1a35045118a871a3e2a3c53b823718ae317462a87e3126a56ac4728161017e294c4468b430ada1aec584887b103a025c56089b10aca158c58d846b1eee026205fc0110026315c49a81c711822a246a087e311ca058462e95ab02f258345118a4b1b5a2a1c4e48d1f151e29dc11b80bf0a7e18544b1895d185e26dc04b8873010a05360ba86812e4a37c4afb9745115104e604e8075000224e409c874711822a245258dad182e00443a388c1150e347c544814d0cb62f040bc88cd17de303c4fd88390c96032433b868b0aca23e401e83391f090536008874711822a1c68f8a8f14b21af46c28a89149635040998a19139204a45e08bef119a04847948c0f180e25a40ba86812e4a48d4ad88bd9029a22a209cc93900023032099c0110fde239415386ec825300443a388c1150e347c5478a59151204a420d9766825300446a095230e8e1af46c2949312d2297489d411f937e418c79286f4820722e4198887d07b90276009800117a63054009801118b61d1c35e88c1150e347c6388a8f14b21ce46c28a8915ee040c2fa893918d24c045408d231982137c0c086770c1225ac04e86868207004c0088c5b0e8e1af44608a871a3e31c45478a590e722a2457b8c37127231a49808a811a4633040c082a0813b22e45f583191e060c1a03ac11f00ea000404e8c171ff22a245258c5d1776076c6b08138813b01d408f8001013a040cad58013000249e403a809d0f42047c7fc8a89149635044df8dad020604a424f8bb503b6411425e8a871432272468f8a8f14b204cca3688610022004c24f8bb51496076c82284bd0d7a40cc3e981792c1a350451192791b5a3ca442f81752e4a1a04afb8df103f622a43cd96ec8267004435e8d85149636b4090865b03b6187482241298022288c62b8bb10fc624d40ed90d102be294c4ad8dcd094202fa081c0011ff22a2493c8a4b1b5a2a1c50c89c91a3e2a3c52c8951127230340948ba70022004ca49873910ca350451181791496076c6f390450fa612f45f7813310be25740ba9725136648d45ec82fb145a22e412488a9040211d408185ee8253004435e8d85174e292c0ed9045097a301c430812180221af42ee8a0d063e129208fc013000248348fe409d80ea000404e9471275649e47fc903315122b0c4668bb2813b0044a38800124f22f545e58bcd17424844460936b1982047c5448a87041208145258d4114c2347c9368a831e2e33a474783e7141101d600980110002316c35e8c7117722f4c93c8ff9151e2a1c52c8d1f0e7236140dc8c6900924c046918d5704c23302030c5dd185900060308001124a302a030c011000216dc05580610eb232145448a4b1a8226fc28481210fc624d429f817921723ca44728651119a10446428a8713922a3c53b8a8914961d64478870f025224944268bef0bc601d45d38171013a2f620b8c22323660f0448e4129924a303a090c1090001047600994008213004c1e740618002))))) (q (q (q (q (ReplayFast.packedGroup 6 0x50621a6c9391782178c1a68c5d0782300c61481790ea64a5a1a6c939081e24e49cf80bd020617b405c85ff1d7e28fc1a68867137a347c4ea84e70c56367c5f745ff94ae29aa2f1c5b50205166e30c83e6817b166c05e81030bc6150c99c81028bc7184432d82a90bda3f8cb2580d12d65166e05e81030da21db42cd8689116a23244ce865b14ce192a2cdc8b52b525aac4ce456d8632251a082c843208503ce715803d0d1e066c07981048ac705e455589cb0636115c01486a11e4e2392089ca89151e2a1c0bc8a591a3e2fe45d2854517f502f649c84031272040c05e811282d71d543a98ba8822716d4a0c40bd8cb616d405e85ed0d12158c16c864702d6204c02e92270226182a2b1c65b017a151e34486fe889f185418a443b8a86107e154964b0f0a1b5a0b5c37302d6489216cc65b0d12592c37f42d3a51e019413f884a85631f7c4ad865304a1090e2a28b8283b720e432785650ac60ce454541878f0a0dcc1c386d7030d03b60768afd2bc1064e3888bda82f744c477f844f1c1904360868abe829f0c643f194db02f2064c014811108ae2a7c4e58aab05a620a499a940902f504ee8a483bb0eea0b1c0a785ff17fe3b1c1ec86bb0cb60c6c2288d08820701d44e84049809201d420140dd8dbe591205ec8b90cb61a2422190010c8e20dc02e40bb8206119c2a384ff2a25026620590770bd9012603a88a707aa08bc53e8d8301320f640248991080220d44668a73155624e41fd8919227e387c48688730cb61a1436689671362025c4b88a4914be181a034c4671c95012603a809907b2229c1ea822f14fa360c49c83fb0a0e1f8c36c8835009209e42ee843b036e076c682841f00d20ff418c82071196004c36186c10ca625744ad8057073e2c6c4fc8aad01c629344e089cd1dbe0d3c1bb858b08be02f2034ca7d045e0fec3f1843b036e076c682841107ca1b646c184670662328c203812b050e090c034911f074a02ec2b685f300ca04ec8e340bb8fc6341420f85dd106a25744ad895f05b215bc58d80dd01760ac41a7456fa016178a16cc5dd0cf61f8c44c82e70dda29245258d1f143227bc539890d225a0b6444282250e5110ee53e822f07f61f8c41a86d9093e360c11b914907fa0c6400986530caa25744cb839f155a2abc52689cd14ee24721cfd15f0aee02121cacd1f1432243484042798db2196c4fd878d238e00f42359617051a1c5a024c07514fa08bc1ea88a7013224e41fd87e3106a127c28387a107b2360c5ff84b10636536c0bc841700922a7c54c89cb1556341452689d5121a43640ea827907fa06242ee912d0b6229a453d89a7056b04d43ce41898cb61e340c442798d420ad20c4d733031223e47098a3123ba0e7a04cc075114e0f541178a7d1b0602644c88401106a23345398aab12720fec28389191c3e442c4398b090cee166c0c082cb064a37ec4b383f513621f6404b895d03b6107c682409980ea229c1ea822f14fa360c496883512720fec2838b31125e24c41f2846b062606dc0ed8d0508223bf46ec83fd0632081c04c841f04a22a7c5508a99149a27044e68a771a3e27bc3768fdb069e1a8444b8885130e25742b786f481330f9449787a10ca2194c32a896312b6257c4d58279072a2c6c04c96050876072a1cac31903b61bb44658a51161e080c4b743139662245c1898ef50efe51ec3918394926322d41fd88a707aa29f45ff84b129b6310454c8d3907f924be32d868905fa2034866492d80ea08bc53e87e312720fea495c6810c8124764d9891d10e63c5417c491d90560214850845f06e91c5e38b85652d99245e110885108d20a34828471182f2272c01487111f01151e19888b92d9e21f4af144c1949a382c37686eb12be07542608b0f05ce16c2008c0110a8d1626008858884a70044129466f80223a321f5c01107d50896008822489e30044278436780220d9a0bdc01102f516e6008866e889b0044226434780220d1a2c5c0110b71004e009858a8dab004c36a491580223ca20fec01303f92446009960c8107004c041490f802237c237ec0110df9081e008820687af00441eb490d802235722a2c0110a8924060088c9e91f3004caf94629802618a2140c013050115ce008857291ef00445b348f580222d8a2d4c0130b5123be0088e50812f004404b48ed8022348a123c011048d05de008817691d7004cba748e980224122473c0112e4923960088b3a91c700446c248df8026497246ec0131a15235e009930091ab004c9b648d380223c8a467c0132019232e0088f42918f004c99948bd8022509a454c01327b509ce00882728b23004c2c8489d80265b12449c011144d22460088d4485b3004416c488b80222bb2444c01328d9221e00893769103004c7ee438380260e0a3d7c0130f5d1926009864890ef004cabf4867802242a2430c0132b5d212600896188677004419d483b8022460a418c0111c711e3e009878e905b004cafb481b802647f240cc0132b81205e00895b0902b004492b481180222b223f3c0112a611f6e0088f4a8f7b004c95247b180225142283c0130a0d1eb600993ea8f53004466047a58026525a3cec01129151e6e0088b0c8f13004ca1e476180264dba3acc01114091d5e008907e8e730044549443f802610fa394c01123dd1bd600890c68dcf00448f046cd802245ea353c0112209) (ReplayFast.packedGroup 6 0x1a04230805b041221b486085170e31039e0898a8902f22fe43a68ba5150e347c5478a590bea01d405780ab1806208c47687a90302039c75f8bd70416081c449868681cf1a2445c80e682272aec6448bb081cf02ac54481791806044c36988a50492033205ec075001202bc11b80bd01ce0b5c75f874d191214fc0e88a89151e2a1c6a089bf02f229dc68f86731a1e2f5c0a082d98e9a208c711817481cf02f403a8009015e039c16bcbf902f22a24460824f80660a52073c74d191214fc5448d4102f224540738141924a300a073cc89151226fc6878d410ce625744d98a871a3e2a3c52c8a7702f21d3411b80750dca02bc001882311da025c07387a908a221e423d9513064a12741068252817b08dc2fa8009015602f40a08c5d17c6158c5fc41419d7e02ac057874d191207445448a8f150e35044df817914ee347c4e486731a1e2f5c6018e230676239c4118687028205d205ec6892002093c5ca861b017a307a127c689015601d400480af19122a240bc8c03000623b407384510da6544c124c5650c8e193c522866120ca5384546419393f61e3401e418587ca0b144e38b39103a1442051c65b205612cc05140e9834a02ac32d850d2c960c4417691b88187017c14387fd12160b72051c65b0a8d00761e981a50a661ff47e98a450852030a004c0af179e315c00484e124fe2ed40c28075151e2a1c1f28a591a3e00745cc96390c36308c8158dbd0cb619a4336924f16a2128c69a91a918d6159c2a2862518bd007605783a9021602bc62b8bcf0012138493f8a871392347c5478a5912a22a244f889bf030a0f945da875500ea2bbc2a28c5f02ae2f9c11883190416075c65788d3187a239c5b4889312c225ac50e8b23130625644ae824f0492007428c81cf0a1e185491d87191c0230cc074889711e60b64051863682af0694079c50d0621002649280af0326006c5e783ad17320c3c0768c330c2a308c0cf81a51d560664778804318ae313435e88bf15de31ac00485dd01e64a44233821f0b3a0d0419f8156843f177433d80d914362aac302890f09be5254007801523e1055e0578a4b1a82524c3cd800b093a12d49e240f38bba19ec35e831b1f4a34242d8883314d22a7c748891502ad00260578c6b179e064c1d68b99034a006c18780ed186618546118eab0172067c0cc8043117e0e841cd800908ce03cc33b8f01251e520408140f38326006c23380af179e0eb45cc830f01da30cc30a8c230cb60e340cc8c57189a1af445f821f01ba2ab45558e3301e5037632d87b1121e14ac3c680dd103a585401e40f3815e30cc35e8aef179e23342ce8c5f0bf21e346c780f3007a2074b0b87f0843f196c77880d90086069400d80af1136087c50d8aab0c0a1ec426f878d001e2414081421f8682196c525861d0ddd00260578c6b1846315c62686bd179e24443d7831b02f2295455594ef16ba0f0c4b589f7043e00240ea83511386293c37690a50ddd087e32d823718ae0b5c10984df043e003c3c6890500c90f0e342845b0c81064e057819307532494635434d869a30cc30a80891845064e0578075069a0c3c1e981a5179e315c019881324e2064c031805f061223045fe928f09362a1c2288d1f10763f4c29d43878d12069432d881313f61ae432387bf0b5a00f21a6cb990c3600cc611430f82de308c88194f884a7258c4af899504a50aa64598e650105094e0f091b51289037e1078f0306f2037c41341bf8a2e21e20d0c2af2db5061662b8bfd176a1d54390417592ba250c12988788247006c0578bcb177a2f3c5df845711d9040e1e191f081f74b041d483d4815f274440780ae81db006c2709103012502f645c80b30c121a6c43e80cd071a1984bb240b389ea13e4b999512815f2484057400d801a11fc4b540af81da24e408180bd267202bc07d8b1107b6150c05986110eda1b4442391a303420dcc032922719e61ad4b2540fb820602f499c8611015e1b441c3866d087503b649c8103017a02bc07693390a8503b63b69339116e1b4415487051fc612549e2830f018e066c98b40b3a6721db458882a910261c149138664815f040c05e876d116a1b44b0280af0d2a18340c280fb016606fc45240b38eda1b447f18667244902be2cb876d116a048c6f188472c0a1b4405780b325a617b430686ab19e502f64e88939017a178ca0c40bd9272305c49c8bc1127230341a697410bc624e405e886501da05ac20783db11822a1c68f87a302d6230454389c91a3e2a3c4a88b1102ea30145ec8ba703ae082c61e8b2316d2287c06c973d171518ae20f83548a631f4c477434d9272305c49c8c0d01da178c49c834d0206061c409862b0c8a30145d38bd9181e1d4c29887a68c8b1b4c91a963e8c57400435685fe81db178c49c80ec883f186c1f340ed81da061e7138b8a81db040c3c2841f01da19a433684d3030d064e0bc8a89032623021a6c9d1037248342f1834d0ca218ac62e8c031852105c3a988908c57178c1a68651017a040c31593630636105c7348d930ef6224454c81cf0ea619b43a18c1919ea177435d85a08c57178c1a68651017a040c49c939f27ca224454c87430c56364c0e786450ccf19b467a46458636275468f86bb113e1b4c9af85a10c8a199c3198a3f1b3d18ae5fc875317e1064e3a98192869b178c1a6862a8daf18541aa462b9272)) (q (ReplayFast.packedGroup 6 0x4c603a80af0fd2196c81592710902307a08fce2308ba2ab44e682d681c74074a43801d0f69026e2b28f9e8043001480e80bd0156016c61783e500ea0024057836d0662119c010809b02262ec45478a870ece29dc68f87a9121a3d1c3428b3905960b14439920f0fa63154369809f8356540c01e855d029247c204dc075000a016c0a0406f80ea02bc12787a880432074a4389c70da63b8c0c982871489001602d80bd07ca01d437280090e9a32245448a8f150e35044df89f114b2347c4e48673023e14fc48a81750262007c4ad895f037e112404f85dd27720b9c2c487570b3a01bc04d8005160624945664005800a007c4af82e7129225f44b1899512ba27a45d181e104a6038c0108d708137001400f895f05ce25244be8963132a25744f483e50dca08dc0f08253069e026c30a802117b602245c34209985202245cf409f87ca05d44004021813e2844232401f803e00846b88aca837f047c05e805b001201d437283e502ea20040988c891512350448a874d0a7e19cc54389c912ba209c0df892517da2eec0729574826301d437283e502ea32245448d41122a1d3429f8673150e28645478a5914ee27c41b6833108ce249461c8afb0bba25744ad895f13d2269422481bf177608ec9dc90cf05ce25143ab827b00de118c0988679143a0bd410482da8263177457d874d0c2a04c427686190e3218143ca8b9e8263287417a812680df1774037867d0262154423a423b903a1be47bb86d31dc618541438b91185106fe03a8925037d08360b794ca837f02bc30a8033185105d66448a891a8224543a6853f0ce62a1c68f8a8f14b2254453b89f1137e000c41188ed2d7e3734295818115b625744ad896312be27a450e8985089226547118901041a0b541248b0f0cc6078444c86c706960d3c2a888e10de9047e08f805b017a01d405780e90cb640ac2a1411f801201d405e805b023e02ac32d902b0915047e11b8c89151235043398a871a3e2a3c53b89bf0e9a208c476811f063230f44698d0d02ea1fa44778b4310e1047e00182370e9a2a1c68f88230a56060433b8451151e296432d815f205630c46108a2105aa2f1a02dc009023e08ec492805b17c6317403892e5001208ec02d811f17c6249462e8071052a01d4057803280e30c64460853f1b9a07445448a871a82347c4e486731c46239c7e1405b817a249411d811f0bea0f94004874d191214fc5448a8f150e350453b895114b22724339891500b60b745dd957515f62fb4105895d06320dd44f489fd02fa11944f580711e2a430438c81bf09dd0b766448a891a8224543398a871a3e26fc3a6853f10463734295868105ba0c6461e8d0d11290b766448a871a3e2a3c52c895114ee2b2c5d1895d13d2092202dcc891512350448a8673150e27245478a59137e1d3429f892500ea1b9411b805b15f62fb418c827301be2e7c28682dc81bf0c644ae874d01be094a16ec2370dca042c19d892508a22bec5f6896312920c644ca897d06ea027c10781e11ae1016e11b8c891512350448a8673150e347c5478a5914ee26fc3a6853f07ca1b94001882311da373429586770d020b745f28b39070e240402d81a50fa6170c35c853b249d0b766448a891a8219cc5438d1f151e29dc4df82dc870f1d345658b871672083416a82530d8e198a19dc1a507a6146a11dc11f0bea02f400480af01561a2419d8be318ba0c6411d811317622a3c5438767040e29dc68f89c911ce2394228815f0156317462a86210daa25e219dc689017a02ac08f83e500ea00243a68c89151e2a1c52c89c904760cec5dd8bed2aea082c18c8caf01b205f44f58622867732245478a590e9a000c41188ed08a2028c344815f0cb6204c78d964b03d61aec53c423b817a01d411d80a285bb0c6468682d884770f4c1c3411f817a0f9403a8009015e0db4492811f18ba08ec05d832502262ec4a438c55151e2a1c3b387a90daa29dc68f8dcd0d0221cc41d82f5167108ee89280a2823f02f48928075124a0db41f286e500121d346448a89151e350452c8673017608ec48a853f05ba2eec5cf811f064b22e4732411f95f629840578ae5278231948678011063e047a16ecc89150e347c5478a5912a229dc54489bf0e9a208c47687a30f521a0459c820d05aa198c44c86c71a1a256c4f3824904a62e0a11dc0bd224a028c03a40e78d12192c0a1878b092e1e3416940bd80ea002405780bd158e16dc2668bd5177e23042bf80e7178a048e32d83f881cf01d405e8009179616dc5ea8003179a1b4c05784cd20361ea44608a8f14ee2b1c5df857f11da116422d81230bea22e4343859519c61f4ca818565086502f600480bd05ba044c5448a87137e05e44e48d0f17f22e945f980e71d7e2f5c1058caf12ae08ec5b440e786da039a16ec0bd00ea002405782dd19122a240bc8bf3061f18540198bf085bb01d405780330ef5039e49280e685af17f46ff41418ef605bc3da40e78e9a32245448a8f150e35044df817914ee296468f86731a1e2fcc601890d104623b43d4868516721b3416a86630e32226427481d1024d02f600480bd02262a245478a871a8226fc0bc8a7712a2296468f89c90ce6343c5fc8ba50e9a039c48a853f12ba050475f8bd7041632bc4928b69180605f43d18207143905063a6853f12ba27a41b6814104931d3441188ed0f52) (ReplayFast.packedGroup 6 0x21dc2fd852a8017143c35e801b015e292c2ce83410dda1eb43f280bd001613ac4ba4009800a002400281df00a6008418a80af07ba0f3c02e801b0f4a23b202ec16f0dad014e0028021062a24941e782bb0d7a0fcc18d80af07ba235c1e0804309e23e4c2fd8a551501010e15d83cf0bf217dc5408e350a550086057800507ba0f3c881801b084632245438d1f1f9a002649283c0800b008438d8021000a006c5e584e1075a2e5488181410042001400d8bcb09c20eb45ca9103185e0e6c00480af038e31243f1805300ba010c30a8c1e8087119c8818c2f034a2f2c57380af1de2010c755819f0332087c6a088cd042231542088efd19460054063405d88ce0cc488181a506da196c02e81930f1a474c71587bf113e01f41f6405d8cb627ec1f287e3185e2b9c62a9487119a29cc5558873121a037441d86cd0d0a2ce2029c009004231243f1800517960eb45ca80af038e006c2709103185e06941d58bf907060c6c0bc94db14e62aac54f8a990c2a243486c83c3149a27044ea877b12ce01cc4b58a1d1de23aac4d88a13135627fc06c80b906a207740ea809710f621cc020882100a61e740d884c3014e4c3c00388f307290086002801b001202bc01085b710362f540018bcd00e201745e28619170a06940798bc50b6e02bc40d816f2729017600d912500ba18c2038c0210b6e02bc40d800917aa406c563874d177e027c5e28071174202cc05a867b0bba2ab455586151c6635044f88bc32772433c7ab8b070a1204d449f40b38b6e02bc091881a80e32f14057861500e1027e01080090b6e2f540018bcd015e206c002801b073622e402e86311c5e03dc58891a92e66240c82690790a5a322a02ec0af0df600cc0b640218012001400d84e1075a008402e809f0166249461c85dd01f2035c62940f98e9a1af43f185b9153e084419f83450add02ce4928120813f001400d805d075a13841cd809f016603e40578b8f0c2a00cc5c640f988ce0694286851a816700243a6800509c20eb4010805d013e127c411801b08ce02bcb00886115c6457c33d85dd0c2a2ab45558aaf113a36c46a08a771de2010c339891501b2181426f84ed001e049c94782f3223d027e00280bb0035017600283ad09c2006c02e809f0166249406bcb9f041a30e2059c009000a006c02e809f004202bc05985dd124a300c07c8c530d7a1f8c2d086ca81672494444409f89c2440c1d68925173d01760108005075a0eac27080090e9a006c1b6882300ba02cc06b8a5514e62aac29596bf0f461a045548bf302de4c9460c89671362040c28a809e82070a9404b887881af13840bc81fd02de4d8a059c82300061d341b688b9016605e452a8aab0a564c943d186770d02182426f809e816711ec5fd405d893e23c41d683ab00360db40578b9301da02ca010c005075a138400d80ab004201745cf831701ae05bc24540d781560174002801b004213841d68b9f062e30e423380090e9a02bc80b86bd0fc6113453986151852067c05e8ae510e60bcc6b6928f223d02f632d81930f1a35b4169405d800a006c01083ad09c200241cd80af0006127c02e80bd01ae119c05786150cb600cc28690291842328c77e814a81af2aa400e8c30817b02bc02e80ab17262224625865b034a064c3df8615020635b460e405d88ce02ac8928b9700b6231a010c0ab000a0eb41d584e100121d3400d836d0042300c07c8afb173e05e452a84c91872185410490170d7a1f8c7488a9f154229342d8893d1ac217e42ef85e103aa1dbc6c64021815600141d584e100121d3400d836d015e000c4118021016602f406b86850d0617ec08f8a5515561c643898f4705aa017208fc4e1003605e40fe816f0b75035e41180af0a562aac0bc830e817b138400d80af15522fcc61881a502de05e4555852b0cee196c17e86b90f1a157406b40b390461d34abb888902f22954555852b264a0f0c48685fb013f1c64389805d836a084a010c4e1003622e434484430166017417e4005801202bc05e8005158e16dc2668bcb17aa230480d800311da2a245478a870f5235044f88a7714b2347c0c08021016a14fc6e6809f177a30f47818a1d12d62c3c50380e301ce257471d86550d8e22442a881590905039e4608a871a3e30f44b38a1313622874503896b151e29647818b0f0a7e29dc54489f100060b6404b865510f22244020815900da120c003855081c71fac43982a30421027e0018bcd064a01d2010c005179600242db8bd5015e133480d8021017901c60198bc280df1b4c5438d1f08a20f941b68331030a2ce448087d3013d016e19880e7148a19742808196804323b42288003179a1ea433b815e800b001438d802100b6001461780090cf601c403792e50f5101c6010805b000a30bc33d88f10bba2b9c05e83e5001202bc415882900e2044c5d88a89150e1d9c6a089f11a3e286429f8673122a030402b8fc302fa28043948615044a0e52038c0050012016c01080af00ea038c0198be324e201c2071c14100e9008602d8005185e02f403a8009015e02ac80e802117c60bb418c817501c6044c5d88a870ece075c1038d1f121a15dc7e187e9026223bca43865120560682071c00900ea00140108be3063205d480e805b185e02f405780e300de1a14341811f02623f0c3f5841d0d4e1dec3da80b92d2505d60e887030529))) (q (q (ReplayFast.packedGroup 6 0xe22076c615015e1eb460e8bf1193230840bc831b15321afc55585a10bee387a068c0af000a452404b855906da2b6c2c0953b183230b40bc84170fc6536c5398aab153e2a6486c8a4d1382275406887a1031203ac44289a701e603b4097879d03aa201a079c29703ba493c1a897230de503b64d38a4d082e130426186c3056903ae22d892a81a330c4242882122d5025e07a8c328057040c04b80050002007c05780d100562b1c5e78bd5178a2e842ee867b15761d9c3d48a87129e15fc80c8d1f177e205c079964b177a19442b9402b8056007c075402b81a2025c0028001003e048c0159339015e1a5c076402b815e025c015801f01e706940028001015e4ce4079936282470014000801f015e30cc99c80f58c2a308a068c01f01a22f1407a939481a3007c06880eb987203d4a6540d1812e007c07580f5015e1a5c4608a89137e1ac4588802b034a001400086d10cb617b42f4964b0172034426d8d7100ca073c9b189fb14f212448d14121892229e2075c0af012e00ac002801f024203ac9b14121877a22dc0d28d5910ea0c443ae928f045219742af93c4812f025c081c01f0205047e3b18542820703d42a140f98fb22dca07ac00501d74ce400040d78ee61b4445b82230ec609545a48fa3228a43bc8a092290d1e193a04bc0050002007c07a9209000a007c00080f527f6001400f8001034a03d404f809701ae03ac002800101ea0f4c0d280af0a1a03c40218651249e23f4a4087d308a223bc6dc87652c79010e07886d1008503c631c964b249e1ff447e40ed80161ac2075c0ed0eca002c56580ea81db2f6c60c82c917e103ae460800b0afe2f5a06bc005016a000205ed43904322f9205ac3d30ee6196cb25868d0612204a04fc7730da202bc45b91490446321c12a8b4926363e8cb0e84af238e00f4475876118e9025e0028001015e0d32021d64b0bd203ac10e81e729a6136c2a6401f815e001400f839b00360084270863117aa449405388dd177d008600288b5021e440c1118b312e825ccc537803d10ba2dd445183050a0649a4304926b0d6631d200fc021003e001400080dd02d9007e05a8021012e027c0028001003e2e7c99c954c803f001400080af003e02f400593390d2d007e00280010da222d43b980d701ba002c3b29605008651bc5f8400b863223040e88a89150e35044df8d1f139219cc00f800a81bb22d46fd84fd0d2a4bfa06bc001017b2e1c99c861b17b502d601080b30009008604b8005000202d41a180bd158e2f545e18765118215fc0108bbe817b00140008343016a025c04f80bd18521d944608a8902f2300c010cb3100be11ac010400b8cde239c00540bd800a000445a80af26722cc44098529052e0b1405e805f0d2e00ac5eb8ebf159e23040e88a870016347c4e486a0817b0c041e987730442531205ac1a5000a22d4057880d0d12196c2f487810d71025e0028001015e025c057809f17ce31ac05a8005000202f47b2805f834a22d499c8b3110261434588846b0a52017c13f80810816193400a8e4927e102f60578be7179e001400088b507a603c40d28813008614a43df8bfc816b02bc5e780050bea20342b18c2317fa02d430d8b98816b1a240e4409f800a0004087809f014e02d45638bd517422aec3b38a89151e350453b80bd0afe14fc5df8325158e02bc80c94550c9242d432a8b26817b20340b640b5816a001400080a7013e043c057933916621a5cba088c1007a2a241628d4102f219cc48a80bd0c3602bc6148ad717e2002c19286812c7a1ea205ecabf173e2e2400583250d024d9c3d440b5800a000405380b38d1202bc32d85d50bd9029e0879752813f0014000810f015e3d94892809797324ce425f407d916a1b4469c81df237251bc0e4964b0c7e344202dc41500b6207433b87a880e30eb4a4e8aa880df1b44a3b405b89fa1dc470a90090c25010e18c817908ae180a005cdcd0a7e2252004c20b15122a1c4ab859d139220941c28378800b2494005800500e207ec05783dd079e0fcc00483e7075a32245438d1f151e296403a874d0a6a235c1e087a90a22060402d842300860c54b5f890d00dd016e4e48d1f075a0c6410589c511262da406d8738808700141e080af07ba0f3c1f9800907ce0eb46448a871a3e235c3a687a900160f945478a5900ea0db402187a302f60c94237404387822a1c68f88d70a2211440c08a8f14b20f741e7874d00b6010c037400b800a01c4057800a80df0f041f28a871a3e2a3c52c83dd079e1d341b6806f02f611ba038c0af000a0fcc00483e7075a01d4019805280bb186418a40538c360d52004c92500a60f94057800507ba0fcc00484e102262a1c4e48d1f151e296403a81fb079e1d3429a88d707821ea428886770302017418a867b121a255c0bd80710845017689284230416059c5b44053815e0014004800b924a1e22004c92500160024057800507ba0f3c3a683f30a6a235c1e08053062a017400d8423191223b43d48319151e060422e86830cf629644b5801d27723c0c4a2846f0bc21d5a02ec00500a60c5402e800a80e301bc2374053800a0f04057800b00120f741e79103003623b422880208087169444040218a1a0cea005c00507e601d407683150dae001405783dd07e601d407683150012249446b83c100860aec1e7874d0a6a067c0058a551556) (ReplayFast.packedGroup 6 0x101c100806c80931da470f8f192c162aac55782f71a8229dc07c8f1c806f00dc002800d267202d42a14037800a003400080af114e00d448c8041116a196c01b80b2808302bc00088a707aa29f42588bff00520ff4087876301ae069404f4035800a09e4000803507b20034002870f015e229c1fd83d514fa12c45ff8237063605e44e58aab07864364486807312c2266c4c4804107fa04447d583910e6e18042d889d88083321c12a822301ae4c6c8e34035801a00140578001114e0f5453e85f5005e12c45ff810f0ac60ff2006c005015e000445383d51b0629f402485590082003420089190b320594555915f0a565c741ec400d808200046c18a7d015e0fec0248241114e00141ea855902760ff41178743006a0e940a78bff06321f8c20286d906260f6400980e10bba1954329800d22be2ab44e089cd0b622a545b487ff2061003633d85dd0db20c643ad870f1b0629f440e882b105221ac3218057155a27346d885b10c7a42dc360800c80af19ec3f1844b073e11444ae8ee30c7610740ee8271055a2a92020c0011b0629f405783fb00920904453800507aa156409d83fd045e1d0c01a83a5029e2ffc18c84050e1e203432d827907b2100448c859901c20104295860714c617dc2d8404186322ab455589cd0b6229844438a9516d2178417f81b30a5d00fe32e86d30ff615740d583d0805f00bc01f813f0c4900fe0178427018500be3448a45092e0d22002c001114e02bc28383d5005e0f6401f801d036e00441d2800504ae0102002c001074a0014020c61707e9001600083a5007e097c0578507114e0fec1ea87032d7e19ec5568aab139a3504002856d07f9001600080af0a0e136436988a707f6097c4118f5700090046057800107f6097c12c81b707b2208c1ea8d8314fa03a4b5f85dd0cf62ab45558e331a8227c45308673122a01541fa80410ac21004831831f00210156b5f8aad1c66208c27485250e320364100820b1cba0ff2020c6d31b8213647e983bf0f9e5b4c385854108d60f140958a3b03ed007600083d9007e02bc28383fb07aa00cc1fa801d0c2e0e9200ec25f0e9e0f64453882300aa0ff41768319003a1004362888b0cb600de8dc964a803b13a43a78823003a0104b5f8525249e2ab406c90291c664b0c063871903ce00da02ac74f104629f42338055080246342868e33223e29d466b40558082204a01fc8a7015e0fec12f88230a0e0f5453e84b117fe08dc019817900520fd452a8aab0e9e13a46d483c321b22434364402f800202bc283825f114e0fec1ea8d8314fa00841f2850d00aa06dc12c805b014600bc2b08401007e0c641058057010e148a01fc0af00020fec53e88a70a0e097c010850d00aa06dc02d802f0ac20964200859f01460e941f2882307fa22e4ba0846700e20fd401f807d0ca239d478c8db9153e1a0459c899f218101f628685ed20ee328a038cdbd2056485483b924f2af600f2017c0af07f6208c1ea8325005e0ff492783190416030c036c4511061016e057800107f6097c02a8259036e141c010850d0bea229c41183d514fa20fc892881307fa082c103883108a2117c06185610802021c2cf93ad10161a1a02ac02107ca00040578507114e0fec12f882307aa360c53e803301760fd41fe874f063200ac05180550ac21004362859f00ae39d47298db90dce2a7c340845d0bca38cc036896a80af1b1441186510caa194c2f680b90d4e10744ad89a502e2189c2d8880a80ab1434017924f00831ff429d402f8bda40a483b83392a8e1034b5c828725c100ae05d83fd0a1a06941e9881306760c240f887bf08a211ac77a851110622ab410089cd04ca028408a93610c16534c27f80c6804300040578507114e0fec12f882307aa29f42588bff006605e40148aab07fa14ac2889103077622e433b84510c12217427f84d319ee17ba00fc429251e32fc7e984db1579001600088a714fa164475784110fa60efc0344001924a0014057801f07e600041cd801b10b21384010811c8003007c0158315000a00bc000402b815e007c1ee802b03f62aec54383c10082108c3c4800500024ce41aa805500be107a02ac07d0165010600280af003e0f7401581fb0ece0f0400080a707ce016c029402b800a0004015801f062a0014017d3390dad00ae057801f07ba001400080dd06aa1d944608a87116a0f0401584230ee61b44b028d3928de077a015c10f0ec6047200fc0af000a007c015802f17aa30e442c94ca805f00ac00d801f00e22f140688005005e4ce49ca402fa72a2f2431881a501de02bc5e78ac7000a006c45b839b005e2efc6ac875d10ea0c44114928f278a13542a98d16805f00141cd801b01da19ec2ee850f0fc61d9c750804114e62aac48683c3225a22144fa8057153e2a6452689ef00aa00bc32a812f0a11015602a8356805f2574329863707d61b9c01784a080af02bc48982110ca6247a020c0050736006c076850f0fc61d9c0578a4b1a82548c48986510caa194c1c6895d00ae1e6450a89f90b2a010476f8a5d047a44b4553887a81db196c1c687990d16173c7fe40d1800a2f140688763272903469ca80050efe00d4a7a40718056006c00f80af000a2164270914900e2069404f809701a203b40c485dd0cf618548a48c1d17e21f8c0bc84171b6a286c55584510a56384c518881d091a)) (q (ReplayFast.packedGroup 6 0xa449c887d00824f341ee801102b900a600081ef03ca493c384401f8002007c01490bf006e1d0c0e38f3f200e176403196510926015413e8c5c80ab2b4c6068129181500de4608a89149600dc024cc5d18a612b401fc9350fc619440e1403791822a245258dad150e272468f803f003e00a42fa857f006e010e07581290f462f849dd832108ae3e0437e82730d5100fe000801f005242fc45c9741076a010401f8743038e3cfc80385d9242a07bcb28803d284a0c0c03d403f91822a245258dad007e305a020c001076a5d0445c832910fa00ec77a803d0cd202dc30485cd09fe1264289403f8afe00dc0948352806f303401ac93918ad00a6000865b233a17b400f80210052071c41b8f3e8053000432d85e9097a467434488c115122a1c5258d1f0052317480b926d0fc60bf46358837219500a632d85e9097a00a4015d47127563dc437593bd0b9100a6000865b0bd2467434482fd092e432c2b28493106e56aa010c6892e824ae4325401fae42244200ec65d1ad5006e00080d3233a198432e87c0803300041e384e500322284921803b0aba562a00cc001078e139418688a5167a1a6478385652b160fbc13340118cba1a6c24b400b80020ca48438b2d00f63d7a002c33d00030004201800500022f02002c0050002103a002c0af0002024c03a80051822002c3b293391809002e0008093015e2304544817917de30446a08075000a4ce4008801917b2002c60b9419000a00040578c110af234f460788691ce90066000809300ea001499c94190002024c05788c1151205e45f780750552305c1b68c11002214fc5438d1f151e29dc6a08ad3000a0c947fa82ef181e3d1c2958ba71e3a483c0c082f51615004600080af001302ac11c4005800a000420140058002103c60680af182200445ec874d0b7e32245448a61000a16dc0bc8a8f14b235043398ad306320744055853f12b6269400c8c0f17de01d42bc80088033207c3eb8849105e3c0c13a4009800a16dc000840f015e304400885bf181a32245448d410ce62a1c4e48a8f14b226fc3a68bd90632074405582730a7e2b4c03a86e5180e177430a8009180a2e9c06f8089171500460008403000200142db809300ea02bc2078c0d18223224544817905522fba002c001015e08e2000c9250022001400d80010032007400f80fb023e06da00fc01d000200640578011000a006c0d2801f02ae12c200fc763013d00760008019114e0044002801b07aa007407d81b70276150a00ec0af000a006c00888b70736000408581a5003a12c418888750eba35649478229278a133c2a986db2c6100760008a7d015e0fec11787e300320f644538011000a006c1b683d5046e452409d83b117fe0fd42ac89d302f2162c55590d90786259a00cc001114e001400d8011116e0e6c1ea8a7d16625d04b998a6f007a228c19880cd04562ffc281838f02f2182455588bc802324940008005002203ec0db801d0002001400880fb036e006c05d8020802302bc00088a7003e097c002801b07f629f40d2801107ea1d3c00c83d9005206dc258805506221044947803f0ac21004a338f168053007400cc0af000a006c00091030031004600080af114e007c002801b02de12c48928010803f000405789250a0d006689284b0800b2494002400d884e3cb2002c0350002229c01b83d90cf600ac0db8029001a001405783fb07aa360c53e933907ea1da400c915f155a2aac4e68d410ce6245400f85610802162ca9582b105ea259c2a1815707fa0c64072845f06ed007e0008a7d07aa0f648af8aab1a82245405783fb0ce627c45568db126720fd433d85dd07ca1c3c3d0806f07fa0c6411985b1074a007c72984a10fa615043129159249e592a00fc5dd0dca360c53e86510ca6592c4ad81a9130a262c00384e30956181423a80e5026d0066015800d000a4ce45888001114e00dc01486d1015e207448c806f003e486c92785432c9628b4aa38fd326e2006201bc001005600a401a800d000a229c02080af00020fec0db933907ea1da445a86d114fa2cc402f80370a1a11ac2b0840100860db41ef80490cee1824281946e809302bc00083fb14fa3c64a95865105e617b424d86b30ba9010e598846b0a1a22d41f280af00020fec53e83fd06625d0401e82c504560e640218651102a36e478c85c504c1010e2f6902901320a24a4a40418002229c0578005001a00d4014802b123200de192805f0ded00ae0148035001a00140578001114e0fec53e802b07b24ce41fa803722be2aac6a08233074a010c07886511cea100201bc0af123203c42a1402b8002229c0578005001a00a41ea80410802012433b803701ba22d48a483fd06322cc401585d50a1a183423592d314ce3f2c47e4049815e000445a87730da20fec53e8f190ca2010c59885ed0a1a11ac2ea80992c823bd2020c8b5122e3bd42794037916a1dcc40e89190f3e183c096966b0a0a4bbc77a846b033a05142904029806a003400280af0002229c1ea8a7d09622ffc0bc8aab00520f6433d915f0222207464383fc805329f40bc89cb0ee61b4445a810f07fa00a46998f80806b000401b81b7000a003405788a7006a246402084010da20fec1ea8d8314fa4ce432d806f07ea0ff418c80490cee192c32381432b023ff483b85f109b6134c94780650672174c14181eb29a6) (ReplayFast.packedGroup 6 0xca43bb870701a60edc0f18ab48023004408480410022027c05280af24e223045448d410166150c05ac001116234d485f92e100c656ec05a8f5b0ca23fac2d440b5800222c432f40b3800202946838041013e02bc93888c1151235048ce809d0ca23d6a057c0a50082027c01984d9015e044c5448d4120560004328924f27123d6a057c041013e3042052c041013e071c46080a5181a2a24525803f181502960208c10814700041da833281434674000409f924a004203ac8c11a861e6a038c1ff0001017600080d307023d7a029c00101a6467464183cb0ca2163447a91ab10aa233a020c921002100662da80528023006411c8019182e0044020805d17f22f8c00085b5183e185430d8b951a0e2ec41eb87a680bb000400c8041147e00445f78bd9064232bc5d38da50f0a4f24556894f21e62302020c0110b6a000400c8011180a337c74f4019800200641e7893911ae0f040ef80110082108c3d283211062082c0fd80331a0e18aa020c001002200640388cdf07ce017400083b31172010466d885a80e3000400c80110e06196c1aa919d083d010e15780708033004400c8c03008624e403a8c5d18d61d34036809d800242fc6c08093006e0aba04dc00106520ecc7ba8093197901d662e8c6b19122a245308d410e9a4f046328ae504a2084442487db0d8a0fa431686708087006400880010e06196c8ce8075091500d638f8000803300040088019008624e401a809b013a2304938808f1e921ed204eca870092347c22b80c08137010c008800107660ca47ba8cbd00c6401c351409389b6018c36987fb200e022201ac93900860064008809305da1c0c03e9271290e23045478a8714b2347c01a94890b921edc5f18e4d17c9024e021809300210266000856506d5024e00087030d450226000891b0e1607cc15740578002136c269870100ad01f6000865b0da62cf43c68d190a16026a02dc00107660ca402d404380861d0c008893900fa49c2043c447176901f6483800080bf05ac60f876b17610126565857f17cd010e00088c10032004402490bf25c20a5c03181f5086e32f449c80370086315c573857e808723045438d1f01d601544e48a8f14ee2a242fa93250f46259c4d8804300fa186c02f40378002136481580371b7901f60008d1f046e0f1c03682f92486521c69c80bd27ad01e6000955d129a4cb2024c01100aa012403ac689003e196c37f407180020ca41d98f75230e32f42d7865d205101b600083c703e6324406a8fd308e5017e5d48a2b17b5016e7ba8cbd0cba214a00cc0190021015e34c807b2861015600083c92cad012600084d9205636f400e8037996219442984019800242fc970806303ea10dc65e83ef1712186c5f885b509b200cc9c4939c80230064008840e8063000432d82fd0aca1574a9485ed0fee5c3c7f6807a8023004400c8c16802300640088c0a804300c421e40118032303400080190e8e23045438d1f0d7a2a3c52c8a89149635040998dad0022008460383c310be106c4488651233a4182010cbef0033006415d83cf0e8e004418a83c111822a1c68f802122be24e446b40218002004400c83150cb646742cd4019804200646248c5317ee2f8422b88ed042d00660028021002200dc62e8afb1872300c5f686bd0e8e0c844608a89150e20445258d4113ae16744e48bbb026617842ee85df013a083c5958945131e26a49038cfd1a4e35843e994710fda31ac00c895b082224dc0ad879c806f00040088049185e18645ca808f0ef500d601b8bdc80572b7c00040218022008401a802b18a63124616867b0f5224e4ac1403580020044010865b233a1ee2010c0110042015462e800100ae016c57388c10afe00d202bc00100ae016e93c8f3f024a1ed202bc00115ce23045448a4b1a82548c49c8c57126a1f8c108841116e64f2c2bd951a80ab0004024874711822a245258d41127231ac3f18d61045a0842024c021002200043a388c11512292c6d68129093e196c8ce89392c7100de22b83211a3e272463988e90c3e00da021cb87048e083c7c040378d421a1a015c939038d0046008927900560f3c0ef83c1057607ec01b84230f4a4caa01bc8b9118206e45438d1f151e29641e083cf11ae363cac6852a8057004493c88c115122a3c5438a4b12a229644e48dad006e00ac62e8bed1806314c5dd88d1007e0c8435e820b20b2332409c83791c76167422a85a7094e0294591896b10122512015c037002249e44608a8914962a1c68f804300aa000476c881d09ce19dc93c90bf0cb617a425e8bef00560bf424b90cb2a522b7c77b828103d212da021c037002249e44608a89149636b454389c91a3e17d402480210afe03ac0218bb117c61ba41eb83210b923e047d5867f11d201e410180db143a3ef44a0404980022a1c68f8a89149649e432d86890bda17a425e802100560bf424b90cb0c9654a456f8ef7257207a414286e1207100de008927911822a245258049003e00dc02ac05517dd00de00f801124f223045448a4b1b5a00842bf803524f223045448a4b1b5a15fc0948216804324e4488401f8cb600842f64011803e0f3c1e082bb0d7a1d1c0ef85350bea23045448a8f150e296468f89c9264a238c0088423064231cc7c086a10b3a083c3d5401185761d1c4608a871a3e2a245308a4b081e000445c8329217e)))) (q (q (q (ReplayFast.packedGroup 6 0x347c02980490afe115c8968ada80a70014008870f159e2fdc10a8bd6809b000401688b70652058c43e803b109e018c2ab87cd196a0a447c680a28083000445a86d90766078c39e8d3714de010407e403d8002004401e8939003e072c19789a08083213c3cf403d8002004462083c7116a007c49c85590db223045448d41007a46dc02987150fb900f600f89390ab2230454389c91a3e004462080090f42006c0118651126a23bc57180bc8047000485f802916620f1c45a919d0bd2011c3c0911b007a088498e401b80221c3c635804117f9002e00088b50db21c547dc87cb1a32380c42b4009804600240008023003e15644608a891a82006c3e9800b009a084420887f90a850136000801b005a0042020c04117cd00e600086990aca026421c83f68037004401c80ab0046007c2ac88c1150e347c5478a7715123504525801b009a20749dd92c7126a1f8c58480e3256641cc108401b8002004406e92b50db20f1c249865b0131002e011801f0ab223045448d410022006c3e982510ca2000445a802d001646743c3401b8002004445a8023003e1b6400d81cb065e229200dc011000200e445a86d900360374452808d8d22124a018c001066a466c1148d7b018a353a011c939003e008c3dd88c1150e347c008883d0156013c01886770ad5008e008801f000220f40118f2f0fee035433085f10856596425790110d5d008e0008023107a1b643e487cb027a43bc34c811b0d5e01ec11093bf2021013600086d901ba1f2c09e8d030d3250c406a8a2f00f50106190845711d21a843ac403980020ecc1948039009a1e62011c001116a20f436c804f167a346442b879f0aca1de47018c9c803f004499c802328e2010400f808d0b66302c46088ef1512303c3288a4b0c3a3642046c001011a036c0118011011e22bc020801f0efe04942438a891a8229843f38c110ca2303c56f80170dba08740f2812d0d32073440e82711dc21ee2046c08f011a004206dc0010046023c02081a700ea10446b4801f011e004404680d7a03e2e2a011c00101ae023c008884d0db2010400f80230b66302c4608a891a821f9c328802b002e1a64a798211082212dc68181e90f961f442c382cc81af0044047800106521b64457893315e1030600083b50861023e020801f047101deb1c87e30f71013e7dc8000803f249400f402380021dfc45786d9109a37e409684f71a31007e0008011003e023c29c401f8002013c0478023003e1f4c0208011005a16cc46088ef151219445258fc92566512406f9638809f0044020801f054201dc06b40238002007c3e9804100224ce401688f9054216cc36c82b3118223bc7dc8699150e19440478787139200ac803828503d20734100943526a23e048e08f5d1871007e00280db01820104008933928e2007c075804f072e512407687b91efa008c28e40ed800a0e5c008870f0f724d447be80230429013e0009339116a013c39d85ed0bde19442c688ef007616ca075c001116e0ca41d988a50fc227742478e1281d3000419488b72616229200fc0db00224ce4a3880c10082007c074865b0bd212f47be40e980024ce445a804f0202007456f803b0ca203962d988ee803f000406d8011267251c406080410766007c06880e50b6623bc328802a81cb000419481630076155426a85cb0cba164a06fc57f2869036e06f80db01820104008933901ca01142d988c1150e272400794492c7250d4024857f021a3eaa007c001116a13f46fd85db242a003c77a8695217e401cab8856710a23dfa072c00100221dfc07288a10d3242fc80384f70a922c84014843706121f1416140e5800235b401d40df8002004436c82b30d32229406e95290cb62b7c14281e90f961ccc0e640dd8db2018c32e825a81b7030406b403980020ecc19488b7009a5ccc4228c1b295229bc8a08229007a00e40c8872c81af000400886d9058e01141d9933907e203440158f5f00f6179c27b86b50a6d034645b85828183023c00040bda3be1f8c2bf8c5280ef00041e483290f3213ec45b8e6f2bae4ce40bf8f8d0b66104421b807705c601d2020c921008102ce00086d12b790106000804112721764008877726725a6c34c80b3017a030431a80d1008a0f8411f84d5115a0b42068c001019a0afc1608b7c819b0004927873500c9030600080111272010405980bd267251c42ec87772d361a6451f80a5008a0f8411f8faf0fc21354060888f0e622292060c0010bb21ddcb4d86990182031ea948000814b00042ec87772d361a6499c80c3111e2074423819b019a031c32880a4818f000401586b903d219dc0638b7c819b00040cd924f0e6a1ae40328677031a40dc063c4111b6a305a061c00101a617643bb969b0d3255e496940bd800217643bb969b0d3202f47f7871d01830ae415b84b6817b000485f8f2e816700441f180b2816f00042ec87772d361a6401586dd043a046c6b685e92a52149c47d40b39272152c00840af800217643bb969b0d3202bc015807b249e55e49328fee815f000436c8699043a07946b681cd050a54a2020c93900820042052c8ef1b721d2a020c00101160ca445b85d90eee0104022823f1f5e174404f924f0bce55e493288a50e56223a04fc001065222dc2ec877700561b741148de32db23fac35c87491449022e0008223076a022a020c0012672) (ReplayFast.packedGroup 6 0xc6000807102fe2c5421b80cc804f03c4019802500120e6c07680272706008e00080ed0046493c3348437011a533a013c001001203c40768031004a3af4019892924821f8c8b3839b01e6005c54c8d1f004e4d4200bc0011d5e084432884110056539c00b8512804f002407880ed22ce009c22b83a7006603cc0128ebd0a221df4044936681e70004076801f1f9219a401d40f1800200cc978847102c60ca498888b700120e6c59880ed1eea00ec199922900c619a480387c2804f009c00440b5913a30a2019c0b5004a00241cd80ed00ba00cc023800103e6324406a92e100c610dca9e803b0926071481495870d6e5202076d025000102d600080b515b24ad421c80250066016205ac0010012009405a832907363dd401d80630cd2401c12e80470f8e32a205aca5b000102c600080d30073000401686d901ba00ec3e0866100710226000802d05660374249405d905a0e9c4634059800255744a684db00b20222012c0091272009402e8a3f182e10d408b840f0ef2000421e80d3233a228434c92d30bde194469f84af08225b8c590403188460e9c1f34025801224e41cd805d006202d400083290ef2022c11192f125d65b1c8e5818f2e6e00949154031800224e4194805d00120e6c0769685209602c4b638ecb01ee22dc6a3803081db000404592f125d602ccb6391e881b3000419487d4818f07ec1d783e680bb002449c805d147e031c000840f182e045c21a843d1a0e034c0928699233a4b4c79f85ef0ca234fc25e8411118a2d146078f112ad9031e0048435022e000421e919d1906228434c84af07fd017649c800900ba02d6b4280a78002034c6b48f8d057a4b4a02ec939081e000449c8ccd181a01743a38c0a80bb24e4606800100120e6c02e8ccd065210f42a187b901de029c01487910bb2401c32883630f7a0c2c2088267111e527c100881d1cc501ce0008329087a01ca053c001065210f42a1807381de2b7c803802904360c2c133405d80020ca421e9741217e00a41b182fb0616099c10d89a280a3000432d802b0bd217b426a9392806b2eec1d78b9e804f2e241d38bd6803f19ac000401180020f1c6e5400b80021e5c01680f08013002c0048108801700240ef80110782007c1ee805d06aa002c01384230f4a113c1aa876507823a2c1aa87651182144440e88b5150e27247c08fab04024d0c588840f0002036401a8538804f002c004805d0022103c00086a30002029c29c400b8012007c1ee805d06aa1d941e081df0a6a004415d88c115122a1c4eb8d1f1392436400584230f4a0c847e88c730b923e047d586a10c3e20744b0807312d626244cd89ab004e44b418a88b506ce18cc58781b3060d009e1908177036609dc14e80512b4d002e004840f00120f0400f83dd00ba0d543b288c1150e347c013829b0022010418a800b225901060008329008231040e540b3800222dc1da822325d61a7442b804702a203f202ec0112672002400f83dd0782077c00882bb190a2a1c68f89c90166017421187a51fa217247c0912d08de20741008445062901760008011116e02cc004801f07ba0aec6428a871a3e0f04155846f07e2030418a840f225a114469b8c1b00ba166a059c009003e0f7415d8c85150e272468f8a8914c2292c1e081df00220574013842318e617247c08fab103a080422285fd0629009e004801f00220f7415d8c85151229841e08a871a3e292c027815c803f00240dc400b800211443d286291c2622dc60d8d3700ba0c8a004c0010166002400f801101da002c05980c7004e002400f82510ca202d4a0c40eb81d6000205ac001233a02d2005c005000202cc00880c7004e0024368801f0fa60a2c3cb800b28f903c6000853d0f2e3a0c68388190b1e134c02380650d320254160897a81d7034c196964a81bf03ac00040c781be02ce00880090c221db405980c681df42fc00040ed953e253c460869701d7341c29c40df804e08e206dc8630001014e8ad8000804f0004004801100aa14e200dc00127125bb2005c153109a1f2c0058e0321de413a004c001001251c400d8027003e15644778651180a186c8ce8b8a8037000400f80270ab20024a3888ef0ca2006c8ce801f0a8500f6254800080370024013801f0ab223045448a4b28e223bc328807508220044011801b00a5009e01389390079009e000801f00221c5401387432c0a05a2013c00100221c540049471003e23bc32885ed233a05a439d85030652009a062c0010a8602f632d919c813330143af8c0a80a70004328801f00221c548ce85ed02d21a4439d401b800235a400087bb2796073ca908d2705ca3072004c0530022213400d8009003e15644608a891a821f9c32886d9119e17a2029c01b001208e200dc009003600f2024c6510142150a01ec01f2831006e0008011107a195c85f8f2f0015002649c801f0092072c01e80110db20024457884d05c20464467886f0be50026000803d003e24e42ac88c1150e272468f8a89149600243d080530036023c05e88ef0ca202648ce94488133000400f855911822a24525808f017a23bc328919d01bd023e68e92b280a7000449c801f0092072c01e801106520ecc0f18f5f01a6150a024c9250002004401e804d046e007c49c855911822a1c4e48d1f00121e8400d804918a6512466389348093007c2ac88c1150e)) (q (ReplayFast.packedGroup 6 0x55432a806511221044969802902b6002408f810d047a227c574828f00f6133c2ad81c11c4212ea05ec68108be112a04cc11f01f202644f688b91b2e1b7c119839304023352053c00902de009c08f811901f60c340f9803b03fa08cc11089ed020a133c2ad84bb046a13d40238b3504d9025ea3887d3001201fc608804b823e046407d81f3007606440fe82330cba088402591810e4e133c7ac407f81ea0022038c11f02de02fc41c815300ca551432c402780e2009c2074071812e01fc004811f03ba16cc0388696812f029c04b80270012047c0ee843511de19440504097801202f4004807f012e033c3e987ad01ca57d2067c0a701d61f8c0c58097019e009c03f8009023e034c0ee843511822a1c68f87510db2302c603915f103a486c96940eb804e01fc60840e5915e047c36c884d145a086204bc0f702d6025c013800901a603940fa843511de194407585eb09b6054a072c0d301ee05ac04b80270012047c05380e5086a19447fc85eb151212f46a082110822085c0f8c1cf06fa302a0b5c07f02d6071a04bc1f10406033c03f8071055e025c3eb938d03a2204a04bc0cf00fe025a0f8c1f10407009c03f945282d749c41018086819f002405e816a810f033c043418b80fe02ac013823882d701fc0138009023e034c0ee80a50bda17bc96986510cd204740bf81630386340c07287ad02fa05ac1c5818b08a6132c3e587cd113e08242b340e5804e01fc21a80e4849705f4522824a81971f4c06587ac84b7047c45242578dc20a7a03fc92100fd0016002851c842b001410a40018ad2000212ac7830001094e39d800082e700140b941a7834e0002127c69f00010936386800084930dbc000424799620002120c3b9000108f6135800084770dec000423389ca0002116cad9000108ae42d8000844b1c5400042218a26000204ac0950001087e4bd800084371a8c00041bd837a00020b4c169000108665788000842f2df400042139f620002107cda50001083633a8000841330ac000420797be0002102cca90001080e1e6800084035c3c00041ff8d9e00020fecc3b000107de6e5800083eb337c00041f3976e00020f8cd07000107bea23800083db35d400041eb997a00020f4cd3f0001079e6fa800083cb16ac00041e38aea00020f0c4130001077e249800083bb10f400041d7952200020ead3cb000107463a28000839b1c7400041c9929a00020e2c93b0001070e6b48000837f57fc00041b59f1e00020d9c7e1000106c669d80008357331400041a5865e00020d0cd81000101ee03d8000833f3e34000419d8d3200020cdc9dd00010666b6a8000805b00b400041978f2e00020cac539000100ee01d800083235a94000418da04200020c4d1710001061e4da8000830b001445d4181aaba00020bfd265000105f6455800082f756fc00041799aa600020bbc005164d05d6a9e8000812302440004171a8ae00020b7cfc7000105b6a92800082d7200c0004167aa3200020b2d4250001058e484800082bf12dc000415b86c600020acd2eb0001055e978800082a746240004151a32600020a7d18b000105168c380008287001419341419eea000209fcab5000104ee77c80008273391400041379d06000209acda1000104c61d9800081ab035400040d381a60002097c359000104a61948000824f0d74000412586d20002091c3650001047e1958000823b10b4000411b885e000208cc4250001045621b800082230d84000410f86b60002086c35f0001042e0fa8000821307a4000410383da0002080c1f3000103f60f2800081f70f1c00040f9876a000203fc009017a01fa061c00106561b4c11895bf15e102f600080d31906204c26d8e0480ff009c2078001004e03dc03f87bb014e10d44608a891a820024069919d00020cac328924f11ea10b49329579050e357cb618ae902d212e4a9f40a5817a000203fc00101ee009c07d80f901a601fc00080d301ee009c07d84350bb20024195877701865a6c050924f0cd2499448485c1111e07a4a3888470d6e1ab4052814523fe11440ca407f800210d4004832b1ff22a246a085ed0ca2493c336866911ea10b414384072d86019c206807f2a7e00542b340fb801200047c68d69057a10bc06640f980120004069919d0bde198432e84cb00ca24240f4814b115503de0008009065610f207ac00106563f1c41c8a450192064c2ae8b76813300040f28336811f2a1c68f8a8f14b200241f28c291752307c2a28c20804f0004a8c8008804b023c577402191860002004c0f50042061c00480f50042045cb42839b004a009c01080f501ad009e00088b306521a945208b7525c60bac1c940218002002401380010042002407a84351f1a35a446f80a080430004069843d00424b4c2f685ef0d32231469f40218002008407a840f28e2303c04c80d325a617b42f78d3f0ca212f42088205153e29346c88c0a8043008400040f5924a0092013c39b2cad00960138025047103ce4548c1681e300047c68d6911be17a2067c74d25c900c600081a50e8a461c36980cf049a3f4c26840278002009c004839b00623dcc1948f7501e2249c65e40f18002009c00480311ee6011401a80250736023406c80d11ebe01ec9c180ed805613dc35a8b2481b32cc406c408d818e58041d789ae8063009c004839b00622c44019c5d70001) (ReplayFast.packedGroup 6 0x47c07d81910282029a051c0270012047c07c88b702b2055c0518477245201ec0b28123023600a205dc007001202ec05fc04b047102ee08f811901f607cc01d819b024601ec267850309761614102401d8116009c004811f017602fc7b988c1151200741f08c0b0122303a00ec08b004e02ec05f8f7328e223bc0038651003a0024075802b01de1b74803810914f2124409a40bf801251c40038027021a00f4b4280f48177012c00482390133047c0f98099007500760048027116a00d4112825b01d2176c00e86db02a60002045c007004e002408f89a1011602ec012800528910096004811f13421b6401388b704320a3c11480d105e23804087884a800b012c003870f004e3dcc4608a8914960094b1c8b7f004e3dcc0028215174502ee004811f000e268402e80ce8117002400386d90096009c027808b01763dcc4608a891a82084420882790012009c08f83e102be340cb508ae90fa215740c340bb800e013c004811f13421b64013865b13f6064c8e38107051a06f4262807b11b102be016824881171b6412d804f023e1f4c065824922860524045865d0cc2054c26e806481171c9c0648d650aba0632025c027015e150c02594711272009c045968511de19440038009023e02d612985ec815f012ca388939004e022cb4288c115123504108841111de194402280070012047c11f85d1097a027c0f8815e807b22dc01e81ed03de1b6c0a584408117012ca388939000e009c04580472706025e3bc88b52c0a03bc0b48029043a04b444182688117009c004811f0116045c9f488ef151219446a0802b042203f410e86dd0822018609294d301aa401a025c009000e1b6441e963f1272009c01f804b008a023404b83e100c2009c1f08009023e1f2451681e503f201ec2ad814e812f047c4d086d9116e086416f8e16811b1b6441e963f249e00ac2e8851e8097002408f80071342009c0578542807f002403f80be806b22d408f825b04a6089436d814b0495001e003804b004e002408f8035007e51c49d580831ee601d47fc84111512292c046815f039e1bb4605408d924a001a03bc11f02be22cc11e403f809600d40038027011a5a147fc8a89149601dc6058027012e58e401f87b4812f002408f91b70d76039a03bc08d0012009c08f8077236e03fc36f86e11a6a0f840b8408d8012047c08c81b108da3bf400681fd0e7e19a410240359242001e025800907ca001ca3893ab016a025c01a807511ee3fe40b08a89149635046d68133296a05da01ac027011a00d205ac007275651c4025802712725a140738c0a800f001c11c8027000e231c05d80070096002408680090232009c463811f0c3602d40779007001a0a1c235840d14ce46a207bc11f02320434176825b047a340c12b40078012009c0258045127203dc00383e102d61944075810500c31fd40c34007801224e407b804b017e009cb428ff91512292c4f88045023e001c47b88910fa610440758105249e0a1c574884b081a1aec36f86e104660714420812b015a073c3e685ef0a8212f424186ef00c103ae0138542800f0db4004893901ee012c05f80272d0a3fe40758a89149636b400341058bb200ac516887f0b79001e32a86530ca23504525802700120f942a187b90a1e00ac35e81a90266257c4fb8b0f0b3a050c00384c724da1bbc3e981cf145a2fd470040bf823e02fc41c815303321024681815f02b60dfc11e40f792720024025811f01de3cbc0b7823102d619442f685e901ee1b84700828f020a0444b61416f9172421c120416b8096009c1f096850012047c47b88910fa6104411991812d86340c0af4155823e02fc41c81532a8a06643c582871485043608c80691a06075207bc20500560194143838a81eb194447740f388d20a340f340d78caa194c3768133030a06bc0d685a10bba18b42528c3081771864444404b8176012c06740bb801203ec08f81410322012c01380a7a00e4e0a04cc65d040901c6004805d823e035a025c04b001201740388099004e00240418117116223bc3288693124217b42be9254813322c4004811f236e009c04c86df022e080482388ee80e322c408f91b70156046407d81f3124605040d882330dc6529400a405d80e201740794097989a3124629800318950176038804b004e002408f81f3007602ec02e80a680e3012c013809700e24eac60580f5022e039a07ac0f91172002408f8c17181e30340488a5515563834568913081cf23bc46086510e8101c604b804b046e009c004809900e24fa408b8a89149635041088c0b11de195432986510c3a05ca04bc04b004e002408f81f30076075c0e78097275602ec05392410dda293c1028aa10ca20942053c8ef0ca2081204bc009023e00ec3fa80a68097009c04b886500ee025c3f18c4915c61fac43294710fa608dc0138009013203d4416805d2bea560c476845f1816012c6e680e6812f51c40138097124258e407ac009004e047c07f91b711621b7c10092d31a6a299c0be4097812e002408f8c1101af03ec0eb81410051025ea3887d3012e035c0138009014e026408b40eb804e1ed204bc09701af24e40674073a49e01ca067c02701ad025e4608a89149636b4a3880970fa6029c606800928e205bc0049471013223045438d1f151e296454487d3023e305c6058bd90f461fbc35e80bd12d2))) (q (q (ReplayFast.packedGroup 6 0x1afc3784019800a10840014007800a000c2d987bb002a009c0228009011a001a002c0210032000c2ac8005034e00544578009004e007403a862f28e2121c5448d4104a219440f6802a800b00540138195000900860048101002a065c09b858f02c6009c99c80470129001600c8239000600142ac4019803200540138194803300540138021008e0062010c01500061d0c004811f0bb25a6c01080250cda493c014812503de01ec10e94d2804b008400a8009023e00ac36e80fd043a0182010c0150012054c08e811b09aa19a401485eb165202dc093821d1106051a00cc0970a85005600a80030042009400c92710346021a00cc015000600240518018804b00540018743004e002408f86d30342046c06a821f0356021c84a805e8043005400180090276021c00cc5b500bd005600181c71242005400180270f721d1c3da4015802a000c79f9279038e1d0c00480190bb203bcb2890070052018c0b1807b00120a0c08e8027023e58ccb61806714ce06f4326889f1339006600480f902da01ca00ac0031e7e49e4002c009023e064407d8141200d000e0138005032a00540048003000a009c08f8019006e020c0108315236e00940e4821e804b0014004811d0169008600a803e803300541e780270012000c002813b003207ec06383dd004211bc04188d50d8a108c71d8a59151e044a00ac025000600140138009023e00dc0418015041a072410f85f10cd2054a00ac037004a015c00480030106012c002802727d22a246a08059002a068c2a140598822054c10886690fa6081a02bc0090006020c00280a3002a009c08b8056802b002400280030106009c1f080a70156047c10f815f01aa040c00a824f0f2602b200ac0ab023e101c2048293015a020400a4057800a002420881531122136c562404b804e045c0048003000a047c8db820d039217c410f8651011500de0128003000a009c004811f0da6248401b804b043e035404981a11fa601940858287014e0b0c13180768097047c23c88b31dfa086201bc1530236024a012c925000500862368119023e1b4c77e8219004223fc11d40218da6047c08c8efd04323f4c28081888033248c001c027000a06540108239004e000c1f38019000900860018005001204ec0fd83cf12720f7446b8021084600949e8846e804b002409d8231003602d40bd805703a1008603880048007000c1cd8005004e002408f8021009600dc0fb8f732d0a009400840378042000c1cd8005004e002401b9685022e04040f08181029e035402c40378006001401380370011012e00280270012012c01bc13b006e01bc7b9404b8736001401380092d0a04040a784db0cba17a201bc0090736009c08f8119027604d40918f730392119c4f68ca300d201fc8a08cd9073900860018005004e002405189392d09000e0028027032a000a008c11f0022046445b813108ce05440f181d5014e3564a54810325ae5254149849b0816060c00a40038006027401088c1151e296453b8a8914c2350400483e515f631749e08c6518d62b94477821112e621243ed80e302c20b3c2b8831c800700140048021013a2304001813b009602d403180370c36023a04ec02104720014004813b00420272001cc0d181e000c6084071801204c40a880a725c100860388021127223045478a59000a009c00480a301760f8405380bf28820bb44608a871a3e001400495d30cee19ec9278370817f30bcab78a348177001403885b5043501c649c8005004e002403880a307c2029c05ac0ef25c1029e031810b029d028e0808785049a20141b980d502c501c649c8005001203bc2ff837325c219a408581630bce091a010c0050012083c01080710042001436987f326d2086a010c9390041022e20888908043009c002820f0012022c1f0823102f61fcc0da80d50042042c970408b864a002203fc00901e6046401381d50262119c65181bb22820e3a038c2ed0185012e5438d1f151e2964013800907ca2e7c5ca8243172d0016002840f124a022c051800500fe0f7401383e700120f0403881fb018e012c55d8a871a3e186418a86f708de0a6c15583548117249400282bb079e1af403f83dd0012235c02e808a8147001403f83dd004e002405583c1014609e404c81fb018e2aec5448a871496298468f815c814702ac00483dd05760f3c46b86bd0132022e0fd810d1aae108a03fc0050371012e0868008807f009c2cd4007924200240aa803f00fe053408c80f703b6198431f8fe4800b00240028007009600740418027023e022c051823707c206cc73940a3800a0024003804b003a51c404180270116045c4778651023e02d43dc8009023e001c002804b003a51c404180270116045c4778651016a02ac9f48a87151229846a08a4b01ae1afc7a88ff08117249400240758232047c07d819b1ce5007645780ab023e1b64072884d043223e47bb81bf08fa1932002c04b000e009c00483e5011651c400e80a3014e02fc05d8f73000a2304477807518a62bec6328a890caa194c35f81771496350409940bb916e009c0048119026207542338d591a063e72053c0a3011651c400380270012047c05f810d1ee623bc32880b48147007404594710096001c01382370176028c0538117090e23bc5448a87149635045308d1f0ea2302c63286bf01ad029e05d80270012) (ReplayFast.packedGroup 6 0x1e6c32886550ca63f240bb83d9054e386c89f400f803a000c0068013000a00540148599045e000400883fd114e24647e8845711b636e4316962a8003007411c8009002e003c000401780062ffc00e800d000a00240018015000e00a400988a7123200441fe84571fa22aac6a08f1d0836434c6dc80012672036c1fa81b70ed22d0c76940018006100c004801d0052000c009800d002a005c5ff81190b3208bc00888a702ce000404c85b304aa073c2a180090cb6047c08c812501aa07bc0ad9007024200aa00bc00d000a001c00980290006005400e822f00220ff445389191fa2115c5558db92c5635042b8879b2a46106c5294011803a08e4006801d0012006400d8011002d006e0018403002e00248a4810c803300240108017802e04e400440178006100c0018bff0032005c00e800d0006001400a80290b32229c48c83d9227e177446d40198032000c02d84028033000c5ff8403001a000c01480070012001400e8015002616641178129114e2464098801707b201441fa85590b16024432d80a514e62aac06887d9221629a448f8a0719ce07fc24e854e802f002409880d8802b0034001840080270034002801d00061582007c1670329003600184030012003402a8194801b000c00c800308060024007811f134200340b38542801b000c201801d000a00a40018009114e004c007811f13420f6433d822f0fc6005c2d981b702ce04341d2804507fa0e8c006845108d644b439784fb0b9e2ab45248537139a12f40138cca801b046408f800d1dfa2e42009c015001209e4007c00308060024014801d000a000c00f8017001e2c44453822f0fc61b6400d83d900460ff42d180490025008e09880330a85006e00e8017001e072c00d401f801e007400b81cb018a006e0048017034a2682007c00308060024014801d00060014003801b17fe229c11787e3002e16cc0db86d90f42008c1fe85a308ae3a8400783d90cf6004c8968d091b6a19543298aab0d821b0c20c895b13ae2c7c4d28277060d003e0048017003e37ec2ed81790d2a01147e481cd229605fc00740238012005c09483f10262050401180d1008a04fc076807a8047067c0e182bd0199006e004800317fe229c02785a3003602941d2401b803a002400180050052001c159819d13420f6402783fd045e1f8c00b85b3036e03841d18fab139627345258d41155a196c1288f170b9231cc2bb85ed111a021433b80b9112e29ec054864a802f000c00b8019924a100a00bc00901be005c001805d0805005e004801d00062ffc453802d07fa115c20180fb002e00640118542802f000c004877f004a229c36c80172dd60f6200bc00501f6006c8968aab1a82005a016c009025203040ac8157044603e40c782e3238e00b4b6384890166504c078922c805b002400e80c100820132012c009005a02bc012402d805e000c201800901f602c40168039008e037406a803b03be0194097813d061205d4392826e805f000c201800904f20224004401b8052001400480030fa61f8c0cb822e802b007411c40098006100c492801d000600a4002825f114e141c411801b07ea1d3c004802f07fa00c42b084010d8a00d409d8015036d00d60018029000a1b141fe882317fe168c22b958f1b7218b49e34031803a000c283801b00da0abc0e880b4805f000c014800900360fd412f88a7104600f4200802f048a0f62017c003003a141c098801b04be00f401782af028a08aa017c00307ea229c09d8bff006a01e41ec400980060014014800704be006c1fa874f114e208c0178401006206dc00483fd1d4a29547198d4114ea42d43ec8e7516e63c72004c005003a00a4001802f0802158400d83f504be229c411803707b2463401a8a5517fe298408c800900d100de00e80030a0e006c0218031803a000c0148005000e097c00d83f5005e100445385610e9e167c36288230a0e04ec5ff803107fa5b847e684570b8e2aac03593c71a82153c78e90d3169500d600e8003000a00a400385610e9e10042cf86c509d24634afe87b314a900c61168115016900be00e80030036141c01e802f05da01f2017c003003a00dc0db803d0a0e006c1578b11005e0074001802904be0ff410588a71046141c01a839b074600c41d24037803a000c0368506803700740018029000a097c45388230a0e00dc01f83fd00361004362804b036e096400acea509ae0052025c01d0345006e00e80030a0e136400d403f803a000c2838131025205040f58063200d00f600e80030136141a01bc01d00061c0c283403580060ff45ff85a329e100a600e800307f5009e44c86ea804b000c2014001916a084c01a825b044a176c36d8000804322dc027825b03da00f40f786db0cba19840a5817d00c9007600189d08033034c0ee80a125a606742f788c503d10056b6e852a801309c442440078006360a002ca7d0007009c0018015000a001c0ca878e800f24840138015032a001449c802707ce00540018009087e0aec3af83550c320ba418a4005802a009c0ca8005000616cc490800500061eec2d98027008a00543a18009023e006400383e10bb208fcb4d84d502a6053c09180d500f604248034007800a009c00c800728e2000c3a587bb0b66011400a8009023e526411f85d1097a135404f81530ca2179c7578125153e1ee40e78a4d181e)) (q (ReplayFast.packedGroup 3 0xa5c05a400b803a003400a80290012000c1d2800f2672002c0db8011114e0ff45ff8ddf0027014c1ec400f8006100c0068003003a001400a8029001e08bc000801107fa229c48c801307ea156400b8a9f15422a645268a7714ca347c6938b09241e0bfc05e8e8f035a171414c8226802f000c00a800d003a001c0148005001e16641178001114e2464758879b0caa194c0bb80e31aaa04ca009c003003a00140098029002a003c5ff822f114e01740db85b3002e2a7c5508a99149a29dc5328d1f03b2349c0e98346802f003400e80050012001c0018029002600540078bff0022229c000805d0b66059c2cc822f1d62) (q (ReplayFast.packedGroup 1 0xc2018001155635040024001805200540018009001e229c0008055227e004a002c007002a0014014800f0002015400583e51e3a39d40b0865302ee) (ReplayFast.packedGroup 0 0x18403124a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474796 : (runProg 6 (evenMask 217) (s2474796,get4 s2474796 0) p2474796).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h32 h44 h58 h59 h105 h106 h112 h122 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474796 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2788,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z898,Z3651,Z898,Z898⟩,⟨Z1466,Z4088,Z1466,Z1466⟩,Z2183⟩,⟨⟨(R u71 Z311 71),Z2892,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1034,Z3837,Z1034,Z1034⟩,Z1579,Z2398⟩,⟨⟨Z521,(R u128 Z3243 128),Z521,Z521⟩,⟨Z1191,Z3942,Z1191,Z1191⟩,Z1784,Z2583⟩,⟨⟨(R u7 Z706 7),Z3425,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1356,Z4014,Z1356,Z1356⟩,(R u70 Z1935 70),Z2684⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2808,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z931,Z3722,Z931,Z931⟩,⟨(R Z1502 u32 32),Z4108,(R Z1502 u32 32),(R Z1502 u32 32)⟩,(R (R u44 (R Z2246 u42 42) 44) u48 48)⟩,⟨⟨(R u1 Z377 1),(R u121 Z2938 121),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1069 6),Z3877,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1647 1),Z2422⟩,⟨⟨(R Z575 u108 108),(R u128 (R u112 Z3298 112) 128),(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u57 Z1229 57),Z3960,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1822,Z2625⟩,⟨⟨(R u112 Z778 112),Z3512,(R u112 Z778 112),(R u112 Z778 112)⟩,⟨Z1379,Z4032,Z1379,Z1379⟩,(R u7 Z1973 7),Z2700⟩⟩,⟨⟨⟨Z163,Z2835,Z163,Z163⟩,⟨Z964,Z3765,Z964,Z964⟩,⟨Z1525,Z4136,Z1525,Z1525⟩,Z2306⟩,⟨⟨(R Z443 u42 42),(R (R (R Z3074 u58 58) u59 59) u64 64),(R Z443 u42 42),(R Z443 u42 42)⟩,⟨(R u70 Z1103 70),Z3904,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1696,(R u57 Z2496 57)⟩,⟨⟨Z613,Z3319,Z613,Z613⟩,⟨Z1271,Z3978,Z1271,Z1271⟩,Z1852,Z2646⟩,⟨⟨(R u65 Z828 65),Z3566,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1409,(R Z4050 u32 32),Z1409,Z1409⟩,Z2005,Z2738⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2856,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z992,Z3803,Z992,Z992⟩,⟨(R Z1555 u32 32),Z4159,(R Z1555 u32 32),(R Z1555 u32 32)⟩,(R u112 Z2359 112)⟩,⟨⟨Z484,Z3178,Z484,Z484⟩,⟨(R u71 Z1144 71),Z3922,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1747,(R u121 Z2532 121)⟩,⟨⟨(R u6 Z653 6),Z3376,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1312,Z3996,Z1312,Z1312⟩,Z1890,Z2662⟩,⟨⟨Z868,Z3599,Z868,Z868⟩,⟨Z1426,Z4070,Z1426,Z1426⟩,(R u57 Z2080 57),Z2762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2793,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z905,Z3668,Z905,Z905⟩,⟨(R Z1477 u125 125),(R Z4093 u32 32),(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R (R Z2217 u105 105) u108 108)⟩,⟨⟨Z315,(R u128 Z2900 128),Z315,Z315⟩,⟨Z1041,Z3859,Z1041,Z1041⟩,Z1584,(R u112 Z2409 112)⟩,⟨⟨Z526,(R u128 Z3247 128),Z526,Z526⟩,⟨Z1200,Z3946,Z1200,Z1200⟩,Z1795,(R Z2591 u122 122)⟩,⟨⟨(R u71 Z723 71),Z3446,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1366,Z4018,Z1366,Z1366⟩,(R u70 Z1944 70),Z2688⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2814,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z939,Z3732,Z939,Z939⟩,⟨Z1510,Z4112,Z1510,Z1510⟩,Z2278⟩,⟨⟨Z391,(R u121 Z3027 121),Z391,Z391⟩,⟨(R u6 Z1076 6),Z3881,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1656 1),Z2434⟩,⟨⟨(R Z579 u108 108),(R u128 (R u112 Z3302 112) 128),(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R u121 Z1246 121),Z3966,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1831,Z2630⟩,⟨⟨Z792,Z3521,Z792,Z792⟩,⟨Z1389,Z4036,Z1389,Z1389⟩,(R u7 Z1978 7),Z2721⟩⟩,⟨⟨⟨Z190,Z2839,Z190,Z190⟩,⟨Z973,Z3775,Z973,Z973⟩,⟨Z1530,Z4147,Z1530,Z1530⟩,(R Z2324 u105 105)⟩,⟨⟨Z453,(R (R Z3102 u108 108) u122 122),Z453,Z453⟩,⟨(R u7 Z1116 7),Z3908,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1720,(R u57 Z2503 57)⟩,⟨⟨Z622,Z3327,Z622,Z622⟩,⟨Z1283,Z3982,Z1283,Z1283⟩,Z1863,Z2650⟩,⟨⟨(R u65 Z835 65),Z3572,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1413,Z4056,Z1413,Z1413⟩,(R Z2033 u48 48),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2863,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1000,Z3820,Z1000,Z1000⟩,⟨Z1562,Z4163,Z1562,Z1562⟩,(R u112 (R u106 Z2366 106) 112)⟩,⟨⟨Z496,(R Z3183 u58 58),Z496,Z496⟩,⟨(R u71 Z1152 71),Z3928,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1754,Z2560⟩,⟨⟨(R u70 Z668 70),Z3384,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1320 u122 122),Z4002,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R Z1901 u69 69),Z2666⟩,⟨⟨Z876,Z3608,Z876,Z876⟩,⟨Z1433,Z4074,Z1433,Z1433⟩,(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),Z2767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2800,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z916,Z3684,Z916,Z916⟩,⟨Z1481,(R Z4098 u32 32),Z1481,Z1481⟩,(R Z2221 u108 108)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u57 Z2923 57),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1051 u69 69),Z3863,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u128 Z1620 128),(R u112 Z2413 112)⟩,⟨⟨(R u44 Z543 44),(R Z3263 u125 125),(R u44 Z543 44),(R u44 Z543 44)⟩,⟨Z1212,Z3950,Z1212,Z1212⟩,Z1800,Z2601⟩,⟨⟨(R u71 Z730 71),Z3489,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1370,Z4023,Z1370,Z1370⟩,(R u70 Z1951 70),Z2692⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2820,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z948,Z3739,Z948,Z948⟩,⟨Z1514,Z4127,Z1514,Z1514⟩,Z2287⟩,⟨⟨(R u65 Z405 65),(R u121 Z3037 121),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1089 70),Z3885,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1673 65),(R u128 (R u112 Z2469 112) 128)⟩,⟨⟨Z593,(R u128 (R u112 Z3306 112) 128),Z593,Z593⟩,⟨(R u121 Z1255 121),Z3970,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1838,Z2637⟩,⟨⟨(R u1 Z802 1),Z3545,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨(R Z1400 u32 32),Z4042,(R Z1400 u32 32),(R Z1400 u32 32)⟩,(R u71 Z1993 71),Z2725⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2845,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z977,Z3783,Z977,Z977⟩,⟨Z1534,Z4151,Z1534,Z1534⟩,Z2329⟩,⟨⟨(R u106 Z460 106),(R u57 Z3112 57),(R u106 Z460 106),(R u106 Z460 106)⟩,⟨(R u7 Z1124 7),Z3912,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1725,(R u121 Z2516 121)⟩,⟨⟨(R Z630 u69 69),Z3335,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1294 u58 58),Z3986,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R Z1875 u5 5),Z2654⟩,⟨⟨Z847,Z3579,Z847,Z847⟩,⟨Z1417,Z4060,Z1417,Z1417⟩,Z2043,(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R Z2880 u64 64),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1004,Z3826,Z1004,Z1004⟩,⟨Z1566,Z4167,Z1566,Z1566⟩,(R u112 Z2371 112)⟩,⟨⟨Z504,Z3211,Z504,Z504⟩,⟨Z1158,Z3932,Z1158,Z1158⟩,Z1769,(R Z2566 u58 58)⟩,⟨⟨(R u70 Z679 70),Z3390,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1328,Z4006,Z1328,Z1328⟩,(R u6 Z1914 6),Z2676⟩,⟨⟨Z884,Z3629,Z884,Z884⟩,⟨Z1453,Z4078,Z1453,Z1453⟩,(R (R u106 (R Z2168 u105 105) 106) u122 122),Z2776⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2804,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z925,Z3716,Z925,Z925⟩,⟨Z1490,Z4103,Z1490,Z1490⟩,(R u44 Z2233 44)⟩,⟨⟨Z368,(R u57 Z2927 57),Z368,Z368⟩,⟨(R u6 Z1060 6),Z3873,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u128 Z1629 128),(R u112 Z2418 112)⟩,⟨⟨Z559,(R u128 Z3294 128),Z559,Z559⟩,⟨(R u57 Z1220 57),(R Z3954 u32 32),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u44 Z1808 44),(R Z2619 u59 59)⟩,⟨⟨Z771,Z3501,Z771,Z771⟩,⟨Z1374,Z4028,Z1374,Z1374⟩,(R u7 Z1965 7),Z2696⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2830,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z952,Z3749,Z952,Z952⟩,⟨Z1519,Z4131,Z1519,Z1519⟩,Z2300⟩,⟨⟨Z421,(R u121 Z3041 121),Z421,Z421⟩,⟨(R u70 Z1097 70),Z3900,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1685 65),(R u112 (R Z2483 u108 108) 112)⟩,⟨⟨(R Z602 u5 5),(R u128 (R u112 Z3310 112) 128),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u121 Z1261 121),Z3974,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1848,Z2642⟩,⟨⟨Z814,Z3551,Z814,Z814⟩,⟨Z1405,Z4046,Z1405,Z1405⟩,(R u71 Z2000 71),Z2730⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2850,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z981,Z3789,Z981,Z981⟩,⟨Z1549,Z4155,Z1549,Z1549⟩,(R (R Z2355 u42 42) u48 48)⟩,⟨⟨Z474,(R u57 Z3122 57),Z474,Z474⟩,⟨(R u7 Z1130 7),Z3916,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u106 Z1733 106),(R u121 Z2525 121)⟩,⟨⟨(R u6 Z641 6),Z3353,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1303,(R Z3990 u32 32),Z1303,Z1303⟩,Z1883,Z2658⟩,⟨⟨Z858,Z3593,Z858,Z858⟩,⟨Z1422,(R Z4064 u32 32),Z1422,Z1422⟩,(R u112 Z2054 112),Z2756⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z2884 u64 64),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1028 u5 5),Z3830,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1573,Z2393⟩,⟨⟨Z512,(R (R Z3234 u59 59) u64 64),Z512,Z512⟩,⟨(R Z1184 u32 32),Z3936,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1777,Z2571⟩,⟨⟨(R u7 Z700 7),Z3413,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1346 u59 59),Z4010,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u6 Z1921 6),Z2680⟩,⟨⟨Z894,Z3641,Z894,Z894⟩,⟨Z1459,Z4084,Z1459,Z1459⟩,(R u44 Z2172 44),Z2784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2790,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z900,Z3656,Z900,Z900⟩,⟨Z1468,Z4089,Z1468,Z1468⟩,Z2185⟩,⟨⟨(R u71 Z312 71),(R u128 Z2894 128),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1035,Z3839,Z1035,Z1035⟩,Z1581,Z2399⟩,⟨⟨Z522,(R u128 Z3244 128),Z522,Z522⟩,⟨Z1193,Z3943,Z1193,Z1193⟩,Z1786,Z2586⟩,⟨⟨(R u71 Z714 71),Z3427,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1359,Z4015,Z1359,Z1359⟩,(R u70 Z1938 70),Z2685⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2811,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z933,Z3725,Z933,Z933⟩,⟨(R Z1505 u32 32),Z4109,(R Z1505 u32 32),(R Z1505 u32 32)⟩,(R (R u44 (R Z2249 u42 42) 44) u48 48)⟩,⟨⟨(R u1 Z379 1),(R u121 Z2943 121),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1071 6),Z3878,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1650 1),Z2424⟩,⟨⟨(R Z576 u108 108),(R u128 Z3299 128),(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u57 Z1231 57),Z3961,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1826,Z2626⟩,⟨⟨(R u112 Z781 112),Z3515,(R u112 Z781 112),(R u112 Z781 112)⟩,⟨Z1383,Z4033,Z1383,Z1383⟩,(R u7 Z1974 7),Z2701⟩⟩,⟨⟨⟨Z187,Z2836,Z187,Z187⟩,⟨Z966,Z3767,Z966,Z966⟩,⟨Z1526,Z4137,Z1526,Z1526⟩,Z2311⟩,⟨⟨Z448,(R u128 Z3083 128),Z448,Z448⟩,⟨Z1105,Z3905,Z1105,Z1105⟩,Z1699,(R u57 Z2497 57)⟩,⟨⟨Z616,Z3320,Z616,Z616⟩,⟨Z1274,Z3979,Z1274,Z1274⟩,Z1854,Z2647⟩,⟨⟨(R u65 Z830 65),Z3568,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1410,Z4051,Z1410,Z1410⟩,Z2011,Z2739⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2857,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z995,Z3805,Z995,Z995⟩,⟨(R Z1557 u32 32),Z4160,(R Z1557 u32 32),(R Z1557 u32 32)⟩,(R u106 Z2360 106)⟩,⟨⟨Z490,(R (R Z3179 u58 58) u64 64),Z490,Z490⟩,⟨(R u71 Z1146 71),Z3925,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1748,Z2537⟩,⟨⟨(R u70 Z661 70),Z3378,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1317 u122 122),Z3997,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1892,Z2663⟩,⟨⟨Z872,Z3602,Z872,Z872⟩,⟨Z1427,Z4071,Z1427,Z1427⟩,(R u57 Z2081 57),Z2764⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2794,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z907,Z3670,Z907,Z907⟩,⟨(R Z1478 u125 125),(R Z4095 u32 32),(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R (R Z2218 u105 105) u108 108)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u128 Z2902 128),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1043,Z3860,Z1043,Z1043⟩,Z1585,(R u112 Z2410 112)⟩,⟨⟨Z527,Z3255,Z527,Z527⟩,⟨Z1202,Z3947,Z1202,Z1202⟩,Z1797,(R Z2592 u122 122)⟩,⟨⟨(R u71 Z726 71),Z3483,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1367,(R Z4019 u32 32),Z1367,Z1367⟩,(R u70 Z1947 70),Z2689⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2815,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z942,Z3733,Z942,Z942⟩,⟨Z1511,Z4123,Z1511,Z1511⟩,Z2280⟩,⟨⟨(R u65 Z396 65),(R u121 Z3028 121),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1077 6),Z3882,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1659 1),(R u112 Z2463 112)⟩,⟨⟨Z580,(R u128 Z3303 128),Z580,Z580⟩,⟨(R u121 Z1249 121),Z3967,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1832,Z2632⟩,⟨⟨(R u1 Z795 1),Z3524,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1390,Z4038,Z1390,Z1390⟩,Z1979,Z2722⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2840,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z974,Z3776,Z974,Z974⟩,⟨Z1531,Z4148,Z1531,Z1531⟩,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u106 Z454 106),(R u57 Z3106 57),(R u106 Z454 106),(R u106 Z454 106)⟩,⟨(R u7 Z1118 7),Z3909,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u106 Z1721 106),(R u57 Z2505 57)⟩,⟨⟨Z625,Z3328,Z625,Z625⟩,⟨(R Z1291 u58 58),Z3983,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1866,Z2651⟩,⟨⟨(R u65 Z837 65),Z3574,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1414,Z4057,Z1414,Z1414⟩,Z2038,(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2866,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1001,Z3823,Z1001,Z1001⟩,⟨Z1563,Z4164,Z1563,Z1563⟩,(R u112 (R u106 Z2367 106) 112)⟩,⟨⟨Z499,(R u128 Z3198 128),Z499,Z499⟩,⟨(R u71 Z1153 71),Z3929,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1760,(R Z2562 u58 58)⟩,⟨⟨(R u70 Z670 70),Z3385,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1321 u122 122),Z4003,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R Z1902 u69 69),Z2667⟩,⟨⟨Z878,Z3610,Z878,Z878⟩,⟨Z1440,Z4075,Z1440,Z1440⟩,(R (R u106 (R Z2165 u105 105) 106) u108 108),Z2768⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2801,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z919,Z3689,Z919,Z919⟩,⟨Z1486,(R Z4099 u32 32),Z1486,Z1486⟩,(R Z2222 u105 105)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u57 Z2924 57),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1053 u69 69),Z3864,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u128 Z1623 128),(R u112 Z2414 112)⟩,⟨⟨Z554,(R u128 Z3291 128),Z554,Z554⟩,⟨Z1213,Z3951,Z1213,Z1213⟩,(R u44 Z1801 44),(R Z2615 u59 59)⟩,⟨⟨(R u71 Z732 71),Z3491,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1371,Z4025,Z1371,Z1371⟩,Z1952,Z2693⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2823,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z949,Z3742,Z949,Z949⟩,⟨Z1516,Z4128,Z1516,Z1516⟩,Z2289⟩,⟨⟨(R u65 Z408 65),(R u121 Z3038 121),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1091 70),Z3886,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1676 65),(R u128 (R u112 Z2471 112) 128)⟩,⟨⟨Z596,(R u128 (R u112 Z3307 112) 128),Z596,Z596⟩,⟨(R u121 Z1257 121),Z3971,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1841,Z2638⟩,⟨⟨(R u1 Z804 1),Z3546,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1402,Z4043,Z1402,Z1402⟩,(R u71 Z1994 71),Z2726⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2846,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z978,Z3784,Z978,Z978⟩,⟨Z1545,Z4152,Z1545,Z1545⟩,Z2337⟩,⟨⟨(R u106 Z463 106),(R u57 Z3116 57),(R u106 Z463 106),(R u106 Z463 106)⟩,⟨(R u7 Z1126 7),(R Z3913 u32 32),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u106 Z1727 106),(R u121 Z2519 121)⟩,⟨⟨(R Z631 u69 69),Z3339,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1295 u58 58),Z3987,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1879,Z2655⟩,⟨⟨Z849,Z3581,Z849,Z849⟩,⟨Z1418,Z4061,Z1418,Z1418⟩,(R u112 Z2045 112),Z2753⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z2881 u64 64),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1022,Z3827,Z1022,Z1022⟩,Z1567,(R u106 Z2372 106)⟩,⟨⟨Z506,Z3231,Z506,Z506⟩,⟨Z1163,Z3933,Z1163,Z1163⟩,Z1773,(R Z2567 u58 58)⟩,⟨⟨Z682,Z3403,Z682,Z682⟩,⟨Z1339,Z4007,Z1339,Z1339⟩,(R u6 Z1915 6),Z2677⟩,⟨⟨Z886,Z3632,Z886,Z886⟩,⟨Z1454,Z4080,Z1454,Z1454⟩,(R (R (R u106 Z2169 106) u108 108) u122 122),Z2780⟩⟩⟩,⟨⟨⟨⟨Z35,Z2805,Z35,Z35⟩,⟨Z926,Z3718,Z926,Z926⟩,⟨Z1491,Z4104,Z1491,Z1491⟩,(R u44 Z2243 44)⟩,⟨⟨(R u1 Z370 1),(R u57 Z2928 57),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1063 6),Z3874,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1634,Z2419⟩,⟨⟨Z564,(R u128 Z3295 128),Z564,Z564⟩,⟨(R u57 Z1223 57),Z3955,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u44 Z1810 44),(R Z2620 u59 59)⟩,⟨⟨(R u112 Z772 112),Z3505,(R u112 Z772 112),(R u112 Z772 112)⟩,⟨Z1375,Z4029,Z1375,Z1375⟩,(R u7 Z1967 7),Z2697⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2832,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z956,Z3756,Z956,Z956⟩,⟨Z1520,Z4133,Z1520,Z1520⟩,Z2301⟩,⟨⟨Z424,Z3050,Z424,Z424⟩,⟨(R u70 Z1099 70),Z3901,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1687 u105 105),Z2488⟩,⟨⟨Z609,(R u128 Z3312 128),Z609,Z609⟩,⟨Z1263,Z3975,Z1263,Z1263⟩,(R Z1849 u108 108),Z2643⟩,⟨⟨(R u65 Z821 65),Z3557,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1406,Z4047,Z1406,Z1406⟩,(R u71 Z2002 71),Z2732⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2853,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z984,Z3791,Z984,Z984⟩,⟨Z1550,Z4156,Z1550,Z1550⟩,(R u112 (R u106 Z2356 106) 112)⟩,⟨⟨Z477,(R u57 Z3123 57),Z477,Z477⟩,⟨Z1132,Z3919,Z1132,Z1132⟩,(R u106 Z1736 106),(R u121 Z2528 121)⟩,⟨⟨(R u6 Z642 6),Z3372,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1306,Z3991,Z1306,Z1306⟩,Z1884,Z2659⟩,⟨⟨Z860,Z3595,Z860,Z860⟩,⟨Z1423,Z4065,Z1423,Z1423⟩,Z2060,Z2758⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z2885 u64 64),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1029 u5 5),Z3832,(R Z1029 u5 5),(R Z1029 u5 5)⟩,Z1575,Z2394⟩,⟨⟨Z513,(R (R Z3236 u59 59) u64 64),Z513,Z513⟩,⟨(R Z1187 u32 32),Z3937,(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1778,Z2573⟩,⟨⟨(R u7 Z701 7),Z3415,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R Z1348 u59 59),Z4011,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u6 Z1923 6),Z2681⟩,⟨⟨Z895,Z3642,Z895,Z895⟩,⟨Z1460,Z4085,Z1460,Z1460⟩,(R u44 Z2175 44),Z2785⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2791,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z902,Z3661,Z902,Z902⟩,⟨Z1471,(R Z4090 u32 32),Z1471,Z1471⟩,(R Z2196 u59 59)⟩,⟨⟨(R u71 Z313 71),(R u128 Z2896 128),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1037,Z3854,Z1037,Z1037⟩,Z1582,Z2401⟩,⟨⟨Z524,(R u128 Z3245 128),Z524,Z524⟩,⟨Z1194,Z3944,Z1194,Z1194⟩,Z1789,(R Z2588 u122 122)⟩,⟨⟨(R u71 Z717 71),Z3441,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1360,Z4016,Z1360,Z1360⟩,(R u70 Z1940 70),Z2686⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2812,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z935,Z3727,Z935,Z935⟩,⟨Z1508,Z4110,Z1508,Z1508⟩,Z2276⟩,⟨⟨(R u1 Z383 1),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1073 6),Z3879,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1653 1),Z2425⟩,⟨⟨(R Z577 u108 108),(R u128 (R u112 Z3300 112) 128),(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u57 Z1235 57),Z3962,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1828,Z2627⟩,⟨⟨(R u112 Z784 112),Z3517,(R u112 Z784 112),(R u112 Z784 112)⟩,⟨Z1384,Z4034,Z1384,Z1384⟩,(R u7 Z1976 7),Z2707⟩⟩,⟨⟨⟨Z188,Z2837,Z188,Z188⟩,⟨Z969,Z3771,Z969,Z969⟩,⟨Z1528,Z4138,Z1528,Z1528⟩,Z2317⟩,⟨⟨Z450,Z3087,Z450,Z450⟩,⟨Z1110,Z3906,Z1110,Z1110⟩,Z1705,(R u57 Z2499 57)⟩,⟨⟨Z618,Z3321,Z618,Z618⟩,⟨Z1280,Z3980,Z1280,Z1280⟩,Z1857,Z2648⟩,⟨⟨(R u65 Z832 65),Z3569,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1411,Z4053,Z1411,Z1411⟩,Z2017,Z2742⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2859,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z998,Z3806,Z998,Z998⟩,⟨(R Z1558 u32 32),Z4161,(R Z1558 u32 32),(R Z1558 u32 32)⟩,(R u106 Z2361 106)⟩,⟨⟨Z493,(R (R Z3180 u58 58) u64 64),Z493,Z493⟩,⟨(R u71 Z1148 71),Z3926,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1749,Z2541⟩,⟨⟨(R u70 Z664 70),Z3380,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1318 u122 122),Z3998,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1895,Z2664⟩,⟨⟨Z873,Z3603,Z873,Z873⟩,⟨Z1428,Z4072,Z1428,Z1428⟩,(R u57 Z2083 57),Z2765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2796,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z911,Z3675,Z911,Z911⟩,⟨(R Z1479 u125 125),(R Z4096 u32 32),(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R (R Z2219 u105 105) u108 108)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u128 Z2903 128),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1045,Z3861,Z1045,Z1045⟩,Z1586,(R u112 Z2411 112)⟩,⟨⟨(R u44 Z537 44),Z3256,(R u44 Z537 44),(R u44 Z537 44)⟩,⟨Z1207,Z3948,Z1207,Z1207⟩,Z1798,(R Z2593 u122 122)⟩,⟨⟨(R u71 Z727 71),Z3486,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1368,Z4020,Z1368,Z1368⟩,(R u70 Z1949 70),Z2690⟩⟩,⟨⟨⟨Z88,Z2817,Z88,Z88⟩,⟨Z945,Z3735,Z945,Z945⟩,⟨Z1512,Z4125,Z1512,Z1512⟩,Z2281⟩,⟨⟨(R u65 Z399 65),(R u121 Z3029 121),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1079,Z3883,Z1079,Z1079⟩,Z1661,(R u128 (R u112 Z2464 112) 128)⟩,⟨⟨Z587,(R u128 (R u112 Z3304 112) 128),Z587,Z587⟩,⟨(R u121 Z1251 121),Z3968,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1835,Z2633⟩,⟨⟨(R u1 Z798 1),Z3534,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1391,Z4039,Z1391,Z1391⟩,(R u71 Z1988 71),Z2723⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2843,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z975,Z3778,Z975,Z975⟩,⟨Z1532,Z4149,Z1532,Z1532⟩,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u106 Z457 106),(R u57 Z3110 57),(R u106 Z457 106),(R u106 Z457 106)⟩,⟨(R u7 Z1120 7),Z3910,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1722,(R u57 Z2506 57)⟩,⟨⟨(R Z627 u69 69),Z3331,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1292 u58 58),Z3984,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1869,Z2652⟩,⟨⟨Z840,Z3575,Z840,Z840⟩,⟨Z1415,Z4058,Z1415,Z1415⟩,(R u112 Z2039 112),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2871,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1002,Z3824,Z1002,Z1002⟩,⟨Z1564,Z4165,Z1564,Z1564⟩,(R u112 (R u106 Z2368 106) 112)⟩,⟨⟨Z501,(R u128 Z3199 128),Z501,Z501⟩,⟨(R u71 Z1155 71),Z3930,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1763,(R Z2563 u58 58)⟩,⟨⟨(R u70 Z676 70),Z3386,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1322,Z4004,Z1322,Z1322⟩,Z1905,Z2674⟩,⟨⟨Z880,Z3613,Z880,Z880⟩,⟨Z1450,Z4076,Z1450,Z1450⟩,(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),Z2770⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2802,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z921,Z3690,Z921,Z921⟩,⟨Z1487,(R Z4100 u32 32),Z1487,Z1487⟩,(R u44 Z2231 44)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u57 Z2925 57),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1054 u69 69),Z3866,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u128 Z1626 128),(R u112 Z2415 112)⟩,⟨⟨Z555,(R u128 Z3292 128),Z555,Z555⟩,⟨Z1214,Z3952,Z1214,Z1214⟩,(R u44 Z1804 44),(R Z2616 u59 59)⟩,⟨⟨Z735,Z3495,Z735,Z735⟩,⟨Z1372,Z4026,Z1372,Z1372⟩,Z1958,Z2694⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2824,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z950,Z3743,Z950,Z950⟩,⟨Z1517,Z4129,Z1517,Z1517⟩,Z2297⟩,⟨⟨(R u65 Z411 65),(R u121 Z3039 121),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1093 70),Z3896,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1679 65),(R u128 (R u112 Z2475 112) 128)⟩,⟨⟨Z599,(R u128 Z3308 128),Z599,Z599⟩,⟨(R u121 Z1258 121),Z3972,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R Z1846 u108 108),Z2639⟩,⟨⟨(R u1 Z808 1),Z3547,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1403,Z4044,Z1403,Z1403⟩,(R u71 Z1997 71),Z2727⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2847,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z979,Z3786,Z979,Z979⟩,⟨Z1546,Z4153,Z1546,Z1546⟩,Z2339⟩,⟨⟨(R u106 Z466 106),(R u57 Z3117 57),(R u106 Z466 106),(R u106 Z466 106)⟩,⟨(R u7 Z1127 7),(R Z3914 u32 32),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u106 Z1730 106),(R u121 Z2522 121)⟩,⟨⟨Z633,Z3341,Z633,Z633⟩,⟨Z1298,Z3988,Z1298,Z1298⟩,Z1880,Z2656⟩,⟨⟨Z854,Z3589,Z854,Z854⟩,⟨Z1419,Z4062,Z1419,Z1419⟩,(R u112 Z2048 112),Z2754⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2882,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1025 u5 5),Z3828,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1571,(R u106 Z2374 106)⟩,⟨⟨Z507,(R (R Z3232 u59 59) u64 64),Z507,Z507⟩,⟨Z1170,Z3934,Z1170,Z1170⟩,Z1774,Z2568⟩,⟨⟨Z686,Z3407,Z686,Z686⟩,⟨(R Z1344 u59 59),Z4008,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u6 Z1918 6),Z2678⟩,⟨⟨Z889,Z3633,Z889,Z889⟩,⟨Z1456,Z4081,Z1456,Z1456⟩,Z2170,Z2782⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2806,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z928,Z3719,Z928,Z928⟩,⟨Z1499,Z4106,Z1499,Z1499⟩,(R (R u44 (R Z2244 u42 42) 44) u48 48)⟩,⟨⟨(R u1 Z373 1),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1065 6),Z3875,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1640,Z2420⟩,⟨⟨Z565,(R u128 (R u112 Z3296 112) 128),Z565,Z565⟩,⟨(R u57 Z1225 57),Z3956,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1812,Z2623⟩,⟨⟨(R u112 Z775 112),Z3509,(R u112 Z775 112),(R u112 Z775 112)⟩,⟨Z1377,Z4030,Z1377,Z1377⟩,(R u7 Z1968 7),Z2698⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2833,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z962,Z3757,Z962,Z962⟩,⟨Z1522,Z4134,Z1522,Z1522⟩,Z2302⟩,⟨⟨Z427,Z3052,Z427,Z427⟩,⟨(R u70 Z1100 70),Z3902,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1693,(R u57 Z2490 57)⟩,⟨⟨Z610,Z3317,Z610,Z610⟩,⟨Z1269,Z3976,Z1269,Z1269⟩,(R Z1850 u108 108),Z2644⟩,⟨⟨(R u65 Z824 65),Z3563,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1407,Z4048,Z1407,Z1407⟩,(R u71 Z2003 71),Z2733⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2854,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z986,Z3792,Z986,Z986⟩,⟨Z1552,Z4157,Z1552,Z1552⟩,(R u112 Z2357 112)⟩,⟨⟨Z478,(R u57 Z3124 57),Z478,Z478⟩,⟨(R u71 Z1139 71),Z3920,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1742,(R u121 Z2529 121)⟩,⟨⟨(R u6 Z650 6),Z3373,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1307,Z3992,Z1307,Z1307⟩,Z1886,Z2660⟩,⟨⟨Z863,Z3596,Z863,Z863⟩,⟨Z1424,Z4067,Z1424,Z1424⟩,(R u57 Z2076 57),Z2760⟩⟩,⟨⟨⟨(R u71 Z309 71),(R u128 Z2887 128),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1031,Z3833,Z1031,Z1031⟩,Z1576,Z2395⟩,⟨⟨Z516,(R Z3237 u59 59),Z516,Z516⟩,⟨(R Z1189 u32 32),Z3938,(R Z1189 u32 32),(R Z1189 u32 32)⟩,Z1780,Z2577⟩,⟨⟨(R u7 Z703 7),Z3417,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1354,Z4012,Z1354,Z1354⟩,(R u6 Z1925 6),Z2682⟩,⟨⟨Z896,Z3644,Z896,Z896⟩,⟨Z1462,Z4086,Z1462,Z1462⟩,(R u44 Z2177 44),Z2786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2792,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z903,Z3663,Z903,Z903⟩,⟨(R Z1476 u125 125),(R Z4092 u32 32),(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2214⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u128 Z2899 128),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1039,Z3858,Z1039,Z1039⟩,Z1583,(R Z2404 u48 48)⟩,⟨⟨Z525,(R u128 Z3246 128),Z525,Z525⟩,⟨Z1196,Z3945,Z1196,Z1196⟩,Z1794,(R Z2589 u122 122)⟩,⟨⟨(R u71 Z720 71),Z3443,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1365,Z4017,Z1365,Z1365⟩,(R u70 Z1941 70),Z2687⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2813,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z937,Z3730,Z937,Z937⟩,⟨Z1509,Z4111,Z1509,Z1509⟩,Z2277⟩,⟨⟨(R u1 Z386 1),(R u121 Z3026 121),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1074 6),Z3880,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1655 1),Z2427⟩,⟨⟨(R Z578 u108 108),(R u128 Z3301 128),(R Z578 u108 108),(R Z578 u108 108)⟩,⟨Z1237,Z3965,Z1237,Z1237⟩,Z1829,Z2629⟩,⟨⟨Z786,Z3519,Z786,Z786⟩,⟨Z1385,(R Z4035 u32 32),Z1385,Z1385⟩,(R u7 Z1977 7),Z2713⟩⟩,⟨⟨⟨Z189,Z2838,Z189,Z189⟩,⟨Z972,Z3774,Z972,Z972⟩,⟨Z1529,Z4139,Z1529,Z1529⟩,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u106 Z451 106),(R u128 Z3096 128),(R u106 Z451 106),(R u106 Z451 106)⟩,⟨(R u7 Z1113 7),Z3907,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1715 u42 42),(R u57 Z2502 57)⟩,⟨⟨Z619,Z3325,Z619,Z619⟩,⟨Z1281,Z3981,Z1281,Z1281⟩,Z1860,Z2649⟩,⟨⟨(R u65 Z834 65),Z3570,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1412,Z4054,Z1412,Z1412⟩,Z2023,Z2745⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2860,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z999,Z3816,Z999,Z999⟩,⟨Z1561,Z4162,Z1561,Z1561⟩,(R u106 Z2362 106)⟩,⟨⟨Z495,(R (R Z3181 u58 58) u64 64),Z495,Z495⟩,⟨(R u71 Z1150 71),Z3927,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1752,Z2548⟩,⟨⟨(R u70 Z667 70),Z3382,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1319 u122 122),Z4001,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R Z1900 u69 69),Z2665⟩,⟨⟨Z875,Z3606,Z875,Z875⟩,⟨Z1430,Z4073,Z1430,Z1430⟩,(R u106 Z2161 106),Z2766⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2797,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z913,Z3677,Z913,Z913⟩,⟨(R Z1480 u125 125),(R Z4097 u32 32),(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R (R Z2220 u105 105) u108 108)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2908,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1048,Z3862,Z1048,Z1048⟩,(R u128 Z1617 128),(R u112 Z2412 112)⟩,⟨⟨(R u44 Z542 44),Z3257,(R u44 Z542 44),(R u44 Z542 44)⟩,⟨Z1210,Z3949,Z1210,Z1210⟩,Z1799,Z2594⟩,⟨⟨(R u71 Z729 71),Z3488,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1369,Z4022,Z1369,Z1369⟩,(R u70 Z1950 70),Z2691⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2819,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z947,Z3737,Z947,Z947⟩,⟨Z1513,Z4126,Z1513,Z1513⟩,Z2283⟩,⟨⟨(R u65 Z402 65),(R u121 Z3036 121),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1086 70),Z3884,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1670 65),(R u112 Z2465 112)⟩,⟨⟨Z590,(R u128 Z3305 128),Z590,Z590⟩,⟨(R u121 Z1252 121),Z3969,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1837,Z2636⟩,⟨⟨(R u1 Z800 1),Z3540,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1395,Z4041,Z1395,Z1395⟩,(R u71 Z1991 71),Z2724⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2844,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z976,Z3780,Z976,Z976⟩,⟨Z1533,Z4150,Z1533,Z1533⟩,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z459,(R u57 Z3111 57),Z459,Z459⟩,⟨(R u7 Z1122 7),Z3911,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u106 Z1724 106),Z2511⟩,⟨⟨(R Z628 u69 69),Z3333,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1293 u58 58),Z3985,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R Z1874 u5 5),Z2653⟩,⟨⟨Z845,Z3577,Z845,Z845⟩,⟨Z1416,Z4059,Z1416,Z1416⟩,(R u112 Z2042 112),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2875,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1003,Z3825,Z1003,Z1003⟩,⟨Z1565,Z4166,Z1565,Z1565⟩,(R u112 Z2369 112)⟩,⟨⟨Z503,(R (R Z3209 u122 122) u125 125),Z503,Z503⟩,⟨(R u71 Z1156 71),Z3931,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1768,(R Z2565 u58 58)⟩,⟨⟨(R u70 Z677 70),Z3388,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1327,Z4005,Z1327,Z1327⟩,(R u6 Z1912 6),Z2675⟩,⟨⟨Z882,Z3620,Z882,Z882⟩,⟨Z1451,(R Z4077 u32 32),Z1451,Z1451⟩,(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),Z2771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2803,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z924,Z3696,Z924,Z924⟩,⟨Z1488,(R Z4101 u32 32),Z1488,Z1488⟩,(R u44 Z2232 44)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u57 Z2926 57),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1057,Z3868,Z1057,Z1057⟩,(R u128 Z1628 128),(R u112 Z2416 112)⟩,⟨⟨Z556,(R u128 (R u112 Z3293 112) 128),Z556,Z556⟩,⟨Z1216,(R Z3953 u32 32),Z1216,Z1216⟩,Z1806,(R Z2618 u59 59)⟩,⟨⟨Z768,Z3500,Z768,Z768⟩,⟨Z1373,Z4027,Z1373,Z1373⟩,(R u7 Z1962 7),Z2695⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2829,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z951,Z3746,Z951,Z951⟩,⟨Z1518,Z4130,Z1518,Z1518⟩,Z2299⟩,⟨⟨(R Z417 u105 105),(R u121 Z3040 121),(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u70 Z1095 70),Z3897,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1682 65),(R u128 (R u112 Z2477 112) 128)⟩,⟨⟨(R Z601 u5 5),(R u128 (R u112 Z3309 112) 128),(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u121 Z1260 121),Z3973,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R Z1847 u108 108),Z2641⟩,⟨⟨(R u1 Z811 1),Z3550,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1404,Z4045,Z1404,Z1404⟩,(R u71 Z1999 71),Z2729⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2849,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z980,Z3787,Z980,Z980⟩,⟨Z1547,Z4154,Z1547,Z1547⟩,(R (R Z2351 u42 42) u48 48)⟩,⟨⟨Z468,(R u57 Z3118 57),Z468,Z468⟩,⟨(R u7 Z1129 7),Z3915,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1731,(R u121 Z2523 121)⟩,⟨⟨(R u6 Z638 6),Z3351,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1301,(R Z3989 u32 32),Z1301,Z1301⟩,Z1881,Z2657⟩,⟨⟨Z856,Z3591,Z856,Z856⟩,⟨Z1421,Z4063,Z1421,Z1421⟩,Z2049,Z2755⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z2883 u64 64),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1027 u5 5),Z3829,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1572,Z2382⟩,⟨⟨Z510,(R (R Z3233 u59 59) u64 64),Z510,Z510⟩,⟨Z1176,Z3935,Z1176,Z1176⟩,Z1775,Z2570⟩,⟨⟨(R u7 Z697 7),Z3408,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R Z1345 u59 59),Z4009,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u6 Z1920 6),Z2679⟩,⟨⟨Z892,Z3635,Z892,Z892⟩,⟨Z1457,Z4083,Z1457,Z1457⟩,(R u44 Z2171 44),Z2783⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2807,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z929,Z3721,Z929,Z929⟩,⟨Z1500,Z4107,Z1500,Z1500⟩,(R (R u44 (R Z2245 u42 42) 44) u48 48)⟩,⟨⟨(R u1 Z376 1),(R u121 Z2936 121),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1067 6),Z3876,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1644 1),Z2421⟩,⟨⟨Z574,(R u128 Z3297 128),Z574,Z574⟩,⟨(R u57 Z1226 57),Z3959,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u44 Z1816 44),Z2624⟩,⟨⟨Z777,Z3510,Z777,Z777⟩,⟨Z1378,Z4031,Z1378,Z1378⟩,(R u7 Z1971 7),Z2699⟩⟩,⟨⟨⟨Z161,Z2834,Z161,Z161⟩,⟨Z963,Z3763,Z963,Z963⟩,⟨Z1523,Z4135,Z1523,Z1523⟩,Z2304⟩,⟨⟨Z433,(R u44 Z3072 44),Z433,Z433⟩,⟨(R u70 Z1102 70),Z3903,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1694,(R u57 Z2493 57)⟩,⟨⟨Z612,Z3318,Z612,Z612⟩,⟨Z1270,Z3977,Z1270,Z1270⟩,(R Z1851 u108 108),Z2645⟩,⟨⟨(R u65 Z826 65),Z3564,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1408,Z4049,Z1408,Z1408⟩,(R u71 Z2004 71),Z2736⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2855,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z990,Z3801,Z990,Z990⟩,⟨Z1553,Z4158,Z1553,Z1553⟩,(R u112 Z2358 112)⟩,⟨⟨Z480,Z3158,Z480,Z480⟩,⟨(R u71 Z1142 71),Z3921,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1746,(R u121 Z2531 121)⟩,⟨⟨(R u6 Z651 6),Z3375,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1309,Z3995,Z1309,Z1309⟩,Z1889,Z2661⟩,⟨⟨Z866,Z3598,Z866,Z866⟩,⟨Z1425,Z4068,Z1425,Z1425⟩,(R u57 Z2078 57),Z2761⟩⟩,⟨⟨⟨(R u71 Z310 71),(R u128 Z2890 128),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1032,Z3835,Z1032,Z1032⟩,Z1578,Z2396⟩,⟨⟨Z519,(R u128 Z3242 128),Z519,Z519⟩,⟨Z1190,Z3941,Z1190,Z1190⟩,Z1783,Z2579⟩,⟨⟨(R u7 Z704 7),Z3424,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1355,Z4013,Z1355,Z1355⟩,Z1926,Z2683⟩,⟨⟨Z897,Z3645,Z897,Z897⟩,⟨Z1465,Z4087,Z1465,Z1465⟩,Z2181,Z2787⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474796 ok2474796)
