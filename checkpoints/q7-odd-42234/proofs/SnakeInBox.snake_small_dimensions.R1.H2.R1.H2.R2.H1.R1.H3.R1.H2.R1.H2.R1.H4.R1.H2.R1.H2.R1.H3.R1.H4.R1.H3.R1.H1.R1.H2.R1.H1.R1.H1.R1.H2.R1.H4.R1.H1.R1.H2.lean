import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2223028 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 16712016089) (lf 548883) (lf 548883)) (node (lf 55528088969251) (lf 15033171973) (lf 55528088969251) (lf 55528088969251)) (lf 46734412128323) (lf 52232909938767)) (node (node (lf 1433759) (lf 3211535) (lf 1433759) (lf 1433759)) (node (lf 4094009387) (lf 15033171985) (lf 4094009387) (lf 4094009387)) (lf 129206509461699) (lf 8634112179769926238370)) (node (node (lf 118208171532435) (lf 3359035) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416606357) (lf 16912957498) (lf 12416606357) (lf 12416606357)) (lf 6107603027) (lf 1925227)) (node (node (lf 4093878293) (lf 3457381) (lf 4093878293) (lf 4093878293)) (lf 102816351084699) (lf 16711885013) (lf 62129856897071))) (node (node (node (lf 303109) (lf 1720444884832075838) (lf 303109) (lf 303109)) (node (lf 56628003266595) (lf 139271) (lf 56628003266595) (lf 56628003266595)) (lf 1630279) (lf 122610245099679)) (node (node (lf 3422724115) (lf 3408153) (lf 3422724115) (lf 3422724115)) (node (lf 8707709976289488486564) (lf 10200875032) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 6241755205) (lf 128108474425509)) (node (node (lf 84628054252200188107194376) (lf 3195205) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 11437260579666835947558) (lf 128657222615126) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 102762089264516544363790356) (lf 131407411962059)) (node (node (lf 2214846487) (lf 3178861) (lf 2214846487) (lf 2214846487)) (lf 16980091037) (lf 122610379350219) (lf 140203773485287))) (node (node (node (lf 9740061023700435124228) (lf 16980582625) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 22542605918217) (lf 14630469639) (lf 22542605918217) (lf 22542605918217)) (lf 8486466157489704943750) (lf 12986944728738600517712)) (node (node (lf 10182728842672787832836) (lf 3457315) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16040452267) (lf 14227767336) (lf 16040452267) (lf 16040452267)) (lf 5436465227) (lf 13208364209916567371814)) (node (node (lf 50029859676187) (lf 3342673) (lf 50029859676187) (lf 50029859676187)) (node (lf 1515577) (lf 131956428636256) (lf 1515577) (lf 1515577)) (lf 12617996333166656897094) (lf 62129722662957)) (node (node (lf 14966841503) (lf 3539315) (lf 14966841503) (lf 14966841503)) (lf 105015911309471) (lf 53332555767837) (lf 62129856913457))) (node (node (node (lf 1679493) (lf 3449251) (lf 1679493) (lf 1679493)) (node (lf 102816082665643) (lf 17046683655) (lf 102816082665643) (lf 102816082665643)) (lf 1044953874766020744) (lf 6778806339)) (node (node (lf 30238650343447) (lf 3309867) (lf 30238650343447) (lf 30238650343447)) (node (lf 1466419) (lf 125356540198966) (lf 1466419) (lf 1466419)) (lf 14966972615) (lf 62129454243941)) (node (node (lf 102815008776339) (lf 3440987) (lf 102815008776339) (lf 102815008776339)) (node (lf 33539064422427) (lf 16644915306) (lf 33539064422427) (lf 33539064422427)) (lf 48934106603545) (lf 139104396091565)) (node (node (lf 2885984291) (lf 1089553) (lf 2885984291) (lf 2885984291)) (lf 1441184869865881632) (lf 139103053717709) (lf 16175145137)))) (node (node (node (node (lf 1335429) (lf 8523833451) (lf 1335429) (lf 1335429)) (node (lf 10773348923200854310916) (lf 15435874309) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 11953868503918561476612) (lf 69825364451359)) (node (node (lf 1187857) (lf 3326223) (lf 1187857) (lf 1187857)) (node (lf 4094009381) (lf 15435874321) (lf 4094009381) (lf 4094009381)) (lf 1053955576194228418) (lf 59930430971941)) (node (node (lf 7895918115861830975622) (lf 3195197) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12685090981) (lf 123159530176596) (lf 12685090981) (lf 12685090981)) (lf 5839151171) (lf 59930564976683)) (node (node (lf 10537361557) (lf 3408231) (lf 10537361557) (lf 10537361557)) (lf 846779546229620890) (lf 15101272217) (lf 61030076833839))) (node (node (node (lf 1351813) (lf 14093884496544365527102) (lf 1351813) (lf 1351813)) (node (lf 88859811084653856798556166) (lf 10200743943) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 56630687948871) (lf 140202699579551)) (node (node (lf 82814444134824463330082835) (lf 3195163) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4228259887) (lf 117657945423896) (lf 4228259887) (lf 4228259887)) (lf 14027432139) (lf 130307766132933)) (node (node (lf 101715094462601) (lf 3211591) (lf 101715094462601) (lf 101715094462601)) (node (lf 11437260579116744491030) (lf 139652339056726) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 102762974726248130400518164) (lf 1071986469458690250)) (node (node (lf 4228112411) (lf 3375473) (lf 4228112411) (lf 4228112411)) (lf 4228341807) (lf 122060556427466) (lf 140203773485231))) (node (node (node (lf 630801) (lf 139654621692128) (lf 630801) (lf 630801)) (node (lf 89464347790445215167578120) (lf 15301640199) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 13356277897) (lf 12986944728738332016672)) (node (node (lf 10537312403) (lf 3227941) (lf 10537312403) (lf 10537312403)) (node (lf 8781505959783715651750) (lf 15301640232) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 5302214727) (lf 128108608643271)) (node (node (lf 32437673615379) (lf 3473749) (lf 32437673615379) (lf 32437673615379)) (node (lf 3825541145) (lf 126459138850916) (lf 3825541145) (lf 3825541145)) (lf 12617996333166656798742) (lf 139104396091627)) (node (node (lf 2214846489) (lf 3219847) (lf 2214846489) (lf 2214846489)) (lf 140200551833775) (lf 139103322218715) (lf 62129454063665))) (node (node (node (lf 918828892453732484) (lf 3383707) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129205167038635) (lf 327697) (lf 129205167038635) (lf 129205167038635)) (lf 58829979639883) (lf 6913024035)) (node (node (lf 47830836371475) (lf 3522863) (lf 47830836371475) (lf 47830836371475)) (node (lf 3959840803) (lf 16644489270) (lf 3959840803) (lf 3959840803)) (lf 1712209) (lf 1621357445551800360)) (node (node (lf 837756402579759250) (lf 3342685) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 94902964506261946789871642) (lf 16913399920) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 123709622509781) (lf 9298240007368016167084)) (node (node (lf 87650737709102135901454371) (lf 327685) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 6644342851) (lf 9298154428528259072156) (lf 958547)))) (node (node (node (node (lf 1597575) (lf 8255266875) (lf 1597575) (lf 1597575)) (node (lf 15369347237) (lf 16107044869) (lf 15369347237) (lf 15369347237)) (lf 15369543875) (lf 123710025195727)) (node (node (lf 663569) (lf 3522835) (lf 663569) (lf 663569)) (node (lf 12684992683) (lf 16107044881) (lf 12684992683) (lf 12684992683)) (lf 1679437) (lf 107598678076773038304280644)) (node (node (lf 13745439023113) (lf 3408193) (lf 13745439023113) (lf 13745439023113)) (node (lf 103366442500260) (lf 131955623329876) (lf 103366442500260) (lf 103366442500260)) (lf 1744981) (lf 109412288176133265261609002)) (node (node (lf 12684894365) (lf 3539303) (lf 12684894365) (lf 12684894365)) (lf 4094124061) (lf 1794139) (lf 69826438291503))) (node (node (node (lf 188423) (lf 140203773386943) (lf 188423) (lf 188423)) (node (lf 127005875298467) (lf 12214255623) (lf 127005875298467) (lf 127005875298467)) (lf 14430036163) (lf 9371954918371161129118)) (node (node (lf 10403111059) (lf 3359007) (lf 10403111059) (lf 10403111059)) (node (lf 7449468967) (lf 126454038577176) (lf 7449468967) (lf 7449468967)) (lf 14027432133) (lf 1062977070778040516)) (node (node (lf 6789122479188201341064) (lf 3195211) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 101717107859607) (lf 128657491050586) (lf 101717107859607) (lf 101717107859607)) (lf 121510330671253) (lf 1071985919098699946)) (node (node (lf 10805829783) (lf 3482023) (lf 10805829783) (lf 10805829783)) (lf 4228309023) (lf 122060489179290) (lf 9372026984762366017710))) (node (node (node (lf 630813) (lf 3195139) (lf 630813) (lf 630813)) (node (lf 1400875) (lf 15704342535) (lf 1400875) (lf 1400875)) (lf 15637995657) (lf 15101321425)) (node (node (lf 117108525703317) (lf 3375401) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288703017) (lf 2031656) (lf 3288703017) (lf 3288703017)) (lf 7449862223) (lf 127008828350631)) (node (node (lf 10404224882845128286226) (lf 3408215) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 136901614297241) (lf 16913301604) (lf 136901614297241) (lf 136901614297241)) (lf 122609976533143) (lf 130307900350669)) (node (node (lf 6509830173) (lf 3408255) (lf 6509830173) (lf 6509830173)) (lf 1144019321196298398) (lf 121510733455517) (lf 13577312605488510795824))) (node (node (node (lf 647215) (lf 3326217) (lf 647215) (lf 647215)) (node (lf 129205167022243) (lf 12482723857) (lf 129205167022243) (lf 129205167022243)) (lf 12175328519692063694914) (lf 15772459235)) (node (node (lf 84023517546408279781031942) (lf 3277107) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1532083) (lf 117660227125306) (lf 1532083) (lf 1532083)) (lf 12396716465226540220432) (lf 136905372803303)) (node (node (lf 981886983952621714) (lf 3440993) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 94905178124557991190806554) (lf 17047715966) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 15101272279) (lf 9298240007367613317292)) (node (node (lf 15235063971) (lf 12482723845) (lf 15235063971) (lf 15235063971)) (lf 13356277955) (lf 53332690034767) (lf 1007667)))) (node (node (node (node (lf 873787397950718084) (lf 16980353213) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56627600613411) (lf 2064389) (lf 56627600613411) (lf 56627600613411)) (lf 15369609413) (lf 140202833862871)) (node (node (lf 1712273) (lf 3326229) (lf 1712273) (lf 1712273)) (node (lf 15906250925) (lf 2064401) (lf 15906250925) (lf 15906250925)) (lf 7315497035) (lf 107598678076771388835266596)) (node (node (lf 84626873552489231146975240) (lf 3522881) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 103366442385556) (lf 119861129461846) (lf 103366442385556) (lf 103366442385556)) (lf 48933972254741) (lf 109412288176132714901618730)) (node (node (lf 14832607389) (lf 3441003) (lf 14832607389) (lf 14832607389)) (lf 16980091067) (lf 104576584825608357357961242) (lf 140203907735783))) (node (node (node (lf 1237127) (lf 17114833121) (lf 1237127) (lf 1237127)) (node (lf 1035927981061849222) (lf 14227767303) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 15503909063) (lf 53332690018337)) (node (node (lf 1220629) (lf 3178785) (lf 1220629) (lf 1220629)) (node (lf 12819243183) (lf 16912678936) (lf 12819243183) (lf 12819243183)) (lf 15906480325) (lf 1062977070777794724)) (node (node (lf 7969822190145161576584) (lf 3178833) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 855785096552530070) (lf 139652607492186) (lf 855785096552530070) (lf 855785096552530070)) (lf 120960574849172) (lf 62129722712109)) (node (node (lf 12819095707) (lf 3391859) (lf 12819095707) (lf 12819095707)) (lf 69823216705591) (lf 53332555816989) (lf 9372022478413690945710))) (node (node (node (lf 1417361) (lf 3293443) (lf 1417361) (lf 1417361)) (node (lf 58827831894059) (lf 2031623) (lf 58827831894059) (lf 58827831894059)) (lf 1044953874766020804) (lf 8302034753247350751392)) (node (node (lf 1237015) (lf 3522857) (lf 1237015) (lf 1237015)) (node (lf 91882494582086001678942224) (lf 116560447045686) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 16040730831) (lf 1044962122311188646)) (node (node (lf 120407194837147) (lf 3539287) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638710399027) (lf 16644882534) (lf 34638710399027) (lf 34638710399027)) (lf 999917878962077846) (lf 139104396091621)) (node (node (lf 1008894837821472912) (lf 3539327) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 1441185969646010416) (lf 139103322218709) (lf 16175194345))) (node (node (node (lf 1695889) (lf 3260685) (lf 1695889) (lf 1695889)) (node (lf 1053944579064422562) (lf 14362001425) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 120410282221763) (lf 15504007363)) (node (node (lf 100615985504407) (lf 3473719) (lf 100615985504407) (lf 100615985504407)) (node (lf 12282388643) (lf 126456320278586) (lf 12282388643) (lf 12282388643)) (lf 16174948557) (lf 16175145189)) (node (node (lf 4093878299) (lf 3539297) (lf 4093878299) (lf 4093878299)) (lf 103916399583387) (lf 136903762043033) (lf 62129856929871)) (node (node (lf 12013887651) (lf 14362001413) (lf 12013887651) (lf 12013887651)) (lf 15235342531) (lf 69825498701911) (lf 13651140117477859147826))))) (node (node (node (node (node (lf 548899) (lf 16712016057) (lf 548899) (lf 548899)) (node (lf 55528357404707) (lf 15033475168) (lf 55528357404707) (lf 55528357404707)) (lf 55530505150531) (lf 69825364451415)) (node (node (lf 1695903) (lf 3244303) (lf 1695903) (lf 1695903)) (node (lf 7315234859) (lf 15033573472) (lf 7315234859) (lf 7315234859)) (lf 129207314800843) (lf 1876069)) (node (node (lf 118209782145171) (lf 3391803) (lf 118209782145171) (lf 118209782145171)) (node (lf 12685041829) (lf 139650460008506) (lf 12685041829) (lf 12685041829)) (lf 5704933443) (lf 61030211084387)) (node (node (lf 6241361941) (lf 3506533) (lf 6241361941) (lf 6241361941)) (lf 855787295844221098) (lf 14564368537) (lf 69826572574799))) (node (node (node (lf 565253) (lf 1720444884831944766) (lf 565253) (lf 565253)) (node (lf 56628540137507) (lf 1187847) (lf 56628540137507) (lf 56628540137507)) (lf 47834057990211) (lf 140202699612367)) (node (node (lf 1812127763) (lf 3424537) (lf 1812127763) (lf 1812127763)) (node (lf 1433647) (lf 100065759117336) (lf 1433647) (lf 1433647)) (lf 7315497029) (lf 130307497681093)) (node (node (lf 88520954929301) (lf 3227973) (lf 88520954929301) (lf 88520954929301)) (node (lf 11437260579666835947542) (lf 131955757547606) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 102762974726248130400632852) (lf 131407411962027)) (node (node (lf 4228128799) (lf 3309933) (lf 4228128799) (lf 4228128799)) (lf 1135011022429847708) (lf 122610379350171) (lf 131407411994831))) (node (node (node (lf 684626317392527492) (lf 16980517089) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26940786663433) (lf 14630838362) (lf 26940786663433) (lf 26940786663433)) (lf 14027382981) (lf 106389051217826615441096736)) (node (node (lf 10182981046450943836164) (lf 3522851) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12819226791) (lf 14362001448) (lf 12819226791) (lf 12819226791)) (lf 5436465223) (lf 13208337187768711561254)) (node (node (lf 32437539397651) (lf 3375445) (lf 32437539397651) (lf 32437539397651)) (node (lf 3825655849) (lf 16644833376) (lf 3825655849) (lf 3825655849)) (lf 103366625961301253300994070) (lf 13429720636300764741676)) (node (node (lf 8191210140627843104918) (lf 3252619) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 140200551866551) (lf 12839352759550854397980) (lf 62129856716849))) (node (node (node (lf 1417373) (lf 3482023) (lf 1417373) (lf 1417373)) (node (lf 129204361732267) (lf 17046757502) (lf 129204361732267) (lf 129204361732267)) (lf 1044953874766004360) (lf 6778806307)) (node (node (lf 47830836387863) (lf 3457325) (lf 47830836387863) (lf 47830836387863)) (node (lf 3959873587) (lf 126456051843126) (lf 3959873587) (lf 3959873587)) (lf 16040714439) (lf 57731273498665)) (node (node (lf 120407194820755) (lf 3473755) (lf 120407194820755) (lf 120407194820755)) (node (lf 67624059232299) (lf 16913350762) (lf 67624059232299) (lf 67624059232299)) (lf 53332287348761) (lf 139104127590605)) (node (node (lf 2886000675) (lf 1187973) (lf 2886000675) (lf 2886000675)) (lf 1597507) (lf 139103053717661) (lf 8892402629997261095088)))) (node (node (node (node (lf 1597573) (lf 8523833435) (lf 1597573) (lf 1597573)) (node (lf 11611185315) (lf 15436128358) (lf 11611185315) (lf 11611185315)) (lf 11953940561512599404548) (lf 69825364418639)) (node (node (lf 139273) (lf 3358995) (lf 139273) (lf 139273)) (node (lf 7315365933) (lf 15436226662) (lf 7315365933) (lf 7315365933)) (lf 1053962173398221003) (lf 64328745918501)) (node (node (lf 7896026205551489900678) (lf 3277117) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12685090965) (lf 125358553464916) (lf 12685090965) (lf 12685090965)) (lf 5839151123) (lf 61030076801099)) (node (node (lf 12684861595) (lf 3424615) (lf 12684861595) (lf 12684861595)) (lf 855786745484361882) (lf 136904298930329) (lf 69826438324303))) (node (node (node (lf 1613957) (lf 17114718431) (lf 1613957) (lf 1613957)) (node (lf 88859811120685952352403462) (lf 10201653272) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 12027664488512300269574) (lf 9371954918371161194702)) (node (node (lf 10134659219) (lf 3244315) (lf 10134659219) (lf 10134659219)) (node (lf 7449485359) (lf 119856968712216) (lf 7449485359) (lf 7449485359)) (lf 13758980293) (lf 130307766132901)) (node (node (lf 119309428007063) (lf 3227975) (lf 119309428007063) (lf 119309428007063)) (node (lf 101717107957911) (lf 123159932829786) (lf 101717107957911) (lf 101717107957911)) (lf 121510599237829) (lf 1071986469458690218)) (node (node (lf 4228112407) (lf 3408241) (lf 4228112407) (lf 4228112407)) (lf 4228341791) (lf 122060556427418) (lf 140203773452495))) (node (node (node (lf 368645) (lf 138555110064352) (lf 368645) (lf 368645)) (node (lf 89464347826474012186542088) (lf 15301927012) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 14564335815) (lf 12986944727638820388896)) (node (node (lf 117108525670547) (lf 3309861) (lf 117108525670547) (lf 117108525670547)) (node (lf 1450033) (lf 15435874344) (lf 1450033) (lf 1450033)) (lf 7449731147) (lf 128108608643239)) (node (node (lf 50029859659795) (lf 3490133) (lf 50029859659795) (lf 50029859659795)) (node (lf 1405154423445192728) (lf 128658162139236) (lf 1405154423445192728) (lf 1405154423445192728)) (lf 12617996332616565440534) (lf 132507057873101)) (node (node (lf 53328528793625) (lf 3416479) (lf 53328528793625) (lf 53328528793625)) (lf 140200551833759) (lf 123709890977949) (lf 13577312605488510992464))) (node (node (node (lf 253969) (lf 3178761) (lf 253969) (lf 253969)) (node (lf 102816082649251) (lf 1187880) (lf 102816082649251) (lf 102816082649251)) (lf 58829979607107) (lf 7181459523)) (node (node (lf 47832446984211) (lf 3211569) (lf 47832446984211) (lf 47832446984211)) (node (lf 3959840787) (lf 16912924726) (lf 3959840787) (lf 3959840787)) (lf 62128917192783) (lf 132506789404901)) (node (node (lf 981871590655615122) (lf 3318163) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 94905178124558541550665770) (lf 139654083887216) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 14564384981) (lf 8855504637150434525356)) (node (node (lf 11208532131) (lf 1089576) (lf 11208532131) (lf 11208532131)) (lf 5033746499) (lf 9298167940976408625308) (lf 958515)))) (node (node (node (node (lf 1335443) (lf 8255135803) (lf 1335443) (lf 1335443)) (node (lf 1026915284114751620) (lf 16107217008) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 125907840311491) (lf 140202833862875)) (node (node (lf 1187977) (lf 3178773) (lf 1187977) (lf 1187977)) (node (lf 15906218155) (lf 16107315312) (lf 15906218155) (lf 15906218155)) (lf 5436448843) (lf 107598678076773038304280612)) (node (node (lf 31337759301653) (lf 3440961) (lf 31337759301653) (lf 31337759301653)) (node (lf 103366442500244) (lf 16644735060) (lf 103366442500244) (lf 103366442500244)) (lf 51132995625029) (lf 109411845445267746617638954)) (node (node (lf 14832378013) (lf 3211625) (lf 14832378013) (lf 14832378013)) (lf 1423171021246398492) (lf 51133398212635) (lf 132507192090855))) (node (node (node (lf 319495) (lf 140203706269886) (lf 319495) (lf 319495)) (node (lf 127005875364007) (lf 12214919222) (lf 127005875364007) (lf 127005875364007)) (lf 15503777987) (lf 9371954918370892693662)) (node (node (lf 12013723795) (lf 3440927) (lf 12013723795) (lf 12013723795)) (node (lf 7449600047) (lf 128653061865496) (lf 7449600047) (lf 7449600047)) (lf 14832771277) (lf 1062977070778040484)) (node (node (lf 7969714099905612644488) (lf 3244363) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105015642841239) (lf 131956025983066) (lf 105015642841239) (lf 105015642841239)) (lf 120960776315076) (lf 1941613)) (node (node (lf 12819112095) (lf 3506545) (lf 12819112095) (lf 12819112095)) (lf 8523341879) (lf 1810525) (lf 8855513644349823500462))) (node (node (node (lf 630829) (lf 3219847) (lf 630829) (lf 630829)) (node (lf 32438747504683) (lf 15704580202) (lf 32438747504683) (lf 32438747504683)) (lf 15638077637) (lf 15101321377)) (node (node (lf 14295441557) (lf 3408169) (lf 14295441557) (lf 14295441557)) (node (lf 62125695672361) (lf 2064424) (lf 62125695672361) (lf 62125695672361)) (lf 14027448523) (lf 131407143297191)) (node (node (lf 10404368998033204142098) (lf 3424599) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 16711622809) (lf 139653278580836) (lf 16711622809) (lf 16711622809)) (lf 122060287959238) (lf 130307900350637)) (node (node (lf 6509830169) (lf 3441023) (lf 6509830169) (lf 6509830169)) (lf 1144019321196232862) (lf 139103053766861) (lf 13577312605488242360368))) (node (node (node (lf 9961593105864873607174) (lf 3178765) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 837765199746654370) (lf 12483436602) (lf 837765199746654370) (lf 837765199746654370)) (lf 113813212455107) (lf 15369789635)) (node (node (lf 87421443301523) (lf 3359031) (lf 87421443301523) (lf 87421443301523)) (node (lf 1466531) (lf 119859250413626) (lf 1466531) (lf 1466531)) (lf 15101206735) (lf 16175145191)) (node (node (lf 1286173) (lf 3473761) (lf 1286173) (lf 1286173)) (lf 105016045559979) (lf 136904298930391) (lf 1957999)) (node (node (lf 11476983971) (lf 12483338298) (lf 11476983971) (lf 11476983971)) (lf 13624713411) (lf 69825498701915) (lf 811091)))) (node (node (node (node (lf 1089541) (lf 139104060407996) (lf 1089541) (lf 1089541)) (node (lf 30239724216359) (lf 2064517) (lf 30239724216359) (lf 30239724216359)) (lf 15369674949) (lf 123710025162911)) (node (node (lf 1204243) (lf 3211543) (lf 1204243) (lf 1204243)) (node (lf 12684992677) (lf 2064529) (lf 12684992677) (lf 12684992677)) (lf 5436448837) (lf 107598678076773038304034852)) (node (node (lf 84628054252200188107210772) (lf 3547567) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1499191) (lf 123159664394326) (lf 1499191) (lf 1499191)) (lf 51132995510293) (lf 131407546245323)) (node (node (lf 8117414157133615939732) (lf 3457387) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100906021037) (lf 104576584825608357357895706) (lf 132507192058063))) (node (node (node (lf 1368199) (lf 17114800369) (lf 1368199) (lf 1368199)) (node (lf 1035927981531652230) (lf 14228185172) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 127007486173379) (lf 53332689952801)) (node (node (lf 46730922074131) (lf 3211553) (lf 46730922074131) (lf 46730922074131)) (node (lf 16040468655) (lf 139648178307096) (lf 16040468655) (lf 16040468655)) (lf 15906611405) (lf 1892455)) (node (node (lf 7969822190145161560200) (lf 3211601) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 828762948696850582) (lf 125359358771296) (lf 828762948696850582) (lf 828762948696850582)) (lf 990910679573102740) (lf 59930565189709)) (node (node (lf 14966579355) (lf 3424627) (lf 14966579355) (lf 14966579355)) (lf 69823216672815) (lf 51133398294605) (lf 1974385))) (node (node (node (lf 1679505) (lf 3326211) (lf 1679505) (lf 1679505)) (node (lf 58827831861283) (lf 2031751) (lf 58827831861283) (lf 58827831861283)) (lf 972891882010476680) (lf 1859683)) (node (node (lf 17044108140563) (lf 3162411) (lf 17044108140563) (lf 17044108140563)) (node (lf 97318457409680) (lf 117659958689846) (lf 97318457409680) (lf 97318457409680)) (lf 13893198023) (lf 1071984270166769830)) (node (node (lf 102814874558611) (lf 3227993) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638710399019) (lf 16913317990) (lf 34638710399019) (lf 34638710399019)) (lf 122060220711062) (lf 132507057823949)) (node (node (lf 1008894837687255184) (lf 1105925) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 1441185969646010400) (lf 123709890928797) (lf 16175194321))) (node (node (node (lf 1302663) (lf 3293453) (lf 1302663) (lf 1302663)) (node (lf 1417261) (lf 14362484822) (lf 1417261) (lf 1417261)) (lf 129206375243971) (lf 15504007331)) (node (node (lf 118208171548823) (lf 3506487) (lf 118208171548823) (lf 118208171548823)) (node (lf 12282388627) (lf 128655343566906) (lf 12282388627) (lf 12282388627)) (lf 16175079633) (lf 16712016101)) (node (node (lf 2214830101) (lf 3375461) (lf 2214830101) (lf 2214830101)) (lf 105015911276715) (lf 15101272277) (lf 62129856929839)) (node (node (lf 15235113123) (lf 14362386518) (lf 15235113123) (lf 15235113123)) (lf 15235375299) (lf 53332690001951) (lf 1859763))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16711884985) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528357437477) (lf 15301640197) (lf 55528357437477) (lf 55528357437477)) (lf 55531042021443) (lf 52232909938719)) (node (node (lf 1695919) (lf 3260687) (lf 1695919) (lf 1695919)) (node (lf 3288703013) (lf 15301640209) (lf 3288703013) (lf 3288703013)) (lf 129207314768067) (lf 64328745951333)) (node (node (lf 118209782210711) (lf 3440955) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685041813) (lf 117661971955796) (lf 12685041813) (lf 12685041813)) (lf 5704933395) (lf 61030211084363)) (node (node (lf 6241624093) (lf 3539301) (lf 6241624093) (lf 6241624093)) (lf 855787295844221082) (lf 136903762026649) (lf 69826572574767))) (node (node (node (lf 1122437) (lf 14093884496544365527102) (lf 1122437) (lf 1122437)) (node (lf 56628540203047) (lf 1105937) (lf 56628540203047) (lf 56628540203047)) (lf 56630151012419) (lf 140202699612319)) (node (node (lf 3422740499) (lf 3490073) (lf 3422740499) (lf 3422740499)) (node (lf 3288719403) (lf 102264782405656) (lf 3288719403) (lf 3288719403)) (lf 7315628109) (lf 130307497681061)) (node (node (lf 84122774184073) (lf 3342661) (lf 84122774184073) (lf 84122774184073)) (node (lf 11437233557518980268054) (lf 16644751446) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 102762974708232082422267924) (lf 131407411765419)) (node (node (lf 6375612447) (lf 3342701) (lf 6375612447) (lf 6375612447)) (lf 1564735) (lf 121510733373595) (lf 131407411994799))) (node (node (node (lf 237585) (lf 16712081633) (lf 237585) (lf 237585)) (node (lf 89462576903014139050622984) (lf 15033171975) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 14564253893) (lf 12986944728738600517664)) (node (node (lf 10268876947) (lf 3178789) (lf 10268876947) (lf 10268876947)) (node (lf 16040452263) (lf 14630469672) (lf 16040452263) (lf 16040452263)) (lf 6376005711) (lf 13208364209916567142438)) (node (node (lf 50029725442067) (lf 3391829) (lf 50029725442067) (lf 50029725442067)) (node (lf 3825655833) (lf 16913268832) (lf 3825655833) (lf 3825655833)) (lf 12617996333166656897046) (lf 13429734148748914294828)) (node (node (lf 1318945) (lf 3449251) (lf 1318945) (lf 1318945)) (lf 140200551866543) (lf 123709890978005) (lf 62129722695761))) (node (node (node (lf 1679517) (lf 3514795) (lf 1679517) (lf 1679517)) (node (lf 102815948431523) (lf 10200743953) (lf 102815948431523) (lf 102815948431523)) (lf 1663051) (lf 7181492323)) (node (node (lf 47832447000599) (lf 3440943) (lf 47832447000599) (lf 47832447000599)) (node (lf 3691405347) (lf 128655075131446) (lf 3691405347) (lf 3691405347)) (lf 16040845519) (lf 62129454243881)) (node (node (lf 120409073901723) (lf 3490139) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638576115755) (lf 139653681234026) (lf 34638576115755) (lf 34638576115755)) (lf 53332287332377) (lf 139104127590573)) (node (node (lf 3422871587) (lf 10200743941) (lf 3422871587) (lf 3422871587)) (lf 4765294659) (lf 8265136760400524181660) (lf 1007733)))) (node (node (node (node (lf 1204359) (lf 8523833403) (lf 1204359) (lf 1204359)) (node (lf 125905692565667) (lf 15704342533) (lf 125905692565667) (lf 125905692565667)) (lf 13758931139) (lf 69825364418591)) (node (node (lf 270353) (lf 3391763) (lf 270353) (lf 270353)) (node (lf 90673421238059478307651620) (lf 15704342545) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1053962173263995074) (lf 59930162274341)) (node (node (lf 1253401) (lf 3350935) (lf 1253401) (lf 1253401)) (node (lf 12416491669) (lf 126458065109076) (lf 12416491669) (lf 12416491669)) (lf 6107586627) (lf 58830516477995)) (node (node (lf 14832345243) (lf 3457383) (lf 14832345243) (lf 14832345243)) (lf 1548349) (lf 16711884953) (lf 69826438324271))) (node (node (node (lf 1105927) (lf 17114718399) (lf 1105927) (lf 1105927)) (node (lf 100617059360931) (lf 327687) (lf 100617059360931) (lf 100617059360931)) (lf 12027736546106338197510) (lf 8265145767599913156766)) (node (node (lf 10403094675) (lf 3277083) (lf 10403094675) (lf 10403094675)) (node (lf 3154468903) (lf 123155503644696) (lf 3154468903) (lf 3154468903)) (lf 14832738507) (lf 128108474179749)) (node (node (lf 101715094446217) (lf 3342663) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015777091751) (lf 125358956118106) (lf 105015777091751) (lf 105015777091751)) (lf 121510599237781) (lf 1071986469458493610)) (node (node (lf 86441664369572614550798358) (lf 3441009) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 8523341883) (lf 999920078253801626) (lf 140203773452463))) (node (node (node (lf 630789) (lf 3162371) (lf 630789) (lf 630789)) (node (lf 89464347826477860678582280) (lf 15435874311) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 15638077639) (lf 15101321437)) (node (node (lf 14295408787) (lf 3227943) (lf 14295408787) (lf 14295408787)) (node (lf 3288719401) (lf 15704342568) (lf 3288719401) (lf 3288719401)) (lf 6375989319) (lf 131407143526599)) (node (node (lf 50031738740763) (lf 3539285) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416639129) (lf 131956697071716) (lf 12416639129) (lf 12416639129)) (lf 122610110881991) (lf 132507057873069)) (node (node (lf 6509830175) (lf 3359103) (lf 6509830175) (lf 6509830175)) (lf 860289795624386718) (lf 121510733455565) (lf 13577312605488510992432))) (node (node (node (lf 385041) (lf 3211529) (lf 385041) (lf 385041)) (node (lf 129204361715875) (lf 12214255633) (lf 129204361715875) (lf 129204361715875)) (lf 12175256455500821782594) (lf 7181459491)) (node (node (lf 47832447049751) (lf 3244337) (lf 47832447049751) (lf 47832447049751)) (node (lf 11289668611578869858322) (lf 139650191573046) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 62128917192781) (lf 136904835916005)) (node (node (lf 981886983952629915) (lf 3375457) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 94905178124558541550665754) (lf 2064632) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 136903762043093) (lf 9298240007368015970476)) (node (node (lf 11476967587) (lf 12214255621) (lf 11476967587) (lf 11476967587)) (lf 6644359235) (lf 1826911) (lf 1007715)))) (node (node (node (node (lf 1597587) (lf 16980484317) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 2031621) (lf 1368103) (lf 1368103)) (lf 125908377182403) (lf 123710025195679)) (node (node (lf 1319057) (lf 3227925) (lf 1319057) (lf 1319057)) (node (lf 11879686309) (lf 2031633) (lf 11879686309) (lf 11879686309)) (lf 5167996997) (lf 107598382910851810972958756)) (node (node (lf 48930482233367) (lf 3473729) (lf 48930482233367) (lf 48930482233367)) (node (lf 101167016476820) (lf 16913170516) (lf 101167016476820) (lf 101167016476820)) (lf 51132995624981) (lf 109412288176133265261412394)) (node (node (lf 12684861589) (lf 3359083) (lf 12684861589) (lf 12684861589)) (lf 12685107373) (lf 50033349713947) (lf 132507192090831))) (node (node (node (lf 581639) (lf 17114833145) (lf 581639) (lf 581639)) (node (lf 819750800901554310) (lf 12482723847) (lf 819750800901554310) (lf 819750800901554310)) (lf 14430101703) (lf 1843297)) (node (node (lf 12013756563) (lf 3490079) (lf 12013756563) (lf 12013756563)) (node (lf 91277957943850287122169894) (lf 131951596797976) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 15906513101) (lf 1044961022799544484)) (node (node (lf 7969822190145161576596) (lf 3342667) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105015642742935) (lf 16644784218) (lf 105015642742935) (lf 105015642742935)) (lf 120960776315028) (lf 62129722712165)) (node (node (lf 14966595743) (lf 3539313) (lf 14966595743) (lf 14966595743)) (lf 8523341871) (lf 53332555817045) (lf 9372026984762365821102))) (node (node (node (lf 9887797121271134814212) (lf 3227907) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 58827026571307) (lf 16107044871) (lf 58827026571307) (lf 58827026571307)) (lf 15638143173) (lf 15101305049)) (node (node (lf 14295474325) (lf 3424553) (lf 14295474325) (lf 14295474325)) (node (lf 7583703085) (lf 17046683688) (lf 7583703085) (lf 7583703085)) (lf 14027448519) (lf 1071984270166999238)) (node (node (lf 87421711769747) (lf 3473751) (lf 87421711769747) (lf 87421711769747)) (node (lf 136351858475160) (lf 128658296356966) (lf 136351858475160) (lf 136351858475160)) (lf 122060287959190) (lf 139104127639757)) (node (node (lf 87046200935750735069642768) (lf 3473791) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1144019320927797406) (lf 139103053766813) (lf 13577312604388730732592))) (node (node (node (lf 1302673) (lf 3195149) (lf 1302673) (lf 1302673)) (node (lf 1053937981860438178) (lf 14227767313) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 120410416455883) (lf 15369789603)) (node (node (lf 100615582834835) (lf 3408183) (lf 100615582834835) (lf 100615582834835)) (node (lf 1466515) (lf 123157785346106) (lf 1466515) (lf 1466515)) (lf 16174948559) (lf 16712016103)) (node (node (lf 2214830107) (lf 3490145) (lf 2214830107) (lf 2214830107)) (lf 105016045559963) (lf 16711885015) (lf 62129856929895)) (node (node (lf 12013854883) (lf 14227767301) (lf 12013854883) (lf 12013854883)) (lf 15235326147) (lf 53332690034719) (lf 811059)))) (node (node (node (node (lf 73733) (lf 2089087) (lf 73733) (lf 73733)) (node (lf 56628003282983) (lf 17046683653) (lf 56628003282983) (lf 56628003282983)) (lf 125908377247941) (lf 122610245099727)) (node (node (lf 1543675923) (lf 3277079) (lf 1543675923) (lf 1543675923)) (node (lf 15906218149) (lf 17046683665) (lf 15906218149) (lf 15906218149)) (lf 6241787981) (lf 130307766132963)) (node (node (lf 84628054252196339615170568) (lf 3391811) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 31339772796967) (lf 125358687682646) (lf 31339772796967) (lf 31339772796967)) (lf 64327672045589) (lf 130307900334251)) (node (node (lf 1302559) (lf 3506539) (lf 1302559) (lf 1302559)) (lf 139100906021021) (lf 104576584816600607743361050) (lf 132507192058031))) (node (node (node (lf 1630343) (lf 17114800353) (lf 1630343) (lf 1630343)) (node (lf 26940786663461) (lf 14362001415) (lf 26940786663461) (lf 26940786663461)) (lf 127008023044291) (lf 53332555800657)) (node (node (lf 46731190509587) (lf 3277089) (lf 46731190509587) (lf 46731190509587)) (node (lf 11745452199) (lf 12214255656) (lf 11745452199) (lf 11745452199)) (lf 8707854109071898132676) (lf 61029808136231)) (node (node (lf 1269787) (lf 3244369) (lf 1269787) (lf 1269787)) (node (lf 855785096552431766) (lf 126458870415456) (lf 855785096552431766) (lf 855785096552431766)) (lf 1761367) (lf 59930565189677)) (node (node (lf 12819095703) (lf 3473779) (lf 12819095703) (lf 12819095703)) (lf 69823216672799) (lf 51133398294557) (lf 62129856946257))) (node (node (node (lf 1286277) (lf 3350935) (lf 1286277) (lf 1286277)) (node (lf 10994520702001000833058) (lf 2064391) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1044949476048404616) (lf 6913040483)) (node (node (lf 30238247673875) (lf 3195179) (lf 30238247673875) (lf 30238247673875)) (node (lf 131953275027600) (lf 119858981978166) (lf 131953275027600) (lf 131953275027600)) (lf 14966972619) (lf 1071983720075411622)) (node (node (lf 120407060603027) (lf 3359067) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638710399003) (lf 139653412798566) (lf 34638710399003) (lf 34638710399003)) (lf 1777753) (lf 132507057823917)) (node (node (lf 1335331) (lf 1089543) (lf 1335331) (lf 1335331)) (lf 1441185969645944864) (lf 139103322218701) (lf 16175177961))) (node (node (node (lf 1433735) (lf 3326221) (lf 1433735) (lf 1433735)) (node (lf 3288703019) (lf 14630469649) (lf 3288703019) (lf 3288703019)) (lf 129207314784459) (lf 15772442819)) (node (node (lf 118209782161559) (lf 3522871) (lf 118209782161559) (lf 118209782161559)) (node (lf 12550824099) (lf 131953878499386) (lf 12550824099) (lf 12550824099)) (lf 8855446076609906966672) (lf 16712081641)) (node (node (lf 4093911069) (lf 3391845) (lf 4093911069) (lf 4093911069)) (lf 105015911276699) (lf 136904298930389) (lf 69826572574823)) (node (node (lf 8338730055520019054755) (lf 14630469637) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1017924579749298371) (lf 69825498701903) (lf 1851570))))) (node (node (node (node (node (lf 1204357) (lf 136904768684216) (lf 1204357) (lf 1204357)) (node (lf 10773096719422698307588) (lf 15301910628) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 55531042086981) (lf 69825364451407)) (node (node (lf 927837191354318982) (lf 3293455) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315267629) (lf 15302008932) (lf 7315267629) (lf 7315267629)) (lf 981897982156300482) (lf 59930430971973)) (node (node (lf 6715326495144419672198) (lf 3522875) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12013838485) (lf 119860995244116) (lf 12013838485) (lf 12013838485)) (lf 6107619411) (lf 61030211084331)) (node (node (lf 85837127663781805736280084) (lf 3359079) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 855787295844155546) (lf 16711950553) (lf 69826438324327))) (node (node (node (lf 1220741) (lf 1720444884026638398) (lf 1220741) (lf 1220741)) (node (lf 88858040197222780681601030) (lf 1187975) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 56630687883331) (lf 140202699579599)) (node (node (lf 3422773267) (lf 3522841) (lf 3422773267) (lf 3422773267)) (node (lf 3288719399) (lf 116558433779736) (lf 3288719399) (lf 3288719399)) (lf 100344827939109294114947140) (lf 125909316706469)) (node (node (lf 119307280507029) (lf 3162439) (lf 119307280507029) (lf 119307280507029)) (node (lf 11437260579666835849238) (lf 16913186902) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 102762974726246480931749908) (lf 129207851638955)) (node (node (lf 2080595991) (lf 3285391) (lf 2080595991) (lf 2080595991)) (lf 4228341815) (lf 122610245001371) (lf 140203773485263))) (node (node (node (lf 368657) (lf 139654890127584) (lf 368657) (lf 368657)) (node (lf 89464347826477860678582308) (lf 15033491552) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 15637995717) (lf 12986944728738600452128)) (node (node (lf 117108257235091) (lf 3195173) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040583343) (lf 15033172008) (lf 16040583343) (lf 16040583343)) (lf 7449747535) (lf 13208364209366475784230)) (node (node (lf 50031738724379) (lf 3424597) (lf 50031738724379) (lf 50031738724379)) (node (lf 31339772715033) (lf 139653010145376) (lf 31339772715033) (lf 31339772715033)) (lf 12617969311018801217558) (lf 132507057873125)) (node (node (lf 2214846493) (lf 3187075) (lf 2214846493) (lf 2214846493)) (lf 140200551866527) (lf 123709890977997) (lf 62129722695729))) (node (node (node (lf 1679533) (lf 3547567) (lf 1679533) (lf 1679533)) (node (lf 129204227498147) (lf 10201735192) (lf 129204227498147) (lf 129204227498147)) (lf 58829979623499) (lf 6913024067)) (node (node (lf 30238650327059) (lf 3457327) (lf 30238650327059) (lf 30238650327059)) (node (lf 3691405331) (lf 131953610063926) (lf 3691405331) (lf 3691405331)) (lf 8781650092566125297862) (lf 62129454227497)) (node (node (lf 120409073868947) (lf 3539291) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638576115739) (lf 16644964464) (lf 34638576115739) (lf 34638576115739)) (lf 1549287205854937112) (lf 9298240007368016167116)) (node (node (lf 3422904355) (lf 10201636888) (lf 3422904355) (lf 3422904355)) (lf 5033730115) (lf 9298167940976811278492) (lf 958563)))) (node (node (node (node (lf 1335431) (lf 8255266907) (lf 1335431) (lf 1335431)) (node (lf 15369281699) (lf 15704563818) (lf 15369281699) (lf 15369281699)) (lf 14295802051) (lf 123710025195735)) (node (node (lf 401425) (lf 3424531) (lf 401425) (lf 401425)) (node (lf 11611234469) (lf 15704662122) (lf 11611234469) (lf 11611234469)) (lf 1053962173398212802) (lf 64328208785445)) (node (node (lf 18143619768341) (lf 3375425) (lf 18143619768341) (lf 18143619768341)) (node (lf 12684927125) (lf 128657088397396) (lf 12684927125) (lf 12684927125)) (lf 6107586579) (lf 109412288176133265261609034)) (node (node (lf 10805813397) (lf 3506535) (lf 10805813397) (lf 10805813397)) (lf 4094124077) (lf 9150593986187843240088) (lf 69826438291535))) (node (node (node (lf 73735) (lf 17114587327) (lf 73735) (lf 73735)) (node (lf 127005338427555) (lf 1105960) (lf 127005338427555) (lf 127005338427555)) (lf 13893165251) (lf 9371954918371161194654)) (node (node (lf 12013707411) (lf 3440925) (lf 12013707411) (lf 12013707411)) (node (lf 4228243495) (lf 125354526933016) (lf 4228243495) (lf 4228243495)) (lf 15906480331) (lf 130307497435301)) (node (node (lf 119309428007061) (lf 3162443) (lf 119309428007061) (lf 119309428007061)) (node (lf 105015777091735) (lf 126458467762266) (lf 105015777091735) (lf 105015777091735)) (lf 119311307415701) (lf 1062978719843958954)) (node (node (lf 10805829787) (lf 3457393) (lf 10805829787) (lf 10805829787)) (lf 4228309039) (lf 120960977551514) (lf 9372026984762366017742))) (node (node (node (lf 368669) (lf 3187075) (lf 368669) (lf 368669)) (node (lf 89464347826477860678565896) (lf 15436144742) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 15638143175) (lf 15101321433)) (node (node (lf 10537345173) (lf 3309863) (lf 10537345173) (lf 10537345173)) (node (lf 7583703087) (lf 16107044904) (lf 7583703087) (lf 7583703087)) (lf 7449731143) (lf 131407143526567)) (node (node (lf 50031738707987) (lf 3359063) (lf 50031738707987) (lf 50031738707987)) (node (lf 16711622839) (lf 16644866148) (lf 16711622839) (lf 16711622839)) (lf 122610110881943) (lf 139104127639781)) (node (node (lf 53328528777241) (lf 3383707) (lf 53328528777241) (lf 53328528777241)) (lf 1144019321196298414) (lf 139103053766869) (lf 111225344864161882050265136))) (node (node (node (lf 647185) (lf 3227913) (lf 647185) (lf 647185)) (node (lf 129205167055019) (lf 12215001142) (lf 129205167055019) (lf 129205167055019)) (lf 12175328513094859710530) (lf 15504023779)) (node (node (lf 84022336846697872777953286) (lf 3227955) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1499315) (lf 116560715481146) (lf 1499315) (lf 1499315)) (lf 12396644407632502292496) (lf 15638257893)) (node (node (lf 981886983818403986) (lf 3408225) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 94905178124558541550600218) (lf 17047683198) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 119311441764505) (lf 9298226494919463764140)) (node (node (lf 12013838499) (lf 12214902838) (lf 12013838499) (lf 12013838499)) (lf 97322144410151951708749891) (lf 53332690034775) (lf 1007699)))) (node (node (node (node (lf 1597603) (lf 16980484285) (lf 1597603) (lf 1597603)) (node (lf 30239321546787) (lf 2031749) (lf 30239321546787) (lf 30239321546787)) (lf 14295867589) (lf 123710025162959)) (node (node (lf 1450129) (lf 3277077) (lf 1450129) (lf 1450129)) (node (lf 12685025453) (lf 2031761) (lf 12685025453) (lf 12685025453)) (lf 6241755211) (lf 107598678058756990325784612)) (node (node (lf 48932092846103) (lf 3506497) (lf 48932092846103) (lf 48932092846103)) (node (lf 103366039732372) (lf 139652204838996) (lf 103366039732372) (lf 103366039732372)) (lf 51133264076869) (lf 109412288167125515646877738)) (node (node (lf 14832345237) (lf 3391851) (lf 14832345237) (lf 14832345237)) (lf 12685107357) (lf 104576584825608357357961290) (lf 132507192090799))) (node (node (node (lf 1122439) (lf 17114833137) (lf 1122439) (lf 1122439)) (node (lf 1035923583015338118) (lf 12483354682) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 15503843527) (lf 53332690051153)) (node (node (lf 801725406134829203) (lf 3522847) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 11879702695) (lf 16644243480) (lf 11879702695) (lf 11879702695)) (lf 14832738501) (lf 1062975421309026468)) (node (node (lf 7969822186296669536392) (lf 3391821) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 855785096552530086) (lf 16913219674) (lf 855785096552530086) (lf 855785096552530086)) (lf 118761551593620) (lf 62129722712141)) (node (node (lf 10671579287) (lf 3359091) (lf 10671579287) (lf 10671579287)) (lf 8523341855) (lf 53332555817037) (lf 9372026984762097385646))) (node (node (node (lf 1286289) (lf 3260675) (lf 1286289) (lf 1286289)) (node (lf 58827831877675) (lf 16107233392) (lf 58827831877675) (lf 58827831877675)) (lf 15637979273) (lf 15101305041)) (node (node (lf 7822122132367603810436) (lf 3457321) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7583703081) (lf 102266795671606) (lf 7583703081) (lf 7583703081)) (lf 14966989007) (lf 1071984270166999206)) (node (node (lf 102815008792731) (lf 3490135) (lf 102815008792731) (lf 102815008792731)) (node (lf 1531963) (lf 131956831289446) (lf 1531963) (lf 1531963)) (lf 118761685827734) (lf 139104127639725)) (node (node (lf 1008894837821505680) (lf 3506559) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 11806195463340117327904) (lf 123709890928845) (lf 16175194349))) (node (node (node (lf 1433745) (lf 3244301) (lf 1433745) (lf 1433745)) (node (lf 1053944578930204834) (lf 14228267092) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 129206509478091) (lf 15772475619)) (node (node (lf 118207768879251) (lf 3424567) (lf 118207768879251) (lf 118207768879251)) (node (lf 12550856883) (lf 125356808634426) (lf 12550856883) (lf 12550856883)) (lf 15101206733) (lf 136905372803301)) (node (node (lf 1946378261) (lf 3514795) (lf 1946378261) (lf 1946378261)) (lf 103916399648923) (lf 14564384921) (lf 69826572574827)) (node (node (lf 15235080355) (lf 14228168788) (lf 15235080355) (lf 15235080355)) (lf 13624729795) (lf 53332690001999) (lf 679987)))) (node (node (node (node (lf 172037) (lf 1720444884832075870) (lf 172037) (lf 172037)) (node (lf 56628540153895) (lf 17046741118) (lf 56628540153895) (lf 56628540153895)) (lf 8412670172895966150788) (lf 140202699612375)) (node (node (lf 1812111379) (lf 3375385) (lf 1812111379) (lf 1812111379)) (node (lf 15906349229) (lf 17046839422) (lf 15906349229) (lf 15906349229)) (lf 7315529805) (lf 128108474425541)) (node (node (lf 84628054252200188107210760) (lf 3178821) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 30239992635415) (lf 126458199326806) (lf 30239992635415) (lf 30239992635415)) (lf 102762974726248130400632900) (lf 130307900137643)) (node (node (lf 2214846491) (lf 3539307) (lf 2214846491) (lf 2214846491)) (lf 16980091053) (lf 104576584825607806998102042) (lf 140203907735759))) (node (node (node (lf 9739988966106397196292) (lf 16980582641) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 31338833174565) (lf 14362402902) (lf 31338833174565) (lf 31338833174565)) (lf 127008023109831) (lf 53332555735073)) (node (node (lf 46731190542357) (lf 3391779) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819226795) (lf 12482723880) (lf 12819226795) (lf 12819226795)) (lf 1695823) (lf 13208364209916567371846)) (node (node (lf 32437673631771) (lf 3293521) (lf 32437673631771) (lf 32437673631771)) (node (lf 855784546461073558) (lf 128657893703776) (lf 855784546461073558) (lf 855784546461073558)) (lf 52232775720983) (lf 62129722662989)) (node (node (lf 14966579351) (lf 3506547) (lf 14966579351) (lf 14966579351)) (lf 105015911309487) (lf 53332555767885) (lf 62129856946225))) (node (node (node (lf 1417349) (lf 3416479) (lf 1417349) (lf 1417349)) (node (lf 10994736874783114616866) (lf 2064519) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1044953874094915720) (lf 7181475939)) (node (node (lf 47830433718291) (lf 3244331) (lf 47830433718291) (lf 47830433718291)) (node (lf 131953275011216) (lf 123157516910646) (lf 131953275011216) (lf 131953275011216)) (lf 16040714443) (lf 1908841)) (node (node (lf 120409073885339) (lf 3391835) (lf 120409073885339) (lf 120409073885339)) (node (lf 33539064487979) (lf 131957099724906) (lf 33539064487979) (lf 33539064487979)) (lf 53332287348821) (lf 139104396091597)) (node (node (lf 2617548835) (lf 1187845) (lf 2617548835) (lf 2617548835)) (lf 1441185969377509408) (lf 139103322218653) (lf 16175177937))) (node (node (node (lf 1695879) (lf 3162383) (lf 1695879) (lf 1695879)) (node (lf 3020251173) (lf 14630920282) (lf 3020251173) (lf 3020251173)) (lf 120410416439491) (lf 15772442787)) (node (node (lf 100615985488019) (lf 3211577) (lf 100615985488019) (lf 100615985488019)) (node (lf 12550824083) (lf 16644522042) (lf 12550824083) (lf 12550824083)) (lf 5839167571) (lf 1117024664621465828)) (node (node (lf 6241394717) (lf 3424613) (lf 6241394717) (lf 6241394717)) (lf 105015911211163) (lf 123709622493337) (lf 62129856897103)) (node (node (lf 1351717) (lf 14630821978) (lf 1351717) (lf 1351717)) (lf 1613893) (lf 69825498701855) (lf 7852564565))))))
set_option maxRecDepth 524288 in
private def p2223028 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a246cc86711b123564e288d4822f30544bd4115822a27b44fc811701b231e460f8c5498830704614c2c307a5307e5fb834f0aba201c36f8215004200744f4824b11a2301e43489cd183e208a08ac9f9022e045406c8c0707663152603cc550aba27a46148a09180e28044228a1105ae0f7c4878869139a3142614c10d13b6277c00d804313d220742ae821f188230a450088470aca27d437e8be9100e17b44118c530dc6281420d853708c60c343ef86b8985330a442289cd142221a416b890f07bd31f62fe88269823008c0108c1098f7106c3584c578ebe315a63cc3a511ad31de17b838498eb1df4639c65d0d7d1a6e32e86c28d2b1a543f3869a98e319743be86e10d8131be17b83c3070931b62fc8822981b158c6064c6b98b2234a634c4390da9319e40f8c65982a25b2631c2c3010d31864a3864b10c225c262fc34913d1317650e8c5b906a28625d1cba31399131e263881e9873008400e86df187131664e5897c98af1d8403448a592ee229262acc451439314e010801d139a21a44688c38980f15946034c519852208c50485ed184d313e3c386c698833104420883f143a2804508856513ea2fe45f48421087217b450488230efa274c43088f713160c843fa86c6989b105c2994c4b91e631264e7890e988f2fd4504821f13d131166208a18988707041ea45299046134441045218a421fa429448a9939222a2620c835142930fe2a084cf103d30f61cc838498770c3c35b4c39849627a261ac023003e30d261bc41d00d130365008c0d142930d627f852491af0bbc1a7833890c7218c46b4c338c3a120c2d84c318eca01a2617c43d0ab530b633786ed0da930ae2b6880697f7008c00f8bfa98532114410877d1421309e21c8558984b1bb44034c238872155a610c85f1311307e2f6855492971dcc36b486590ca252a60ec4210aad306e2928981930226c44a44c199396251260bc575100d30564e789cc9827187c2ad4c118cba1a5a607ca01181b210450c4c0b85f60be400c48cd93862332480c869120130264ef89db07820efc0434c0793ea301621c8bf8980710a42a084d10d7d30064a989c513a524ae4e1892a97ff141c30084290a812ff62d9859697f714042924bf98ad6155a5fbc2ef069e0cea5fac4390aea155a5f9c9cf130d2fc632e869297df034c1a9881906260bd41798537081e00625f6cb9717d7033429a4be98ada1552152c2a504b92f9e1f3849508da102c49789c7123d2f9635a86b309721d740344bdd89c62f725f1c7ad09c6021a5f0c2710e612f7e32f87350e2126564e7899497bb0b1c0434bdb8cf600625ecc65f0e312f5e257829300d12f5625785ae97a7091c4c389cf11a12f461bb85aa979f09841c34bcd8cf61ff25e5c6750ff92f2607680eb174d2f1e19086c1178b23e45d8c9b113192e9e111822517072e0c0024b9197222cfc5a28809174d2e9605c852297232e445d84b9f878e18a44194b91968a2e445cf826f04e209a45418a471406202c5d28b2b090a120c23e8019010e01a40b382ff0baa0e145e1c1c10b552f060b385aa977f10842734bbd90c626025ddc0e506452eae10f832097432e8c4a74b91973e09bc1348a83148e280c5d08b91168e202c5a28b2b02ca059c0af8087172e2e3c03487290ba613942d44ba1973e09a45d08baa97730dec3fe4ba19506280c2d78b45174217540344baf8cee1ff25d1c86912852e862e985ae973f2a0c5018b9f17461fec1c48baf17422d1c4058b4516560e741cd85af176f174c0344ba1975e2e7c5d187fb07120e2c5418a4714060f1c5d08bbb0e592ebe5cf8ba30ff60e241c58a83148e280c5d28b47078e0f140438477176d2e8e5cf8a83148e280c5d18b4717722e843988bbd07120e1c17e82ff175e00625deca4715062e8c5a38bb917421cac5018bba97732e8c5a38b9f1506291c50183c7070e0e2c17e82ff00322ee43978bbb968a0e745c74bb99506280c23d8bb7968a0e741cd806897472e7c5418a471406202c5a28b2b174612145d28389176b0bf417f8018974b2d141ce8ba497471cbc5c785d50b5d2e7e5418a4714062e7c0c58bab02ca059c5cb8bb317422d1c5d28b45171e2e8a5d9c72b0e620a7c2578068973f2e7c0b38baa97632d1c5c8cb9116892e7e5cf8b42975b15dc2ab4b9f9406291c5d682fd00322ec45418a0302be2e7c5cc4bad9406291c5cb8a83070606e45d6872b0e6212bc5d780191762057c2418069010e0a7416181fc97632cac4058b47106a2d125d7ca83148e12142408b2b010e202c1e28b46975b06e45418a4714060b1c04387a709be2d1c5d1880b168a2cac0af8b8e97572cac5d4cb4510162e9e5c88b46974b2a0c501880b168a2cac1cd847d00d12e8e5418a4714061cbc396867d0cfe00640b381611656202c5a38ba18f521e9c043487580aa075443a89c911752206440885380aa214c43a4b9f971e2d125cec7750d812e6e4268004973319f4242872e972f19f433f8018972b001402a884d138e21ca5c9c9cf11e52e4641a8b42971f1d5c3aa8068971b120c5c5c6230b512e261dc8820970f10e42a94b85885e11fc1fe4b8380e621444e48880970322040394b7f87ea0fcc3944b7d81fa155a5bdc0cd0a6d2de6069853696ef2d3c5ac86e116cd2dd65898b250abe2d0a5b9c027015a06240b4807500d1) (q (ReplayFast.packedGroup 6 0x33fe16b824c99fb108422d4cfb81720c4a67cc0e50a89335e16b87cc87af0f5c66b4cf790822a6a1ebca9f151e20241eb85f9181e33a267ac4ff0a3d33ce0f887fc996320046588cf1906a2a6a658c5871506160453b855d151e2a7c40485f9196233ac5498cef8eee207a658c4ff0132024c4e689d310d221844a18953196133b62e785a8981f197c39a8777181e1a4a675c83f153533a64ef8a9a99cf0e3440d4ce589fe148a0e5c1cb0c91338e41a8a9699c308c436e4cdf84621b6266ec09901261b7c22e4cdb8b0e2a5a66cc841152d335641f8a96999312242d849df907e2a4a48cc6810ff9219e4ec83db10bf219c48c484d8dce29aa347c7870d7d0f5e0ff868f10be228447a8911152e277c1eb82f1109a0c421ebc3d70b1a299a1ebca6b14e60f5c05c857514f607fc03b807500b2015c1a48cd919920364072831114de0e8c19c883507a50f5e0ff809501260c5418c82e105de0e345378343074e0c8c19080d9047a04c41eb8a6703a63324541857314f5277e54b868f10be23d41a0834f06a629bc5338cd514e60e9c17189df0645335654b868f10be0d4c533834f14de0d0445081ff05e2335453d80e519b202e4426831699b3157408d81d319af161c5414cd58aea2a5a4efc0e513bd334e171832299a30d3c1778310999f1e1c3604ccd8ee61b02665c5091735332617082ef14de331607283a706451a3e3478a969977087c36149458a0614145ca487385e60bd400c484f8cbe1cec20386908d1f26e44a281ff0d1e213c43989df8aea29ea439c55d151e21cc65d48f391e6273c44f48738cbe1ffc27f8cc50a4a02e418a484f869e29bc2c0857514ee29ec27f8a8f0cbe15743ff8525198a02e46648316909b0e6454d468f94d6080410289b9128a07fc547865f0aba288c4ef808900ae278c347857514f616042c3858d14ee2a0c5338407080a13fc66585230b822a6c02a8873109e2134002809b01ae331418a8317069e0e645378a7305ce20443fc4ccb9446277c04480bb017e2e52664ca9b073229cc663c81105c61fe2662c2e105e21fe44088a7299870e341884cc188421172428c9c910a132fe0e88881910201ca65ec4210a8d1dbe3b787e29977160453b4cb98e321c4424c846c996f07341d883de996b21cc02a4cb38bda17cc2d48a7e9837306c3484cb18a82149421083ff08b92e6e4278b9a995f095c12d85990b2e051c0a7846b08ce2e52412c3ad104924be4e3892e995b0fcc255841e995707ac19883149953197432f8b590f262d82653c0b3020d323621f8c8c994b005c21e86d50db21e7411a4ca38aea161c58d4ca1896e107a64fcb1d0dc22c7a64ec66f0d69326e594856d162d32662d885a90ab602c42ea816888971554225855a976f17545db4c97886e1b5264ac56f0aad324e29884629923202c6404c8f886a155a646c79b0da932262f78644988b108436e4c39877231b24bec3b31041092650a897d18720d043f280d919121b7c1244c39942a25f43f28c4501b230e2622cc451913322450a4c8b8cee1b52622ca15022a0d4c4f24bef842a0cea4becc45142a25f4645880117dd322e1a08c89822a2794623c58d100d25f66228a150682311c36f80d90493008400e8c8913da2fdc10a86fd142227a416b824911a6217c4be8c5b8dbe1bec37a8c5a99130d0c4f44c47822a2794403855d0af2311c4fc4c45988a2852643c7330fa1321637d8806990717e4640c3b3104531fe600854098f327144a94c45822a27942c68c45022a279462f8bef98fe04544f2835301b2034c09b8353100e034c4ed801b08ae14ec5f78a1897432e842a04c5d939e253a622cc79188a036461c8c4798ba04544f2835301b2311c40385850b1627d45008c35174631b263cc11513ca0d4c06c855d100e30e637a8c3913d2282410a821f17ee27b262fc353100d314e14d8314988f0e946294c4593f231e408a89e506a615e440380d9188e27b45fb821518731b7c37d86f5188a30e262dcc5b1411311e63c811513ca0d4c2bc88070dbe0364010801d188e1bec37a8c5f13d131e608a89e506a615e44038a1918f231fe4fa87ff0df6281263cc57913b6006c0698bef0a69317e1258c45941231145024115822a285262dcc11140924264e4890897db19c43fe44c7898a131a444c56b0aa92176039885d1111045608a80d917da03944f68a19107e20d45088a1d18be235c1d2801f003a210450081d30bf2048444f88a310d221844e6891312e21f0e41383df0f861922607c117103d302628385ef0b312fb608a80d913f22fb4607834513da276c00d8c5b11ae0bbc50e880d101620244f889fd141a1ff46048b970c3a120c635c1670b61303e3f787e5181e276c011801f003a006c0e981211142228c42f8861128a25f44b8852513ea15b45f485570bda19142d985330a6a0fc4066801905e61ff433d86751412281460886e313d12fb662f8bec98c331842904c55928a272c4b74bed98ba2fb41d280d918a70ecc46b89ec981b1e3c40f4bed93f215d462e89f9022a03645f68c0e980f0d3c4034bed803e00740e98121180e227a08acc0d142a03644fc8bed022931166358c1097db31145f68a1c98a3059c1c54bed8aba276c00d880d101620244f88a1913fa28344208a010aae159421889f5176a173c5f687fc822b045450a4c1f8eb6) (ReplayFast.packedGroup 6 0x343e2088d6099f716046af4c0b938a251a0fcc6f503f22a3c6058a9a99630bdc3fe4c0b80ae17a404c80930b92173c5418a7709fe157c41a883f153e2a4c3bb88090bf2207c4e989c512a615044bfc42108c107e602b85e903f21fec3378a871536173c53b87ff196220644028cfa83f307e454d48fd938a25fa0fcc83f00ae17a42e78a77100213fc2e48a830aba2a3c03b8079152620d454f87b50bf21ddc40486d5103e108463f405794f62a5c2ba8a97153620d453d88610bd215540fc81031536154c47e87fd0b9e343c40c805716e70cbc18948a3938a228a47ecd7111fa302a02bc07500ae278c513807900b61fec6bb8d89070605a20fcca9f10c217a453d8a971536154c2108555012a024c03b807500b2278c513805b14de0f541d98819102a20fc54981f9100e1b7c5b987fd0cb61b246be8d79151634ee6c189d496e702cc653813b05e20bcc5b9801911fb0fdc2d841f995262a7c53780d900ee01644f18a2700f20d0469d832311fa246c4ec8d7d1a5a2a2c3db877d03f220844048a8e9a7729bc1718a7306a634ea6c4cd890ff9362e39385b09b132e5c1fc8cc89b0f15ac5c34d7780ee01644f18a271aed36160668312976b246c47e41f98ffa1ca4395848503f22ed26c1cbb10d7d360600a80b1199135fe40488209afb1fec4f18a271af22084406880914e62a3c5cb81670b6235ee393838a9af31df43bb8a8b0cee2a3a6bbc1fb172e09d26bac07500ae35ce05a81689817278c5138c0a9ae301d402b82f705f605a26b6c66f1acf0bbc3fe4d6193c6289c43987fc9a7701d45138107194e02c41c24c0f83a6192a2f4c05700b6303c2f28cd90bd1303e6078a969a5f150435f8bb112a9336e6b18914981f2a6c2ec8a831ac22a1c66d8a7f10c2206441a883f153e2a4c40585f3181e29ec6b38553084234bc649c6e118ea345c4114c0f9ada2a6c2ec8a8314fe20d454f85f3101620fc549881919b6026404a80930b66141c69d89d313a227344e289cb139e254c4af890f0b3204f46078d710842152c2a080d90ac6299c09c81331006324a6b8c099012a024c22d84610a6229ac16b83df100604ec6774d3b94fe17cc4058c6d1906207c1d68a6f14e60bdc69d4d6d953617645418a7f106a2a7c2f9880b107e2a4c6b08cdb1ada0d0404c80950126116c298813b14d60d245334d6d950e10846b68a8b0dc21df463a8d6f9a2e207a6b6c3411ad71bd44034d619ac22a6a6afc6fb1abd35a635087fc981f0e941d983ad181d35866b08a969acf0e9403a805707660eb45378a7305ee0e140b580b10aa9359621085409ac31bec6b04d63936226ba6b0ccdb00ae016c42085e51abf106c04c809308c5357617887fc976b2ed41394d5b85ea1ff26a9c3ad1041336e66d8d529ab303941a28cf90766342c1914d5786462f241904883910601ca6aac6eb0d61354e02b805b0bca160454b4d5198ca19124bac97712e9353e00a816719910e062428b99070216c269ec09501260d4c2c28d3c9a9b074c67c86451a6331744b64ce38fe20c82430ca9b19c6218403c80750b9e17643164ce399c634c454d4d4b8efa207a6a4cd170d89351e3e58d45939a350e4e789a89a831edc3944d3f85e20e1269ec0d3027534ee434877d151e2ebc5454d3991b2093a69bc095012603f469ac351027134c6430807900ea173c2ec86309a531dd433286be99c7015c02d86190c3e338c2f34d2191aa25c2686c0cd062d325607e8c949a03034c1aa4cef83a6299a66acd090ff9218602d80571a02218430c861f0bc92186686886119aa2a4a63bc81f104e20341d283b3181f29cc63b8a6e90c3016c02b864d0bca168c2d08d01150634342d98d2114de218454b4869901233ba430ca9f0f7629dc2f68099012601e403b8a2700b6278c2ba8d2d15161edc3be8869151e34a454386e10cba303c20f845b0842154435f898b10c2274c40f8827101a0e9453982f70ffa0cfc33f8236981f01dc02c80170cfa1cc43fe82f704e521a63be88090cca207c4e689d310d221844d4898b1a621b7c37d86c1150e29ac3ff8735181e08f43e64d318132024c23084210d7e1b945354d2980ee01643a786710e5e1ff417b82f904e5348654f8a770bda34a454b8a9f101a29cc4048a8f0fde1fb43f287bb14ee0254049807900ee15d46968a8b0f6e1df4698856514ce34842a883530271348604c809300b6278c22d846107fe1b7c69086fb130e2a1c20f886916fe25ec699c7330d2134c66968a8b0aea02640498d3308b611841ff8d211a62147a699ca2713c610842a88431176a1ff45cb8671016e2a1c05c86e10a461afc698cbf3128534a654b8d291a5f2a2c696c099012634ae21c86f50aea1182694c77d103e274c430898b1a522a5c6908c169a531df440f89cd10d225b454b8d2786a6299c692c5651a47074c3224d218dbe1bec5438a6b0cba347e10f86c09843087c3fc86c1184226e268ec3b31902346e1908d1993a623de4e288f69a2f274c68ac9c51315344e4eb88650a3d344605c85269a1f015c4f180fd0206035a686cd0100b6015c2f5860f0bd1342e4ab897711f5342600980150d01341e4a889cb137134161fc83f508b9340e04c809300f2289c02d89e30882107c22e4bdb944e278c33c8bda9a032a5c03c807500b6015c3268633106a17aa5d0cba119c9))) (q (ReplayFast.packedGroup 6 0x6249fca43003124de51380189263289400c407d80fa006203dc07b003100f601e8018807700ec00c4037806e0062016c02d003124364ed801880ff01fc00c40398072006202ac90d00a90016486800490e324344384899921a2262039c96b00e521664b58858923b25ac49f4879934e21e242dc9a710b5215e4d38856916b270c45a48559386215248dc9c312b523264e188c8912b270c44a486f938621ba483c9c9126123764e488dc918f272446348db938e236a460c9c51181221e4e288869207272c4dc44a79396129a1f7c9cb07dd22be4e588ae8153272c05448f19396257a477c9cb120522fe4e788be911b273c446487d939e21f2474c9cf12b922ce48d88b29123246c44841ad923606b2442c91b1109239e48d8906914f246c453488f92ee223a472c97712c9238e4bb8956856b26c415a428d93620a320f4c9b103d11fe64e087f8918726fc3fc48c193761fe245fc9b70ff122de4de87f8894f24dc25343ef923a0fba176c8f105d922d647782ec856b239c15a48b391d20ad2458c8e505690a36471828c83d323040f448af917e07a2448c8c303d106b645b81ac911f22d40d6488d916206b2445c8b30359061e4578186815322340544887911e02a2442c891015121f644580a880e7221c0394879910a01ca02ac87d00a921de43b805490b721e402a400590b6001242cc8590009215e42b800490ab21540024be18cfe2f826fac7eb1be932be4088cae8bd31ffc2f44ca5802232925e4c03117912e9e0198ba699ab02d466a4de58ce23792655c2f91955209640688249873203461c4c4f8cca313a6d1c2f91b4530f61788c3c909f1ffc4274be3807a2f8a16cc08f05b1075604681d48187007c0614b89901a2e22104c0210411081e010820681e300c407840ef806203ba114c0330451089e0198226845700cc115442b806a10aa216c0350859102e011840a97cf008c5f3440980461022277c09109dd00fe00e803e89e302442784041803a0102060c01f018137de37d8c169a6f15e469b4ca180563282653c039194d110601e844089fb026427e40d7804e035a16dc09705b50b7604b82dc85bf025c16f41d9812a0762021c0370085076e04a81da854b09f41524bdd807a2f72083c039020d042601c8108821700e4085423b807608ea11ac03b0469075e04a81d6847300ec11c4237807608da20fc02b083d084e014821299df12ac6774cad805632b26fac7f505ca081c3494df3890616a26f8cd45104137be24186770f461ca26f6c48309cd266e4d8899a9bd71c7c2d74de992da19124cbc9cb132d379e20c86b89bcb1d4439484ab0d61378e0dd83849bc31d2c3a680689bbf09a41c1487f90fe01ca6eec29304e9376e15982b1064137662ff882290f701544b5887a9baf180c28385409bab1fcc34849af935e26c44b9485190a200126e9c5b30b5137466d686489247270c49142a985520a9c1904dcf84de0e0a6e6c7f719f1248649d89c91241372e39a8b0e92ff13a44bf4dc983ea07cc1c14dc79a8a1f326e2c0e5154d370e6008cf89b830a3c1c14dbf844619a43604dbd8f0e207a6ddc271070536e620886b09b6f10c42a94db58c3e20ca6d9c4211a8536c61ff8d4389d2116a4c3cd43130d36be2838b069b5b13a42304dab88321ac26d4c38b0706062c5d94c1f80e621fc43547698eba307a3b3c76700ce1da2493c9c7124d262e4e2898b0d81369e3738cd69b4b0b8c1dc836c9b4708c419f4da180ca018c3b54d9f886e1b621e8c1bd03822fa21e7c3d101020f3a624c34503a633e41ed894f9892253a6cec60d1045337e33d8cde9a771fc43fa8d3b10411b16362898d931626344e289b113a623e467188209b37178c2f080688bbf17742ef80689b3317dc32484c30a81364e1a880fd1b26365e09c8d9588a2155a6c9c18f03ae06d42aa4d9183820f4a6c7c55f19e9363618a8311032a035a6c4c3431b070b8c6bec3a7064126e64dc87f8978f19945e34947843e251c35f4c638076318a6afc6f70d71349e2b685349a0f296c0434cfd8cba197c5aa4cc7998e341c67c487f938e21fa677c3f3091131de3fc8d070a812e5e013802b0a71254e02b8a9690c301cc0778885134e22722f4c51f13021a5a0fcc3c3067d015e2f48a9b0b9e29dc4a98a870ffe33ac54981f91516254c54386e10cba218402b85e91536173c53b84ff0b922a0c2af807713c601e402d85b3106a2a7c3db85f90efa34bc6938cfd10d2107c547881516fd273641a8a9e92a7218402b81f90a7a02640498a2700f2357a430ca9b106a21824a3cbc5064121862d9805703f22a6c2f485c91506173c53b8ceb19de13fc2af807700f22a7c3db85f9103220544008b9713a6273443089c5139e0ffc4a3895312da14842c685450c8a043c5334b9783f22a2c6758a930efa17a454d85c91506015c2fc89e3144e207c63b880d0b4a29cc3948167172d349e27f855f012a024c4e989cd138a273c4a3895312da148c2a286451a4e02e408780d90262299a677ca930abe2a2c5478775106a2a7c40485f9103e27344e7896d0c8a16346774d778e6635c616b87d499fb02640498cfc9ac31b843484d5f8df6118c2308411088121ce17b833e90c3026404989d3138a254c660854083f317a454d81f90cee21843fe8873090a16c46ba8815070121ce4f18a2710e5) (q (ReplayFast.packedGroup 6 0x87c7134f558e821f327a9c66904321b02778c3ad1de139363778e4c9e6b160479a4f5190de21da7a7c5cf0a653d3642f89789e97106c29c41a58c8206943254f4989da128c3e54f478ce21be43594f458cd621520c1c1d1030619127a1c56b0a653d062e785349e7f173c7714f059e0a075279ececd0d253cee2c68c849e7312ac2d74f378df61aca79ac41b0a6d3cce28485409c3f024470f4f3189fe1502797c6f518d13cb61a88d6a9e5724a42154d6b8b1a35aa69ac0fd0af234d2794c575170d3c9e474896c9e4b135427e4f239c0616ba790c5811dc53c7e78385a89e3b1d1c3584f1b887a25aa78cc4ed0c813c5e17d87fc9e2b1bac33787590d653c362dc8f0c9e272d8432f8b4e9e230be4787c67f0ff93c360a385989e17166424b859e988b08546224f09837602da783c1bb0b5d3c1643c88bc9e07192424e86449e0308cc36e4eff88ca1ca277ec22d066d3bee47789109df31bbc6344ef78b6a2cd277ac74f10353bce3a786b69c1320347044e5785c6395a778c1d307b52886237893500aa28840024eef834e028c0a94eed801e24fa775c00f12d53ba6477836c9dcf027428585449dcb1e1c5ac401d803e007408a811c9dc7106c2994ee18a16028c2a24edf882a14ca76ec5791ced3b6e5d888b6987f182c61f4ed9899e150276bc60b18fe3032200c87f08022e0276ac6770db93b4e33786b29da31bcc6344401996a10044284ecf920e2e02766c6630cc22142765c5f91d453b265a08777167d3b1e281850510a13b162ba85549d8719c43594ec190fe2e044418855196a3a142004ebf83e609ca75ec4ff16513aee1d38aec9d7303f46114eb79d6a08c42ad861d1d39308e2bb8c229d6b08c421f8e9c8563022c047824e85570aac15882469d6721fc5c08cb51d0a101c29044018a06100428f4eb181fa3abe2bb85549d5b0ffc35b4d3794de299c69b8a7a9d572d343bb8b4a9d5315d42314ea78a0619ac4604ea58cfe099c3954ea389fe1512750c0e515413a7e27f88c09d3b0044006803a9d3719c43a986b69d3319bc37586b29d2f1cfc27687ca9d2b13746774e9391ce0db2748c5cf1d1f160429a4e8d843e3472745c6ef19393a263c986d491cf239c4ec4e87967a1df45a04e858b8216fc4294e838efa2e22740cc0b0a3d39fe2818505173539f62f680d917d139ee28788549cf32a2452688809cef03f42aa4e758a1a240a739c21d04322e0a738c6ef16b139be07e83388457093c12681df045539b616b89c49cd7087c6674e6985ae1f4a733c9750c8139965b3877716c1398e48289611cc332bc1b54e5f9802207a72ec85f13b1396e17183430641396644a88aa9caf0ee41914e558cca1e1c729c90313a2207a728ccf915cd393e20a83fc9c9b19bc63d4e4b8ff60ce2724c2e31c6d0a36102838f05a2095c1464e47829e2e5244dc851113603ba722c091011a192253fca7f0022003400789309c870b5c4e14e41881600144924e3f976a0c826f4cc5d03a637a271ec8e9132a32bc388428d8e7a0a3271dc80d10262ce271ccdfb1c6f240c4e84e35806a13242168005125938ce2df84070a3d38c65c0890708dd38be28385449c5b20344058af29c5720346ff4e299c5238ac5958603163538ae2f985f9163138a65a38b290bde2ce2713c2e306413896131872c9c47135c27084609c4338441fc85569b5309c46d44e1f89da13ac4404e1d81ca15223b4c76900d2107435b4e1b85820b140fe4e19845e1b7270bc2711bc21caa70ac08509ba1cc44e382729c27138426e83fc9c2300f401c85569c1f06fc0854e0d83a6191a705c4e10881333e3328cce9bff37fc704c3ad1045381e6fd8ae710d22b92702c7750e1d380e0dd81689c0301e403a86329bff320456b4dfd8cbe1a426fdc3b9104532ee5a98ad516ba2bb432e8cba9bf313943db8ca5810218ca63ac029004e0c52531c67f0c5f0bcc3fe462b8c5e020c3154a5f80fe01ec3194a5b8fb21f743944a578cfa1ff2529c1bf0211293e3f787f10a8a342c1924a4b881e116a523c6790da9290e3738b4e947f0bcc3fe81f1062128ee189831905e6084a0f4c2e30cbe085c100825b064a07a447c4a3794662af41a28aa094670d241a18aa2945f14dc0cb853293c7004c17a89e294571b5c22786dc944f2d0c5928563156d28960328168943700a40138318941f00f401d86dc940f1ca44e3877093ff1b8456549e3819a278618a831313bb0a6c10949db8b0235aa4e7c3a706860f624e5c48507f927262c08c84938f1ca41498730938b074c1a483e093870b8c1d38343043e0c8462583d893830d0c10f824d007e158c67c49bf840a2fc24dec679194926ee3708c748033284c00c49b993f626f24dbc9f7137526c64f789b8934f286c4db4977940626c24b5ca17134d259650f897692bf283c4b5495d93ce25924adca0b12bd255e503895c927f27ac4ad493793e6255a498c9ff127d24364f18936810f27844984037804a00da016c9dd0059006e00d890c80870094021403f811600fa020c08b008100fe017803e808300bc02040118022021a007c00f010d003600680868033295c00c49bd947e00624ddca3b003126e65198018936f297c00c49b1948e00624d3ca5b003125de531801892d7294c00c4965945600624afca4f00312576525801892b728bc00c4957946e) (ReplayFast.packedGroup 6 0x315c00c896b000e38444dc87fb106a21044b28977127e406c2fc8f9b1f89409681280d50a6940ae8128f2112d540a64058603103d409640a89eb92d640844f589b8a043001c81249eb800e40a42f1807b0bb217840eb897700fe408427e85cf126216cc00c8039007a00dc2f7852d0b0224fc16b813312ba074c2b1864512f2217c7ac89eb106a2592814c81b12d616041828534a04f12ac24350258ada3842811c18b02d127ae1d989ea9cc323bc4788e60a04320fc4b5452d832e1794298852d08b5407e1478272a037001c80d501d831a05aa016c02d12d5406e3b9877d141e256a016c835005940661098316805b001c4868b8f07421d243aa87570e9e00b480c82130621406600383a1007a00dc03f8213062e035420f8841100a3cf627e845a805b001c4b2803900762fdc4d882e1005a0c041a9895d000e2054420880512ee384429a89b9136e17e42af8a1b89fe3562016c00712ca0bc449b880d05c200e401d8bf713620ecc3a480190eae24345c783a10e9e255c399802d010e006c4208977147602e406780d512ba26dc0e98565068a1ffc49f82d70dce3d644898915121e23f445188f71ac6305408d812114360ef4190852901ba2e041208f3c855717e432040278cba00940058027055540262a384cd0a89002e5f889bf00150aae7398b81048e0a1c4294027843a0aac3604025840a002e1008b948013039408d4007804e00940058009000e402280bc1b70211405628385ef0a81404e5c085bd10a5403e071900ea02305341d581aca01f181475142d185a20814123500d9006118a805c4350ab540261a7896aa00f041419f50058a0e40125f7c0d917dd40163018544a007202c301882298eb141c2f78544804b009463a500189fe151a7ffc5a91ffb13943944ffb8f4e188c4194ff98fb220ca779c2c3046d285e10a833e94070abc15383d893df19c477944c585ce141448140298c961314278402793de002c004800714060b8c49b89a7004a009c0148a0b87320c5a501c9ef004a009c0058009000e00a450183a7126e0c5c1cc89a69407282c5014a138ac233e2505c025068231d2501c025004e002c00480070052282c47b8913142e0c5418b8353071a24fc4ae83db07b20b5c0e98a13108a280a505c00b0012001c4b589ef06420c8c06c8025004e002c004800700520c541a9893f12ba087c0728a0b17ea26e27fbc3c507053fd62b785369fe709bc1c54e3f8ff2087c71f4ff1858e0f527f7c26f078a0e2a7f6c27507113fae3bb8d7e9fd308d436e4fe78f1621fa7f2c2bd04e90ef61de80e106453f8e2e785389fc317cc40588230b320e9409e83849217216c4854fdf925610b263ec0ed0a8900960058009000e00944b54c218eea199461041858f0631f20bec3df02fa0f620bfc49b093a33d20bdc18507b605fc0bd8ce4830b06140c08ce49fbb1ccc6734d538ee6209a50dc2cf1bb61f324f5c9b1075a0bdc49b405f87660c8202ec80d1aa500ae3c98ed0804b0bc40128a1b0056017c02e883f074500ae0058009000e006401589ea93e739fc462820680570bbc4f7802514360bc44f983a7071a00ac170834305ae0f644e1891314163f6e47b83231fb303645fa4025805615d40124fd78daa3f5636c879d04690096401800b0012001c0128841134d00960058009000e00947e9c83f134d3f46330866317353f3e16b82468057002c00480070056269a7e6c8010cb13f2e16b89ce805721040154f258ac235620d8c80b1a3904c609d81370362075a015c02b000e002400589a70262206450d40618e921ca2015c0070012002c4d3883f100a200c012c02b004a01845cbc45f1e4a118a50fcc550c8927ee41a89a693ef1bd436b49e78d86038c7394131801600240038131134d06be2038405172904c61778835143e27ec5018b9713ee157c4f784ff0bf20b846ac89e700ba009c012800b0012001c178835313e638ac4e989d718f225d475180d9026207140d786450b6a24c20d7c1d7035e06d42d54fc989ba16ba7e3c1b907993f161788936836b06d40eb4fc38bf238aa7e0c5690a693efe3a9875100d13ef61a98fbb81a60c4a7dcc6fd08c53ede26a84409f6b109c2148b829f670e7c1d080689f632ed43fc4faf82be16ba27dc4fb08c13eb61f884409f5726243604fa9870a0a441c54fa7835e19627d2c2ad03c609727d1cd3f07120afc6ee40af8ffa02bc17e803c9f431b9c32f87770d22369c7cfcc5913553e761918f8b076221fa7cdc8251a8a369a7ccc34f17ee0cdc05583c102113e5e1e18382881312542044f759eea1a425c8cb9115e93e56541800f001a25da7c9c3cb02113a2633b8e889f230d3c19b4f8f8c4e1eac4194f8d836e041a7c5c323055e0c9261bc5350a6e066461b4b9d8cca2e727c4c00f002200e2606c60718193e1e20e8d549f0b14042cc4f838bb2171459b4f8183c209fc12f4f7f90ca230a7bec4ff15813dee2e285349ef324e42774f77822e21a27bacbbd116d3dce048808f0fa530c63b18c309ee323f43494f6f8bb214d27b6c0350062151a7b5c66512053da6277805512813d9e2cf8597029e051c2dd8b949ecb197c39a86909df319bc77c4b878ae22e1a7b1c6bf0fe615027b0c6f1100d3d7e11f83d89dfb0be477e4f5d98f2302c751810f19c93d6e39f87d49eb30d240e983de9eaf)))) (q (q (ReplayFast.packedGroup 6 0x8544a5407580ea2a7c6788a96a0d707b4109490b8732206a1c9c90b072541a62c185349f6709c43954ecb81a60c5a69ecc1918b234f2669c3a719a537c642f8f589bab004c0f58c569a7b375428f41df8cc6077c3494d2d9a2e209a03ac07512a70bbc4a94a8b850e0a2c1f04a73894a127c3254a2390da00fa4efc34f182d263632e86c092a7015c3fe490d85de3e42484c55f1d9501de0f5821280eb29bc535807500f22a2c03b8a96830b1d0465a407986860ecc32e86e3043e26343604077953601d45378a6b06860ecc66c8a83030a01dc3f280791042299c4ec81d310be0f7c16b89de830b1b9c4ef408993a631e47514077953620fc549807514de0ecc66c8a8300ee243c60a88270bf234b453d407794d60b5c03a8a9b12a629bc1a183b319b22a0c511808902fa0f7c1ec81cd071a206c39987cd1be226b44d487ed0fe2203447e88f7182a1a4c02f8185040a086c1c98909170101d654d8a9700ee01d454540798ffe34f453b40778efa277a03aca9b19b22a0c5378a6b00ea2a5c4ec885f076620fc54982d71eb2340c533407594de254c02b8075101a3574539407580ea01dc03c8cd91506324453f8c810bda243276cc7771be337c46d34c918be632423e1c3b312b231e442f897113a61f0a700cc7913a6320a66cccd9153535d600981688357208c0d585449a6f0d444034d0386a635aa67bc2cf1f6533ae06c88d699bb2fdc1ea4cb381c618342a244d189a23b6261fcc5d182a30fa5edc20f062d2a3e1db81ac921b015c2d587fd05e235d2426c1ff17e11ee61d98bba8edf12142d446cd982a2e4c41187f11775015e02b8a9687af0c540558c56812f0fe42204095850e0f6202dc1670711016649d84f080af02542ba858700ae33c4700405787ae0164543866f151619c454786fb0132024c3398079012a15d4220845d0d46025c549877500ae161c541858d14ce016c244807700ea16a453f880f153620d440d8a9f071a207c4ec8a6b0cb3217c73643d7812a161c541857514f6016c03c8059150e19c4339848900ae01dc03a85ed0bde41a204bc099012e01dc03c87e310761ee202cc0950b02016432c8a930d06025404c809300b635e42ba86fd121901661eb80950b021b7c34180950132024c02d8d7900b215d448640598dbe196454986830cee01643668cdc80b3026404b805900b620fc3b74659909a196454d490d9a060fe422e4659921a29ec1eb8a8b0d06025402b80990126016c4008cf7106a2a0c54f85f90cb2274c68a89bb084216046bc845c87af243453d80950cee160453b87ff19e20f5a486c575012b015c6598a770a6a02540668bda812b015c6598a770a660fd429a80950cfe0334486409595162a3c8358ceb15261dd469b8a870e6a015c04a886913aa358c6d38a6a99d318c42aa4cb3996633a283cc1d31aa132ce02d85111a6e35e45438057196641ae6788a9e996702546598bb113aa19626bcc3f5083d32ce04c809308c6116c364842113762a2a32ccd7910d2207c547880d20f229ca04ac099012a01dc03a807900b617b4835865914f62a0c2a985550be632cc1fc8a7f091216ac33f80b1121941e633f867d121a1fec03b807500f2207c413880b074a29fc0b38d7b0b5d34de6748d37153541de0b385aea0eb1b9466b4d378df6201c1a08671151e19bc545867300ae196c04c809300f2210441a8a83153e29ac37282d708c6118435184210882206c347853d071a264442f83d9138a0ecc69b50739a2e2082838c90311ea2eea837c5071c6e400a836cdc904690bb642b82eca0d7026404a85ed0bf2196454150698b5229fa833c0d30a6941963a884130e52138c1fe5063873241861788382a0bf1cd4387505d93b2217c1ec505b86763bcc19c5059802a035a82bc3a705c6273c77dcefb06d54156138872ea09b0c5418881952099414e178831120a30e541cb8068a09f0bcc33a831506221acc35a81950972413614f80689ec70bf417f89b093cf2fcc62e8f630a8215243c787f30a12142c4f34f6397e631747b1504b86a6010a824c04308b9411e7c2904591ca275a821c6750d6d41062b68532a07f12ec0cc80689cf7143473d503d85e23eea81dc439180a3b4436d8a4701ee19ec01d503991e21ffc40585971f0a208c26581a9013e05dc159887911062e0445688551d9a05441748902a06f1f9c3f2873708ce1c3a71ec80f1c7940d6537800f001a00444d8503385e60bd48105031960235f4575502f8046008434a502d8dae1b542198231007940ae26282e510a9409606680d502d53f267e485aa92bb299c0078011001a257280dc4ed0b7e0aaa7e2c1d10b8219127dfcf5706420c8c10f80e515613d5e58f8f5715e13ece16a88809e670f947994007800e3eca7c4c0071f1130c60038c309d6f001c7df4c37800e30da057c007015d3ad60038eb49d3b001c74e4e21800e3ada3b4c0070ed1385e0038e169b53001c6d4407d800e01f252fc00714bd01ee003807a8073001c01c407f800e01fa01dc007007538460038e10807b001c01e4a0f800e283a6f0c0071c41366e0038d9a8bbf001c2ef4d8d800e378262bc0071b192f960038c56976f001c5db4bd7800e2f5a5d9c00717c901a60038068971f001c5d949eb800e2e3a4bbc7730e1d24fe49f858112d524fe003902b12ae27ac399890d204a) (q (ReplayFast.packedGroup 6 0x40c89c4a1f943e148a4b2c00d002225928a8c1030ab5453e89c86dca29b1e943d18f88a2971e6c3ce8f88a293232443b46d38c520414369855aa28f02fc70f5145890a42da849d093070526e6008800d001e26e275ac2331d6a156a8a1c3911c3d450643f913f90d6010289ecf8907923e5c419513b8f4e20ca89cc67b0cf200e262bcc57226f035c0318212a26b08cc1e48336a2671eac3d68f88a263084482686b6a25f10d42ac512d878620ca633cc670c8d44ae17a82f312c944a6396872903f609ca7f3c78d1fcd449e042808300d205ac24187e105ba1d9c15047e18fc21f7415051258b5616a40af847d00d1448e47b88c10cce355a890c3510085447e2b685529bbf0e6c6ef511d9022203c579511b8792429a88cccb71c3d35be3c38d6f199d445e16b8f58a22b010c22d426d84da003a889c389037205aa888c6ef14dd443e40d910d873a442e1cd8068a213119c4404d018622340418b409585160252883c34305ca085c02f510593a223bc66c510382d601a40dc839b04ca0e0a834c7950f2e003281fc0c720d13bde77b8b4280af015c81f504b80ae412a826c0572099414e02b9052a093015c824504f80ae413a003c057000d30c602b8c309d6f015c75b4c3780ae30da75ac0571d69388602b8e208ed3015c3b44e1780ae385a6d4c0571b51003e02b800e801b015c006401180ae00426c9c0571b25366e02b8d9a8bbf015c2ef4d8d80ae36325f2c05717c92ede02b8bb697c7015c5f14bd780ae2f5a5d9c0571765010e02b804297bb015c5ee406980ae01a25c7c057171d27ae02b89eaa03b0e241c181b9203944062818505174d43fe21b86daa1fb2cdc8018b70a1f7015c4a9800d0022003c01e86daa1f31d2439650f780ae17442e68068a1eb034c0c9c1930a6904fe43b813f110543ce33d867912d543c6339867512d543be14e83169dd7015c0088eea9a0f015c31186251a0d43b602b8d9b0ed943ae1d98b6aa1d3154470750e795be087c59e50e58fd6438e1d98322a0a3015c82850e183320e8a86fc29f053a0c6286ec0570dea117422c858d0085436e02b89eb0e5543662a9855b0aee041a776c05700223bb286bc057000e1d646d550d589be434e2d88c130b5243460c6905ea19f1554866c0ab020d432e1e28383058220ca6f1c1c11bc543263fd86d9148e431e16282348baf015c2eb85db00d13e1e16b8f5915720d4c37383d9071a05f454c8a5d1432197410f90c716020bc481e8311162a07fc3ff824711a6234462c8bf317262fc434b86c306421cfc3a083e510ee1fc47c350c78cba32dc1ec817d1c4e0e3c47c8d6317621b0c36084cf0f02387c5c087d50e7e214a862c2fb00262fdc1a780ab13c1430e41390c19a2e2632696c77d1a5a31c285fc5cd0b5d42f61d98826a1771fc43f785f91ab142e65b8880b166d42de3978729058209ca85ac057001e00340088936a1671ca4396867f057e09ca858c197062542be02b841b1dc61ac435a8a2f09760a740344f098ff606fc78450ad89b60fdc2434481802e120413a488590a6214405e8143110942ae081833ea153005408450a78f5a20ca82fc1b720bd42960e0909ea1471bac36b50a18dde1b5a84fc1b90b5542760af8388a13710d42a948cb90b2232a84cc10100f50ca61dc82e30651425e0b18da300f542560e68e1ea127094438850918ae6154a847c90313a220a2846c78700f1422e2568488a113157c2f78640a10f16c42d4818d02d1419603185eaa0bf02c40b44f8980ae00347c4502b8cba40aa82ac65d1ac140ae35f86e30dc22b3a80fc4a90b6216a40c684b30bd512a626984a909f9405e65685b10b52063425b85ea9db7203c76d8d28a01f13fc2af8c770ff210a42138bb51aad3ed616387b29f43015c0078011001a269a7ccc45f08c212c420f4f97858a254e02b89529ecf204c7b34c218dca30827c6c7351f4111ce33e84728f730d143dc47b180ae062403447af8f5e02143d84f678a023d9a7c3c7f5205531262b18c48804b00840124f5d806a3ed27a3c5611eb93c363a38f469cab202472a4e73806639ca703c80d1c0d11ce23990649a7b1ffc69e4ebf85ee3e6273cca091cf138ae1ab8e2a9d3b197c82f4e4f8ac2403a71ac75b1f0d38664098f0c937f1b8c4df4e1587d638d26fdc4e51c291a3e332868e9b4b1e1c6bf4c0d90163032687c67b1c3133ee4068dfa99b320346d24c978cfe4152631c7a11da92a6e2b48f6e88130f9c2044a9785ee3e5a549c6731c9d2a1e15e8ebe950707b480f4a7b81623e3253bc45f09aa118a4adc057001e0034008895a94df325c5334a6b8162405a533c057001a00440078a0e939b015c6314953801e3a723e1cb1516e224245934099914e2532049c3511e75015e535805712a60d0c53740758772389a02bca9712a601d4543805714f6026479d8092813329ec1a9809394ce2a6c03a8a8719f629dc537908719b22a0c41f8a93139a03940e985f90f86242202bc075150e1bec02b8099012615d46878462a10f01d45438cd915062a5c67d8a770abe159453d8a6706a637da5f7c013041e315a125c8a311aa047c5f7824aa10b0bf43fe4cbf839a32fa62fc57918bd420e2fc8868a1030bdc1e18336a0ff3004636507d85de03f41a6833aa0f70bbc62b83d70026416a678c01502d12a7e0fa82349297) (ReplayFast.packedGroup 6 0x1ed4533523395f21df457e4f5795b63d5c561523196822cf459f8adf24362b1a90ec6231f41469e90e90210d3e469c1e783d3010a33bc917881b0b5e062c78b8168a45f408437d8b6ca45b032405b522b9a2e1a3a00ec01d13c9469e41791a6a43b020c67791e2a3f304cc197813aa3db02141e651a7a0421a7c67987fd0b5616a405a9228a043469c8f68cf3231a059c91485a906ea206c1be90a5204248748fc83d4a4471e1c414521d878a4872810c3bf0786488c5b687fd07ea408452f522999de0fcc03f522788aa3d02912c2ef0629488e3088fa0a43f1874008800d1c2148465b1878716b547b68d3918d0372475e8ee91d6a34f47b465691fb234d483e7088a5ea34f483c8f68cad23c633cc90f9211234e0f52910c00d0031469e90f8b6d234e32b48f183ff0dbe4884008861d0c22045a910c6f50d0232c290fccad23c648765c58fa0a437087c5ce520fa3da32b467985af02ce0df48fcc07d07ea1ff28f6ccad23c647e41e98cad23c62e2c8f68a2580220034512841e822f2d445b1865f022d47e665685af241e02048fc86f519aa484e811881aa3f3020465685af241e16a44178455010a111c90983ff162647e490cc7ff169d485e90b880d10122bea90bcb0310222d92909c8430c66155c82f818b1035483e908920ea3bb02b48ee514f8aae02c48a7520f995a16a490991eb0bda0e941ff86df16da1bd467e8b71242a483a909d2150792187c5b686f524254856580881116c5484e8f58b0116c62c545ad8b6915d62b4c59382e309fe3082908c6fd16d9483e411920993a623f4900d20116a147f62ab86329e47019403383a299e733cc852800f241247f46798f23214a003c8c6837502be0ae415f841700d2483610582a0a417200c51f51fd99e642948fe800ea3ff47fc5a851fda3fa482633f91e0a3fb02047918013231a47748eb4f2399e63c8c8fe86750d5a4814904800f02ca07042d68cef04e21cac37786f90f6d482617e82c3240f09ac0fe5205878a0f1c00751fd9e4633cc1ff8cad192e16a40e0800f078a47f437e91fb23d6480e5b88b5116c62b4c7c68b68a4031a448ffcb630e6a2da28fecb6d23f7206c1ba85aea3f32dbc5b38b4f15a23e345b051f795922d245a58ae11b4a47d668b8e6aa3df2d5c7c68b54a3572c3c56c8b0b16222c34560877700f13c8e00b801323561a7c20f8cad00ca3c8c2d451ab99e647bc37d91ab19de478400781c123c2427c00751f3901a2c028f8c823104247043be91c2a3c30b1c15f872aa35747848d585aea3df005c20f8cad00ca47828dfd1bf16e147b641785aca3d72d443ff8b14a3d3217c88b51e7957a479688b8aa2a3c347848f1c1c1037216b28f0c01302d216ba8d6c3cb0792003a679ccf3235a115404180131f92477429a51df841601a28eec18902d1476e33a82f90ff9475e22a8534a38f1b740fa87fca35b471c33a86ad235a11d479b91d6a3b320e45b651d796da4756003881aa3a7199436051d1962213fc59151cf961e199458650e7a1ce2b1a8d6ccf3010602148d683d2a39b2bc427f8aeea357062c8d551cb88aa111c2a951ada38e1ab433a8cf30106004c8d681690316206c8e4cf3716d9471e67980850106005c009841f195a01940b483d3235b188c2d64cf399e61bf48d651bf90122d8a772cee516c1449e34b8b4e99e70bf48938fc906ea057c1bf841700d233cc8df51c596e22c9c2fc8b44a35f46bc58e51c3967a17e458f51c196d62c8c2fc8b40a37f02148d0c2dd0541449e8d086fb224d46f65ae8b3d163e2b2c5aa8ab1210646ee72e9116a36f2dac5ab8d6f16bd449e8d09127002e107c65684b1088e1bd48dd91b6822f2da45b88b2716c62d4458a8b450e6a1ffc3488117210533f667e8b4b0cca2d228ddc6110b5e0dd440d8846a3732d1c58b855f165146de64b87af09cd46d659285f9168546b68d68fc8a367045c34851a1a24e46848d8c611109146868d08b6ca35f17e459d51ad86ea46ae40d8b6ca353242c5b651278c4646845b686fb0c46468417e80131f920dfc1ba815f0b521ff423a81f1224d469e65685a8a34b46948d38aa70ac62c228d3c55f0ac22ab28d2cb1b160a159455451a390be26128d0d1a108ea443a8d0c5ad06ea206a8cfc39d00d146765d383209dd70034775519b89761ca28ccc2f10e561d2c6c6909da0a242728cbc2c307a946562e88d26a3271be463d5191932e26228c7c21d0f121b024b2c00f12c9282e1788a0a98371ffc60d518d9f9233bc2d7512ba2560c5a8c5c7950f2e3e228c4ccf50a3e140458c518785d622fa8c2c7a11065460e3fe82f305ea00f28c0c7fb062945fe2b790669feb034c7fa517da12a0f7a723c1471c8d45ee1618234a2f332b422e51758c5245d28bbcd87180a18a43138f88a0771bcc81d51758c4e254a888c66f222145ce17d82f9127d45c633786ef215d45be0dd82f70716378c1488274a2b318a4313916d046645643fd82f922ba1b728acc233067e45642a88d0ea2db0bec0068233215545ae17c807aa2d30e2c8b3c2bd067d45962b5909aa2c70f241e58010a2c3193c3268532a2bf07ec6ee515ba2a218a48ad40ff879603fc19f50ff8f5643fa8aec43d0079456e8a8862700194566803833f215644cc89c91570071401e1e59006a2af10f436e4e139c26122a8aacc0522a7))) (q (q (ReplayFast.packedGroup 6 0x4a3c29a529589be33ba473c3ad1c562034473836e9c074a54223845516da37cc41b881b0fb2210c70191fd882e001a894c3b315ad380e6f9841f195a019403385a90b5e3c7c8948e03016202148fe51b5a36a2dba954c8e706d54a9e2ab80ab1c214a9633f826d0e554a760ac8163253a01a2951cd1700b9032e0348273019601f2950c5570ffa040c33f8038a53f16a494785aea53b3a9403d529b96422cfc9178c6ca5330ce419b8039045a3e2294bc3b915b14a565b68df325161154948841f195a16bc0328e030de63352949ce5d1de14a468c68f41251f06ec8ee528d8ffa1b2c19f528b8b5220c465652899a2e20a2943c233067d4a165a18ab70aca2c4a941c3b915d14a065808b5b16c62bac3c38b88a4eb0eb457b5249875a2c02917c3ad15f53fb641b8b6c9be7173c6504c6b801a05a248cc5c5194120c62d491d70f3f020c67743cd879a1df43bb8b54879b2d5c3c38b5e86e70f341b983f51ab90dce3cf891910620dcc25b879f0dfa0f34223841f0b9e43dc22986f504d237cc93787fb0cfe31ac2d292489e6f0f041df8fa098d71cb4163922f09ca31ac03f4df3878a0f1c93a48318f3e20c448cc69f0d5a3cda418c373096e1e7c1e6841f0a6243dc37a82f11e72082c48c479f906210443cf42b9857e0ae41504b7f877e0bdc7f6479f879a20c45bf837324aa1e7a5bfc3f507e61cbc8f08b7f06fe16c40e08df28f3f0dcc22a879f10620fc42d983ff0dbe2db42e491c924e649fe5ba8f659626486484f8b4f16c23d945b3527d8d2231644d587cd16d11e7e41883f507e60f341b98b6d176e1e7c901c2690e5d1e7e1e686f308a620c41fa83f107e6480c3cf927d19620f5293ec3bf169e2dbc5b08ad116b24234574527b89ce00423cfc3c5078e0044311879f09cd49e61ea92038382480a93bc07d07a9487e007921e90630dcc92a8830a4eb3e846f6c6230f4e37b2939c61f0aa53ce61788f3890630dcc65086f9106247ba938c265134d49be8f082690e561cbc24187b6a4db0dfc2d85267837a3e22920cb6f16c22b445ac8b6724822ba2418c37319421be4356869f10620f325dcc26512d520c61e282dd16da2edc1cd8bb90541174630f91ca879b174437d8373079a17449338830a4d7168439484e50f6d49968f98b7090631be442443cd879a174434f86ad06e620c479b9264a4d3312c88b48318b4220c439452678b922db2932c373079a491c1e685d10d3e1ff453182f512d5498e3fe8a6305ea01ea923c015090a491a930c5cb00d10f361e683730ba21ab434f8f370df220bc8f7525f962a13fc59351f985e60bd470843cd86e647e41e6525d862e0c441a680d6a4b7065c0cc8316a4af2bc40728aa4879b1744356869f06e63cdc37c83cd23df2db48e4c5c910910f3625b91c9176e47bc90183cd057e0ae400382a0a3df0f248f7524b869a0c42610c2e3184148761a69224a3df492c92687fc9be7139400845d19be60dcc2e885a1234e07048f783d30b9e070490e51ef896e32846bc80171bf600422e8c37324ae17142e785d1108e1bf492a45d186e637cc92b840f0a62114c22b845523de111c2e7925b24aa20b487b85d10b8a3a94401925d13c601ea92ec1d7079a04ec8f091a700fa042c3fd85a5016d496e1e583c924b61e9c7d0525b9bda3e8292bccad1942005492351ef9be60dcc25b8447239607042d0861d234e00447c48bf9083d37ce8f783731be6173c2e2925724b31bf4423525786e637cc92ac5cf16d947be41791eea4a72c045758b5b16d2390c56952518cb61b7467e51ef86e647bc8fcc01507e6491a8f7cdf324060dcc2e7852b0a6217442e28457088e154c8f7924b16da1bd48fc524f99aa05a28fcc3cd03ae47e492687fd0d0234240fb810917ed493617c82fb00fd492e9018cef001a491e5f585b0a407020c0dc8cef0b6147be1b98df30b9e17442e28085010233bc2d8816919aa1bd4379884a9be70dcc25b8cad088e32846bc801508aa2fac6f991ef0b6147ee04283d2a3df20bc0e083d3038217240428633079e1ff41998556a13f260c4328b1319ea2c92810cacb23de2d226f9c3ff06e632b46508df323d62db437e92029be700545f5882f0b6133ce62c920097d706340dc816886e740845f58df30d3e33cc77a839b073a0dcc03484ab0e5d33ce8108df30d3e47845f58cf3213e070491d8411134d427e5f5902119e61dbc5e089a69e73414418b4df397d637cc40d839b073a0dd479c80689be747ec8528beb248e37cc91d8cf3248937ce5f5902119e60b1c15f91e11be6427c3fd816708fa49268288388a48f42945f5902119e61dbc5e085ab00fa01fc1ba881b1f4147ee5f5902119e632b48f190770b5237cc84f84e5002247ec4d3522f8dfa1bd43db509f8e5a0dfc2d74df3858e2dfc03e4beba0422fac34f91e11be607049234df3a0422fac34f91e119e61dbc37d909f12d637cc0064beba04233cc91790a517d6475c923c82f07a5491620789a6a3af475c2d54beb99e6408491782c716fe01f422a8beaa45f32b48f191a7245e16a46fd84e51af2019c859522f995a28942d751a7858e38948595021a042469c917881b24870e6c1ce841900d1490690d923f9a2e369291ecbc1245216a291dc00d09ba41da686c2f51a1948e65b18aeb16b639ac56952378ab6154c2bc8a7aa46b) (ReplayFast.packedGroup 6 0x45a885c91906ee43dc2078fff86ee168c1b98ffe92334a2c7fe8f7706ee16842f683ff0dbe24642e283f5221647ac95b86f524114a2e37d8f769fff032c6e08fa905fe297a7fec6fd1eef3ff498c861f1ffe4b2494583ff0dbe10442f692f91eed4c6e16082bd0db94c661bb8b6d0b924a2c5ba92c91ffa16cc1ff86df26323d9298ac2bd26294b267fe8fed1ffe0fd498c86f316c22dbc5ac8b4f15a21e1c03c92c8a63310447ff4bcf87362f3a98bc2ef24b93ff67ff83f506ee16847fe92b7221600443128a5b10914be690c8b12a51749541bb4fff86ee0dcc06584b71ffe107c96c82ff25153ffe2d190f71b824be47d44dc185fa09941c543779b8200541f983f51ffe206c2d78f1f0ffa0ddc81141178dbe0ffc2088116a42713943da510b8c2218540084fff9b820fcc90983f51ffe442c207841107fe1b7c37a92cca4271bf4885cdc107e600548858b6d0b5e3c7c90952ada55a207a885cdc1081a442a7bbcb6f16c22d3c5b387351eed442e6e083f30b5e057c5b6910b10354c5615b82a0a62741441c14f7796c22d3c5b38f771bf94c46411930d10d243aa987c3b315d14c366408ae49fff3c7c7ff92b7002148268df8cfd16e20f34904881ea61707ec3fe5309967e2d1c8738d6e9af741dc4d345a78ff6169c6bd4dbb85fa36ea8d0c2fd23414c1e27f8e54a60b0f3440f53038b5216ac255815f00d14c061d98ae4a5ff05941c552fd8736206a97dc2ff0ff94be617f896a9b8f21a43bb8dc6a5ef19ec842520785fa19ec903822f001d4bbe17e9234a5170bf44b551bd96ba2d5c93891bc9c37386c3d9523580fa01fc03d92349e8b3d1444150eba1d62b9a938c3b315c54686138838a9b83032c1b982f1234249c425b853121ee41446e08f38a4e311548d092710a6947de57083b323ed49c606680d506e6032c48582f1082e41440349271070546860658373234212dc65090510df634fc0b3928aa3530c5c0978310a343032c1b991a120ee242c1ff86df25de46a437e86f5134e325c966ccfd23fe47ac96652f5963e2b0c590908d15b54bce5868ac1161e423456c52f182ca18542d652ef8df646a2903d207001d4bb664b807f25d71ca495b87b6a35346a4065528b8d5a0bc420c90511e720e0c69f8bb90f61468617884ab195a414435683831a7e3ce40b387b104d2099491440cba5164b2c6f980cb10360e8400384ab0ba2200c3fe929f23424602974d27523ed4a2e06586fd251532960428ca4a5cf4a7c29a52e580f63e82945c8312516211a971cb7125c32d6c5a88b6915a62bac967c77d00f14a2e06586f501961bf4945528d9a1e416a945c0cb259e15f47bd80cd2596246420b883125ba4a349458a6300fa3e8296fcb0316ba2dac56a8e4315d94b7694f918d19de4b6e04191dc9a834adc7ff8d40a5b31a7c3fe52d7a4722dc2418c0cb25ae1bd441852d7906a032a418d2cb01964b3c37e883d08aa2c045a88b4516b62da456988310a624b4496acaeb1b124b4e1d3834311ee244c7c34831906214d453180cd134d4b46177834f244a1ff48d0c1f113c11c962d08833252a1ea439291a0a59f4b2c650841f195a4b3a2f4c4ff0abe17a2967cf2300ca174403387fd253e0c5c0f89018a59b2d6c5b48ad316c6480416b877518b226ac3e652cb8df6032a961c31706220d4c06b45d18b5e3c7c6b940cb81964b0c5b686f92392032c9618b6d0b9e1be437785c90b661a7c1ff86df0ba22dd452c8a9515fe2d645b38ad116862c4c59292c72593359c57452c789fe0b5c10f8343074e362447a88f911f623dc60c88631762238c4898cf5049a32dc7ac87e7007e300c360886b0f0221fa962c77d00b9362610f8d88a587032c5b692c1a57e206a8b9d1730ff94afe20c8006a47348e468b9280a57b41f455b52bb8afe419a956c823245e1e1c9574e079c0e4ab457d528395fe4a0c92052b9816200e275dcebb16054abe1d68af89d7b3af458b52ad90d22bf2955c05d16014a7653189a681a3034429a4fff89063ffa7fec4831ff94a369458615253a16aa945c4830c2216a2927cb1f19f22ac2913cb251626158455b51d795e22b6c1d38f56a2930b8c63b4fa79c8a2a02701d149040d194e1d38ad884ef0b8c57440cb96da37cc70180cb08aa114c13b88490c2a3e9c2d5427796da37cc0658f1f010633bc2238e0306e64abc37f40cb9c061bfc5b68df3244e09dc32991d70c9e3dec94f847d0c22032c775522784ee380c95586fe8ca7380c32986fe9a1f02ac01c465384ee2db46f983731bde4aac8eb8455088e4ab4957863284ef2db46f98373251609dc3088cef0b5e4a7c687841f0ca601949274d0f8c9e4a42329c41f00ca115422b8d7302d2417c009928d0ca604cc512c35513c109de5b68df3251609dc22a9291083e32b4032924f0b5d09de13b8e03109109de5b68df32516380c1b9862319de16bc94f9227088e107c512806500ce1eb46b982df1a1e09dc16486cb8d961ff295bc72905821cba065c6770f4a4a943958263019614d295ad2b50efa2b9c67d8afca56b2be467d8ae2a5671ea4712529d81021edc94e52b182c601ea8b5c2fb22d54abe8c286771bde18944158c630e560af453352ad8cee37bc2a98c050c423e248a6872b0dba098c54352ab8cee37bc650841f195a019c3978f1f04da42da418c831231a)) (q (ReplayFast.packedGroup 6 0x1cb28c5d2d9020a462c998509f82ce0bfc84f8c3307161884137800c9b5319fc17e8da8a6930bfc84f41cb80aa214c4a081ca8f1f1e3c21486be83972e0427881caa68f0f041df8eeaa68b2e0427881cd0c8d4d0e02d896aa68343dc892520d84ce48328dec67d090a46f299fc03f049d4cce178905126654cf6046808f07bd3bb60068eeca677130c35f53398e9211f427c85d309794cde27c84bca33f4ccc6ef919ea66b24e42785333870a0e0c0af932c972320345c849cb8cfa272a998c5530aaa10d42188103254a0c1a997c21d0f222632996c26900d14cae2e384bca65300d401986c2a59b040c9669150a0432edc8924d338af64082065c6df07fe34cc0655327851e41aa992c103086200f2991cb57199e2d7a898c067226147268e48b6ea507033429c5241a6464c928e4cb6d25161be492092830ce21d3c35b874f26464722992c211176e3bd2991c29b0e9e19c4107800708fa42da941d24115fe1be494183cd075a01744ea89d91ac6217c5b38b6d25161b7c56882d70f9a1f4c39984e923920e3400383d907ba174c25e83410692071423c92f3156e2124107830f0b1204d407a896aa64308445db881aa5071be492086df250547268e4881aa63f2bf45c48ae6a4bb18542d5524196da4974618839d02be1be43a783cd0e661b7c5ac8b611012199492082f707120e1412883a50e22369498ec99b13a9490693d9240a63316c40c68eb6a62b037c7ae53138b062de2987c0f500714c262ae8b7516f2289a979c2ef0d6e0c54339867525194ba633386bea5b3156c966c44f0aa947be06a91eea59705742d552c9973225aa963c25719694a2e35480caa4ff208c40f90eb0efa49c293ecbb1173949ee9878b6ea47748ec5e0526186fa11fc2d8525d8df22db442485c9121549161e083bf001d48c617e838b05920594007405b85fe016a904c90b04222eda8f7d0f70a71114e178816708a62f028dec43107f9449e2d585a902be11e4034510b96c634a45b4509f82ce2f047d483850b6243dc8308199095a17aa5c2cb8500fd3d8e17b8f62a0cb47846e750618b8e4982810c5c50a651f868a887e09ff33ea487b4cf388fe004248cc06720c920c692d925c8fc30dcc2ad44538b6212b482883779a7e0e2415f827486e719cc33a8038867b2d643478b60822f032c37a8116836b46bc5a941178196045c1bb85b306e60ffc36f833d230a3fe45b685c90b9e06d48e5927e883f00440b285b0867b032c1bb8b6d0de647220dac6ef01970cf42298835067a114c08b80cb06ee12dc0da841f23961bf465685b10b9217545db8017002a35e42d9837307fe1b7c3f0905f02d2020c04092eb05ba09e400388d70ffa0a8417081ff106224643ff92f3162d2466418921719fa1a5c4bd8bf3117e48c448c8ebc90634ba45a947e181960ddc25b81b51af23572229c1b5067a114c41b86fe88a7032c0da8cad06ee12dc20f8117067a16c42e485d5002a11546bc84470b660ffc36f84530aa605a45ba80830fc24bac7b247e1819606d46568377096e107c08b833d0b6200542ea845302d202042e4844708aa154c5db8d790b66296c5ba92f9083e005c1ff86df19fa09e484f80070fc207fc8934453836a1bfc06581b5195a0ddc25b841f022e0cf42d88165176e0e6c229844706e61f644189060867b032c0da811716da0cf441e9016867b33cc0658377096e06d45b686fd083e005c00a8d79195a045c1b986df202e16c42e5905f02d2020c04092eb046e200c5b8833d247133ce0658377096e06d45b686fd23d6107c2298d79195a111c08b837307fe1b7c80b85b10b96059403492030f5e139c00882610f5e47fc67e8b7119e60f34810898913561b0410a82c9059649f43e68b4c9fff4c5411b41b5836a10449654f77875a3aea392cac3163e2c8456d821f23a506d637d8f770df21ab434f837706e62db45db839b036a1c9490141b586e60ddc5b68bb7022e06d42d28f7708221be408b83730b62059c96c82fd106601fc03e87b29eef1bec7bb4ffda0a20bc49614f778df247bc1bb4dc19582087c56c40cb9b82103c0654dc186ee12dc87b853106e6260e79c82f1051e4c4a418c26124f50c1e01e80390ab106d62d88dc11f520bfc91441179eee0ddc2d185a10bda12dc1b983ff0dbe3ff408b861f0c3a18840da8455088e1bec37a85571af23e249758831242e1ff417783070a564ba48d587ff242e0c1c67e83cd25d2408498889d311fa3454348898d0e6a2b3410f8ae4906320c45e78bb690631b7c966452b96ba2b545b28aed1606486c5e28d88860f2b3c5ab8ae7043e46da0dac1170c3e183c1bb85a306e614ac87b840f01963ea46e082ff241d045e7bb8117106a045c31286231eee20f47fe83770b4212dc2d983ff0dbe06d42f58063032e06649458d7923d6107c37a8011256e2d4467e91ff0d22260c4328a3b06a62c5459391a519e906d608b837721ee0dcc2d181b5081e20c20dacfa91b820bfc92241179ffa3ddc1bb85a30bda12dc2d9837307fe1b7c08b8bb70baa17242e78fff194a005c1fa928b08aa115c37a926b187a485c13c81b505ba001c40187fd05420c1c17781ff027646948de930912322dac54e8a6116522c5c56a8b03258e2bb248cccfd25d246ac2f492f4822f3ff47bb8377096e4a2c48c8ca52216107c6bc86f524d6) (ReplayFast.packedGroup 6 0x265c42f9201109e1a4c4c682eb0e22101411f800b06ca05f296acb4516a243445b48b010d562b4c9d392d4a6d700349b553b9959e2b9c9b788f51b114ede0ff80b924494ed66258d88a763238c4614f7d9efa2b0a9d3c34f14c60bbc96887fd20b619f4687539d9dba41ea94bd29715dd4e5e594878716414dce5878787162d493623a85a8a1a31bf43554fb596020b8c575488585c6197427f88b70ff23dd45d88407080a1afc3608dbf085208945e4888517011aae3558b6c98d716a486885b08d574e9c19e937327624a2c36f8c6b270a3ed486a92d9263243c49af86aa9f6b4e149ce8ad110722bfc5b08b67276649347da8f971ace0bbc8789319067d493627184df09b216a42d891150baa417c0b48d73002633261a6905a98d72b449b993a7067a4ec441c8aff16c24a2c5b386df19924ecc9cb8c6b27524ddc2d585a908fe49348ee84d309b61ff488a86a124394ece5ac8ae926e22f1490d53b1a74e4a2c3388b6d0e9e490435b52b18ede4ac42d553af874a20ca9d6c7cd275726544d453a9a72e4e6477553a7a6e61bfa74fce9f16494e6e3b2820d0d6d4d7e5db881504221ada355c5a90b564d7c9cd82ef0d554e9657e8cd7157d4da626f84888d57206c61886ab26d14e8e29c91ef186230ec40d53a196ae4e7e5738d89159d4dd65aa8ae51b122b329b4c189062d35a659f81d3156531ae5db87650baa174c9cb939918d60b7440c939526ea49346b44cc9867a36d49b48cc90b5616a496c939f1b024e6a664c33d26d236d42e985d525b2417c2d8939f1b0233229cfcdb52732040c1998cf3179600e29cec5cf26ed4e6e96c905f0162019486c843109114e4e58e8b231d3a2c7c3ba8b22a3db2c2c9c98b0c9b03020c8f64cc9a5b233242bb8d81020d4e661e48832a6d34da46da5397879620ca9cac083002a11fc0b485b0a7271dd474e53918536062c034538f88fa16a2080d2d9271e04047c4538fa37a00e496c538da3aa4e2e23e8728a7130d3408453879e4612229c2c08301021eca86ac4e321a94c660588d810b6212b42d551158b1e4452752c76f123212143b793191d4938163328e04a707120c4e353759d361adc9ba82a0940f120c50343a3884e2f22148cb8f05220e8a9b7d1d126de2b9a8cdc47d23354e063d9883299934b64939905f086233229bfc4bb0b514dc69b88b58a6fb0f1c9a4807aa6f712b42d8537995de37047138ad8a6ef16ac8ee8538a6eb19d413c534189064d029b9cfed06794dc66c48ae8a6df0b8c481536d81da3d729b5c00f0022255a7fcc5a31ff131ae635801119914da630f81bd25b14d9e1e28da900f9362e0b38d8b00b547be03191eea6cb03dc01c42a79762358c3c0898d054e1f320d2c7810f7a06945c05363834207529b0c9d311ee1ee2433c8671b494d7e2d592d90162408a9aec26900b54d6e1288bdea6b3059c03f51c9932e2f7a19ed1c9067a1bfa9abc9971d394d561ff86949bd7057c6f58896a6a711d423c8440a6a30bbc73b907d1cde187431089cca683271c9a050dfa1be43da9a7c8c9040d4d3627487d2a69709c40fe534596d24b145804191831e06441894db79b6e47e219ec33d16dd4d0e2c19066a30f39fc8c38b9a992f108434d474b8e96325a699c21303e207b469947dd8fba206a99cc2fd07114cc615f8384a59309841c14e3f85c638fa7cac0111f294af600980d6a4db342497d4dbd901236f28a2c1d30181427603f84889d4b005c33e9144992f11f464b4d33912e2dce23e872e912f0bc484e8068867b1f745688b5923921b7c08b8b6d1d4a2d84404878716e62bfc936881f13b2217c19e85cf103614cc699838d0b062d0c55b83491de10cf65b0880916b21e1c40f89d31a2a0cf447e8ad11ade087c5748219043a085457f8b4f16264be44278b1310121e1c40f89d712ea274c60589d5152a296450a87bb051a210c5a192bd1f8a32d442d88771cfe225c72a82eb10aa101421285250396030295ecb43257a2c4a936d26d0b9e34cc7a191b4a4db2bfc5688b4f16262d645b087870cba2a5452c8a1500f2017457489d313aa276447e8d15051a217c427833d199e463c266821510862d0c8da85ff20fa2e0455b885306920e447784b7396da2dcc2e7890a96e72d647528b610f0e20245b68ad123921b7c5b98d6f103e085410e821f13a6275c57488fd1a2a25d419e8b13169e213c3dd884316862c4c54a8a59142a242c2d98bb704f649b495ecb750aca4af2936cfc50c82214c261918b92764d125b9d1c916b23a945b0878716da2d3c568807915d20bdc2f691c910860e6448591b50ba62edc2ea87fd25b2342407e80d716e6260a752cb6d022e4ce475285cf23a93a9658991c916b22db48c5811726722b449368aff1c12274c4eb8843000e475447b8975168616cc5db87d91b123a9457492c91a4a2ada964c2ef069a0c4c18880c5051e4b22936cb6d022e4ce400391d5176e1f641348ea517324d0a8c5c117108646d48c585cf1e85462e5a78b1325f217b442191b5022e46f45a185ff0bfa17e499c8ad1152a296436f926d15fe47545db87d91d4a25ac9988ae92316040c227855aa663203432e821f1b1201e417188f511f21e444818bb11106140c34d892b085549b6810839b04d2016c4b58dbb05fa3a94936838902ca3fc2936c3c1077e3bac241879524da))))) (q (q (q (ReplayFast.packedGroup 6 0x2304171834f15d542368468b44a4730b8c48188f50f7142368468b5aa417096c4f9508da4024232791cfb906260c547919390a4030d9460b508da3d616445808a1914ba2a6458a8b5116e22c9c8e292490cba47cc2af84ff1c12274c4e889d7181631e446088ef12ea38cc3e1854105c60ba41758fc501b2109c2148aeb11ae2fdc42b8855058622b443b83d31dde0e3c0ce836f04a6220a835c5ab25a23ee6056818901ad286e5ad8a1b06ca4234403855312324384825834f1b6e10c46508fb90fbe1f6c25985eb032e496c80c906b03e21cac5a88b7115a61b8c91c51f595aa395c55e508d8aea286a7cfc2e10fee2e965d2831294373e7c1b2908d180e2c048d28b1514362dc2846cf9f06a60d944034f9f900a16345808f9f1232438417783130622065c06b801304253e7e58a8b710aba163450dcaeb164e471455c82e314351aae59d8b47158e2cfc8468ade86cb1aac1b281010b9e200429a85ab0a66062408b89eb25b904063558365106a04027bfc01526d216c2080c6ab0df604027abc10320b51a76945869c834b3dfc28f41019f3e3d5c3558365108220fc36f81a515f22c345ae8b4915c62b2c40682e3077247d408093c116a947d65ae8b3d0ffe2a245268a09163e470c8f884ff0abe274c4eb8c0b11aa31e446089751c66242467c86610cc603ac428886d05ae0d0c7e2803f004a093a7cfc6ab06ca20fc0d28b569eaf06945a48b5d0d560d9441f8b5715f221045658f57274e470c5aa83cd0e6a3e6a0d2c6ab06ca20fc36f920b1f3e47d442081a525b215d4635855307ee136c24480650ba6417c2d551f596d647b61e691f49f3f482c355836510823d5c60d93229eaf0bbc355834f0ffa480496c8c6b03e20fec3934c1b907e44c4177834f19fa485c36f93c3277e47b450e8a61153a2d4c5948ad51d7a46e458b8b4716ca3e7c39a87ff03fe369c7ab8311135a02e400388fd181623046728c1b09220bac2e08405001547b641f858d05de0d3c67e86df00ba274c4e889d518f234544cb8d630d7e1b04210821517ee03649e291ed15822b1c4848ac2a3db036436f82d719ae1f4c39984e9022e116c09283131032001c25e84650e6a47b49c9890916754f165878b2112122cfa9dfd3c320f607fc9df53c395e22c0c57b8abf15ea2bec2fc82d70e6a371a9dfd3bf15aa2b045648acd00ba1ffc39a89d311fa2fc29dfd217277e2d4c93a8b3b155e46ec02e53bf9f3e0eb49df8b3f27831cd476c4f9f962e2d943ff87351b4e3e7c5f853bf875a01744ea89d91ac6217c66b911727731cd455953238d560d94905883f0dbe2bf45b58b1116be0f3402e89d318f23454991868f042a10845fb93b9277b15d42a953b981b22c8c48492f390822d02905c6ab06ca20fc080884124164e9c0d2c1a516064b5e57b8abf259e2b5a0d2d29d034a4b5c56087ff15914b5e8d787ff162e4b3c56c529d96762d1c56392cf15bd069636f8e49235e069488c877d1efa01e456d511985ae28745308aed25be36241a1838f072223e447b8d63054e244c88c8d709efb1df42fc8f9a9c932b545648f7d157a20343be805d0cba39220d2d1af034a2ca49678adaa35f2d4c8d78ae124a72034171821f19770d0c68e41a58e661b7c32e87410e7e494c10f8d891c860d0c1d388f511f223ec47b838d072231645d889751226206c62d8c71265232ec68f933d0b66214c8dc84cf0349494e32e8aed15b227b45368a31101a1df41d6805d0bf213fc2af90c31a5e274c4eb8219084e31e44608975121202947e28b94a4172bf45b58b11169a20343ff865d274e4ee21b2c36516b51a761a7869d1acd3d5e1a7921d20f533ae1d28cea8e4b1c945e28f56a397302c29050d196d21df45b84f91969a1df45a94beb89761dc21b2c3650df61aaa350c9971c0918be33a862e86cb1a841b286ab21a216047c891cb253a1d9c08b91ef27764c4c2998537008617340669253071a2fac905916297d74e5427e845b012e0fdc3fe85b117d635cc9c28832a53b1b7c531929d022e105c2078771053e0a7468689a6a53b298c2c093bb262614cc29b80430b9a03348b18a57248e272c170883308421dcc5808b5115a62ae4575865d068e0e9c4a35163807a01fc79e4f9186ca1a8436f8f9125ad44c61e6877516c93e468688f91022e105c2078771053e0a74686929c9f2343449de86aa8d430d94355834f05de3e44945869d226243dc40085328d3b1a8434e92f29f230bbc355834f06ca43449df91cb0ffa4e9c3b38d09022e47bc8b1868103ee07c45fb8f91244a0f2c0698108a2c70bbc3fe939507f6458c63588d6a77f4e9c3b38117277b211c9ddc5c50afa14ca1b2c6ab0df60d92910c00f24414c7e3388d66a3eb2d7c5678ae723ea4c7a9cecbf711ae08541d2923f17394e1e1798beea5ab042c05b4365a3960d92900c34f2739472e355857525b2154c6db8c6b086a10c43fe88030e4e19fc9c3920a8e4f343c4f041018d5615d42a98431086a36dc96c91cb274e298c3fe8c6b020208e468787210e4e0f3c16482df052b0a5414b831686cb1aac1b2883d16a243445b48b7123e62b4c90091ff16c6492476c5201a1a22dc435593a725c10d968f590d10dbe2c0458a8b2709fe2b4c96a921516d22d8c3ba91ff16a2197454c8a5d14320b5c66b89ad135626d447e8d151182) (q (ReplayFast.packedGroup 6 0x23ec47b8c19114a244c719811f02f60f6c88b8f50884721dc73c842310a90cae1b28ea506550ef65ae852b0dca2b52195c3bd18224d4c2d593911d8a02c41b987fd065637da9a9cc11077a02cc42086c506ca4f741a782ef0b5616a46b38fb90952489418986a7000e4d4c82453dd81662104362858b27ba4f9458153dd8b1602cc42092170d8a3ddc9ee91f113a6276463c885f1ca24fa458d8aa927d7445c56153e98b161b140598841242e3ddc9ee91f113a631e472889d910be4fa442091e715bd4fa647b8cc5156236245504de7902e379c00353e79f7216aa728d1a523a22c8c55a91c11ca14f768d28b29162e2d7450e8a6115762d945a38ebd16d62bb40e9866505c633141a288f511f623dc48188a511c625d4489800919f20f6c1ef851d017e17ec1c782cf279130461de8c110b563ee4968939098230ef4608834f05de16ac2d487fd1f720fec34081f1062930460598841234a162c67e92170d8a4f741e693e500ba274c4e888f727be4dbc6088ae1155e331458e4c1180ba274c4ea92f518f213fc608536f969a1ffc9b753e5a34a2bd457891cd15fa2a9456b8afb0bf2370c8414c119822470c9f1d24f15c530466b186e11ee630429f0cb1b15b62aa41a28ef0982334544dd80350dc21ffc47e8c1118f213fc214842711820b8c17482eb15462b944288cb30e6a0a9c5c053df960a2a9c6628ad8a7bb2d4c5948b1716062aec75e8aed0ffe0b8c7d88cc4a7b712bc3b543bd86ca3a941de53bf86a620645db82ef100e0c44189820b024e416a9dec7ff19c93a961a98c46877b02cc40a8819176e21043628365077a084435986b90ff60c4418b8043100a3ee42d884a919de221626d8460877b02cc5db85b310821b142c58365110a277c75283cd077a47b657c91ab95ee2b5c03c8abe877b3a941e692171eee01744ec885f077a46ac8f68b3d25032ac4905d117159547b602e89d31a2a482c02e89d910be27444cb89d31a2a33f413d928123d9482e9058b3aa503445c564920b937610849de51ed91fa2a8c4f28a2915662abc17180790e6a1ffc5ef86e11182482c34943bd879a01744eb897513a623dc4e88cfd168228445488b5716222d3455a8b5f15ce1ffc2b281d305c60d1475384c50c8a0c841de85fd174d3a965ae8dc516d5221640c85d50b66210444293c323da3a9457c51ed879a46948f693bf25014f0e1a782ef0ffa0c4c68480d6a77f485c7bb805d13a6274447b8d15132e4c9458f89f914f228f464f8b2115b62aa458e898d13761cd474e82e3068a088c19180e101ba089469e84c907ce2e0a992c05d13ae25d44e98d1518f223dc9929393a7262b7a992c4ff0bf224241558e450c8a150412484eb03a60e8e5588aa3155e1b841d1898ca50346945848b05154e2c3c2fc9079210547b65a08ab5238241e402e48859082469467e8bb704f6485c5a98b29162e2d745818a1d14c22a7455d8b65168e3af45b591310dc21cd44428aed069e4efa442c7ff110a17ec66351af8aea15549928552a1630d44623504f96d647b45ab4f25a35e2b22752caf715fa1b849e14dc596a61b842954a1ba3562c5a362c83f0165162e41a80b2860f371458240b386ca286c2c580b3212215cc41e8421100e1554422834101b20d3c18386711b6e1ff2183cb71079a0c1c02e89d311ee395c575430795f22bf456b8abf0766087c37286c48167413c2c58a1b06ca412c40285550aa602cc80f8c6b1d5236dc21a8bed19dd02ce8278805069e162c50d8365107602cc5808b712502346479240b39d4a155433887470ffa1acc05981ef060d413e2c58df714353c965ad8d379a6e2baa665c50b1995355e107904e97df12dc3584725963e2c8c56186e50e49162e1b28bef16022d6c41e8b71108a434402e89d311ee34dc575834f05de162c4038f230caa16aa69bcd8915a5162e2c58d3697df286c5808b5b162a2d14593855f09fe2fbc5b891c5249238244e988f718f2150421384291e4a355c5754f2594360d3c17780931e4642c26abc4ff1532297450c82e31e4a355c55c83411e752fbe50d836510762fba9ecc21f11f2218c1234bef96d22d145938b0117de2bac9e993d7874e33149eac8f71226445c56953d3a4522ae29e8c78117014f3e47b88c10cca4dd29e6d2b715061cba858d0b10b554f2e72e8c6ca4530d4c79d4bef869e0bbc79d8bef1e464c7c91453c99c3e192a9e3cd81106548a62d585b1123212b42f590e10eda065c18987fb05ea48a435853c18ce61ac29dac3a715454e4e6628aac9d0316cc7404c4b98963312991cb7116d2434495189ba9437286c1b2932316e221142c3908d100d4c8e41e8a1a998b0b8c1a28cc4a0d7108427484589437286c5808b5b168a2da4835834f06a62bac5698ab9074e48069da9116a0d72d4458a8b01143647ac1b288070aba163455c9201264641ac5755323868a0e9c1718b5b168a074c5b48a9914322c9c27f8bbb01ca23d447d88f7183222944898e33023e3e1c1ed817b1ea301041c78f50a0d70bbc8358f23216316c448c84ad21c242c42f54a1b9076286a91bc2e31f623622846c34f25c1286e4238b5b2646423450d8b510cba2c041a78aeb15a61b8c6c4821f11f22ec42d586c3084248da9c8c57514f61552991d08d16b647ac5808b1516a22dc459391c50cba47cc27f8e0913a6) (ReplayFast.packedGroup 6 0x286454c8a5d16e22bac5698e091dae0d0c89189d2874702cc2f683a3149a2cf45868a0915122c7c57c855f09fe307c5ab9023194a2d746c883ad1c12274c4eb89d911ee31e44ba885f1212150480d8fc501b2235c57180ed01d62b2c1a191071f96389c1c7821b0845307e41f8b5a874702cc2f683a315e22bbc57a8c1f27222bf49ee8ca5160636443be890d11ae085406c890912aa31e45d889d318e21b0440f92ab15ee1b7c7a89216983f2bc45778af50abe29c44f891cd016617b456b939115fa4f74581877d0766209c4e98c791a2a24242a08429084e2f2455f86e50d81306e39a93ee874702cc2f693f320fe307c6528d910746306c5948b23121a38243be821513a6345436086e51585306e0598c1f194a364483f8df919760d3c48688d7046e004c0fb81f31956294c0678127100e211c34e90db183532ee5a08b6b11ae20341d68c6d0a5703644e98c7912110e8e9f9907f183e02cc2f683a316522b6c406927f13a623dc6c48ac287474fcc60f80b30bda0e8c5a38adf158e439c40682e319750e8e05993f320fe307c27f94031eee17b42c8855f07461bec7a892170a560ef4898927f1dae274c4e889d713b223dc63c899712ea217c9ba89091eda15047d3901b0492109c6e29229146e46748f34dc585d60ba442a8b9b12663f149638cb88a572dac9cf8d1924fd0e8e05993f320fe307ca018f771bf232942f68f25280a1ffc7248dc507460d4c7be87330a561fec33f867d13c2031452f4f7d8dc23df488c452ba4d64e321d1c55f09fe0e8c2958aba9b8b37148988ed900f22b92a02cb6b101a49fc9b789d0a80741fc4238c1f906a307aa00c0df1ce54ffe55793fb15c14ff637087350eea20442af84ff1a5e335c21389ad136623f44608975109e1a4c1758fc500494fee67c8d0b1989307e05986250c4641fc2f68c1f164e2d147d08b6909fe157c1e4890d11ae2b4c10a80d90dca15144aa8bb1173a2d8c9fcd31f274d492644980c0983f2c9c5a28a9914ba3e845b48aeb09fe157c1518ad318071b9416b8d89068623e447d88f710c62ec447189131806270465b8c1ea0ff02cc41d883f194a36449fc88d701b22c9c5a28b7124921f0c406907ea7f317b45b893f595d62b4c7158d191b114fce05985ed2736329458b8e0913a62c5441f8d9127e62c2c37d93f527ef0d3c4868d57046d4fd647b922927bd4fce6528d9116222c5c1d685ed1a5a4fcc10a890ca7e72c5c1d68b110bda4fc66e08d2ca7df1b846d389871a3d4fb674e884f08d9066e5a9874f16c905760ae819aa7d319745a853e590822c02811c83516b5335666a9022a7c32aec67c8aec8d43119435053dd906a2c029d1c835164d4e6e41a8b14a7271dd45875391907e2c029b3c4b509f91426284842718ed4d7e4e8805ca6a720e45b750398a0240e27c3c3431f0d002e371800aa473203491c51f1903a47c289ec10522793b6639a8ed8a207004c881506f901641ba4f9c01313e54d469af93a2a5df0bfc97752918b9e4a428acc3c922b145be0e0916e9adf20246b750d78df2435a90dc6e5243544c63dd913081ff0bec07f50ab85f642aa8cec32301da03ac8ce40278dc6009a81cc01f2071072e72281ca801740bc0054e63901e398a6f5cdeb00d14c4640e93109db7199476d4ed990123b626c9c58d1b253e7e3f58f9ea2c700dc8b15103a20605ba7abc2f317993b5e2148ed69beb40bc6fa49f385f63d5a153c6e1054d008601089f290630bbc41852ef8ff64bba1bbc2f106ed4a469488f4ea2b31eb48ac51c78cf6471a8b7c08122dd406e2af901a9f470bc47d149458cd22512997c6e3265d38ce3ff8e329307019c4c152dd8a624b728c7c665231d432600b90c8a11316d484450d38c3e434a85dc56321753f0e1ab8fc29c4308cc7105325869a4d42927c7a926cd44c635d9130a48f491c3b74ce18cf63382850c66f214143b625d90ec9c2f19fc70b4f7786ae3dda813c6752735120604284809c6b19bc71a429f87e6409a02bc29f00ad474e4298cb5170225145cd4f499e92102a8e1ceb31106080c42a4ec3811a023c1f04c118e9e3b0a501c5fb13f3073432249458f02088436047898f02280c36046c58efe2e022c5c789044a474a195c5f91b7902ce1b280b30d8a0cac420858b1ea215d42aa880718d6412c2548cad08c5162e1b28ea506ca02cc1958f511822162c36291a526a625144fc8af915ea2bc48e68aa515ae1df42fc8dc3217927e68d2880d1eee0e8c8f88b0d163e470c57189d309fe31e4927494586ca02cc1958f51274d0e8e3be880d234a01747bb89d313aa276447b8d151ac6217c9ef83a313f229e451e8b1b15b6327c58e93e105c636fc74b87ff0cba0e3c1c8894511810e8e3be805d13b2217c4eb897513a6275499288f7272631e427f8f6d1a2a23dc3be880d0bf2242480d85c11c8a15041248429084e0e8c0e98cc51966037c57087ff0cba1b8446082e91eba215416782a710ee0a2c1ee5353a34a2d0457e8a1114aa2d5c58891d116462ad48e08b4d101a19740e98e090ffe274c4eb8c0b18f223044ba8e330a820ba417586491b32109c428805898230d94059832b1ea23a946084f518ce21d3c92086b29823162c55d832b0d8a2dac75e91b9168e2c5c5948b53274e14ae3ff81d3153a28745818ebb15da33141a280e511ea))) (q (ReplayFast.packedGroup 6 0xe8a269c58719090ad615a884116b50ad64208b270166184c26993e90569134e4068b70856b0ad427f91eb0166184c2f68635108a0e8c70489d313aa23046b182eb05d2286452e8b5116d2434499186e10852109c4288ad312760b5c6d387d30e7e13ba1d1c0b30c262dc215ac8411629094e40682e31c7104061d18aff16b2040419e82530cba19945a78b611ea22db2129cb2516de0cf48da8b59162613fc4068b75075a38244e889d311ee31e42a084d305de10845a1890901b2275c4ba8fc513b2217c605859116da094c42482b50cea33245ba8b43156e163c02181d31ba10ad63ac86b321ae4c82129c42711de2c4c27f8a59152a28545a792f91c66240c17582e91736215465a88ab071e3bbc1b7827d04a60f740e68f5c82030e8c5ac81010cb619743328b4f16c22db4101c74f24823d4494586b682030e8c5ba8b4315fe2d6452c8a95142a2c94589859116da20dc5b38203056a2b4408085ed1a0e20bc41582a30d420d3455b85e916c219c43a78363271917a637284ff10221dd42f48d2f01c6037c214842717023d74483825b1ea6464465c46a185de296454a8a150672036498f85e916c104061d18b1315fe2dd45b6883704060ad456881011ea22d84408888b069a010c1a6858f16c20bbc41b8b6716b2221435083091036226e35287fc8d431dd43728de710360c5c3998fb919ae16b435089aa910b0bbc41b85d30baa2edc40c8211262e0c5c0568f7f0b624ea4254888491170bbc6ab905b111603d41b987fc911741ec5358211176e16aa2f4c77505ae1b9427f8d2f0a8a109c4aa8c791ac62ec44b88cd70fa6463c7a98fc5093e1ce465a8e1f173607341d5814911150ad65a18b67164a13fc57f8b5914b22a5457482b506ca17b468382a318062b4215acaff1ea22d845688b590dca4eca101c3a316262bfc5ba8b6d106e2d0c5928b4f16ee080c4088b61056a17b42fb85fb0bd22d9c27f8aff16b2296454a8a1515d22b449b88e4311ea23e41c8838f18322ec47198d1f10a64f4231bc1d3068a33144798008856b0e8c5b6820315fe20445b08837056a0bbc44d85e9874620dc5bb8b73069a163c02185e8856b0e8c5898b2515fe2dd45b6883716ce2d0c10184ff056a2b421b1c5a1176e205495942b595d20e9c5ac8a59152a0b5c9b88e431806087c47c83630f020ad2101c3a316262bfc5b6883716ee4be459282030bda04046b28d61069a163c02186370bd317a42d9876f02022a222f4c0430746163c0808b4f16862c9458985e90ede2a267cc844109b616a22f4c04305de175440a88190bd20c5c98b8fb91e2e16c42418cd88bd307fc99385e917320ffc7cc8fb708c518de5688b7725f22d3c5a18b6716ea2d645898b610eea1cd431b8da71eca26cc1ff8975151135861d18b13164a2d0c5ba883725f217b46b28aff1ac22dce5b98dc51bda374a6e2c2ef176e205440c8311264e082c5cc928c96e70bbc91289e106264c9c33f8007102e2dca6b0cb250bf617dc5bb92f9169e2d9c58984ff16b2296454a8a150b222d843ba87350c6e3d942028ad11b8a369c45b89ad05d634547398b9c8c6f1cd45ac8775164a17ec2fb8a59152a28542e086370f9626b44d588fd1816345474f89971ac21a4c5ce82eb17be101428d82ad2385371639a8775177a266c1538ecf27d9359627f8cbb95fe2ba417187f9176a134e9b88ad084070e8c5898aff16ea2db441b8b7725f22d3c5b38b4316b2296454a8a15164a080c57482ef1976134c44dc82f0c46341c37f889b069a163c02187fd19b319f404b8f9891370bbc19c8efd14ae1c9a269c3a316b22bfc5a18b7516262db441b8b77164a285454a8a5916ce2d3c97c820315d232ec27f810109a60d3455b858f00862b440e982d719b20bac174889b0b661dbc7cc8421088215042718959275e37c244dc4ff1136191467a897107fe31e46b2845e99b3230c63b897508423742269cae905de4be458984d31b8a16cc66c881b06221d5c6fcca63042537b653192b09ba747742d54dc595fe0ba41758a59142a2c4c44d8f9f000e20649c7489b89fe250c60c8c5d12de3a8c2a08a030c8a109c0e9889a99b34e3c00344d389fe230c63b88e312ea108475180d906760ce416183cb12a637b426984e91ba6190265dcb13164a2a5452c8b67169e4be45b093fd15a1080e27f82e3118622dc2848c7710ca238c4ba8bbd176210a47198ea31f8a03b40758bc923a626343a0878117e2080c7ae4c1f8ce23c72544cb7516860d3455b858f0086074c23184e90c95282667588228847302c29143a3816617b41d187f30846293459e8b0d14122a2458f8af90abe307c5ab9023194a2d746c88e0913a6275c4ec88f718f225d442f89090a82406c7e280d907da235c57180eb1596441c7e58855071e21da655c6631fa2215465a88ab071e3bbc66c442387461974332842315ee2bec37d8f511601108e1d186650cba1fd43f987e70fda02cc2f68423195632946c8884719761bec7a891cf16422cfc5b292ad13a631e448480d911ae4f3a65dcca51b2217b45858b1d16a62cec70489d318f2242406c88d71e4932ae41a80b30bda2c9c32d93e9162a359c5a287f30abe2bac9fd93d28847197405985ed107632946c8883f162a2d4437b8b2727ee1f9c3fa87f30fda108c5a38adf24a62b1a211cf770abe) (q (ReplayFast.packedGroup 6 0x265c48485410e22029421381e705d922d65a28b5119fa46fc27f8a1916e2471454c8b6324223b5c40f8e550e7a1cec4e989d113ae31e44cb8975121215047e280a5084e21dc65a88b5125e079c65c41b5836a20d458a81b5106a2da483480f308a606d441a91ff19fa2d445ad919195d62d8c3ba93ef15a541a608081b505e20d3c8409069230307dc3fe5069820206d41e188d701b20d3c840821501e6114c41a82f113c208dc0558081058a042489681270bda201c36f8b69230241a45ad51818abe2d12834c4ff0a8a255493e8b629fcb1dd45b14a1b85ce21520dac847036a114c0798cfd02020bc41cc8fe50e9641a44858a1b0e6644665ae8b6b15da2b5489893eea0d3004c2ea8bb704164b0a50dc453036a04041cc8fe51dfa03cc50d874b0ffe005c0098cfd05e2242c3998da1258607fc10581ed112e4f6c83184b9096a0e948f183d520d202144e9844111fa1a4c36f84590b1a41227f2c1b502020e641a78a3e836b06d44234bbd861e0e220dac0f308a6040417883991fca342434083f906fe05940af92c3264e084c8318067053a0e9448585b3129244640da83d50e963bf404287ff09fa2ef44f080b919ca250c60a8bf320d22d745b58b6515da486c56a50698bf2184a5ded04b100a0fee4018460836b114c079810105e23f94684839906fe057c961932720c60e944a48213053a242c2d185b303fe059434083f907f61ebc1a7905b25a24f0c1df80d91f1202e49df84e70dbe13a40da494996162c4458b8b0f1db22b020dad11920d247044a487ff03692526672894312922ef489f8b5d16a62d9439a8bf0a27f317460a83cd1afe4f1288cc55f237241fe59d8b41167e3b64563506989fe3a8c4a88c79183225c429186410ffe2cea77ecb3d253a2d023a5cb49169a2d4c56486e523ed184e1e6882686ff0bc41bb838900ce018c9938ffc81e704041bf8613107603ca309c2f10cfe09c483f91990f2a003c0b283890e964142079c37f107e04041788fe50c26362c652837f02020bc4229883f1fca4e9c30987bb23d603cc8348d8b02ce0f54006923b1f520e1426b805705b61bf43f140f39b1617b40b382f1033a03cc6f181c11e12469482885a70172124483b85b31dfa2c526c5c1671b1637ac2d84efd89fe3bf45d08ce5006a133c4a18c1918ba25bc9f08fa727c61e4443f893909e20aac5a24ba189fe2e8286bcb5b16a22dc4569807915d53bf66728943182a3bf2079c0c501e602da83fc79704de466277ecefd15d5184e52b861300fa4b921bfc453020241fc41a837ea0ff04047f2867d0cfe33744234d7ba64e084c14d805a99bb0bc41cc8d7b26ba377c01d807d00f600e466e4d3384e2004c178839920c60e240af89eb258649bc6994deb88fa41425eac77117d62f526bdcbb712161d546f544f98eb636aa229c1011a8235ec7f284f90df6114a7fdc77520fd114e33a867302023edc891845306a64464033891920ee2f0426e848888a719d4339810105e246041889053018a0e5422984191c161ae425a904889f33f9433a8d7b020213e46a08fb72246084408082f102ce114c1bb8625061e02dc914810a9fcb35740804df180ca018c3b64d7b820213e46a082f1069e0f0c84088d71af619cc33a83731a1e059c4c18fe5071535ee65881008ebb19c4178820f269513e60808fb705e23fec86b86f71be248a427c8d7b0cea448c0b391191f521d741088919072a429415c923aa24719d433989a6a2330bc422981671c1e0ddc18580b69af70bc48918d7b002e083c5d9806524b60e5c0af88971a7e09ac1ea80830912478a6bdd1231af64462891c06304222eca88cd05100d2057c1bb44f9a4523fec86b86f702023edc6ab911900ce35ec339841909f24124705845300794466178905120a60c4c1088fb906ed35ee3ad86b1095635ea6f8c6f702020bc41a78d57196219cc6f8911904221a9c021905b14d60dcc1bb845320a2382c27c845ca233414c6afc75b0832357a6f8c6f7069e355c65882f11be2416a86bc1011f6e211a85ec2d71b8d41fe372921b2047261c66b4d7b882612dc6bd4ffb820235061788bec88e719c43a8847d256e4bac6a0926b08e616c40b392ec9fdf0bc482890530626084406780689f6f0bc41cc88351efe3edc5e188150ba617545db92092586414c0b3805b100630f413092790d712f0e1cc890b18621d8c3b2815f112e30f47d1826b17860f527dbcf7f07320bc41a7869d1aae0c449048c3102be3e8a7bfc6710e9e482435b81170d653df62d283869ec7024c8d2463f8b660f641ef838d0c7e321c40d41f992a600447c490351ec607e27b6cfa904e93c961d782cf07bd3c7617b83369dfb2dc48e290bc9d9f024c5764e49884e4ba271cd13f023d37c607a83729bdb08745c04dd38dee307a6e8cb411b8b20fc5a24d65a7362c5a6b0c7cd19b60f8266cc0e910a933262e081cf839e1912623c1cd0c91300e3a08e1e973335c43e5877515992dce16787cc86ff0dfc4428fa115130f1c4794885910a0bfc0b38fee91e705948d0888b810218949be841f890a107a442c7a904de493c33e84850e610dfe3118ffb09061e9c5c585b112322fac1bf872c8d4324645f5461389061e5452b8be100fd17a637e8c46856b0ad49f243a38686017a15ac2b510822d6c1d1834f09a50e8e05985ed27ea) (ReplayFast.packedGroup 6 0x4bc483b8ff107aa2f8415f89a70cfa1cc238fc2f124de19fc33e89a702ce362c30886151f423fc415f8d33227d11ce338847324de1d4c830889704de1c7c97883d483f7048c0fd923f07324b8a0fdc12301e621040fd840c92fb1994388440da37e2d6c5b88b6915a62bac5b1897d1a2e486a0fdc4732665048e079858710820d3c0fd8c8502460e949d383d796e22d445b48ad31db22d8a091c0f30b0e0d3c4038c8510820bc419b8339247e41441ca85c709ee01dc1eb831501ea048c7e686111f424a64939840d08f21d9c995526fa3c249bc1ea90610c2a4492939c2f704de295c1c58167183601f2938c6730cea01f2935c4ff14254976628807ca4a719cc33a807e98a30bfc628524f843e1df445a523f85e234fc1c1815f02ce4c9c9614ffd853a3ff2918cbc104d60984893807ca43f19c41348eb70e5d48268f386b1095e01a2900c3cd1041479e35a829d0d6125f61e6897c91e70204041841e83f7059417b83c11f52418492e40f381e607ec30f80b30aea49cc2aa8435086220d441d901f11e63e241e288851b6a4d247cb803905fa421480b91ff19fa346c8f1cb5116b646445b44d1b9a36420402188031d5123ce0418b9f078e23cc9c2512b8ce6359a6afc06500c61dc2506ca0d14a22a34440476d940a29245428880897712ec3b64039807a00e42ad4d1b81fa0d4468d8e6e83f7357c05985ed03f620fc89591e2a39f473c5b851bda37a2bd28f1cb5b16e247cc8e7cdff13a623dc69b51bd95be36245634d379a6e2c026afc1fb0dfa03cc2ba883f100e44ac178904b06a61ff46af8f99086a10c483490e985e21ff460d803d02ce362c31090e9001a02dc185913e9abf0d4c17885750ce218bc33989cb241e18743108167001a44fc82883091abd421633a9084a27f4cc41c451378aaa154c07b843106e64214708512b81e615d40fd8f0f8dfa301a6f5d079104534ce6f5872c977b0bc43fe8d33069e27cc83d81f1193e19cc96893271f722ef277ecd17199d3b7607b8556986720fc5b84c1b85fa3c3a4e5c5530aaa30cc21a8c1a8d3b074c55c41fb83f61a744e5912b1dfa3b745818ebb16ba2dac5768ad524022aea76ec69d2256272c02180f303f602cc310861d0bda3edc4e989d911ee217c6cb8edd0efa46ac40683ad2332324c21085750aae12c408390cd194e004c40189e0a2571a740fd912b16e22dac89b83bca257272c021869d01e607ec05986210c3a17b47db89d313aa275c4ec88f71a2a358c4ba885f1b2e3b742ba8df70df60d044238f5122560eb49ba9379096210847be8c4f0dca2a8487387c98aca074c32487c907bd12c6230845f096213f2895c77d15de42d457a82a3227d3b7659e92af2501272e34e81fb01e615e44e58b0316ba2c5c5b58aed15aa4b7c1de8353245236241a186e505ae087c1c68a63100e2d4c47a88f90ffe197462c88631762032c3618247237a10840ff92a72255272e07985790d3a07ec05985ed1f6e274c47b922906a6201c4e58d97a7422bf24e5c6df1f6e276442f89d1132e274c68a88f711fa365c3be91ab101a470c1d691990ffe26ec696865d006a272c9ba873517be3b6476e8bf103be095c01082529397298c4e551c3a52e4fc45854d97a55e2b2c5718af906860b5c72b83df01b207146cb49cb8efa46ac8cc87ff1376197421080cb0aae272c9b2519995c2362456451378ce2080a7dbd2b51c5644a4413469d81e615d47db82ef069e41ec34e87fd13e64b440f89136a27f27c451a8abf154a1b9416b8cd7222e074c2b28cc90fa62a2c845c3b71c3d3ede2ba93249e3b3c745fb469d869e1a744034f1d939a235a60dca7b17ab16c484585aa83f7211c5ea80f31f6e49b42ba81fa86ff0e946d241fb97aa3edc67e80f306fe07ec78e85ed0c42041c2ab84210e96306c84fc3cd0c26274c4ea8d151ac640ac849d0d716a93c762aa8c3314f6041c2d885ab0106422a0fdc37f1f6e2f543d780f305ee32c40fd909f077e424c2a880f3213e010c6588f1d10063e62849cde103ee0cfa7ccc45f07ea3e6278ec3bf1e3a0af483142df969235bc5a542978e66205c84941fb99620bdc2a983f91c2207dc0fd8435248a48c41c1829705bd427e30e8621243d3df691f868e86ff2f547db80f306fe427a60dcb5d16d62bb456a8b652262306a1bfc35305e20e647be831106fe084c2d1829d1215435e5ab8acb217b1cd46d3509f8aa610c470883531efb0e6451f4f378c9231946de46138c2649c43098dbd26013b765728ae7217a2af2619c5530aaa0fdc53d85b097ab03cc1788a6317da1ff452b8cdd134e427c0b38d8b1866188479b800d1fe209bc02d9051072a11f45ea872c9a670bdc76e80fd06a239bc30e924520b5346e4e6833a993f00e401d833a97473df490148b59a362082229d327070506d65d18ce4811302246de40f381e64e8c0798b2701e62c7c0da8b21272e2ca45828101107e3edc5918b1d193e1ffc97a87350732202433282f1069e4e7418880d903fe1a4c4bd8995227e2f7c1d2825120c506d60798101164e06d46ae867d19b906d67bf883f0cfe34ca079c1b5107e2c540da883b08a606d441f80f3116a41a65b8921121ad22d60da883f01e6114c8f5810106ae2d6c18d8591168a33f42af88b5237e13fc50c8b71238a29745b192111caa0cac4e989d118f2)))) (q (q (ReplayFast.packedGroup 6 0x29dc9d381829a133eb42584a778b02321437d841b224229dc8f1488b94d60cfa0c1c50b02460bbc1a787fd1a12060c0fb888a9f27188c3128010911708dc1628ef320b6294c4194183869e0bbc5fb8f93066d048e41d88350306222c091861f0ada272c89b916c824720d40c1888b107620f42c0812322d9222e4428c1b111625a47d041238df6106c85791e30c46494c0b385b10952048a4b4c6230f4e120c9a085b10cfa4d620ebc00d002200da0c9c1d7031e064a445c0831115060e285818306ca20ec41a883d12d215b45f4880701b20d045808b69168a2bac55c82e3074e4f541914b798ce242ba4b4c83b106a20f42e1cb0116d22d145758ab927ae2c9a0c1c1830a17161483380d306a6437c2c2835316f2045c4034183907a20d42f6861f0a2216445808b4515d62ae459381d30ac633149fd863711f6142c4ba86451e06060c2e180c3113225a28f1c5811e42106c85785cd012e13f422c516da3fe33f48f14a078f46281a70ec75307ee2ef262bcc5713c1253e5788aef239a2b5c5098aa488e71e94398443b807a00ec03e8d330db619dc3da42c195fa389c573422f81e606641178625078e461497b8165078e020417882ba845f066441d819901e60b04117831b05ee253c21d84730c4607e41a79134929f0f0c33d8da3046244cc84088030dad10ee7e6916c845f03cc37a81990876188c30f85ed058203cc117916d05fe059c006913f0f5a0f141c68c51106a0af436d84211a0646945b48b2715a62d145758ab905ae27144a78e1c845f19ec17e800f240a1eb4117516d833210ec31180f31b1620ac87d4d8b8f5a01f42198a4688770b040cc80f314be11cc37a843a832306440eb447381e6066452f801302ce2f0400685b1090611d441a847294bf0f14853443b81e610ec33d8199001e1eac537443b85820664079843b0cf219dc337803d006e01fc6c58ca108ba138625984fc887734cc21d8bdd214e004221dc7ab08761b52160c83d033303cc0cc8d5d0cf219ec33b82c102ca070494642c1a4e61384160883f01e61bc46ae86770cf619e43fd819914be18747d4800d077e45b252fc633194a297c26b84e502ce48ec15d891905b62dfc02b87e289c349cc160883f01e61bc46ae86770cf61fec0cc8fa902ce1384042879d194a44fc94c86db139a497294cc5510a9a02dc1858806a51719bc21c85751f32155c4038129008549ce42282c181e61bd416044e187aa0aea160c0f303324a6416084e125150b060798d5d0cde19dc33d867903320b0404284d700fe49cc91d42c18582273483686da85830b0487d86db00fa497615e8c508583484c160925ca53303cc0cc8d5d0ca2193433786770cf619e42c38807253200f483b8e952557412c231529988c2116401b8cad20ed4a36040807b05fe0aea945c4390c654a069938388a4fb0ecc5754f6d89c2139436a42bb9eda0e2a15bc2bb056e1b5a93cc2bd05821b5a0ccc199108a03cc6ae86770332210433d867924f2353c4d35279833221040798d5d0cee19bc33d867900fe4d241d283d6a0c341845884eab84d21d34395437b9d562d4a0ccc0f306f620fc6ae867b0cee3ea40b38bc11a9e16c448c808508ea06626a7c1671a9e2f0291fcb150bd72d142af8b2688e724640ccc5eb04ea066402d437b86f611cc079867b0cf201fc0b385b109b612a4337927317812e165e680f288e711cc91f80f306f6021404183d504622e12937c4df09b63382930c265071148fe239837b25f61ff4930807e9a9f4dec6a7437b86f6211a7e6c6f501e52f765de89cd17ba1b5a1bdc0f30dea03cc1bd866f0cee19ec33c923f0ba632847e6437b88e603cc97b837aa0db0b1c3da437d90120df21c0c77710121cd432f837d8e1e4c746bf437ba5f61ff4658837d0b5616c42ea837b246a0fdc83682c705861b721bdc37b0702436c03d8ff088e711cc41f934901e635747d4c6790cf6269a699c03b007a1b625c2c6f51b3d1c7e21b90dc88e703cc69984730ff619e433d807f02ce4d245e08fa9176d11ce6998085010611cc07986f5086e29bc26c926f0e3e4d245c2801724e7328486e4b85a02e2e1238fd26f01e634cc04286f50e3e367a937cd3301e61bd43a985a8a4872dc457583b307ad34ce69988469be71b6436a82c50f6934ce23980f31a6619e433d8677247e174c6f984fd1a9e00f486e523f81e619dc33d8679178216a491e803d09524372699c0f31a662e8c65887fd25de1bd4891c433219141b63da8fe8a0c31ddc5874ec99d922d1a7fec3b3116934ce0798bd10dea34ca117c6d7045e07cc97f90fa9f9b13f46a7803d006e11726c5cbc10b5248f401e8037095211725d1c5d3221a2edc2ea89eb04d22e8a699c7fd0b5216ac69992ee97a31ff48108bd10eae206a1c0c9eb070134ce1fb8165177b1b647cb86d488e711cc423475389be136c36a471f8ba64434658906c88e703cc7bf86ed0cde11cc5db91e708224bbc3fe447388e616ac0af8c310d62421491e44738e9e3bd492186b081e702cc41e80f2856b16c40b3837d24a61ff2091c4db08b102ce07981230c1e02cc2b985552122210442282f1086a2ef497187fd17da4c64891412381e6048c15a41fb9f720e22091c0f3108a03cc09181fb08e62104206447381e62104239871f0ea641443b8806326ba3ff23a9c5c708fa) (q (ReplayFast.packedGroup 6 0x1c54079422d869e0bbc89a412f8c3e00b41168101078a04bc0ec8b76825f08b430f802d02020f1409781d985e21ff40ec90f0825f17b45ac802d0c3e2dd45928b1309fe2d9c5b087750cca34bc2108101078a173462c92f9169e1cd482a869316da0ffc0ff812e83b3059c61e884a825f0f141788623005a0e6461e81d9141649b4188881b02be035c097812d26ce116a116cb670e2a2d3c11686e715a11c5631286230fd908b6016861f0e2a2bfc5b08b67169e1cd432f8b1324322c9427f881116862a5452c8b750bda28ac5748d6710e6485406c8ad1013615144a88c7918b225c442786930d223f141164a2b89fe2a5452c82e3118622fc7ba88e312ea25ec25084051d463f1434980eb004a2b42439c2ef1f591fb633786ef177a1e7e21991828e2b0f14178884b187a059c91d46378dca2b422e6c77509fe1994697842708522a5450a895113123a8c5ce80d9042a2f244398ae8845b101401241d9976e168c5e7415d810202148c2867717b904ce9a788de824741342d8403b879208b417c833e805b173488d803b024604cc20b81d9005a2db400985cf25620572016c1230266105c207803b16da048c2e791d5000e4d0c4f5802d01aa0bcc78883550625076609984170076048c31286371096057606685cf23aa001c81f81d902ba27aa31bc1231a0e00ec099840f14c601f220fcab91c1e2c021bcc05721dd05a65ad93e90d7d04ce87f837900762e343b785ab23de4a0c0b4813326ee298c03d4133824604ca0b4c081110a05a21bcc41f0076173c7f18379253e11f48f789eb23a900ee88d812300761fb431b841b082e1e7c5b6463782461fb401d863724aa471a31bc1230c6e0bbc3fe90f30e2a173c9414637824600ec6c39309164a4c4c55b87ed15fe2d0c5748b6d1fc602e431b479fa5ba173c2d585a90f3e28aa8e3c5ab20864dda85ac6ef0cde479a826c4db07ee2f52821d38524111fb609187ed083647bc4508b6c99e7083c82148a18b9e30c448547ed8076048c6798b6d082e41441ff812316c22d3c5b3873516860bc493785cf121616a49a1923d26060a4c14e904d252a33bc55b87ed250e0e0c1a0916509b62ba405c83a5164a289c8e38e0b16ee228444f8c5917261a443f58bba99e7048c01d8b6d02464c4c55b8b61169e2d9c39a8b4305e2173c2d5839912163d0c7f187ed0b524a0c3f78165095e4f6c1498b25261202e4574846519e64da477583451c160e0c4b584db1142227c1d291c7132e2e4c5dd8b590fe238127fbc3c525911fbe9188ff68077048c3f792550836187c091930900762db2705c1d3068a00226b9c66f0ff900ee30f8ee30b06106c9418a5323de14e405c86250c464d44618882f0ff619d43399271121600ec19f90b48e2b048c42547138e261c523f7c12324aa1fbc74a8417081e048c312918d251a4b745b68a2ba3aa36843b58d73250d1fbe09192552626048c55b861f2612341c5928b43250614cc29c8a2b0fde4a7c2548e0b24b91fbe0918b6116ce2d643ba85390172187c989928314a62adc5a7873516da0bc40918d07078a187c59285ed20c6094415e833f03a62ba41a280091142227c4cb8c5d12fa1fbc67c4a2b81721eb48798a2b0ffa08cc1788ae90c6e2bfa946c6250c4641dc4b5826b221a2db2943d1d5000e43ba705c3f71c151286250849b0c8149ce21983fca4df196c3fe525d8dfe412291dc7fd242b19e433d807ca41306e44194a8995123baa8cfc1630b61458e2e7875725f9142633385089f270d3419c4379905620bc2e78625110a48ec60d8f93127e1ff48cf85a70eaa1cb42d783791035446e41c841e8fdb173c2d485ab02be1fb41e19062841b19d410686b297af30c4034881b05361aca3f6c37917ae206a135c2fd001e09ac90283828307187c042843f226e45440c147138fda1c4a6f8c66f0ea633bc3588df1241143fe2e7841e9ff319e433d807a9c1f2c9c6c5ccc515d51aa6354811698d748544cb8b6916c63a745a845cd82463fb2224c0cd24a5107e0918b6c83271eac775413382ca3baa091c1230266187c6c3413382461bd409986770f422ebc36a86d7086607d46ad803a8267107c09189db0dea31ac09987ab226e43fc1968832826731ac09185810dea20d441d841f107a276c2e6840f25ba2f544b48d8b02c600340c987ad2236429c1d289cd0db611240998b6918972d145758b2715a62c046258ab89b17160437a8f571b1531ae09186f51076107c41e89db0c46189441590fb0b9a103c635807d0cf62f340fa86d698d7160437a89db0b9a4b7429a85a3180e356c3fd80b71a06383a2e6c5810a66173427e92aa883f160409186f5107a20ec97b841f18d6297c7fc87ab21fe44b411a4ff99a9e362e6c5840f006e00f42584d8b8a6617348b184fd08661162635c41f02464bdc2c086f50c461894417882b21f6362c17f81671ff24634299496998d612245ea806520bd107e0918baf0f4219dc60d888505fe25a45078f93083d42d681a89b91f2a257431b90b4a4a70bc479c8395051e0e228f1c3f7148d3fa6040883303722f542d880170cf20fdc7f4513d968a2bac5938ad316022ae41d38c4b9896445a89bc7ab278d437e33c87fc9f5b0f249434a7785f22f320c1d08719e649bc84e41238246060c30f8be922ca46bc8d6913d1219060e091883b107a) (ReplayFast.packedGroup 6 0x13fc28d8b81110621bc46689811226245460588d5051a08ac4298e85007e02fc672498182fa2212464c2d70e6a20441e588330ee6335c4d589b5132e217c5ef8887156e445c1ad89c4910f0bbc464451b9c66260442741498cbe13fc2fd81cd07be244c48b88fd12ea213c348869314063f14202851b004a0bac0a480e981d2221a6bbcd6d03e9232607c8f928f3f00d40189001147907e61ef817d0ef642520fac83716ce2ba45e78b6103262bfc4088ae9074e0b8c0168b1316862a5452c812f02ba20dc89b81f91dd62dd416e8ad105ae23240fa89ad135626d447b88ef10be35f419183d907be085406c838d038a428441681c3027a05641b88c3104a2206c5db8211054107d657f866f03ea1bbc3cf86d88fdf1f4c3e886df0e661ac43598419042235da0facad105ae2ba41d38215046a07d40f58e2711ea23dc60c891307b2445c31f838d156e0c5c05c80cf0fde1482464c2d7074e0574775819d0d061dcc3bd87792142220c10a823510de232471381dd11f223dc431891307b2445c1c78209007e0912169c73905a61f32432c87f173603ac80447ef98623ab20fcc83716ce00b497c8193025e44dc35d8b7502ba285452c8a9516863bac5898b2516c22ba45a78aff033a13fc171865f0e6a204446188651c662f3c17184ff102223044cc88c311c621943fc885f176a0e9c19181f901d61c44387825904b638543f784d18bee3cc20fcc2e3074e13fc6ed84d10fdd064e097815d03260c6c89683c30f5608b40fc419382ba064c1e38f97105a44427cbc2f107323574879867b1af6282c1888e0f818a0d52625ccf707bd251e5b3862394862b421fbc66f1ab9064e097883302ba064c116c165187905760ae812f045a00b479480f2845b00b40ae80f3025e429c117883510760f241d28c4b16d105765b68623025e20dc0ae8b2501020214116939907921ea43d68f9706ca42ac8438e0f095233bc1fb8c1301fa4122116c15d164a08b43d48db5128e19c43a791e0928f0574592822d025e188c41b802d0102251c8268c990aa612a4656857724b9413641b815d164a188c57f822d128e40fe5bb8b4f08422b445ac8ae926e2087c47c8bb10d35251e3d48db5058610e4631422d8c462bfc57483a705c604bc41b8b6702ba2c94040808516c208b45ac86650eea297c4b48c130aaa10842bb8ab7068a2b44372894694bf005452f422d8102021485387ad08720b0c609822d12d13eb65d88f5ba4362b4272dc66f2145383e0428969007601f26bbcbb723a9341e57a83a715bd31f65db912694bf10c486c4a2b8bf631f20aecb6d0a7a0574016862302011fbe61a8a2b17011c56177833727120cfa311c12f05e20e64311463b895245e2311c7ef1fee2eda0aec02d0a7a1eb409790a70586020452f822d21424be438a84ff07920afc1d2883716ea0a8c5a1815d0bf617dc50a8a59152a2bfc5b38ae9169e2e04171863b01363b343118b61102222fc4a1890f1c6628ac5e7c34315a118ee2fb85fb0546296454a888310de2e0404287ad058642845a783c915d2285415f83a50102485403e8bdd0dbe2b4416b8343179e24444d583df02fa18ec7ad8884979f0d0c16b8a59142a13fc60c8e331456244c17988d511ee07f466281ff267d28ae0bd888486d30e3c1ec827d06d1221699e8cf710a60e3c1ec4625871e214a116c0150cf208b436e415d96861c5429e812f214e0f2416188370f5a297c0168b7521424be457f8b6715d22d3c0ae842118c61b6c5b092510dbe204439a8a2a82bb429c1e48ae914be2bfc17187ad058620dc8508b4f16ce00b497c84ff057e0a8c2a0895512b231e46b1885f12e23f143128b610cee057439586df102a2f3c56846259022197c63b46238cee1cac86d8815259508b61fb9086825f188c312812f1f4220d4116461f8dda19bc5de422d9a0e04be097822d0c3e00b407986770f5208cc4fb48618062218230fc12f045a00b407988351076221430f8b6916022bac1d38c4b9a06312a116c02d0c3e04bc442822d0201331e0218f9886c71d3c60886a90d6d08b67f68b6d025e19dc3d48b67045a1b7c93c8ad10e561d3c521422d805a187c5b3812f168619dc5ba8d67005a2c4c30f8b2509fe221457f86770bda2ba4116896d1352243c7e28ad1110a2bfc3d482a306c62f3e52c8a1505ae3f2c1a18cb7071e4e3470f8d76845b31745c98b2515d215041d3842118c6085472d8ad0825f04bc41d822c8e2b00b4589422d9fda04be097822d0b9b20d45b4422d8c3e04bc01680f30b9a1c5411785ed045a340c8d2939b27ba2f3c58e86e715852f3e27f87ed0dce4ffa3f6caa127f62af238ac12f0b9a00b411780f30c3e17b438a8b11168247445918b5f169a2bf42af87ff0cbe08b46818ae7198e2ad238ac12f0e2a20d45b14715805a04bc079861f0e2a04bc01680f30c3e08bc3f6822d0bda340c70793a309fe4ffc51b87ad054621cc39a865f0ffe13fc40883a705c64fec62288b7154227945148aad122626b414682d7196e05f45e74e0fa39a2bd44f88a7115e22bdc55f8ad7129e2a9451b87ff0cbe1cd416b895112b231e40e98d4d18b2217c4b883e11e06170434982890725311627f88f718f223041908f310cb631125e7ce1f1ae12e3657a855f15e121ce41a8aea8fdb00b49cd812e8e2b340c8d245cd805a))) (q (q (ReplayFast.packedGroup 6 0x2f0a16ac02d0b9e21243279161252210748c686a902be2f5a0accb670c462d3c27180ff0c1e4be42f6802d142a29645898b6116de2ba493d8b250cbe1cd4434880909763b6427f8dc713a627442628903080a0b5447e815889c7138c5b6802d2522193c42444e381fe2db430a86110b8a00b48b0864f1d2a46347bd9077081e105c977910d0f62206c149829d0706481c93b44bb8cbe1cd48d9886881ff2124016c02d107a03fa23fc2110d65107e008922086671ea49cc41f59a220c520c1ce491ce5058e008800d001e257a0aec1d507bd05666fa82e5119504be16b821b1e0a0f7a091c66f230503fe8ec802c80730e3412d836a805b00b4097803901e608bc09191850f4219dc92380ff230630b207fc02d007208bc0ae812f01e6048c8c287a101fe20ec0ac8fc70cee1bd436b85ab12321a84543872a82b319dc43284831bde4dfc5034123805a00e407981230dda20ec337815d02c63c5c81687ab02b1058e016803901e604bc41d812302ba058c0acc1590cde1bb45378be30c3d0566016803901e603fc09186ed1be219bc09785a90b62246425d815917de01a20b1c02d045e44dc0794123805a00e4079812f1e52060c41680ff007220ec091802d045e03cc0979017203e07d40b142b5964e362c55c41f5810607d44b4909717a907d621990dc82c700e441d812f005a03fc80f90170306048c041822f01e607d45ea81631eae01ea0fac7730dea20ec219867907fa1164232858d18d623d420f41838072048c097818283af496c961418390660f2c041802d1fd203ca091c12301fe00e401680f302ba04bc41d882d0dea43ec80b901f0e3d048e01c802d045e03cc0ae812f106620ec3d58be3001a003c0eb86f50c76421a07fc835007101ce4718546807300e45b6405b9cb2030201cc05b00e603fc01c8483086a434a01cc0ff00b601cc0ae812f1dd6048c1e58db5020a304c218803882473bac0918c1321a606f424280391b69048e09183651ea22bfc41b903f02473bac8c281bd0872304a07fc05b005a01cc0ae812f01fe020c41b90d51b6a2a240c18365086a304c64c915b066603f423f896b1796010c31d40ff80e605740978eeb024636d441b87b303ea04143698c131b4603fc78d41f5825e01cc0ae8eeb024636d441b87b316ce1dcc5b0805b168607d45a784391826434c07d8a7b19de16ac85a8bb683eb2ba40ce8aff102200b45898a59142a248c21c8ab71826434c2b2834503a6036453d84650b563a742d98bb7133226744cf827b114625d442f811b0c963c948a3405b80e60574097805b16da0f0c896802d03ea0ad426f84e30b5216c46098bb701fa3ee44c142b585ee44b477588e1045b1b4c803405b96da01cc0ae812f03ea20dc116908514560ad46098a6708ea11fc886909d1a1e016c0b3925304e9299e15a80830b62059c86c4a2ba10a04bc0ae883703ea3bac6a78ddb02ca25ac2d88c7d19de42d2116c1f51746304c1168a671dd628ac53d90cd0b6216ac23a9253176d08b61e3822c974707d45d184351bb52e8e21f843d1dd605945ea4b8b8cde1bac36a4183810610fc0c1847519312a2686a8d811b690ad627184db056a36d2533d26d21b128ae21f89818aee154a390c3ff0a4100e69318a630e42467c01c492381f63aba391d1bd167910de5868c731615048e0de81b90246304a039c02d00e61c8c08087a10cee248c24193830e622a1c21b86dc924701cc391812f005a04040ae8677230a3bac923926283271e040c948f383e608d2432d1850f4219dc1e58a668e4701cc0ae812f005a07d454487a709062f845c585b11232057c0b38069124625aa0fac8651dd623cc1e3872303e9248e33e919a90cb1e9c432472382ca4684491807b0e463142491cba317a121962418b8b20422054134872c8b1721dc65a885510ca03ac7c5407380e62db20a4c67b13c101ce016815d00e60524080812f225a20dc9c283c30b15238689688370f651c560be917c8b170e648318c3d02be059c38a931703e60766147827480e701cc41b8b6680e72ba45e7812f02ba052401681010f76376c5ac8ae916c201cc4c48f5a80e712fc016810116b22c945ba8c19132e01cc7d6895480e700b458984ff16b22d0c51586370eea0d5c332802d16262d0c54a8a59142a16440ec88f91ac62ec46bb8b9d0b163924441885d00e62e04491893511c23a147d28cb90fca3ab47a48cf483b31dd433281d90fca1fac4c08321043e2b424c0c2f1152a29642c883a5075e418c61e829710ba09440b3890b126a32e45db83e3177107663dd8357005a2c4c5a18a9514b228547568b4f03b20e944c081730b8230c4672890b01722edc1088a0a93031dd47c982e705ca30d44c88d1510be26b46bb89811d821cdc167839307b13e4e3ba919d064200040018e49044a3b0468a89ad1aed3ab63ba86650e6a4fbc5684ddb8f6607d477544d1885213426bbc2d50e721f3261ace49174e2e724c0cf73186a1f343e5817f19ed07d61e38832832708944c64149906e2d9c0fa8193005a2dd45928b611aee0522464ce1f0fa505260168b1315fe2d0c54a8a59142a0c6c09786bb02ba4be45a7862315a2232477584bf0f564ebc115814906820d2455b8981000e2064926498185de0c4c06290f31acd08ae39a88110ef6096466b93ab17bd052639a82d70292) (ReplayFast.packedGroup 6 0x2f4c5574cdf9af634322a7c54f0aea3d82312c3910c49153e41d883f108a47142a749dd96e217cc59b454f8a9e20fc7b08575164d153e68187d7107e276c3788f610aba20ec2a788451b1647ac55c8b4515d62c540e982ef0c8a25c46058c7919ca3cc405c8421244a0c4c66f89dc9b1714f455c8d8b168931966328c809e470e9469f4f0595be2ab46628af49c432ae46c58aea8d9b19ec7fc921500fe43ea2a7c6cd069e276c68188450d9a0d3c41f8bb9045e20ec17786f1180e1f5c7828a530a9e1884710833a9e0b21142d986cd069e0bbc41f8bb9045e3c8c2d54ebd837a243262bc9e10156315a529c2ef069e32946c8890d11ae08c4393801514a5362e5b891c521763c6c64046cd907616cc75e883f108a1bc47828f6106820d4c6c58ab915a62bac36689bd2066349c0668bcd1c211b365b881d30766471459386cd0ac6039485d8c6d121e227c4e983df023e23dc12183269e37274c47b8c791b993bde33c8ef69e0b160475e4dcd9b9a1ee277bc3f11fad3af641d8e85907e284e3788a1318be21147428ebd1dcf2ee455c8aeb162a2dc459b81d30aca17cc6a88c909d7b1bc45098c5f137a08bc75e91bf1dce274c5758b71190217b47944ee791ee2ae45758b7116020d147ec8e569d7b1bc4744867714c6356c01e4ebb9a062aa2509c83f1426340c55c4a13942608bc41f90b9108a2ee44088e291b1604348d281d30c8a25b460a8ebb1652320456d4ebb821a46946a68aea9d6f33e463c89d32005284e41f8a129d5f2c743ff8b049d5b16d46a64e59a7f62b640e993fb15da2b747e185b51aa1284e72c8d031d0a284c55c4e85908a2d12509cdb5164e2dc458a91f30bf231b44e98c7914262baa72cc83f24bd381e58d84ff161137d62fc8c6d18023cc26f8c6031e6137be75e802d1021376e1c4838303723fc26d7c2350db520466d78811160936d675d8f77225136ae7139257064d34ce1d98adc8faf2114699820f1d321d1c3ac86f11aae0d3c1a0883b0fae46fc72d82151df219bc5b88d5d16023ddc6d58e2715d536ae47b89d3238a37fa699c66f0de234cc00a8db5205a34cc3eb8daa9b6b34cc3788db49b5f20446d74db5886636d26e2caa91a462c6a6dccf771c4d36d63378fd5171534ce378866f1ab634ca0aac2f502aa48b26d5c66f0de236e26c5c8451b89353e8f98c1b237d344685c8b7121a2207a64cd051082e3fd2644cadf0be62b7263ec90f182a244c47b8dff1cfa438a635cafd15ee26ec57c4c5180ba44a44104c359012202c5984c1385fa49825f1c3f90ff92f5e6b7922f21852f4e072856318e9061639f818497a308440344285a7f62bb213ec4b31e41073e2dc81ce81d3130c31e8c790b7216dc5ef8e0503c609f41f5859310a621dc70f892910aa10ac77380e883bf2fc43e681df050a08f47014bcf9dee2c4a5d4cb41167a2cac5d48d4b168d2f0e5858b2d0b6a2cea5dccb37168a16d458a4ba38c2e44ba544c66d120525ae4b58b5f0d06340c9d34a6f81722782515cfbd01a6281e40c8007133f105c29d496b959e28ac2c682ef06a2316440386df16d2197c503896b0d261a543ff83ff16223ef406988190a7525ae515858d05de0d4440386df16d220d434188f1101e267c32f81ff040a0c444b58491000d28ae5158a678b9a2daa515c7011455267e2dc85070bde267a515c80b0bde27446819304940f0d3c17786830e0247fc39d873d0a0e17bc407865f11e220d44b585b9133f38642cc8afd027a0e641c4899da64e0c424b5c34f05de203c5088a910e0232d443b8d0316d617bc5088a5515224c141e691b716ae274c4ec82150432087468a833706761e3c72483a501b221fc42a81cd029606b24b4c6df2161257e9db852492932c5c94b894892331d4c24448e1896e179222ec43308221172465c069186236aa45ec7fb07f918ce58a8b27166e16d4644462d8c5a00b431948a596ce2d645ce8b6090cb00b419e471f90221c7c29148118a0213fc58c47c596662d0463a8b228e3f16d459b42cd859a0ea47ac46d38cde1bbc358413b81aa0d4c2c290f50275187e1a1821f17a6347a309c501167117ee4208b708bef2bb455d834503a6039454e8a61107e2dac309861f160633149fd88fb11ee17dc2fd88a51226047c79291172281187e41f8b6b1576074c1cc81990b9e206c30f86a1100a2b547a091170d5302e448988a302351a86178831320a6035414e80688c3f06641cc85cf103612e42c085328c2720fc1d28ebb05e2418c61e83990332057c2e788a1103627ac149876b264e12e418888050a6517163eb881a89c700b457944bb905620b40e142d58ce23adc35b8211041e42dc2568068834700b430f41a18346068419141598bda00b40ac8b6116de2ba45b38b590c26274c68a8f5a82b32d9c5b681590cde1aec2f6802d05aa12ec90b85c5142a296454a8b1316c22dbc574927b15fe1ddc70382e313a627444ea89d911ee31e44cb8d6310be212431a860f0c2218545928eeb09fe284c15184e3116a0c8c07580ed0d421f9c56882d702fa1fbc09787c509821c3a350c2e30eee22d475382530cda216442b88cf117a08a40aec2d702fa057230fc61d087237ca2e2c02d0bda2d845b78ae915fe1ddc70389d513b2358c42f88490c9a2b4466b8fdd1f95138e5e78ae88977056401688490c9a)) (q (ReplayFast.packedGroup 6 0x2fa421085ed213e44620ebc83f106a210407c82f107322054498901d03ae366c2f185e1051e099402183111f2e00341a788050fe61ff404183f91e79075e0eb81ed051e00344a987b712af19cc3fe4953801a035c0348313203212dc40193c09263173c0cc47b780c6065c80c40f985e20e641a98313019e40f411780c503660c440f6828f106a03e43f9808104ea27ac006867d00d2020c41f847b0e521edc2c68c25264d1fce178816b227e0f5469f400d80fe01f403d800c83670bc41cc893081f320d4178839906a60c4c06280cf207a08bc188831b12a603e4767932681f30bc41cc83530626033c188903d045e03144a98841106a06cc71487f301f24c9a4a9c2f10732418c1c483c102d503e6178839906a60c4c06280cf207a08bc1888fef041e08446188c9f121619cc20984ad0d621bb482d80f902d634fc5bf83a51aa61ca23f9d22913aa358c4208353073240f4117883505e20c4418981b31c5220fc06787f317222d0459d89530b66242c39989eb1d92369c5634953845e2cac4e888f11022254a3f9c39910820d4c0d9883f207a08bc3f98b33164625ac5a647f393a6302c1a98399207a08bc42082f1062606cc40888351c5202e43f9895d1016255a4aecb07165a2c642af93bc8fe727546b1884105e20e641a98313019e40f411785b31786242c39989eb0fe62cc43bb8da715891fce1a98399207a25a42f982f107320d4c18980cf0fe616cc2da890b0e6627ac5878dc712b70b5c56047f3901617cc178839906a60c4441a88410fe632044ad9003074a4c9c831495b901617cc4ad81b31a06352c58f495b9a063d220d9c57918be06cc07e8d948fe70bc41cc83530626031418881ff045e274c47e89570fd21fcc2808811161615e43498a3f0ffa032c33e8e1092af274447882f107320d4c18889538b3204f4940493785e20e64188831313c64c9c06a8931a226418a228c56d08721bd46c3843b9c4612c20b1c34f13b504e662f8579036603f42288558826f17cc70440cb9b962c2a043c4a10a3d00f63ba9074806f203c7b5401b8eaa4e2a00cc9eb10350046775800d801a2dec7ca400fa00a180c72f400d8022003c00689fb001e00340088139003225940b1895b0efa319431a862d12ca003400780110272058c043895b137217e409b803d006e006c40f86df13a612c447e8c790b1a337c065895d19f240d20b1c6f50875006e63289b912ca17e431a862d0d76021c40f89d311fa032c68a801a819731944dc8139001e0044006803d006e1fa43f984ff0a0e26dc498858109621bec4ab8fa101963d3a043c011001e00344058809101a269c4988163126e03cc2e791632249006e63289b91c9217e4007800d002204dc043801b1f12254c40f8ed713a631e42a28c970d822f244d84cdf9f12254c5fb4c978c6a31944dc8139026e003c008800d007a00dc7c489530cba4dac37d84b10b1a257467c89b197ee26c2632c5750022319253fc0e521763804484493f8bde353220fc5011a26324209bc137083e3bac09cc011001e00347e941378f763bac2ae800f0022003401e8037026e200c5bd84b0826f0044007800d027204dc4d88c9f127e3e8209bc011001e003477581391392255c4ed895b1dda04dc4ae8a7f259e259253fc1391dd6003c008800d007a3e2441e8bf91f2a158c4dc413782721574008800f001a00dc7c480d3026d13ee47b891307bd04e6775855d001e0044006803d006e3e244db8c971372157c2b08f9512ba13ec00c8cdf0272071478e8d03206a03cc41e8eed05ae29fc4b283430c06202c1d98c811cba0f7a66fc00f001a004477589b7192e26e42b0835312b906c630181b089f71bf427d4c9780221574632c00d001e38425bdc8411f41284e2bd85d91dc51bc6031826921b50b5616a830101e6284c42343019dce2d1216ac2d5108e1bc47b08c65060214d216acb5b15d62b4c10f8b451fe215b455c81d3068a337c64b8b7b0ce22fb481982d5082a28ba5bdc56d081a1bdc5bd4c9796b615b45a89069192e0bc460d8a571d12269c0668537096e349a66fcb7107661fc48df91f31a9e0c8417888f717da295c48989a707b60e3466f4b7ba15e19cc33a841b16f6269a64bcad30dc62bac10f91cf1a6e17b447c911f1762325a744c56d20a2306c66f89a698cb2d147f88ab90b662dc457580431b0e10e469585ed1d1213a48df8c651c190c060668fa906021ff27f8c635164e2ae42b18e20984f15c46134fe9896213642304fb59f6a40c22a8c551037e2ef27eec0bf0a453a164059039103d34d62a7834f1d0906ce1a982ef1a6a39bc0d981909fb32cdc41a8b389faf10e46958f2f09b237ca7eac66f185a3f1e86386d89f871fec8288f390f620e2489f871d22bd3eb66118ed101f6452a7cbc4b7062e496c29885e49d1b0b8c7d68f971f8615845608e8d16193f0e5588e8d15413eb65618e8d163d3e5e1718d590fda3a345584f9395da2ca458b8abb160615849fd4f8b9bee412c7544f7b882a14e402b86b69eef29f40168a9c9dbf17e42f78aed005a2b7216acd5b0c5e3574708841505aa3b7a7adc1d102f20f82733ce6713ad3d265718aed0efa17cc405881e9e4b15f47bd4cdf85e2004c0668cdf0a6e14d480c84b71b17018c2f34a0f9046207c6ff930d074a1dcc17886771b52295c6ad8a0e9af7) (ReplayFast.packedGroup 6 0x84a5decf6d1779327e55d8aab001e2aa2217c6770f4210bc6314c9796a62cec2f98b2c98cb40bc5024be396de2c940078b3497532b742da8ade974b10e42ad407f9c5a207a03ec7fb05e60bd491a407b80f601fc03e80108f3b1e743cd80109733180c59b44e18dfe138423143738cea0dcc6f04b91955e1b9c5504b7f96761b9c5634b7b965a1b9c5624a1f96a21b9c56949a7a16620ca4bfc2f1253d24c61a68e6e8e97085445a46ab83d608d22bfc0d30afe3dba224d00318024012220d0f7268510be543873087f718a431380108567207c159882285bb2bb48148ada85431bec4e4841b2096118c32b8f2083f72b9c57086e115c5075e1e5801082474e4c58840d7963a4ffc57b400d906a1aec05580d7001a020c8ee8122801b1aec06b80d503ae019c0668fbd09fa07ec006804317c6292a0fdcfbd002e082c220804307f60c42091c6bb01ae03540eb80cd1f7a02ac0428123001a010c105831105ba10bc2e785311c5207ec98582a083f71aec39987570e960f4484f8db303f510be35d881b1f92200c39987571c521d2c1e8909f12fe07ea1e8c3bd16d507ee35d8fb7079a274c4ea91ab11ee358c9cf86e10f95075e6cd8069103612e4299412381561aec7de840f085e3d3c2998e290b66010c22f8a4b0dbe13a452b9217209e1d2c3559131077a314463389d51ad2358c39a8b9881af3ef40558313062e3d0429a85372096366c2f1840f0416200c0068d09010605b496a40ab87320bc44208835107e035c00981230d7624c40fd80ab019a075c1899019069e412c401880500ce14dc22481611a1206d604283d4815724c40fd83a502461c7406b8013107e20d442080f905e20e641e880b91f7202ac89f89e3036a269c1ea8de31d89269e07c884101ae1c74091893107a2004c7dc89e30d764e9a0dac6bb134e4e9c0da493181f20e64178804312621c7406b801310821ff45f689e302b602b461883131416242c40188050d4e1794259846293c70bc41cc838906ee018c4f141238e3a20fc41a884101f20bc41cc87fd024624c43378bed15622d745868b3d165e0f340e985650b6a17cc405864512de25b44788c151f0a209c09e8f228247048c17880d70ffa1c740098835108203e41cc81d707a202e47dc80c90712278c1bb89eb0cee242c5588b5d161a2cf45a48b2f0b66074c2b285010ffe17cc50f49fb98aa148a4f1c0670526179448543d18e3a035c009884105e20e6480c806700c6179494341d783f6035c38e883510820bc41cc80cd1a1a15b41e892d1264e0f541c48085016233a2091c0d7107e20d40918b2316522c7c0eb81fb163a0e946ad867713732c844dbced91585269e5948b1910162c6c71491a5160a16d46e2896d182a208a49bc34f0625075e3db80d68247075c091893181ae0bc41cc80cd1a1a0c4c10888051b3614d2091c39905e203e406b81d70026048c188831304223ee45f68376824703e4420883501ae075c00a8013069e200c49b81231fa91ede3378d5a83af210441a871d1c52035c41f80f905e20e640fd83a503ae2d1c59c8abb16a6141c0e985630f6e2c5c2da87ff1a9a19145768971069e302c5d247b78ac60334189834f100a2bb429a85b31a991c7606b8015002620d40cc8931178241dc9418cdd1d2907ee06b801305e20e6461e80ad130640620ebce2901360bc41ab871d03ae0d3c1898ebf042a07ea0ebc811234a075c5958aad1d6e2b7a0ebc81103ae2aac5838a7f15b91c7600a801305e20334686831320320d3c4028067053a0a3c92985351bb604f40b085b307aa0214243872d20fe1edc4d38b33156a1c7457349b18ac635324d3c809210627444ec88f110be254c56285070b31254e76c889ba22e2aba3dbcab316622b9438ec5630a0e35320fdc2f1234a20440fd8b2b155a2d0459d900313a6235463c8cf915be0d3c1888ac703fe0b5c3738349048d07ee40882f106ae075c5558b0714fe2b741a7831106264c9c0fd41d79016400c4e989d113ae276463c88f112ea217c2a081d7154e2c4425ad1171581075e7e285b52112280c2cc8597098605441f58fdf1155035e41f80f905e20e640eb890b096a1edc44d831301ae3ee46d083890e3a1ff218fcc0b19c906d649b8e29102246944a981b515da2c5c59c8ead157506d60da831e92a72ab456f8dc317510c7e5838b1115b20c1c405877d001d06d618f8add15c216d480187ff03690c7e53f8aaf15562ad43ff8d2d0cba202c837877d063e003a49bcab1126e2d7244dc7b7096a08bc0eb890b107e20d41788399069e226c961806500c63f0c3fe4937963e2c345718a7f1679226e1788399053a4c9c10990630712376c0d9801703e206e40328da107aa1cc404284868f6f1edc0eb890b0eca1d3c1cc82f1096a03e47dc8bcb06ed1ede17881d71216226c50544b583ae242c1cc84b518621d8c06a86a114162014357853a896b1edc0eb890b107e0bc41cc89530b0212d4034876b01aa09c480c44b581f212e425a8f4f0086403449b496581aa27aa4a9c7b703ae242c178839920c60e240dc895306261a8481284b912bb16047a7495385e20e2440285330a6a12e43d847b783ae242c399883f106a210407c82f10732019c031875705261d943509063071206cc021834f100620140b28a7b1e9e0f543fe80850cb6485468484b10e96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1afc3f487e50b32165c657814d029e132423584b497af033c4fa4bd185ae187a582c0c513eb0d3418948c99f2e206a2b9c1471c8e015423589a50e8a3cf225ac7110e72474a064c2f501920c5a23fc0c900f510de3b2847e81d32c4c0748437162212d43eb91ea896b2c4c21b883f162110de21b8b1727362c4a21bcb15086e276442f8b13103a03a40558841096a2c2221bcb13086e2c3c3bb80e90fca0174434882115de0ecc1178ad9160e180c2f98b05161215cc42091eb0dda301a1d1c83523d503a65898bd116222b045868437161e1fac0748ad9243626445da83a31ac903a658a8b13106a03a2091c4e50c5903a65e88b11086e03cc5838b0f162e03a44e98869162a17cc4208b0881d32b045e88b1105ae2c5c58686e5086e2c3c68a8b151a5210844648bd101d22c345608b110dca10dc09180f3160e2c3c6f08c850df621a489089d508c2358c9a648c9961a2b045e88b110dca10dc5878d15231e31e458b82d7024603cc58389f514721fa42ae8587161217cc4348dc70b1a15d44ea89d70e722a9c5828d6312ea073c65988c897a303cc5838b0d086e2c3c3f587e5107e20ec42291eb162e4dcc5848bb90dee17cc6de89d313ae23dc4ba83a3180e0d3c177855d1aae191482d81d301b22a9c0078c5f16090e8e5608ad91b820e8a074cb0d16162c4437084370196048c8f580ab15de03cc5838b0f13ea29d451c87eb0fd21f9441a88411bc22c5c7048b0917ae371c1d68d4713a627441678f7d11e2265c5ef80e9195d288e5e88310886f10dc58a445d88ba10cc27e84d91859256e2f793fa886f20d441f8841162e2c4421b87730efa2c3433b86f51e5e1b542108b09160a17e43f480ab1a062bbc8d28c7f1c1110de41f8b11106a2c5c21b87330e9e2c2c0558aef00ba27546b18da7158110de41a8b17086e288c0cc8aef12b60172511c437106a2c5c3f28b071bc2207c4adc9d910be27444788841161220fc588883501563dbc25a8b0b0dc22c3221bc841161220fc5888835162e288c4fa8a7514721fa43f387e512b613ac27680ab23aa2bbc2d9805d13a627444ea89d91a2a23c46b1885f1ede2c2c25a80f3161a10dc5838de11c3216647b0814f029a0fac67b8f5523a512d658b8aef075a340c25a8aa69ec31fa43f28f609edf288c8ea85b301561fa43f286710df630447a893cd160e11947b0cde10b2d256e41f8b11106a2c5c0558aef00ba27546b1895b0fa5351e6a3805c94473d845118671274e2c544208b0901562bbc7b080f3160e2c3456c8f8915b236245604a23962a1d540558a23279a12b440d83030ff9288e7b08b151446210458480ab15de03cc5838b0d15823dbc56c8d891f1323dc4e98c91106a2c5a7b7c34f180e163483d4a2390822c240558aef00ca019c7b58b0d09221b7c37e8b11274e2b0416b89f514ea2b646e086531b120d0c72188f911ee0e3c1c888631226214c126911714453dae37d88ca9ec32c543aa867700ca1fac3f280ab15de3d84256847b08ee11f440d8b07106a0e346f08b171c120eb44e888ef06d6094486d87a524c600427b0c75501562bbc33b806700ca1fac3f290b7279a1cbc394801305e64b0c12887730f420e3458b83ad2552208279ec7e706f90bfe17f807a9e471a9c29c419b8d061c040cd4b798b022de20cdc19b16e13c7692c88068f2f1e543cb801098830bbc1a88e6f20fa310409c4eed8b0e211a775c6e10efe4cec3e542298cba198c1144ee7956a2b9c59180e50ac211220dac0830369100e428840310a5389e17883889c4b2f1468f4c1b85c63ec471347f385e21fcc5d78ee68fe70bc4042826f227e0e0c1df82c714f61fcc18b831318361ff4775821319ba19f42b680671c4a08bc24344af8e561cc425784869dd702141788c1b0ffa155c1098cdd0cfa43a403384871c491fce178913f04de0e0c1df8a7b078a020405681891f721fcc2b68a5717d2183c60d920e9dcf0bc4775831106264c9c1c1838903723b9c0084eeb85e20d3c776932704e20c5c3fe867d00f6343c05683851dd600440e08ec49dd7020c77583d49ddb0e0c1c48dcb037229ec0088eeb8c4e20142aa4ee7815a06247dc816b0ada18749d390ce9d7f41441858535096e14da75bc3bf1fe53ab616b86e7048d397e31a8e231ada02ac9688a5327cd2f5656a80ab16062aec2b285110c6a397c711834f05de39d43fe8d6d179a4b4433c867714a6315c7dc8bd511ae3a2604191fa9ceb0b5c0e985650c6a2ce47148e3b0c8a25bc4bc88f110be3e144e2835d222d388e6f78b29015618d47114e5f8a221eec31a86f51a0615d421c804325163fa436a4e239f2617dc7144e118b6a2ce2701c65d080a101c0118d150a02202c638877d13762304994881f03ca27444ea88f1132e358c7c285971ee6029c264885511be24cc23787351b8e2f7c65782a49c030794370865d0ffe16ec2de81df035e380c34b41df8dc21d040ef4de1908220d458485f3162d372e1c4838303720f526e1c77d205136ce1e383c500212f063b78bc100f534466888b5a9b2b2d745768ad51b122c0a6a9c2ef069e416c04081bd046e24326a7c2712671199e3338e749a9719e421e8d2d8aa6185c689c5570aa2154a686c6b30d62084420e80688bb703542ed85349a132aec3bb8ab299d3195c40d4cdf8cde1bbc5de4cdd853a) (q (ReplayFast.packedGroup 6 0x1cc07487ff167604043dd83a306f647ac0558af716962d4c02e89d1132e31fc47889d31a2a276493a8a85149228143f487e5169203cc5968c97178640dc34f8e19195e166465a846b08d212d44be814d1c8e21fc3e3822111650e8e03983a286e7399c70441118ee63be2059c0e5068e33e46858e5680e748a40398ad302021f940598df706820d3c5758111107a2dc41d9837301b2439447b89d310421dcc3be8ef916b50dce1d981010fca0dcc47b89d3104620842f6877d184e2d6a1b9c3b30fd62eac5fa8b5a82231bec059857500e637dc1a78aeb01d20d040218ab915a604043dd87eb0fce2d144e5843b0aca074c5ad80f308421b9410f8bb90d8626244c78991183225d446c8bb50c9633fc19284e902221c847c540b380e603a455c8ad302021eec593856101662d140e98373108e00b459b86330bde25c44bc8c7910be3a8c675911686e703a45a28ab9164e15843f48aeb1c4200b459b8bb9127d02ce07480730ac21bec3f587e90fca161c603883d15d62dc407283b30f72356447d88f70c06238c4e98b370a8e208405984210ea50556072800e80e701cc05581010f761bec9148df70aea21041a0904b069e20d44a789cb0876108421a843123f22fb43e480d90aaa18c40dd918306e63c2494c8155061a30c446486b88f9336d408087bb01d21fac3f387e507a20f3490089d313ae276447b8d1512ea217c39190e31546322457187c90d7d10ee21d8552939715d437d8d2b08723be426c84b0929f37dc1a7857524521bec05580b31ea219bc0d189ca915f10f48c148658c8a25c44b78d1511e2265c70c84b48d4f41142cc441388261ada34fc7e90fca16d42f992ad208a165a039c073069e1a9c9c3884105de1a7c6b3881d02021eec7b180e90fd21f94337867101e60f3482d8e29103e03644e989d718f225d42a28dc5163616d458c46a7812601ce914869f103a2104055810101d21fac3f487e5234a1a9c6da80730bf231b44e989d713b231e44ba885f0f3e24242a0901b1f8a3e9c124842110ca19bc37686d9042a28dc68e8aa31966074c6cc8c4a90cb1a7c3538101015621048d280730bf21fa43f2881d1b6a31b44e98c79129e03cc27ace5909ea2a8a039c81d1b6a1eec3f28f0515ea01cc47b842113a647c402e87538ee630b2353cadb01562bc434f83b90202210458d8aa9234a20743dd80e90fca1a9c07991f11c522c644eb85b512ea3712353c0ab15e20ee433786ed0d4e2c843a78c111ea21ac4356d3cd0ea60a7a353cfeb13b2217c9f5469f90820404074869f0d4e3d8c41a8b4701262f542d985b51cbe2ce2353c8410d4d01ce3f48aad1e0a2b7c47d80e500e51a7e420869f0d4f20d45a391b92452388a34fc31b01e62104055810101d220d45818b4715aa2ce42da8ecf1cea2aea27aca371d1904060808b6716d24bcc0808b6916ce18d427a86a70d3e2cca353c5ed005a02cc79491c08d3f17cc41a8b6a89eb03a408084f5156a159431a8b6916ce02ac57e87ff169a20d45b5869f1c12074c4e989d718f225d432484e90d4e412c1a78d2b1ca11a9e3378df71ace394234fc10101d22d9c5b484f5156a159441a80f3166616d455a80ab15fa2dac2b9d0791c1113d608080e916ce1ffc9148b4c820303a43ff8101169e20fc8f5437f8fca49d46f5410182022db44228b6d10760dfc5b687d701e648a4180437f968a2db43eb80f3166e1bdc3f28c07012615742ba883b15722c9c8e28b7103a618cc4b8896d18f230545049004840703640544101907e1d64101810116b20b6e3378d5482030dfc1078ad104060b6c5b0821103fe210c3ac86bb0ae643c441b8b6f09ea1e1c5db881b12160c2457f810100ba27cc4e988f726e115ce10187590df21ac227ac4f516dd0b6e37c8c1e84070dfc10886ad0d4e080c5ac85730f260b6a2b9c759042220dc5b78ad110862d846b68ae924f615cc5db881b060635ca2b9c34301d22d0c52c8a15152a1fac3f487e5166a2f3c2f98c9113a6274447b88f1220e017c19185971f0a086c0d380a308d611a45c1420386fe20dc3538ad110862d0c6b3820289eb03a45b087871686296450a8a950ffe1fac3f487e70fca2cd45e785f31b7a274447788f10b2e3e14233846b08d204f44f18aff075a32bc0a7814d06d639cc1c788af0ae50b6e3ac8de50e5247545db829f010a13d416d87e284071aec5b787eb0fca2ba493d821f0686017c45a88f70f0e274c5b08c91166a3dfc101437f90861d6407487e71d32351c1ff883f16b220dc5b7837f15d249ec34f881b0b663c345b087871b4a274c6058d1510ca1acc3fd90f1062e02e406292850a41219636f8d1f15a11a7e07487591a8e20dc41f837f24f62dbc74c8b59071a0e64003881915fe124420984ab10ca1a7c6b2c2f305ea01ea432ca59142a2a543ff87eb0fca30445b087871b4a2744477836d06d604f412d82570b5e15cc59a437f81d2351c1778759107e20dc5b78e9916b20ffc42186f91bce10443598c1106220c5c40d88c90cea2d841a680b91a1e16cc5db92850a423ffc4a1833f182a0dfa34fc7591a8e20fc41b8b6f1d322d644218b4314b2285454a87eb0fd21f94432869f14b62cd45e788c916c217cc1c683991b7a2bfc4e883ad1cc1351e3ac86f90d7132162d9859898ff1f9c3f2873904ae1c4225ad0370fce) (ReplayFast.packedGroup 6 0x5d45b0877516b203d40548081010a20cc77c862c82eb01cc5b680f5005a02b457f92f915a2083c10881ff02021f943a78671279a1cac1288a8704e6021416b829f0d621b7c6b38ae90686415c1c68ef5095a42b46318b5927b24dc207ac073015204043dd884881631dd4372861e815b01cc0808b6d25f202a43f38d5d04220bc41cc8ad1041e07fc337867121e22d641bb863701622d843ba87bb10920b5c30f8ae9152e0f0c8b38274815301cc5b692f901522bfc07a80ad04221a942ef890a815b04043dd80e900e62db497c8839030603d433787af21e219cc33a80a915fe0bc41cc8b6116de1fac3f480c9062e30c468780c5015a242c6748ab7187a17242ee86550c9a067c59a848d0aaa3fac592922713a6180c6ac8c7915d237c45df934681eb01cc5b692f901522bfc1788399020220e45b7818316c21ddc50a8a9501ea242c2e485df166a09ec108831106822b4416b817513a227644cb885f206e067c1ec817d0725067e1788399062e0e9493d8c3d015a20c20bac07316da02a457f818316c220e45b78175020103d60398b6d01522bfc0c18b6110722dbc08080f5133627540bacfeb196249ea07ac07316da4be4618817301522bfc3b287630e660bc41cc810110722dbc0c18b610eee285454a87e70fca0a5c38883a504a23fac44b8e2713b22cd43d8885f206e0c4c1a08ad105ae0f641408392815304040398b6d10722dbc0c18b610eee02a44e9805c815302a4080807316da4be441c8b6f03062d843bb863501ea0cf435886b70dbe14741088ad10bbe3fac4e889d513b223bc4cb8d6310be31fc66b873719ce040416b8073142a2a543f587e506da0f641ee834902ea067c43a433d80e62db441c8b6f075a01cc97c8ad116da30c40b98733020201cc5b6883916de060c5b087770c6a285454a87e71fd60df44e889d5132e358c63f82d70a8e1f4207ac07316da4be487880f50ec630c43528007019103d6074807316da4be441c8b6f075a0404878809b0cde2d6433986750ff6345463c88f703062d8450a8a950f7618dc7be88a5084203d42e485df166a08441cf837f062e0f9432a80c5254e2adc5928e4f085239cc56840f580e62db497c883916de0eb40c18b61020219bc5ac80a90c6e3df43bb805d13a2265c63f89d910be23bc87887fb14b2285454a87eb0fca475440d8491071a0db41b5813d04b6096407a86b9067a2cd40a681471c8e32d4212887e81eb0e341878ad1016e0b5c9b880f507b20d2455b40a980e62db497c837b0bbe02a435192c0815301cc5b6851d015201cc2238b3507fe0404074807316da20e45b7818316c21ddc52c8a15152a1fa43f387e500ba0df44e887390e6e23c44cb871904b20fbc2cf859d0c12181c80943ef80e6060c5b087e50fce04045b692f910722dbc3bb89970e32096412d8a59142a2a543dd87e9029a051c7238cb507de21fc21084bf084a2d6406dc6ef1be502a60398447166a02a40c18b6108ce11ac5b6837b0bbe040441c8b6f0eee296450a8a950fd61f9428e8feb13a223bc4cb8c7f01b6096c7238ce706d9147641c83ad16dd036e0398b6d0fd61f94673836a815301cc0c18b6102022db497c883916de1ddc3998c310d5e4d7c0b9807301d2060c5b0846708d211ac0808b6d10722dbc3bb8a59142a2a543f587e90fce1f94478899718fe1c4465a825b04b22e6c723887f0c12166428e80a901b6039c55b8ae9019e4872223c07316da040497c883916de060c5b087770c6a285454a87e70fca01744e889d5132e358c63f84470e6630c4387817315a20b5c3f78547892613047b4444780e62db497c837b0bbe4b021bdc3ff06f60dfe074807316da0e7c97c82110eca019c080883916de060c5b087770ff619d433990f123aa0c5c68780c50b66195432680b900ba15544e9922723950dee0398b6d073e4be43b2881b0b6603a40398b6d25f210dc1cf821107fe040441c8b6f03062d843bb864d00ba274c60588f715a21bbc223937105de20c418b8b0522a202e49138520830701cc5b692f910722dbc08087010e9e19c40c18ef50b92177c59a827b042210dc74d86df06f6151c57f837f15a1151e90186f109be0a7a1bfc10105ae03a40398a15152a1ffc3f587e5075a01744e889d511de358c66b87d3093e1d0c4d1887b0722051c1b6437b8efa39c20c1c07316da4be4338883916de04043f587e5071a0e641d08aff075a060c55b8ad105ae0d241ec8911121e23bc60a836b00ba09443b98b8e830701cc5b692f910722dbc40c810107322bfc1d6800707420e7c1c686710e9e1624465841909ee1bbc4f784bd15a22d641078309061e11ec16b8e430efa01ec574805d01ea276409a885f038a0f72039c07323d6210403980e90ffe47ac0558af716760dec5a480f3165a20d45a9813713a623dc8cc80e90ffe01cc8f580ab16760dec0798bc3020220d45a98c9706fe2abc5968af70fd21f9409b89d111e216640a7814d13a634545a487bb1f222a1450287e7188225a47578ac90d821e3c0c1437f8ffe15941bf437b81d21ffc03991eb06f620d45a9437b81d201cc3ff8d0306f619dc08087bb1ace12d655786f516762b8453f8b1d074715d421c804308750dee03980e90ffe47ac0558af702021eec5a583a316a60dec93a805d13b2217c4208b3b096a340c4a98ac8896b))) (q (ReplayFast.packedGroup 6 0x1a7c3db80f28d9b37bc7c9447980e62dac57e8b23156a2b9c8e89238888f1a7c07984790d9a1c7434f80f30dda111c78f85a91eda210431646cd907e11e43668da11036062c2d7471d8cf219ec03d46d580ca36848ea46cd88f21a7c079802d0332174436690df00f51b3623c802d0d3e06642e88b848d4b2c845598a7f15c911e641f802d0d3e03cc36686a508f201ec03e8bcc8d9b1a7c7e646a58d4a478c36689188d4b137c3da93690102485470e469f8e3a257496e8e908a8f151c01691bf0156485a2a3c69f106a151a351c6491a6233e22a3c54716c51a7e61a8b65101e2ce211dc2c3047518a63be8ffc8c274d145ad4547901e2cda290c7a70f52004228ece11162d13e62f98dbc888f19bc21c81251859108e17782f522ba02a220fc46922110fbe05c842287530e9c60d437f958a1404560437b963e35bc59043779652141c59c428596060a1455d40d7963a035c2838b2c86c716d420f433d87722eea13ac3ad15e502de05b807a84e7447457d8813166107e63098b1683072b9459f8c911661049e1dc9222824b15d437a84391e521394689410190822bd207fc6f909f103d657a83ad20fd03a61d483ab071e450a064c2d703a61f9c3f28775007a35844d589b5132e217c388835b222d02b63a7867113de0d8c46440a99f8e1b52039c07301d24be45b680f5020202a405687bb01fe2f3c06483a11862001c0928b43166a0e3455b812715a1049690e80c521e20492093c2d70aca074c4e2891712ea19142f685ef08322c9435b86b9259a43c2064c0e900e603d417780a902021eec97c80ff179e02b45a18a59142a0c5c1888ad101720d041a682d7156e4a147dc81d3024e2bfc0fc911707c20b341d5838f0722387c630864b07fe25cc0c180c91ac61ccc5ac87d50dbe32720fcc0e900e604043dd92f9015203d405682ef062e0c441a68fb9024e2bfc94280b901fe2f3c4898c0b0a420ffc0648e8b16b1067e1d681371cba3d62093cc6f1091032603992f9015a2db40c18c31019243c435a86df02e61ccc4f78b6101522d0c07a82ef06220d3455b81d3250a040456882d706821eec07f8bcf166a296450a8775007a049c6b089ad136617d41c78d1512ea463c9e4418380e64be45b680ad13de2d8407a82ef062e0c441a68fb9015204043dd80ff166a2d0c35b86b90cde19d433986df16b2343c4f18aff024e17b42f792d91649049e080877500e602a45a18ab703a64a143dd80ff179e2cd452c8a15152a1fa443240f582021eec03992f916da02a407f80ad01ea30c40938183062e0c4446486b71c1e43c20c1cc310ff61adc470881a824f01cc574812700e62db400392f9015a03d46188124824f01cc5b6839915fe0e3408092f90cde2d647218ad0824b106435b40f5824a03d43b9807302022b4416b80ad00ca2ba40548b43156e0d548298aff024e0e9c4878f58824b01cc5b680f50ee603a45748ad10686040416b92f9015a0e8406490f101521eec07f8b351686296450a80cf14160c5c57f82f3074e01ec093896d121e3f2c1c7812508222c944f7908903f22d82093c07315d20d0c97c87eb17264dc46be8215214103d603980a902021eec07f8bcf166a01cc0808ad105ae4be40568b6d07420324878806515d202a45a187e70fca164407a8b25024a2adc1aa9387063201ec0cb90530862104477a881b15fe0ff45b08733074e11947ac870f132a243a092c3a100ca15dc06783171b6e47e4218841107fa27bc70940f580e603a497c80ad16da0e8406490f1015204045a18a59142a2a543f487e70abe17bc6a68ab7019e282c18b8aff05e601ec20889ef0d6e1ad45b087330dbe38f44d48cd6815b01cc07480a91686296450a8a9516da4be408087eb0fd21f940ff821115a202b457f80f5005a2cd45e78183164a2dd42f781250d7619bc0938ae91a9a0e9c1a186ef119605cc0ba8b9318ba23a46be83230a82165c10b80eb1c2905d61a183a705ae25b4468890f2112280c27584ed110a21b45c0803f04360912093c07305de4be4092866f01522d0c07a802d166a060c59285ef16ea2f3c0568aff15a208445b681010fd21f9416b86ef11960e845eb8ab703a619144b7897911e2217c2cc89c506ba3d62092c07325f2067c09381250d4a359a093c07303062c945ac80a9168603d40168b350bde05d43f392f915a204043728b750fd234bc2138429033e0bbc5e780ad15fe083c52c8a15152a1f94184905b01b231d44a8895518f223c45d889710b323d4c3608a03029e21446f6412580e603a4054818316ea1f9c0ba8b2525f22b440808b590dca2d0c07a802d166a17bc3f48d2f084e10a4210819f05de2f3c5b6820f03fe285454a881b05ae04942f28bd7156e074c1a4864512e2235463c82471d46393ca00412585de12dc2599115069a0c4c82d8125024e116a0c1c07316da03d401680ad25f204043dd8183033e0bbc6b38bed21e21a944f9810306120c3440d80b7031a05b43149042833f01cc568810116b21b940ba80ad15fe1f9c5748d1f13222ed49b8418380e64be41078d731ada0bd403d915d0dde43220bac0730ee64be4080817516c21dd45ac8183033e1aac850419f80e64be4080877302ea2d843ba8d6d16b1060e03992f902021dcc0ba8b610eea2d6404080850cde060c3778bdc830701cc97c81010ee6) (q (ReplayFast.packedGroup 6 0x2bdc3708b8d13e229c451a8bc313a627444ea8d1511e2358c6358e970842135c55f91ab274a0b5c9978c950e821cd43e98af109d618f42838e490b2e1664237893500aa050442e44d796062bd42ae8afd0efa2bdc3708aa50ac62bc488f8bf923564e9402181050e6a18c457d84d717bb292c4e5407f9602040458185f315f22bdc5ee807f15492f7657b8afd15f22c0c2f9880b0efa207c4e98d1513aa358c4eb897517ba16e463584210dc23a5c63c8b8d13e229c451a8abf23564e9416b932f1ea632543a087d315e2387c43b8c751c9233625eecaf916061df43708e9713e229c451a86450c8207440e684eb19ee1f3455f8741265e387a5c6caef01e62bcc9ee8b031c5a2e345528bdd27ca2bd42da85f303a619144b68c15272224625eecb8d154a2bbc2b28bd7a7ca2bd25c6d3dd16062be457b8b8d17ae2afc9678c5f0dfa2bf25ebcb8d27ba2b5c580884118812e369ee8b0315f203cc5778e2d15e62bdc4f88a3515e2180c2c68bd715ae0d4440385e9157e1b7c57e89190efa0b5c58089d313aa275c4208d151ac625d457a8b8d265e4e943e989491f8a300a5ebcaf927ba2c0c18d8b01107e4b5c38e4b4b96962c025e7c585100d2f0e71685f312312de65e18b0084e72de41394bc390822bfa271c4e316052eee6b28316976f15d40218d2b0dea10e421d865121212e8e9d3807c80ff2bf43be8abf0dce0b5c4f88a350b2201fc4e989d513ae276468a8d6312ea217c99793a50fa6073c88b874121152486205892109e12e561db8d9c970b1e141da882096f300b490b4b4b907e2bf2582c6e705ae32dc0be871510fe06146b84adb8cf219ec6874a878e261c5c3bd87791e8929fe2108a538bda154a097c343025d29260188caa87cf4ca48e9401f803e0f9a0efc05303bd282617b8d1a940b0c6c63e4a038cba46424fcc55f1be91a8e2b186a293e7197477549e38cba4fba4e5c0cd2541049e4048126936f0c6c6dc49b3802e3bda115c6e704551c9e6b28726885f1e84217433d85c60cf2268c55f09a125ae2b18e0a9263159466442fb85de2f5a0c9c6e1032505c617b8eb682d70bbc49840cd85f205aa03dc0cd00f5056e0ad807a82c3058403d4103820601ea063c0c700f50316062807a82cf059c03d40b5816a01ea0b5c2fb00f5026e04d807a802b00540b5416f802a05c2009c01302dd25a6009816a92bb004c0b841078026041a084c0130211254e00f84ff0a2201cc01185248c5f0d247e743cb85de24c407e907d07960f248ba8eb50c5e08da4a7c4350aee15624a4c5b513f124fe4ee8d109233207c704923291b703e455a4831958a493c5974751a4fa2dc234ec69d16891d1e37d8b788b87158c49f42f5906220f4914874f17da0bcc17a807b05e20bbc41887510e8e010c2e188db0df61044754491795ea2b7c55693fb163523865938b450bde2cda46dc4fd09ae360489d48b39ab6295c03d48319a8220c244bcb5715f22cbc5658ab1167a21d616b819e90cb2b1c2f98ac490631d3c3a3883109a6211a418c34f16e2184e5ad8d371a32184a400cb111dce2cca3f7d31b08e51f2678b8f1100f511fe23f831285ff0bf417f41b3832e366c2e780cd051e06ca3e3c59f1e1611ba3dac53d0c6a17bc3da91c0885f19dc4e3842e8f6f1fec19d81f720b51ed60168b328f6304ec034476581a648723a9c2f119323eea3a5c65d200641bc4e982e505ce23dc68a832726da1a6a1f3c5990b2e05dc1f38b9486cb0bdc1a8858d01fa24c482d83c3248a2e8c78e40f99a062da43a58b23159e317c07c883510822bf46208b6b1682203457382e306861d4c2f685f306ca2cca3a9cb6b16ae2b9c875927f1a322eaa3a5cb690e3b14f42c68d0316ae48a407c8b4d15fa20d4420865d16d62d048e0880d1c12274c4e888f70e3a28ac58880f326de25ac599471d9a062d5c177939e8d4b0e8451d40f78dea308c09280f722711a7e37a843918d21b643b9874a8c7710e422f42a5923e249446d887f1736015415285f50a1e386207ac07d01e904c6069813089b3160478e4479805a211a223c7fb1b0a1c72106c79d0db5068e7f88b4483332b7c76f8ada824b049463440f5805a2dc203ec69f01e61bd435280430d3e111c10685c9107e03cc0168199034601f43fe871d01ea4b4452990c51f721b4431d85b081eb083422385d30d3e20fc079802d033216cc2e481a300fa1ff46bc865b179a1a948d28db508f2252405480f50842437427e84d9010a36ba054cbd5168d01f601687fb05e601f417784330151108e3fd82f30845083635284470ba617242ea8bb7107e1a7c079802d03321bb433787650d62083402187fd0f62272c3a947b1805a1ec41f893951be51ec648c807b016a16c23a9cca51eda00449098df30dae0fc48b582348e431bb421b46cd8e3a1b2476e4447888e1a9634f8d0301e5068e41f869f01e61bd4794928b034517de5778aa515ea2b5c53f8af0896b3fac94d44478d3e20fc079844710821c84016801500fa1d4c6ad8013033212d42ae8801100a278494f8fb90b5617b40218db50cb64a2c31d84790d9a108407a8948896b010c016869f033236d432d883f01e61bd49458f99234a10844a4847901ea2d1c5948def0bed03d62a380f5096a1a946fa89b68ea7004c0168199069e315c01688d717ee42946144721888e) (ReplayFast.packedGroup 6 0x4e8c5944a67871a39b209dc0f714ee299c0c180f502762f5441a8f2d0d3a058c655cb451e5a2ae42b18073162a2ee4319897112f2302c42f8ce5017224dc1c68e6d15a52f560c180f5027629dc5338ec916e23cb46558b170a3a2f52655c16314ed04ee07b818302760ddc2838ba1906a2cda09dc13b106a03dc53b81831d921c2e7148d0301560a1655d8563050912567988951183233d209dc77314ee03dc2a38b63143229745758b3711c204ec3418c2d08420a24039923f162a2ee42a08ba112a230644788cf50b32165c24a809f08d61c2c72082e518ed0a262c091708277299c5b187790ef603dc4708b37168a04ec53b91ff1956276c144856306a62ae2144caeb13b60d042c0851116a22a6452e8a19168a340c8258ab90d3a2b4c50f8bd30b861a8c16b895112b216e42db84e918b2229c5da885f0186118c1f0828926a932ae59b8aeb168a2ee468185c31571225606280b6818703941a28877196a225443f8f9d03920b9c061800898d30d445e74bc180f60c4a1d1c7fb0cf619e403d814881ef03dc5e0883d14ee04ec1d14c3788721b6a5e0cbc103062dc25e0c0f714ee04ec3b9884118d22f0494540f781ee29de5338183186e20d453b4a678306299a652c8e511f515ce06c813d016d060e40e818311b62da42b98ae7194a2c8c42084d71d91329665283cd02761dcc9458c68994b060c5b483cd108203e45e0c04308a115ce09d8b210276060c5b4807d1782207446d90610156301c03f88410aba3b242da85f30ae51dde03d89e083071ddc0c18b6295cb2e546008cb294a319e433d807a830704ec3bb807d14a2210440e8ec915ca34240c18b218b02301a0c1c1832602276442f8ca495cb04ec5288a8d86a62f3a528c07d17821e0c3c28777079a20742a3807320c232ac4208ec9197e2c84796855f0b6a17cc2808a8d14a2060c572930113a627444eb8363089231e4478897509423ccc0768e310b2d32fe1e680f7195701f45e090610eee207468488411d9235a42f985b50aca19144bc885f015648bc652d11715992f0659987771661257e62c8c1912be1a5a09dc13b0dea0f3209dcbc1106a04ea64ec0e3202104ee5b586f5186d04c61a98585027604c261bd13116b92f0637a8a7796b63f945b4457d80fa2dc208bc57d022e201a2e8ca7725a1169e2e88bc10b4d17462e88bc18b9e2da22e8cf111782295c33e876f090a17446fd8f1f12fe4654792862c97831f249d345a785ee295c2d347dba1a22d6a2d3ccb11e222f040b381710b5e3f2400890a50b4d18163c9872a86330c641088c370a6e0c4c20a8d6486330c5464e83188c031804302888288c3370c68b8c708663301421c846106621f6c36d493785de24da64ec7fb1ef6359264ccd9b073e326231ec6750c7932662f18d9b1862084464c83170ff6359420a86b69933366c10885e3186214c464e48c985e232646cd85cf102a08444648317193b1adc813863c99330bc44858c310ec6035479c8f230ff9325e611857701f6337c2a94c95845e01fa457cbc517551d2e371821f265e1d2a364c6c9115d1b163c086c498ff2bac5ad8ad30cba38946c44c7d858e499a635c50720e1318e4608f75135a0ffc6a187ce98c320fc5a84987930e00f2625c83f15d5311e1288388986b335c614cd452051307e2c9836c9807141c30280e30a892d2e1db8dd895f70d347dd4117822e4eea57acce102060cd433c86dc95e70d3c2a74af19a3230e2544c2e5151106ae30681aa95df306438f41b795de06dc4b44aefa57206dc00a4aa584160c5a523c6410c8a127c65f412380fe2bfa080c609076e208a03fcb0100fe040456b884102462bcc390c07d08ff0bbc5d741238246040457d412395ea2d2c57785010b2201fc0808ad71e5a2a9437a88070aea20d4714847f00fe040456b939116962bbc0398123021a15940e9864512e20bbc1a78bb71746302c537852288ff040456b939100fe19bc9f28b0101261bb439082ef069e3dac6ab804300ca0e8422e847e89c703343fe410180fe1bd45808a47154a048c6018af109c60402601ca47272201fc42083a28f9319dc3e44b4b80fe340c5808841183e412c6018ad716962a9457a812300fe1eec271845115e1138e26b85c309c5307e4ed807e8b87141c2e14c0382c601fa5fac34f05de0cdc5fb81bd21512e8e1a782ef04622e8a53bc2ef14ee2f5e3fe8bc38cf201ea5d1c33717ee2e360de810882474f940914afd94c601ea091cb4b27ba2c0c0918aef148e2bd455287bb00fe276c021845115e2135c57dc34f15ad291e681807e824716cc5eb85b51602048c57949f18bfe311a091c07f1a06048a2fbc693007e10ce69c8984824700b4581807f00fa19dc4f886350dea14442fb86770f9210cc3b78485148e3c1c09149f18dea049213ecf5100f904766b287fc8133144403980df0176149404c811c80ff09f457780f315e601fc2da8bd680ff09f40798af316961eec9f28af515de01fc552856503a627c457cc5f31aa22f0a03fd22900fd2bde37d8c7a957f1bec603427d80fe4e4455f85811392106c37d904b08c6117c26a827d09f92afe03f857d054127c69ee8b028c7b19cc03d407fa7ba4e445818af915fa1df4580807f15e62e8c8f644d7a176320c2b185f91e3501fe5818af9160201fc4208af50be6202c2c88afd0efa)))) (q (q (ReplayFast.packedGroup 6 0x20d400685f3075a191c7a6933c90cb12b43974801907e2a523f6c6f515291f166688a6c8f3f04148a64725881e14da015c677005500a601486448e4701a42eb8c4c8e3b34d442345898b1204d2385c103016d1ad632e8b1c8c7f296450a8b828c0b19dc3024613805a29022fdc2ef20fa3bcc737451d82ce0e2227ac2ff0711133e91e8e950b5d0f9e27585f10c81037e0e780df07cd13363fb8598820f361c60281bf020d11762b58ff51e8614dc517804300f601a42188b2088833c7c31685a8881b3264069853886ff17d44a4436588561324266859685a7198c17488be818f031c29b42b5802e19fc38541838b9e206a0b4c84702d21bd40fc800d056a2ebc0c142b582d2340c5db86f504fa0034117c19b162a2ae43a88aeb164e2084072856113a6003c47b8b37198a32520b4c6350336007400680f3162a08bc5b487db103e274c4e889d51a2a23c46b18a1914ba2a645698b51166e2d6c50f816905ae335c14287d30e7e1d0426184ef127224ec43f88530b7a05047c24285a65e1e441da9072845f17b400680f30afa161c00e800d16b64b841a791af045e01fc1b2907b03e23572117cb51264610842a9419ba17208bc9324155966617cc5a0401da452010c00e86fb001a09f40cd818302aa03cc117828500fe01744e988f705690a7e55a8ae7198a2c8a0aac19b0df6007413e92290086055420682858df619bc7eb4155801a066c0c185470df6007413e9229166e2bac58a8b27157215840aa419b8df6007413e819b03f22fb213eceed180d066e33882f50df61acc3588211041e066c20c8069082206d413e905102b634fa13ec01d0c2600320cdc0f3053e4baa0bac6e513a6275468a8d63231e0b4c440411d9b1e157c1ff864120d63cc2059cacf156a2b9c0598b22803b1bec055827d001a02ac03f880d24521bec0548183003a196c3fd866f0ce619d4420811d180e0d3c82d855d0aea036468788111c52327c1898919071a274c4ec8c7910be15143e28ca31cda2b0a08ec00d030601fc406804300e628dc6da8c51112e274c47b8d150e464e7c08e85750876108435f86e510ca2af41bf8252823b20348d288111c5213d4392401d8df6007435a84110239007637d84371ed605cc0329229008607fc107811d1082117400e82ef180e0d3c6a9905b0aea42a200ec8410df602ac0549229008605d4006818300fe28dc00e41758aea10c421d401d9b6a203440091a5102238a425a891713a627544eb89d9182a228c47b8c791ac625d442f801d27be1e7c0ba85b50c7e0b5c56241759c5239143228dc503a61fb45518175155502a63388c110e9e4f34358829f083210440428a830e15003656a85fb168e003437d8c3316d602a433880f5162e066c35886b308322dc491480ab2482010c55d807f279a147473a90ad0aea10ea0cdc00d1866066c05440f58ce21bec423874f18f5003600680f51a0630cc5db40f5801a03d4579847f015103d60068d030bf60a1407a83778dea2ebc0fcc2ef22463592006cb530bf62d1c56a8a9d143a29845ae86e30cba003417782f115da36546da821f068623e447b8d6310c62ec448982d10d86347c26781f91652110455d837716e111061a1858d06a63c742f4871d03262c120fcc42105de2bb41a18d6507c614f42ba8db70aae10ac0df892d194e21c40868353007e17a467f8b6a801b2d4c5ae865d0bf62d1c56a8b3915da087c1a1800d03f22aec5cc8d951b6a23dc5b8891306ef20fc88b8b6a83f315d41a984411e3a28ac055807303f2308403f400d95aa2ce4576834316ba087c5a9865d17aa11041bb8b710156003403f8073184338ec1d4444186a603cc22080d318a63eea5eacb390bf60a140798b71001b160459c8b5d0bf620fc055800d071a4b7a142cb29168e38a41bb8285173302ac5b84b3996722dc25b2c56312e225e463c885f202a300c63a82cd26292ce641f93a701512c86259845a94ef0424393431981a60c624e4c1d30692047a426c2f114ae213445982711b5208ec0fe484d85e219fc75f807b062d1c2e395872f09be121a2becb99164d0ef661487d282730e0c098c3c1077e0042054c5fb01522dc458b8139077a2b545ae8b6501ee2dac098857d16a627240968f348afb161439a89e315da0f461778a2a877b2c5c09c8b5d15762b541e8857d19362d745b58ad50dca2d1c5b280f7015601fc1de834903a6301c37d8b530e6a03243e68d61135a0e3447e884d19a115f603e804315aa2ce45a385ef0a0e1604055807f01ee2aec5a3856316d61b945b286651a5e10842a382850692074c60386fb16a61cd406487cd1ac2318c4d5835f23910f4616b8b6a82732c5c37a81388277038c06f8b82827301f409c813b06ed04e65908139027730ac825845082732d1c3858b28815317ec09d80f516e21444054857d16a62d945b58b5d15aa1b9407b813907a115f656a80a90a222d1c28e8b6b0afa0f440498abb1cea29da2bec575180e0f4605583d081532dac2888b470a3a340c054413b8afa2d942fd86fb16d6144403980f70a8e07e45b88ad502762bb437a8b5d184229de055807e827714445a986df0dea04e6055807f069e2b545a3851d03f22ce432f8b6b0e6a01cc54e8a1d14c2369c4d689a911fa38f434985ed1c5207fc09c907a81ef060c07b883d0bf503de07b81830276) (q (ReplayFast.packedGroup 6 0x31255dc0d500dd0aee17b82bb00210dd60dc818b06ea35d215dc3c10575091619d8339042a091255ac78116e52a76066820b15330d34987905a952b2d0c59291b50bde00b459a4a298b3e166c51485b910ed2a465928a15156e289c09d8be2823b25d408e4a8789ae2cea542cdd316c5024602a8090950721544414a81907e2d5c32e8a788d6b1ad458f4245874a091253ec917110129e66308b4c931721fc440463f93a61fd44c54245a5122632017c02f04890116022863e81bf011406f4175805e01140ba4601805e01143004a75808a2d9209dc02f008a04ea523c02f008a291a3a5c0450e95030e022802f01851b1601780450d890a960178045054929c6022802f150d107e022802f083d29b6022802f1609007e0178045003d077e02281de8c4b011431240e9805e03a2534c02f008a38020c2c0450309100e022802f0805299601780451d0906be0178045035d162e01780450b152216017888494c300bc0228ec0825f0114017812e8e2b00bc38a4861808a218252ec02f199529260228a4894b300bc7204a55805e011467b4a4d805e461a010c02f0041291601780452315072e01781ca948300bc0228e46947b00bc7e84a39805e01147f3413f808a00bc09f4a35808a00bc8074a31808a44021c9c045072528b601780451c7928a60178e7a93cf011401789e6804b00bc0228024804f0114017802680170114017800a943b01140178f9c943700bc0228f66941b01147ae49bd805e3b1a4b2c02f1cfd25760178ecc92b701140178eb2880300bc0228400929700bc70f4859805e2162002c02f0009215e017885690a300bc4284949808a00bc7314855805e215248bc02f1735227e01780451701220e0178045110521fe022802f10fd2176017804510b921e6017804510f1216e022885a90f7011443d4055808a015243bc04510ed214e02288529103011465a4871808a39ca432c02f008a32ba3f6c04517911f3e0228ba68f8b173c8ea89651e811db62ae8b7520ce289a176c02f05d91c960f881ed0e491b6636c8b4e8e4b219415a46d996b2197465d464398fe2d42309c1b912b90cde19d8b8d066d152646d8b2312b62d022a1cc4b15cd09de13b8afe882b46b419b43c796de2bfc5ac8b4f15d2197412942c5818a4d9409a42b18aee3eb421c89bd0aae19ec9b2424d86d60dc40bc8eee806735942c18032806b3594019c0d30e4900c630b861b002100be52c8031006a0f1c51e802f18ba09345228033147213fc2af8542806700bc62e83c7147a00c401a803314c200b452085070562152a019c2c5149a276c1a0824d148a00bc62e8b930dea0f1c51e8033006200d42fc84150a96158c3fb8a29064a31a4518402f913e0f1c51e82c5149a184c518824d148a00bc6818a28882b00c401a854918ea17e420a402f805e00c40e983450ac6047a309c24d0c2628e444f82c5149a0f1c51e802f006229142af8d03145227245164613913e0b1452686f5078e28f4017803118d228b4514824d148a158c4e445438a86242415884158c2629821e3ca5d107e0b145268bb7058a340c52642c5858a2962148cb8f04e20a42162ca2d006600d452e883f106a02ac52a8a61146a1df43728d4900b90ac630185ef001a20f4522424d90822972063c6750ce6031a122c2e51435056e1e383851b76295c0b041578dbe1ac45bb412584e209a40b0815708f601a208cc081010604e46e540f5966620fc59a4091926a11ba047cb45166e2bac55c85c3164d01160228a68811710e464b406f993214e420e8415000e2eea036c15b00d101ae1038696809320244114045808a2a52023c0d90231011654c87ed011e2a04035806d008e01bc0228049011639e454c883f15221b9440e877d1ee626a460a8091150a00742c08f3f01ea29f42a385f326090246035806d008e01bc0228049011639e454c883f15221df43728f73135230544d68d150cba31c468f821514da02ac4868a71074a2034410408f90822a62046c40f0a65022e54a824d008e0124035806d00de0114045876d0f8a07fc046808f0dce245a047c04700de0124036804500d628340478091056223544d68a99107e2a4407b87350f9d02361a08d6b06922992045c7c5011a21c4377866f03fe023c0458091152a30b436c82c5042a0a243558a75003a0494049881d107a29e45328f7715020d248448d2104890236126843910e2220454a8a7500e62a4453c808f011a024400e80f7103a00b441e8f77150216d42f7855f0c8625c44b98c0b1ac646241ff8c870da5220643886ef0cde093420d8e4d23ce43b47908a9490e3220454a47ed906a2a723e8c83500391f164388a6515322a54126883f01562a4453887d1069226d442f933d0fda1f1248bca91110320fc54c47d1808e01bc024806d008a01ac50687bb01ee023c04887d11ee61ccc39a86df1da62a12438cd0315291fb61c68ec2849b2a641268a850fda1ab454a4801982202a47bf92408d5b19dc3a786b1182202ac7a886ac849b1fb454a824d06820d24403858d14c9093654a880115221b9c047808d015621045388a81049a0f7c76183ad071a21c47bb424d8fda19dc047808b1226245446a8d63049a252c7b94871815629c4047808d012221c439987d5135a26d446a885f05620f7c0ff87c5874e1f12438c0ab14e20234048881b0b66) (ReplayFast.packedGroup 6 0x2d3c0418073264e0afc13c839914160f0c06a8b6f0962366c3ee801916ce3b645b044b180e6099403d8679196109e61778baf0ffa19ec13c444796da083637a8082821718941b64083841a020c0858447100e301c1a0904b06a612c45b48bb703f21b5c3fe802d0cee490a36bcb270fd61f945a88ab915d62b4c36b883d001a15f49b08c808daf2ae457580e5166e286405987eb0fd22d1404788e10d3a158c5e985b90d4625444ac84e9098231644538bb508c627241928a1d07fe09040c2869489630d4c60382d4888f2e0410644418f461cc2085cb6b0419020e1068073151a0834055807f0dae111c0398841107e02cc23287e5008616045db81f9106a11043fe8bcd001a36d471480830cf219dc98884b100f6274c4eb84210a6e14d447e88f718f225d41ff85b310320a7c18b81ff021626e478289490ac64ee434a49b993722c72085c7e90a823712041c0730106042c50f87fb0cf619e433b807b016e05b42f186d4943f02143fe8a9f1b3d110605580730b9e01f42d484410cee298c6fd44418b9e110236bc447041a1744039433d867a36ac4f28aab1542085410d8fcb05ae1b5c1c787730e2a0ef24a4cb2d1af62b82223c0730836111a368ca551ac1111e10680730cde479c6cd8f20841b0834502867b00e619e403d87fb08ca2db4166812b088e15ce3688183956e2c94039807b000e0c5c1098cdd250e060c2d985d9166a2d0c54a8a270ae51b4603985e10a3b105c29c4447869a0e8a095cb250cee2d8433d80730cf201ec3fd8465059a1fa43f28ae90da215fc54a812b15fe0e6481e8a0b06822b44109932719ba260c1c4851d10360e9409e8a1e825701cc2bf8a9515d22c9433b8b610cf619e403d87fb08ca0b343f487e5074e04ac09e8949088e0c5c1a08ad119ba206c0c18a1f8b662cd423584690b3232945c6494980e6001c2f0934282570e9c039857f152a2c9433b8b610cf619e403d87fb08ca0b3450a87eb0fd21f9405b80d902560e3400385e1217e1db459a854512a231e44778c1f129104ae06c867716c219ec039867900f61fec5a78a150fd21f942238317068204ac568821319a614d47a081e904f623d42d98b3511e211ac2338a410b311b4603986d115fe0e641aa84468da32adc5748b250fd2331447d88e313fe2a545138cf8841b281433d80730cf201ec5b6820d065b15ac29a420d80e619ec33c807b15361fec2f085cf0bc6366c0038447062e0a3c50f8355020602dc368816d20c604e454b832d087e083442446d18cf619e408187fb037206ec19f86d10ab5287e33c867b26ca308a502c1f90ff927fe03985d9257620e43118ab6917b103c45e468598f601ca311cae916de11943f587e524f61ee447b89d31902400c2f685a9166918160398d9b10322a921bcc07306f2366a2b9c5731a4502ce0598a1f089b1194166c07319322aec22642b985724b22059ca1f01660b345b78837128d0cc65928ab701ca0d143f587e916862a5451381d317a61a8c4ac84c1114e2ed450e8e38859b287c0598331164a2d3c50a86df08ca01cc3f48ad10c461b8c5b38b5903f21ed44ff85b30b9e178c6cd85d9166a09ec5a18a950c0a1a1457f8e0913a2275c4ec88f112ea217c70c82cd26262ada166c2cd16c91a1659a800708ca01cc3f487e50d0a04f4881859911e227446418c6d15d20e946588bc313051a160398c1324a601ec33c92728c0b0cc450f80b300e627fc2ec8a951686366c13d862316ce178c5f285cf166a16cc2328b4f15a21ed400386df0dc62d640fc8b250d0a28543f487e50a623e5c993860516c2119c5028aff20c6494c1d2813d0d4e31b2502c7e90fce1f9470489d111e2265c70c859910ca2ca444049ff943e01cc23280b30c462d9c5a78ad10f6a001c3718b590dbe206c0fc80730ec22f9406a8317042601dc33d85c50dad1ed62f0875f082e4cda198ca1f016601cc3da8b67169e1b7c2b58ad10dc62d646c38439180a06fc3ce8bbd20760e8c021833106a9226e5a185ed0be633b459a47b58c4602ce36f80730fd61f9441f80ab108201fc059856d1856317c41a8c07068200345db83ad03f628143738a791676226c56446e78f6a1b9c4ff47b5959e1b8c5ab40b380e6160454380ab00fe1b7c420883f0fd220d44038c07001a0d4c3da80b31722236a3dacac30dce2c8a059cb5316821ed42b180b296a71b9c5bf84d715792a1e36f884114f22c745c08835100e301c5a9835317222a1c5704b8f920e227a2b9c7e90fca25c44b78c7911e215142b98598971b1fac1908323042e086c07580ed00892e0e92d85e696cb383424984c110a629125a6cc911a32017a50fc6df143e2d6c5b28b4d17022db25b2cb510dc62b4a50fcb6d00e62d942c086df180e201c50f835316d20b56422883b05a92d960398b6516d92e062c0807296d701cc5b2c58122e201ca5aec0730b022d320ebc3c903ad2d360398b47883614dc31e90ae957701cc64c8aba9673106c7a144cb8fd21f9c26584c91a5d2aee618807301aa2aea599c1bf194d2ca60a68a390e212c869a18072963f160c29d4b17882e3d0a582c67f0e5d1b3e6b38833067e1b3c11b4a93875a3a4a226c07323aa10740398c990a72035431e8d0d0d6e0844107806900f612f42268a9295772aec3578538899f059c2674af381ee399256ac6730cea))) (q (q (ReplayFast.packedGroup 6 0x3c4433e884900f61c2c13c420d96de0e6457f83ad071a01cc421857f16ce2adc3be82d700ba0d2482e40c996da20e4039811f16da20dc5b3821902b21fec5688b4f006a2d6405987e51686083414b8b610e6a1dd401e89ad135626d447e899710be2f7c128829d01a62adc1a48e6d01920e3454b8afe853b02cc039853907fe1a540ff8765062e299c55b42978ff62db40398f110cfa01ec29c91fd1036337418b420d843205643fd8ad1023e00d45ac8073041a1dd45908b6106aa19fc33e8776843305643fd8ad1023e2db401a8b590166119403987e70bc2366c0038219106e2d9c16b829715d234040ff9327053a187c3b987750e5a2d8214bc073023e2db441b8b670bb22d0c2f080070b6605643fd8ad101062cd401a84650fd21f9457d8ab703a60cc414b8a950c8a25bc4bc88f110be16647369117027a0d746378afe852f2db403985e1000e1fec57d8043106e17642b5829686632db403985e1000e1fec57d8043106e17642ae8a27052f0a5c29884e1059b189c8b2429780e617840038d9b0ff60c5c1bc853704164c9c20781030d021554415872c843301cc5b685d91686366c13d85e1000e16cc0ac87fb15a2020c59a803516b2285405984650fd61fa43f387e516de226c14b82cd156e010c0e983491c1a191427484930aba289c15f8ae906622d84235878709f235bc4e989d10432345447886bf0b32108409e8a410a5a494c57f43318ff601cc788867d00f6040c4e580b70aaa10d40dd8630859b01cc3f58afb1f762ba41a082bf843e2d3214bc7e9052d05666b38158852f25bc4b688f1182a3f847048afe84f32dbc0418b35164a180c08f8b4f16da00d45ac80b30fca210c3b684cb050a09e410c82970e922c845b0846b0f0e2a4214bcb6d08ca01cc3da91d484f3020c59a860316da00d45ac80b308ca01cc6b78b610f6a1d248ea415995a22db40418b35006a2d6403987eb15d2087c0ac8d9b04f22d9c41b884316de2d0c5908a37169909e6039811f16da05646cd803516b22b44232820d0ee61dd45b08729102e27ac59080d506aa28ea106c2d715d2047c5a7803516b202cc3f38d1f0c3e345434589ad20e90566568820d006a2d6408f8b6d169e2ba40ac8b43043e020c59a87eb06862d345b7883716ce09e44c888d9176a3ab49b881ff14162bfa13cc03516b2087c05984650fce0a5a106c03516b2047c5b68b4f15a22ba40ac8b4300ce087c059846500e61f9c0698ab7068e08345b7883716ce0d5413c8991052f347c4528773138d09e65ac8ae9043e23645da862f26e207fc8298afe841b00d45ac821f01062cd43f58b4c82b3210c41c8b67259e2dba095c0671b15047e23282cd16d9020e5b6802d16de01cc01a84650fce1f942e785a90bda020c178890b1f5e27ac5f28b61079a056498289d1132e0a5c8d89346810701cc23285cf0b5217b42d7813d005a2dbc3f587e515fe020c40d838d15263822041c0730b9e11942d484410c9e00b404187491091020e0398083102e1ccc2e78465253e14e41ff85a9169e17b40168b6f006a2d640598b611b7a274c47e869503fe0c5c2078d648107119403985cf1e96173c2d7929f0312228201ac0830dea00d4039856b006a1194039811f0a5e29443fe92731ac9047e2328b6d059a047c09582ef0ffa19ec33c857282572c9408f8ab715d22db401a808300e611542bd85391fc62d0c2d985c31669047e01a858300e5041e1778afa806b01cc0838035088e041c041820d023e1ff4366812a823f01cc06982ef140e2bea083c20d0106047c59286c90aae041c17791530ff9041e039844708ca0b34106811f164a041c6c38c05037e43346538a248483001c0b7c5e1162d047e10684470a7a047c51389ff041a14f408f8ad1088e01cc51385d910862d9c059846505de05bc15f890b166a20e43998b6f186a1dcc579867717c222ca08fc2790a7a111c10680830fca133c1788399023e1b2c15f8b3504821f741928b6f17c6112457983a50cee36ec45943258786222c637424187320bc429e80730fd21f942d985e11b3617645a18a9518ea25444788599027a0e242589252823f111c267839905e214f41068ab700e61fa43f28ae9023e16cc2f085cf1b36176459a8b43152a2f4c4a888f10b3204f46098bd724a5047e1068447099e09e423282cd169e242c3998ae9156e188c55b83450a7a02cc03985110fd61fa40168839166a2d0c54a8bd303a625444ac86a318b2229c5da84c1023e287419283310482247c2048694899f14f41068ab708ca111c3f48aff08822cd42678ae927f62a543019352899f0834232844708822cd413c853d156e01cc0b785b30bb22d0c54a8de918e905be17780830d9605bc19f80730ffa2b6c29a418380f614d20b7c20d088e1194166844105de020c03986cb02de060c19783a30ff9060e177818282df0bbc535816f067d110603985cf25cd09e629e820d156e119422382cd010601cc06c80e515d20bbc365833f04f211040c181b902de47747a0418380e61ff433d867900f602da0b7c1b90c2605b40b78065030511061d2820d15a20bbc2328447059a2d3c0418399268e389c1e183c116de0afc2678b671db22d8433b8440899f01cc81287dd0bc2178c302801503050afe03985cf1e9e32c45d7867b0cf2133a13cc20d074a2b442328447059a) (ReplayFast.packedGroup 6 0x3f6419b8b3686bb211400e86fb0b02106c02f84630cae41021a3cb2f0efa2b143728add1a66087c418863f10410cde40e883f003a0cc664c8f2086330b8c1dc883085f303d459b4197832e0e8418942c19106233411341cf9c323c9c0e7429d9da2361c60286f30f36154210cc25904ae107a059c92b1105025e67d8e7d1cad020e02a892480af0be419b4047819a040c82d403581060b04041807300ae011c5758219006a0d3c177829d0ffa416c4f0872701660fd48d79161012d0a760418057008e2bac0398581180e1bf4177834f043200d414e890d17ee0e940de8109274e0f5c1668414853b011c02b8aeb05de4602059c2ef069e01cc3fe92d10f6e02cc095c07b1aa642a2059c10903ee3af204bc0732082041406a82ef0ffa010c2c0834f012e179c09584b308ba116c51f81f7086a43845048f1c812f01cc2c08c070dfa11e202fc41b08be118c26a8097215d015e0238ad3016600d4023805700be020c07b829d05831bec5ae429d8fce2da45ad91ff2046347a02fc05704320c6c5198047010600d4059883b16b6087c3f587e7001a4844712805e80af020c01a829d00ae19c417a86f70d09015e14e8219063628cc0238083006a02cc23280730fd61f9c5ad821f058223d447c88ef1762347c361877308420c643a68d8d01aa01cc02b88bd1ac9015e039833100ae3a3a198d019062e07c4993873086330c6c03987eb0fca1ca439687fb0cfa19fc128932700f60c5c4f0838d107600341d9836b00fe201442642c1843e017c41d800c853b086418d8a33008e020c01a80b308ca01cc3f587e70fca0a745b482d705822d6c10f8629001a00b441e8b8106321cbc582872d0ff619f403d87730a6a14dc30f84b703fe2e0a18ccb8100e61ccc5a889e30ee61cc43fd867d0cfe01ec66e831700ae14d2160c047053a2da4041831b043200d403983191aba0b04149877117d612e49709041001a20f489e4319a64e09445b482d700e61f943fd867d0cfe01ec18b89e1071a415c03f8b811d7d0b06023829d01060c6c01a80b308ca1ca46ae87730c8601fa14ec083006a01cc33882f515ed086601a8083008e0554039858506a60c620aac35302aa17a45b4415580e60d4c2c280d30a161eec0198fbb062a278414d81eb012214ec5f585d70e4a0554870908122d905563dd884681230d4c5e7841708ae1ec2023c083008e01360ac8072808f020c023844d107e00d405987e7009a2d5c0558091159e055447c8bb10d86087c9d38ae682ab4e9c6cb4091810601cc023883f089a013441a800d006a2d5c04880ab00fe0eb442088db08421af4567834902aa38244e988f7274e0b020aac5ed223e4702048c08300e6011c41f844d009a20d400680ab00fe00d45ab88db142221045a0870101661fa43f3805d13a627444eb89d91a2a23c44ba86c10d7e085426483eb159e086410e85a717ee03d406c815503a6404444f890708e211bc70c8053092e2d92026c0830122013206fcb8f08dd0246055807f106a0eb4006404d81062104023844d006a119441a800d053a01349d3929c809b020c232804d015601cc2c08440809b00d4041844d008e20d400687e508ca0a743be882113a623dc4ec885f01661f9c68a86bf08420cc41f584c913aa358c4e888f1015601fc42087010fd238a406f8aab155e27940268e191d2e0e3c0484345925e220206fc0831082011c41a8035089a00343f28465053a1df441089d311ee276442f80b30fce345435f8421066238a4055807f0e021f943be882113b2217c88b81d301661f9c4e98d150d7e0fac26489d712ea27546b18ac913d22b145618e97009a158c64e838f01be003a198c073106a0034055807f0fd615b42ab93a701b228dc87191e523e90a76055807f00e6210441f87e5167a0a748f881370ada1104597429d95622cf44ec885f2415013605987eb0fce1f944e989d11a2a23bc36086bf06d60db426483eb055a078c0a7814d113e241c428804d08dd09e641a800c849721ec4d18742808f020c41a8046847b22bc90d42198fce2d5c5738acf1c4a4e7a106ca2d1351011e041807302b2020c41f844d10820834055807f001a01f407b803501661f9444b821914f22d0446d8b5f01ea413c0aa8acf03a6067c1a48d6f00ba0d3c17792d10486274c12280b91146011a10cc07f001a03dc951800d112e01fc039856d01ee1f9c35f86c1084208542a985570bda06fc06c8e090c62274c74488f7121a4dd46da8a3723ee3b648fa420d8106003403e883f01ee113401a80b300e61f9c3f28e29260a274c47e88f71a2a02ac03f8159112e1afc36084c907d608345a088db164603d46cb8acf03a6067c2b1834f05de0d2411e82430495083603f800d041a2cc45598acd05ae067c59f420d842a01fc006820d23ee36d451b87351db231948fa91d70fda2af2106c34f273a24345fa81bd14ed05662c080331455047e68a88a481931df461a408382b22b4408f8b4f16da020c59a803516b202cc03987e5043203245b7820d10361ccc13c8b6710921df483a8c35135a26a45928d15182a15a44dd8a7f103d09e60398b6d041a206c13c829797ca0354196420d96de1fec5b68083166a00d45ac8a1508ca01cc3f587e90fca0e341cc8aff075a08345a1889b026e274c4e888f711de23c49b8836d06d604f42c9886516c2)) (q (ReplayFast.packedGroup 6 0x481417a8e1b1065017e06189df01a2024c00480c302261604021805e822720f45a280d101262ae45938563001200b4470869d162a18cc4b88c79069e0bbc751938701b2416a068c83b001203449d3811281a320f40168aeb02aa2ae40c885750b02034459341918012030c0aa8ab916b62bac5a88b690dc2044c41e8b45005a03d45698043088e087c21d81fd08421fcc34d838d0cb22642068cbb901a1044e0048b5b16a2197441e8b45005a03d440e8a190a8e055455c81910aba15d42c088e1164e01cc5dc8b151bde0344575869d1a4a25c46058c7911820d3c38f8e331d46393c5ff8f9f1076173405f8113071a03dc8ff86e10da109c63708989135631cc6df89f310a23caa0fac6e10cba240c45b8edb11863dd44c489ab13360a9c1f288e51b7e27cc6bb827483230024061883b23fe2da45a88b5b180e280a0aac0c31d490026681800881cf0af4479400990762da4061883d168a00b407a8ab90d3a2edc4708b2701ce141c2b1858113b62b4c02181f9180e0d04575913d17a61a8c4ac84e9114e217c2318009222e39b420b841b01720e941c684531e71039e41e883b176e2c9c34e8b69005a2ee4655808e81a320f45a2802d0b8603d2061c6fb0dfa030c8ff86f516b62d445b484411405030e56986f516b61104575821f0dfa2da437d8b510dbe20f45a2802d01ea28641a180d111c22c9c28380c3005a03d40688b270a0e20f4470880315a6110457583430dfa2da416b86f516b6087c37d8b510cba1b7c5a28a1903fa0bc40c8877f0f0208ec361842702aa244c48788d518f23ab44e081ff040221ac436831510a221fc05c80e705ce052c43e41558dea2d6c37e8b69107a2d1436f86fb16a22b4c2208aeb005a03444708b2701ea141c0aa81910f021dfc0fa81fd05e20434401834305ae087c7c38cb7074a21fc6d4886b13c200fc05c80d319fe2c5491f8aef11a508ee1a1898f1322238c46c885f138232dc20a419186860b5c32e8d1f131e264468a88e311b2217c4d689c11f0e32dc0c841f5805a03d40688b270a0e20f44708ad30dfa2da416b844115d61bd45ad86fb16a2197436f8b450ee61ea43d38d1f0022263c4c88d15033a238c46c885f135a27047c381918fa621ac1d784eb10fd03464018ad30dfa2da416b844115d61bd45ad86fb16a2197436f883d168a00b407a857501a205540fe82f10ea606445dc8b150ee6140468f89e30c3e262434681ff183207d20fecaeb0686087c03f92d31f6906460168b9f05e2064416280170cfe09c46d48be1095e1cac11d84771abe477c0fe42c5858a19f46ae40d18aea200c569844115d60d0c37e8b6905ae1bd45ad821f0df62d4432e86df107a2d1434e84550ee603441cbcaeb00fe3ed41d384fa81a31fcc1788b9f071a0e5c1f080d11226278468a90cd183a1b0a22acab915a62bac5ad8b510cba347c32189911602217c53387f2888f2c9c28388e115a62bac1a1821f168a2864061cab90d3a023c5e985630d4616d42dc849d12aa256427588631762229c5da82d10326030a220c6f516b61bec5a8865d0dfa2da456986df005a03d416b8803088e2c9c28384410a8e2d8c07b91ff007a26b44d589a9136a23f468a899710be2e74702897d042a00d44869081117e1a4c1d2807f06be3d7a0f5c1eb046d111e22088030dfa1bd45ad86fb16a219745b48ad30dbe20f45a2854716c647fc01e82ef135a26ac4da88fd132e217c70280350d2607fc6688315071a39b46c98ab888831bd437d93a687e719cc6ae43d18ce60fcc35842f385e62f6a1e6c75b17dd0bd633882f50d650d1e01a8f3c866f17e42f7800d005a03d218cce3b1c5a2c0a17cc28f1b350ad62f08d9b0b9e44348818c12854b106c0639192852317846cd85cf04ce0ad213ac80f0eea38144be8e970f9a0a9420440f59742025a068c67f0521025e59b83cd001a025c18c90b8812f0be404b8b36815f1e0c44f409781ea2c1c04b8add01a202ac05740d1958a0d24555858507a102be006827500fe025c56e8ac505ae0cdc5bd8b2d13fa02bc597877d050a01744ea89d91ac6217c83a87d30e821c52057c0f502c62c1a04bc00d06362b141a18347066e2cb41d98ed9166219dc07a8b07015e366c04b91171a062aaa04bc3b3158a0d0c489890f11ee3054641882116321dcc04b86f100fd02be006831b158a0d0c1a38337165a0ecc76c8b310cee03d458380d11226243c47b8c151906208c58c85ed2082349c04b911f07e202bc03f40d1958a003419b8b2d1db22cc416b80f5160e445c1ec8aab071a1614068801881eb003459b80f5063302ac71640f5801a2cdc07a883f08822b742888ac5015601fc22a88110686111c681831888ab110456e800d166e02ac03f83b905c603d419b8b2d0ffe1154598865f1c6e3faa22ac44115ba2b141a1844115ba003459b80ab00fe0ee417180f50a2218d418c86771a061a7c55591a5163238a49fd444d8e2a35c2220cb37088218d400680ab188202ac03f883f01ea111e5558ac5075a445c4878c15176e4b14597411d981631e408e44418c6a38a458c800d08822cdc59780f50efa20fc5628337165a1b8c05582ef069e38b448c852b048911067968aab001a18d471485110e3a03d40558ac500fe09d48dd8e08882b21bc44143d7982a320a1e6c84116550de68608820866f) (ReplayFast.packedGroup 6 0x2c2407980f50a0202ac03f8813001220fc46d8ac7167a1b94556835300e60b5c5008b3b106a1974006929d075a1df402e8ed9050a0bbc62089d313a2275c58d8e291a2a230447883bd0192324c1228e491ea61e3c175849f0e8203645208a1b141a28840e3888e899f002400781591559132e055807f222e0eb426341ed815601fc0cc82e31f7e395c75091d6803b160400e41d983da0762263c37b08cd12e65508bd3158512ce63c850717a6230432f8ab28963141c9d88544895f20fc004446180fa00221bdc83500110b7e24e8009107e003440580f7260a0b7c8db837b13aa11846b19092893b002441f86e714f22d243728ac8892f1fa401a85968903414435040ab81560022117c22f0b6a371223cc80b107e25c44b68c79182a375c40f84778842055213ec27d200508be2da8511234a01cc81489d313ae302c63c897519ea0ffc1174471839a0edc1ed446d8c7a01ba233c00d16dd118e235846714f9115e0ff89ee88ab4194397872b1b96137c09c44538ef62dca228c2ef0676375482d406f8a7201bc20e86af23a901664298058888f19fc7d9409d81420272220c34d05de001c17d8a22846308c44f08c2f0189104e33a866f15310c0e3fd8d650606104a216c3f3257106de178834d07860bec63781b7067110364af82d3080a29321f8c0d919a509d613a846c87c3297c9b240b3816610b215ac5e3056903d607a8b34872f09a42ef41838cc22922046c08d030504961a68c3d1f72282a036c26f04d204940088477090201b21aecd87180a3f0430d90cc86a300245b643158dde19bc502430195d20666575831515d620fc573800f15be20740cc8c8906010666575819900fa16047a784170f8907ee41f87d08333066456c8aeb107e07ec551800f15be15940798ba915ba074c0558af9062b20d45764199989607ec5db800f10e60662180c0ab15da2af40fd8301154506665758aed0a86066456f8abd03f62a8c055830195ae20346da91bb1bfd08fe4bf830083f707ec0ac8aea83f748a45708ad915d620fc573800f15be01cc4f6883515da340c57180f303f61df432e8add17523224280880b1e92274c4e889d513b22af447e8c0b1a2a380c4788d6310be0b5c7a98f8d20aa1a5c2938c71137616642cb8e970fa61d0404f823f09860fac7ad8a208603121433b876f0a7237ec1f887ef00210bd633b8d5c854b160c15242d5883a103201bc0731626140401b42c5844a0ebc19042a7819e2b545d942a188ce16ec2cb427d9802375a13ac8551265037e301865d17e6317447489e7265e1e3c6598597084e037a0a4c67b0cf203140a4409d813a0c8a061c603182a23a461f80c30b3222a40a8422f8a2246943208dc509d2330479841fda2b20fea0d1c43f15ea156a0cdcd2511b5063e60a882682d3027c0bb8150823b30544748fe0812f17cc6a88cfa811f063c0ed405f88d6119c12b8a7c801f2104004c00902d2003c69a8169108a003c58a800901e6025c28081690dfa066c039805f16a22dc45a28bb913ba023c59385eb032204743e18c6d01b20e9446b8750811f15d40b486fd180e317c047411d93ae25d44e9800f162a01cc08e86450b1a3d1c55c419192a231e460c89d319ea148c2028a64823b274c08e89d682d30024007816882ab1dcc64580f68203274447889d3181616f429181770b31030e08082b3113d003e06185811e1e003a0a5ca391101045e263811390fe4cd2061c00f108a024400482d50ada068a007c0c3001e024402184511b0e194469540c380be003c2e880c30012003c02f92430cee2c9c6ae870100121d445758b7101222ae403f9265198a23dc4e99003141e43f47c185ed1e4a1dbc03dcf5700f5024e5788e56801f2b4c004805f16a22dc45ad809321720a145b482d7012e1b8432e87db01222ae450c811720563d4c0898b270afa370c1de80c90f1e39244ec849f0276003c2b184ef127221fc48b814b03922a3a08bcb7116b642e41428b6905ae1b843ed8bb11a2a27544d6893f181a04046d387d310fe1cfc7bc411380122dc402f858101222b4c5b482d725c2010c04990b916a22d6c37087db0842154c2f6881f13aa358c6d387d323fe13a45ee40d189de01544a040938126030e0048846812700245b8805f01261d9c846811681274eec2078afd1e490246004809306a2161402f82ef01a61d944f0820b09b202442eb853a8127024c546805f00122dc437e92e081271bd4546408f908a002416a856d01e60c0202fc0090df6017c2ba808f108e024c20d90af0a6e458433986751a1e2fa2049c009003a023e02f86fb182e0d3c02f857524520b5202fc05f0fae002400e828900bf017c004808f09a644841ae408f80be024c55c8b5b164e1bec0048b71168a1a742b1808f0b0201cc0798b150c66030c4b8896d1816305413e8cf506560ffc542408f957e017e914800916e2068c2c388450fb60a841174009805a20f406880090186017c914808e818716cc7908bb8801303440618575168e034491480d110762da456982d700be2bac0048b5b043e1b9458a883d005a2ee40618c17068215d45a28ab90d3a010c2b2839708760bc42108435022617b43228bed12e23454885411381a20fcc178800916b620ec5b486e5018620f45a281131d8a2fb484c910b00222644865885f14cd044e1788675041e))))) (q (q (q (ReplayFast.packedGroup 6 0xd3c2c8801d19fa151c00d800f015600342f9891913a6345436086bf042a10845fb890d1d1206f4318911f021204aa0aac04d00362c3c5538b0b1582002441f80f716221cd46d3810f99b6132a054c0ab00fe0664171801d009a33f42a3801b146e02a44f48ac915422b341d384af01ee2b3c3738735178e088c004810f18d607d4286850f000a09c44928c59132e1a442048e9c821f1cd402680f7033202ac03f83a7068e09e2054c199015601fc1d38a37015601fc0cc82e3009a00745d588f91762002404bccfd107e03dc24e8d1e809b007400d80ab00fe01340aa8163001220fc0c18097161a2a9c5888653158249a49bc4097830600740aa80f3009a058c00480a9033202ac03f80f5102601cc00d8501012e15945588aaf276a2a8432e8e3e812f00740aa80f301ea060c0268163001202a40398501003616d4055807f03320b8c4098835001a36d42f98253012e208c54089d313ae302c47b89750a462fec28f89b71cae06841f3809d021e0fa43e78ab08307013451b8163803a4fe2054c0ab0df602a20aac1830012013451b8163003a003c055807f107e20d40068db5101a05548f841638e8e060c257816283071d1c00e93a682c701342c0816302eb35946db843116662fe20b1c58114c6023452b8afd13c20024055807f03320b8c0268a370086160400e801b001e173c41a880301ea0c64006843b0be6225c2108919057e274c5678ac91a2a26ea0aacd1903d904d625d8520809b0dec914801d274e00240558db5033200740aa807f001a20340078353003620fc026815901f247c407989d313ae03d44088e29181625d412981630d6a157c2da844919ca191406c80b9038a163409a4155815601fc006880d001e0d4c00e801b0af231042578847033236d407c804d02b20b8c07980f50be637fc4e888ef11e2035c4f581630b6a14042cb825308ca196c97587290e5e13946db815482c7470c586415584a24c9c661836a81af018c06786a4812728a42db859a803b0074004883f1a062eda00ec009003a09e203ec71104321c3a00ec01d1586006c004883f1646003c055807f103a0eb403e82ef1a062aa439091171c52243c60a8825175e03da03ec01d00122b0c75d801b107e2c8c055807f03320d0c1d682d7103a445c0cf8913121e03d447b8c1500fa26dc5c48677042a1dcc4fb401d8012035c41f81550dda024c41a801c82ab14f406b800f1a06469441f8155102203d4039801b066e02ac03f8163162215242da819903360d3c1778ba312e2302c5378ce482c7035c681815501ea006c055807f02c62a9c41a800d10ea2b020b1c6f51a0605d4021816282eb055407a801b0b6a14f406b800f1a06469419b8aaf1a4a11e413c416382aa03d429e80d7001e340c8d2881100e609e400d85b50dea20fc19b853d001e064423c822f08ee1502049c83f100e20d404941498ff605220aacd0301ae00b469a800d001e006c19b853d015601fc0b187211c5605544e98c791ca1058e06b800f0e3905564eb897513a223bc4e98c7911ee302c29e80d7001e4694016800d0b2201cc00d8337015601fc0cc93df12a613fc751926b20363f14004825301d6060c03e8aaf0dda2002049c00d001e01cc00d83370a7a02ac03f834106a60d3c8d281991b6a38ac171809313a6275c4ec8249060e03940768c0b11ee31e44ba885f09fe3cc446d8aa102f6094c80d91071f960fb41c7858a81af12bc06b802d001e02ac23086771eae1ff46b281550b9e211a0aac4851e3e08fa06bc0d7095e055437686ad001105560aa81990156340c00d853d00fe002441a800d1b6a30e44e988f7053e03d40aa8199003602ac03f8c3913a631e45e989d910be23dc06b86771a0614f437a8a3717220cf20aac0d70cee340c29e82ef174622ca06bcd0301ea006c06b856315662a8425789db062a236c1a78aaf02ea066206bc16302aa03d4283801b066e14f400780ab00fe06640728ab3095e152414480d7154205d6055807f05c6204c3dd873501ee369c4d689ab03f612ca0aac16301ea006c63a8959176a02ac03f8199146e334a00dc009106a05d41a78199001e12bc5a080ab00fe071c086824516363c1447b800913a623ec47180e51a0e00344068cfb171212d48f88e290ee619dc00d880510061f140aa8e07234a32f2122c4c7015601fc0ba834f03320b8c0078d07158e12bc5a081c706922034122837700ba3f6c4e94377815601fc40682e3158e0d2407b86770d3d091659e90e70c5105d60078dd1001e05d459d837b001a0914055807f075a203456387bb1db22cfc1de837723e10ef60ba800f16fe2b1c055807f06f6003416b824516360eb40e38349021a274c4ec88d511ee217c78283d9071a24dc66881ff048e08545fb8bf500ae343a0bac37b001a003c1228b1b015601fc1d6880d038e2b1c1a48a010d060ef459e84af16823a1c8f882d70dca274c4ea89d91a2a358c42f90750fa60f7c0be8095093e072412586650f1e05d21dec00f1ba230941bd87bb003909166fb80ab00fe003c1bd800d075a20340e38ac70692280459d8245167a1b8c14284af16823a1c16b805d13a627544ec8d151ac6217c4dd90750fa60f7c0be81850986072443f4245838e04342a78bb682570bbc4f0812b20b507ee01a9356838f003c5568d03099e00240fd800f099e) (q (ReplayFast.packedGroup 6 0x141c528829d033d0f268aa8cb0801b043c1b28467001a0f22049c36b06e2189424a400d86ca119c1d68357021e17cc1a881f110121cf439d865f04321ccc47788f100fe003401a87090a76024c2cc8333211d024e2d9859310360e341b7400d86ca119c1d6810f0be608640f8873b0e7a01fc4cb88f10d060d44404856d0cbe1ccc38c850d04b2096c2d985b9001a024c40d885307c6053444f84bf000e123c3da407f91e223bc2f988090f161e34383870509b616e4429889f029a01fc3fb83708a771fdc2ca83708a1b1c642cb825b0a1a003226dc8090f161e34382859b029a051c4c54495829a227a16cc3dd04b20b6221fc43f0a750f264e8813686cb1a0c07c856c82170d94520810b12510cce09182e900ad07f640788f1038e11ac2cb41eb884e101424a41c791e2240c7c282e9148104d62b980f90e6604d40e380850ad9076e05d81ae810b0f24040808505de025c3d492a50ffa19f40818047067e0af4831872d090e0194256816d10360c2c05b41c7a3fe0ccc30c81c6826b03e42b983510e66004c2b640638b6620647cf401387f60bbc04b801314ae3c4457e8103016e1b3c2ad81b903ae0f0c41684db02da018c4d3401390720bbc04b81fd0f4e14844169007110e041419c81eb046e049400b867f03e61cbc243806503b6004c09a41fd87f620cc0eb82ef1e221ff433e81032015068e0eb87ab03fa068a2b9c35108fe35b441b856d83e207b439a81828acb33d42b1cc551a49157e6908cfe82930d340a4422d83fa3e3c41990a7045a00422a8c42b125224b4428894510b9153e336866b183223c46728cf505423e1404f847686870c041a1822e85631bcc15841498cde05222a4c7cd093e1f4a161c5710062426c00841dfa0fa0b0c0b5404f8ffe077a025c04f0095032637280c882eb15ac0ba42b19d720ac204cc5610131111e033928680db111c03642a1901e0a82209c6730825151e031921e8a8716442f3453b8b2218c2297c5910bc9004e2c880128a5b16444b440158b220052246c5910919122e2c8848a890f1644243448f8b22123a0b6c59102d914ae2c8862a81eb16bc07a450b8b5203d227dc5ab01e9059e0b380f489cb168407a44e18baa03d226cc5a501e913562d180f482bf057c07a416582ca03d2269c5cf01e9133e2e980f48997188407a44c78c2a03d225dc61101e912e630780f4896b172c07a44b38b9203d2257c5c701e9120e24180f4893b187407a447588ea03d2242c48501e911f623e80f489370d0c53641df8dc2380a025c04b03bd01f6407807c82eb00cc0ba41018a020402192c2f706490afe1a182be8133141404c41b78af61c8a037cc9900dd00b601681b6892f126c49042a18a020a8209dc34d0bf5045608a813a88070e6446440238046100a0d7c023035d11e6033925288ef008c52c412b8c4e04aa209cd65082511ce33c915682730bdc09c43a38cde0e8a230c67708e511463f2849685fb1e6472d42b585fa0ad2224c0f908cd10ee2d680f4881316c407a43bd8ff619ec119867907790fd6339867502050fb60f680f3045e1b9419843e9901a208a1e3d36517590ef6081833e801300247724037801200da1cac009128d0dee0048a9486ef002444d43558012289213bc00904ed0116004804486a700241e341578012055a1a7c0091e250cf60048636866f002494243318012229218cc00926e10c1e0048e9e85bf002493d429f80123d92144c009243109e6004922684e3002468042618012290a124c009144d09160048ca8847f00241aa422f80122b4210cc009142907ee004884883eb00242c741f180122d820f6c00916cd071e004884a833f0024592419b80122dd20ccc009162506460048ab6830700245a7416380121bfa0b0c00916ed0566159886082ab38bc28380a51dc2230c4728598825710d44c0411f80121b62077c0ef084e215c44e410f80122d0a084c3fb105e373a07cc0091fd903de232859a81e700245ac40cb85b2215447640ab881e0ff2054c009023d02466378fb905e501b6395806d0e5101fe405859e80af002450a8aff16c2053c0a38462809b002429b8313062e0fd40f8936502060d5200ec39504c2389a00dccb105ee006c05b816702c22224318864d1f81006e17b81f7248a0cfa007c2e31f62334a006ca4101250026257805700120564048400980ae00741a98f3b009a33f407c85470036003c055807f00e603cc07a80a90a02002441a800d0be6094c0cc8c4105be4c1410a89d317ee243463c80d9074a24244dc40a9803a03cc07a805706a63cec02680f701f2006c055807f162a2c2c0658ac1106a00342f98f9a812f00b407a4057895e015c00483310fa1015e00e8057156200745a48009003a2b2c0268b55003620fc07b8b57021e435a02bc01d009a33f42a3801b015601fc08480f5015214442da850100e6002441f80f7012e0d3c1778451093a315c0ee8dd5121a015c1d281bd106a305c1e9800d054617cc48c908f13a627441758d3b11fa23c462d8f850b2e05341f584c91505025e08480f5015214042888073009a151c0cc801d19fa02ac03f82e30ff22ed446188e3116e2ec445f897b118226b4004883f01ee006c021849d012e4dd46cb91991db612e439a87cb0d2210842ba8db08213013423040a9815205542c08c070dbe1bf41bd804d01ee) (ReplayFast.packedGroup 6 0x119c08785fd0bfe17cc0558683051207c4404865f04320eb403f80f3001236944e989d111823a9c47789970a0a063c12c825b0089063e1b58cb907220d1203fc467075a0dec08785fd0bfe17b440486831eae01fc180818f1aca10f42ad80d903721dcc3ce882101f6274c51b88f719a506e61f183010d060a2432f8473042a08d4117834318360a8c0f485050089063e5d2813f8ffa19e47ab936515b60d5203fc2ef031500e639981f10e761cf434183510ada0d9400680ab0512197c01c813f0372119c1d682ef06ae202408782190e6608bc0dd8191069201fc3fe8f570cf2040c5d282d904660cec0c785b310360e341858ef1016e244409e8ee8831f34944b68c1507d101fe2da8d2512de25b403f818e85b3132c24e8010846314042da89fb1a49070611983351b222e920ddc2ef069a05ac0ef907d01fa364411841b988ce067c27f83ad101223044e983e8827f119c180868305121cf439d865f027e33ec4e988f702db441c117413f86020ee40b6878b0f1a1c1c12982190a0a140c4b28855110204fc1c888e682db1444404810f0432423c41484ff12ca275c0cf888112ea3f14093c2b1066d00e639981f10e6a1cec39e868306a20d9400680ab0512119c404865f021e0864079800900720c0409383b913a627444ec908f1a2a23bc42f8079037205b44de896511d622041c881d105b20daa0b6c25b02d906e63448dbf004105b6111889080730d440f8873d06ca0034399873b015603cc1ab86830512119c404810f043239546de85050a0613fc4e889d7033e23bc4ba81b9075a064469289310b66220440d8039122d02ae0f8816d08ce0024174835704ee0bac3fb810f00ba274c4eb89d9181634544ba885f015617b41bd85ff0bfa3ac434182890a22043c0c88337037606fe2e08fdc837703cc341828904322984997822e8157119c1d680f306ae07c4404810f032a02ac0dcc16b03be0f4c6c88922832b14440878219033e066c4fc8fc5084e29f203dc0d901fa01ea0b6c2e906ae09dc17582e108ce043c0b689d713b225d442f818b032a05243fe419588ce02ae0c88d250b66206c1c680aa831717b41bd87fd1eae038633c80e082db0eb4404810f1c1201745a585290bda0dec3c6804507c63d5c070c103174901ee484819e80e306ec0b6400d8d060d440cc83650ada1ccc00684d3103601c403d818b0a72038428580f5037633520c5c123071a0be40c5853308ce0eb40f880f31b4a276442f810f0b060644055c1791de101ee2338123075a134c40d81f11012043c055819505f2062c29981bf09f6477482f81b9060a156c21e807a837f048c1c68467021e17b426e81bf0f3a18b4008856f0a9a06440e08dff146e4a4a0e0ca511e0106fe2338123075a043c26581bf03820c160cf8c6d13b2217c069838d03223bc41a08a37060a0ce217cc50b251e03d20c5ce9519de4b6c27d40ab88ce134c40d838d03e214e4070850b01ea06ec0c58cf1015505e61a4822e81570ddc09183ad021e02ac024830113b245cc42f81490746045e0c883411de1038625591d48157134c07a8377027a4414024407189a6242a006c351033207c41b2846710121cf439d8735021e086439985f3001a048c08b80ab054601c41da882713a627444eb89d911ee23c44ba885f01c20be400883c9021a074c70686450aba092402c816f221a206c15a8179020a45bc2aa43c9854600440cc81230322242c1cc82f11d96366c147811885f3043c23385f3076a209c4e888f113b2217c4eb897513a623dc091819910120f240c882f905ee0e6457d42f9832206640da890b07320bc476582f920c50f26038810f043204340e98e0d0c8a13a42ae824902de016421a910d10360ad40898179860228dc1ed83df02f2133415441138aae040c0218a4a81c3125409140ab822e0d440cc800d0246043c1b2846703e2197c39980e1092a048c0f88469097e17cc404881f13a223c44cb85970b361c64283813d04a2067c0b7910d09160e243fd82ff086202aa070c11703320034091810f06ca119c2f9835103e2202439e873b0e6a0864399811301e636f44e889d713b223c44ba8495148e0734633805909e224e449e887f123605042cc85070ace0f241db81ad01c20c021e4c8090be636f44e888f104320734633805909e224e443f81410b32141c0cf855d13b20bdc1e483a5026206b406c8c8e839b07440e6898a879317cc6de89d111e2274c68a89d910120864633805909e224e4493887f076e05040d6859b0b32036423585070856285c627411386a20034091810f06ca119c2f981f110121cf439d87350e6612541e481d102260edc42e8941021e119c2788c668227043c0e884670be6086441389d113ae27644788975148e191c2ae8113021e119c2f9819d028206b42cc80d90a0e067c2aa843f0aad0f2639984950be60864429889f076e209c4eb89751489045e1a88199001a048c087836508ce17cc0f888090e7a1cec39a873300121c1424781170792166c24ac5b312150f2608788f113a2400c648819f07920c0208bc70508ce1e3408785f3101208641db8a39110216e40e8859b11e225bc4e881170c8d123e0f8870506ca119c004868306a206640068123101215b409e848f074a30f2247c13d021e119c2f981990e66208c4e888f1121616cc6cd859708f2))) (q (ReplayFast.packedGroup 6 0x3fc2338351005216cc25285b50b82206c6b981fb01e600243dd820b024e0e941d682df024603f465891db067e19cc11b82bd02ce0e2a093c283071a36944e888ef132e1c6423280f5027a0dbc1cc8122805300341a880ff08ce00bc170818303e2049c014815102b2250c60a8da51ae603ca0acc73903da1fdc3f587330a3e0ffc16d87eb0fee147c1ff873301e636944ec885f012a0d046798f9f073204ec13b41278fee1fd417087eb0fe200340c181f109221264251851f128630544ca8d7301e600246d2805d0e320e940918251221a0e0a014c467021e05440f182190e8a082c4d089a303a2049c48e89d712ea00a20a8c3a502d60b7a07fc02f0a2200340c181f10e660d443fa82e101620f2c13b40b1812e0e6448583f3005a20dc180822f03da02c406780c50a5e12dc67940b185ae282c6b981ff016203ca017c7f70fea0b843f587f1001a060c0878733033e0dec1a880ff08ce025c2da802f181631e428f854502aa0ffc2518f3301b233cc0a8830105ca11da0a8c34d0ae6416a017c0970b6a04343fb87f103e20864489896112e216642cb8fc506fe029c382870908d611a4017812304ee0ccc17182e906ce15cc1438095008a214407988b111fe08741a5402f814e08641ab839902a200b4455802f060103fe006835106f6067c3f88183021e07c439980ff13a6320c7049083103e0c0409181ed0012104c220890b0dd60f3207fc81d06a20dec0cf810d0fee1fac3f8810f0e6631e42a280a501fe242c0d585b3055625b41eb815881ff20741a8818304ee104c22081e3030603fc0f641ab98f215042618c0b121616cc0fd851f0f763ccc24b4159833e1fdc3f8897112da31e460a8c3f0356056212ec7390e6e2202105c055134a1d120f1c7bb03f505663fb87f1033e0dec0ac8544831732641a8414b8dbe1bac12e412d9ada44ac02340778aba3b8c19b40398fee1fc42f986a7103d00564ab8166801b1ccc0f8873b0e7a1a0c1a8856d06ca003401c814b03c614443fb82e102460a2423388090e6a043c48585b3002a01dc505925b017204b419b9059257a148c6878943182a3694636882301e6067c2f68ba4825b282c05c8733121616cc1cc87f705c214444048683021e0d348d4812d060208bc17282e70316005c650820b13a636946368c9101e600740cf420b8d060a242888c0b1a2a148c293819b0d0e39ac07986f30c75062e05c8683051214440878219018a0f8c428808113a6302c68a85230a4e066c34380ab04b902064048d7f0f1a062a03bc3410b66048c1cc851105c21a0c14481f108ce20240878219061a020417c818d041601dc1a6821303220cdc0dd806703a60cbc29784d502ce1ff433c83f901e6156c6d28867033e274c1c98181063d01de105818d027a16cc233810f060201dc03484cf0be6411c648407788ce260c1ea82a300ed082e0c6852d0416065e267806880ef0c0417382e5031a16cc3418511021e086410980670a5e13540b383e3005e214449e8877031607444eb89750052297c0cd40158072048c34183510e66242c2d9839903e215b41b2800d0296078c28882e108ce0c44189819701020be47dc8077055e01a426780150a5a031217cce27227e0762157c30105ce0b94170831301720c4428887f70d060a242338809021e0864147820b045e372c06282a307c621440c589d3181634547cf852703361a1c158825d9cd603ca0c5cb4b0a52227a03bc2e1032e0e6418885b30a22202403b84cf00d20a3c71384d504663e7c4a18c151b4a208c0c580f28467157473b819a80ef0b8418885b30a22043c2f9852f1046019c4e98c0b1f3e066c03b907c810302040ec811883c70b840918683074a0b7c0f18399069a267483141e3874a144417081230d0606ee1cc9063187a3ee4993831682971a0c1a880390246003428883650296078c27f819f03760e9416f816b20c64c9c0f4c12520f506ee00681e30a0614140f8865f0d060d9423382890072052c07980090376202439e82191b4a274c4e88d15132e08bc3718f53131a31cc42a88df12663e945ec84c91971078e1b28467029603cc3418039001a0a240f888090e7a197c46089d31b4a119c08781f101e600240f485fd0bfe17e432f88090d060a244818989118226640dd83b3076a227c44188dd125608cc12e81e3000610ac6274233913e241c404865f17b232e400183eb0d1e313c37182c083d31a0c1448e548377043c0c7c5f30a0239520a5c683007200340f883650ada1aec0a5818f0156043c2da850108ce17cc404873d043206ec4a18c19182a23a44b785970e0a11a441383b5148d06ee2da850108ce17cc341828910121cf439d865f0432148c46089611f0a05dc42d88ad0a022024460896113a6165c7c28705013e05440d48828831f043c2da850108ce17cc34182890a22202439e865f0432067c0cd8c770962230448188bf0ff206944b089d312a2250c34685971f0a055429187050e1238540d3817710522244157841e82971a0c00682890a2207c41b2846710121cf439d865f021e08640c7819f06f6066c27f88c112e2274c5ca8fc50296207a0c7c3510072048c399801d92160bc47ab87fd09c2133c33c806902ce11e400e8adb05b22e92093c809169628e441040ab8a22049a01cc683001a07c41b2856d06a21cf439d87330072) (q (ReplayFast.packedGroup 6 0x274c4ec88f71d4e217c1808123074e09dc10c822f06860b5c88390e3139e05f41ef8625110222ec48b80dd26c500be4218350801b000c0068351108615b2006c00314260d42001c1f10e6600340c1802f08ce025c05480f30cca08d40f683510e721dd4001841b01620c0402a803b0b06031a02ac41b03da03cc35b8157045e07fc5e8403b8322326408781d30432206c59c838d033e0dec28385c30d4631242dc83b1075e252a014c02903be0fea01bcd25021d00a62bb80fd024e253c01d87b303ae20ca001c02f08ce0034014809703e2203c05480f30cca08d40f687390e6e083c29e810f033216d428080730eea0d440c18733006e22fc461898912862394001855d066e015429380b9010617b40938cf3257e0bca041c0b9012e16d4280880f0432165c7c2813d013e05dc23181dd024e05441169365016e0bfc091405583e203cc0f6853d00061404332880f118623942da8775030608641ff80830b2e3e1423584690816247c492892700aa10ac0a081450d8e21fc1108476810715742f68cf3024d000e40786650a0223044cc88c311ca22fc4a185b50eea08640d28523010617d42f882390002000c23583e50b3a1c643638177055a100211cc40b123e249c215833d1a51020e280880f0b2e3e142358082841f043c0cc85b50a0201cc0798219033e0dec183819b041e14244b088bf1f0a250c2918083881605dc04142378b2e3c9c3224235805e1122116c0970b6a140440785ed07f63e142cb8e190546053420f420f833606920d1c1a3045902a600681830e6602a46b284110da5063e33786eb1d320bf43cc86b1041e08d45c582b708861f8a054c00d047100be141800d005207c40178199015208dc0c1808b00e6063c143837a851319bc37589b30d61063e0c782878dde108a141c00d015208e66b98182831f1ccc0c783ff0da5063e0cf84ff19ea063c4a1423783061ccc2d9835123aa206c1818d7281170cdc045819a831b0bc41cc890b05f20f340c6852e832f20740fd418f9012305445f8703103d02a600480f3005e066403981f1101200a40068183021e02a4091818b02b2063c65890850ce6065c023420b893a0b640989168832f4214658867302ce0bdc1fa80b7061600520acc22f103a0c0416f8158802b0bdc6589085002a44fc15d82d9086a1f820c5c19f06f64c1a054c22f03e203cc0048809005202a418083b902b3087c1808343116902a60f8810f005200bc0398199001200340c1805d0152275c03b849f094a25d41a68191066e303a054c22f0306043c10c8077069a064402e83ad13b2217c11b407781e60bbc33288090152274c6de807706f502a6177830700ef2f2c096402f801a00bc0c88183103a0562017c351001a060c40e8029021e07c4399810d08063264091807703f600bc0798e3523a900be0bc83ad03a620244338da50722275c017897514e500be3dd8219005e0a2c105402f875a08643dd817904163bc41418efa805300340c181f1005206440548467045e065c017818b00ed00be0c18239075a00ba11cc183047200be01781228473043c0e9818304320d5c13b823913ae27644ba885f14e608da11ccda51ada03ca11bc34903a62a2c88b83db0722082a0cbc0a903f600340c1819705c235ca0f4c5630a3d065e3dd8029066e06640c8822f069202a4233810f03a61fdc3f5800d03e20864079819710ce369414589d313ae302c4ba8a73037e082a0cbc0a908ce0024006818303d208440878733074a0eb40918351121630f42d9813d031a00e40cb41e9801a060c01483370152043c3fb87eb03e21ccc74c86f901e606640c8822f0692119c0e987330d720ffc1a881e310ce36941c689d31d02206a0f1c467074a0eb416f81e9024506ae270819681530034054827700520b840c1823f06a20606201839901ff0c4c1888fb905f102a6006818301fe025c08781e30be217d40d580290322066419b857301e6025c2da822f06920c6c29e81d30fee1fac0f8821906a220dc0f687390e6e02a410e887f10f2097444e80bf0a462534453811b014a03c2054c0f3045e07b437287f70fd608641f680a91312244c60c91171cda148c1ac81810725078e0d581e3001a060c04b87330ad6106c7a18cf3145e326422e80670a85078e04b810f005206440e987f70fe206642da8d2512de25e4478885f1f0a165c117813d06922a2c1998351078630f20d5c097005206443fb87eb001a060c0878219033e0dec12480ff033207d411885b51a4a02842e189710602302c63c8d150ae6363c6018541045e010c07983ff1e661084214887107da1be422f40ff86a2100c13b80b1993211b46b34029801a060c0148199016203fc1a841598e660a940fd40ff85aa1102058c029033200340c18277005f100c1a840298fea0b84006818303e21ccc2888029005e03fc13b80b106a103fe28883cb033500be2338733001a060c014855d0a22066c045800901e61fd43f881f1005e049c2f6881f13a6345407f8151078e1084627907d0602087c1174151811603cc339841108621ac45be822f0dbe347c18040ff8336022c10a80ff189e10841e3867308220f441fe41279cee155449183e081ff085436f8d6f047217b4119402f801a060c399802f0df207ea017c675041e1aca014c7f505c21fc40068183021e07c410c8733005e) (ReplayFast.packedGroup 6 0x394233883703da000c0f8806f03060c0414d810f032e366c1cf81ad021a034c117839505ae00cc2c18ecb0a6e07fc1ff8695130a316446c885f1356093c65b8d7108a600fc2758414835b065c6cd839f0b66043c0728467106e07b404b81f106020a6c0c885c3033e05d43fe81ad04ee048c1d3804d01e608f4117404d8ad6013460241ad859a3fdc6d983fb22ee4e020cbc0e508ce20dc03786d5032e034c01982bb088e01a20cbc06f01ca119c41b86d5021e025c1808191032e067c1bd824917a6141c4ac93fb114e048c4b582f10172111c28e8068832f09042b5808d047e28fa072c00303e201bc0c1830105360ecc404829703da2bcc7f58381068e274c4e889d911fa23dc63c899717be065c2bf85d904a2119418083b303220b8c0cf87b901ca1fdc13b82e705ca0c9c1cc8e27055a04f40d685ed0c06142a0d6c19f01ca08642a58e15141a07240d642e383da000c0c185690a660ffc82a835d01e5065e0cb8297908607c44048301076601bc1a7810f052e16cc2698d9b192217cc4e888f108a20b8c0cf84d70a0e41bc0c8859904ee034c09e847885c7043c14b84d30be616cc1808c9113a223c422889d311fa366c1cf806f069e000c0c182e31fea0ffc34c81ff00663b2a171c301021e0a5c2698c9113ae25d46cd839f0be616cc03781830322074c322855d05c6301414e8175009b294402642e381e6002403cc079045d0a5e180810f052e0b8a179c0d30576475214bc2f3053645fc0878301076607c414b8c911b4a13ec0798a7b18090bce18083b303e217b4024810f05360a5c171c19f09ae4d0c0c8429793b2217c8bf819103a60f6c1c68297103501be64c806f08da035461891d51036107461d42d58eb232648ea806f08da206c0328067061e1da215dc417163d0a6e0bc829b068505e60bc819085371d9406981070b060a6c0038d9b133d09ae2fa889e820b15ac2aa85530862343c41b8d8702c220e40b782cd012e043c0c181ed03e2000c079822f101e1dd466b82d713c626ac4da8301132e217c0698007020a2f7c0c8826b222e27141ad8122857308644418871125610ac363405f901e1c0400182190e1e017c38840dd875a202441480dd13a2095c4cb897c856f18d40cb42af8906142a155c21b04410a9632d82450e550a2e3fd867f0cfa2f02143c47d0e5d0a0e0af82731c2e059a139c4850cfa1ca2112c3bb0f2208941bc426d8ff619f40b3838884cb4adc00884c70a1500be2418547005d02be3c280ae82af19dc3d18156847308e4394425d8e523aac11cc47d00d1089e008826d08c1088607680eb008907f632e877d1ca505de16c850a82af120c39441518cde3232017c02f090612ec28540db88fa142a02ac917030900360af80f48007000c02a856d06a200345098198801b1ccc001800d00aa15b41a881f103da1ce406d819f02a205dc41c846701e61dd4332851100e61cdc18d821903fa04c409181570442206a0fec7330006003402a856d06a207c40f680db02ee20e42338737063607f4259881b044202a40914221901203cc3ba8665033e14440398635043201744e989d113aa345418389971ac60bac1748007083213dc19e84bd199e39243c78465000a216438c8941119e09642778e69044d07f6399800300aa0d440f881ed0e72036c0cf84ff02ee20e423380f30eea199428880730432180c8148e5513a627441708d1511e207f4485812301ba0bac17485bd04ba245c19e8e4883fb20242888073043216cc2ee80dd1f0a048c09e910d070905de399800d00aa15b433786d30822138a0a8c0550ada0d44001873302a219bc37786d308321ccc21b80070bbe206a0a8c05502a2119c57981f101b607b41a8800301e61ebc0bb81fc841f215449e41fd901213cc0cf84ff03fa16cc259864d0c0640a44e989d11a2a23c42cb846509ce108419e868e83fb048c399890a82ef07c4079866500aa05442338af31012036c00184f3033e144403981ed0e720d442b682190e6605dc02e89d313a2345418388f105d2475420c833d097a392423284750c06286a0bbc1f101e6199402a815108ce2bcc06d819f0a2201cc0f6873906a2000c10c81578b6612cc30180dc82a30d4441c8002829712cc28540db8006036c21a86170ae2154a06dc0550ada0d44006800302a2036c41c846703da07c421c85710862033427183f5067e155410a85ed07da345c43440db800601541a888390ada052c33780da82970154001835110721ebc00680550ada000c2b883511072155c1fa8cb108ce048c1d6814a82a30154001835110720e94836814b80aa119c57981f103da1cdc39c856d001a000c31a82191df203cc6d289d313aa276468a8d6310be0cf4198868f042a08bc16b907d0fa6064426184ef069224ec0be8852828b059c27d40dd8a0220241d6882913a223c415081fc818f0d347f740b18cf210f41fe402f895e12d4034400d801a00bc001873306a202a6259890a801b00bc006819900e6000c0f887330a020d4402a856d03da20e423382df1fd6274c605890b05e20e642d986550bbe177432682111e720ae405c8dcb0a46149c13283ff0d6e19cc56a8d0f0aaa09e2041c14b045d01561a88843000500ee3329236805f000c017830102460e9c13b8273001a066403980030c6a07c40f683510e721cdc41c84671fd6)))) (q (q (ReplayFast.packedGroup 6 0x7c208ac939022906a6178839912160e5c22a41a7824612cc0ab80df23aa0e341d0839f08fa0a1c85b822704a2131c82b843b0602417c1ba8da282cb12cc06a8197097213ec1578485073609a40b2801102ce0bfc1c182c72549052e33086630246046c60a8b9302262e144418221119a08a419441438cee12cc0a58143098e12ec378810700220e740af826f227e1cc424282fe832f177c25c80d509f611f40af806882df0bdc1cc81bb05f600620a1c7a50f4605bc0a1417590fe29540c287cc82df131c008402f80ba2084405802f16f1034606887d2829712cc33b81430de203da0a1c7a50f4600440b2843b08fa1c6c887411b901a2de208ac18509de29543ea41138c1a38245bc410793d608e2082c625110a050c1b640f78966052c23e8485221a01a40a2815f1a9d00be338874f005e12cc06f826508fa443206fc4b31035035625c814a8147028c0d38a7081a705ac0dd40cb9862057c27d40c399660642026c04d015102de10c800303e21dd403e40238246051c0a7814d132e086400181f100ae096402f894b0ef2227c01188530b6e129a059c193178a0b12046cab502290216322864107ce13b40e6407188fa03d4037c28302ca1e5a028c66f196101360af8c30806b025c24584dd09be4f1a019c7f10fee167200dc03305de013400d80071032105c52b8afd0a71006e026801b0bb215ec2ed8018803700cc0838191009a0bbc10c810f03a6006c04b806f030601442d98815175e065c117932701e62a5c09188130026067c1bd82490a0e191411b896d14ea00d41694013810a004a028c2ef103600643ab80d51bf20c5a00dc033020e064408781d3009a1c0410c846703f61d2416a881b0522060c2d984d30bc6202c2f9847f045e03cc32e86e30036067c124850715ca191411b897112da00d463c8c1501be055409b80510185006e177856b14ae2bf44e58103086a006c05b80710aa9013601982ef04320a6c0f88003011a16cc2ec84d31b36178464c810f101e09ec1cf8107045e06440e9804d03da0e5416b80b30ffa032c0cf837b0492141c322823712de25cc4bc88f11ac6217c2cc8453222e06a47ad841e8197041c02182ef0ad60b340d184fd02c62e5c6828531154a1a02059c003011a1764087804d03da32641ca822f05ae134c0f884670be6371a026c08d0bb2043c0198d9b073e041c0c881d303e2134c40785b3106e119c2f9804d033e09242838ae50c8a08dc4b8896d08d611a463c8c151bae13e415980b2809b0a6c01982ef011a16cc2ec84d31b360e7c64c8183069e041c117810f032220dc3dd827b0196048c069804d0539034e23383ad0be6074c0f8880f00060864079800909f20a14433837d13ae0e444ba8b64819700cc177808d0b6617642698d9b073e3264083810f0322074c41b84670be615ac0f8880f19620ad40268681001210c463384e90225023604680cb03da07c441c84671426060c06980e582460eb4071ced9045d034e0c1883908ce2bcc0f8880903da08bc85e8ed913560e944cb935b20c5032e421808d806602340698175020d0236087800303e208640c881d3019607b4046838d0732001c09182b702de119c0cf837b0492025c03785070306073c1178395045639b40828915121e06b4146894b029a038c446408d819607b4087819103a6000c0f8803304320a6c0fd809700de206c0c1808d033e0dec124850701ca048c0e7822f072a08ac07b80b9020a06b488b8913122a228c146811b01c6252a0d6c3ab01d2252c736828d1229041632489af1ae103de40d82ef088e14743b540e5864a2a5c1e18dc9057a3772046c2ef02de0b343fe856b0ed6075c29a808d05260a6408281f710560b241fd40cb8322043c0f8829b106e119c40480cb071a0e64003812302de0eb477893cb033d032e16a8183106e119c3dd810f0322074c0f8803305de086440d876117ca1d7c0b980d5062e08bc1099327002e0774196819f06f6092407281230b8a1f7c06540e59c12274c4ea89d718f20a344ba8f030c92220402c8a5d1b31032e09c8e2720c6057c1d2848d0a562efc13e4033806615fc07280330bb215ec04680cb073e0e840db40cb802e359400c80d5047e0c4a019c0cb03da039403781830602086414d810f03f6025c07b80d32686366c2f08819102a09ec117839505ae00cc2c18ecb175e14dc0ff828f01e6103c32e861f043e1dcc3c0877f048e1cb443188d5090e24544d684dd22760e9424d41758576001a07bc0cb01ca07ec04b810f0602064407b85b31032170c0cf81750ffa08fc145419794ae2bf418b40f7819603940fd8097060203dc09181970ad6298c04641978322067c124850706f64fea07bc90b0eaa08fc24040cb81ca0c0442188370e92043c23380cb01a60bcc2d984d31b36178c40c880b192217cc11789d313a223dc47880f702460c6433b879321b60a3c13886f303f103de178826908f2376c09e80f721f1032e41b82df08ce0394421810f0e921eec037830104320a6c0c884d703a6067c0cb85b309a6366c4058c910be609ec4e989d113b223dc478885f08a20f7c01580f3035a09dc1a98b4d0cce0aa415f850f0446032a0d6c74905222064178827103660d520cbc3011216475440d827702460e344068ef11222243c4778c1506da324409e847d01e9039607284671072) (q (ReplayFast.packedGroup 6 0x12e2338123075a07b400181f115e63fac4ea8d631ada019c0794041806201040cf81ed08ce00cc018800300a203cc02580c9045d012e0f881ed15e6014407988090006012c4ea8d6300cf41d4117404f8e9e1b4c20887c88097014425993050bda032c4854033868600c431a801b00e6119c0f68199033e0b7c1808033024609dc08d804b03e2013c80189d311ee015609188010dde014e18c822e809f00c4026c74f0966037c00384f708320722025c4ff04323fac4e989d113b223dc7538a8910be334c66280ed01d6245c45c815d045d00ce018804106ae0c0416f801b033207b42338219006218d400181f115e620247f589d313a2276447b8c7911e2265c42f80330c060a84935822f05ae05f41ec83df07260a0438887130fea11a40d881a1025d0106338874f035100ce25982f1073201340548385227e3e8c3b18c43036a005c244843a806318d400d807301c6010429e85710132086423381ed0332060c0278055063600c4079877d0cba029c057880b0a02048c02e89d313aa23f468a88c11ac631c410a804b20fa014c01940558686013e0c1801b033207b4233821901c6010404c85710a7a18d4039804f063600c4079877d0cba02bc08d812300ba274c4ea88fd1a2a358c4dd8c710842085402580c30a02230483e803305ae058c0218dad0fa500ce17585010efa01744e98d1518e226ec4ea8d6313a223c447e8a690065013e0c1801b033207b423380410ae2038c03982df0602013c08d812304ee0154079865d1d06274c47b8d151182334c4dd850101b2108425c855880ab09dc091846702360c0402a8821116a274c10a88f707e2034a02ac43904ee119c08d83010ae21dcc068821514a63472027c30105be060c00d819903da119c10c80e30082026429e807300ce202c28080d51042274c4e889d511fa34544788d6301ca03cc32e92cf044a26ec6388dbf11821314534804b019e01ac30485971f0a013c1f5814100aa1a42035c65d10fe1544462840500d5039617a80e281ab119c3be82f501e500ce06780330c1205347c240cf9016181c264859680670bac17482c10aa20b3c1f580cf028e00ca061c4b90aa5029e25c80d50aaa121478881028063029c01880c281a7309c06880318f4a00c2068c4391da9030e053879f184d029e33b80a6815f034c1e083bf0585029e21c8f0101c902662b886df02c210e433b8d2c80cf065c3ab81648083119c0718635003601cc053811b043207b40cc8183033e048c27f804100ba274c4e889d51a2a358c0338343072a08bc16b87d30a9211fc079865d1c923d4c3c7890309de0bac1074067814e01040cf801b033213fc0f6812300ba276442f89d51ac6274447883ad0306086408d8635072a08bc16b8cd70fa60f640be87330e820e3406780df1036182c2608bfc8083067c0f680a70236038c31a87730efa1e0c3c280f30082274c4ea89d91ac6217c033847f0685019e63c8c0b0cee048c1d6819f0036066427f818303da08640398067072a08bc17782d707be0f640be838d0132030c1a680d706224c9c86d409990fe045445c818503aa1f542b0817e80cf23dc13b83011182438c33180d08083038c0f6877d01e619dc3b98123075a400c259804100ce0e841a182fb02f1014e1a48190808307b43c28783022621fc45c888310de048c05783ad0efa006c0cc84ff0306086408d80e30c6a01cc082830101ee014c48782610f820f7c0be888500820754203809912ba48e2082c0e308fe03ca029c1ed0f0a1e0c089887f1172048c1d69003096602bc704877d01e619dc3b9801b033213fc10c811b0c6a01cc02982d700ce069c0b9873301ee250c4d4890f022a35c41ef817f0ac2075207bc30104ee048c5c982d3117e438c068c6610441014e1808277118e048c1d684ff0432046c068897b1286243c07b853f1cae003c47a866312ba23bc0828053080e1cfc103869481ef231c0bd8185110a014c20386910d2a198c10340d1860209dc08d814b117d019e4f5810700ce4752061c199033e13fc13c80c2819f152406840a7819e006c0cc819f09fe060c0f6821906ae038c03982f1073203dc0db880b0c06274c4e889d513b223f463c8d1511e2358c42f814302c203cc32e8c711c9207f402581e502de0d0418e831105da07fc05280a70d2e401428b859882df31c40cf8603101613fc0fe81e50cba1e3c7248c7304321c040ee816f076e393c0c881f706020bb417d80a7190a00620fbc19f04321d2c11741dd876a0b3c3c4817d0a920e4a0b7ca0d113e029c48387c6828707b433b81a90e66369c11740cf81c6067c3b981ed0efa03cc0a186770de2177c0b789d51ac6274447889d318f223dc60588fd0c06006c0cc84ff030608641ab863500e60e640d480190e6605cc1ca81dd019e393c1a080d70321033e0b983990c0613fc10c835703ba0edc727819105f6033c1808a0b01da07fc19187f50d25077640587850f0602bc43f88a9022a101c2dd8f0b02d2149a0b7c01b20060e940b782de839311f425e41b781ee202c1788821074a0ecc6ef82dd0bbe05ba07bc39905e212cc05480190eae057c07b913f1bc612ec00840e580622e1a071c46701c607c40f680e5030506ce00d83a505be034e17880d281c70e64178801b08ce07b40c180e3074a0b7c0d6d06303764c9c92540e381c6) (ReplayFast.packedGroup 6 0x34940c8405f8066302c6b680f3075a0664087807311820bac1af8051032a017c16c91db03be045c09640518b7e021a019c5ed00be0dea00ac02105ee07c40278019003608d40cc8467021e00743ac868300e6242c2d984e1099e031c034819103020844028812503c603cc0048015026219941be819f06f612fc5f38564804307c423388090036066401989d300e6016413b8ea702460074027830113b2217c63c88f718160b7c00c82190eb208bc1a18319220e334c16d802107fe067c1bd817b1b9a13fc075809880b3007402781f10602119c01989d31a2a020c00c82f100c608fc0c04033860207c423388090032043c00e804f0066320c6408009033e17b402c40798a02306405340638eb2242c27084cf00d208441538a0a80b31d6437582db1ae60544677805880431bac0104015a3b60bdc658867307ea059c00a820b0289005640c801480bf359c1fa91db0eb2156c2aa86f9088a04b435c8309042206ac40d40599e2a07bc3ac8409051202d2010c4231ae500760278019003608d40f8834f0306007401083370336006408784670be6014c1178eb901e61b8c0b5907d074a085477e804880a70064087801b033216d428084670be6202410c804f0f7601cc16f83010092094c4e889d7024623c44cb84c5151225d41cc82a11f0a165c09e846b08d2389c4288251148a1e343884021803a07c41a78019021e006c0cc85b50a02119c2f988090306013c3dd807300be274c4e889d70202302c46088f112ea38cc2918597006e028200ec46703e2060c00c801b003a03cc004802100f2066c19b855d04662df42f68421045e36f4371922a8043006400d81f1003a03cc233800900a601640cc80730fee062c01081df05b23ac2010c46703e220240278019003608d41a7801d001203cc0cc807300a61fdc0c5807f13a2265c4be89d712ea274c68a88fd03061414281810f0322074c0318fc5006e3c0c00585130d32078413f802080c7141427f8503001203cc0c1834f0bfa17fc117932f057101663fb846710120562029c01b00e600642338199009e08d40f8834f03060074079800900a6202403c807f13a6274460588c1132e1c3c232805903220d340ef806302ed016623381f11012013c00c801b046a0d3c00e800900e606640c180f300a601fc4e889970e1e11944e988c112fa079c128810f181638cc03c82190f76074c0df80810a1617b424e8f3709820224091825700b102261cc8138810316cc27084cf0a3e148c034827b03b501fe233805d1afe06cc091407988ce060c03c830080a720240878219033e0dec0c5808906563b5c05289d313a2302c63c89971c663cc44be870f084e079c13a401d803606640278019003a02ac0cd401d8036066403f84ff033e1aec0c1834f03e2013c00c823508ce1eec039801d00a6048c16f808100be274c4eb89d911fa228c47b897510be0ac418087f7021e08640c88a3703a600dc1908ef107be3c0c28a85130c4a04846fe899304861ba2040c30105be006c0cc84670032043c10c809511ea2744040816d1379025600d819909fe067c02789970562006408784670bfe17f42f682df0036066427f819f1eae20240c18ba501b204fc53d8d65081206e4232897680a7014c04a849d099627343ce86f3186d01fe0278019003608d40f8834f00fe02bc23388090306066408782190f7601cc02f801d1eae274c4e889d513ae27640918c0b1182265c4ba885f1c660b8413b8fc50ffa014c04a82b10cf20b640e0819102060a8c19d8341045e3bc4146835f03961e2c38840af833e119c404801b03320064027807300be274c4e88c791182265c79882e1084202bc37987fd029207d466340af8842119c00c810f0036066448480a505c21aec4048219009e0c0413b82e50732385437987170e1e09443b990630232465c36d407f80320dec0f8818300360664027801d00fe048a02fc80919020c04704804902460e9402f40a983be0b62033c65f0e7a019a050c641014211a427880c111322502053c8f10a4605a47c24099922e4924292409585de014c3fe83bd05b1019e102869280bf0bdc1cc81ac80a73d5c17780e10ff900767ab801d07322f940af8fa2809f00640fd404d899e036a025cfc5110216fc78c403385be35fa00cc843003100c628081f10cca0eb440480030432037484788290b7a0ba417589d1132e017a017c405035e215452085bd0c023e1200cc0310032119c0f6802f263e012c07981f11012000c3be822f067a335c4d589a9132e30544be8d7f00ba09441d29063024500be0f68467006603cc3be82df006201343a78671005e06a44e9812311ee014a026c03301e60c0416f81ed08ce07c47f589d31a2a486c1174033803200cc018404b8ae21bbc6a580cd1ae50106220813b0ec6106467940338ae21bbc21c866f1a590066018803300960104026804f08ce07b409180f302360eb43be882113aa27646b1885f0e9e0d0440086df045e0d2416b81910fa6110427480650bba106400c89ef19e612f41c6830f08f60f7498781c50b11013623381ed00062bcc091805d13aa358c117834919ae064436f8413086e110403288ca809700cc018846703da067c02081230096013c079877d00ba27544ec8d6310be01343be870102460eb410c868310021b7c11782d7019205f42a480950495))) (q (q (ReplayFast.packedGroup 6 0x26c410c8073001a07b41ca829f080a00c448188bf118612c44b789ab12f623940768fc508a6019c20f859680630b5c17382e510a2245c436803f006207fc1028a0b009602e44fd403188661a4a016c839000900ae17780051072006c1cc83c3005a2a5c6378091030204940ec82bd085a0cfa010c6710f421cac07390a0803b1d640c7401987ee001404b8501003601cc28f83ff1ae6359405880350ec612b4181881a802b203c2ce870d06e1003641b800480130bbc002801b07320f0c01681ba800f06fc0ed4005800e001402780090e92006400d810f08ce17cc405800d066e066c1a680fd20fa05ac10a83a5005603cc09d87b7045e010441181f30306274c152872b0dc63454666400d800e0bbc0048bed0306001400d81990a02119c4058019021e16d42f980090e0201cc0068123026e0dcc4e989d113ae040460588f112ea148c28f8e331f0a165c01b8405013e130423780c1113224d2006c005003606642808019021e16d423385f3000e0bbc0398399023a250c4b68523006e02e44fa8190800f002400a8671000a013c3a48019003601cc1a1810f08ce066416f8301045e17cc2da8c91101614044e989d113ae23dc47889750b32165c01b813d08ca0644397806114b6039c3c987970f2a20043ae8319033a0e641788c3d000e378c63e800c802b001402780090e92006400d8073002a204c08784670332060c18085f30b6a04dc280825313a223c432d82451dfe165a00ac0050012006400d8073021e119c0cc82df0602048c2f985b510161404648839905e2274c4e889d7181623c44ba8599006e04f40c88c3d1a9e44fc62183d5033a06f40068523000e02e41a08312801b15740cd855908622252003c9d311ee302c4e885010202148c03c809d00b50016004804f000a001c5f6800d0ce21d240668273090a4f343ec8c10800f0024002804f00421be44004005809e002400a800d02460c6c0c184670e921eec00c801b05de11fc079865d003a0d04019800700ca1244267847d000a013407a87fd05b2417c8d38e4a800b0eb41f489d712ea274c079880d0332043c10c80730336067c18384ff13f23b5c17582e9084e00144a084f113e219240e9803080670bbc1bd87fd14c619f4023401d8306013c004801508fe03cc32e8467001a048c1d6831b0032043c3a4801b003a0fa44ec885f000e133c40d838d1de211c40c88039015200c61f489d318f203cc4068199021e0864039819b033e0c1c27f89f90a8a0bac17480ee800f119c0278009002a11fc006812300320eb41f489d712ea274c63c82ef003606640878749000e47542d984e1006e01a40c8807b069a1edc1888a9d090a4f3200ec47f01e60bbc0068123075a203418d810f0e9217b41bd85fd0bf217fc00e91d50ffa298c270867d020601a404d85550ab6112c2ae8421045e04ec371819103a6113c01888211a2e31ca018c7730f2221e444e80f10fc60b2c14a86a907bd008602780090e9200cc004804f0e9201bc8868d4f00620084621826f04da4782010d10d070e09a4010881a80631d24037910d00621024134848509e900561a18014803b17b4026401588ce013c004801d0246203400a80f306020b7c024882313a623dc6c4822e80930064087801b0332014c0cd83370aba119c0278009003a048c4068183002a03cc32e827706020b7c10c874900e617b431c85fd0bfe0134024800723aa244c27083df00d20b2c906812680a7119c0278009003a048c4068183002a03cc32e827706020b7c00d81990032043c10c870100e6014c411825313a627444eb89d90a06141447b88ef12ea217c4db8e57058a3f1411188551156237c1268eef06d2097a029c467009e002400e8123101a060c00a80f30cba09dc18082df0036066400c810f04321d2438080730bda17f42ff804d23aa16cc270806904f60124482891312e2274c00f80530f220172029c80d0cba21fc44f8893115223744408407034a1414518815300ea0dc447a8f8118b2306434c895b228a29ca024c8f7118228c44db4039899e1d2402691d4801b1d24037800d0067133c038400d82e20bdc886838507120f04134801100d2120c270800c8063013427d802189c201a200fc1d107220f6a00ec74900de0e644858e2709c2133c9964015809e00243a480190f2619dc0ab806104e61cac23e8d65000e475427084e509b2041c12e8267051e098c1e7831700220314687808f0385002602780190036007411a81f1002a022c19b819b01e61994004804100a5002600c801b002a0074045819b066e010400c801b002a119c00e808b001203cc0f8880900b209dc0ac4015809e006400d82350332043c00e875900e6005400f81990a02043c2da84670be607c4404807305de008407980090cca13e40188e5500722744091813d132e0e64623871080430664280810f0b6a1d640398f150dd619bc16d818d07fe048c28f8943182a04da00fc5010b6a119c2f981f11012086416f830100920d8c4e989d113ae0ffc60588f1132e2a244ba82db0a463e14150859706fe03cc004809f003e11a423586650e22214412a889e802b013c00c801b046a0074010801508ce048c1d681f110120664087821900e635b407980090cca36944e989d113ae27644cb897510be1c4412d825700663f1402f87f712ca01dc440834d0b7e) (ReplayFast.packedGroup 6 0x203c3328775007a048c4d689ab005e302c4cb85f10bea148c388870f016e096c12c846b017a0112004c005012e006c0cc80071072043c2da850100e60c04004812304ee0e9c00a80f3002e03e440081ed0dbe0d0c1178bab043e0b5c47a88f91832218c28f824707fe115a00bc01501e6001404b80090246204c180801b03321404039803103e100560038005002a1d3c0104015800a001c00e81ed001209dc18080970036066441c810f0b6a002c28080191286253460c899517262404474885f12de0d0c117837f02460e9c00f81f10006204c10c8fcb071e005c336801519a60d8402b80a2802f0864088807c80130c0400382f107ee03cc5f68005106e07b400181f11ff608ba003c00b000a025c00d81990a0208640398183005a043c2da801705de20dc0d18135001207b40b080f3024600a400989eb102e05cc17d8191045e00d44b8896f11fa302c69e89bf17e2148c1008006806b0d2416b81d30b6a0dfc325803519ae35844da80e923d100d627687810d8a252c31289bf234639b2014c097021e03cc280865d03da08640f887750a3600d40e88391006e00a40c840358b6a140401a896f12da265c51685f500f900d62da837f07ce00d201bc5b50a02051c0df80bf1816061a01ac07d14aa4eb200bc005012e006c0cc850100e6005c01a81231026047a01ac005006a03e40f6809700360664016810f0b6a002c280807307320bc40ad85210212432c4198011074a04ac1178191047e445c18983ef122500d6002801701e6060c00181f1060220dc019c1ed0eea278c11740178602001404b801b033200b408785b50306002c2808219006603e417a87a10cee07b40918813074e0d0c117839505ae10e4068842f042a039c23290db0e5601943998017230a17b41fd8597054625844b1896711aa358c42f82d10899005e6c0917b002e121a019c005106e0d3c0f880030602001404b801b033200b408785b50306002c280821903da003c0918277074e08bc1ca822b0a36008c1c78625004e02144b9896d12f2358c516885f0ef2126a013c5f104d5008e16b8123074e07c44078fcb20ae244412d825700463ba2007c439000a006c1cc82f1001e15dc01383fb078a44fc3d6906301ce453a013c57705e20e6421c80972196049c2ac867b01f644cc36e80e70d56389c50581890a59003e178823f01fd002e00782ef005a002c0138bed01e6006c0cc837b000a025c08785b5045e140410c802b000607c4091802f106e07b2017c6650eea083401e4027801a0014007801b033200b404b810f0b6a002c280866f00e606641bd810f0dde10dc4658065088206440fa804303d20ffc5cb400b800a025c00d8199005a043c2da837b001e067c280821900e6060c00481231026009c07981eb0cba08bc371802f0e0203e40f6803303220d3401a837f21123f141f384ed00161d043de8085038e08747d5400b8cba00dc47e8c7902aa002a01bc961135a165c6d3846f120e1b12017c02701e6003c0048123005a0dec0878005033e006c0cc8837005d00d640985b50a0225c44b7896d181631e4478840d0a46055470c9248806719742da81eb102614040f48d25080e25c44b7897312da31e40e38d6305a631d42688741011900be0f880030306025c2da865d0a0208640f683950eea146c6978a2d085225b44d4837f1f8a114c0ba4027801e00240918005003600b4087837b08fe07c41a78837045e15cc0c180970332140403983950a36009c0c881491acd009e2da850103d210142da85010462073c69280bb004a3dc44b8400f833e001404b801b0332140410c8073060200b4087837b0b6a009c017812304ee204c1d3800f01f21d3c0f6802101e614241a18055045e28d447a88fb1c8619a460c88f112ea0e3c0288a411f0900c601d822e801f07c40028097033e00b4013802f0246204c13b8683021e006c0cc85b50a020c041bd8073106e07b41a1822f001e19ac336854f11ea25bc6c18cd307ce0aaa007d149001e230c0d283a907ca03ac4ba84a1042e11da017c10f000a025c00d81990b6a1404180837b07320bc400681ed068608bc16b802f0e9e19c40ad80ad004214840ff80f30e5201b410f833d08ca30f412383a511a623444788b9319c6165a017c301045e00340f6800303e20fdc7fd80f2804f067c016810f000a025c00d81990b6a1404180837b136208640398183068608bc07c81ed072a00bc079865d043e07ac013803104ed009e079821f0b6a140410c80b3004e1d0404289711816235428f868d1d59009e07980b3033e16d40f5821f0cba0b5c28089b113c61dfc11d8027149e03b4110887f040221ac2fb4027833e16d407981eb0cba140410c8307146a240c45f84b1034a25c41d888d312f603ac2038fc5004d00c617382e50062245c3a0886b009600fc2af402f845e001401780f903da0b5c1a18183012e006c0cc819f005a043c2da837b0602140410c80730f420bd4091827710260e9c622891312c225c47e5801f196e30242cb9089071e252c0a784931102086c51e83a8805f08bc1a18183000a025c00d8199033e00b408785b50602140410c807303e20d3c4078033024609dc1d4800f118622dc0d28217043603ac472828d080e00ba019c005012e07c4407834f000608bc1a1819f005a060c087801b033216d4280830106f6)) (q (ReplayFast.packedGroup 4 0xc0f8800d03da261c1f64001800e006c0028001005a0cdc0cd80fd02d6077c0eb83fb129d00060c18007000a025c00d81990a020864039830100121c0407c883903da066c087853d0b6a002c07981610cba003c091827710260e9c91b88bf118622dc460897b12da243c4728bb1120a064c008873f0e82004c6df8c73002a000421283eb00d617d42cb40159026042a009c77f0f7e1ef40e6864707ba189401340118cba140440988c1120a22dc5d888bf135225ec7ba869313e6101c0498f8104fe0784099400f8016001c00d8005001220e40cd833701f215741cc82f102b6148408490cb024e00445f08435095232b40b184588017001c00d8005001220e40cd833701f2157417a87a10cee10e4068842f0aae039c2548cad21b6116c09480d680130c0400480f303e2000c0c1800d006500261808007003606640028073001209dc016819b021e10e41a18837045e048c1d3834f03e2000c0c18219012e07b41ca802305ae08ac1c8838f001624444d5844c8017157404b850118b223c43488693109e08b428c8405040200942ac8a4104050026003801b000a20e4007819a800f0014005800700120bbc0d180150e9e004a00ac01b000a002c0038009045e0bbc0d180f3106e07b404b81991072043c2da8501043201cc00181f10056) (ReplayFast.packedGroup 2 0x6a2001404b801b00e60664280800700021a0c41c83370336043418a822f01e601041808343043e000c07c867103da357419e82d7024601544e1881311f20e3c91b88630cd233fc123803f0412231c4364003800a001c00d800110720cdc0cd831501e608bc0208301043e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223028 : (runProg 6 (evenMask 217) (s2223028,get4 s2223028 0) p2223028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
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
  intro h32 h59 h60 h62 h84 h90 h100 h105 h122 h123 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223028 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),(R u128 Z3095 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z849,Z3923,Z849,Z849⟩,Z1698,Z2393⟩,⟨⟨(R u71 Z311 71),Z3384,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1065 6),Z3999,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1890,Z2537⟩,⟨⟨Z513,Z3589,Z513,Z513⟩,⟨(R u90 Z1298 90),(R Z4088 u62 62),(R u90 Z1298 90),(R u90 Z1298 90)⟩,(R u57 Z2070 57),Z2700⟩,⟨⟨(R u6 Z650 6),Z3780,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1471,(R u100 Z2263 100),Z2813⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3233 u59 59) u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z911,Z3939,Z911,Z911⟩,Z1746,Z2421⟩,⟨⟨(R u1 Z376 1),Z3433,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1105,(R Z4015 u84 84),Z1105,Z1105⟩,(R u6 Z1923 6),Z2571⟩,⟨⟨Z553,Z3633,Z553,Z553⟩,⟨(R Z1344 u59 59),Z4127,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z2139,Z2738⟩,⟨⟨(R u7 Z691 7),Z3810,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u90 Z1526 90),Z2304,Z2843⟩⟩,⟨⟨⟨(R Z164 u36 36),(R u128 Z3302 128),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z954,Z3961,Z954,Z954⟩,Z1798,(R Z2456 u64 64)⟩,⟨⟨(R Z442 u26 26),Z3483,(R Z442 u26 26),(R Z442 u26 26)⟩,⟨(R u71 Z1152 71),(R Z4037 u84 84),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u7 Z1962 7),(R Z2616 u59 59)⟩,⟨⟨Z584,Z3696,Z584,Z584⟩,⟨Z1375,Z4143,Z1375,Z1375⟩,(R Z2191 u59 59),Z2766⟩,⟨⟨(R u71 Z732 71),Z3841,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1572,Z2342,Z2866⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3333,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1032,Z3977,Z1032,Z1032⟩,(R u100 Z1850 100),(R u57 Z2496 57)⟩,⟨⟨Z480,Z3524,Z480,Z480⟩,⟨Z1216,Z4070,Z1216,Z1216⟩,(R u71 Z2002 71),Z2648⟩,⟨⟨Z618,Z3737,Z618,Z618⟩,⟨Z1436,(R Z4159 u60 60),Z1436,Z1436⟩,Z2227,Z2794⟩,⟨⟨(R u1 Z798 1),Z3901,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R u32 Z1613 32) u64 64),Z2372,(R u128 Z2903 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z3116 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z870 u26 26),Z3927,(R Z870 u26 26),(R Z870 u26 26)⟩,(R Z1715 u36 36),Z2398⟩,⟨⟨Z315,Z3390,Z315,Z315⟩,⟨(R u6 Z1074 6),Z4003,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1901 u69 69),Z2554⟩,⟨⟨Z522,Z3599,Z522,Z522⟩,⟨(R u90 Z1306 90),Z4115,(R u90 Z1306 90),(R u90 Z1306 90)⟩,(R u57 Z2078 57),Z2710⟩,⟨⟨(R u70 Z664 70),Z3786,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1479 u125 125),(R u100 Z2267 100),Z2819⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3237 u59 59),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z921,Z3943,Z921,Z921⟩,Z1763,Z2427⟩,⟨⟨Z391,Z3443,Z391,Z391⟩,⟨(R u7 Z1118 7),Z4022,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u70 Z1935 70),Z2579⟩,⟨⟨Z561,Z3644,Z561,Z561⟩,⟨(R Z1348 u59 59),Z4131,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z2143,(R Z2747 u125 125)⟩,⟨⟨(R u7 Z700 7),Z3826,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1536 32),(R (R Z2323 u105 105) u125 125),Z2847⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u128 (R Z3315 u96 96) 128),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z974,Z3965,Z974,Z974⟩,(R u100 Z1829 100),(R Z2460 u64 64)⟩,⟨⟨(R u90 Z453 90),Z3491,(R u90 Z453 90),(R u90 Z453 90)⟩,⟨Z1158,(R Z4041 u84 84),Z1158,Z1158⟩,(R u7 Z1971 7),Z2623⟩,⟨⟨Z592,Z3712,Z592,Z592⟩,⟨(R u32 Z1392 32),Z4147,(R u32 Z1392 32),(R u32 Z1392 32)⟩,(R Z2195 u59 59),Z2781⟩,⟨⟨(R u32 Z745 32),Z3868,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1578,Z2358,Z2878⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3341,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1039,(R Z3981 u84 84),Z1039,Z1039⟩,Z1866,(R u57 Z2503 57)⟩,⟨⟨Z487,Z3543,Z487,Z487⟩,⟨(R u57 Z1234 57),(R Z4074 u60 60),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z2011,(R (R Z2672 u36 36) u60 60)⟩,⟨⟨(R Z627 u69 69),Z3749,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1449,(R Z4163 u62 62),Z1449,Z1449⟩,Z2250,Z2801⟩,⟨⟨Z814,(R Z3905 u84 84),Z814,Z814⟩,(R u1 Z1650 1),Z2380,(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u57 Z3123 57),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 Z889 90),Z3931,(R u90 Z889 90),(R u90 Z889 90)⟩,(R u100 Z1722 100),Z2410⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3410,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1091 70),Z4007,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1905,Z2562⟩,⟨⟨Z529,Z3615,Z529,Z529⟩,⟨(R (R u90 Z1317 90) u122 122),Z4119,(R (R u90 Z1317 90) u122 122),(R (R u90 Z1317 90) u122 122)⟩,Z2117,Z2722⟩,⟨⟨(R u70 Z673 70),Z3792,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1484 32),Z2276,Z2824⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3257,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z939,Z3949,Z939,Z939⟩,(R u100 Z1774 100),Z2432⟩,⟨⟨(R u65 Z405 65),Z3460,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1129 7),Z4026,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u70 Z1944 70),(R Z2588 u122 122)⟩,⟨⟨Z574,Z3663,Z574,Z574⟩,⟨Z1356,Z4135,Z1356,Z1356⟩,Z2161,(R Z2752 u125 125)⟩,⟨⟨(R u71 Z717 71),Z3830,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1540 32),(R (R Z2328 u105 105) u125 125),Z2854⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3319,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1004,Z3969,Z1004,Z1004⟩,(R u100 Z1835 100),(R u128 Z2469 128)⟩,⟨⟨Z460,Z3508,Z460,Z460⟩,⟨(R u32 Z1174 32),(R (R Z4045 u60 60) u84 84),(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u7 Z1978 7),Z2636⟩,⟨⟨(R Z601 u5 5),Z3718,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1411,(R Z4151 u62 62),Z1411,Z1411⟩,Z2214,Z2785⟩,⟨⟨(R u32 Z755 32),Z3882,(R u32 Z755 32),(R u32 Z755 32)⟩,(R Z1583 u96 96),Z2362,(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3359,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1048,Z3987,Z1048,Z1048⟩,(R Z1878 u5 5),(R u121 Z2519 121)⟩,⟨⟨Z500,Z3559,Z500,Z500⟩,⟨(R u121 (R u90 Z1249 90) 121),Z4080,(R u121 (R u90 Z1249 90) 121),(R u121 (R u90 Z1249 90) 121)⟩,(R Z2034 u36 36),Z2678⟩,⟨⟨(R Z632 u69 69),Z3760,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1454,(R Z4167 u62 62),Z1454,Z1454⟩,(R u100 Z2254 100),Z2805⟩,⟨⟨(R u65 Z828 65),Z3911,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u65 Z1670 65),Z2384,(R u57 Z2925 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u128 Z3200 128),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z902,(R Z3935 u62 62),Z902,Z902⟩,(R u100 Z1731 100),Z2414⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3420,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1099 70),(R Z4011 u62 62),(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u6 Z1915 6),Z2566⟩,⟨⟨Z548,Z3619,Z548,Z548⟩,⟨(R (R u90 Z1321 90) u122 122),Z4123,(R (R u90 Z1321 90) u122 122),(R (R u90 Z1321 90) u122 122)⟩,Z2132,Z2726⟩,⟨⟨(R u70 Z679 70),Z3805,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u90 Z1514 90),Z2299,Z2837⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u128 Z3293 128),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z948 u84 84),Z3957,(R Z948 u84 84),(R Z948 u84 84)⟩,(R u100 Z1780 100),Z2442⟩,⟨⟨Z421,Z3469,Z421,Z421⟩,⟨(R u71 Z1144 71),(R Z4030 u62 62),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u70 Z1950 70),(R Z2593 u122 122)⟩,⟨⟨Z578,Z3689,Z578,Z578⟩,⟨(R Z1371 u123 123),Z4139,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R (R Z2168 u105 105) u122 122),Z2757⟩,⟨⟨(R u71 Z726 71),Z3835,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1547,Z2333,Z2858⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3325,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1019,(R Z3973 u60 60),Z1019,Z1019⟩,(R u100 Z1846 100),Z2483⟩,⟨⟨Z474,Z3515,Z474,Z474⟩,⟨Z1186,Z4066,Z1186,Z1186⟩,(R u71 Z1994 71),(R Z2644 u123 123)⟩,⟨⟨Z610,Z3724,Z610,Z610⟩,⟨Z1429,(R Z4155 u60 60),Z1429,Z1429⟩,(R Z2221 u123 123),Z2790⟩,⟨⟨(R Z790 u96 96),Z3886,(R Z790 u96 96),(R Z790 u96 96)⟩,(R (R u32 Z1609 32) u64 64),Z2367,(R u128 Z2890 128)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3376,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1056 u69 69),Z3995,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1883,(R u121 Z2528 121)⟩,⟨⟨Z506,Z3577,Z506,Z506⟩,⟨(R u121 Z1257 121),Z4084,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u100 Z2049 100),(R u100 Z2685 100)⟩,⟨⟨(R u6 Z641 6),Z3764,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1462,Z2259,Z2809⟩,⟨⟨(R u65 Z835 65),Z3919,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u65 Z1682 65),Z2388,(R (R u57 Z2929 57) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u128 Z3096 128),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z852,Z3924,Z852,Z852⟩,Z1699,Z2394⟩,⟨⟨(R u71 Z312 71),Z3385,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1067 6),Z4000,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1892,Z2541⟩,⟨⟨Z516,Z3591,Z516,Z516⟩,⟨(R u90 Z1300 90),Z4089,(R u90 Z1300 90),(R u90 Z1300 90)⟩,(R u57 Z2072 57),Z2701⟩,⟨⟨(R u6 Z651 6),Z3782,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1476 u125 125),(R u100 Z2264 100),Z2814⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3234 u59 59) u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z913,Z3940,Z913,Z913⟩,Z1757,Z2422⟩,⟨⟨(R u1 Z379 1),Z3434,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1110,Z4017,Z1110,Z1110⟩,(R u6 Z1924 6),Z2573⟩,⟨⟨Z554,Z3635,Z554,Z554⟩,⟨(R Z1345 u59 59),Z4128,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z2140,Z2739⟩,⟨⟨(R u7 Z694 7),Z3816,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1531 u96 96),Z2306,Z2844⟩⟩,⟨⟨⟨(R Z188 u84 84),(R u128 Z3304 128),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z957,Z3962,Z957,Z957⟩,(R u100 Z1826 100),Z2457⟩,⟨⟨(R Z446 u26 26),Z3486,(R Z446 u26 26),(R Z446 u26 26)⟩,⟨(R u71 Z1153 71),(R Z4038 u84 84),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u7 Z1965 7),(R Z2618 u59 59)⟩,⟨⟨Z586,Z3707,Z586,Z586⟩,⟨(R u32 Z1380 32),(R Z4144 u60 60),(R u32 Z1380 32),(R u32 Z1380 32)⟩,Z2192,(R Z2778 u62 62)⟩,⟨⟨Z735,Z3854,Z735,Z735⟩,Z1573,(R Z2354 u62 62),Z2869⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3335,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1034,Z3978,Z1034,Z1034⟩,(R u100 Z1851 100),(R u57 Z2497 57)⟩,⟨⟨Z481,Z3531,Z481,Z481⟩,⟨(R u57 Z1229 57),Z4071,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u71 Z2003 71),Z2651⟩,⟨⟨Z619,Z3738,Z619,Z619⟩,⟨Z1437,(R Z4160 u62 62),Z1437,Z1437⟩,Z2230,Z2796⟩,⟨⟨(R u1 Z804 1),Z3902,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1640,Z2374,Z2908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z3117 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u90 Z876 90),Z3928,(R u90 Z876 90),(R u90 Z876 90)⟩,(R Z1716 u36 36),Z2399⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3401,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1077 6),Z4004,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1902 u69 69),Z2559⟩,⟨⟨Z525,Z3602,Z525,Z525⟩,⟨(R u90 Z1307 90),Z4116,(R u90 Z1307 90),(R u90 Z1307 90)⟩,(R u57 Z2080 57),Z2712⟩,⟨⟨(R u70 Z667 70),Z3787,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1480 u125 125),Z2268,Z2820⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u128 Z3245 128),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z924,Z3944,Z924,Z924⟩,(R Z1768 u36 36),Z2429⟩,⟨⟨(R u65 Z396 65),Z3445,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1120 7),Z4023,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u70 Z1938 70),Z2580⟩,⟨⟨Z563,Z3645,Z563,Z563⟩,⟨Z1351,Z4132,Z1351,Z1351⟩,Z2154,(R Z2748 u125 125)⟩,⟨⟨(R u7 Z703 7),Z3827,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1537 32),(R (R Z2325 u105 105) u125 125),Z2849⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u128 (R Z3316 u96 96) 128),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z975,Z3966,Z975,Z975⟩,(R u100 Z1830 100),(R Z2461 u64 64)⟩,⟨⟨Z454,Z3495,Z454,Z454⟩,⟨Z1163,(R Z4042 u84 84),Z1163,Z1163⟩,(R u7 Z1974 7),Z2624⟩,⟨⟨Z593,Z3713,Z593,Z593⟩,⟨(R (R Z1399 u26 26) u60 60),Z4148,(R (R Z1399 u26 26) u60 60),(R (R Z1399 u26 26) u60 60)⟩,(R Z2196 u59 59),Z2782⟩,⟨⟨Z746,Z3875,Z746,Z746⟩,Z1579,Z2359,(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3351,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1041,(R Z3982 u84 84),Z1041,Z1041⟩,Z1869,(R u57 Z2505 57)⟩,⟨⟨Z490,Z3546,Z490,Z490⟩,⟨(R u57 Z1235 57),(R Z4075 u62 62),(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z2019,Z2674⟩,⟨⟨(R Z628 u69 69),Z3756,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1450,Z4164,Z1450,Z1450⟩,(R u100 Z2251 100),Z2802⟩,⟨⟨(R u65 Z821 65),(R Z3906 u84 84),(R u65 Z821 65),(R u65 Z821 65)⟩,(R u1 Z1653 1),Z2381,(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z3124 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z894 u84 84),Z3932,(R Z894 u84 84),(R Z894 u84 84)⟩,Z1725,Z2411⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3412,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1093 70),Z4008,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u6 Z1909 6),Z2563⟩,⟨⟨Z530,Z3616,Z530,Z530⟩,⟨(R (R u90 Z1318 90) u122 122),(R Z4120 u60 60),(R (R u90 Z1318 90) u122 122),(R (R u90 Z1318 90) u122 122)⟩,Z2122,Z2723⟩,⟨⟨(R u70 Z674 70),Z3794,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1506 u26 26) u62 62),Z2285,Z2833⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3263 u123 123) u125 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z942,Z3950,Z942,Z942⟩,(R u100 Z1775 100),Z2433⟩,⟨⟨(R u65 Z408 65),Z3463,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1130 7),Z4027,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u70 Z1946 70),(R Z2589 u122 122)⟩,⟨⟨Z575,Z3665,Z575,Z575⟩,⟨Z1360,Z4136,Z1360,Z1360⟩,(R (R Z2164 u105 105) u122 122),Z2753⟩,⟨⟨(R u71 Z720 71),Z3831,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1541 32),Z2329,Z2855⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3320,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1006,Z3970,Z1006,Z1006⟩,(R u100 Z1837 100),(R u128 Z2471 128)⟩,⟨⟨(R u90 Z463 90),Z3509,(R u90 Z463 90),(R u90 Z463 90)⟩,⟨Z1176,(R (R Z4046 u62 62) u84 84),Z1176,Z1176⟩,(R u71 Z1988 71),Z2639⟩,⟨⟨(R Z602 u5 5),Z3719,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u90 Z1417 90),Z4152,(R u90 Z1417 90),(R u90 Z1417 90)⟩,(R (R Z2217 u105 105) u123 123),Z2786⟩,⟨⟨(R u32 Z758 32),Z3883,(R u32 Z758 32),(R u32 Z758 32)⟩,(R Z1584 u96 96),Z2363,(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3372,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1051 u69 69),Z3988,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1879,(R u121 Z2522 121)⟩,⟨⟨Z501,Z3572,Z501,Z501⟩,⟨(R u121 (R u90 Z1251 90) 121),Z4081,(R u121 (R u90 Z1251 90) 121),(R u121 (R u90 Z1251 90) 121)⟩,(R u100 Z2042 100),(R u100 Z2679 100)⟩,⟨⟨Z633,Z3761,Z633,Z633⟩,Z1456,Z2255,Z2806⟩,⟨⟨(R u65 Z830 65),Z3912,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u65 Z1673 65),Z2385,(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z3209 u122 122) u125 125),Z35,Z35⟩,⟨Z903,(R Z3936 u62 62),Z903,Z903⟩,(R u100 Z1733 100),Z2415⟩,⟨⟨Z368,Z3424,Z368,Z368⟩,⟨(R u70 Z1100 70),(R Z4012 u62 62),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u6 Z1918 6),Z2567⟩,⟨⟨Z550,Z3620,Z550,Z550⟩,⟨Z1322,Z4124,Z1322,Z1322⟩,Z2135,Z2729⟩,⟨⟨Z682,Z3806,Z682,Z682⟩,Z1516,Z2300,Z2838⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u128 Z3295 128),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z949 u84 84),Z3958,(R Z949 u84 84),(R Z949 u84 84)⟩,Z1784,Z2444⟩,⟨⟨Z425,Z3470,Z425,Z425⟩,⟨(R u71 Z1146 71),Z4031,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u70 Z1951 70),Z2594⟩,⟨⟨Z579,Z3690,Z579,Z579⟩,⟨(R Z1372 u123 123),Z4140,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R Z2169 u122 122),Z2759⟩,⟨⟨(R u71 Z727 71),Z3837,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1552,Z2334,Z2859⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3327,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1022,(R Z3974 u60 60),Z1022,Z1022⟩,(R u100 Z1847 100),Z2488⟩,⟨⟨Z475,Z3517,Z475,Z475⟩,⟨(R (R Z1210 u84 84) u96 96),Z4067,(R (R Z1210 u84 84) u96 96),(R (R Z1210 u84 84) u96 96)⟩,(R u71 Z1997 71),(R Z2645 u123 123)⟩,⟨⟨Z612,Z3727,Z612,Z612⟩,⟨Z1430,(R Z4156 u62 62),Z1430,Z1430⟩,(R (R Z2222 u105 105) u123 123),Z2791⟩,⟨⟨(R Z791 u96 96),Z3896,(R Z791 u96 96),(R Z791 u96 96)⟩,(R (R u32 Z1610 32) u64 64),Z2368,(R u128 Z2893 128)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3378,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1057,Z3996,Z1057,Z1057⟩,Z1884,(R u121 Z2529 121)⟩,⟨⟨Z507,Z3578,Z507,Z507⟩,⟨(R u121 Z1258 121),Z4085,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u100 Z2054 100),(R u100 Z2687 100)⟩,⟨⟨(R u6 Z644 6),Z3775,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1465,(R u100 Z2260 100),Z2810⟩,⟨⟨(R u65 Z837 65),Z3920,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u65 Z1685 65),Z2389,(R u121 Z2943 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u128 Z3097 128),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z858,Z3925,Z858,Z858⟩,Z1701,Z2395⟩,⟨⟨(R u71 Z313 71),Z3386,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1069 6),Z4001,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1895,Z2552⟩,⟨⟨Z519,Z3593,Z519,Z519⟩,⟨(R u90 Z1301 90),Z4113,(R u90 Z1301 90),(R u90 Z1301 90)⟩,(R u57 Z2074 57),Z2703⟩,⟨⟨(R u6 Z653 6),Z3783,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1477 u125 125),Z2265,Z2815⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3235 u64 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z916,Z3941,Z916,Z916⟩,Z1758,Z2424⟩,⟨⟨(R u1 Z382 1),Z3437,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1113 7),Z4018,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u6 Z1925 6),Z2574⟩,⟨⟨Z555,Z3641,Z555,Z555⟩,⟨(R Z1346 u59 59),(R Z4129 u60 60),(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z2141,Z2742⟩,⟨⟨(R u7 Z695 7),Z3817,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1534,Z2311,Z2845⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u128 Z3307 128),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z972,Z3963,Z972,Z972⟩,(R u100 Z1827 100),(R Z2458 u64 64)⟩,⟨⟨(R u90 Z450 90),Z3488,(R u90 Z450 90),(R u90 Z450 90)⟩,⟨(R u71 Z1155 71),(R Z4039 u84 84),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u7 Z1967 7),(R Z2619 u59 59)⟩,⟨⟨Z587,Z3708,Z587,Z587⟩,⟨(R u32 Z1381 32),(R Z4145 u62 62),(R u32 Z1381 32),(R u32 Z1381 32)⟩,(R Z2193 u59 59),(R Z2779 u62 62)⟩,⟨⟨Z739,Z3861,Z739,Z739⟩,Z1575,Z2356,Z2871⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3337,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1035,Z3979,Z1035,Z1035⟩,Z1852,(R u57 Z2499 57)⟩,⟨⟨Z484,Z3539,Z484,Z484⟩,⟨(R u57 Z1231 57),Z4072,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u71 Z2004 71),Z2654⟩,⟨⟨Z622,Z3739,Z622,Z622⟩,⟨Z1439,Z4161,Z1439,Z1439⟩,Z2236,Z2797⟩,⟨⟨(R u1 Z806 1),Z3903,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u1 Z1644 1),Z2377,(R u57 Z2915 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z3118 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z878,Z3929,Z878,Z878⟩,(R u100 Z1720 100),Z2401⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3403,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1079,Z4005,Z1079,Z1079⟩,(R Z1903 u69 69),Z2560⟩,⟨⟨Z527,Z3613,Z527,Z527⟩,⟨(R u90 Z1309 90),Z4117,(R u90 Z1309 90),(R u90 Z1309 90)⟩,(R u57 Z2081 57),Z2719⟩,⟨⟨(R u70 Z668 70),Z3789,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1481,(R u100 Z2269 100),Z2821⟩⟩,⟨⟨⟨Z88,(R u128 Z3246 128),Z88,Z88⟩,⟨Z935,(R Z3945 u84 84),Z935,Z935⟩,(R Z1769 u36 36),Z2430⟩,⟨⟨(R u65 Z399 65),Z3446,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1122 7),Z4024,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u70 Z1940 70),Z2583⟩,⟨⟨Z567,Z3651,Z567,Z567⟩,⟨Z1353,Z4133,Z1353,Z1353⟩,Z2156,(R Z2750 u125 125)⟩,⟨⟨Z709,Z3828,Z709,Z709⟩,(R u32 Z1538 32),(R Z2326 u125 125),Z2850⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3317,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z976,Z3967,Z976,Z976⟩,(R u100 Z1831 100),(R u128 Z2464 128)⟩,⟨⟨(R u90 Z457 90),Z3501,(R u90 Z457 90),(R u90 Z457 90)⟩,⟨(R u32 Z1168 32),(R Z4043 u84 84),(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u7 Z1976 7),Z2632⟩,⟨⟨Z596,Z3715,Z596,Z596⟩,⟨(R u90 Z1404 90),Z4149,(R u90 Z1404 90),(R u90 Z1404 90)⟩,Z2201,Z2783⟩,⟨⟨(R u32 Z749 32),Z3880,(R u32 Z749 32),(R u32 Z749 32)⟩,(R Z1581 u96 96),Z2360,(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3352,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1043,Z3985,Z1043,Z1043⟩,(R Z1874 u5 5),(R u57 Z2506 57)⟩,⟨⟨Z493,Z3547,Z493,Z493⟩,⟨(R Z1237 u26 26),Z4076,(R Z1237 u26 26),(R Z1237 u26 26)⟩,Z2025,Z2675⟩,⟨⟨(R Z630 u69 69),Z3758,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1451,(R (R Z4165 u60 60) u62 62),Z1451,Z1451⟩,Z2252,Z2803⟩,⟨⟨(R u65 Z824 65),Z3909,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u1 Z1656 1),Z2382,(R u57 Z2923 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u128 Z3198 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z898,(R Z3933 u60 60),Z898,Z898⟩,Z1727,Z2412⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3415,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1095 70),(R Z4009 u60 60),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u6 Z1912 6),Z2564⟩,⟨⟨Z534,Z3617,Z534,Z534⟩,⟨(R (R u90 Z1319 90) u122 122),(R Z4121 u62 62),(R (R u90 Z1319 90) u122 122),(R (R u90 Z1319 90) u122 122)⟩,Z2124,Z2724⟩,⟨⟨(R u70 Z676 70),Z3801,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u90 Z1512 90),Z2294,Z2835⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u128 Z3291 128),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z945 u84 84),Z3951,(R Z945 u84 84),(R Z945 u84 84)⟩,(R u100 Z1777 100),Z2435⟩,⟨⟨(R u65 Z411 65),Z3465,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1132,Z4028,Z1132,Z1132⟩,(R u70 Z1947 70),(R Z2591 u122 122)⟩,⟨⟨Z576,Z3670,Z576,Z576⟩,⟨Z1365,(R Z4137 u60 60),Z1365,Z1365⟩,(R (R Z2166 u105 105) u122 122),Z2754⟩,⟨⟨(R u71 Z721 71),Z3832,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1543 32),Z2330,Z2856⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3321,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1008,Z3971,Z1008,Z1008⟩,(R u100 Z1839 100),(R u128 Z2473 128)⟩,⟨⟨(R u90 Z466 90),Z3510,(R u90 Z466 90),(R u90 Z466 90)⟩,⟨(R u32 Z1178 32),(R Z4047 u84 84),(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u71 Z1991 71),(R Z2641 u123 123)⟩,⟨⟨Z607,Z3721,Z607,Z607⟩,⟨(R (R Z1426 u84 84) u96 96),Z4153,(R (R Z1426 u84 84) u96 96),(R (R Z1426 u84 84) u96 96)⟩,(R (R Z2219 u105 105) u123 123),Z2787⟩,⟨⟨Z761,Z3884,Z761,Z761⟩,(R Z1585 u96 96),Z2365,(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3373,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1053 u69 69),Z3993,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1880,(R u121 Z2523 121)⟩,⟨⟨Z503,Z3574,Z503,Z503⟩,⟨(R u121 (R u90 Z1252 90) 121),Z4082,(R u121 (R u90 Z1252 90) 121),(R u121 (R u90 Z1252 90) 121)⟩,(R u100 Z2043 100),(R u100 Z2681 100)⟩,⟨⟨(R u6 Z635 6),Z3762,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1457,(R u100 Z2257 100),Z2807⟩,⟨⟨(R u65 Z832 65),Z3917,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u65 Z1676 65),Z2386,(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3211,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z905,Z3937,Z905,Z905⟩,Z1736,Z2419⟩,⟨⟨(R u1 Z370 1),Z3427,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1102 70),Z4013,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u6 Z1920 6),Z2568⟩,⟨⟨Z551,Z3623,Z551,Z551⟩,⟨Z1324,Z4125,Z1324,Z1324⟩,Z2136,Z2733⟩,⟨⟨Z686,Z3808,Z686,Z686⟩,Z1517,Z2301,Z2839⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u128 Z3296 128),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z952,Z3959,Z952,Z952⟩,Z1786,Z2446⟩,⟨⟨Z428,Z3472,Z428,Z428⟩,⟨(R u71 Z1148 71),(R Z4033 u84 84),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1952,Z2613⟩,⟨⟨Z580,Z3691,Z580,Z580⟩,⟨(R Z1373 u123 123),Z4141,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2170,Z2760⟩,⟨⟨(R u71 Z729 71),Z3839,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1553,Z2336,Z2862⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3328,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1025 u5 5),(R Z3975 u62 62),(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u100 Z1848 100),(R u57 Z2490 57)⟩,⟨⟨Z477,Z3519,Z477,Z477⟩,⟨(R (R Z1214 u84 84) u96 96),Z4068,(R (R Z1214 u84 84) u96 96),(R (R Z1214 u84 84) u96 96)⟩,(R u71 Z1999 71),(R Z2646 u123 123)⟩,⟨⟨Z613,Z3733,Z613,Z613⟩,⟨Z1431,Z4157,Z1431,Z1431⟩,Z2223,Z2792⟩,⟨⟨Z792,Z3897,Z792,Z792⟩,(R (R u32 Z1611 32) u64 64),Z2369,(R u128 Z2896 128)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3380,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1060 6),Z3997,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1886,(R u121 Z2531 121)⟩,⟨⟨Z510,Z3579,Z510,Z510⟩,⟨(R u121 Z1260 121),Z4086,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z2061,(R u100 Z2690 100)⟩,⟨⟨(R u6 Z647 6),Z3776,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1466,Z2261,Z2811⟩,⟨⟨Z840,Z3921,Z840,Z840⟩,(R Z1687 u105 105),Z2390,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3102 u122 122) u123 123),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z866 u26 26),Z3926,(R Z866 u26 26),(R Z866 u26 26)⟩,Z1710,Z2396⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3388,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1073 6),Z4002,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1900 u69 69),Z2553⟩,⟨⟨Z521,Z3596,Z521,Z521⟩,⟨(R u90 Z1303 90),Z4114,(R u90 Z1303 90),(R u90 Z1303 90)⟩,(R u57 Z2076 57),Z2704⟩,⟨⟨Z656,Z3784,Z656,Z656⟩,(R Z1478 u125 125),(R u100 Z2266 100),Z2817⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3236 u59 59) u64 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z919,Z3942,Z919,Z919⟩,Z1760,Z2425⟩,⟨⟨(R u1 Z385 1),Z3439,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1116 7),Z4021,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1926,Z2577⟩,⟨⟨Z557,Z3642,Z557,Z557⟩,⟨(R Z1347 u59 59),(R Z4130 u62 62),(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2142,Z2745⟩,⟨⟨(R u7 Z697 7),Z3823,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1535 32),Z2317,Z2846⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u128 (R Z3314 u96 96) 128),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z973,Z3964,Z973,Z973⟩,(R u100 Z1828 100),(R Z2459 u64 64)⟩,⟨⟨Z451,Z3489,Z451,Z451⟩,⟨(R u71 Z1156 71),(R Z4040 u84 84),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u7 Z1968 7),(R Z2620 u59 59)⟩,⟨⟨Z590,Z3710,Z590,Z590⟩,⟨Z1383,Z4146,Z1383,Z1383⟩,(R Z2194 u59 59),Z2780⟩,⟨⟨(R u32 Z742 32),Z3866,(R u32 Z742 32),(R u32 Z742 32)⟩,Z1576,Z2357,Z2872⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3339,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1037,Z3980,Z1037,Z1037⟩,Z1860,(R u57 Z2502 57)⟩,⟨⟨Z486,Z3540,Z486,Z486⟩,⟨(R u57 Z1232 57),Z4073,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z2005,Z2660⟩,⟨⟨Z625,Z3741,Z625,Z625⟩,⟨Z1440,(R Z4162 u60 60),Z1440,Z1440⟩,(R (R Z2247 u36 36) u60 60),Z2800⟩,⟨⟨(R u1 Z809 1),Z3904,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u1 Z1647 1),Z2379,(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z3122 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u90 Z880 90),Z3930,(R u90 Z880 90),(R u90 Z880 90)⟩,(R u100 Z1721 100),Z2409⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3405,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1089 70),Z4006,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1904 u69 69),Z2561⟩,⟨⟨Z528,Z3614,Z528,Z528⟩,⟨(R u90 Z1312 90),Z4118,(R u90 Z1312 90),(R u90 Z1312 90)⟩,(R u57 Z2083 57),Z2721⟩,⟨⟨(R u70 Z670 70),Z3791,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1483 32),Z2272,Z2823⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u128 Z3247 128),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z937,(R Z3946 u84 84),Z937,Z937⟩,(R u100 Z1773 100),Z2431⟩,⟨⟨(R u65 Z402 65),Z3454,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1127 7),Z4025,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u70 Z1941 70),Z2586⟩,⟨⟨Z569,Z3661,Z569,Z569⟩,⟨Z1354,Z4134,Z1354,Z1354⟩,Z2158,(R Z2751 u125 125)⟩,⟨⟨(R u71 Z714 71),Z3829,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1539 32),(R (R Z2327 u105 105) u125 125),Z2853⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3318,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z977,Z3968,Z977,Z977⟩,(R u100 Z1833 100),(R u128 Z2467 128)⟩,⟨⟨(R u90 Z459 90),Z3505,(R u90 Z459 90),(R u90 Z459 90)⟩,⟨(R u32 Z1172 32),(R Z4044 u84 84),(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u7 Z1977 7),Z2633⟩,⟨⟨Z599,Z3716,Z599,Z599⟩,⟨(R u90 Z1405 90),(R Z4150 u60 60),(R u90 Z1405 90),(R u90 Z1405 90)⟩,Z2203,Z2784⟩,⟨⟨Z752,Z3881,Z752,Z752⟩,(R Z1582 u96 96),Z2361,Z2882⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3353,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1045,Z3986,Z1045,Z1045⟩,(R Z1875 u5 5),(R u121 Z2516 121)⟩,⟨⟨Z495,Z3557,Z495,Z495⟩,⟨(R u121 (R u90 Z1246 90) 121),Z4079,(R u121 (R u90 Z1246 90) 121),(R u121 (R u90 Z1246 90) 121)⟩,(R Z2033 u36 36),(R u100 Z2676 100)⟩,⟨⟨(R Z631 u69 69),Z3759,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1452,(R Z4166 u60 60),Z1452,Z1452⟩,Z2253,Z2804⟩,⟨⟨(R u65 Z826 65),Z3910,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1661,Z2383,(R u57 Z2924 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u128 Z3199 128),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z900,(R Z3934 u60 60),Z900,Z900⟩,(R u100 Z1730 100),Z2413⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3417,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1097 70),(R Z4010 u60 60),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u6 Z1914 6),Z2565⟩,⟨⟨Z537,Z3618,Z537,Z537⟩,⟨(R (R u90 Z1320 90) u122 122),Z4122,(R (R u90 Z1320 90) u122 122),(R (R u90 Z1320 90) u122 122)⟩,Z2128,Z2725⟩,⟨⟨(R u70 Z677 70),Z3803,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u90 Z1513 90),Z2297,Z2836⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u128 Z3292 128),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z947 u84 84),Z3952,(R Z947 u84 84),(R Z947 u84 84)⟩,(R u100 Z1778 100),Z2437⟩,⟨⟨(R Z417 u105 105),Z3467,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u71 Z1142 71),(R Z4029 u60 60),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u70 Z1949 70),(R Z2592 u122 122)⟩,⟨⟨Z577,Z3672,Z577,Z577⟩,⟨(R Z1370 u123 123),(R Z4138 u62 62),(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R (R Z2167 u105 105) u122 122),Z2756⟩,⟨⟨(R u71 Z723 71),Z3833,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1544 32),Z2331,Z2857⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3323,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1013,Z3972,Z1013,Z1013⟩,(R u100 Z1841 100),(R u128 Z2475 128)⟩,⟨⟨Z469,Z3512,Z469,Z469⟩,⟨(R u32 Z1181 32),Z4063,(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u71 Z1993 71),(R Z2642 u123 123)⟩,⟨⟨Z609,Z3722,Z609,Z609⟩,⟨Z1428,Z4154,Z1428,Z1428⟩,(R (R Z2220 u105 105) u123 123),Z2788⟩,⟨⟨(R Z789 u96 96),Z3885,(R Z789 u96 96),(R Z789 u96 96)⟩,(R u32 Z1608 32),Z2366,(R u128 Z2887 128)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3375,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1055 u69 69),Z3994,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1881,(R u121 Z2525 121)⟩,⟨⟨Z504,Z3575,Z504,Z504⟩,⟨(R u121 Z1255 121),Z4083,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u100 Z2048 100),Z2684⟩,⟨⟨(R u6 Z638 6),Z3763,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1460,(R u100 Z2258 100),Z2808⟩,⟨⟨(R u65 Z834 65),Z3918,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u65 Z1679 65),Z2387,(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3232 u59 59) u64 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z907,Z3938,Z907,Z907⟩,Z1744,Z2420⟩,⟨⟨(R u1 Z373 1),Z3432,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1103 70),Z4014,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u6 Z1921 6),Z2570⟩,⟨⟨Z552,Z3632,Z552,Z552⟩,⟨Z1336,Z4126,Z1336,Z1336⟩,Z2138,Z2736⟩,⟨⟨(R u7 Z688 7),Z3809,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u90 Z1525 90),Z2302,Z2840⟩⟩,⟨⟨⟨(R Z163 u36 36),(R u128 Z3301 128),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z953,Z3960,Z953,Z953⟩,Z1789,Z2450⟩,⟨⟨Z434,Z3479,Z434,Z434⟩,⟨(R u71 Z1150 71),(R Z4034 u84 84),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1958,(R Z2615 u59 59)⟩,⟨⟨Z583,Z3694,Z583,Z583⟩,⟨(R Z1374 u123 123),Z4142,(R Z1374 u123 123),(R Z1374 u123 123)⟩,Z2177,Z2765⟩,⟨⟨(R u71 Z730 71),Z3840,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1571,Z2340,Z2863⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3331,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1027 u5 5),(R Z3976 u62 62),(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u100 Z1849 100),(R u57 Z2493 57)⟩,⟨⟨Z478,Z3521,Z478,Z478⟩,⟨(R (R Z1215 u84 84) u96 96),Z4069,(R (R Z1215 u84 84) u96 96),(R (R Z1215 u84 84) u96 96)⟩,(R u71 Z2000 71),Z2647⟩,⟨⟨Z616,Z3735,Z616,Z616⟩,⟨Z1433,Z4158,Z1433,Z1433⟩,Z2224,Z2793⟩,⟨⟨(R u1 Z795 1),Z3900,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R u32 Z1612 32) u64 64),Z2371,(R u128 Z2899 128)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3382,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1063 6),Z3998,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1889,(R u121 Z2532 121)⟩,⟨⟨Z512,Z3582,Z512,Z512⟩,⟨(R u121 Z1261 121),(R Z4087 u60 60),(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u57 Z2067 57),(R Z2695 u84 84)⟩,⟨⟨(R u6 Z648 6),Z3778,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1468,Z2262,Z2812⟩,⟨⟨Z845,Z3922,Z845,Z845⟩,Z1693,Z2392,(R u57 Z2954 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223028 ok2223028)
