import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2439041 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 105563317338136) (lf 286739) (lf 286739)) (lf 106114751766697) (lf 123159329751244) (lf 68726792429613)) (node (node (lf 31338296188951) (lf 123158187999296) (lf 31338296188951) (lf 31338296188951)) (lf 94905178124558541550665754) (lf 1117012018962530456) (lf 2023651)) (node (lf 123708011454623) (lf 1144019321196232862) (lf 123710025162911) (lf 8389402689)) (node (lf 97318121808009) (lf 117661570228418) (lf 1062977070778040516) (lf 3375445))) (node (node (node (lf 148439304618014) (lf 117659019165736) (lf 148439304618014) (lf 148439304618014)) (lf 837768498751226002) (lf 14430134467) (lf 139104127590573)) (node (node (lf 7969822190145161560200) (lf 119861129461846) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1548349) (lf 990912328639266970) (lf 136905775456473)) (node (lf 11476983971) (lf 869299194036617376) (lf 6510338129) (lf 3178765)) (node (lf 129204361732267) (lf 129206375243971) (lf 9076870068535266394278) (lf 3318163))) (node (node (node (lf 29138736029715) (lf 125356405981236) (lf 29138736029715) (lf 29138736029715)) (lf 103915996881045) (lf 990910679573217428) (lf 17114718415)) (node (node (lf 1286173) (lf 126458870415456) (lf 1286173) (lf 1286173)) (lf 103916399665309) (lf 139103322218715) (lf 8255266907)) (node (lf 125906229436579) (lf 8338874188302428700867) (lf 1013430876934635680) (lf 3490077)) (node (lf 15906218155) (lf 14027432139) (lf 15638257893) (lf 3457387))) (node (node (node (lf 117110136348821) (lf 2064508) (lf 117110136348821) (lf 117110136348821)) (lf 66524279021593) (lf 9076798002144061571222) (lf 15906709681)) (node (node (lf 6375596055) (lf 139653681234026) (lf 6375596055) (lf 6375596055)) (lf 9298023808193998979228) (lf 9298167940976811344028) (lf 140204310388927)) (node (lf 127005338443943) (lf 125358017388738) (lf 15504007363) (lf 3359035)) (node (lf 12819243183) (lf 14027448519) (lf 131407546245323) (lf 3506553)))) (node (node (node (node (lf 1597603) (lf 123155503644696) (lf 1597603) (lf 1597603)) (lf 864788446912544936) (lf 5704933443) (lf 15906726061)) (node (node (lf 10330428900450345598984) (lf 136352327729216) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 105016045559979) (lf 52232909840411) (lf 1859763)) (node (lf 123708011454617) (lf 106115691421857) (lf 140202699612375) (lf 3195139)) (node (lf 8560081976655523119240) (lf 1477237857751449668) (lf 1062977070777794724) (lf 3490133))) (node (node (node (lf 13825851550) (lf 126455112319016) (lf 13825851550) (lf 13825851550)) (lf 29140480991253) (lf 8043744303020015894674) (lf 61030076833871)) (node (node (lf 102815008792731) (lf 128657222615126) (lf 102815008792731) (lf 102815008792731)) (lf 33539064504349) (lf 68725987057755) (lf 136905708339416)) (node (lf 8338730055520019054755) (lf 6644342851) (lf 123710025212113) (lf 3293453)) (node (lf 102816082649251) (lf 129207314800843) (lf 9076870067985174806694) (lf 3424613))) (node (node (node (lf 46731190542357) (lf 138550545711156) (lf 46731190542357) (lf 46731190542357)) (lf 846776247694688404) (lf 1540282755446358086) (lf 140203773485263)) (node (node (lf 10805813403) (lf 139653010145376) (lf 10805813403) (lf 10805813403)) (lf 106115557138605) (lf 121510733455517) (lf 8389501021)) (node (lf 125906229502117) (lf 55530505150531) (lf 6778806339) (lf 3457321)) (node (lf 12684992677) (lf 14027432133) (lf 15638257833) (lf 3482023))) (node (node (node (lf 954862087519248530) (lf 117660227125306) (lf 954862087519248530) (lf 954862087519248530)) (lf 101716973658265) (lf 123709622509781) (lf 130857723297968)) (node (lf 14966595743) (lf 69823216705567) (lf 53332690034775) (lf 140204243271870)) (node (lf 126455515512999) (lf 1630279) (lf 8634112179769926238370) (lf 3350935)) (node (lf 16040452267) (lf 14966972619) (lf 131407411765419) (lf 3391869)))) (node (node (node (node (lf 145138219417609) (lf 136349643374616) (lf 145138219417609) (lf 145138219417609)) (lf 3557187603) (lf 5839151123) (lf 139104127639757)) (node (node (lf 119309428007063) (lf 119860995244116) (lf 119309428007063) (lf 119309428007063)) (lf 105015911276715) (lf 122610379350219) (lf 16712130791)) (node (lf 1008911880453062808) (lf 106115557171377) (lf 140202699579599) (lf 3350935)) (node (lf 1400875) (lf 1663051) (lf 13208337187768711561254) (lf 3424599))) (node (node (node (lf 10134659219) (lf 139649252048936) (lf 10134659219) (lf 10134659219)) (lf 11363464594523139899412) (lf 1531274456545771540) (lf 13503584176538181550126)) (node (node (lf 120409073885339) (lf 123159932829786) (lf 120409073885339) (lf 120409073885339)) (lf 35738221977645) (lf 68725718605853) (lf 136904768684216)) (node (lf 55528894275619) (lf 13624713411) (lf 123709890961617) (lf 3260687)) (node (lf 837765199746654370) (lf 1679437) (lf 57731273498665) (lf 3359079))) (node (node (node (lf 99516071190675) (lf 1736788) (lf 99516071190675) (lf 99516071190675)) (lf 35737953542169) (lf 122610110882003) (lf 9372022478413690945710)) (node (node (lf 10805813397) (lf 138553766936676) (lf 10805813397) (lf 10805813397)) (lf 139101174472861) (lf 139103322218709) (lf 16980476092)) (node (lf 1026919682631049378) (lf 6778691653) (lf 6913024035) (lf 3211569)) (node (lf 1433647) (lf 15906480325) (lf 136904835899561) (lf 3473779))) (node (node (node (lf 47830836387863) (lf 126456320278586) (lf 47830836387863) (lf 47830836387863)) (lf 136902151184553) (lf 123709622509721) (lf 129757943038128)) (node (lf 12819095703) (lf 140200686117039) (lf 69825364451415) (lf 8523849849)) (node (lf 31338833174537) (lf 6912860231) (lf 13134568226422340206628) (lf 3375433)) (node (lf 8781505959783715651750) (lf 16040845519) (lf 1062978719843958954) (lf 3359103)))) (node (node (node (node (lf 1417373) (lf 1376296) (lf 1417373) (lf 1417373)) (lf 12148170915) (lf 14698586323) (lf 15906676909)) (node (node (lf 6789122479188201341064) (lf 128657088397396) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 855787295844221082) (lf 122610245001371) (lf 16577781975)) (node (lf 3422871587) (lf 7121298999747529801888) (lf 9371954918371161194654) (lf 3547567)) (node (lf 10994520702001000833058) (lf 12175328513094859710530) (lf 135805324288167) (lf 3359067))) (node (node (node (lf 12013756563) (lf 116560312827956) (lf 12013756563) (lf 12013756563)) (lf 103915996995749) (lf 121510599237829) (lf 16040943791)) (node (node (lf 120409073868947) (lf 136354072559706) (lf 120409073868947) (lf 120409073868947)) (lf 106115557187757) (lf 105181121531399715726917660) (lf 8389615675)) (node (lf 55528894341157) (lf 14161600707) (lf 1013431976714764496) (lf 3277079)) (node (lf 3288703019) (lf 6241787981) (lf 8121032805) (lf 3506535))) (node (node (node (lf 117110136283283) (lf 1867876) (lf 117110136283283) (lf 117110136283283)) (lf 66524279119897) (lf 122610110881943) (lf 16040927441)) (node (node (lf 14832345237) (lf 138553901154406) (lf 14832345237) (lf 14832345237)) (lf 9298023808194401697964) (lf 139103053717709) (lf 2089087)) (node (lf 56628003282983) (lf 125907840311491) (lf 15772459235) (lf 3424565)) (node (lf 4228243499) (lf 7449747535) (lf 109412288176133265261609034) (lf 3375481))) (node (node (node (lf 117658348617879) (lf 139650460008506) (lf 117658348617879) (lf 117658348617879)) (lf 1116998273120764056) (lf 136903762026649) (lf 811091)) (node (lf 35736342732825) (lf 864796144299262110) (lf 140202833862875) (lf 8523817025)) (node (lf 101716168335525) (lf 118211393151171) (lf 130307497681093) (lf 3162443)) (node (lf 11879702701) (lf 6510223437) (lf 59930565189677) (lf 3473791))))) (node (node (node (node (node (lf 141841429446674) (lf 116558433779736) (lf 141841429446674) (lf 141841429446674)) (lf 11879686313) (lf 1728595) (lf 15906726117)) (node (node (lf 31337759301641) (lf 125357211287616) (lf 31337759301641) (lf 31337759301641)) (lf 94905178124558541550600218) (lf 1117015867454570648) (lf 2023635)) (node (lf 106113677893785) (lf 1581121) (lf 140202833862863) (lf 8120967233)) (node (lf 128105521160357) (lf 126457663250626) (lf 1062977070778040484) (lf 3391829))) (node (node (node (lf 1433759) (lf 119858042454056) (lf 1433759) (lf 1433759)) (lf 1482805) (lf 14430134419) (lf 9298226494919463764140)) (node (node (lf 50031738724379) (lf 123159664394326) (lf 50031738724379) (lf 50031738724379)) (lf 35738222026805) (lf 999919527894007962) (lf 136905775456441)) (node (lf 12013854883) (lf 869298094524989600) (lf 6510321745) (lf 3195149)) (node (lf 102815948431523) (lf 129207314784459) (lf 8781695141208057757862) (lf 3514795))) (node (node (node (lf 46730922074131) (lf 126455917625396) (lf 46730922074131) (lf 46730922074131)) (lf 846777897163571364) (lf 972894631594852500) (lf 17114718383)) (node (node (lf 6241361941) (lf 128657893703776) (lf 6241361941) (lf 6241361941)) (lf 139100906021045) (lf 123709890977949) (lf 8255266875)) (node (lf 99517413531813) (lf 1613893) (lf 1859683) (lf 3227943)) (node (lf 11879686309) (lf 13758980293) (lf 136904835916005) (lf 3162479))) (node (node (node (lf 810733705035423890) (lf 2080894) (lf 810733705035423890) (lf 810733705035423890)) (lf 106115288703145) (lf 9076770979996205891734) (lf 15906513073)) (node (node (lf 10805829787) (lf 138555109113976) (lf 10805829787) (lf 10805829787)) (lf 1564735) (lf 9298154428528259072156) (lf 140204310257855)) (node (lf 127005338427555) (lf 125358554259650) (lf 15504007331) (lf 3391803)) (node (lf 16040468655) (lf 14966989007) (lf 131407546245291) (lf 3187075)))) (node (node (node (node (lf 13020446866) (lf 125354526933016) (lf 13020446866) (lf 13020446866)) (lf 1466419) (lf 5704933395) (lf 139104127639781)) (node (node (lf 10330428900450345582600) (lf 138551351017536) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 105016045559963) (lf 104576584825608357357961290) (lf 1728691)) (node (lf 864779649745649816) (lf 106115691389105) (lf 122610245099679) (lf 3219847)) (node (lf 8560118005452542083208) (lf 1477237857080344584) (lf 1892455) (lf 3539285))) (node (node (node (lf 1204243) (lf 128654135607336) (lf 1204243) (lf 1204243)) (lf 11363464596172608782372) (lf 1744981) (lf 61030076833839)) (node (node (lf 120407194837147) (lf 136353804124246) (lf 120407194837147) (lf 120407194837147)) (lf 68723570860085) (lf 68725718605909) (lf 136905708339384)) (node (lf 1351717) (lf 5033746499) (lf 123710025179345) (lf 3326221)) (node (lf 129204361715875) (lf 129207314768067) (lf 1908841) (lf 3457381))) (node (node (node (lf 46732801155093) (lf 139650057355316) (lf 46732801155093) (lf 46732801155093)) (lf 846777897163456660) (lf 1540282755446358038) (lf 140203773485231)) (node (node (lf 10537361557) (lf 126459138850916) (lf 10537361557) (lf 10537361557)) (lf 106115557138589) (lf 139103053766861) (lf 14020088513050138345532)) (node (lf 810742502202319010) (lf 55531042021443) (lf 6778806307) (lf 3522857)) (node (lf 15906218149) (lf 14832771277) (lf 136904835915945) (lf 3359091))) (node (node (node (lf 954862087519273109) (lf 119859250413626) (lf 954862087519273109) (lf 954862087519273109)) (lf 136901614280873) (lf 136903762043093) (lf 1071986469257216176)) (node (lf 10671579287) (lf 106115691405487) (lf 69825498701915) (lf 140204243140798)) (node (lf 126455515504802) (lf 5839052867) (lf 1876069) (lf 3547567)) (node (lf 12819226791) (lf 16040714443) (lf 1071986469458690250) (lf 3416479)))) (node (node (node (node (lf 1245321) (lf 138548666662936) (lf 1245321) (lf 1245321)) (lf 3959840803) (lf 6107586627) (lf 139104127639725)) (node (node (lf 88520954912905) (lf 123159530176596) (lf 88520954912905) (lf 88520954912905)) (lf 105015911276699) (lf 122610379350171) (lf 16712130775)) (node (lf 1335331) (lf 106115557171361) (lf 140202699579551) (lf 3416479)) (node (lf 58827831877675) (lf 58829979623499) (lf 13208364209916567142438) (lf 3473751))) (node (node (node (lf 10403094675) (lf 1474612) (lf 10403094675) (lf 10403094675)) (lf 11363464596172608667668) (lf 1531270608053633044) (lf 16040943847)) (node (node (lf 102815008776339) (lf 125358956118106) (lf 102815008776339) (lf 102815008776339)) (lf 68723839311925) (lf 68725987057749) (lf 8523849851)) (node (lf 29140078370853) (lf 14161584323) (lf 123709890961569) (lf 3293455)) (node (lf 1053937981860438178) (lf 5167996997) (lf 8121032807) (lf 3408231))) (node (node (node (lf 117108257235091) (lf 1753174) (lf 117108257235091) (lf 117108257235091)) (lf 66524816023605) (lf 119311441748167) (lf 16040960233)) (node (node (lf 12684894365) (lf 139653278580836) (lf 12684894365) (lf 12684894365)) (lf 139100905971885) (lf 123709890928797) (lf 16980345020)) (node (lf 1026919682631073957) (lf 55531042086981) (lf 7181459523) (lf 3309873)) (node (lf 3288719399) (lf 15906611405) (lf 16712016041) (lf 3506547))) (node (node (node (lf 1252017190694215698) (lf 128655343566906) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 136902151184537) (lf 136903762043033) (lf 1007715)) (node (lf 14966579351) (lf 140200686117023) (lf 52232909938719) (lf 8523849825)) (node (lf 89464347826474012186542088) (lf 6912925767) (lf 13134550210374361710628) (lf 3408201)) (node (lf 1450033) (lf 8781650092566125297862) (lf 1071985919098699946) (lf 3383707)))) (node (node (node (node (lf 1679517) (lf 102265856147496) (lf 1679517) (lf 1679517)) (lf 12148170899) (lf 14295916739) (lf 16980484301)) (node (node (lf 7969714099905612644488) (lf 136353669906516) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 855787295844155546) (lf 999920078253867210) (lf 1144050661371723990)) (node (lf 11208532131) (lf 869299194305118384) (lf 9371954918370892693662) (lf 3383707)) (node (lf 10994736874783114616866) (lf 120410416455883) (lf 128108608413863) (lf 3391835))) (node (node (node (lf 14161240211) (lf 117659824472116) (lf 14161240211) (lf 14161240211)) (lf 103915996995733) (lf 119311307415701) (lf 17114718439)) (node (node (lf 837756402579759250) (lf 138553095848026) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115557187741) (lf 105181121531399715324264476) (lf 8523833451)) (node (lf 99517145063587) (lf 15235342531) (lf 1013431976714764448) (lf 3408153)) (node (lf 11879686315) (lf 6241755205) (lf 66527500738601) (lf 3359083))) (node (node (node (lf 99516339658901) (lf 1884262) (lf 99516339658901) (lf 99516339658901)) (lf 35737953443865) (lf 122609976533143) (lf 16040927409)) (node (node (lf 14832607389) (lf 139653412798566) (lf 14832607389) (lf 14832607389)) (lf 9298023808194401697948) (lf 139103053717661) (lf 8523735135)) (node (lf 1324083581899038754) (lf 125908377182403) (lf 15369789635) (lf 3473717)) (node (lf 7449468967) (lf 7449731143) (lf 109412288176133265261609002) (lf 3408249))) (node (node (node (lf 117658348609682) (lf 116561118134336) (lf 117658348609682) (lf 117658348609682)) (lf 1116994424494424216) (lf 136904298930329) (lf 811059)) (node (lf 53330676293657) (lf 1144019871287689390) (lf 123710025195679) (lf 8523620417)) (node (lf 101716705222823) (lf 127007486173379) (lf 125909316706469) (lf 3244363)) (node (lf 106114751783081) (lf 1513262256791076940) (lf 68726792478797) (lf 92369177608216))))) (node (node (node (node (node (lf 1335443) (lf 117657945423896) (lf 1335443) (lf 1335443)) (lf 12953460909) (lf 5839167571) (lf 16980484331)) (node (node (lf 10330428900450345598996) (lf 126456722931776) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 94905178115550791936065562) (lf 1794139) (lf 2023603)) (node (lf 123705863938201) (lf 106115691421881) (lf 140202833862815) (lf 3162371)) (node (lf 6789194545579406164104) (lf 126458200121538) (lf 1044961022799544484) (lf 3424597))) (node (node (node (lf 1695903) (lf 123156577386536) (lf 1695903) (lf 1695903)) (lf 31339638579221) (lf 14698569923) (lf 1957999)) (node (node (lf 50031738740763) (lf 125358687682646) (lf 50031738740763) (lf 50031738740763)) (lf 68723839311931) (lf 1810525) (lf 136905775325369)) (node (lf 15235080355) (lf 5033730115) (lf 53332555735073) (lf 3244301)) (node (lf 129204227498147) (lf 120410416439491) (lf 9076843046387410583718) (lf 3375461))) (node (node (node (lf 46732801122323) (lf 128654940913716) (lf 46732801122323) (lf 46732801122323)) (lf 846777897163571348) (lf 990909030104334484) (lf 140203773485287)) (node (node (lf 6241624093) (lf 136354475212896) (lf 6241624093) (lf 6241624093)) (lf 139100906021037) (lf 121510733455565) (lf 8255135803)) (node (lf 125905692598437) (lf 5704818755) (lf 6913040483) (lf 3375401)) (node (lf 12685025453) (lf 14832738507) (lf 128108608659625) (lf 3285391))) (node (node (node (lf 954848893111279762) (lf 105565599039546) (lf 954848893111279762) (lf 954848893111279762)) (lf 106115288703129) (lf 9076798002144061472918) (lf 15638077617)) (node (node (lf 10805829783) (lf 139654620758136) (lf 10805829783) (lf 10805829783)) (lf 69823350956091) (lf 9298167940976408625308) (lf 140203773386943)) (node (lf 95668787273890) (lf 1026937276964839618) (lf 15772442819) (lf 3440955)) (node (lf 11745452199) (lf 16040730831) (lf 130307900334251) (lf 3219847)))) (node (node (node (node (lf 1122313) (lf 126454038577176) (lf 1122313) (lf 1122313)) (lf 3959857203) (lf 6107619411) (lf 130307900350669)) (node (node (lf 101715094462613) (lf 139650862661696) (lf 101715094462613) (lf 101715094462613)) (lf 103916399648923) (lf 104576584825608357357961242) (lf 135255098540210)) (node (lf 1008894837821505688) (lf 106115691389089) (lf 140202699612367) (lf 3227907)) (node (lf 8560118009301034123400) (lf 1477237857751449608) (lf 13208364209916567371846) (lf 3359063))) (node (node (node (lf 3422740499) (lf 136350717116456) (lf 3422740499) (lf 3422740499)) (lf 11363464596172608782356) (lf 46734814781461) (lf 69826438291535)) (node (node (lf 102814874558611) (lf 138552827412566) (lf 102814874558611) (lf 102814874558611)) (lf 68723570860077) (lf 51133398294557) (lf 136905708208312)) (node (lf 29139809902627) (lf 97322144410151951708749891) (lf 123710025179297) (lf 3211535)) (node (lf 129205167055019) (lf 981897982156300482) (lf 66527500755045) (lf 3506533))) (node (node (node (lf 46732801187861) (lf 1523770) (lf 46732801187861) (lf 46732801187861)) (lf 1515577) (lf 1540278906820018198) (lf 140203773452495)) (node (node (lf 12684861595) (lf 128658162139236) (lf 12684861595) (lf 12684861595)) (lf 139101174472885) (lf 139103053766813) (lf 139104127525053)) (node (lf 1026915284316102818) (lf 5704884293) (lf 7181492323) (lf 3162411)) (node (lf 15906349229) (lf 15906513101) (lf 16712016101) (lf 3391859))) (node (node (node (lf 1237015) (lf 123157785346106) (lf 1237015) (lf 1237015)) (lf 136901614280857) (lf 119311441764505) (lf 130857723101360)) (node (lf 12819095707) (lf 106115691405471) (lf 69825498701911) (lf 140203706269886)) (node (lf 1384489) (lf 6912794691) (lf 59930162520101) (lf 3490115)) (node (lf 16040452263) (lf 14966972615) (lf 1071986469458690218) (lf 3441021)))) (node (node (node (node (lf 1376393) (lf 139648178307096) (lf 1376393) (lf 1376393)) (lf 3959840787) (lf 6107586579) (lf 16980484325)) (node (node (lf 119307817394325) (lf 125358553464916) (lf 119307817394325) (lf 119307817394325)) (lf 105015911211163) (lf 122610245066955) (lf 17114783975)) (node (lf 2617548835) (lf 106115557105825) (lf 9371954918371161194702) (lf 3482023)) (node (lf 58827831894059) (lf 58829979639883) (lf 135805726957799) (lf 3490135))) (node (node (node (lf 14161191059) (lf 102266661453876) (lf 14161191059) (lf 14161191059)) (lf 103916265447603) (lf 1531274456545656852) (lf 17114718443)) (node (node (lf 120407194820755) (lf 126458467762266) (lf 120407194820755) (lf 120407194820755)) (lf 68723570810909) (lf 53332555767837) (lf 8389615723)) (node (lf 55528357437477) (lf 15235326147) (lf 123709890896033) (lf 3326223)) (node (lf 1053944579064430763) (lf 6241755211) (lf 66527500754985) (lf 3424615))) (node (node (node (lf 99516339626131) (lf 1785946) (lf 99516339626131) (lf 99516339626131)) (lf 31339638497305) (lf 122610110881991) (lf 16040960209)) (node (node (lf 14832378013) (lf 128658296356966) (lf 14832378013) (lf 14832378013)) (lf 139100905971869) (lf 139103322218701) (lf 139104060407996)) (node (lf 1368103) (lf 11953940565911115702338) (lf 7181459491) (lf 3375413)) (node (lf 7449485359) (lf 8707854109071898132676) (lf 1117020816129425576) (lf 3539315))) (node (node (node (lf 86871620378770) (lf 136351925076026) (lf 86871620378770) (lf 86871620378770)) (lf 136901614182553) (lf 136904298930389) (lf 1007699)) (node (lf 14966841503) (lf 140200551866543) (lf 123710025195735) (lf 8523849793)) (node (lf 89464347826477860678582280) (lf 56630687883331) (lf 13134568226422339960868) (lf 3457353)) (node (lf 1369129474381430828) (lf 1712209) (lf 1941613) (lf 3408255)))) (node (node (node (node (lf 1679533) (lf 105564391079976) (lf 1679533) (lf 1679533)) (lf 12550824099) (lf 14295916691) (lf 16980484269)) (node (node (lf 7969822190145161576596) (lf 138552693194836) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 846779546229620890) (lf 999920078253867162) (lf 2039929)) (node (lf 11476967587) (lf 869299194305118368) (lf 9371950412022486253726) (lf 3178761)) (node (lf 96218878664867) (lf 129206509478091) (lf 131407143297191) (lf 3277149))) (node (node (node (lf 7748434236364146507923) (lf 119858847760436) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 99517816152213) (lf 121510330671253) (lf 16040911055)) (node (node (lf 981871590655615122) (lf 139652607492186) (lf 981871590655615122) (lf 981871590655615122)) (lf 139101174472891) (lf 123709890978005) (lf 8523833435)) (node (lf 125905424130211) (lf 14161633475) (lf 1013431976714698912) (lf 3490073)) (node (lf 11611234469) (lf 7315497029) (lf 7047258153) (lf 3391851))) (node (node (node (lf 117108525703317) (lf 1917034) (lf 117108525703317) (lf 117108525703317)) (lf 66524816023593) (lf 9076798002144061571270) (lf 16040730801)) (node (node (lf 8117414157133615939732) (lf 136355146301546) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 9298023808194401632412) (lf 9298167940976811344076) (lf 14093884496544365527102)) (node (lf 96218610196643) (lf 125908377247941) (lf 15369789603) (lf 3506485)) (node (lf 11879702699) (lf 7449862223) (lf 109411845445267746617638954) (lf 3449251))) (node (node (node (lf 1253401) (lf 117660629778496) (lf 1253401) (lf 1253401)) (lf 1531963) (lf 1117015867454570708) (lf 679987)) (node (lf 123705863954589) (lf 1144019871287689374) (lf 123710025162959) (lf 8389599329)) (node (lf 128105521160359) (lf 127008023044291) (lf 130307766132933) (lf 3211601)) (node (lf 11879702697) (lf 15101206735) (lf 68726792478765) (lf 1245208))))) (node (node (node (node (node (lf 1597587) (lf 119856968712216) (lf 1597587) (lf 1597587)) (lf 12953460905) (lf 6107603027) (lf 15906726093)) (node (node (lf 10330428896601853558792) (lf 128655746220096) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 94905178124557991190806554) (lf 51133398278171) (lf 1859795)) (node (lf 123708011454621) (lf 106115691421873) (lf 122610245099727) (lf 3187075)) (node (lf 8560118009301034123428) (lf 126458200178887) (lf 1062975421309026468) (lf 3473749))) (node (node (node (lf 1695919) (lf 125355600674856) (lf 1695919) (lf 1695919)) (lf 33538661834789) (lf 14698569875) (lf 69826438324327)) (node (node (lf 50031738707987) (lf 126458199326806) (lf 50031738707987) (lf 50031738707987)) (lf 33539064504365) (lf 53332555817045) (lf 136904835801273)) (node (lf 15235113123) (lf 5570601027) (lf 6510223393) (lf 3260685)) (node (lf 129205167038635) (lf 129206509461699) (lf 9076870068535266164902) (lf 3391845))) (node (node (node (lf 29139004497941) (lf 136351522422836) (lf 29139004497941) (lf 29139004497941)) (lf 828761849185206420) (lf 990910679573102740) (lf 131407411994799)) (node (node (lf 85837127663781805736280084) (lf 138553498501216) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 139100906021021) (lf 139103053766869) (lf 2072701)) (node (lf 125906229469349) (lf 6778560579) (lf 7181475939) (lf 3408169)) (node (lf 15906250925) (lf 15906480331) (lf 16712016103) (lf 3309935))) (node (node (node (lf 954862087250813074) (lf 116560715481146) (lf 954862087250813074) (lf 954862087250813074)) (lf 136902151184565) (lf 9076798001593970114710) (lf 130857723298000)) (node (node (lf 12819112095) (lf 139654889193596) (lf 12819112095) (lf 12819112095)) (lf 69823216705583) (lf 1826911) (lf 140204243271902)) (node (lf 126455112851618) (lf 125358554316997) (lf 15772442787) (lf 3522875)) (node (lf 12819226795) (lf 13893198023) (lf 130307900137643) (lf 3375485)))) (node (node (node (node (lf 2751668233) (lf 128653061865496) (lf 2751668233) (lf 2751668233)) (lf 3557187619) (lf 5839151171) (lf 130307900350637)) (node (node (lf 101715631349911) (lf 117661971955796) (lf 101715631349911) (lf 101715631349911)) (lf 103916399583387) (lf 104576584816600607743361050) (lf 17114800375)) (node (lf 1008911880453079196) (lf 106115691323553) (lf 140202699612319) (lf 3260675)) (node (lf 8560118009301034107016) (lf 1477237857751433224) (lf 13208364209916567371814) (lf 3408215))) (node (node (node (lf 3422773267) (lf 138549740404776) (lf 3422773267) (lf 3422773267)) (lf 11363446580124630417428) (lf 1531274456545771588) (lf 13503584176538449985582)) (node (node (lf 120407060603027) (lf 139652339056726) (lf 120407060603027) (lf 120407060603027)) (lf 68723570860061) (lf 68725718605901) (lf 1121531562716496056)) (node (lf 55528088969251) (lf 13356277955) (lf 123710025113761) (lf 3244303)) (node (lf 129205167022243) (lf 1053955576194228418) (lf 7047274597) (lf 3539301))) (node (node (node (lf 10182836931263069331474) (lf 1572928) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 35737953542185) (lf 1540282755446259734) (lf 140203773452463)) (node (node (lf 14832345243) (lf 136354743648356) (lf 14832345243) (lf 14832345243)) (lf 139101174472877) (lf 123709890928845) (lf 16980476124)) (node (lf 1026919682362613922) (lf 6778626117) (lf 6913024067) (lf 3195179)) (node (lf 8707709976289488486564) (lf 14832738501) (lf 15638241449) (lf 3424627))) (node (node (node (lf 47830433718291) (lf 125356808634426) (lf 47830433718291) (lf 47830433718291)) (lf 106115288604825) (lf 136904298930391) (lf 130857454665904)) (node (lf 14966579355) (lf 140200686117051) (lf 52232909938767) (lf 1148553160883421374)) (node (lf 22542605918217) (lf 5839118407) (lf 13134568226422340206660) (lf 3178821)) (node (lf 16040583343) (lf 16040714439) (lf 1071986469458493610) (lf 3506557)))) (node (node (node (node (lf 147339658756124) (lf 98967321215016) (lf 147339658756124) (lf 147339658756124)) (lf 12550840499) (lf 14430150867) (lf 15906676941)) (node (node (lf 119309428007061) (lf 126458065109076) (lf 119309428007061) (lf 119309428007061)) (lf 855787295844221098) (lf 122610245066907) (lf 17114783959)) (node (lf 2886000675) (lf 106115288670369) (lf 8265145767599913156766) (lf 3514795)) (node (lf 58827831861283) (lf 58829979607107) (lf 135805324288199) (lf 3539287))) (node (node (node (lf 10403111059) (lf 105565196386356) (lf 10403111059) (lf 10403111059)) (lf 101716973740197) (lf 119311307530437) (lf 16040943823)) (node (node (lf 120409073901723) (lf 128657491050586) (lf 120409073901723) (lf 120409073901723)) (lf 106115557187765) (lf 68725718556749) (lf 8389615707)) (node (lf 55528894308389) (lf 13624729795) (lf 123709622460577) (lf 3277077)) (node (lf 1053944579064422562) (lf 5436448837) (lf 7047274537) (lf 3457383))) (node (node (node (lf 117108525670547) (lf 1835104) (lf 117108525670547) (lf 117108525670547)) (lf 66524279119913) (lf 135804653084887) (lf 16040960177)) (node (node (lf 12684861589) (lf 136354877866086) (lf 12684861589) (lf 12684861589)) (lf 7084401006900703232156) (lf 139103322218653) (lf 139104060407996)) (node (lf 56627600613411) (lf 117111747289283) (lf 15504023779) (lf 3391797)) (node (lf 3154468903) (lf 1695823) (lf 1925227) (lf 3252619))) (node (node (node (lf 117657945956498) (lf 138550948364346) (lf 117657945956498) (lf 117657945956498)) (lf 864792845361676440) (lf 123709622493337) (lf 1007667)) (node (lf 8191210140627843104918) (lf 140200551866527) (lf 123710025195727) (lf 8523817057)) (node (lf 89464347826477860678565896) (lf 56630687948871) (lf 128108474425541) (lf 3490121)) (node (lf 106114751783085) (lf 6510223439) (lf 68726792478821) (lf 3441023)))) (node (node (node (node (lf 13691617436) (lf 116559507521576) (lf 13691617436) (lf 13691617436)) (lf 12550824083) (lf 14698602707) (lf 139104127590605)) (node (node (lf 7969822190145161576584) (lf 139652204838996) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 855786745484361882) (lf 999920078253801626) (lf 206716307046456)) (node (lf 15235063971) (lf 869299194305052832) (lf 1843297) (lf 3211529)) (node (lf 102816082665643) (lf 120410282221763) (lf 9076870068535266394310) (lf 3342685))) (node (node (node (lf 1220629) (lf 123157382692916) (lf 1220629) (lf 1220629)) (lf 103916265447573) (lf 990910679573217476) (lf 16040911023)) (node (node (lf 981886983952629915) (lf 125359358771296) (lf 981886983952629915) (lf 981886983952629915)) (lf 103916399665325) (lf 123709890977997) (lf 8523833403)) (node (lf 125905692565667) (lf 15235375299) (lf 1013431976446263456) (lf 3522841)) (node (lf 12684992683) (lf 7315628109) (lf 8121032745) (lf 3441003))) (node (node (node (lf 117110136316053) (lf 2031736) (lf 117110136316053) (lf 117110136316053)) (lf 66524816023577) (lf 8191327264458147414166) (lf 15906709713)) (node (node (lf 1302559) (lf 138554169589866) (lf 1302559) (lf 1302559)) (lf 9298010295745849426076) (lf 8265136760400524181660) (lf 140204310388959)) (node (lf 127004935774371) (lf 116561924366530) (lf 15772475619) (lf 3522869)) (node (lf 11879702695) (lf 14027448523) (lf 109412288176133265261412394) (lf 3473785))) (node (node (node (lf 31337759301653) (lf 119859653066816) (lf 31337759301653) (lf 31337759301653)) (lf 94905178124558541550665770) (lf 1008925627905638552) (lf 1666398938913718322)) (node (lf 106113677910169) (lf 1144019871287591070) (lf 140202833862871) (lf 8389599297)) (node (lf 101716705222821) (lf 127008023109831) (lf 128108474179749) (lf 3342673)) (node (lf 12953460911) (lf 15101206733) (lf 68726792429645) (lf 102264782405656))))))
set_option maxRecDepth 524288 in
private def p2439041 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11a44d7c4ff08c126b630a82c30da126ae1038322934f10644d349a98756128a4d3c4bd09391d7e38c875e934b11bc35449a384e21aaa4d0c513133f190c014499d859e007a38bc7170f11266e21989998f561f243c34997845e26563c489938f461d724c8c773131f1fac3c1498d924a1d6a4c5c46f13131a4c35449878c2a1b423f8c7f30fe12616103818693071424233437186e216323b0c7750f921f7a3a1c7d70e851c6e38d876093030e2c3bbc7170eed25fe30586d086ef0ddc22483dd0b1925f622486dd0f221f743fb497b84ce1aaa4bcc54d0cfd25de20684ef06ee11224bac4a5091525ce38d89718fb21a7a4b7c5c70d5125b616686d092d70834155822a92d31fcc3d84967879e007a4b2c3510ae5258e2a2857092c31a3c23d86ac92bf09244aec2cb0592007a4adc6c1080e19fa4a5c3c512951de620b846b08c11dbe3bc87e30edd25662c2858307a2186400f49578b0a160c1e8835e92ab0fbc4a24953835e17ca4a8c15f0b9616924a7c63d0051253631985f292931a4434649478a8e17dc2ec47bb8fe61eea4a2c1ef0051250634786e6926f0f1c0e0801e8bc7178c46186b5118e25043698937128e25042f188c30d76232435a88c70d8222c416382c5003e251424e849f0d060e6c4a186ee928b178c4618937128e1aec464828b0dd924de2f188c30d8222c449b80b112821ad44638945058a007c30d86ce926f178c46186b5118e1aec46486c1116225044a3893b05ea24dc37486cf058e0b14341801f078e12824a3c5e311861aec46489470d8222c4321893a928f25042f188c30d76232435a88c70d8222c44a3894307d6127c14586d2928f25042f188c30d6a231c36088b1128e2514163801f12921a0c24d894b878e1b3a4a4c5e311861aec37588c8928f178c46186b5118e0b144a2c9410bc6230c35a86d3118d250e17b82f5005125062f188c30d6a231c36088b1127f132c266801f058a1874368493d8c821b9a497c7a712531fac3ed490b8f921eda47bc8f70005178e49788c71216178c2f381a712520b1c00f83c50d9d24a648585e30bce24a4497c5e3121606b40d781a70d661adc46488b107560ea41d1890f001600a400f892f0172087c17b80db053124d614c80f5093924be2f1890b035a06bc35986b7119222c41d5893b0016179605c849c8bc7242c0d785e30d0e243c45886b7118e179449e49258e2a1eaa483c351085d1cb6497878c8bcb242c0d785e3121e17922f1c90b035a069c2f1872d11921acc35e88c7116202dc05c80b10052241c308801f0bd6132c1f8849a8e5b178c48581ad034e249446386b7116202dc05c80b112761cb4483801f093624b61e985ea924b24b449285e31216033c14a86111269178e2f184a311621adc4638605125a178c25188b10d6e24a636888c68bcb22c435e86351191178e496890b035a06bc0d3892911621adc46385e50bc624f630285ea8bc7178c36845e58bca1b4249bc2990d0a1ba2494c4a11276232435988c71252133400f492d921606b40d7828f125a232449b88c70d6e22c448784a31277143c49cc50d005124de49688c912160a2449589358c6a1ba4499c6810bd524c63898783086124be38d87809203000c09c8900925b242c14781af034e1acc35e88c711620b1c00f89298996247e250890f884e2436212800a9217242c48686870d120a74487891f11921acc35e88c711620b1c16284a1124f132c00f491f921e242c4868689053a0a7c34382f705ea1cb401485ef1256231c35b88b10a1a128a487c90b121a1a2414e829f121e232417b82f500520e741d48926921b242c48688c9125a1cb42f98929053a0a6c10e821f123e002a494c90d119224b439685f30bda242c4958929118e1adc45883a900520bd448e829e925b2434464890b05ee0a6c14f868b043a087c00589290be224ac46386b71162143c251492b858e1842494c3ab0742249e45886b7118e248e16382c5003d243648586b30d7a231c458890d0756243c14e891d843a244e10f800a921f1acc46382c7122524362f88611058e133414e868b0941242e48680cd121602dc05c8907122a1cb446486b31226231c308890e922b17b42f981cd078e007a485c90d019a22c448a86b71215243648680b9015a22c435b88c712371844368490d920e248c05b80b1121a002c10e8297123617b42f986110752231c01486b31239248e49180bd019e22c435b88c7124b181436a492391621adc46386bd1192241c05486111231243605b80b112120eac30885f3118e1acc486492183d604a248fc3ab074e22c401486bd123b0bd4464491b81da07bc014864907d6232448786b30d7a231c45880b10c21245645886b7118e243c06682c5003e0f1448a49198c6a17b248bc68f0dd5245645886b70d9e231a489c6b30d7a231c45882c512230e8c00f490f8be217bc2b28567001602e405988b10d7a2436464872d8c96192401447238e5a1c2e00b870b0e45242e30888c68e0b1c1400149098aca0eac2f849078aca159c0054905809a240e0018901802e1c143f1872091ff1c6c1b988fd8f621632308c6130c22007a47dc3a90a1a126a47cc217056e0a6247bc0210e121f9439648f58e5a0082479c7cb0fe61f62478c335066217aa477c4210846002a476c253109d23ae427825d103123a642782531065) (ReplayFast.packedGroup 6 0x2bec40f4afd882e11ac2204afb86a2256c2b789250fa12be632f8af788020f2c3674af585e200a2579c84d15e300a44a185130dd52bbe36786530d5609342fa863b0c6a2b9415085af06a215bc3d587c90eb608b402587fc8e7318ec32086430e7221443678a9315de194c57486a908d6214a573c13715ce2a7a577cae9115600a420b84450a2627cc576c6eb15d703c42334ae98d1e1a5c4554acb9596119a3a3c00700122b2239cc63b0c6a1ce457286430c8218943a38899112e00a436780df0bea186c4f380c1058e0334433820d0d862bac448840d15d12bae49d8ae3893a127c19e83ae8e8f18ec31a8ae50c821d1c57186ce95cb15142a388d495c72a4c30d8419088a2b844f387b7819a12823a3c6250c7618d432086cf15ca2a4c3218ae3088e1edc42d41738e8e05ca3dbcaed08ea279c16387b7116e21ac361820d06e616bc33f87130b191ede3db83730b5e2b3427488c315d621b23dbc7d10f921edc2d78a0295db17d446e88b90052279c36080df01820b1c43a820d15d319fc3e887cd0f921fac3e0878f0bb2176c4bb839303262bb2571c6250c761b3c30d86530bea0d0c4f382c715c62ba2576c1950e452bae360820d0cfd2ba611188d70d1e1aa421b8361000e002419a8ac895cf26341154ae59526186c2fa8403081a11141a189e715c2033425088b515c70dcc2d78ade95c30cc41d74adf8b1a28242b74a9381ae279a39cc6430c6a18ec46788cb119a2254347854d0d9e194c4f386a9058e0334235847510de229445f86c3041a0dcc39c87c308061034459893b09391f0e33f8a9308911ce627384e914b222ca398c7e30f8501ce01080730e621f1439c4add841a08aa56dc42f133215ca56cc68f0d5123f63f988fc95af18cc2cf47858fba1e1256ac6910d511ea63ee87a8953b15142d88a9c95a700e405d4ad18c762aba567c373159b11242c6897392161e4a3d8c58d12e61ec2565c383000e002419d8ac984421a324b7c69112dd1dd63ef800f0f921dd41c54ac786d21122562c69708b92b0e1d685f09583105c22e4abf8aae051c2e28584957b1e244c9c99304592aee1a1842e92531a5c373478392521e0a55cc005001210a255bc2a10da12ad62a385708e5f1cbc0104ab386e61132558c5c10b012abe34a86e6955b174c3554a81800e02e45404aab8d2e1182554c05f01412a9e2a6858c954b0b8c3744a8b86d22a2a551c05904912a862b4868c953f04dc4b14a9d826e15ca389c7130f991ed63ee87b4953704dc115898d12c92a662af85ea952f026423f4a95812e024401e4569800a001c2b44a938f1e1fac3e6472d880a0dcc1a884490e5a10ba507ca0f150d2a461308a8f8b7e1a7a546c405085d2a2e312858c951318943734a87880a10c2542c7db0d3d23ce33f88f30d3d2a0e26086d295030ebc25149838d2e260a53fc6270b1929f627f86e694f7189c2c74a79869e15ba53bc34706d60e2a53ac40f0e0929ce2e386aa8e131f9438447238e460082538c04704591d2602587488e431c8400b4a6f849a1a7a536c40514d7012c2184a698b720d442b74707933615ba382c7070e09299e1b9844894cb012c1164a6386a229862b78a5f933210ba52ec193032e123424580a3014e0e5c1c9890294b726342b842db86620f0c1b242d985b6006416c4a59883212724ddca57133a186c4dd4a578da61b4452ac4db13cd27a61ff89e8933b0b444ce4a53879a0f242c04a518c7e058c2d04a4d949a293e26a861f0d9d29364e086cf0da2135c4ce4a4b92960eb2524c6e70dd60bcc4aa4a1b86fe286a523c3d3003e135c3114a45879e0d7a521c59f1483169431f8164947f22fc23788a4947b0f3c1b24a3b8c7e19ba51cc6f3146622b251bc5bd11a528c6516861f0c4228c251ac5570b0928ce516861d0c3628c6493801f145f0b443694a2d8d9e1b44167892694570954007808a945316bc2de8828944f0394078831e924f1334493492992521a7a512c4fd0a71253e31f894e944704244d549d381aa0f4c4e94a2183fa19ba50fc201031d28763e48774943718f42cf4a19931e1f6a50bc1c9003d285613686aa930326042c64a13931e10d2508c63512811e463ee8790941f1cb4224478d8fe61e32506c26d141711cc3564a0992d21e92503c1470b9e160a502c61d05a61b424fcc2d505a627e2501c3730b1928062ac868c93ff051c2e785590c06160a4fec263137127ee13189aa93f3186c00f4735842e0adc121431984c6081c18c471180421c4439a49f785560a024fac7b10fe61dc24ebc41f13ad27ce197838293e30b0c36a49ef81720a7a4f6c617003d1d2e16686d28e331c643a549eb933625924f4c6170ce1279e30d89d2930326043dc49e58a8a16324f1c5450b211d1e3d3874693c30fbc33749df8c9a1b9a4d0c6e913421baa4eec1eb0051276e13386ac8eaf1fac3ab49d98b661a7a4ebc4f508c127563b987a78fd61e9a4e9c61d003d1cf63d1873c93a31a4c3bc49cf89fe1baa4e6c2170531272e32083fd0cd927261ae801e8e93101421947158e2a1d224e3c67f138b1d543f987ca93870d5c21f49c18c42007a4d8c697136126fe2e589a2937b18ec37449bb89b21b3a4dcc20706411fa63f587e8936f1a4c23784ff0a7e1184232842107c20e0a4dac26b0d5526ce17788f88e271c4c3d949b1882e)) (q (ReplayFast.packedGroup 6 0x19fa196c76d0659031e3a080c680431ccc01040178e56005a392c725002d1c3e393801680071c3c001470d8e1a000a4a9c56712a529763618a5c95f7151c57d4a9b8b7a2a6a56fc54515bd1eae2d787aa807700e401d4a81884e2a024dec6951379268e2e889a2953f16c454f4a518ac629424a6c55f129925462b18950928f1ad44a342fd8d260bf25afc2670e692c761318b1c95c30f0c5704b5d81b613945adc01d05c12d661d4849a92f314f429c810909011f363f587cd12f12d5e1388aac96ab274c1914b5382060c8a5a8c3f107c619ba3e4c66907ca19c23e0c7c90f81286e34c8a1a937f1a444df47598fba1d623dec7eb0f792d3e064831c969b1a543744b4b833e07c25a4c0ef05312d1e206888e968b0ffc29e49d38da2274c3694b438c0e182400f4b41838206ca59fc6950dd5273e34b89ce954f0dcc5534b3d808e0ad411640c3818608b2394c0170f421ca259dc4a911212ce629b8670966f19a41e6866e966b1a3c3554b3381d20c82598c107063d1c263848002965f00fc1164b2d857a1b42595c033019601a2594c12302420a5a593c6890ab215740d98296964b04ac0aa8186964706f414b4b21835e0a5a22fc68308bd2c7e34986ae963b051c39a4b15856e0c72588c41f0d192c2607180c902192c1e08080b701ed2bfe2e886aa95f310344484aa1853e0a5c066891493db18644f6403b80762a8257bc419098e1b4c52c8acb893607343bcc0cd1296007a17ec0f101ea1de217dc2fd00460bea531c1e90365298626d84d9003d26de26a84d7003d268600d801d05ad264e123824301ae01924adc3cd08011eae2a28a628f13174c4da42358d26264c11a89a08e73101c53042358d26264c58d87390f1208d432181e1125213fc584899115f219b43028ae50bea16ac419885d10aa279c16a86d314ae1294428840715f6082c4ad42398f9a19fa11ac69313262c6c014851305e6039c07886e7136e2bdc11a84210706119423982390f5626462e688588f571ce43d586930d5609dc4c8861510b11eae34386930ba61aac135884111de185409e858284731a4c39c82390ba61c4e355826b106508e634989930052144c58d80f1046a10841c1846508e61de407389b705e6250c428869316361e244c980290a261b9c50882390e2628a40b48ae50d16100c3438af71596194c36880db09be007447781b50f5604a2565ca290d5609dc4ad89918da219c4169820892b72b94366861b09be036412487ab82562b6a389c4a504731b3c36986530d5627e413b42358d26144c373862501e21de4508899312861e2458d8acb08c2119c239836913e60e0c19d868d04161eac3688239046a2c3435585ab0ba6216436784a515ca264457f88231056207c2c6871312b52bfe3fe885106a2260600789809323225c45a880d1052101c1a8800f085e26441c547ab8bea185432986ab04d621645728a290f5621443fe8351001e15bc4eac9d507151eae5148afe8f131a4c4c98509083e1bac3738a110c8600a407680f1093a128c23384cb16211ce658d86931326088c39c8509083e1bac37389430c8600a40788aca8e731a4c4c989a116362c1c3d586931326250c58a873908d611cc36986d1094a185446588b3119a21bc44a880b080e1534106804b0f1210c258dc693132618ec568896f0b8e1ba4289845513ba169a583c6931326181431a86d10dd2250c58347ab8d26264c3d5846b16322c523d5c69313261eac2fa86d116321ce23c4c78912b61e8c3e947ab8d26264c3d58b1995e22c0e32189c585ea1ba23d5c69313262c5439c89c508e611bc36986d10ba612941e986ab080209341388b010f55264e288893c8f572c1411180290a261bac0788acb080621443d583510b5e10bc438880d110a1e2402582a313251eae57283510ade1eac3e48787085e10d4203804b100d2c060fe86430cdd271658a846b0e721b4430a86050bea1b4c2528693138a18ec56885c70dd211542cf85a70ac607ac0b249c594522c0c58b86eb127a27140148a2905e62c02581c64316061ba258bc5130a2200a258ac7390da2185430285f50da61294349896f0d5216ac2e9865312521ba428485110a26295c58180289627101c56d4b0385e22c145818b0195ca2bfc58081370ae21eac3e4878716260a8c43f8b0b10f52c4e433886b1617101c4834b0390de220c151820d16051ce658386430c8218d434987391616142420f84cb0dd600a407680f10946119c588c337075d2c2e39c80db160e1904321863b1616007434980290a261bac07380f1136e1de426f4b0b8e72036c58386430c82088c16b8b0b0a2600a2587c13715b70d4456d4b0d8b9a1622585c6930c82190c3758af385e600a239cc693160e190432189c50d9e073430a861b0ca61aac354824d08e611bc39c8509083e1274066801e95df107c24e49c5841a2bca39cc69d0e7218d431d82a115de232c459880b119a012c2a6895b138a08b2577c63b05420d4457788b51182203420384a700962af42174af78caa2bda583c69312521ba427f85110a262bd458382f903c22c26334866f0c361002583c6930dd224a4288851315ea13fc28485ab0b8e17342e98af905420be40f0866d0bea1b343028a9315fa2c0c582c20d10992c0e42c8b0195ca2bfc580824f109d2c065738a9b112d2bfe57288231056) (ReplayFast.packedGroup 6 0x1a0c3734ca58a1e126a651c5050dd532860258c5e993f0bcc3754c9d856e0a5a1dcc3b707722a3264dc4f90dd532660d685ec992f10342454c9582120c82649c0f501de0a6a648c5031279323e23789da8a4b04dc292822e985f0d444b2822f0cf230ba646cabd0869322e2398c8984ea1ab2524c6850d1613fc5244c878cf210ca642c207031d320e13b8c8188f625ba63fc02705f131f617786ea98f716440388bca98f303b42514c7786a60d2c4814a899512164a63ac3e90941309e2348c26956b04e455a4c7380be0912638c01b0032188a637c44d12e725cc2c849f593ea0e32636c2d305aa007a4b3c6d10d9e0b4c16a8966942f1b44367858301b6285a5dac2c5058e298400f83d10d9d075e2038bb483330a640df829e822f075c08b819898d7273414e81e7168131a60a3858298cf0acc12781370f521d642b88c658cf608aa3e8c419186612f4538849d0fa21282631c0e9021530b61a884070c1f30b42b7460d828e183c3068243048e035c00f49018262240256bc55f15ad31862a5820f04712926524845c98bf0aac255822d132a10c262ec2650e69316e075807480830104108822c98b3110422180db13912dee3448b7a98af18cc2d04c55825625aa512c3fd1449314e23183ed13e531461a1843e989f08bc4c68c00989b0d745584c4b89e22292624c3ff0a81311e30a86ce988b081418f4c43880e1232620c2050cd930fe3f3876b091530f638b87409877042429d4c3984a2299261bc405103d30d619783609867106425e84409863135c3694c2f932a10ca612c4750d592e6e5cd84d7184930b649287269383187c4e04c2b869a0e22614c4d1184f105c2204c259736246c611c2cf136d308626886d297f70fd42a042a9841a0aa45fd41d58b1a19e4224417583aa076c0ba4c1f866230761e1836098370dcc1c44c1988da110260bc25514c93056348885a963f11cc58f4c13880a1122603cc07093530463018580981f161c606c7a10be1302e46e8547119d3026007838a980f03bc2504a71819600cc03140c3841a030a1fbc60b0da9030e15480c285d308341548a7085cf0ba417388f486df0fdc1b7838c980b18043cd4c038782100259dc4b3167530062a285b10ae52ffe235847910090a9e1d18400825b2b74153812d12052ff61ad843e97f701341184bf992161c9a5fbc54515350f6e1ed844897df1a442d44a2b8092022a3aec6d30da21884493473d9182189c46145258eba1cf438b875b143a2494025800f06a22fbc5158525071d2fd609081b0945b2fa43088a2c97e710144574bf1957a2a1a5f7c3510b7a10bc33c896486530ca411c4bed8a8e22a25f5c2730ff92fa62668a2e941709cc3498a0a97cf173435541a58ace06942f64be5841a0aa4026822c97c703a418f4bc38b0a160408d8bc297c31564307858697bf003c1c74bdd8aae17042c14af7826e15d2565c6d30d9e2b2c24e47b7898e1b4c36781cd08322bdc3db860b0c3e007c06680d7094211145edc3e915c11ede26386d30d9e073420c8af70f6e035c00f894b094200cc5b747b7839a1064263844507a20d8400f83310f6d2f6612b82a7841a0a9a5ebc22f085b19e42168572932f012c4cb8a6a97ab1024205870497a716f44b24bd180961fea20ac4150e1926262358988979f154c5e6c41304712f2e0ac815711ed2f261fa866c978f11b421f4bc58b0a16045e1c1cb02952f065298400854f0a9c099c13304552efe53086ce977b1b444a58bbc94bb297413f4bbd81b6137a5ddc66707ea0e225dcc165176f002408d8956976b012c2538430976717342c14bb184e61ac25d7c3ef07012eb62ab85c30d22167a5d5c5570b012ea60538902974f18143674b9f88f22e7a5d2cb9b09b61364308899d0da12e8e58282389743083411c4b9f84e61ab25cec6bf0d8a22f25cdc6cf0da60b443084b9984721fd25cbc94b06820f441e786ce972b206412b88328f9f0a8c3e74b938d7e1af44354b9197222e4c45884f111452e4e27584ed11412e4646488af09d222f25c7c1a10bdd2e36221832f08c52e2e46284a911712e260d78aa0970f0184165824484c3206413087fc970b21742fb8858821b03a40864b8393da007c1ae8586970307a40f6812896ff2d0c2f54b7d804e0fa45bdc5f30f4606c25bcc6b90d6a21ca5bbc6b70d6a22da53dc54d14f52dd646184a9116d2dce172884e96e323842fb88d296df03bc05d4b6d95ca17dc2b74b6b8a8e15ba5b4c0230a3514662b382190d19145628c80250a292d9e35c86b310f12d9620d85650d192d8e122824b043205325b0c81915cf096c3fe4951917e12a445947f390b21f5441947eb8886036421f47d3898a1f4a3f2c6b70d7221aa3f1c1bb0bd91f7600d80ba8faf161c3d0c11d0f411f5609b896a8fa7124426487a3003d1f4620c83ab074612441b0843e8f9f083412787cb826e08aa3e2c3ab06811e8e2f581c10be51e860de814a8f3704d44b147998b622b9a3b4c69112a1005e3b4801680431e84010470f8f8a1c3a001c7c500051c363eb870c8e9f1f943a7474d8fc61d32399c7dd0e6508e63f582388f2b1fac3cd47638fd61d8a395c7f30e551dae3f987988ecf1dac3b3473f8ed61cfa196c7a30659031e3d180c68edb1e8c3ca467f8faa19fa3a0c7d30cfd1cce3e7867e8e571f2c33f47278fa2))) (q (q (ReplayFast.packedGroup 6 0x2bd2701c2ef1c031ba437586411bff14140144dfd85760ae400f4dfb8da61b3c16389c09bf333f452b82c514c137de1b987c29beb18dc6f9c639005137c66f888270b6a232a6f8c5ad0b7620a26f7c8c5094e22e266cc29d052e03b466c4ded8a8a16b42b74deb8c0a17ba6f4c4c9098a007a68ec5471a39379e0e481509bcb033405e4de398da1b440e582489bc3143c0144ddf89ce13a457486ea9bbb0f441e984449243051c634858507a224826edc4ff139e24a417b8955158a119421180749bb307340e5824a9baf016c1328b628c2318442f64dd5883e128c4c1849b1ba7033c6b94dd19b9e118420b842300c9373e0188074969303d45a4417382e630024d7c46f135d373626784d3003d372e26284a09b93372447386b71179372635986bd1175371e2f885eb03d206c26e2c07701ed36fe2f58dbf0bdd370e34086e10bd5370631a8b7f0bde1ba46dfc5671b7b079c0d84cf999f21b3a6ddc8870df22372676cced11c536e637b86f1107e2e6c4244db78d1e1ab2668c27119a136d61f38337075936ce00483a7036536c61d1801f098602ac24e4d7381d635ca6d7c5c10b4136b6058829c9b57189c4224da9821214fa3a6c74d0e41369e0fc866c9b4b151c4794da385e62bd26d0c2050645367e27e8501005136762fa83f50ccd366e1ef8c029b3314bc0838d97968619b26cac46f08b9360e1a88d828feb08e43fa86dc9b270dcc3138ade8bc30eac1d180b10172007c2f0800a9b170d44202854514ce362c3c74d918752363e1d583809b1b0d44202854506e616bc6c5878f0f66299c36d858c9b171e9c4c7856f0d9210ba6c4c3730bee2b7a6c3c3511b0b0dcc6c1c5af15bd360620287aa9aff0f141d74d7d90de04dc40d47f38fe620626bdc24f103135e607882f89aef128c24d80cf017535d600c84e49ae700dc05d4d678dd6359c3734d718e0220da59dcb3b112612ac4584d6f85b6128c24d80cf079e1392042c04b04a202126b6c5111ad719243734d698c961ba26b3c0f112a935960f680289ac71c044274d618e02221262fc405120d149612a852496db101c62f4ab58bae2db22d3c5f91569168e065801e89c3169c2d144dd89ba006c27045258b7a149262fc20d18bd357e2d98ace994308346504b8d88362e32119c24f046504ce1278132989b185c626479b8b621e6a5e7c6c1179d2df61f88b7c94ff153453f4c058b62301267bc63f19ed342e2b38d0a984b1a3c6124cd78c8a335a614c469185134a6347886297eb07945fa4d1587ce34a22bcc5791a29337608e8cdc98b700dc62d4d5d857a1b4a6adc697082e1a326acc98f1519355e570849a88a7114c3544d55801e096c0bb4d53942a11fa19ec33d0759354600380ba9a9f17344bd4d4d80be352e13482469a931a543464d47824605926a2c11b02c9350e3478b9e955b09d45564d41823a053269fc03f049534f60d785ec9307107c4c14d3b8c6a34e617786e89a6f0014091811b132534d600483809a67087414b4d31973e276c0314d2f941601d2696c11b029934ae0c7818d02360542694c3370705349e20684f114cd12de25b834d085d0f762e186aa87b70f741ed45e5884e1792692c1410491348e03282489a430eac24d433b86760e0a68fc0b9053934762fb857080d7025c0354d1b880a2b3a1b2c33506c9346605c84a09a2f0cd41b04d15866a33922d3c6810b4d344e04f80a1006201ea688c05f0881343e152884c9a1b081c3344a5b8b7a04dc52d87ce999f1a546674c1d91e23072685c1af0be12486123824301ae2482684c2170486341e15f82c1003d341610c855d048e090c2c1858501ae0f44490c1cd003d17862b385e10396248455046ef8dde31ee34085ec889f1a1414c829f01b606fc00f41d592d21e340ea8449089e18b433c840f082231ea0eac9690f1a0752681c41708d610fa20ac3d301b6007a209c4130829340667e84d7136e279c67fc2c50da133f636986cf058e279a67dc40711e533e630882d50da531963d4875918ca15ca67bc5c919eb05842d04a798bfe29e2679c513193d33c632782f10dd1323e3498c8e99df081c3384c27897a309a676cceb11161be44734ceb8de21bfc4464b7b8436157c34282190016085c5bd83370b3e16a42e4816498eb106463a8a58806b00d40334ce986a21c1a673c0db019e0a6a672c3d106c1338e1e183ac99c3033405d4cdf89a21b3a66ec1bd0361336e068831e99b3033c05e4cd78abe1a542d44901848a0924135814c86970d4c1a5890099ab258c3cd8cd4826b04d466ac12f1205286650c843299a710144cdc04b133533462e986b09933157c3238c98999f19143744c2f8caa14f24cdc5bd06a2266c6174ccd86e6332e20684e908910ad62d8837306a23022119c2a3041a1e62023c2b5008e08ca617c137185e19ec4b24cc989821b3a042c0fb0109331e2a38964998b126c661c3f10bd5330602582b0997f046408a822a997b0d144814c8786a2321c5344cbb8a061b9a65cc6b50f990ac620384ab086104ce1588132996f17242d04cb5835a17ca659c1ef05fd32c60d682f5053d32be3ec878d0fbe28741b98a670712139c1fa8538957b1ab435485d304ed29b60258abd14d914960258524985f04dc2de8c2e995b173c2c44cab883211122bac3bf0ae932a61238305049132862038ca0994f) (ReplayFast.packedGroup 6 0x3b9e01381ef03c23b5a772c54710e53b8e36e88870c4e2212770cebb1cb21cf46194edf8e7a396276ecab51db710640138d569db30cbc1c04e818de23a0276bcecd0cd93b5655a8e5901da3b2c769c50d0dca13e4768cecd1c6600a2766c3c908013b2e55a8ec58832307c24d4ab58d9e2ad275fc6271a352ad62cd8ecb1d7e2ad476682db1d4a16ac2e38363084a00a424d850709ee139c43088630de63b144494ab59d9a0b6c7528ab51d9f3a3c0144ab585b61794486849a925f24bc55a4ecd85b63a9476448ed91da217a765c59b1d7e0b6c752830105b63b26014850d121e126a763c3731abd3b1637988c1117e362c4514ec399c21b52760cec10d7e1aec4394ec190f21b0c470473d80661cf25bccb7910ee1b0c46f4ebf83c207bc757866c9d7b234c44f88db1b1622ba3eec36306ce001c3ee4eaf87920d9a751c1e103de2574746c3c90cd9166e2cd8e8d1d6a00a47518ebd0aba15fc7574ebd8b363a3475a802903c207bc0048eb18cda0f241b04ea38b363a3475a802903ce07bc20c8ea30aba0d742f68eb115c2126c01481ef03c23adc75dc52b0cd93ae622a83809d6f10043364eb581ea03b452c4eb1883200147584eb388ea146a758c4410e7a3962751cea30ace3aa2751c0231d1a00240028e590176006c1b04e8d8b3600247518e8d0aba15fc7578029016e03d424f8ae107460d7a757c21d03d63ab60d481289d0b0bdc01446b58d6a3a12751c59b1d453aae5b386bf10ed3aa60f781e70bd93a1674288e69d4f07840f7866c9d4700241b1835f0aba15fc00d83c31d463a9607a80ed093d3a8e002802913ba02ec0f384a10d1604a239ec0cb0175166e012859b004e1cf41804ea1803206d2739c6f3117d31d641f86f310951cf639e84190b36009c01280050a1a23ec24d8c7507360fac05d8019036a39ca4fbc20d13ed39ce00483610afe15742e785c11cee1a14373473d801239cc39e4e9f8a9a163a74ec8990a9a225a74cc41f15891cf62cd8027004a1cf41804ced90d21014433473d8b36009400480050e7a02ec00d835e8e7b143424f459b804e08742cd8c75052a1cf42ae857f0b9e170473b473d8b3631d414586d50832002417183430b5633b42e383610786342c737849b09ce141c27b8e990256218c74288610e7a3a6e57287a90f6a15cc7494e998832126c28385c709ee139c68585d318ea0a2c36a82e30b563a5c5af88610d6a218c74c873d8fee1b74379873c9d331ea43da8e951d253a5e013802505fd3a565728e749d27233445288cb1d230dcc53f4e758ae62ad44228137105533b62cd8c7505161b5473a8ced1d1f13dc7454e858d661aec46f4e83861619b273ec26518e533b62cd8c751cea02c420c849b07360fac1ef8e7d003d33ae6758cec9cfb009c0128c4105fd39e64668627119539d60048e6f07360d822cdc0090b3617341b1459b804e00940048e8d0aba17041af83c31a16166c73a84e70a0e13dc73c8a3305fd39e610e869b0d1a100c7428e7d1d06238c456846511bd39d6746800906be0f0c2e085cf0afe157410e80271cf2127a2cdc50d0c8239d42cd4e8d80120d8a745ce851d0f3a0c7434e89804e39da737c50d1cdd3a1e47186f7118d3a1646488e50dfa239a741c6f10de62312740c8dd156a233a73fc2090cd939f646086f711ad39ee2b189489cf30a5473bc16902512b9657288cd0a9a232a35ac6b30d6a238273ac009083e126c739c39b06bd39c645584ed118916662cc81288b3715fc2ae821d00120d7c1e183c9093e0fcc14a83850b3604a24efc69513bd39be24d8e6d88320d8a735c3c906bd39a605880d70539399e00f83a316fd36b610b85ed0c0e2d0c6838dac81d707ac17f403781d600dc03d4e6591b212ac45a4e6386e610141c487770e81398600d801d05bd397e10f829e9a4310946904c31828e098c1254a4d9862293272ec25913b1396e0ac862b0b1d396620c8c7515c2128272bc66d0cce07740dd85cf041139563408b7f16863072675cceb11121bd44724e53951a10bc20388a09ca308543954e4f8d12091a726c13d12ad392e0a1824a9753028c5d44e49931e10ba723c4ff15a1391636786d305a22702721c6430dd1390600981849c7f110c3f580629c7b07ec0c24cb78c7632da71dc04b10ca2db44454e3986fa002a71bc37d0b5138d64ce86d69c6707843364a2b87e203d44a240f981f228aa718c66f0cce071c1044e2f8756371a716c37f005138ae43e8703114538a637f88d89c4f007c1ae843e9c4b158c2b0800a9c470f841c04e2188ee37342204e1f8282091a70ec015013d36c627d8db09c37086c10c800a9abf10143e14c2b87a630ac18f831b01aa09cc00f81c105360a5c58480e3043e130405e4c2b87a6071c00f80cf19ce0a640ee821d0c0a06ca093c5ef0bd6049c0d843b9877230aa232c6270a9a357a22fc45f08c938661e8801e9223244424e4e1788322964488c49b0162244270ac69308d62b02709c7fd04bf097c4274c638a82318c29c486b8d861b0443549f994ae27e4708c6d10d9e240e26c8c6c850f099c6124283850e0a0c1098215055e0ab44814e0f8276090a706c6d313f21b3a4e3c7cf0a8a271a5d7c5a1175e1692702c6831c0a190c3208e0b8052328e1798ca29c1306ac0144e078c0a337a702c683194e1ba457ac0f50a06)) (q (ReplayFast.packedGroup 6 0x85c68c4d5b81e200a260ec9270dc30b143ae4495807212542bb86e11d5230742e68d5a983b002460e80529e0b03d40144d5b80723b2425e8d5a9df710e45224d5b9ab600e477d8a449ab71b8424a85770072356c780c4910dca17aa6adc6e10072014c6ad8ed7897a2912769c0e70a7d356e01c86e100a63b246f486e1092a15dc31a85eb0bda0ea40dd8ed680a71094029425d84ba29ba029c0070756014a370c4950b9a3b4c37080391ab63c02781c4f70a523a9c0144f0181ea0fdc180851b03de0784294866c9ab73b4c24a8d5b0dc213d47698e8a9dff130c00f4ed38dc203d47694efb898e3a2a6adca3105f531fe44e840511591b8601c86e1000e109463f4c8d913621d446e88ab11ae211c2028a8d0a9a083461e4811913621d44168811108e012c12a820d1919280606c80db04910fde01283f68dc31b8401c8ec9098e125425e85cd1d151b8601c84950aee3b2420c859b098e10e421e84c9097a15fc1a185ab0b9e17042e68d5b1d321b841fa8ecd07ca009c37382f90d0a32a442f8b950d3e1f7c50e885314021bf460d88d89403306c46046e19bd2106477d82f114021b8277dc4190b363a9c17c4d5b88320e1468a8d5b15a6128a764ca4500710c36186853e94df1e0c54644958072125476480f5092203ac5378b5911e13b5615582a5106d3b4601e800a892b00e414984bd1da23b5407a8efb09293bf64ae82449df73b5428380f500720a4c01481ef097a3b347688de918820bea77bc4c71dc712f47454ee19db6231c37d888a9db71bd437988809dab0a4c76884191daa166c1804ed580720a4c20c802715c229bc00380529da300e414984bd1d9203d4372850d1da13b2e04d82768b53150c2d48ae49d930a4c20c803914de001c63fc33100a529be01c83cf06c128063208c408dc3166c014405380a6128a2cdc02501da2b8425144958a360fde013830086cb1b446368ac8852700e4148c3cf06cd014e06780ed017500e601c836518fe15dc2bf8ea907ee125475a829100a6385c52c81a7051617b432d81ce8523106414986e50dc617b4148868c8527106470b8a59034e0a4c2f686e114010fde1fb82c5058e0a2400f83c30be112562cd80f5007231fc2bb8ea900a631fc2bb83650072166c37286e314de17b424a82911401166e1b280391de6166a68ccd07049131fe1b28ecb0072307c5158a6e96b30fc40144a6f8bd617bc34382950941166e24d849f0d0e0a542f8436586ca2d6475a80390aee3aa41808b591d6a00e41b285771d52166c5378b7d0dca13e42f68ecd036206ec3364a6f9d52296453780bb003236f42f6863506012d6601c83650aee3aa42cd8b59183b03d45be802896b300e41b285770b3634844864a6f884e2d64014490d9de624341af436594de166c01c83651d6a0c042cd803906ca3ad4537841911f600a2537c03903de3074075436585b63a940758029121e126c5be83f106ca00746df490d803a371a075c1ef171e36fa01cc6cf0071014e2e68ece807303ac2e6859b01d615fc01c8a6f1daa014c76785e5121a2a8e2f28edd093529be01381e703c2243c57087750942002c14580b106b23b823bac4271a31014e17a893b05ea3b542f28edd1d9100e636780eb0b9a03ac537835d08320d6c01c8c7f1daa15fc2cd83430b56173c2e0830103de07840058edb15463a2c27a8ebb0882014c42f8eed0ee92a8e4ae821b15453b6e76a8edb0601260646e88d7105a22ac408854d0c4e0dcc4c0477591ca20c442588db115e20541b987751cb938ce41588d5115238cc4074a6f81d617345374ab588ce11742398c5a94df00e476a8301004e2b842cd890f03c207bc63f80eb0afe0d0c53786850936128439e8ca91dc529be01c8ed5060207840f780eb0b360d0c55a8a6f1dc7139c5bc85ab0b823a2c27a866d07ea3bc47718ea38de23bec46f4a6f8b3603ac55a85c109ce00e476a8301004e2b842cd890f03de31fc075857f068616ac7518ef71d063b3429584f510be29bc46f88e71df7227445688d91df310142324a6f8de2227c46d88af080a32bc5374ef784961cf42504ab5921e15dc55a4ee3913621d446e88d711563b8c4234ef190f2238444f884b11b622bc771c20d0a9a398a01ccc7f01d6166c778841906ba396401c86e10dc6126c57083df1dba02bc77140399daa1cf463f80eb0afe15dc2cd8ab50d1a143437284f900723b34110895d1d06092a778c2f10aee243c77886e31deb126c779c3c306620d7a778ced512722ad263fcc7f05f53b860e7801e9c670dcc6044c7f98fe1b9476a850d09f23b3471982f89dab00945708ea498ff166c487849d093603b463f8ae0956b1a3424e849b00723b72075c59b156a106475a8ed51cb202e40588edd093603ac17582ef1d363b84774c51b00160fc41f183571dc7310400f4ee189ee00a274dc507005103ae55a84191daa166c72c80b91dba126c273828b0daa02c414a8eb505c60d0c77082ff196603ac01381e100160cbc1ab8335003e073c7748ceb17de04ac35a85ab10c6218474d86f50fee3b8a774c4f51dad3b8617a8ec89dbb0cc40054d7d9afa20d26d5cdab10853b5655a8eb51daa0c040f78edd1dd207847704eef919e237447188ab11ae364e2fb8d929ddb1bc44304eeb91a6239c4578b7111b62b7e1b98ade9dd33b5455a8eb50602) (ReplayFast.packedGroup 6 0xa7c2ca84970d193b760148ead1702077c3364ed7816e13ec24f4d238b9a348a756cead0051348e05a80390b4627c43ba857f06be006c62e8d230eea31746754d2386be0f2449c8f0698bb085c15b8c5d1a4539de31a8e66927313e429c45a3842e0f0c16d8d070afe0a5c4e68d190172168c0d18edc816b02d42e38939016a39dc20c8c9b1dae3b2460f801b003a0f3c796846b0d42126c2508c0716de146c002803b004e18dc79c4f3b8de6215a5b4c02716d13ce60d885ee9e5b106478d8440927302d473b84751866326c49c8419183e3c6a76bc0391dae02d2784c8cb105222143e788429daf1a3c7844e7786c6326e2e680b4921b0924121826d00c90a2e3478c9a816b02d414584c714890a2e14585c1016a243476b8e8a97f70e0c22f490d816a0f3c145857f0aee00e44868a450832132421e8de91e0e173c77a86430c6a19045fd8f2d037e24ec37584a30d0a00a473b8ec49d0f228c46088c3104a3cec41f4bfb840a0c7c18d8bfb1d0e03fc13d4ef598821bb41f18ecc9d0f190c613c64100512fee4af82650d0a043437549819daa3ce441a490d9dae02d636780b488af115c34640b59dea0a2c1a185ab121a02d42e085cf17f626046138e8a9303218c74388631e8626046754f439dda218a5fdcef51de62fec7458f41883e13d424d4bfb9dea218c743890d0516170477a886310be0d7c1e48ceb1d46139c4bc498191ba235c455837314fe1ee43bb8981071211dc0848bfa9e77153412b87b186e61ec2798c66506413c7e23b8d109dbf127c76f80ba9e3b226c45586270a9a346a76fc42709352a3e3ed8a8e9ce30fb41c14c279dbe309a05ac90d1dea0a2c2bf8577004a2b842e085cf1ce20094570802306be00740da81691e3a002c05a8f1f093d3c76094868b180d39c620c8c069be739c44724bf397e6227a486cef5051615fc2bb8039121a10641ae8cc51e763d046f985ed1e423cc452c8f1d1d153d0677a8cea9e770a2c486835d1dea3cec7454f1d9e3a31040df82051e7f14bc18f4f1d83623c740ff8ebb08813cc67988b83034200a279ece570bd93cee27d8a591e32038c32c853c921b0a2c77a85771de60d7c48685eb0be20f2431b8e091d163cde27d849f01c614f2799c05d1c4133161d48cc483ef07dc0e74cc38752330a787c1c505bd3bd63678ef483b31274250850d15c1066e142828103b2066a77acef5194b143c01280390dd61a0c652849d07862b8431a8f189deb00e477a84191e6613e479b849a815f00a40578f0f003d3ce615988649e6f13e47968f358c6a1bb2799cef508323ccc47d8ecd051615dc31a8f210bda19b472b820503fe06c25a7c0cd169d3cce77a8e5908320a2c2bb80391e0e3cb424d850d1d9a2b4c36f866d03fe24ea569c68d0dd22b4c32d80cd01920c7a795ca6710b5306e60d885a9deb00e479584f91e663cac27c8ef49e5700e479586831e66143424a4f338d061baa66dc0d719b53cc6057800a9e5f0c6c18f826f16113cb657082930a1a1bb2795cef306be126c1e4850d0052190c33681ff1e0d3ca613182469e4f17ac0f485f09e4b09643fe4f0f8c9606842f64ec5816a002a5a6c143048528f63278b4c91ff3b1472c88ff08810a4e1f58ae085170a2c1498a3d174d0a4e73682931e1e24e47454f0f9e1e307c6034f1f89f63a2a787cf1f05260a2c7928f0f040e0f0c1b18f0b1e3611046fa8ebb1d153c9654c828a9e4700c40054f218ace38242f64f19815602d478c801e9e3f0a4c6754f1d803e015e02b800a9e37126c47f84a09533307c2ea863315313c660d2800a9e2f1cf41244ee7915a299c46c4e81960a20ca145ce6d051523fe077873c85173b9c1498f0b1e2e13d427b84fb068616ac1b083c91e321724572828b19d6081c336862510c21bc474088d7115623fc3d2428b9dd600a4312828a9e3313ec2ea8ceb1d9e307631f8c1c9e2f0a4c74548ed91da20ca6c4c8cf11ba22ac6c488d69e23216442e8b8516d53c2e60f8361079e126a149c03905261a0c784c6eb1dd3390c49d4ee78d9e28f62638a3c9ae3190c60ec1ff0cd924e625e8a3c892b390c0144293807226f460f83610baa0f241e78e6f194a00a4321828b83fa19b20a7cd71107d00e660e85cd092a3074784842500720a4c6f4843d097a3c5c2cd832f066200242e989391dce0bfc15c828b1e06053c74dc26704890a2e01c82931bd2125460e8f09084a3c5c2cd8331065e24e425e8ee705fe3a6c2648009000e3ba4145493985ea3c2c49c894107ca00a2786c4f707e53c2660e8039079e3b2274dce9b1c293c0e10b8f0c9d9317341b04c1d892a00e47848c1d1e1215fc24a8ec9084a3c5c2cd832f066200e41e78f190986007c781828b884a128c14a828b039e19947884f199e1200e41e784951d920cc419784251e2e166c1ad8e8b084a0bd4785802907c60ff425180cf09c93c5e19a8331084a17c475488f1052a2d6625180f516b13c5667f892692730bd449c4f0980720a4c2638495097a3c247454f13834e17c2788c1cf1d4e196c1f980289e170bd417b80290a1a19041f94ec980723b2425e84c71e163a2a787c5cf06c1166e07a859a97db2fb44524f0d843a053a785c0391d9212f426384951e130bbc783cf07118e238c381888a9e0f3c1c444870111893c1e37e86ff11013a662848e989a33)))) (q (q (q (ReplayFast.packedGroup 6 0x257458a8249048602ac1328064962b338478b435980c60cc4212800706b22c542508c071d852c8e2d5835b0b82218c590cea311ba3c7446b4b1586b2018c1988425000e00e42508c0716de33844c980c91d1633ac551c4f7063e07fc01443598d9e0d6254cca9911ca222437d88c495332a6437c86f711012a664648703111927c66dd86f910f621f477c88848e3f20e409b881e86b3018c19883350226109425080b1180e00e44c98e8b19d63b3c0ff8359183a0f242978dfd063d0d661ac89931d1613d47678ceb03fe139c1a185ab0e3e3abc33686251dd63a8c777471f86b2264c7678ceb03fe00e41ab85d5003e37f438f818306350d664c9857f06b21c7c00f49938a1a13e40148f071d9a35c238fcceb1d9e37f40fb46ef8fb21e3477345a39a0e0a5a24bcf03052d07de0cf81f688cb22744478d93112d115e2028a6686c707741b143c387c60fc43364363833e07a4746801e822710946038cc51e4e00a2031c4970226018c24d83c31d91018e05a8113092e11945ed8c0700c60b8628681630051018e05a84970226115c367846517b61dd4005821d094202c460380390b9a174c7648363003a0f240a986ef052e0b842d180628ddf06a401485a389ee126643084959e76218a232c039016a1c7c08985cd183e1b5216dc5770d19058e3478b0280c73b743408b9f00c6110457e8eb28227044c24b80b50072126416d849d1222168c14782b902c633aa16dc039016a044c24c871f08ca1b541e182db176a37f467584f91e0d119601c80b5092e044c24c85770d9e119424a8ceb078637f224cc6ef0932179400544998dde1b54377849912260a6238fcd0b0932103a377c21d16411256250828f0be1119624b8577198a02d431a84f90bda3b340d38e6705763cf2207c21d0929058e31a86ee82271b3c05a849715462f6c25080b1180e139c0b18a991326087408989f108ae00e41a185ab1d1633ac27b84f5005206a40ff82970572007c1e4866d0c4a17540b68eeb1dde1bc446c88ad1092237c2328aa706e6104420787b912161c243bb87df0e3e0e2c72e8010954727c424b8f0a9533264c4f88497016a00e40ec80b71532307c73780290c8606a40ae81fd03e12a664f881630ba927c60b185770afe264c2e78aa3016a125c10e868d13e22f6c603869b043a3d042838a98954702d424b821d194a27c428684f915333b3476e49f1843a126c4f88ae103463a224f8c49b093a0f0c058801e9327125c05a8aa317b61b563ba800a82c7058c2e085c91531168e24b80b512220b1436a4599843e1a320b1c497016a115c2e085c906c6307c1b08e590eea00740a9800b043a158c0b186d50d1a0a3c2cc4163892e170405a8f0b183e301c22b85c90eea00e44de800b06c200740a9821d1d1e158c75681630051125e20c83630b9a39b4213800b016a15fc24b84191cd63bcc20f847d0d9e3b5c345868700723d1c7a4897919d5125e2bf84270d9e168c24b800a8d4732bc34f4497816a10647798ed706be0f2400e801b083e1a2c34384570072125c1708f4912f1125e3458299092e14e22d1c42700161b3c745841906be0f242bf868b0d061a1c05a8039194a1bac2868edc8b2b3cac4294495835e0a7a22bc0b50072085c2d18457079e10f46f48d071646346222bc5a3083202d410b84570b2a125421d86a70d420d84123868d003a047c2e9814c892b115c2e385a30832110402c8d11016a115c2ca8c1f06c23c2c6e586a3092a002a351c6930a0e0e0c62d8462892b115c05a85a313e210642ca89931a2200e42208f0b183e1254030810d06c20074603851b004e0fc443186a3023e2d7c77046a38ba6085c34686a31d622c5410444958832301c286868f0929264e2d1845708ea30cc030803908323c7c05a8595183e0d847858c07003a0f2427b89930ba605345af8c629327085c01481a9052e0adc6314595842e15dc2bf835d0d1a1a8c6844457816a27c42d18419132610ec62e8c1f06c23c2c3ba801d0792348c79c800b0832301c10b856308ae1a346a484830b2a146c0138e7d1cfe04ec6a54e7d842e0adc73e4f39842e175479c8f4b8276002a79cc5d51e523c1a691c5a30832264c05a843b18ba3c2c1b083c9183e301c4f88d2309f213dc0148c1d19d5348e01c85a3016a264c21d8c5d042e307c3ba89f10baa3d1c005813b1e5233aa62ec57f148b0d7468c49938b4610642208993016a27c452280590016085c2b18d491d1529162d184190882016400580b50b46106401c89f11a22110403080591326348c62e83c3002617546038a451cde3a2a62ec2171a0e317400f4d23842e15dc2bf835d1706341c62ec2970346002a4c9c5a30832110402c80611a2202d44f880391326317460f83611e16301c1e4800b09ee3ce401481ff18c5317620c8441132601646888c1f0baa004c7858c0709ee002c522c217027600a40d4815d03fa0a5c11f81849327018420c821706ba341c00f8297139a067c0d180b7154613e476745a3948a02d410b80390b46348c1b1857708ae264c2e6847c88af107c22b849a9327348c1b1857f016a00e42d18775042e3174353847b1325317601c80b50b461dd41b1835f003615fc62e89f11e8e33aa7a4c4f71db93d1e27c86eb1e8b1a0c24d4d239a460d8a7a1c8d10dfa22fa79cc2170ac600a40b181a903e2) (ReplayFast.packedGroup 6 0xede388877f076d3386155820d04fd0ede1c5838d076e0fea05ac57d016904b62fd812c99a7244424f868b0bce0a72662c2b903820a5a661c9cd1d151dd61d78774995f190c0ff81f09937143449e4c8d8c8219b2622c9270d9d2dce10f8d1e969737a4222439f884a127424d80b1073e007a591c0b90bca066414c84a31bd2273406d83c509c9018e3d0806302952c562028ab2939b12fc77f496788e236a2484cd1508cd20461d486370bd51a8617586a0874b0e9401446e1803a35d22bfc9cd053a079c0d943798bfa1c8a0ecc1d910c50a46378884883b33bb442f41a3883e128c05c81a3033e002c1bc80ba80c7072414d4039816a171c05a81d900722cfc03140bb884a00a405b84a280c7018c14884c7079e02ec1b3429185223b8c0314291852202ee2e080b5816a02ec148c29100c511f632186ec84bb1a4c23340bb80c60f3c05a84650175059e0df86d0817715fc0b38c9b0072018c25281d9016a097426684c1066210942518d73000e02ec071832f1baa28c423e8007068616ac2e78cc30da20054376896705421894034809b1022213c3818e868aff018c12e857789823172299cb7310c5130e2618533188a007a12ec16719360cc40ec832f0aee375421284a3000e018c06780bb01c602d41e7857f094a00e41a185ab0b9e330c3758b790dda1a14312865b04ba0c8458a824d191a1a7c3ef890b10a629bc44c8aa7112d097642f884f0dfe2274417825d115915de0b38c9b066210940ec84a3000e018c06780bb01c602d41e7801f065e00242bf857700721b8447889090cb606fc18f8cea8dc3128c06780bb004600941e7801f036e19443708ceb040a073c4ae8b228dc30f3c06784e5003e35cc22f8531188233aa16dc6931b2909ee29a831e82cf02d40ec8063079e00e42e685cf04f60d7c3758009089e32bc0b380cf016e00a400f864303f22d2a13dc0b503b2018c1e78ef306be001c212832f0946033c00f82db0dc209ea16dc57f1a32085c6848065012e0b6c046845f0d3509ee05a8063079e3bcc0ec835f084a128c06784e5003e173c01c827b19d52e3637a8886925f0ff4786427b840a37f418f831b021209ea05ac1d9007202d448b80b503b2018c1e785cd1d92001c60f84bd098e37a426484190072128c4978b8d017600940118ecd0ca231041b14b8d971a0d8a631cd19042e06f42d14b8d840a37f418f831b04e62c22497c0b50b9a307c20c81d90946018c1e78d171d9212f42638de9007223c44848f270c6e196c0df802901c60c7c1b141f78a8a280a05acc6300c610e41e780b5186a3a6426384bd1bd2132420c81d9007207dc003833109462e3405d80e319863c1c57285d504060d0c2d58ef506421894126892f11c622b43d888d8925f362437e869f117e24bc4614cc38c6a23c25c6c03903b2018c1e780b503ee0cc46f485d50832128c25e84c7171a3c1a657c6410dd907de03183cf06c202d603184c706b612f401c8c63016a15fc6f484c903b20f3c375844f016e07dc7834ca58a9a16420fbcef503ee309a5c6c2031bfa3cba489c2051bfa073a0ecc063079e244c0ec84658b9a0d9a0ecc91300c60f3c21c843d098e12f42e381d90d26142428583631d92001c6978b8c83b3244c01c846500c612f42638de909220f3c01c836303b22da41028d1707863b3428d8c4101d2194418f81bf0be1264e6fe829a83b3018c249803906b637a40ec80b49227018c48984c1132631765198a989327018c48984c1124e14342878ecd0052190c6d349139326018c1e78ca512260d9a591c69b1591244e4898c5d09f213d42738b229327264c7454ca580c6131c63189938a1e264a631cef700c5317648983350012018c24880391212330c7938b6f0052143c0748c5d1b8e06fc0dd831f1531317628781a7124e3a2a489c063007202d41e7835f092637a40ecc1d9122606620ecc21d03460a7a031c063084a0cc40ec849a95a72b4c4244c1d88ea14ea3eecae50fb92dbe27b8af789f600a2569c89d105e2344463852510251f763d487b50ade3a4a1acc35916d621121accb6b15ee20aa1abc29703ba0c6a170c82b1152211444c8cd3101d07de6fe81f7003d076636782e106ae0d640318331066a044c01c81d88d4307fc18f41d988ca0d8c19a842503b111963478ee883b3126434781d90a1e2b4a170c6cf06ae0d640318331084a301c170849886c73b84431428d851a3c0c0e743578d9e018c1ac83570662109427d85cd06c61f74250436388ea3cb21abc06306620cd427d84f700523c9c27a803906b20a2c2e385d30b9a139c2128009068616ac25080b10d4214bc296835706ce00740a6836308ca3af4473446595ca119446f889d11b23afc45644658dea220c43d887d1b1622121b1c52f0d6a139c0ff810916be19b43128eeb15ca21841b1867d08ca39d43d2878d10a619f47954465914a2b3c465436395ca0d8c73a87a50f5a1cac3bb8e3308ca10144294363912a229476388ca86af0d8c003834306ae110400f8c1d03f219b431288611dd62a8e37a884e8d430cc421284a1016213ec27b802909ea0a2c2e385cd066a2dbc75785410d421a34431828d10c22a8c37a888310f621f46c68884983b37f46988bb58d0a0a5a5b7c5c70ba6002423a83570a82007c0b386650cb22d2a1acc063066210941ac849a962b)) (q (ReplayFast.packedGroup 6 0x1b9c34088fb0dda069414acda31e0d06960ec8909036e18d465386e70d0223ec1c385cf0d0a1bb42d58d4b15de0d9c2f68ea90f8a33746d182f91af20a5474c8be1094a06fc0d2800b007a00fc3d88c790f0622b437f887c8f071e0c5434c79849a090c47647b1913a1bfc43d41b783b206dc77387b10baa02d4518875d0c2a187c3678ecf124e10040e281c90cda161c32186810d0e156c63c86ea9e9b10642638aca8c3f187c26586ce8f63217c0ec81b71dce28cc3d888c1188b1c0c44247b183b206dc7738909146638ac0ec81b71dce173c57285ab1d923b3c4938c45140a189447687b08f5b242c50141b7836e076442f87ad0baa02d44bc8ec29e3b22b437e88a29d873d3c43049799dd2196478e41b790be218437e885710b6217442f86ff109e147c0ec885f0f5a175405a890916f216ac6e08f4d1d86196c32c865312f227340db8e8110a6214440c84051ea106de4ae8149036d3b0e6e08ca71d463b0a7a8c3730a9a1c9c3958cb90f86287448587d90f1e396c2c8869f06ee2acc0b880e1076d1eb63d681d910be21842e78c1b1e9f1bf442b4c1b883212f424d8c1f18363b3c77486430cb23cb2774cf030dd9306e25e84191b823ba432c86411e591eb6430885f0dfa216c42b885f0dfe213c42f85cf15ca076448485ab170a2144429885914d236041a887ad094a1ddc4bc83f518353d361ff84bf12f1374e24d8dd3094520d60a485868fff20a4415854d103e20844158817080a3172042c86d10ce20d443280850ffd3d261f583ae959300242ad8ac89e8f13045654f418982329c5654f3d90a220cc53587fc9e0712f47814f21939a12725f0c9cd1b62126a057cf21015e002a306c2630c191e8e1d487a2836f2f842c381b7039d3bf61318efc925b0e8c4964f3980360f4c76f4f2f804e009417c4eb7924e132c0e28eb69b83190c17886ec9647109c59148118ab22042153c5590c6a180c6e082a70bda3c8479e8c411ae206c263cc029075e31e2796c49d0a7a3c7e07180289e3b12f44d38cab0a7a3c66071873c9d873c644bc849b07fe0ff47614f19939a186410289cb00513c5e1e284a29e1b18d43018efe99c31ae46704f0394b232ac076873c836f15740db4eff8ab23aa42f68ef999ba161a5a5c095012e0c8247dc3a91dde2d2c47d41678c0a059a77bc1e71bd612445d34ef58c6a18140b386e69ddf2d0c4084c5d8d863172775c2f11c853ba67518dc28f37095c3ea45f98bf21e6a773c4c11d913b8e465889508ae2292770c87110d233b45334c45924e18746224edd912e07dc4474ecf804a009c32082f90dd93b360038009067e2b22764cec90d062b2a764c6e70ca61b3a761c3a5075d242620f85090d2e39dc64d86eb0c8600a428480f101da128c34b89089d7f041c29e4ebd8832076473b8cdb0882120c2ea81031d6709bc1904eb185ea2e240054dc38832127439e8444854f0a9c28684009b83006c00e8dc0854f18d437386ed0d02370c40882a6988b249c26582031d6d059e0b38c44822715941d581129d5f17b4344829e82cf006431a868102ce1842388c0190e213ab63428244995f0bc46574e778a1224a26e0ce771b82007a751c2f30a1e1bb23e2c4250f893a6634186e3052a12726e0c68107463702577c65f1686182457742959e320a5417c4e8f85420af4116820d10f139665388e589c7b0794090816a974302e4005479f8d7e2e820aec15d1c7912e600b879f09713a2606880d30489394654986ce980719b460185ee9c671b5c191810313cd2f565ea8e510e0907660ec88629a17181c6854db99c6600a400581ad16e5366610e829c9b2b1304367865f1b2a279a5f1c0f517c535d60f3829898bb08343954b21857237f44e68b4487ab0e6c59083d483b3076442f4c3b83fe18e46cc4b218ca60fca0ecc1d91dda27c62638a57174e1b3c4f38a93019a3964655457788ee30ea0ecc1d918ba07645198e8909ea07642738577174e27c20ecce8909ce16ac74584f5164233ac7448e8b09ee1bc427d802903fe227427a88ad080a076446888d90a8a139c37c8d4b1aea18e46cc8e8710ee17541b987c3041a36e44ae89fa9d133bb47448c5c9d1b187416786d69d133bb42bb8e890d9e197c57789e69d1318743674b8f968618e45c74e879bfa0bac18f45778aee3bb25ebc7a70eae2f5c11c4a139cba012c50987da8b33098c0a181848ad315a42cc4e7f90d2083441d4e7d90da083441f4d739bfa35ca73ac229086539b61018e6c9cdf081c131895d0635352e1ff8d4a9cdb098c164831a9ccf0afc0a1821704852bbe4e685390a7a04140648aef090138ce2b388111c6600a269fc12b1a7d38be00485651c5d38ce31c8f209c2f09bc6eac1090645372e2b283ab0f4536ee08089fa99a702c44e68cd31b2b034c29e4d0b8746342a6c9c0b109452e262b3821d17112c8e10f8b229b1337a470b4d759d561acc44580291bfa18e40ff82eb1b320c7a6b9c299052e02c46b94d4b8c0e00e46a547c58aca1f126b9c1a7003d352e30383a31a9312fc1ea4d41837a35021a9c3530bfe15ba698c2bd0dad348e07180c90215347e09b8d1c953321c4313887283b307645188d1115311fe601284fb15c51f063e087f89a231854664460d828e1564306858680b7016c1254d098a9e16325a5c0cf09451c4620c80611695) (ReplayFast.packedGroup 6 0x16042c18ef3028a04f46e342d980d20b645e0c68f1aa62b6216cc2d916f321b4380886485b31eb416c8ed50d723a043478069142225043218641122e1aac17c827501da2b243438403084e10945e0800b12ae04fc10486710bea185c57184a50d961fb4399854d10b91fbe0a089568b373c9c66e85f085b3245c34787ad00d21aac4a086410c86284417c80e701da3df416c8169922e1a3c03486ab128219043218a110f1205a42cd86870d16109c212800b0282256475081288b3703b42cd849d09460f141d7855b0d1a08dc2c242d996f20b6476a827715921a1c2138425006a002c09e89590b06161406e85f50686129436587ef0e2e100c2174ac9893a128c1e283af1ba62b227bec8930e0221ea3d6c7ad10c13dee23d8bb09213229c42188291eee20323d6c90900d2262c3d6885a9ef31bd446d47ad90b21eb44294f198dea218a3d6cf191422250431285af0f593dde202899b84aa266a5fcc54517f13c6642c8f1910c53dbe103818d031e046c6f381510646072c59c4f5b840e06340c7811b02d607b40f5866f0a6e0c827abc68f0516367664d8da297f310145fc8d9c9213242434789171936368c731c8611ac6215a12ec41f005203b4078825d0945367620285450e4e24941a885af03ee398c2b786251b391cf6034897b04ce1a0c34986b1093a126c23f873d12ba0e8c1e383c10736199c33881e30ca13ab601980cb00c91cf675680950e7a03b418e490992120d8a79bc5451dbf0d4456f4ecb90c6214c7ad885892133b2c126826704e209cc74089091ebd3b2654b8ec909c92a5e1e98a969d9701a435586931dfe3d7a764c0db01aa0c8a54bc3cb0ce124265698909117e224c436883f104a15141558a9a92132b4c4848a9716571bcc43c4a978de62a5c63a88d317ee20c254bc2ab18e924267ab889c8f6f2cac04c460f8596036475645238b6e209a0d2cf59113901a648487b71212183c0d285d300d100ee01d8dd280d33dbc48481a50a46250448b81ef0d1e08d477a8a33002a3b2426584cd05f235e407380ed1ba601a454b86a71d952a5e54b86ac9ba7001c2138f4909452fa606680d315c6127c1ef853c8a4706942e6852295cf1d7430f8c6c8a4724243078522956b2a0c2608be9133a252c1e68f371dbd148e0d285d3034a148c3498f6f1d02242455a8dd3146613342398f7513ce1b441508ae7112e236c6d588c095cf3dd474085451ee62b9c6d58ef1909620c4292881495cf209441f888115ce2a6a6d5c6fb103a20dc29288008a4706942e989090a4628cc46d8d9591821bec4424adf987a10ba55bce7d041a1bec41b45239212148c307cd951505148e4848a331ede16ac7ba8f77156e1b4c56586cf0542100c2fa88fd0a4621e443686fb10c9148e7608f7306a2183c77885231191183e2a283511e062b7c307820d1b552ade5198f75094a133447e89e7156d3dde7ba8605174e1b4425282a111f93dd64698d7d91061bec45f48fd8a8a3dcc58788fd19da35f456d4b0f909620c45f98b0e91fb15141a88f03151a1cb41b987810db623f27b9c89f1ee3224c37d887a9edf3db44844f3989822a0c3678c6d078e0f3479b8f389edb28144938e0c9ed709543fe4f6986a2183a55ac693083e127424d8d1515693d9e0f5816a84bb345412e4a6d913e22bc53688149ecb099c6db4f63883212f4798c475087d3c8e4ae8e89063927d64fa858c9adf01e401e4d679ace2b125f0c01b003a0e8c25f8be11dbd307634789170dce19246d149d791b61bcc460490990b606944848a1110c621840d289d7183a3cea4ebcd6f034a26440d289d71e33214c6c688509e07208443e883b049e083454d4d3f84ce257469f4edb8ba60054139810908f6027c29f8d1301e23cc2739c255153538be084847b013e344c078831c9a7f0d444f5820b0e561e943c089651a7e10ca4f5c351048a090c01f812b13d535be0d285cd121228442e98e730a8a3b6c3798825112621b46c688a30d2635bc6e98c751cfa11cc1558a9b04aa202261bcc371041374e20f8f0308c135be20f869304ce14646b78d150946126c06786e1168605347178dc7001600cc7274d6f883e1a4c28c8d6f04ba2ad43e28dd3093a3c8c1d186e109ca036c5b14e73834a1734739490990c224244318f191e753d8637988c29ebf230446d86f311b13d7673988d29eb713b43964f5991263d5e379889e9eab0a8c54d4f53913a21ec37a889e9dff3bfc4294e9586a23a527a8c00700e93c6648481a50b9a275c60e88531dfe216a60ec419097a269c23a8c1d1e3211024ebc69308de107c4eb8f0388ba34546e94eff90c621844288d8d10b13b9e313885c98f322bc31388a8983736ac42549799cf2234a484c1a50b9a16ac34789171212326c37386250c8625e460d841900520bcc07684a307223a6463c88529d3323046b088d898f321845728a030f661ef442e894710b125e60d2868f0dce194c01c89791837069434786e71212173431285ab10a6216c3d6c85110c221645c2835115bd07663d68726836f0dcc2fb8d82834b07640db8ef503492bbe0e181c9063d1ec634086e6834b06dc0ec86350dce1bb4653868111f60a540d28c1b016a3c0a0d2c1d9036e18d465386e70d0223ec14a86ed034a2bbc01c8eff0ba90a5614a86ec8f07273479641a590be07640db8635194e))) (q (q (ReplayFast.packedGroup 6 0x109a398c731145a15142a68a33044629d42e6842711be3d844704b2b84e2081c5a8851b01ea2cca53acf5d11a128b6398854506c60f7c7ba473187721cc24adca31145a2b92398c50f0a1a18bc34785450052190c72181e112b6234439888be92b7173447ec66f0f5b256c33447318a8a1c04441462f8d1e150c1ef8ae50c6a2e9c3028f010dd104ce099885a84671bec46d4133959608cc09944b585e235a2119ca3309ce08cc43b8ced07722d9c7708ba30f1d08ce51984e7096a0ee4119820d0c5e093e12788e68c5f101410686b91bed12d6519889d1eb20ee6286850f06b308ac0144233915e228c37988ac84571a3c77541f384ea2bfa099c84d1596139c10681f302660d8c1158233111a093e1b986bf1abd08ce20283df041a08cc2e98a751d8237da119c2a304463dd41198a29094a23f2115cb2b115d05be37d881482672b2c0f98b7904461a3c43083df0f5a2ab475b850f0a1a1a3c10684e7080a04cc01486431c860dcc77b87c30d86221a099c40507be1b6410682a306b222fc77188270f1e1e4c1b985b7049e263c3ab8239143a242c56683b90b2212d4099822b0d861c840ac816f0e620dbc31747ad95962de40f9886110a6139c42783df041a0a8c3d685d306b235523d6c4050d1e083411186ab04ee0f7c5e487ac9d7315643018ea89d6f21f44528eb185463c0a1acc233094a1cb2119ca2904461b3c5d382330bea1e941a883589aab3b8c405878f0eae30e2119c2230d9e2e9c2fa82330ffd2f265d386050c6a249c101866883e72de443d889d07be22547b9868f0a1a143c0f98aad103e296c2fa86cf0da2267c75b41f387be2254447887b0446200c23f8ad906e616bc2e9881f0e3e1f3c52d800f0eb617d438a8a1d1aaa0e344cf81f317910f7e2e683de9cd7001c004822096f339ac5bc4eab8e0221b2735c6b9041a139c7be8ec71c3d396e40487011001387e451870110f9375e1038d8b8026063a026c04d086133562d88cd4902310644084d6d8b5e362a2f3c5e71659334e1658dd683ef16bc0fb4bef8d2e35b2527ca05136e3832526ca4d149e267247fc6450d1e1b9c27c855f0a061ba407a89dd17de00a40f385f31d520f1c6da481191fe10fa141c6b905050a9e40882a69857006466941738b6205ca366cedb1ef50d5e17583568aff085c2bf44c3897e130a2f3c6cd185517862f385e09bc700746f14ddb8d2e376a6ebc0191bad31ae10b8c6a91f7143447d4913803a244a631c01d18c5374e2a68e5a971f00645c745998c963ac2100c2010b31014e0298d2093ef1ae44fb4cb78d2a32da6d9c5ad0d3d26be34989ae9a0b13e47a04cf187da3ae2671c2191c3d31360138db297e31a546784be98aae3132571c6d91d550cc61988ce2882b073420a44b5809a12d45f84acb8076217a408c60310212b267be889c956b130479c8a830d9e073455a89a117d20b5a0b4cef111a500ee0b48069007629d65d3875d898229d201dc16914663db401d84c115061b3c4d08be913cd0f7e3ae86150e7a1b3c2ad8927039207145868e6b0ce100ee0b48069007629d451986cf15961b4c4f3861b0d06109406686ab093e2b8c13a8f49004e0f7c7184a758996133449389e70da229b60e28584807705a45198f6d00d200ec349841f0d562b2c13b84cb099a249c10189e70b0b19c43e48400807705a47b68e81007601a442685850e7a1a0453a458594663db456484a5099a249c4f386d1054207140e485850cd21f2432881ed030e09347b989d70f5a29b42028b2b90fa1bec4514ac995961a0c53ac47f0d5116162c289d7907e20dc37d884a8b0b3dcc4278d7b14da1eb437d8405114500ee0b48a331eda3bd411a80690d1e1aac4a0891703de3a0417c80ed00761a1c201873d0b0a21343d6cae510a2213c41987fd10ba0a8c62e87551871161612682750b0a213239ec61f0c2a285a2c2ce8115ca21442c2885910663d5440c4585910a220c43e88870d862fe21b2c8cd153620aa01dcc9b1dea2b2c2518ac90996133401d83af13ce002419f836482d301a40b48693134a05a424c825d8d2624a448b8c9b0c8609720b4c7ad00d205a42c282670e7a3dec4bd86810d061a144eb895d097e126c77983c70b01275e121824502923ab47904411882229d23f3c1411a091cf603487ad02d216141338b3512f61cf4340860f13da13941e785808b0b05a43d687e710c201a42138853109a216c7ab885116ce3a04419840500d23dec15587fd10ba012c2a6867f0e561d7c3c08c1704621d2440c812b0686268c34085848fcf21840b487ad00d2374c21389d702d2374c3f38b2b10d91f9e0b48dd30fce228c37988ae8fcf01a43d681691d02374c5b38f59080a3cec3f34f8383de19423f3c8c91096238425982ab0a9a2b7c39583430f021f9c53586cb102a17d413985810d021aaa6e9c68f1b3a245a0b4c16910c1109e6e98f2685b311ec76a41698f5a0b6421381691ac13e060c7818b03fa05aa7bfc47b04da1ac20b4c68f05161b9c0f7816905f1109e16c84270f593c9e2ac86030b02160c7798c0c884f109c6b04ed584ea1ac26b0cf19109d109e034868f051628444a08ad90d56326c321847b05f209dc0768ac90d0e109c2128e4d00150b6643082d91ac22302750c5590c0616042c18ef3029205046e342d985b20d8a6e9c5590c06) (ReplayFast.packedGroup 6 0x24ba615cc2b16852fde20281d8971b22b444e88d1109220bc7bb881296f3009412e8650963f02dc0144b11939a0e7a55bcb710bcd2a0e341844f093928c61ff85310ff1264e0f0866e922300245e248c9834a218c6808881954621820cfc5e50352067c1cf800a866b0cd41af486f9ef609cc084847b1a26174400a480981a20c8a33bc2731c5d0d9633b86bb11320d94422475d939a24422f3c8db115e361c469425d84ba02dc591840f00150976011802516f1042e2608a83171a35741638923079a252c29e85391dae11ec08541a5834a179c284825c80d7087c05c8029007a2cac06b806a8bcf1264519816887bf009401180b7001602ec0d983c51325096e2f38d5c82d321bc0b4422191b223442a28a3082d3069458f803b0a0e1a4c740836307be096c5728221099a1d744f385d30da23dd442b8169054211cc356824d1ee6275c2488a9b1061124637d884e8443107c36986cf1342279c06684a1075e001c004833f04422c4212dc1a5163e00ec2858507174e249c2488b8f005105a67b989d704b621e40b488c884b7275c7b98f75156e21b446088811012209473e82a304b62fda55bcdab0df62adc4324b2b9aea0a7258fc93f06c52b4e338866703c6082253dc89d10262b4c42488d1105e19f44cd4a318b5e25920a8c1511f0128265048a7a88bb107c22e84611a2a28c2573c26d163d29ae43688931102202441f82a3187105a610681689473128c6bf849c9463316c2514a2d883e117468a849a93d71a4c64545e387a20d9a0d2c69d05ca29d40d288a315ce28e445742b98d061aaa0dbcc3d14d50696573869d05ca28c4595821716be0adc0d282ef19da350414b41a595ce28cc7af8ae7146606945738a33146227ac45f88c9118e151415c81b711850ae651888bf0d3a0b942f1840515ce2cac5af8cb105720534514801d1a7d27ae2028b2b15ce099c34e82e5042e0adc5188a331a2227ac5164d1191a227ae2a285af13d52cae34e82e514ea2b9c5198f5f16562b9c5198a31034a344445f88c91186231c0dbc627036d34462028861096628b43798b710f552cae5738a331ebe2b9c51981a510ae28c45738a330d3a0b9443084b3057228b42a28b2b09da20c42d88b0e965712cc39642b99466081c2e9827116561aac7648d210d021a0c5718911093a182415c80b71b7128c634e82e514ea2b9c51884989a1709cc23f4d098de6218a676c68f0f1132c610b8567035e32c46d68637005202dc14e8d0b1a0d283e2028a0e996318e40d68dac925b24b400f4c79803205244ac49218ba209ac4904c758b0e00e42c14c1b833206ca1bac3751a11305e2e683b89823143c5e0c2f70dd52e3678a86ce8b33166410f80b919612de61d580ba8b33192c0d685990aca0eac2f94ae78d3a0b94573893f927e33f2573c3630d3a0b9453ac68f02c6326c6f08a7495c70ea46c98eee94eb058c296ce85122d0c0601d84fb09ee099c27c85cd0d623a84296852b060207fc19081ef0cdd0c06328830114e9256e42d803b1eda13e477f473192b61cc4573803b09f22a666b088608e63256c398888515323db446c4a99807613e47bc473192b63db401d84f915321cc2565c6b90d7e239a54cca99007613e4273886310c21bd46b6888295333db401d84f91ea5256e01d84f9109620ec4ad8d11106e1bd4424495b807613e44258839108621044ad884909821b3c2fa8d87174e306a4adc6f5106d0b96172885e884f109c64d893b1b46390a213cd9d0dd50ee62ac8c1085cb0b94213895b1eda0ee44304a758b9a099c4bd86670d0a185c79189ec87730ee424a4a2d8de6234a1dcc3b90075256e01d8a3310920ee463a486f9eda0d8a213c2e5084e210c44288c11eda1c0446c442785ca109c43783631eda275a437c86f1eda20ca437c03b09ce21bc4ad89911781256e4308d6d1c3d21be41f88370e022122213c2e510723df47b6889c85cb04cc42f424f9dee390a099cacb044604cc12782e510e215142a68a7485cb13ec27382e510b6256c33d85450a9a109c4284749821209cc3a4442784462e8c43785cd084e2172437c01304462344452880b0556115c3c78757182e2de4413474988f6344a172c2e509820f7c5d38ae485cb13e417288db110a1bd446c42e589f2088c2a2854d10de0b942e684270e9121be4698a2d11c11d265c688de85cb234437a8882849f2b2c09984f909f6093c44b88a710e2236c202820d0d7e1cac3aa82e50e9228cc46c4749912e229c202887111b61afc106872b0eaa1d0438b82ab174620340258749182e08b460a83511052093457f88ca85cb083444b8223110a0a8c61c86f5101a236423d83df1e12174c76a424f959604cc27c84e7049e21a443c82e51466219c434822315c60dcc7408d5e85cb21e417284c10d9e17d443383df0c0a21bc54c8d8685cb219437a8876849f2b2c09984f909ce093c51982e4979334a435442e589821b3c2fa820d07be181476088511d8e22bc43e88a518f20b941a885af0dba1f763ee87f6849f0834565813309f2139c4288bc9049e22b25e4c4e710a21ae41068ec710a52e8e7bd810904e611ec2e980151a252de62e98b3384e23dbc6684731915e18be43e86f5115908ce4468c39102904ce56581330e622304599895b110a18bc1194b338e623a641dc8f5e94eb21bc4398a2d8b9a)) (q (ReplayFast.packedGroup 6 0x46c337438587da0fc42cf42b98a3638e416d428b8a3638b416d421d98360a7a0fcc1e303be168208dc52b0d51042e0f281e90b4102ee01d80bb021607e434385610ac6157c2e3821d0236002c31e819f164508762af85630ac21a1c10e811b8236002a10ec10b004a009c00582ff164507e605d803b0d2207e42e3863d07fa06943378667038e273429e8539093e11ec15c8d2283f302ec01d86910b8e0e140fc8005001208745288029016e28e420f86ab0d5211ec518828b07021694090829d053e0c1407382770a7a12fc68341f9807602ec1c285c70d22243c08d800b07aa2c4425f83df1bfa08140fc802905da289c58341f98b8e1a440fc839b14750f7e05d810b15310e6e29886a8870b171c348863315ae0c4c3ae8b11083e0e02189c1a70c1217b205dc03b127e02ec34385630abe389405c85e50236128c370802707360e1208dc0b90626179205dc03b0b8e02ec348845d000a002410e8a5107be009431e8a1b011e167c0af811b0242388c00a82ff00f62d7c337830f06160c1c358829d0f6e11fa24bc01b16b5117601d85c70d22243c1ef863d034a167c251837b17410f7e49f80bb00761a442e3825d05da0d8a1c2c4e50366036c5b943139e2e2a0212ec2db13ba25542d040bb8076171c49f8b230626107c7128a1b06ce097405d4313927e2c8c01d85c70d223894189863d011e167c1bd83e100162ca41b1866f06221aaa189c93f164600ec2e38691070a097410e8a51005202dc14c86ab04e60c4c6e2425d927e2c8c01d85c70d220974005842507aa1b841ef802903fe18fc47e43858076171c34880bb001208745288029016e0a7c09083810b4902ee49f8b230076171c348825d001610941ea8385066e02ec251863f0162168427281df07a60f2c33543d58936127405b82db066e002a12ecb2304ba2d0c00580b1121e26a21c2c93f0dc200ec2e386910b4a167c005863f1aca10940d980b7070a2d7414d4385842e25221b3c21d1cf50d962b1800a866b19cc1b2425d84ba326401443018a8e2c3a16dc5a51aca167a145c3810ed2002a0d2c3eb07ce167a047c5a107de169201dc1a5011e13e401d868f0516326c4a1428d84da25820d1c5d305b1023e0d2803509ea00ec34984f5083e11bc23082db0d521ab45168d150b9a174c4e684a303461174047853f07fa197c332833b051a1a32147ccb313260bfa0f8c54d0bb504ce10f89ee806b069434e803502661cc4419830112b500d60d288c9006a085c5af82b704ce09140f8828f00263ab414e8d410ba61f12147cf7b0cee174c00a41f184ce07c417682b716be353c437814102921a0c75689cd0afe12847798c1683e30adc47c831d02123ab201ac8c9034a340401a82ed05d60a3c033801510c22d040148b6f10a20ff40f8863718560e140cf41f18a46218c29a81f0851f06942e6802907fa13dc0cf83eb05721f2430c89ed139a041c617419f87fa13dc3378205061e273429e4035834a3404464833500462e8c01a8067171a21440cf86250c72148c0f8cae510b2242474a87a512d2280c429419f91920cd401a81a500ce009c0118ba31a0221445c6838703fe0f542d583670d6a067c2fa8863051e0c6c12682e10a6e125c3d48155032207c229bce790c4e2422147c8630bea37f420a83c7051e07c40aa8535092f125c42c890914123a5229ace791dce242224bc8d51152361c466428f83520a3c48f419f83fe19b41ff8dfd1d0e041c2978535003e067c24b43d583fe2cdc3378dfd1d0e14dc29785350d52067c5da403583fe06942e6803513d207a46fe8e87052e041c34289ed16721aa219ac1a51a02232419a862507aa019c00a886116822dbc5bc802907fa0fac31b86b50bce194c32d80391a9237f418f831b020e093400f82e1092e06444288ab70f532b943d487bf170a176a24bc4971225179e0d28d01066a23241ea8067002a2d045b78b79005218dc35a8ae507d60ff4430862505721f242fa892f0636093417085e70f7e176c0c882970d161a1424d84c30d51179e3da885914523b742f387a990b228a43d442e185c22332497cb21062610547a286aa87ab06942e68f7b00261f14793865107fa13dc1f582b913d21f246fe839f966227b215cc205139a14f424d831705710cd60d28d01119200d40338015066a16ac57186b516822dbc5918077160e00a41c285f50cc231c449b839f1bfa0a5c18d820b043a093400583a5125e0da4428886315ca0f5445288cb12f22fda1eac90905c2189c6c1439f803a12fc599438587fa310401c89cd073e14f41c2810707aa007a5a0c6cd09f61d22571cd4b1ae61a243458b6f15c609740144335834a00d46808f7b16de2c8c19a8077160e00a41fe866f0cce08144e6862316670e7c1cd8c3c866b2dbc12e802907fa30ac33340678ba62ccc16c8012806b06942e68f7b00261f14793803507fe37f419a866900ce08143d08d3302950cd61ff8dfd0c3227b433189cd020e02c466d80dc80cf173458683350b0500d63378667040a185c4f689cd1bfa041c05880dd0a7a150418e87f900ce373c01a84f700d51f161388f5b19a1148e5148523119511963428681035a2a821b3c1ad1a960d9c2328eaf01721f121b3c60716860d9c0588e5f0f891ea63d487b51d2a3a4a3e2cb890f8a002a49bcb41126e00240148c3d870a) (ReplayFast.packedGroup 6 0x16ac377869e821b0b9415b88f906ae0c7c05882650219143622d8f071b82139c21380530a190b9676182e48a1b15e442b850d09c915e678e88aa8a1b3b0c46b88e31ada233a272c89b0dfa2272213cf070d2a109a22dca3300a6116c01d868f127e15e222dca3300a624fc7b6850d15a20b9403488e908b6139439e86430f6114367b68053127e143428780290c86177417285df0c3e185436784011b4e249a2efc8e908b7116c381884e88b7230444988c3117e20fc22d87d91b651776286850f0052190c2738e8100a61a5451e81eb0bca1c4443d887d1112221c4328883080a23a42a385dd0fb2177c34f83690b561382388c85f0dcb1c0c42b46e185de26f2361ca0112191abe19b83808d3b151c2ec46778eda1132335c5570b82167a32fc15f196d0c4e20f80f101da0c4c4c14647801228e21f3c3a90d021a0c3d185f307ce00140d846239b463cd2090c12102c906f60de81b289cb3b3c7b6873d0d021a1c37584e50dcd116e451886d117e101422d45e78ac6057c04745e58aae36ba2efc6c30a8e1f0a127c0530076157c325850d0a1207ac0f38cd71b1e17ca0b3c1670c96093a16fc31b064237f44ae81cd01a60b7a2eec86518ba20da264c5b30b72232a23eceb11075116e2a38c5c86270c4c251435f8fb61d5c1af886087cf00941d48d76874b3c94419431387ce0cdc51c42a78d021baa0fec5dd0bbd02d646f854711a102be34088fa8157160c33581dd19b9025e178864b0dd9014e055809703fa10647a686350dda1b9c34088fb016a0a545f08ee900a612f44d38f0b1d6a180c05740b586263622055c50d0a1e00a404b81fd015618d427c850f0a1a17942cc82f1054e197c0ff84b50d021f4c22d8ebd168502ae27c809703fa3c1c2638ba6812f17940fe80b51e9a025c34b8e770dd607bc05586231e0d02ae25e84691459025e05a85e501560e9420c84bd0936269c6e0847d00d2025a23ecdc1134e0bbc05b8c270dd90e9620c80b5015612f424d8391134e3d342f281fd0c8e0e941ff83fd00d20ebc570833f1dd2189432186551e3e14ec23b858110be2b9470982930b661a7c3ed87df0f7a242c2f384c9128e11f2149ce29110902ae0fe885f016a3d3476140978cee19041498f1f1e5a370c1ff865d01560bcc00f831f0592025a33bc419097a126c77486ed033e2b8223ec8cb114a16cc50143a5934e02dc20c84bd0936191c1ff83fd075e0e9417a847c8c8f269c25e89390a7a11dc691462399362bca101c2030286063a0c4c0130311179e45481f71199132646c88ad11be13162d98aa682fb005404c409793e2106424e86ed0c823c7c6e18cab087e02ac53880970c8d04fe2ae813f0b0502d62f281fd0a1a143c27c89f1016a13246f484c508023c1c01482050cbe0bc46b8841513da070418d85d502fa32ba05ac50f0a1a00a44f884f903fa3c1c05a850d0a121794321865f03fe0bc422d86230bce27b466d8caa8c4710642ea8ebd1022120c1378321063602540e68e19088902d6287850d005227c427c81fd1e0e0bbc28685090bca197c58186770d0a00e466283d1016a188a33bc2ef03fa10640ff8cab087e2d2c241465f8c8607fc47e4647863a3c3c19045dd8ce6177231cc9dd19ad18de3228aae8bcf15f401c45e595a21434287802903fa13e44f88bf11e0d0d7e3f9884c83fb07f41af868f0bca15e62e3863b15b20df437386e90a1e0be40f5857904b917960fe868f193618ec60889c5005115fe3478a728af313842b08cf08a6f18ec4a045358b961aaa24bc54714b5116623c827687ab307c28585ee83fb0f543478c9b0c6a284428784f908b2174c47e81fd0051116653a83d5142213e428782a70d1e18d43748c9b13e20d7c24b81e703c2300c2fa8b430a161c44427886110b621642a284588a17307c2bc85f287ab1a3c64d83d48a0f11e464444e585f21b9407684a31d9a28e224bc68f12821ba428782f888b31c0445f882510da296c41f43d586be0f5422c445d8e02215a22dc8fd083219b401c8401088a0f0478d445993e2398a22acf0910e10f5620c84bd1ec613e46ab437d8a1a277a1afc35f0d1e326c1ac435f8a1e0bcc48b42db84362522147c64719e90a2e1c082da8267255c5e2814b003a0d7a087c6470be5042e01d869100d63044035803b0d22058c05dcc9b005102e6744810e80d700ec05d810b0ac2158c2af806b016e03d41be406b8076171c085868701761a4409980b912f61aac35482731c4a11fc283845900d502e6099893f0076171c085855f0ac61584344868701761a4471280b907be009c31f8b6916560a3c1ea84e113ba0a2a1eac45b08aa00f411f86ae851f125c5ae8774826700ec2e380bb02660f545b7413380761a4405d85c7023613dc147845d005204cc0ee8a3a88bb00ec712810a87bf0bfc10e428b83ca04ca085c03b0572042c05d84fb0a160a2a1bec0230016087c10e428b8b8e1a444b78d0b0d55042e01d86910176171c1c2810b14a200a2085c2b90076171c34880bb070a0b6c1ef851b06fa0974145810b00150f7e1c28af707ab18fc0ff8a3b166e14bc743439b9a820a7215cc0bb00761a442e3893f070a0ae4528839b00510ae601d80bb057224fc1cdc4fb06c50ae634885c7070a097415c800b0052042e085813285731a442e38385000e00a415c863f03f2))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa5623f8bc8820b0d14386829481370174082809a8f6f134422047b584ce1ac23d6c0db09c518fe1e483cf0a790cae47e832b1c6104d638881f90c7e1eb2045c13501151ea63498a0c8f471a442ab8a4117591e0e33e825904591d7634986cc8e7b0e5431485d88e0f106c1ad8445082a161a377c2631ccd18f635b85a289db13b427485a390c61486029885487f303cc04f43df88ea30ca195c401003a082216dcd590f1d07ae45188ad0952228209ac4a500ca171c348897b1c1a04d4430885700a612a4380887e826b129409a416f8df621fa09ace0d05b503ee25280531c1a146a045c1eb05b602bc126823707363db42e38ae700ca1a444bd884f10ae05bc7b980fb0df620c446988bd10f228dc0348407173a003c21787810f0e1e2c3b58925143a1cfc5ef838b011603e429083f906d2010c2458ad70656238409a8cc68737085c67e82c30da2279c50080cf07350df642786fb10c507ae2e38691142a01942e3847f15a9019652786910b8e26d403280090ac20b6c2e386910c7616840b281eb0e22046c37642bf97e6014c15c421d90b2151c42e40f1909e343c43040658d22171c11b89b512f626940788065043a18ec52782da81db0a7414b80ed196508fe17182970a6508762cf84e10ac6059469681df039619a2078c3811c46009c37740658b8e1a443548475136a26947bf823712f62b5c0328a430a861a1c3448a4f0f06042c15c87a30d6a168c312863d0c7e08fc10e83df05c603c4005803d007e214415f84290f021fc439e883111a61d742de837c857f1c1c15f423f9d5a348c124823f082a30bc077851c8b4713840b281df03d6079459b85a28f47171c31d816302ca13823c1c6910b8e293c4bd82db0c76250437484e10a0a07ac17c42db8d22171c4bd8a9885730b6c272888e80cb171c3488ad70d561aa423a89b51efe25ec00282190ac6167c31d82b900ca2a62299c53310991dd65c288608ebb2dc4473473d8dba13c43174707916622ec2fb88b688530ac421982dd86a2234215fc8a105b622cc448882305ba22da11fc2491a320afc11f406580ca09241698c6d047f0ffc5694065847e019406c86d6857318ec2e386910d5211d44d2823712f6293c15c42dd8a8e0d442de87068573158c10c800518e224340e682dd057210a473d42378b8e1a442ab823700120504354873d08ea255a39ec6910e7a19ac31d85c7046e05045ee861512f60d8a39ec5570b8e08dc0a0821912421a44528800912f6255c4c48e2307021bbe31e8e3085b7139457c423785b6155c2e38691136a1aac377832f067228d411b89488e63222c255887a85b7155c2e386910016086c49082db0dde388c1c0871102ca023a388c1f914751bbe2ab8a410cd50b6e2ab800b08460b6a327c50108de1182324c4ff0a7113ae42b84eb10a9184e3098dce8923124442b45df88d6177c01846478d761af445b45df8bbe187a311cb4d003d187e23584170d26314c4e845df88d6105c2ef8613804a03cc4f98e148bbf373c03a8441000e13641b045dd8ba62622018c4170d26110c71f8031000e274473884628b3310cc0258aad102915e63698613136d14d623a86a88a372cec45d88c7094e227228bc6d10d9e0b144db450f8d2214d2284c51700a6146a27cc201003d139620384051141116e0b081fb0319109e4ae8e4b003d0f9e003807a87cb0bc4190437d91a62fcc44f80690e0d0dd61f283f10a7d093e10481dd03c20a5a086c407117902be3488a7280d3227c1a888d280a7014c034803b015e13e429b406990be01a405784f9049e009c324810d07ce1b9a127c0af09f201a43118069049e2184189c6ff109d0b9630487e30cd1071e0e381cd063d093e05784f91de904361d48649015e13e44a9890f0eba128c6e58ba081771714634406990be043405784f901760df4034845b0c82067c37640bb849e02bc27c80bb139e0c4c01440bb8176217206fc6ff110d02ee429810d015e13e41278427017613943418029109e0bcc0808ea30a1e0b9428484051d461894057810105e6037c4ec884d0a9a1f6c3ef87d91972242c3c68e81042a27f440c85b51d3e0ddc1ba8bca85cb0b9442d450f80a62142284c24d06421974102878289cb382c427445b884e213a086c24f084e043405784f90c821bb4177884e821b043401444278dfe02ea14ac5fb0bfa1c9205dc0bb10c1043605784f905ee02dc6088a830d0612fc24e40bb852a043412780ba85cb02bc27c8ad0852b02bc27c810d0dd613040768ea512961fe2127c85f015e13e412786ff1b82213a127c0af0c8634144304167939e07bc494410d8d0602bc27c8f46815f014c08680af00761a3c66786450dce093c49d40af821a02bc3258e7702cd02be08682e5127618d43738ca7015e0a52172c10d12763bd20b3c053021a16640b3842705c9059e08681671de9043608685090d2e24a437581ef062602ea086c053021a00ec1be845b0052143c29b445b947a193c0f085c711f9043622d842700a6043427282e48a1b03fc75944e592763c1c17786eb0dda1a0c3428641163e191c10e410d88b6109c783805305e2190c0ff8dc10dd21a14086850d08b63c1c17886430dd21a146e084e7084e014c17285791e0e215c27284050bbe217c2e786fd172a17722efc1ff166e19a46fe8e8713da2cac0818b088bbb) (ReplayFast.packedGroup 6 0x1a3c34889e701aa033c20a861b0bea06d434982b90d222b943478685030219440f781e916560c7c11f8ec11d02062443141b585722e440bf8ae5052a3b0474087410eda16520d1c0950c3a29844938693057205fc3028a470d1e1a44572868513ce036406a80cf082a129430d85f50802009c0888181052a218c7608e8107ee06d4399831f047e1fdc05f41818d260ae43488ae50d1e06041918e97089e3b0474081a310c50606348869305721a3c5c88ae51a5206041398e97089e3b0474081a38a6606265cc80be83031a3c694824d0d261a1413b82e1063e0b8c1fb829d0322305435d86270dba1f040f84111848a214442c88110f56070205fc68f0d262e4434886dd0172189c6ca40b9910e1bec46140958ce21a44347868511161b3c36880db031200744a58a9709aa132c26c83cb0cce078c0d1896d00d62b4c13586b110c602fc05c8111004a0254328859b048d02fe34786930d221a14341806b0d9e132c5c984d5172225b429986250dba1fdc42987910f0a09ac035896d0d9e136426582b909aa2e444a586d101b61294225844900da0da45cb80bf007e2a1c7b940bf83c6091c2cd813b030219440058099017d068e34982b90d1e2e4434884a502fe068c5968311040e0c5435889c1172626e24e0c83111a6227c46d85b10a8a2c3a4dccc1510b23a0434985450e821c5c3b68851086200fc4298693089601b4263c17d08fd068e06d8ad3052a0b5a0c4c6710d261a44347888b0d9e1b4406d817f003e31b44ce8923037e07240e285331d0219a43e486250b0a134426082b91a522e4c4dc818903461fdc36e84c70eb2151411c87b303ee214a3acc8a709e222d2263cc4b1165068e7408759098e11520c4c1a3031126e64da816b0ca2002456147cb906621643e588188ce31b3c36880db0ce1222e36786d101b61a04338c6a91116007c0e286710a621612445c6ab01b6007454b84d509b20f2c1888ad3052a1e2416b417f8b9a18544dc888b0d021aac36786d101b60714188801f079e0f2c586817f15a5222e30a85cd1115222644486ce937318542e68671137218542e686710d021aa43678531152e16124dcca53142d26d60f681df0cd126b63478d3887cb07fc1f249ab86b6161a311c3d3082a188a4d3c9a7136d26a60848e1c934f0b3c6d049938aa208e408c859080b709a402d498582463d9a3f7c0090aba1fba4c1c0f50a1125c62e889b490130b344f3861d0cc220245b1414b8aba052a16ac55715610b4e4b882d305aa27044db86ce92e31b443698621136d015602a800a8f47140c6ff41338aae2f143d1813306f63b624b0c3f10a11256e19787a2929315643018bb28fa7252c1e787d2928f0e0471189e08cef19dc3a0491188ea2f222d2c08f0b4a2ebc76c891081d319642a080e90a711c2e6d88c0686931c241a4870a8f330aac3cc493991621bcc45e44dd8d0e108420f83c78bda17cc1e383ac86fb017406d8440852b215c08584dd127224ec2e9837d052a213a49fc47f15b10a5637d829486fb24e4556868f06f924ee11a890c82df05bc45849398216137413882bd165a0f4c26f80d51355188e14c8cc5019e007a2cec475084e11045fe8056896f207c44a88970a8a16c42b84043880e0ac421784b70092010c65e4597884a26a22a7c1af1b31116e2a78bcc884f3734713428f8b0616040a489c884870184120c4d30881072e0e5814c847b0bb4014421b81ea2baa0c5c18b04060f441e9823d04c6086c0af813b0b92261211ec059083a111210dc21b0316098c005841b127e017c12080130b92321210dc18b04060f441e38263048a090c02c813b0016158420d83410436165c346421b8316106c10183d104c631cc1e3856107a610fc1228059048604ec1a08e390026116c1bd802904c602bc6dd84828407098c5c3895d0c45062e131821904361724005818b1376080c1ad83d118e2109c02f823d0b39080e2e4868b04c6081c10183d3088a017c11e8d8a840726ec2e4818b157e31c41318427003e017c0098202831724e411e821900c2017c02c8263001616740c5828e8b3b0f44147c01f0026287a0c5c6850abe0a3c34583c716f60d042ce8013031524e62af85c9127624fc342828f1bba24e249fc263048a3bf420a83d1088924ee345841d08363d2c79449399dfa18cc5bd4937888e111420b8482925f12ac72949218c0e0ffc333491f9bfa0bb418f4915913612ac45c49138abe315a486c37d10ad24264028821111e266c45248fb89fe1bb247cc26f137123a62e88b34919b1d3c38480a7033512d665184b5119300a42818d6a918f0bbc12d48a3826e13443db843f007e0d0c62748a18ab2182c445c6cf0b0222261e78a1690df30e442747cf8da6135c48d46c390fe208c3e788b2867f17bc48a866d067e0ff41d644c78e66151442c42c39e5e1ba41f886ea817f009405f8d6e8383236c37d88c080d70b0c36986c30382014c263806a8d870b0c36886d307a626b410b80050d86246c00f8c6b0066378a361c01901b224020e0c2c30da21b4c1e989ad042e33640e08a61003e1b0c06c811d12012046133884e8ff31a4c25a8bef00520bcc289891682cf13fc0b347f18b76347a3f1c00f076d1f3636087cc8fa7182c2ac8c0e8af331742dc89708a2f15e428b47c59cba012c50c4579925615e23dfc20d138d)) (q (ReplayFast.packedGroup 6 0x21f2069c54506e61cb43e184a5174e05ba067c8a510d220ec43e88210f7e229a05fc89510ce207c44b88390f7e21ea05cc03d0b8e27c401d409594ae134472887b681172164042c833103221444cd87fc80ef242441d406b804a008c328403d811601dc35486ab00d602544f3803d0da60b447068cfd0c0a17d40bf808504ee11ec23982bf0172212c46988e110f2223424b883081733a040bf8053058605bc10f823f0c760442042c0770d561aa4035809513ce00f436982d11c1a02142398276810b01dc355824d007a1b4c1508e0d00d60254302817f01160cd436c86a913ce03341688cfd0c3617d405f847b1eea3a0405c80850806033c15c40b98a8e02e2042c0851ee216f47b440bf80ee1aac01e86d31c1a01ac04a89e705a209da045c06b007a383403b86ab012a279c36982d108b21aa2042c8250df6207203bc06b012a279c01e86d315260b447068cfd0c0a17d40bf86830d1e1a443498ec10a6601dc4f8844108ea1114291886306861f7405f40779d021a44572868f1d821a4c01a8853057219fc393875f124a115429188590ae22fe438f406b812a181401e8cfd00ee1a3c7608e0d1d0205fc30e86d3152602143488ae50d2600d415c87330fee279c168853301160b64035408b812a181401e8cfd00ee1a3c7608e0d1d0205fc30e86d3152602143488ae50d2600d415c867f0ebe279c16882a101150216348868308821114352847900263394004815080ef00f404a89e70da60b4403b80851219033e0b484a1093a0fa41d785610e8d01de03b86a9007a33f404a860508de11d415c8ab509f600ec27b811b129e28840144077812a279c01e86d305a233f404286051d821aa45568e0d1d020a840bf807708ea022c3aa821d0e55022e740808b10a101de04a89e7007a1b4c1688cfd010a2ab47068e81054205fc03b84911096227c0348233132a166203bc09513ce00f436982d119fa021417d86051d822ab47068e8101a60334549861b02fe27c42ee80d50a2a1a1c20d841d001601dc07b80cf02232b9406c40cf8bce0a2a042caad007a383467e8e81012a279c36980d315260b4430d860502fe014c11a82c302de033c10f8085047e18ec57280d50806036642d885710a60dcc27687c281ab11146728d170e8d033e0678c2f1281033e3d1811b160102467218e00810b1b6411a82bf00a60b0c0bf821f047e18ec572808510a1022e3fe886f10650216740816f0cfe1d7c5358085094e2152042ce8102de0b8201ec0950c3a18140bf8a4714c2024432b803d0d1e08d437486e7047e1aac18581e10a12082414a82c2807b024404a861d02fe1814523803d040e2432035c0bf10c500f60bf80950c0a187452389270302298415c809113ce036406a80cf082a12942fa803d010a01ac3428110810b12940428ae517220ae40c488bd11c21b04045418995ca0ae4323808b84721e3c7718727124a3b7c38f84b6810b082c740824f16560a6414e830b05da06cc358800500f6131a01ec17f012a181430e8a47124e06045c88a610572024432b89e701b2033c2528691015e25bc04581c1041207840ef81dd03f2138467385430d0e1a242b0836506d205bc01e8a9500da062473f84490f2e1cfc042820d13ad062633b818883830ae4185825b1d0205bc419885917d621740e08850831320ec447880517da06da0c0c09501221874530817f0c0a291c34986ab00d606045ab830b04b60622092c4e10b3e04940b24181812a18740bf8605148e24ea048c0950c3a05fc3028a47030202445ab890d012a181430e892714c205fc5238091052a05bc0c0806b1d022ab425286d9046a07b415f821f047e18ec57282e18e821c5c79e423f8dd203d4373421f805214243218940836b0bcc18f4091836a08d404880950c3a29840bf84a50bea216c42c88511b02214a0f6cb51127906d604a860502fe02440c0806b0d521aac30e8a6113ce03545238415094a186c2fa81b504e611cc7b981e390b63b2c42b41b58d5609dc18f81e307ee1aa40da847e83c73e0c47e41b5863e3a1c48f802916a206d4201856900ea119c1f089550cdd06d642c885b0f5621420d1c727124a15c40d1871e821b21e4106884a8123060403586ab0d5202544f380d5019e1874530892702fe18145238415094a024413b831f08fe04344a782ed03133a040c441a3836a211440b81a3107906d60da882b0ff607062a381b6836b04dc4cb8807101e068e2a385bd1859062641988591032215c5f5852510a1043647e802706fe286c270856302c9024635486ab08e6024415c81890d121a2c105810d06ce087c521800b06d20dec47e86250c76253c5c8851501ee0b8c0d181b50c8e1fd20dac67312fa2fb20d1c83111a6227c4708a37060106260c480090ac21a3419c8a428313251c0c486870ac62a5400541898d1a2ae4521410d8d1239ac4a38baf0b3e07b46a3406b8d52025430e8a61124e05fc3028a4713ce25ec0358789142a043411a847e82df21ac43986c5116d0436252808b021a06241058a010256218c2918ae51ee62b6c6be410d821a3dcc203816e821b043444f418990c613ac5728ec110c61ccc3fb85330dba3dcc76f8978830302544f380d90c3a2984493817f0c0a291c20a84a50bea1a1434786910d260ae408881a30cde025430e8a61124e1a4c0bf8605148e) (ReplayFast.packedGroup 6 0xf7e2a280b881f3012407c437b80b20dea094c54d0e7902f610c8128806b014c01a4059883602f2005c059001502b6056800a816702cc005405180a2002a05ec41d001500ce019800a805700ac0054007800e02f2002c005017901ee002807a87bb1cc443f43af90fe101c43d439b8d1e2bc21bfcbc100510dee269859c86cf1a3c1b282f705ea2322094c14102510d9634789170dd2192c3d143599cca225a19fc9cd0e150ce65658b6710ed0cd62078a2b12a50c162dd8da48603017c3a582651c223764530402d8cf60dcc203878f0f66115c4bb844d14061644279802d03b601ca17dc69304e604243a483f90eb90bb60528722858b0b84162892b177d0b8636984db12350a8e177831c826704cc5db85a4852b11e4356428b8d220f7212dc0f504b9094625383510b7a1ce2127c7fd10660944427423590ae13b442941c187be3d8c25e8e5882f716840bd866e8307060c029803d0d69060e01e817e830309d4287417f96ee070446f4167853a2cac0d940fb9bf629843108cfe80eb01d450580fa82a7173456c40fb80ea00f4427883313d620646bd8857082e214420f885510c212ac35b82b30d2626942d585cd10b20d4409b8c650fda1bd436588630eea13fc50840d589fe24a203ac03d10c2035424a80d5082e107c211842111de1a2c201869308de059c4c586ad049a09c401e85c70b9a372407d80750706060c280802902fe3a040c08153003a0eb45c7823483033a0401488ef0d16100c3438b81030208d657281b78cfe21343af87f2830700f44c5846f082e107c211845f1a5e039429d853f07fe19943d68a2680eb105c20f8423004a13f41fe807508be14fc29c83ef062e041c27183d30cd903ee40980fb113905fe0d482eb053e379414b416788de1a4c15185d3131503e607c84ad12621cea07dc849105e266c46840d5884203ec0bf818301aa11bc0b384ff1bb635e47978bfa81ab00f420188ef0842107c20b80fb02fe060c34981e312862af42288a1102de093c2e980d50d562b9412681a30a362b247408235102606dc42442359cb61c0475582351161093e13b86ab0b9a215453d8f7d1cb6213c7558b610e0208d6650883e83c71444320892883831b0445d41838306144448b41838306245a0d1c87b100220dc71d887e830703ec477868b0d0e1a4c228851300521ba435486ad1702060c13b418191de382426e417f81f61a4c0bf82770d5a114429b417f91de1a4c2e584530ed103ee07d85130a220d6207dcca7122e19046d140d58aba393205fc0f50586142205cc37312e6299a01ec03d13f202fc428403d817e00f46fc8850807b00f42e3885b017e214406a8181017200f42e9881910aa213441986c50f7e033e4dd884e817f060401e85d302fe03ec05f80ce81b310ac04240cf8856022a05fc0cf017e00f42e98015141609cc3a4847b0d9a03cc4d440cf819e00f42e380bf02fe068c505827301b21b3c25281e28347035407d842b030200f42e9808481f700f405f85d302fe096a07bc2951195036630d8661133a2d52067c0bf007a174c0bf80fb04e6093c01e80bf118e02e4347822b01b200a432086e9085632440e0893d07d203dc0b782e1046a171c0c080ce81f700f42e980bf118e02e4347822b01b200a432086e9085632440e0893d07d203dc0b782e107c608d40c085ab08fe1ab44ed824d060a3a0c74080d50da617d425281a281b308d401e85c7017e231c347842b030202e411f8ca30ca618d4170896d02de033e74080d8817f10ac0c0803d0b8e05fc145868f046a02fc16180cf149e03ec10f8859047e0d44312842f0f0225a442981f710b502fe05f828b046a1a3c215803d0ba605fc680839b08fe0a8e13b86ac817f0a2c11a868f007a174c0bf82a31a020e6c05f84e70dd624f417b821e85470a2c15180ce85c302e401e85c702fe150c5728ba70c0a18d45de85ea819f08d40c080b9007a171c2e985ab02fe02fc74084e7128228443128ae502de1cac067875503b21152151c28b046a1a3c2158181017200f42e385ab02fe0a3407d82c3043e08fc312863515ca21641a8842f10a61e04151896903ee22d2151c85709d2346c42d428b8516293c4864295908620a44cd880c851700f42e3885b109e05fc05c8855017e216401e81810172174c40c883310c613ac35e8d010f7e21320c0c0b90302101c42a425b84ce093e16688090da106060c08850846718142f641ed916a101c44b41df9046101c40f41c1803a006426f8e8c831330d41f94181880602e44dd818102d211e40bf86930f521ab405f84e713a22b0404684410886136461a4181807a171c0bf80b902a2214c4fc85de82d3214c0a8c40d10a90446572816f047103de3028dbe81ab05fc42c40bf82fe02fc42c40d3837e071419f40bf807a171c42d884f017e08d44198545007a174c05c8d7b1032215443186bd01a63a04426890d05461efc2378a9b0806228c42840d3807a174c40c8137017221542a285ab19fa37e42528b1310a102fe0bf885910a600f42e3885b017e37e401e80b90ba6213c4198819109a215420686c50f7d02fe428817f10b202fc67e84a5007a02e415c85c706a2394c3c0878d0b2902fe05c82b9007a171c2e9817f1d02216405f886710d2034c43840bf8572035444886c5017d035615c88591d02216c2a280d308fa))) (q (q (ReplayFast.packedGroup 6 0x110c122835b1c3506de12381b7049507c627784f30e5d06de34487071c35060e2ae845082f31a5c49486e905ea2c5a0a8c7a306fd04be085884c811b373c7a883610885010e046804302a503c600f8dcd0a720f2421f408d811a010c56c80f1122e07bc32086591da600a2078c08d0c861e8a074c1ef1ab502363478a7d011a1a3c02186ad04d62b642d5828d10b2206401e886101e2214407288590086023401e886100a621540748853051a1ff434786ad04d62064007816915b216ac27b884d0a3e23fc42d86e70a8a0dcc27387c308922b3410a82130f1e1e4c3d38a1d14f229dc1c6870907b21df41fd40f190a61ff4029885506a212ac54680f90f0e217450e88ff056a216a046c12f10b6010c56c85ab02a22164029808d007a03c41b2885510c221743ba80e515f62142046c04315b2174c42c868f00861ab41268151025e13dc029827702f2014c34784f710aa010c3568403080e103442984ff135e2b14767808d13e6110c42841798a8a00f443087e5036d054634784f71d0104be021896e822f040401440f185e20bcc01487a300860ff41868db681d3060c36283670835010e021806508f61ff4021857f049a171c01e80e901e2213436c846f08ea0afc23d868f00a62144419812f13362162074c04301e203a4237847508f60a2c08b8f2f04ee155c2e1863b196e2eb40bc8ed91469045e2ab85c30d1e0bc44df8150808711bc42980f1109a1b642378475057e11ec08b80430ee61e3c3d9803d1e56139c347805310a221543fe885b06e613cc277844d00de07c440c85b7001e0e2c1a28bcb151107c60b689710ba2268c127812e8087045c23780f1109a03a436c8475057e11ec42887fd10b6010c0f8885c8087014c42a86c50f9a010c74082d310c107c630185591d521e8c508411790b211bc23a8053007a216c08b898f10a221544308351125d045e01e86d9057e014c3c78f2b09ce284442e85af10aa214408b886083b3012c40640f181d20bdc17a80290d1e1e8c49e40e981d203c20dcc843116a05ce44b8ca11019058e7b5883282a32ee42d24117895603e61a885f71ca626645b540438956263c3f487cd0426010c15685fd0d9503c61b2885d01e226f442d40f181e20d940c1846f08ea11ec28f80f8820b201c025889081f3153401e884d0db20afc347805301f2045c082824d0d4e04be43087fd10aa214440c8ca10e25045e7408ced103104162c5868f0e821db479584e70dda189435585ab03b103e601e868f00a603e401e88610ffa215442885b709560a544c78e5306a2264435540f98a9a213436c82bf00a6093407c82671d021cac3c0885110c220cc5f58cc110a903e6430884f054a1ff442a88510b6e003c14a84ab01f2263c3f487cd1ca61b2c10a8213020903c6237885281d3058c3d1891681cb03a40c18b8510b2217407280f1025e045c431412f88ea334440c845910b60a1c28a812f1849045e3fe80f108ea334440c800f08b2216c2d883030c4e054442986930a4a1ab44198031049a04dc68f83430f4a1ebc0b987bb0e321d7c0ac81f102ee1f540dc811703ea1d3c3a8415188b2216c3138e911b0a1ee41a1876d1ec6349c42a40f190ae03c434885c7137e02bc4bd8819049a20cc2de8d1f0f5e1d7c3ea884d0dc23422078c85b0b5e215c07888190ba609c459a8d0881e3216c42b80f10f1e3424029868f10aa3334429846b07361494356812f909a3a04419824d0f3103c642b885b0a8e1e9c3ca8d1d0ade2a7c2fc8a790de604ac09783471066218c2928b5f00a6214c11a884d10aa05445d484a90919039642c885d01d2060c5c2884f04da09d422e8819109e151c3fe851f08b2216c37a886300a61a3c42a80e510a6054414a82390f4e1fa42b78a79068e03c40b184f70f46190429640f18d8e213407882150d9612c466a4295801e0a52072c47515b211641cd89b109fe3b3c70a83831ea20bf407288fb0cb214fa14ac7b308a909d642785d30e02215c37a891084db213c42c85af10b6116422e40e990b221742a3847903062e1414a827304ea09b44278819106616f452d8c67056621343f687010dea1b2c42b8863179234a425284f702c603a461342958ad2213c14a868f1e3115a66a182fb092914ce20684f300e2112a0edc59103b616321cdc16303c60e6a01cc0391ec51496349846b13b5145634781631c05144e32185d50cd1140620688f284571a3c11581e319e600a227bcb030f461b9a276c1010cba0ffc48f44d58a0a1352275c4ab141d07860f0802889c7253c4ee84e089bb19a43e4865089b709cc59a44d585e62cfa263c7a30dd912de34a863b0b822f742f289b51a89125e3418f30892314a476c843e836b04040da447f9b5235c43d1447d8c5a0dc2233c5c91a19117e08488f888b311d44b744559ba6113a229c5cd0d5111462ad800a85c30b844818cf8889f0dcc20687730f1e11344bb8071076d0bee23a8cd1173e005417d44238b3631d220dc44f084605be20d816e889f21dc19c80530fc9108e21180d310f1108e3028cc91725034e02986050c6a2e9c26b89b709aa034c3e7442193d218544ce8bdd0dae05144db441d8aea10ba20dc0531d81103e1088045045d0fe633a86790cfa2f5a1f7c69515a2172431d89bd058608fc27f87a304b6277458085611c4613821f0c18b18d1) (ReplayFast.packedGroup 6 0x66c176885c83bf156448c419b814a066c17982f100521e8c4e583fd0c820814187853d0a7e37340ef87b10b0d077e77d8ef3065e0fca0cdc0a50d8e066c6e086ed036b190401481df036a0a9c2c141b5820218fc029865b0cb206d429e853f08721eb20efc2a70b0d066e5ee80a50db21d5c35c82ab041a13fc28187a30c8635c40ff85290a5614bc1908669049a16ac116803f0336161c22385430551066e052805300ae1d8c35c82ab041a0d0c19881eb11ba22dc45488d5081a1a8a052c6c700ae066c02b805304821b1c78381df0fd21ae415582230dfa12a446786cb0bea02940f988dd05db156431a85ed0f420b4e2e78d0c83e71fa415586b900ae014c12084a90d961bf43638f07041a17ec2fe832900ae014c120820d07ae07cc17182d283e71d8c67089f7032a028c17640a58fd20aac35c805700a6090425486cb0bea077c37e88cf0d8e3c1c3b1820d03e623742fd832907ae0d8c1718ce113ee065405180a506f10d8e32086ed0a222f74174c8ab05d2235a194cda305a726f419488d705a61baa194c9bd11ae0ca43218b1705d222aa194c9bd11ae1ba4169c2e915d107ce3f482ab0d72015c029824109521b2c2fa81df0dfa233c3638f070ab207cc31a8f350bd609de1f483310b0d077e029805703be090645c86fd1161077e2b580570f2a1d8c3f486b905561b1c1068f0703be1bf425486cb0bea2e1431a81eb072207cc3748ddf192e2ba20f9c20d05561ae43b1863503d6014c1718da319c2078c1d3839d032209dc34082a483d717bc2f581910d022a9413f41df8d8e015c0cdcec31189030e3478043110618d43fc827680af1ae402b87e901861c040f9802b05561b2c5c285f50d1e010c3b1863504ee1fe442740c383e6010c42b4057805609040f9804312a21a3c0cd875700ae350c5ab816312d61f540ef84a91045015e10682ab0eae066c0f9868f094a0d8c16986c703e6010c120820d05561d5c0cd868f094a0d8c0f5805716ea1b2401587bd0d72088c312863b15ca0ca42ec85db0a0e0ed40cb8193049e030c11c84110e410d8e2358afd06fe1ab2194c24100561d5c10682230d863c24174c40d19710b4e0f980430d1e09f44a080bf0dd1015e25281f30d1e010c0cd802b0ec60b4c508863516861ba417180f519c206442858d030a120fa42f986870aca159c02b844485a712940f9819b00561d8c169427784ee1b9a169c68f0086284431a86e905c603d467081910bde0f541f48d03043d066e0cd8863048200ac3b187e90d720aac36380430d1e146c36585f5170a284431a86e905c603d467081910bda17bc2b283e900520eb41e08ea684ef1ba417180f519c214240c883e90bdd090602981f38336218a015c19b06ca00ac42a41ed999e3074096c38504b500ae0cd8863008600ac254885680571d5c15586b90336218c3f486cb0bea00ac2e68b350b06093462a402b83e61fa415586b90d96066c12088630d1e15ac3ab820d0446150c2ab855b0aba156401582d302c625ac0958277045607b411c840d057e2ffc41088a905d204b213bc27717cd0b4e23c847305530afc11c41f38fd20aac35c86cb0bea066c12088630d1e010c3ab820d0ba22bfc4d181f3049a396c4b5886f02563df42c1846b0a8608e42068e1e84830b4c0cdc6f5109e3cec0cd84750eae0aac106822319a20bec0b1896b045a04ac01f87f308ea173422986810d0609044ac41ed88b62f3c465894911a9058e11181631031077e0958137065220920cdcf3b03be066c01d8691044607b41548895137e170c2ab898b02650aa60f681df033600ec3ab82230ad6171c7bd806710060ef412a881e83db077c0cd803b0eae02bc155820d049a09c4139896b045a0ef4095804b07b2202a0efc19b0dea1b64363836310f600ec3ab82ab041a02bc640824d14ca20020cdc6f50fd21ae415586c703be0aa41d783dd10fe21ec365819b03da155c44142a983be1b643f486b905561b1c154851b12721b2c3798f59080e066c45f855703d90aa60ef875705520eec126827112d604ac1de885907b3170c2ab8a3512ae00244ad43bd85560834116896b04461f545e8871e877702bc0ef42a98b8e3dea0efc1df10a908c62e68f7a83bf077c42884070f3e150c0f6c407095621643f482ab0d721b2c2fa898f0b9a2aec2c041df8fd21ae415586c703be225c45a835903da1b2c0cdc5f70bfe18043b187570d720aac106879f18c215242b68ba903360aa43a641df8dea1b6435c82ab041a151411c82b9075e0eec448823103be3344237893884631d5c3d381370b6210b411843bb880e21421bfc24d165d0ca666885d304e2081c23c8d8a864f0c9c1944367877a0eec365436580a6218a186c3411da10c0e2a582b384261caa123c4bd016e13ec52c41f5916e12ac44c41d399ba009c198412f855604ba020c1d30bfe180439287290ea607d41598041197e1c32079c05f048d00c6235896f0a4a00c2046c41708d61a4c70a846301e6023217ec3730eb61d5c48581db089d0b6e2db89d518010b4e2e68bc8856b040448f42a58bda17c41f583ac852b2d240144071804e008c28e406f80e201bc47b428d85b6304a145c47513b50a1e2e18baa84eb1dbc1cc426d84da2cac24e84a107d200a2136c0b7126909ae2da87cd1509092e34a8bf11c01091e0db814918b2)) (q (ReplayFast.packedGroup 6 0x173474d85810c2e2572118c8510d2200ec363869310a63054347886311021bcc42b83731b1a0cbc118885886f30dcc507436586ea147429d4035897a00d21b1c5b90b7e209a104c66d1d4e0822077c0ef12c10d5e42b884f0e020c8e01e886084a3215442c885704a2206218ec8c1188a235a119c63504650a8e0f1835680a3014c13282b7042e26cc177823b169e03fc003800500a2091211dc2b705450786359863c813b042470d868504ca0c740ee809d06ea08ec0f0431d8d0a292465183e683c31a14651832303c20c721abcdc100510c6610385c908410b9e37489291d522c5a0c7ceeb162d063634b863517de368c37441278d2e0adc10b8c7d06ae2c5a049c14704c6081c2e787e7031e061c0598c311ece004c04983188167098c2e78147040e063c3f382cb12b2156c7278051002502a60d781a7016602a41d0801e822b049c08a86050da218cc302855f0bd6252c4ce41278c0a25b401e88cf0d9e25fc450899d0b9e1f4a08ac6050da200f45d2889b06a2235c2a2860512da211c15e8875146608340c684070d8a049c08a82070e5620b43d28a9c824f00f415e8875133a28cc0c686c5174a226c203860512da211c106835111ae15141ff8def15bd045601e82bd10ea2674519818d0d8a2e9444d84070c0a25b4423820d07620a8446b85af06a215142eb81270cda2394312879f0e5619fc3d987a50ece11f42c6858f0ae60db408a8139175223341738280824f0b3c4ce82bd0c0a18d46b8894b024d063601e88b882bf06340c7815f1bcd0cbe42987fd10a2215402584f109d50ca634a81508643133c624415189ee2c0c320815083131b7c311818885db0af43428d5d0c461b42056c0ad003d0ba63ed8db2848316e434f41f5848207d2154c2cd13a627ea13ec3ff07ca0bcc3d180290a7a0f4c646424b8b9e27a2120cd4d027601620fac05f1a9a050c71041eb8c7607720e3c5bb0d3d06e676284fb093905161318734827b16042c1835d027a05141bd801e814b27b430c8f3280af029402b811110bd066e08480fd1ba90446378886281fb0ff43e4866f16a2105461740e984462e5442b884f08be3c9206fc6950c8a0772052c0a500a6015c3f486b9055603a42fa86cb094a037c07e8111048210340cd81eb0551066e06a84690caa1922088c0fd01be1fa415586b901d217d436584a5014a014c02b86c7041a088c13e811109fe1e8c32182f103fe066c33781c7049a06e445c840d1155071e18d8e6105bd06e62d58679080617d43ab87a7045a00fc22283430afa15bc45285011165044607e80df08061fa415586b901d217d436584a5014a014c02b87630eae083413e8dc103121bb417182f313ee121c08888b8831337040c440fd81be1fa415586b901d217d436584a5014a014c36c80570d8e0afc48a84ff0dfe0f746e080fd0313190408b8c2e81fb029436c80df01aa0afa06fc7e905561ae407485f50d960294106827d01fa035435c820d01d206e411c86ff04fa02943f482ab0bea1b2c07e80530d8e037c1ee818906b21a540ee41898a9a15140fa8603112a12ac45940df8d72083407481b904721bfc13e8057014a1fa415585f50d9603f425287570312037c70281c71b821bb41798110838f3814363822309ce1e8c178819b03fe19bc2d5824b063e071c1f28e61003e093466d869f0fb21e34222857d054f3cac12dc85b0a8a2292125cc3b020e27b4572419b8f460bc41e686630a5614bc0cd40df910a15342a280df0c06220a0cdc1c7003e336c702844083131ae410681b90472150c37f80a50eae062428187a3137a1a5467b825b05e2170440e879b11050626052827d041a03a43f482ab0d7217d436580fd155d044601483fd0a7211dc17c8f251d7e08b44f6803f088a307c1e88188820b14ac24840fd894a014c31a863b0c82190c32a87a3005214f407e89ed022103a6052805300ae0834082819b0c76092c46b82a71972014c45c8641080e226c4d880e9139d092e0cd86410c8600a431d8105014a014c02b820d0dfe0ba407482f3110a092c65c89b105510ba605282ed139e0ba2176c19b0c82190c014863b020a175c05280530eae0aac363820d044609f465c8111052604040da812b15ba09341908207172906d632187a303690ba6029816885530904206887c854f0ba445c424b910a0ebc65c424191721bfc43f41f98cce19a42d0859f07fa07e469a816483d71bfc455419b820a029402b86b9041a09f406a819b014a077434a80d500a605a40f541f38dda368c4e583fd040a0c3c6e6853c83d7083465c885a83bb1ba457a86e68337014c0ee86ff10fe21f42068cb9047222142a38695137a066c44141dd80a622e4455840d197208e446b85470d2a26f4467819b8dce0b0c07a89dd0bc9041605280570556083408280df033606e602b885e833718d406a86b90ec607ac1c880530f2a1b1c37f887f10fa103411c85430bda064413f82e30dd21bb4263868309ce140c0ee848b06623aec252843f07b9037e06f88dc820b066c42e80a500a61b6402b87950ec61d5c35c82ab041a088c31a81eb0722090412586e9139e3cd426381f30d06139c2818d7103fe093419885290a56144c116843f04de0afc08281b90472122c2a284ab1129090617182f119c21e8c0c88c7b0dcd07ce31a8f35098e30ec1f2419b8446) (ReplayFast.packedGroup 6 0x12ac02a8c8f09ca0d4472987810f1a021c0218863114e1d64795408780aa323c02188631b1a214a042c0550086358203ac0550086218c3638075110201de23d808c80eb10ac08d80c3007621542038075010a210203ac0550086218c08d86c7018610ac01d8855080e03dc28f80190266202c413804b001e09542148ca10f021e2c426878d0e7e349c0438077147e01b403a80ef08c611843278d1509fa37d465a8028826710ac01d8855080e0212061c0c3015d042e0d286ae818704cc2af811b00aa10ac00c86c70c66171c48989210b3e04840618db51299030e319855f0216030a099c11b1906015208dc0550086218c37a842b00320bf4099855f0b960b6428789bf0d5220dc237863315ae05ec1b4811b0a62388c690832e8267015402188630dea04cc138884e82670bf402a804310c61bd436380670ba6220c44286b11b1a11bc31740ef8d0e118c23084fd0675030e00c85c712de11bc06180af0b3e16840fc8c7101de002419b816500461c446a8811b0a62127a077c46f19e20e047118947033e0c4418b84c30a79030e2af863312262b5c1728bf51b222532027c5570b86262c09940038146013c001873680ab1254061842b0032053c02a81530b9a354a02ac181092a030c676805302c6053c24a80c319da014c42b842b0032284431a86e901ea087c1f481790c122d0c3038055052e2df40778d6280ab1a242b385650396015465481c31e5d05e650883e307d2006431a86e919da17ac2f783c30ace06ec6de80ef0411053e24a814f0ff20d5a0a7c0c3092a33b40c08053029e058e5728b8504a1053e06180191a9e0d5a061c49503aa030c115814e8187030c24a817904ea0754505816300a621541cd884d19421ff20bcc0c303aa1254029885708561b1c0a9839b08e6093c38081a28187075c0ea8181092a014c42a840710ae12cc0bc80c307362c120bcc05310aa1adc00c854315ca1fe4508863509ce2c5c0bc82e70dd2079c4c085f50be61b2c1c88c3e8187125402988550d6e101c42b84b30e661cac3b287ed0f021c041cd884d05561b2c2fa8b851616030a0ebc1d50302125402988550d6e101c42b84b3108621041cd8e811e6d075642981d5030208d442b84b310b61cb442c41d590ae075424a85cd09b6358a0eac8330ffa060411a849500a6215442b81d70f021e34429805310aa101c79541818b8e060421581d5127e1252139cbf1162d075658d84948303060424a85c715b202bc239827303a906de01d85570216180c0db8ef3050d04ce00c89a30b8614d4099408d84e600643564031811a00c20f2c01916ad04860f2812083ab010c31d8537054a075210cc2191a4909fe171827e808b0114482432b85e61432192ca571e0d049e23284c681df099c0218019136631f409380ef13590ad633683fd07fe0ad401442699a0609a457e42fd80321e2217dc2fb0c6d07b600c81ec85f704b466742ed8b9a262a16dc21719390a9601380230a110a6634a89df1b461baa14bcab90a31056e397874302b50a56306835d04050a3e3ca878e84eb09c44744071864a0ecc13a807084d3184c30f424787da3742118c02500460e0c004816a811b0f3c61a808c83ab250419583e31c61070e10b89531a0e24020e0c4d914da29820dcc417183106de301842282ef09a4725413f80161102079c05f01e6338c02c408f804e1a346a3808e827b017c1348147036d01ae1ae806a81db006423a845281bb01844af40d180c2060c41a801e80bb017406e40cb8ace17c2038c3b306a901ae30b8588808f04ec0a240398bfa17ec3904035918a22ac6f984e900a622e2015cb9510bd006e17782ec80330c8c34788631e7608c434788630d661a4c4298c150d0a1a0c23a828f0032006c4f68603014a134c42e81c106e611042a6885502d2035c06884f10a7615043e1807107fa0a54740401b80320a3c11884750d1e1a4c342868301ca2d0c30484d30fd6110402e80d701a214ec2a083fd0caa33943e8851d07aa00240388b490361006601c828f106608c43498853182a1a3c431868106e600642c08583027a0d0c1ae835b0f4220642db801b10ba189c55387b30f7200ac3bb884d17761a042c0835d06b6006c2c184750d1e1a4c34886850d0601ac01a8dcd084e110473480d106c900d634786910d0a07240e180ed052e0bac26e401b8d261a443418681054a17b401a8df5037204fc19f4019807208c434080e50032006c49082e5003d006e60a88590b5e08c4072869310a60dcc147883308ea147c34788630c4a37d44f287b300ae21341238aa310aa05a45d88cd10081006623a868f0d261a1434186810036006426987eb08820d8460f80d701960344004811311e2371c14c836501ea14ea01cc28f1066147c11886c70d26214c60a868f10c616ac2e985cd0072216442a816900820bec440404189e20dcc2a28819026e1acc0b187fd001e0bf416d83df0f860754023834f068e08443d2874519aa01040bb428f846211d434788630d661a4c4298c150d061a04121828f10b203942a28b4306f216ac01c885502d213c46938acf0f1e18943ca8b7f1caa0e444ba849686f308c423a868f10c61b1c3da8880851f17344f6828e84631a4c429868f10c61a4401d885509e2214425586c7182a1a1434083730e5a0de41468859007e0d0c44082311066)))) (q (q (q (ReplayFast.packedGroup 6 0x216c795854d1cba131427388330f66293c3de886100e217f46e080850bb6064c426404f80a6215401d84770ffa006442f846910a605a428f80170efe013c3ec877100de216c2d98373156625dc1fd838d01061a7a037c7550d2a18ec037886103ba01c600c831310bd01be194801910be337c610803113f226ec30a82a1074a0fbc3e5404f8e1e1e74029803b08d205a4429851f10aa00bc42e86c10856006442f89690e361dac262885b0d2a0ca4426804f15a202443638c210062139c17184bb05422972027c03b0032217c017885d08d2214c4b484c510b618ec34a88610dfe07744274041947a1e8a01dc8570032217c38180cf1d8500c64fc8df91d0100be0178477006100be017803190ae006442f87031d862e94427402f805e206400c885f006216cc01d4031805e2064018803b90b6172402040318ffa006442f802f08d200c412f885300a6215401d886119be145c30582e1109a3a0442c86c50a8a140201dc4690032217c01783130063004c3fe88190032217c06f885b096a16cc34280310eda1f8472e869f106609345c38635040e039c6cb4031896a1a1400c885f01be216c2d9805302d2214c3fe88551e5614cc4bb84e70062397434f8833049a2e1c31a8b4303e500c604b8ba510c212d434280df10b60dcc00c885f0b66078440c87db0fbe242c4c98031052a21642a289e303b6056a018c7db1066015c042884c805f006442f816d006221642ac86350c0617b409085bf0086216c027869710a60dcc01d87fd0906003c54887df0fb228743c6838d005e0fd427381f31cad00ee027869710a600c442c863502da156430185ed0242010c42d801910be16fc029885508ee215c01d8ccc809f00c442c863502da156430185ed0242010c42d801910be16fc029804f10a605a403782350906299c01dc76d0fc200ea037c1dd0dce14ac72b404f806221642ac86030c6a0b9a021c6950bc901062af869505f500c600c885f006211a476186970c6a0b145f780eb0dd100f600c8ec310bd00c6029816910a6006442f85bb02da215401887fd08ee215c11a803b0fb21e34665859506d2157c66b812104663b0a01dc01910be1a7c7618b95060223aa018c8530032217c2dd805310aa01f454884830fbe1f6428f8a1d12161e34299802f09ce13bc31b885b0a8a0dcc0ed87e2805f014c0b488530b2a112434a80df199e0ca431b836901ea0b0c31c401982661ff40a788190076216c097806f10b215142d8803110c6014c021885510ae00f443081e1095200642358853046a05a41b98ccd07be003c3e1878f0f26055c07287a70f2a28742eb8a790916123453b836f073200bc08d4019807a21840f0806f0062218c02180530076216c42c8545025e00640278f6501ca063469d8853046a05a47408df680630c8c02780191e7600ec42d806f025e11d428f80e510b2053c40c85b102660a2c41987d110aa00c44298169008100c6018826880df00f4430806f10c63cec076812e80df00f4430804310ae014c42a84a903c215ac097842b0076216c0a7881902661ff400c800f0b6e17343558989049a214c0b4823506e633343c787930f2a2874245836f181201c42db800f06e633343c98a1d071a0dbc3cb873f1216153405c81db02ae0e5c0378527011100ee0b18857007a171c430803b0de605e4428886301ca18ec04741798abe215c1ab86f303da218a047c03d10c200ec42885c7029e006411b896f0aae2eb42f2846b178610dc0478ed882c70c8c01d845910a1054e1a3856e829f07940274133825e00645cf804f909e013c1ab412f90a200ec191412d8b8204b207cc3c31d9d03de17b82f50052190430280f9127a0fa407b85ee81f3181434085ed01ef0a2436840ef8d2e078c58c40eb80a6181431a823f05ce00a42b28a4b01d5039e1fe83ff1cde25744fd80e7020e277427c40d985e63cd2057c1471bad013e0278322811b0bc41798029060e1054646408b8d0a0772043c057151d021617784c70c8200a408084ed0a7a37342678077840a247a03ac26f16a5019e4c786791d3a10bc2188327069a01142aa855111a901961038e1680ab173c103839f1a19013e0218f1880770214027805500760bf4033403b80ee01540458075009e00ec42a84ab00ca099c02780af010d01964208845102e16f407c403b885600ec032883280ef0154027808b00ee11ec046885904460362046c05508f6013c28f842b0cfa0ae4097842b0cf2101461b8a3f1ce6201203bc04f00aa00644ed80ef10aa01dc04640ef885603ba045c055085611bc04580ef92de00ea045c055009e022a046c859080e0362045cc8f00ce21542038c8f085601dc045404f80aa006407b80550086218c37a884f00ea01540218863085600644d1804f007621542298d4f08f6214c27284f11e561e3c3c9898f12160ac4061808d03b2210a046c3730119030e422804b101d023653f85b71031013e02a808d009d01d600c807501de353c061411b8e1a1dea061c055023601d402188630dea030c21581b710aa12ac363862f110a305c278837306860a3208dc07505da015207bc46f08a503be03a85cd00ea180c215855900aa010c43186f50b02160c7798c0d0032268c42740c380ea015402188630dea0234027884e811b019402a407580aa01d4032808790b20214215803b10aa) (ReplayFast.packedGroup 6 0x183c2528dcd005601ec1af869e80f700644558099113501e600c802f1b460ff431a81dd0dc6035410389cb168618240838ebf0a7e02346e68065090100be01a8b9b0c6a077434186810116022406a8f35016e131c2738c3b0a0614140ff83e5063e01ec2f985eb16fe06ac2fa841510b60b2c66d80cd1d0201e42f1802f088101e600c824d0162014c36c8445057e01e41c3852306823b4403680971156238c44d89150133360446740978d3e1f6c3ec82390f1a112c12d407984de01e41c3830c80f718d42638f3518760f9412681ff063e140c27380b7006a2e6c05881dd0d06022406a80530db20cc404b8b43082a216c1658cdb1d02111415f80630b6601ea04bc24d03fe141427380b10db235c43348ebb011e14a42d58e81087e0afc031807b8d3e1f6c3ec82390f1a0a9a031c01910bd00d631a80530ab2180c06585eb006a01ec16980631e6a131c1f485051ae20cc404787d680c718d401a807b03ba018c2ac86030bd63c3437181f31de501ee01a85590c6a180c2f580cb00a6395c1fe833100f63ae401482f71e1901ee00c80350c6a180c0658e5707fa15642f5805307fe0cf41d680d502160e4405b86ed098e034c273852b0342026407b85ab0b9e217c36c82bf0162014c42a88eb0d3e1f6c3ec87950f1a122c4298a6706b100d601a812100c7032c31a860301da15642f5809700a60bbc16989b31e6a018c13b403580f600d408985590c6a180c2f580cb00a6215404c85ab0b82173c130869f0fb21e34429840d046a3caa04cc6030ab2160c0e983b880f7156431a86030bd6032c6cd80ab0ab218d430185eb1b36045408980cb0b9e00540908f351ae203646208e830cda33740d8830f0b0e01ec04f8ef308760262090c6350ab2180c2f58d9b1cae032a08ac1130ab218d430185eb0196014c1f482a506623be201ac5590c6a180c2f58d9b022a044c00c839100a621544558035081a042c46b8a67051e048208ac0cb0c0618d408a8e568243006402988551156103401a80b111c62e2c245410b8d2a19ac2e0810a8227156431a86030d2e0b9a065c60303bd02c6058817f00a61ad2058c0b110aa1adc43040b7824e0542058c0530672032c05b80b1123a2e840d78567022617cc55080ed0bc20ea404882fe8227014c19c80cb016e37d2058c0530672032c05b80b107561094089849b1bea15946e5892c8227014c19c80cb0162124c5a181128197014c19c80cb025a165c1d58120825b006402980cb084a0eac66184a0819700640298339123a032c14e854f034e243c661826c819700640298339019633ac00c80531bfa0e8c7458953097e1b52065c01900a60ce448e80cb075217a414f809119d5032e0298339025a128c24f890f035e032c20a854e825b00640298339123a04b419a8cc30da904b60d38199053a07bc0e685f10d0e2d62090cdcb07e215940d38f13039a0a6c6498944823b09cc14c411b881a214a08cc11d037903de2f588f107421fac00f40ed8ace34f2075c1830af62912073c5630cbd039634a8ad1025a26f206fc55b1355033e374894b1265031e31a86050da203dc3748923058e1a044a58b7e8173081c2e48b5080370af4177801b0dd61ba44b08be30cae2cb2057c2b7042e09241228263029902b634b818f0d2e327c15140a98caa195c30d89e7133a135c083831f145614f2053cb451c69028e103824a812f06b40d380a900520e7462680ac81230bac11e408f87fa0ffc014895d1b820bc40ff8f3e81131a540f5408580be07d43458e21059205da037c059138601ba041c10908ee0c84554895d13f60052040c27d12b901fe13180ae80df016409f404f8aae0f8409e8e12806318ec59b402180a62154017885d0d821b6400c885f0076147c23b84690ffa214c0b480310c4a013c3c6853300fe00840e8862b0f462abc42d40218f1a0f6c4b480210f8e18c42d9837300de164203fc85300a605a431285430a8e153442c885b0b821a542cf83690892139c373406f8e5604640ad8a910ec21f8a027c05302d2214c00987fd0a3e215400c885f0f4a1f643b8806f10b616cc1b9854d1cba18ac3148833149e21840388a910d3e20641268093040e216468e812b030a05541ef8c6f09e6020c1db4031807611a44298477005e217400c885f00621e4c3c6890b00de131442d40318076014c234816910a611dc3fe802f10ba215400c885f0a6600c4044804f018201fc4b4871b0ed6131442d863b06522134040886113ce337a040c0a30d8212c4157848f091a0e5c1ca84e70dda0b8c1408283042a084c0ca88f680ff014c0b488530ffa215400c885f0fb201bc42d8f2b0b662acc72e84c509ce20cc3dc8a4f10c201c4258869f1b820214040807f109a028c15780c68113014c0b488530ffa2154360801910be0e4c04487d900de216c2a68e5d098a20cc3d98a4f0f7a21842fd85d88113014c42a83930d82006442f89690f761dac262885b065221340448861095e17ec245848f03fa176427780a7032e06542a988f68113014c42a86c119be134462385f50d3a2162018c05302d2214c42a86c10032217c04489690f761c6c262885b0d2a18ec194884d0326023c4308c2100620244150827e811f064c36085fd055a176c0fe867b0a8e0a1442c8489158e19aa044c05302d2214c3fe88550d82006442f87d900de)) (q (ReplayFast.packedGroup 6 0x207a07dc0fb00c503f63ed898f120d03ee52780f78dca213a07ac34d068a060c390405382b61534203837300a6115c65284f31795013609b86c1080e151c34f83050fb6083c10887a7131e169c2b98c77080e12b402640c18bea279c2b8856f01820d2a05fc0bf00c5029e097812d0266029a06dc98f0f4e002442c885110ba20cc1a885470b72101c2198573045233ea069c615019f17042ab888905a9033644c8547112902fe43186f9109d02ae2dc8858812b1e9c4c782391cea259203cc4070f89014e1a2839706d60cb200cc019005e0064703890c803327e406685211066014c07d816f00f2018c0b180d9109a006462380db029a185410681c1019e16ac2a680f480f3014c2688c4680a7018c4fc80cd1066148406c809502c637e4360884d041a02fc0678ae50b6603d44fc80191bf226840f184010d2e105c02986cf14c207040e481c500f219b43218b1700521bac07e821b08da08c40558e4080a729545498053037204fc06940f58a0203da05fc0cd012a26f456880f50c761a544fc80191bf2268405f82c305f210044ee8ea7022629545498052812b27e406c810315ca3404740816f022a08e42018094822b1f6c42c8db310b5025606680210129040e0668c21054227e441980d90082040c426820d07de0d8c34f87db0eae0452081c6951286193427b40cd921a13446238063121a337c4fc890d13ce04f406c8883110e16e42a389f9106e3404432820d02de13446108103019a30a4280887c829b18540a640db8aae185406d414d8d2e105c623898703c6298426c81c9038a100406f866d0706190c58b8aed0051036e5f480da827f345c0bb40bf8d2a26f405f8ad0825313240a9410389a21b4c5498cde81af105c2348094819b04a406b80cd0206111209ec6f910c5047e2dc88d2820705345ed813e81ff01bc00f4053882e014a07ecd67155503a6084847706410096012824681b7170450b40a78d9e1b4c0e680db0ef204fa046ce1b1c1e002a039c375056900c6148884a8057081c0c6400981b200ac1268063074a002410385cf00e6218c19580750c2a185c16f82f1005200c40cd885680eb081c68687c9133d01ce0318eed0db200ac06c820700c620cc1d2824d00e6215c0748109011a3752039c6f700c500260048063074a00ac06c824d040e37540398863065601d418d82f10052190401e85211baa38cc4f389bb0cda0f2c0a7407380c60e94126800901b200ac1038dd5001b1bdc42b400980c6216441983a50056036400485c9001a215c074810900e6218c776808d933a0b4415e89e718460ffc1fb8ea71e0a029a039c3a501b2042403987a31b460ff4046853c801b216c03180d90a3e00c437b88630a4226ec056885110a608d4253872c80132164004885b0a8a018c2dc83a501b200ac126820701fa063c4ce82cf07ea0f241e58b371a56189400689f506e6214c09e885106a20e3c3b987710f4e25a44b28b250b1d03f601580d9040e018c41983a510c200c442b80e9021203f46d181108063218437e80628013018c1d2802b01b2093400480ff02060c2418a894f08ce2cdc4f382de8013018c01580d90012215c103803d0dee267401888628013018c01580d9049a057c0fd8161030e379c08f800902ae008c01381ef04ba138434c838082bf057c006806310b216e441983a5005603641268157040e03f40488029109a135407a8863032614f42bb83f507fe21444ce835110c20e3c02b87728327018c4d38eec82bf00ac06c824d040e057a0c7c20719de063630d89e7133a01d2076c22304ae03b205ec00b048602f40ce8426830b3404426418385662f520c0c1ff03d219b2019c007006505fe2e78207020227a448f417b8a9a0dcc33b4179840a07fc6e6801f0f46041c29d417786661d1a09ec417178d03ae2e78147140e03ac2c44135827a04d400f416d8da21b3c09a899c82d3104c3924163910e1c0c46140418d2a010437540358c8a1a5465d8035199d056e2a6862906e1055e1d2845f005501ce01582f103f6093464a83a4800316440ed815b000201ca027c5c5009d006e056801a82271a64089414f890a137a002c4850009001e2428006829b128442a413f893a215209ec4cd10a904d62658854826713d442a412f89822152096c41f10a904a620c8854824f29340da4121804e04d2082c3e30209045601587ca81d3094c074401b9a02006a041c2650105044e2b08e36821f1b04094409b88ee026a021c63b008502f62ae80bc821700bc43140bb8aae02ea07ccf4300f5027e78e809e81ef38ac04f40ed972a031a06dc49b10a9006600c832481b30064476402b803200aa069c019126d033e00c831c8197006460540c7803220b205bc01911b902ae00c8278813f006445540998032226a04bc019108d022e00c869a80f70064467407980321752029cce5088900be00c8053005e217a029c635018e18145d386d100a60b3c03c899c80a72e9c03d8605018e18d402980db05ae07140df80f90c2215945258dea80f718140638635140a1b4467c8c6d00f3033c1e28dbe805f00bc761407180320a4c46b403580a6157c31b80f50f4627740f38cd7021e0cdc1e3402f805e034c0388860805f006403c802f0112216c6d183fd0c6a077437182ef006a2e6c34080d50a461754333866f05ca17d45a1830b1d7e) (ReplayFast.packedGroup 6 0xd6006803511a203e437886ff012e234a01ac00d006a3bb40854035801a00c402c8e630082003402c80311cc61b844268833006a1bf44618069104900d600680311066016473186e1109a083429088df105e02b40068019006a027a02cc0310002019c34a863b0652039c2e48059011226f437382c301aa1e8c2828b01020a138a033c02b006220cc03387db06c61a7a034c7d5131a1fc2033c3290f4e015c03387f11035019e017832910e5013631d84668097041c03340018002006a022c00d1cc501062e486950c76081c47e866f07c61b9a01ec32b00e9006e006803c802f003424c400180c600044284011802e1c843bf870507f60d1c1b6838880032164048800100321484203802f002203bc0048e8100810046290802f106600ac20384c909562e1457287ab0032101c453835119d230b41128a6e80030034026801b012213240008011013215143788069008a1f6c0048db2808b1e9c4c7809506a629a44b284090c021b2409880450869004600684c905ba2a6403c800d11b2151428f87db0fbe1e9c3ab8095143a088453484070816102409b8131027204cc382871d0096204c008896707ea0e3a025c4070096284c3c183bf0189000626480a70132151437888af057e01a41b98d6d0f8a02543b9878f0f661f6c1c58b1506ee278c34f80e102e20002053c00d11ce31fc16e88d9115a151404a878f0f66299c36d81f6812b006404a40998de2236a048c063003200c42908833005e0ca431d80090122225406688670b72083428080d5111d0246018883300120ca40178521080e024400688df11a202d42bc887681231bfc04880978112220a048c8330a42101c0048329005e3a04089801900ae3b9411c407b8062018a033c2bb0121013646886f111a500c6088802b801a218200dc00d00610066058800d80360064526801b149e00644dd801900362e6c015807b0196036c04c8097016e101c00680c70036061409b8c5d0f4a2f4a015c0db001a206442c885d001216ec419804d10a1006e05480630032006c166800d01f61b643a5896d01ee261c25289e7057e334c130881910b2214407e81c68037018c00c89bb1066006c05c80190c2a029c0b78e8101b60024006802b01ee39144c384b701b212944ce82cf079e02ac06085ab0d3e1f6c3ec875704721ffc5ec8066818316040a58588815721cc40d826b10e100ae01580ab003500ae00d80b90c2a029c74080db0012003441288931186101c060401b803226ec06d8009001a006401580d910ae03ec00d802f1d0205bc067869517e20a644de863b05e614241f681250b561a7c3ed80d3019a08e2069c4a70fb6263c11c8bed18be2162067cdf115ca23ca015c02b01ee002400680cf11a620c444f81c7094e101c3ed80691c91033e37b802b81ee0064004800d117e209441f8893019e230c3028b2d0055033e2dd804c818309ac06788c0815702e430a80a701b6003406980aa81730064006897f174e1f4c4ce40ab81da1bdc4708831021a227c46d840704d5029e59680188057218c37b886d041a03b437b86bf117e209444985bb026e071c3ed87a7131e1d5c1fc8c61047208bc5ec8be5081e152463b841d0089003600c800d149a006400686150b9e33bc10380c0801b00ac0538a4f10a60064053800d001202ac206810b10c6006c044816f1d02010403140ab801a168a053c02b014e214c00680db0216103400c802b0012018c055801b1d0205bc0208299137a02e44c1404195ca0102055c863001b0034680800d149e00ac42980db01ae05bc031821d1d02002420682390fb602ac34f40d780322e6c00640a993760062015c019040e03dc053802b0c2a173c67780a9018318542c283cb188d02a600c85cf1142185416983190151029e154801880f3002434f402b81ee218c015800d801a018a015c019005626ec03c402b80320424015826f08e2269c6248e3480f3006406b80f701ca029c57280631096234c44f8069102a236c26480790f8a09640258db3025e102c3ed87a70eae030474786d681ef02b400c40a781ae039403184c915ca029c00486bd0d3e1f6c3d3898f10a2040c2fa80f68207263c00c8407047221647408d31094a241a054c019040e02a426e8cef03de0ffc4ce827b1c6901e6425889f00d2205403c88da81af035c081806282271f6c12041038032047407dc00d10c5036e00c816d0c3a279c09a8a2e81af035c42c8019023a218c03180fb01b6029a048c091063d036e35e80090482036c3ed40fb803218cc302846681ef214442c88330ffa012c64340c5818a12e2072cb9b003103662038b46806b1034182401980c6213c3818035017e311c2528615130e00bc07d80d90a42006420380e501ee215c42e89b70d82153413581c915be20641a18cac81ef03ec7408d0110ad0396072885a8033006442840e5806a02fc2ab80e4806b018c07b8063017e00bc01a80fb017e0364290801915ca040c740816f10a2101c0204103817e03bc01a8ae501f602fc06c86d900320afc6808e8102de010611c8114806b02fc72380bf0a42040c2038035065205bc07d8e8100823cbc34a80d90c762b441f7823f09ce27741b1869f0fb61f6411c878d17da2b1c2d44103817e0ca407d8e810db200640818e47057d040e00c8895017e00d444c832902de03ec06c830507de))) (q (q (ReplayFast.packedGroup 6 0x1c02880230231005e001801b0026003c023803f00b600d400b8b6501161484021800701c6013200bc00301de000c00d80bf002e003c0248035003d00fe01f8054803f11a400f400980560024189400181d6000202dc08d0001015e4ff800080ab02bc0004053811e0002023c0470001014616d8000809f0864000404d84760002024c1450001010e4d980008017002c00040418176000201fc6ef000100ee6318000806f34640004035970e0002016cb1d000100a60308000804b09240004021848a000200dc21700010056160800080270adc0004011828e0002007c2630001002601580010006014408840038022003c004826100563d3c084800f0012005442880310a4212ac203884d002601f4126802f015a00a401e881910a6217442d854d06e6010c158842f007e0d140be806d013e31bc10a802d0426056438681f10005005600980490075004e01580090026003601888510a4212ac2038363005e003442c885d06a2297c5b54013806200547a740098002004c004803701250026018803510b21484015800910a212ac203802f01122e143d5885a802700c402a801a801300040078009009e024a004c031004a00c4290800f049a00bc572800910b600ac42c85ad00ba1bf442b8e050026014c6e680210082214c3d2840d009a082c048404d800237345c38203003e03c4037815d0f45002600d80850001000e004898f0f2a01e45438095042a084c00140438f02263c0168090806f00042e2807e801f003c0154029800217040218037005212dc3f78141024627b430b80dc80930004132847701e500e637885bf106100a600080370b82155c01440378002170405d807f028e02cc02d89ec80531a540218165004604840478710801f0c4c088800f01123d3a012c0010316013200ec0010aae31e200ac00108ee017c1328109013a02840fa8014801f003c01540198b6601c2007c31300020094049803d10b600040128093006200bc29080371e9e147c00c885d0d3e1f7c3ec8715143a242c3c6815b0ffa20640078852803300c47a78037004a00bc290801d0d3e1f6c3ec898f0fd221343fe885110ba12ac203842f086215341a28049014e006401c8028806f00040128093006200bc7a7808310ba1a7c2a68036801f14cc00740258626132442d869f006200bc5c280251e9e015c57280378fbe1f643f0890b006d01760568030806f1e34018802f0a4202b406c885d0122214c4268215006d015e018869f000201541038263005e2b9429087db0fbe1f643d3890b0f1a21644b1812b1c8205542c786251a6e015c7b38dc111f6139c06c859480af000469b816a80ab000410382630212117c0408a22804b216c02a8df10d3e000402a8df10dfa00c40178ae5170a14843ed87df0fb21e9c3f487bd12161e3442b8e050106213442c8ded06860094429840d0132024410a87fd10ba20640208dd3021e3014252853311ea0d241578064804b00040418e050d2e13fc2348057158a090c22180251b45015e27f846911f62a2c562405589921a7c00080310dfa00bc3ed87a710ae3814041801300a6373402040538002098c1648201169a2614736404180423144788403d8b6616fc414401d8002105c2348243084e0074164814913da081406f81cf1c3638f44af80bd01a2367c21e8a25022e14ea014c2ad00c9007e00081430276373407f400984460006004806300560c4c031802b006a01ec044804100f620cc00f800110b6148406c80290b661a7c3ed87df0fb21f843e6890b0f1a0844429803790a2014c40c4029805e2172000c01f006a010403d8833005e148400085cf00aa3a040148057006e05cc0394029840e117c137819b1b45007e01a851f008201ec0178521007a217400f885b0a9a16cc34f87df0fb21c5450e890b0f1a214c20683771e5613cc3fe8819001f0dcc007401f807a00d4000804100f620cc0148e81003e21c40438828803f11dc70280a508fe03a40bc89cb021200bc42e85210a9a368c18f82a106fa007c57781270dda14a4220803f045a1d5408d8090807b00d4000804100f620cc0178521007a217402a803710b5015605185cf05de05440bf8dfd0d0a01d40c48054806f3a0402e840d10d200dc402405d8f9a017201ec2070b9e3814052803c80e721c42a688670136025a02bc8731132030c5b64041815a01ea01bc0570fb63972014c0410052005401b400f8fc6003c0ac81750b2500de08080e900ee00da014c4770082042407480151bfa00dc3508619040a01cc014409b8b6621c202ec7db13b100de6e6810901d237f400f809b006e0172000c00100c5006600c80f4814f00640c1409f803205ea04cc01906050036006877480e300340384097803233ea04ac0191885024600c872a80f3006411c4069801a2342033c0190bb5019600c86ca80b30034417400190b2000401ac00d1d8500060008011862600aa000c031000200d4419802b015a216c174801900b200bc5c2885b0a8a16b4290851f0f4e1fa402b89631bda019411c840d115221a400880411009019600c8131027200bc5c285210422089c365836709621c84094870480b300bc5c2885b05d21e9c54f8818802300642d687a712c604c43de810f0b4e1fa453c8e5d00b21f7c1088227143a004425886ca80b31d5c65c8b3d02d1010603280e91bf9) (ReplayFast.packedGroup 3 0x14bc02589ed1ae10016018802f00060bbc02880430a420034004801f0192038c58489ed000a001c02981810366002c01d401f8026006c18f86a1040a2c9c08c802500522e0a000c0110b9e000403589ed005200da00bc329008900360158111001a000c007c3290dc20112006c017001e003200bc6ff109e003c088802f15ca2e14001801b00260bbc0288d41004a00a400182ef00a206440218009005e0984290869f1e9e005c31286ed098e14140d48032802f1f6c3de806710b9003e00b81110626000c004801b0026003c0218ead0041005e18980030036004c0078047009200d401f805b002e0444290804305de)) (q (ReplayFast.packedGroup 2 0x7400880410002015c4ac8617002a00dc756800b01ce059a005c003001600360038003001e0014378811e800f001c01e8004800f001c001802d00320012005c02d017d001e264800580560c4c001803105de01440218013001a002400d802f015a0014756804f004a00ec53181190dda009c0ff86a1054a) (q (ReplayFast.packedGroup 1 0x4001802d0b7e0162004c001000a16e40344001800e000c0008017022100060008007000a000c37080388003001c00285ab0012000c00d800d0aae) (ReplayFast.packedGroup 0 0xc6001c0018001002e00c2000c009000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2439041 : (runProg 6 (evenMask 217) (s2439041,get4 s2439041 0) p2439041).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  intro h27 h44 h56 h58 h59 h64 h91 h100 h120 h122 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u36 := (R (R (R Z4065 u27 27) u91 91) u100 100)
  have good : Claims4 f s2439041 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4019,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1200,(R (R Z2059 u72 72) u100 100),Z2771⟩,⟨⟨Z533,Z4094,Z533,Z533⟩,Z1451,(R Z2273 u100 100),(R u121 Z2936 121)⟩,⟨Z775,(R Z1586 u91 91),Z2415,(R u64 Z3280 64)⟩,⟨Z989,(R (R Z1794 u67 67) u100 100),(R Z2588 u122 122),Z3707⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4038,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R Z1263 u91 91),(R u121 Z2104 121),Z2797⟩,⟨⟨Z579,Z4123,Z579,Z579⟩,Z1481,(R Z2327 u125 125),Z3086⟩,⟨(R u65 Z830 65),(R Z1638 u128 128),(R u64 Z2443 64),Z3372⟩,⟨Z1034,Z1884,Z2642,Z3756⟩⟩,⟨⟨⟨Z424,Z4056,Z424,Z424⟩,Z1312,(R Z2166 u122 122),(R u120 Z2840 120)⟩,⟨⟨Z633,Z4141,Z633,Z633⟩,Z1513,Z2358,(R u57 Z3122 57)⟩,⟨Z880,Z1687,(R Z2487 u128 128),Z3456⟩,⟨(R u70 Z1093 70),(R u70 Z1935 70),(R u120 Z2674 120),Z3806⟩⟩,⟨⟨⟨Z466,(R (R Z4075 u27 27) u91 91),Z466,Z466⟩,Z1395,Z2219,(R u120 Z2898 120)⟩,⟨⟨(R u7 Z704 7),Z4161,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1533,Z2378,Z3255⟩,⟨Z931,(R (R Z1742 u66 66) u100 100),(R u121 Z2528 121),Z3589⟩,⟨(R u71 Z1144 71),(R u71 Z1991 71),Z2729,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4024,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1210 u72 72),(R u57 Z2072 57),(R u120 Z2783 120)⟩,⟨⟨(R Z552 u44 44),Z4099,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1456,Z2291,(R u121 Z2943 121)⟩,⟨Z784,Z1616,Z2420,Z3319⟩,⟨Z1000,(R (R u36 Z1820 36) u44 44),(R Z2593 u122 122),Z3713⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4042,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1277,Z2112,Z2818⟩,⟨⟨Z609,Z4127,Z609,Z609⟩,Z1487,Z2332,(R (R Z3099 u122 122) u128 128)⟩,⟨Z840,(R u1 Z1650 1),Z2463,Z3378⟩,⟨Z1041,Z1892,Z2646,Z3778⟩⟩,⟨⟨⟨Z434,Z4061,Z434,Z434⟩,(R Z1320 u122 122),(R (R Z2191 u44 44) u59 59),Z2846⟩,⟨⟨(R u70 Z661 70),Z4146,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1518,Z2362,(R u64 Z3172 64)⟩,⟨Z889,Z1699,(R u57 Z2496 57),Z3512⟩,⟨(R u70 Z1100 70),(R u70 Z1944 70),(R u120 Z2680 120),Z3830⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4080,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1415,Z2250,(R (R u120 Z2907 120) u128 128)⟩,⟨(R u71 Z721 71),Z1550,Z2383,(R (R Z3259 u125 125) u128 128)⟩,⟨(R (R Z949 u67 67) u91 91),Z1746,Z2537,Z3613⟩,⟨(R u71 Z1152 71),(R u71 Z1999 71),Z2742,Z3874⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4029,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u57 Z1226 57),(R u57 Z2080 57),Z2787⟩,⟨⟨Z563,Z4114,Z563,Z563⟩,Z1465,Z2304,(R u121 Z3027 121)⟩,⟨(R Z791 u72 72),Z1624,Z2425,Z3328⟩,⟨Z1004,Z1852,(R Z2618 u59 59),Z3719⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4047,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1294 u58 58),(R (R Z2140 u44 44) u58 58),(R Z2831 u56 56)⟩,⟨⟨Z616,Z4132,Z616,Z616⟩,Z1492,Z2339,(R (R Z3104 u122 122) u128 128)⟩,⟨Z854,(R u65 Z1673 65),Z2472,Z3386⟩,⟨(R Z1051 u69 69),Z1905,Z2651,Z3784⟩⟩,⟨⟨⟨Z450,(R (R Z4066 u27 27) u91 91),Z450,Z450⟩,Z1387,Z2197,Z2858⟩,⟨⟨(R u70 Z670 70),Z4151,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1523,Z2367,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨(R Z896 u66 66),(R u36 Z1707 36),(R u57 Z2503 57),Z3546⟩,⟨Z1110,(R u70 Z1950 70),Z2688,Z3839⟩⟩,⟨⟨⟨Z481,Z4084,Z481,Z481⟩,Z1419,Z2256,(R (R u120 Z2911 120) u128 128)⟩,⟨(R u71 Z729 71),Z1569,Z2394,(R u64 Z3265 64)⟩,⟨Z959,(R u36 Z1752 36),(R Z2563 u58 58),Z3652⟩,⟨Z1158,(R u71 Z2004 71),(R Z2751 u125 125),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),(R (R Z4033 u27 27) u91 91),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u121 Z1251 121),(R u121 Z2096 121),(R u120 Z2792 120)⟩,⟨⟨Z574,Z4118,Z574,Z574⟩,(R Z1477 u125 125),Z2317,(R u121 Z3039 121)⟩,⟨(R u1 Z806 1),Z1634,Z2431,Z3339⟩,⟨(R Z1025 u5 5),(R Z1875 u5 5),Z2629,Z3733⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4052,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1300,Z2154,(R u120 Z2836 120)⟩,⟨⟨Z625,Z4137,Z625,Z625⟩,Z1509,Z2353,(R u57 Z3112 57)⟩,⟨Z863,(R u65 Z1681 65),(R Z2482 u128 128),Z3427⟩,⟨(R u6 Z1060 6),(R u6 Z1920 6),(R u36 Z2661 36),Z3791⟩⟩,⟨⟨⟨Z457,(R (R Z4070 u27 27) u91 91),Z457,Z457⟩,Z1391,Z2203,(R u120 Z2891 120)⟩,⟨⟨(R u70 Z677 70),Z4156,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1529,Z2372,Z3211⟩,⟨Z905,Z1725,(R u121 Z2519 121),Z3566⟩,⟨(R u7 Z1124 7),(R u7 Z1968 7),Z2721,Z3858⟩⟩,⟨⟨⟨(R (R Z525 u67 67) u91 91),Z4089,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,(R Z1424 u91 91),Z2265,(R u57 Z2926 57)⟩,⟨Z751,(R Z1581 u91 91),Z2411,(R u64 Z3271 64)⟩,⟨Z979,Z1783,Z2573,Z3661⟩,⟨(R u120 Z1193 120),(R u36 Z2022 36),Z2760,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4021,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u120 Z1202 120),Z2064,(R u120 Z2780 120)⟩,⟨⟨Z535,Z4095,Z535,Z535⟩,Z1452,(R Z2274 u100 100),(R u121 Z2937 121)⟩,⟨Z777,Z1587,Z2416,(R u64 Z3283 64)⟩,⟨Z992,(R (R Z1795 u67 67) u100 100),(R Z2589 u122 122),Z3708⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4039,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1269,(R u121 Z2106 121),Z2804⟩,⟨⟨Z590,Z4124,Z590,Z590⟩,Z1482,(R Z2328 u125 125),Z3087⟩,⟨(R u65 Z832 65),(R Z1639 u128 128),(R u64 Z2449 64),Z3373⟩,⟨Z1035,Z1886,Z2643,Z3763⟩⟩,⟨⟨⟨Z425,Z4057,Z425,Z425⟩,(R Z1317 u122 122),(R Z2167 u122 122),(R u120 Z2841 120)⟩,⟨⟨(R u6 Z651 6),Z4142,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1514,Z2359,(R u57 Z3123 57)⟩,⟨Z882,Z1693,Z2488,Z3501⟩,⟨(R u70 Z1095 70),(R u70 Z1938 70),Z2675,Z3818⟩⟩,⟨⟨⟨(R Z468 u66 66),(R (R Z4076 u27 27) u91 91),(R Z468 u66 66),(R Z468 u66 66)⟩,Z1412,Z2220,(R u120 Z2901 120)⟩,⟨⟨(R u71 Z714 71),Z4165,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1534,Z2380,Z3256⟩,⟨Z937,(R (R Z1743 u66 66) u100 100),(R u121 Z2529 121),Z3591⟩,⟨(R u71 Z1146 71),(R u71 Z1993 71),Z2730,Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4025,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1216,(R u57 Z2074 57),Z2784⟩,⟨⟨(R Z553 u44 44),Z4100,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1457,Z2297,(R u121 Z2944 121)⟩,⟨(R Z786 u72 72),Z1618,Z2421,Z3320⟩,⟨Z1001,(R (R u36 Z1823 36) u44 44),Z2594,Z3715⟩⟩,⟨⟨⟨Z368,Z4043,Z368,Z368⟩,(R Z1291 u58 58),Z2117,Z2819⟩,⟨⟨Z610,Z4129,Z610,Z610⟩,Z1488,Z2335,(R (R Z3100 u122 122) u128 128)⟩,⟨Z845,(R u1 Z1653 1),Z2466,Z3380⟩,⟨Z1043,Z1895,Z2647,Z3780⟩⟩,⟨⟨⟨Z437,Z4062,Z437,Z437⟩,(R Z1321 u122 122),(R (R Z2193 u44 44) u59 59),Z2847⟩,⟨⟨(R u70 Z664 70),Z4147,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1519,Z2363,(R Z3183 u58 58)⟩,⟨(R Z892 u66 66),Z1701,(R u57 Z2497 57),Z3515⟩,⟨(R u70 Z1102 70),(R u70 Z1946 70),Z2682,Z3833⟩⟩,⟨⟨⟨(R Z473 u66 66),Z4081,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1416,Z2252,(R u120 Z2908 120)⟩,⟨(R u71 Z723 71),Z1562,Z2385,(R (R Z3260 u125 125) u128 128)⟩,⟨(R (R Z950 u67 67) u91 91),(R u36 Z1748 36),Z2541,Z3620⟩,⟨(R u71 Z1153 71),(R u71 Z2000 71),(R Z2747 u125 125),Z3875⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z4030,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,(R u57 Z1234 57),(R u57 Z2081 57),Z2788⟩,⟨⟨Z564,Z4115,Z564,Z564⟩,Z1466,Z2306,(R u121 Z3028 121)⟩,⟨Z792,Z1625,Z2427,Z3331⟩,⟨Z1013,Z1860,(R Z2619 u59 59),Z3721⟩⟩,⟨⟨⟨(R u65 Z399 65),(R (R Z4048 u27 27) u91 91),(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1295 u58 58),(R (R Z2141 u44 44) u58 58),(R u120 Z2833 120)⟩,⟨⟨Z618,Z4133,Z618,Z618⟩,Z1494,Z2341,(R u57 Z3106 57)⟩,⟨Z856,(R u65 Z1675 65),Z2474,Z3388⟩,⟨(R Z1053 u69 69),(R u6 Z1912 6),(R u36 Z2655 36),Z3786⟩⟩,⟨⟨⟨Z451,(R (R Z4067 u27 27) u91 91),Z451,Z451⟩,Z1388,Z2198,(R u120 Z2886 120)⟩,⟨⟨(R u70 Z673 70),Z4152,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1525,Z2368,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨(R Z897 u66 66),Z1710,(R u57 Z2505 57),Z3550⟩,⟨(R u7 Z1116 7),(R u70 Z1951 70),(R u120 Z2691 120),Z3840⟩⟩,⟨⟨⟨(R (R Z495 u3 3) u27 27),Z4085,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,Z1420,Z2259,(R u57 Z2923 57)⟩,⟨(R u71 Z730 71),Z1570,Z2395,(R u64 Z3267 64)⟩,⟨Z975,(R u36 Z1754 36),(R Z2565 u58 58),Z3653⟩,⟨Z1163,Z2005,(R Z2752 u125 125),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4034,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u121 Z1252 121),(R u121 Z2098 121),(R u120 Z2793 120)⟩,⟨⟨Z575,Z4120,Z575,Z575⟩,(R Z1478 u125 125),(R Z2323 u125 125),(R Z3050 u91 91)⟩,⟨(R u65 Z821 65),(R Z1635 u128 128),Z2433,Z3341⟩,⟨(R Z1027 u5 5),Z1880,Z2630,Z3735⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4053,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1301,Z2158,(R u120 Z2837 120)⟩,⟨⟨(R Z627 u69 69),Z4138,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1510,Z2355,(R u57 Z3116 57)⟩,⟨Z873,(R u65 Z1682 65),(R Z2484 u128 128),Z3433⟩,⟨(R u70 Z1086 70),(R u6 Z1923 6),Z2662,Z3801⟩⟩,⟨⟨⟨Z459,(R (R Z4071 u27 27) u91 91),Z459,Z459⟩,Z1392,Z2214,(R u120 Z2892 120)⟩,⟨⟨(R u70 Z679 70),Z4157,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1530,Z2374,(R u64 Z3219 64)⟩,⟨(R (R Z919 u3 3) u27 27),Z1727,(R u121 Z2522 121),Z3568⟩,⟨(R u7 Z1129 7),(R u7 Z1977 7),Z2722,Z3859⟩⟩,⟨⟨⟨(R (R Z526 u67 67) u91 91),Z4091,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,(R Z1425 u91 91),Z2268,(R u57 Z2927 57)⟩,⟨Z758,(R Z1582 u91 91),Z2412,(R u64 Z3274 64)⟩,⟨Z982,Z1784,Z2577,Z3665⟩,⟨Z1194,(R (R Z2035 u8 8) u56 56),Z2761,Z4015⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4022,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u120 Z1204 120),(R u57 Z2067 57),(R u120 Z2781 120)⟩,⟨⟨(R Z550 u44 44),Z4096,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1453,Z2276,(R u121 Z2938 121)⟩,⟨Z778,Z1614,Z2418,Z3317⟩,⟨Z998,(R (R Z1796 u67 67) u100 100),(R Z2591 u122 122),Z3710⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4040,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1272,(R u121 Z2107 121),Z2806⟩,⟨⟨Z596,Z4125,Z596,Z596⟩,Z1485,Z2329,Z3088⟩,⟨(R u65 Z834 65),(R u1 Z1647 1),Z2450,Z3375⟩,⟨Z1037,Z1889,Z2644,Z3775⟩⟩,⟨⟨⟨Z431,Z4058,Z431,Z431⟩,(R Z1318 u122 122),(R Z2168 u122 122),Z2843⟩,⟨⟨(R u6 Z653 6),Z4144,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1516,Z2360,(R u57 Z3124 57)⟩,⟨Z884,(R u36 Z1695 36),(R u57 Z2490 57),Z3508⟩,⟨(R u70 Z1097 70),(R u70 Z1940 70),Z2677,Z3823⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4077,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1413,Z2221,(R u120 Z2904 120)⟩,⟨⟨(R u71 Z717 71),Z4166,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1538,Z2381,Z3257⟩,⟨(R (R Z945 u67 67) u91 91),(R Z1744 u66 66),(R u121 Z2531 121),Z3593⟩,⟨(R u71 Z1148 71),(R u71 Z1994 71),Z2733,Z3868⟩⟩⟩,⟨⟨⟨⟨Z141,Z4026,Z141,Z141⟩,(R u57 Z1223 57),(R u57 Z2076 57),Z2785⟩,⟨⟨Z556,Z4101,Z556,Z556⟩,Z1460,Z2299,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨(R Z787 u72 72),Z1619,Z2422,Z3321⟩,⟨Z1002,(R (R u36 Z1824 36) u44 44),(R Z2615 u59 59),Z3716⟩⟩,⟨⟨⟨(R u1 Z382 1),Z4045,(R u1 Z382 1),(R u1 Z382 1)⟩,(R Z1292 u58 58),Z2126,Z2823⟩,⟨⟨Z612,Z4130,Z612,Z612⟩,Z1490,Z2336,(R (R Z3101 u122 122) u128 128)⟩,⟨Z847,Z1661,Z2468,Z3384⟩,⟨Z1045,(R Z1900 u69 69),Z2649,Z3782⟩⟩,⟨⟨⟨Z440,(R (R Z4063 u27 27) u91 91),Z440,Z440⟩,Z1375,(R (R Z2194 u44 44) u59 59),Z2849⟩,⟨⟨(R u70 Z667 70),Z4148,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1520,Z2365,Z3204⟩,⟨(R Z894 u66 66),(R u36 Z1704 36),(R u57 Z2499 57),Z3517⟩,⟨(R u70 Z1103 70),(R u70 Z1947 70),(R u120 Z2684 120),Z3835⟩⟩,⟨⟨⟨Z474,Z4082,Z474,Z474⟩,Z1417,Z2253,(R (R u120 Z2909 120) u128 128)⟩,⟨(R u71 Z726 71),Z1563,Z2388,(R (R Z3261 u125 125) u128 128)⟩,⟨Z951,(R u36 Z1749 36),Z2548,Z3629⟩,⟨(R u71 Z1155 71),(R u71 Z2002 71),(R Z2748 u125 125),Z3876⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z4031,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,(R u57 Z1235 57),(R u57 Z2083 57),(R u120 Z2790 120)⟩,⟨⟨Z566,Z4116,Z566,Z566⟩,Z1468,Z2313,(R u121 Z3036 121)⟩,⟨(R u1 Z795 1),Z1627,Z2429,Z3335⟩,⟨Z1019,Z1866,Z2625,Z3722⟩⟩,⟨⟨⟨(R u65 Z403 65),Z4049,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1296,(R (R Z2143 u44 44) u58 58),(R u120 Z2834 120)⟩,⟨⟨Z619,Z4134,Z619,Z619⟩,Z1500,Z2342,(R u57 Z3110 57)⟩,⟨Z858,(R u65 Z1676 65),Z2476,Z3390⟩,⟨(R Z1054 u69 69),(R u6 Z1914 6),Z2656,Z3787⟩⟩,⟨⟨⟨Z453,(R (R Z4068 u27 27) u91 91),Z453,Z453⟩,Z1389,Z2201,(R u120 Z2888 120)⟩,⟨⟨(R u70 Z674 70),Z4153,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1526,Z2369,(R (R Z3209 u122 122) u125 125)⟩,⟨Z898,(R Z1718 u2 2),(R u57 Z2506 57),Z3563⟩,⟨(R u7 Z1120 7),Z1952,(R Z2697 u100 100),Z3841⟩⟩,⟨⟨⟨(R (R Z521 u67 67) u91 91),Z4087,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,Z1421,Z2261,(R u57 Z2924 57)⟩,⟨(R u71 Z732 71),Z1575,Z2409,(R u64 Z3268 64)⟩,⟨Z976,Z1760,(R Z2567 u58 58),Z3656⟩,⟨(R (R Z1187 u8 8) u56 56),Z2011,Z2753,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4035,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u121 Z1260 121),(R u121 Z2100 121),(R u120 Z2794 120)⟩,⟨⟨Z576,Z4121,Z576,Z576⟩,(R Z1479 u125 125),(R Z2325 u125 125),Z3052⟩,⟨(R u65 Z824 65),(R Z1636 u128 128),Z2434,Z3351⟩,⟨Z1031,Z1881,Z2639,Z3746⟩⟩,⟨⟨⟨Z417,Z4054,Z417,Z417⟩,Z1303,Z2161,(R u120 Z2838 120)⟩,⟨⟨(R Z628 u69 69),Z4139,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1511,Z2356,(R u57 Z3117 57)⟩,⟨Z875,(R u65 Z1684 65),(R Z2485 u128 128),Z3437⟩,⟨(R u70 Z1089 70),(R u6 Z1924 6),(R u36 Z2663 36),Z3803⟩⟩,⟨⟨⟨Z460,(R (R Z4072 u27 27) u91 91),Z460,Z460⟩,Z1393,Z2217,(R u120 Z2895 120)⟩,⟨⟨Z682,Z4159,Z682,Z682⟩,Z1531,Z2376,(R Z3237 u59 59)⟩,⟨Z925,Z1736,(R u121 Z2523 121),Z3569⟩,⟨(R u71 Z1139 71),(R u7 Z1978 7),Z2723,Z3861⟩⟩,⟨⟨⟨Z527,Z4092,Z527,Z527⟩,Z1428,(R Z2270 u100 100),(R u57 Z2928 57)⟩,⟨Z769,(R Z1583 u91 91),Z2413,(R u64 Z3276 64)⟩,⟨Z986,Z1786,Z2579,Z3690⟩,⟨(R u120 Z1196 120),(R u120 Z2045 120),Z2762,(R (R Z4017 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4023,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u120 Z1207 120),(R u57 Z2070 57),(R u120 Z2782 120)⟩,⟨⟨(R Z551 u44 44),Z4097,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1454,Z2283,(R u121 Z2942 121)⟩,⟨Z781,Z1615,Z2419,Z3318⟩,⟨Z999,(R (R Z1797 u67 67) u100 100),(R Z2592 u122 122),Z3712⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4041,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1274,(R u121 Z2109 121),Z2817⟩,⟨⟨Z599,Z4126,Z599,Z599⟩,Z1486,Z2330,Z3098⟩,⟨(R u65 Z837 65),(R u1 Z1649 1),(R u64 Z2455 64),Z3376⟩,⟨Z1039,Z1890,Z2645,Z3776⟩⟩,⟨⟨⟨Z433,Z4060,Z433,Z433⟩,(R Z1319 u122 122),(R Z2169 u122 122),Z2845⟩,⟨⟨Z656,Z4145,Z656,Z656⟩,Z1517,Z2361,Z3158⟩,⟨Z886,(R u36 Z1696 36),(R u57 Z2493 57),Z3509⟩,⟨(R u70 Z1099 70),(R u70 Z1941 70),(R u120 Z2678 120),Z3824⟩⟩,⟨⟨⟨(R Z471 u66 66),Z4079,(R Z471 u66 66),(R Z471 u66 66)⟩,Z1414,Z2222,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R u71 Z720 71),Z4167,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1549,Z2382,(R (R Z3258 u125 125) u128 128)⟩,⟨(R (R Z948 u67 67) u91 91),(R (R Z1745 u66 66) u100 100),(R u121 Z2532 121),Z3596⟩,⟨(R u71 Z1150 71),(R u71 Z1997 71),Z2736,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),Z4027,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u57 Z1225 57),(R u57 Z2078 57),Z2786⟩,⟨⟨Z559,Z4113,Z559,Z559⟩,Z1462,Z2301,(R u121 Z3026 121)⟩,⟨(R Z789 u72 72),Z1621,Z2424,Z3323⟩,⟨Z1003,(R (R u36 Z1825 36) u44 44),(R Z2616 u59 59),Z3718⟩⟩,⟨⟨⟨(R u1 Z385 1),Z4046,(R u1 Z385 1),(R u1 Z385 1)⟩,(R Z1293 u58 58),(R (R Z2138 u44 44) u58 58),(R Z2830 u56 56)⟩,⟨⟨Z613,Z4131,Z613,Z613⟩,Z1491,Z2337,(R Z3102 u122 122)⟩,⟨Z849,(R u65 Z1670 65),Z2470,Z3385⟩,⟨Z1048,(R Z1901 u69 69),(R u36 Z2650 36),Z3783⟩⟩,⟨⟨⟨(R Z442 u2 2),(R (R Z4064 u27 27) u91 91),(R Z442 u2 2),(R Z442 u2 2)⟩,Z1386,(R (R Z2195 u44 44) u59 59),Z2850⟩,⟨⟨(R u70 Z668 70),Z4150,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1522,Z2366,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨(R Z895 u66 66),(R u36 Z1705 36),(R u57 Z2502 57),Z3519⟩,⟨Z1105,(R u70 Z1949 70),(R u120 Z2686 120),Z3837⟩⟩,⟨⟨⟨Z478,Z4083,Z478,Z478⟩,Z1418,Z2255,(R (R u120 Z2910 120) u128 128)⟩,⟨(R u71 Z727 71),Z1564,Z2393,(R Z3263 u125 125)⟩,⟨Z954,(R u36 Z1751 36),(R Z2562 u58 58),Z3632⟩,⟨(R u71 Z1156 71),(R u71 Z2003 71),(R Z2750 u125 125),Z3878⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4032,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u121 Z1249 121),(R u121 Z2093 121),(R u120 Z2791 120)⟩,⟨⟨Z569,Z4117,Z569,Z569⟩,(R Z1476 u125 125),Z2315,(R u121 Z3037 121)⟩,⟨(R u1 Z804 1),Z1630,Z2430,Z3337⟩,⟨Z1022,Z1869,Z2628,Z3724⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4050,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1297,Z2145,(R u120 Z2835 120)⟩,⟨⟨Z622,Z4135,Z622,Z622⟩,Z1508,Z2346,(R u57 Z3111 57)⟩,⟨Z860,(R u65 Z1679 65),Z2479,Z3417⟩,⟨(R Z1056 u69 69),(R u6 Z1918 6),(R u36 Z2657 36),Z3789⟩⟩,⟨⟨⟨Z454,(R (R Z4069 u27 27) u91 91),Z454,Z454⟩,Z1390,Z2202,(R u120 Z2889 120)⟩,⟨⟨(R u70 Z676 70),Z4155,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1528,Z2371,(R (R Z3210 u122 122) u128 128)⟩,⟨Z902,Z1724,(R u121 Z2516 121),Z3564⟩,⟨(R u7 Z1122 7),Z1958,Z2700,Z3854⟩⟩,⟨⟨⟨(R (R Z524 u67 67) u91 91),Z4088,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,(R Z1422 u91 91),Z2262,(R u57 Z2925 57)⟩,⟨Z735,Z1576,Z2410,(R u64 Z3270 64)⟩,⟨Z977,Z1763,Z2570,Z3658⟩,⟨Z1191,(R u36 Z2016 36),Z2758,Z3883⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4037,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u121 Z1261 121),(R u121 Z2102 121),Z2796⟩,⟨⟨Z578,Z4122,Z578,Z578⟩,(R Z1480 u125 125),(R Z2326 u125 125),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨(R u65 Z828 65),(R Z1637 u128 128),Z2435,Z3352⟩,⟨Z1032,Z1883,Z2641,Z3749⟩⟩,⟨⟨⟨Z421,Z4055,Z421,Z421⟩,Z1307,(R Z2164 u122 122),(R u120 Z2839 120)⟩,⟨⟨(R Z630 u69 69),Z4140,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1512,Z2357,(R u57 Z3118 57)⟩,⟨Z878,(R u65 Z1685 65),(R Z2486 u128 128),Z3439⟩,⟨(R u70 Z1091 70),(R u6 Z1925 6),(R u36 Z2667 36),Z3805⟩⟩,⟨⟨⟨Z463,(R (R Z4074 u27 27) u91 91),Z463,Z463⟩,Z1394,Z2218,(R u120 Z2897 120)⟩,⟨⟨Z686,Z4160,Z686,Z686⟩,Z1532,Z2377,Z3254⟩,⟨Z928,(R (R Z1741 u66 66) u100 100),(R u121 Z2525 121),Z3570⟩,⟨(R u71 Z1142 71),(R u71 Z1988 71),Z2724,Z3862⟩⟩,⟨⟨⟨Z530,Z4093,Z530,Z530⟩,Z1450,(R Z2271 u100 100),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨Z771,(R Z1585 u91 91),Z2414,(R u64 Z3277 64)⟩,⟨Z988,Z1789,Z2583,Z3696⟩,⟨(R u120 Z1198 120),(R u120 Z2051 120),Z2770,Z4018⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2439041 ok2439041)
