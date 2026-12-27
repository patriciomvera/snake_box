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
private def s2458782 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8389615725) (lf 155653) (lf 155653)) (node (lf 6641602578041397330052) (lf 16912449541) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 35738356211743) (lf 16980353237)) (node (node (lf 1433745) (lf 3326223) (lf 1433745) (lf 1433745)) (node (lf 7315365933) (lf 16912449553) (lf 7315365933) (lf 7315365933)) (lf 14295802051) (lf 57731139264549)) (node (node (lf 118208171548823) (lf 3350935) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339638579221) (lf 116561118134336) (lf 31339638579221) (lf 31339638579221)) (lf 14832738501) (lf 1908905)) (node (node (lf 4228128799) (lf 3342703) (lf 4228128799) (lf 4228128799)) (lf 1116998273120665752) (lf 9076798002144061571270) (lf 16040943823))) (node (node (node (lf 1089541) (lf 69826438225983) (lf 1089541) (lf 1089541)) (node (lf 127005338443943) (lf 12482723847) (lf 127005338443943) (lf 127005338443943)) (lf 140200551866543) (lf 12913288357382577569822)) (node (node (lf 1204243) (lf 3211553) (lf 1204243) (lf 1204243)) (node (lf 3154468903) (lf 138548666662936) (lf 3154468903) (lf 3154468903)) (lf 13893165251) (lf 130307497435301)) (node (node (lf 101715631349911) (lf 3342667) (lf 101715631349911) (lf 101715631349911)) (node (lf 828761849185206420) (lf 139652204838996) (lf 828761849185206420) (lf 828761849185206420)) (lf 16040845519) (lf 109412288176132714901618730)) (node (node (lf 14966579351) (lf 3219847) (lf 14966579351) (lf 14966579351)) (lf 855787295844221082) (lf 1777877) (lf 16040927409))) (node (node (node (lf 1368199) (lf 211114689265728) (lf 1368199) (lf 1368199)) (node (lf 101716705222821) (lf 16643981319) (lf 101716705222821) (lf 101716705222821)) (lf 106115691323553) (lf 140202699579551)) (node (node (lf 29138736029715) (lf 3162411) (lf 29138736029715) (lf 29138736029715)) (node (lf 8781505959783715651750) (lf 102266661453876) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127556637982856) (lf 131407143526599)) (node (node (lf 10404224882845128286226) (lf 3473755) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 31339772813337) (lf 136354743648356) (lf 31339772813337) (lf 31339772813337)) (lf 14698602707) (lf 68726792429645)) (node (node (lf 2885984291) (lf 1089543) (lf 2885984291) (lf 2885984291)) (lf 68723839311925) (lf 104576584825608357357961242) (lf 2023603))) (node (node (node (lf 1679505) (lf 3383707) (lf 1679505) (lf 1679505)) (node (lf 102815948431523) (lf 12885426193) (lf 102815948431523) (lf 102815948431523)) (lf 97322144410151951708749891) (lf 6778806307)) (node (node (lf 117110136348821) (lf 3359031) (lf 117110136348821) (lf 117110136348821)) (node (lf 3959857203) (lf 15301640246) (lf 3959857203) (lf 3959857203)) (lf 120410416439491) (lf 15638257893)) (node (node (lf 6241394717) (lf 3424615) (lf 6241394717) (lf 6241394717)) (lf 66524816023577) (lf 119311307530389) (lf 16980484301)) (node (node (lf 29140078370853) (lf 12885426181) (lf 29140078370853) (lf 29140078370853)) (lf 106115557138605) (lf 68725718605901) (lf 136905708339416)))) (node (node (node (node (lf 548899) (lf 14020088513050138345532) (lf 548899) (lf 548899)) (node (lf 8412526040113757855876) (lf 139271) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 69823216705591) (lf 139103053717709)) (node (node (lf 1695879) (lf 3277079) (lf 1695879) (lf 1695879)) (node (lf 15906218155) (lf 92369177608216) (lf 15906218155) (lf 15906218155)) (lf 125908377182403) (lf 57731139018789)) (node (node (lf 963857191877664902) (lf 3457347) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 11363464596172608782356) (lf 126456722931776) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1695823) (lf 61030211084331)) (node (node (lf 4228112407) (lf 3424627) (lf 4228112407) (lf 4228112407)) (lf 34638576115755) (lf 9076798002144061472918) (lf 16040911023))) (node (node (node (lf 565253) (lf 140204310257855) (lf 565253) (lf 565253)) (node (lf 1035923583082487942) (lf 14227767303) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 1144019321196232862) (lf 14967070879)) (node (node (lf 5570207763) (lf 3522851) (lf 5570207763) (lf 5570207763)) (node (lf 7449468967) (lf 102265856147496) (lf 7449468967) (lf 7449468967)) (lf 15503843527) (lf 1062975421309026468)) (node (node (lf 101715631349897) (lf 3473749) (lf 101715631349897) (lf 101715631349897)) (node (lf 31339772698647) (lf 128657222615126) (lf 31339772698647) (lf 31339772698647)) (lf 6107603027) (lf 131407411765419)) (node (node (lf 35736342749209) (lf 3441021) (lf 35736342749209) (lf 35736342749209)) (lf 1548349) (lf 14564368537) (lf 15973843120))) (node (node (node (lf 9740061023700435124228) (lf 3219847) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8560081976655523119240) (lf 17046683655) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 7121298999747529801888) (lf 14967054497)) (node (node (lf 46731190542357) (lf 3309867) (lf 46731190542357) (lf 46731190542357)) (node (lf 106114751783085) (lf 119858847760436) (lf 106114751783085) (lf 106114751783085)) (lf 1663051) (lf 8781695141208057757862)) (node (node (lf 102814874558611) (lf 3342685) (lf 102814874558611) (lf 102814874558611)) (node (lf 66524816023607) (lf 136354877866086) (lf 66524816023607) (lf 66524816023607)) (lf 14698569875) (lf 15906726117)) (node (node (lf 87650737709102135901454371) (lf 1089553) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723570810909) (lf 122610379350171) (lf 135255098540210))) (node (node (node (lf 1417373) (lf 3326217) (lf 1417373) (lf 1417373)) (node (lf 129204361715875) (lf 14362001425) (lf 129204361715875) (lf 129204361715875)) (lf 13624729795) (lf 7181459523)) (node (node (lf 47830433718291) (lf 3506487) (lf 47830433718291) (lf 47830433718291)) (node (lf 3691405347) (lf 16912449590) (lf 3691405347) (lf 3691405347)) (lf 981897982156300482) (lf 15638257833)) (node (node (lf 10805813403) (lf 3228009) (lf 10805813403) (lf 10805813403)) (lf 136902151184565) (lf 8117540287063797563540) (lf 9298226494919463764140)) (node (node (lf 88253503491431971867082756) (lf 14362001413) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139101174472861) (lf 12839352759550854397980) (lf 136904768684216)))) (node (node (node (node (lf 1597573) (lf 16980345020) (lf 1597573) (lf 1597573)) (node (lf 56628003282983) (lf 10200743943) (lf 56628003282983) (lf 56628003282983)) (lf 69823216672799) (lf 52232909938767)) (node (node (lf 927837191354318982) (lf 3522841) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12684992677) (lf 105563317338136) (lf 12684992677) (lf 12684992677)) (lf 125908377247941) (lf 13134550210374361710628)) (node (node (lf 31338296188951) (lf 3342661) (lf 31338296188951) (lf 31338296188951)) (node (lf 103916265447603) (lf 139650862661696) (lf 103916265447603) (lf 103916265447603)) (lf 6375989319) (lf 61030076801067)) (node (node (lf 10805829787) (lf 3252619) (lf 10805829787) (lf 10805829787)) (lf 94905178115550791936065562) (lf 136903762043093) (lf 131407411994799))) (node (node (node (lf 1613957) (lf 140204243140798) (lf 1613957) (lf 1613957)) (node (lf 57727112241189) (lf 14630469639) (lf 57727112241189) (lf 57727112241189)) (lf 4362592317) (lf 17114587343)) (node (node (lf 10134659219) (lf 3260709) (lf 10134659219) (lf 10134659219)) (node (lf 12819243183) (lf 119858042454056) (lf 12819243183) (lf 12819243183)) (lf 127008023109831) (lf 56631493189671)) (node (node (lf 7969822186296669536392) (lf 3408215) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11437260579666835947558) (lf 125358956118106) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 5839151171) (lf 1062978719843958954)) (node (node (lf 106113677910169) (lf 3359103) (lf 106113677910169) (lf 106113677910169)) (lf 68723839311931) (lf 16711884953) (lf 1007699))) (node (node (node (lf 368657) (lf 3285391) (lf 368657) (lf 368657)) (node (lf 1400875) (lf 11274616849) (lf 1400875) (lf 1400875)) (lf 869299194036617376) (lf 122060556402848)) (node (node (lf 99516071190675) (lf 3309873) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953460911) (lf 136351522422836) (lf 12953460911) (lf 12953460911)) (lf 12175256455500821782594) (lf 1908841)) (node (node (lf 120409073901723) (lf 3375461) (lf 120409073901723) (lf 120409073901723)) (node (lf 35737953542185) (lf 138554169589866) (lf 35737953542185) (lf 35737953542185)) (lf 51132995624981) (lf 139104127639781)) (node (node (lf 15235063971) (lf 11274616837) (lf 15235063971) (lf 15235063971)) (lf 106115557187757) (lf 999920078253867162) (lf 17114783975))) (node (node (node (lf 253969) (lf 3260685) (lf 253969) (lf 253969)) (node (lf 1053937981860438178) (lf 15301640209) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1613893) (lf 15369789635)) (node (node (lf 30238650327059) (lf 3440955) (lf 30238650327059) (lf 30238650327059)) (node (lf 92484965266054652776169490) (lf 117660227125306) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 6241755211) (lf 16712016101)) (node (node (lf 10805813397) (lf 3441003) (lf 10805813397) (lf 10805813397)) (lf 106115288604825) (lf 990910679573102740) (lf 61030076833839)) (node (node (lf 125905424130211) (lf 15301640197) (lf 125905424130211) (lf 125905424130211)) (lf 9298023808194401632412) (lf 16980353243) (lf 8389615675)))) (node (node (node (node (lf 1335443) (lf 2089087) (lf 1335443) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 12080021511) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115691405471) (lf 69825364451359)) (node (node (lf 401425) (lf 3277083) (lf 401425) (lf 401425)) (node (lf 1433647) (lf 125354526933016) (lf 1433647) (lf 1433647)) (lf 56630687883331) (lf 125909316706469)) (node (node (lf 10330428896601853558792) (lf 3342663) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 101716973625493) (lf 126458065109076) (lf 101716973625493) (lf 101716973625493)) (lf 14966972619) (lf 109412288176133265261609002)) (node (node (lf 10671579287) (lf 3473785) (lf 10671579287) (lf 10671579287)) (lf 103916399583387) (lf 14564384921) (lf 140203773452463))) (node (node (node (lf 319495) (lf 8523849849) (lf 319495) (lf 319495)) (node (lf 89464347826477860678582308) (lf 15435874311) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 106115691421873) (lf 122610245099679)) (node (node (lf 10403111059) (lf 3375401) (lf 10403111059) (lf 10403111059)) (node (lf 16040452267) (lf 136350717116456) (lf 16040452267) (lf 16040452267)) (lf 15638143175) (lf 108202919607636519910162470)) (node (node (lf 32437673631771) (lf 3539287) (lf 32437673631771) (lf 32437673631771)) (node (lf 11437260579116744491030) (lf 138553095848026) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 14430150867) (lf 59930565189709)) (node (node (lf 12953329821) (lf 3473791) (lf 12953329821) (lf 12953329821)) (lf 68723570860077) (lf 52232909905995) (lf 679987))) (node (node (node (lf 630789) (lf 3449251) (lf 630789) (lf 630789)) (node (lf 10994520702001000833058) (lf 442385) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5570601027) (lf 1859683)) (node (node (lf 117110136283283) (lf 3424565) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953460905) (lf 12885426230) (lf 12953460905) (lf 12953460905)) (lf 129206509478091) (lf 66527500738601)) (node (node (lf 981886983952621714) (lf 3506533) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 66524279119913) (lf 139654889193596) (lf 66524279119913) (lf 66524279119913)) (lf 1531274456545771540) (lf 139104127639725)) (node (node (lf 1351717) (lf 442373) (lf 1351717) (lf 1351717)) (lf 103916399665309) (lf 1810525) (lf 2039929))) (node (node (node (lf 385031) (lf 3211535) (lf 385031) (lf 385031)) (node (lf 4094009387) (lf 15704342545) (lf 4094009387) (lf 4094009387)) (lf 55531042086981) (lf 15504007331)) (node (node (lf 84023517438318590189256710) (lf 3277117) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550824099) (lf 128655343566906) (lf 12550824099) (lf 12550824099)) (lf 7315628109) (lf 136904835899561)) (node (node (lf 14832345237) (lf 3309933) (lf 14832345237) (lf 14832345237)) (lf 864792845361676440) (lf 1540282755446358038) (lf 69826438291503)) (node (node (lf 99517413531813) (lf 15704342533) (lf 99517413531813) (lf 99517413531813)) (lf 35738356244535) (lf 121510733455517) (lf 8255266907))))) (node (node (node (node (node (lf 286725) (lf 8389501021) (lf 286725) (lf 286725)) (node (lf 8412490009117514285188) (lf 16912523388) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 69823350956087) (lf 14832803997)) (node (node (lf 1695889) (lf 3490067) (lf 1695889) (lf 1695889)) (node (lf 11879686315) (lf 16912621692) (lf 11879686315) (lf 11879686315)) (lf 15369543875) (lf 59930162520133)) (node (node (lf 118208171532435) (lf 3375425) (lf 118208171532435) (lf 118208171532435)) (node (lf 33538661834773) (lf 117660629778496) (lf 33538661834773) (lf 33538661834773)) (lf 15906480325) (lf 16712016041)) (node (node (lf 6375612447) (lf 3482023) (lf 6375612447) (lf 6375612447)) (lf 1531963) (lf 8191327264458147414166) (lf 16040943791))) (node (node (node (lf 73733) (lf 14093884496544365527102) (lf 73733) (lf 73733)) (node (lf 127005338427555) (lf 12483354682) (lf 127005338427555) (lf 127005338427555)) (lf 140200551866527) (lf 14967070935)) (node (node (lf 1543675923) (lf 3277089) (lf 1543675923) (lf 1543675923)) (node (lf 4228243499) (lf 139648178307096) (lf 4228243499) (lf 4228243499)) (lf 14430036163) (lf 1062977070778040516)) (node (node (lf 88520954912905) (lf 3375445) (lf 88520954912905) (lf 88520954912905)) (node (lf 846776247694688404) (lf 119861129461846) (lf 846776247694688404) (lf 846776247694688404)) (lf 1071978770998051014) (lf 131407546245323)) (node (node (lf 14966841503) (lf 3375485) (lf 14966841503) (lf 14966841503)) (lf 855787295844155546) (lf 16711885013) (lf 15973843176))) (node (node (node (lf 1630343) (lf 3162371) (lf 1630343) (lf 1630343)) (node (lf 101716705222793) (lf 16644104312) (lf 101716705222793) (lf 101716705222793)) (lf 106115557171377) (lf 9371950412022486253726)) (node (node (lf 46730922074131) (lf 3195179) (lf 46730922074131) (lf 46730922074131)) (node (lf 1450033) (lf 105565196386356) (lf 1450033) (lf 1450033)) (lf 1044953874094915720) (lf 131407143297191)) (node (node (lf 10404368998033204142098) (lf 3490139) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 66524279136309) (lf 138553766936676) (lf 66524279136309) (lf 66524279136309)) (lf 14430134467) (lf 68726792429613)) (node (node (lf 3422855203) (lf 1106053) (lf 3422855203) (lf 3422855203)) (lf 68723839311917) (lf 104576584816600607743361050) (lf 1859795))) (node (node (node (lf 1286277) (lf 3178761) (lf 1286277) (lf 1286277)) (node (lf 129204227498147) (lf 12886089792) (lf 129204227498147) (lf 129204227498147)) (lf 13356277955) (lf 7181492323)) (node (node (lf 6641530511650192507012) (lf 3408183) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3557187619) (lf 15435874358) (lf 3557187619) (lf 3557187619)) (lf 129206509461699) (lf 128108608659625)) (node (node (lf 4093878293) (lf 3457383) (lf 4093878293) (lf 4093878293)) (lf 66524279021593) (lf 121510599237829) (lf 16980484269)) (node (node (lf 55528357437477) (lf 12885991488) (lf 55528357437477) (lf 55528357437477)) (lf 106115557138589) (lf 68725718605853) (lf 136905708339384)))) (node (node (node (node (lf 9518817198302440767492) (lf 139104127525053) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1368103) (lf 1187847) (lf 1368103) (lf 1368103)) (lf 69823216705583) (lf 139103053717661)) (node (node (lf 1433759) (lf 3375385) (lf 1433759) (lf 1433759)) (node (lf 11879686309) (lf 98966247473176) (lf 11879686309) (lf 11879686309)) (lf 14295867589) (lf 59930162274341)) (node (node (lf 963857191810515078) (lf 3490115) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11363446580124630417428) (lf 128655746220096) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 5302214727) (lf 59930565173323)) (node (node (lf 6375596055) (lf 3473779) (lf 6375596055) (lf 6375596055)) (lf 32439015923739) (lf 9076798001593970114710) (lf 17114718415))) (node (node (node (lf 1122437) (lf 140203773386943) (lf 1122437) (lf 1122437)) (node (lf 1035923583015338118) (lf 14228185172) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1581121) (lf 14967038159)) (node (node (lf 1812127763) (lf 3178789) (lf 1812127763) (lf 1812127763)) (node (lf 7449600047) (lf 105564391079976) (lf 7449600047) (lf 7449600047)) (lf 15503909063) (lf 1062977070777794724)) (node (node (lf 6789122479188201341064) (lf 3490133) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 34638307680279) (lf 136353804124246) (lf 34638307680279) (lf 34638307680279)) (lf 5704933443) (lf 1071986469458690250)) (node (node (lf 35736342732825) (lf 3473789) (lf 35736342732825) (lf 35736342732825)) (lf 35738222026805) (lf 136903762026649) (lf 15973810352))) (node (node (node (lf 11342651529) (lf 3227907) (lf 11342651529) (lf 11342651529)) (node (lf 8560118005452542083208) (lf 17046757502) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 869299194305118384) (lf 14832836769)) (node (node (lf 46732801155093) (lf 3178801) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702701) (lf 125356405981236) (lf 11879702701) (lf 11879702701)) (lf 58829979623499) (lf 9076843046387410583718)) (node (node (lf 120409073885339) (lf 3318163) (lf 120409073885339) (lf 120409073885339)) (node (lf 31339772715033) (lf 138553901154406) (lf 31339772715033) (lf 31339772715033)) (lf 8043744303020015894674) (lf 16980484331)) (node (node (lf 11208532131) (lf 1187973) (lf 11208532131) (lf 11208532131)) (lf 95507501207548606221221916) (lf 121510733373595) (lf 17114800375))) (node (node (node (lf 1679517) (lf 3178765) (lf 1679517) (lf 1679517)) (node (lf 129205167055019) (lf 14362484822) (lf 129205167055019) (lf 129205167055019)) (lf 15235342531) (lf 7181459491)) (node (node (lf 30238650343447) (lf 3522871) (lf 30238650343447) (lf 30238650343447)) (node (lf 3691405331) (lf 17046683702) (lf 3691405331) (lf 3691405331)) (lf 1053955576194228418) (lf 16712016103)) (node (node (lf 10537361557) (lf 3309929) (lf 10537361557) (lf 10537361557)) (lf 101716973658265) (lf 990910679573217428) (lf 1957999)) (node (node (lf 88255274378863047984037892) (lf 14362386518) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139100905971885) (lf 12839492372788972978204) (lf 8523849851)))) (node (node (node (node (lf 1204359) (lf 139104060407996) (lf 1204359) (lf 1204359)) (node (lf 56628540153895) (lf 10201653272) (lf 56628540153895) (lf 56628540153895)) (lf 96114251527134608856825886) (lf 69825364451415)) (node (node (lf 1187857) (lf 3162395) (lf 1187857) (lf 1187857)) (node (lf 15906218149) (lf 116558433779736) (lf 15906218149) (lf 15906218149)) (lf 8412670172895966150788) (lf 13134568224772871192612)) (node (node (lf 84626873552489231146975240) (lf 3162439) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 103915996995749) (lf 117661971955796) (lf 103915996995749) (lf 103915996995749)) (lf 7449731143) (lf 61030076604459)) (node (node (lf 10805829783) (lf 3375481) (lf 10805829783) (lf 10805829783)) (lf 94905178124557991190806554) (lf 119311441764505) (lf 140203773485263))) (node (node (node (lf 1105927) (lf 140203706269886) (lf 1105927) (lf 1105927)) (node (lf 57727112241161) (lf 14630838362) (lf 57727112241161) (lf 57727112241161)) (lf 4362592289) (lf 17114587295)) (node (node (lf 10403094675) (lf 3162407) (lf 10403094675) (lf 10403094675)) (node (lf 16040468655) (lf 125355600674856) (lf 16040468655) (lf 16040468655)) (lf 8486466157489704943750) (lf 61029808136231)) (node (node (lf 7969822190145161576584) (lf 3424599) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11437260579666835947542) (lf 126458467762266) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 5839151123) (lf 1071985919098699946)) (node (node (lf 10805829785) (lf 3383707) (lf 10805829785) (lf 10805829785)) (lf 33539064504365) (lf 16711884953) (lf 1007667))) (node (node (node (lf 630801) (lf 3326211) (lf 630801) (lf 630801)) (node (lf 58827831877675) (lf 11275477032) (lf 58827831877675) (lf 58827831877675)) (lf 869298094524989600) (lf 14899970208)) (node (node (lf 117108257235091) (lf 3195187) (lf 117108257235091) (lf 117108257235091)) (node (lf 106114751766697) (lf 138550545711156) (lf 106114751766697) (lf 106114751766697)) (lf 12175328513094859710530) (lf 66527500755045)) (node (node (lf 120409073868947) (lf 3391845) (lf 120409073868947) (lf 120409073868947)) (node (lf 35737953542169) (lf 139653681234026) (lf 35737953542169) (lf 35737953542169)) (lf 46734814781461) (lf 130307900350669)) (node (node (lf 11476983971) (lf 11275378728) (lf 11476983971) (lf 11476983971)) (lf 106115557187741) (lf 999920078253801626) (lf 17114783959))) (node (node (node (lf 385041) (lf 3293453) (lf 385041) (lf 385041)) (node (lf 1053944579064430763) (lf 15302008932) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 46734412128323) (lf 15369789603)) (node (node (lf 47832446984211) (lf 3506491) (lf 47832446984211) (lf 47832446984211)) (node (lf 12550840499) (lf 119859250413626) (lf 12550840499) (lf 12550840499)) (lf 7315497035) (lf 1908965)) (node (node (lf 12684894365) (lf 3457387) (lf 12684894365) (lf 12684894365)) (lf 136902151184553) (lf 1761367) (lf 69826438324303)) (node (node (lf 99517413499043) (lf 15301910628) (lf 99517413499043) (lf 99517413499043)) (lf 9298010295745849426076) (lf 14832853149) (lf 8523833451)))) (node (node (node (node (lf 1597587) (lf 8523735135) (lf 1597587) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 12080701492) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 140200686117051) (lf 69825364418639)) (node (node (lf 1187977) (lf 3440925) (lf 1187977) (lf 1187977)) (node (lf 3288719399) (lf 126454038577176) (lf 3288719399) (lf 3288719399)) (lf 56630687948871) (lf 130307766132933)) (node (node (lf 10330428900450345598984) (lf 3162443) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 103915996881045) (lf 128657088397396) (lf 103915996881045) (lf 103915996881045)) (lf 16040714443) (lf 109411845445267746617638954)) (node (node (lf 12819095707) (lf 3506553) (lf 12819095707) (lf 12819095707)) (lf 105015911276715) (lf 16711885015) (lf 9372022478413690945710))) (node (node (node (lf 581639) (lf 8523849793) (lf 581639) (lf 581639)) (node (lf 89464347826474012186542088) (lf 15436144742) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 106115691421857) (lf 140202699612367)) (node (node (lf 12013723795) (lf 3408169) (lf 12013723795) (lf 12013723795)) (node (lf 12819226791) (lf 138549740404776) (lf 12819226791) (lf 12819226791)) (lf 15638143173) (lf 13208337187768711561254)) (node (node (lf 50031738724379) (lf 3359067) (lf 50031738724379) (lf 50031738724379)) (node (lf 1515577) (lf 139652607492186) (lf 1515577) (lf 1515577)) (lf 14698586323) (lf 59930565189677)) (node (node (lf 12953329817) (lf 3178881) (lf 12953329817) (lf 12953329817)) (lf 68723570860061) (lf 52232909905947) (lf 1666398938913718322))) (node (node (node (lf 9887797121271134814212) (lf 3482023) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10994736874783114616866) (lf 1187894) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 6644342851) (lf 6913040483)) (node (node (lf 99516339658901) (lf 3473717) (lf 99516339658901) (lf 99516339658901)) (node (lf 7084346957107568115856) (lf 14227767350) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 120410282221763) (lf 1621361843598311524)) (node (node (lf 1286173) (lf 3539301) (lf 1286173) (lf 1286173)) (lf 66524279119897) (lf 1531270608053633044) (lf 16980484325)) (node (node (lf 29139809902627) (lf 1089590) (lf 29139809902627) (lf 29139809902627)) (lf 139100906021045) (lf 51133398294605) (lf 206716307046456))) (node (node (node (lf 647199) (lf 3244303) (lf 647199) (lf 647199)) (node (lf 3288703013) (lf 15704662122) (lf 3288703013) (lf 3288703013)) (lf 11953868503918561476612) (lf 15772442819)) (node (node (lf 84023517546408279781031942) (lf 3162431) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12550824083) (lf 136351925076026) (lf 12550824083) (lf 12550824083)) (lf 13758980293) (lf 15638241449)) (node (node (lf 14832607389) (lf 3342701) (lf 14832607389) (lf 14832607389)) (lf 1116998273120764072) (lf 1540278906820018198) (lf 13503584176538449985582)) (node (node (lf 125905692598437) (lf 15704563818) (lf 125905692598437) (lf 125905692598437)) (lf 35738356244511) (lf 139103053766861) (lf 8255266875))))) (node (node (node (node (node (lf 548869) (lf 8389500989) (lf 548869) (lf 548869)) (node (lf 8412526037914533249156) (lf 17046683653) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 34638576148527) (lf 16980353229)) (node (node (lf 1302663) (lf 3211543) (lf 1302663) (lf 1302663)) (node (lf 11611234469) (lf 17046683665) (lf 11611234469) (lf 11611234469)) (lf 117111747289283) (lf 59930162520101)) (node (node (lf 711652314142883974) (lf 3473729) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 93089501971846011145191444) (lf 119859653066816) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 15906611405) (lf 1925227)) (node (node (lf 2080595991) (lf 3359091) (lf 2080595991) (lf 2080595991)) (lf 34638710399003) (lf 9076798002144061571222) (lf 17114718439))) (node (node (node (lf 172037) (lf 140204310388959) (lf 172037) (lf 172037)) (node (lf 783718705347707014) (lf 12885426183) (lf 783718705347707014) (lf 783718705347707014)) (lf 864796144299262110) (lf 14967070927)) (node (node (lf 1812111379) (lf 3359011) (lf 1812111379) (lf 1812111379)) (node (lf 7449468971) (lf 98967321215016) (lf 7449468971) (lf 7449468971)) (lf 15503777987) (lf 1062977070778040484)) (node (node (lf 101715094446217) (lf 3391829) (lf 101715094446217) (lf 101715094446217)) (node (lf 846777897163456660) (lf 125358687682646) (lf 846777897163456660) (lf 846777897163456660)) (lf 1728595) (lf 130307900137643)) (node (node (lf 8191210140627843104918) (lf 3391869) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 846779546229620890) (lf 14564368537) (lf 130857723297968))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (node (lf 6789194545579406164104) (lf 16912449543) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115557171361) (lf 14967087321)) (node (node (lf 46732801122323) (lf 3244331) (lf 46732801122323) (lf 46732801122323)) (node (lf 35737416605737) (lf 116560312827956) (lf 35737416605737) (lf 35737416605737)) (lf 127557845958792) (lf 9076870068535266394310)) (node (node (lf 102815008792731) (lf 3195229) (lf 102815008792731) (lf 102815008792731)) (node (lf 35737953558569) (lf 139653278580836) (lf 35737953558569) (lf 35737953558569)) (lf 14430134419) (lf 13429720636300764741676)) (node (node (lf 2886000675) (lf 139269) (lf 2886000675) (lf 2886000675)) (lf 68723839311901) (lf 104576584825607806998102042) (lf 1859763))) (node (node (node (lf 1417349) (lf 3211529) (lf 1417349) (lf 1417349)) (node (lf 129205167038635) (lf 14227767313) (lf 129205167038635) (lf 129205167038635)) (lf 13624713411) (lf 6913024067)) (node (node (lf 7822122132367603810436) (lf 3424567) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3557187603) (lf 15704342582) (lf 3557187603) (lf 3557187603)) (lf 129207314800843) (lf 16712016103)) (node (node (lf 6241624093) (lf 3506535) (lf 6241624093) (lf 6241624093)) (lf 106115288703145) (lf 121510330671253) (lf 139104127590605)) (node (node (lf 55528894308389) (lf 14227767301) (lf 55528894308389) (lf 55528894308389)) (lf 139101174472885) (lf 68725718556749) (lf 136905708208312)))) (node (node (node (node (lf 1204357) (lf 16980476124) (lf 1204357) (lf 1204357)) (node (lf 56627600613411) (lf 1105937) (lf 56627600613411) (lf 56627600613411)) (lf 69823216705567) (lf 9298154428528259072156)) (node (node (lf 1695903) (lf 3408153) (lf 1695903) (lf 1695903)) (node (lf 12685025453) (lf 10200989720) (lf 12685025453) (lf 12685025453)) (lf 15369609413) (lf 13134568226422340206660)) (node (node (lf 1253401) (lf 3178821) (lf 1253401) (lf 1253401)) (node (lf 11363464594523139899412) (lf 136352327729216) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 6375989323) (lf 59930565173291)) (node (node (lf 6375858207) (lf 3506547) (lf 6375858207) (lf 6375858207)) (lf 94905178124558541550665770) (lf 14564384981) (lf 17114718383))) (node (node (node (lf 1220741) (lf 140204243271902) (lf 1220741) (lf 1220741)) (node (lf 1384489) (lf 14362001415) (lf 1384489) (lf 1384489)) (lf 35738356260913) (lf 17114587351)) (node (node (lf 3422773267) (lf 3195173) (lf 3422773267) (lf 3422773267)) (node (lf 11879702699) (lf 116559507521576) (lf 11879702699) (lf 11879702699)) (lf 118211393151171) (lf 1892455)) (node (node (lf 7969714099905612644488) (lf 3539285) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 30239992635415) (lf 138552827412566) (lf 30239992635415) (lf 30239992635415)) (lf 5704933395) (lf 1071986469458690218)) (node (node (lf 10625612834976808796176) (lf 3506557) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 35738222026797) (lf 2040025) (lf 15839592624))) (node (node (node (lf 6198790635083801870468) (lf 3252619) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560118009301034123400) (lf 10200743953) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 869299194305118368) (lf 14899970264)) (node (node (lf 46732801187861) (lf 3211569) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751783081) (lf 126455917625396) (lf 106114751783081) (lf 106114751783081)) (lf 58829979639883) (lf 9076870068535266164902)) (node (node (lf 102815008776339) (lf 3342687) (lf 102815008776339) (lf 102815008776339)) (node (lf 66524279136297) (lf 139653412798566) (lf 66524279136297) (lf 66524279136297)) (lf 1744981) (lf 15906726093)) (node (node (lf 11476967587) (lf 10200743941) (lf 11476967587) (lf 11476967587)) (lf 95509714830349899919622172) (lf 122610245001371) (lf 16712130791))) (node (node (node (lf 1679533) (lf 3195149) (lf 1679533) (lf 1679533)) (node (lf 129205167022243) (lf 14630469649) (lf 129205167022243) (lf 129205167022243)) (lf 14161633475) (lf 15504023779)) (node (node (lf 47830836387863) (lf 3359035) (lf 47830836387863) (lf 47830836387863)) (node (lf 3959840803) (lf 105565599039546) (lf 3959840803) (lf 3959840803)) (lf 1679437) (lf 136904835915945)) (node (node (lf 12684861595) (lf 3359083) (lf 12684861595) (lf 12684861595)) (lf 136901614280873) (lf 972894631594852500) (lf 69826438324327)) (node (node (lf 95119098552483) (lf 14630469637) (lf 95119098552483) (lf 95119098552483)) (lf 139100905971869) (lf 14832853205) (lf 8389615723)))) (node (node (node (node (lf 1335431) (lf 139104060407996) (lf 1335431) (lf 1335431)) (node (lf 56628540137507) (lf 11274616839) (lf 56628540137507) (lf 56628540137507)) (lf 96114251527134608588390430) (lf 52232909938719)) (node (node (lf 139273) (lf 3195163) (lf 139273) (lf 139273)) (node (lf 15906349229) (lf 117657945423896) (lf 15906349229) (lf 15906349229)) (lf 1630279) (lf 13134568226422339960868)) (node (node (lf 10330320810210796666888) (lf 3211591) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 103915996995733) (lf 119860995244116) (lf 103915996995733) (lf 103915996995733)) (lf 7449862223) (lf 58830516477995)) (node (node (lf 12819112095) (lf 3408249) (lf 12819112095) (lf 12819112095)) (lf 105016045559987) (lf 1777879) (lf 140203773485231))) (node (node (node (lf 73735) (lf 1148553160883421374) (lf 73735) (lf 73735)) (node (lf 57727112224777) (lf 15301640199) (lf 57727112224777) (lf 57727112224777)) (lf 96716463925156082222497824) (lf 122610245099727)) (node (node (lf 12013707411) (lf 3227943) (lf 12013707411) (lf 12013707411)) (node (lf 11745452199) (lf 126455112319016) (lf 11745452199) (lf 11745452199)) (lf 14564253893) (lf 13208364209916567371846)) (node (node (lf 7969822190145161560200) (lf 3473751) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11437233557518980268054) (lf 128657491050586) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 6107586627) (lf 1941613)) (node (node (lf 12953329823) (lf 3408255) (lf 12953329823) (lf 12953329823)) (lf 33539064504349) (lf 1794139) (lf 811091))) (node (node (node (lf 237573) (lf 3350935) (lf 237573) (lf 237573)) (node (lf 58827831894059) (lf 12080021521) (lf 58827831894059) (lf 58827831894059)) (lf 4765294659) (lf 14899937440)) (node (node (lf 99516339626131) (lf 3375413) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879686313) (lf 139650057355316) (lf 11879686313) (lf 11879686313)) (lf 12175328519692063703115) (lf 57731273498665)) (node (node (lf 837756402579759250) (lf 3424613) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 66524816023605) (lf 138555109113976) (lf 66524816023605) (lf 66524816023605)) (lf 51132995510293) (lf 130307900350637)) (node (node (lf 12013854883) (lf 12080021509) (lf 12013854883) (lf 12013854883)) (lf 139101174472891) (lf 990912328639266970) (lf 16577781975))) (node (node (node (lf 647185) (lf 3326221) (lf 647185) (lf 647185)) (node (lf 1417261) (lf 15435874321) (lf 1417261) (lf 1417261)) (lf 55530505150531) (lf 15772475619)) (node (node (lf 47832447049751) (lf 3522875) (lf 47832447049751) (lf 47832447049751)) (node (lf 12148170915) (lf 125356808634426) (lf 12148170915) (lf 12148170915)) (lf 6241755205) (lf 15638241449)) (node (node (lf 14832378013) (lf 3539307) (lf 14832378013) (lf 14832378013)) (lf 136902151184537) (lf 47834326425623) (lf 69826438324271)) (node (node (lf 125905692565667) (lf 15435874309) (lf 125905692565667) (lf 125905692565667)) (lf 9298023808193998979228) (lf 121510733455565) (lf 8523833435)))) (node (node (node (node (lf 1597603) (lf 8523735103) (lf 1597603) (lf 1597603)) (node (lf 96218610196643) (lf 442375) (lf 96218610196643) (lf 96218610196643)) (lf 140200686117039) (lf 69825364418591)) (node (node (lf 1319057) (lf 3522847) (lf 1319057) (lf 1319057)) (node (lf 4228259887) (lf 128653061865496) (lf 4228259887) (lf 4228259887)) (lf 12027664488512300269574) (lf 130307766132901)) (node (node (lf 10330428900450345582600) (lf 3195211) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 846777897163571364) (lf 136353669906516) (lf 846777897163571364) (lf 846777897163571364)) (lf 14966972615) (lf 109412288176133265261412394)) (node (node (lf 14966579355) (lf 3539321) (lf 14966579355) (lf 14966579355)) (lf 105015911276699) (lf 14564384921) (lf 16040960233))) (node (node (node (lf 1122439) (lf 8523817025) (lf 1122439) (lf 1122439)) (node (lf 89464347826477860678582280) (lf 15704342535) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 106115691389105) (lf 140202699612319)) (node (node (lf 7748434236364146507923) (lf 3457321) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040452263) (lf 139649252048936) (lf 16040452263) (lf 16040452263)) (lf 127557845958852) (lf 13208364209916567142438)) (node (node (lf 50031738740763) (lf 3391835) (lf 50031738740763) (lf 50031738740763)) (node (lf 35737953558581) (lf 126459138850916) (lf 35737953558581) (lf 35737953558581)) (lf 14295916739) (lf 68726792478797)) (node (node (lf 7084274890716363292816) (lf 57349) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 35738221977645) (lf 50033349713947) (lf 2023651))) (node (node (node (lf 1286289) (lf 3514795) (lf 1286289) (lf 1286289)) (node (lf 102816082665643) (lf 12482723857) (lf 102816082665643) (lf 102816082665643)) (lf 5033746499) (lf 7181475939)) (node (node (lf 117108525703317) (lf 3506485) (lf 117108525703317) (lf 117108525703317)) (node (lf 1466419) (lf 14362001462) (lf 1466419) (lf 1466419)) (lf 129206375243971) (lf 15638257893)) (node (node (lf 1946378261) (lf 3359079) (lf 1946378261) (lf 1946378261)) (lf 35737953443865) (lf 12544200348022960848916) (lf 15906676941)) (node (node (lf 55528088969251) (lf 12482723845) (lf 55528088969251) (lf 55528088969251)) (lf 139100906021037) (lf 68725718605909) (lf 136905775456441))) (node (node (node (lf 9961593105864873607174) (lf 3260687) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4094042157) (lf 16643981329) (lf 4094042157) (lf 4094042157)) (lf 11953940561512599404548) (lf 15772442787)) (node (node (lf 87421443301523) (lf 3277119) (lf 87421443301523) (lf 87421443301523)) (node (lf 837768498751226002) (lf 138550948364346) (lf 837768498751226002) (lf 837768498751226002)) (lf 14832738507) (lf 2040041)) (node (node (lf 8117414157133615939732) (lf 3244399) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1116998273120764056) (lf 1540282755446259734) (lf 16040943847)) (node (node (lf 125906229469349) (lf 16643981317) (lf 125906229469349) (lf 125906229469349)) (lf 69823350956091) (lf 139103053766813) (lf 8255135803))))) (node (node (node (node (node (lf 548883) (lf 8389369917) (lf 548883) (lf 548883)) (node (lf 8412526040113556504708) (lf 17046741118) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 34638576148511) (lf 16980353181)) (node (node (lf 1433735) (lf 3227927) (lf 1433735) (lf 1433735)) (node (lf 12684992683) (lf 17046839422) (lf 12684992683) (lf 12684992683)) (lf 125907840311491) (lf 59930430971941)) (node (node (lf 963853893275631750) (lf 3547567) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11363464596172608782372) (lf 125357211287616) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1062970472097464516) (lf 61030211084363)) (node (node (lf 6375596059) (lf 3391859) (lf 6375596059) (lf 6375596059)) (lf 33539064422427) (lf 9076770979996205891734) (lf 16040911055))) (node (node (node (lf 303109) (lf 140204310388927) (lf 303109) (lf 303109)) (node (lf 1035920284480454790) (lf 12886007872) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 1144019871287591070) (lf 17114587355)) (node (node (lf 3422724115) (lf 3391779) (lf 3422724115) (lf 3422724115)) (node (lf 4228243495) (lf 11274731560) (lf 4228243495) (lf 4228243495)) (lf 14430101703) (lf 1044961022799544484)) (node (node (lf 119309428007061) (lf 3424597) (lf 119309428007061) (lf 119309428007061)) (node (lf 34638441930775) (lf 126458199326806) (lf 34638441930775) (lf 34638441930775)) (lf 5839167571) (lf 131407411962059)) (node (node (lf 1318945) (lf 3416479) (lf 1318945) (lf 1318945)) (lf 855786745484361882) (lf 16711885013) (lf 130857723297968))) (node (node (node (lf 9739988966106397196292) (lf 3195139) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8560118009301034123428) (lf 16912539772) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115288670369) (lf 14967087265)) (node (node (lf 29139004497941) (lf 3260715) (lf 29139004497941) (lf 29139004497941)) (node (lf 11215908654132681342992) (lf 117659824472116) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 127557845942408) (lf 9076870068535266394278)) (node (node (lf 120407194837147) (lf 3277149) (lf 120407194837147) (lf 120407194837147)) (node (lf 35737953558553) (lf 128658296356966) (lf 35737953558553) (lf 35737953558553)) (lf 14698569923) (lf 13429788191944845393964)) (node (node (lf 3422871587) (lf 1187845) (lf 3422871587) (lf 3422871587)) (lf 68723570810925) (lf 122610379350219) (lf 1728691))) (node (node (node (lf 1679493) (lf 3227913) (lf 1679493) (lf 1679493)) (node (lf 102816082649251) (lf 14228267092) (lf 102816082649251) (lf 102816082649251)) (lf 15235326147) (lf 6913024035)) (node (node (lf 1237015) (lf 3473719) (lf 1237015) (lf 1237015)) (node (lf 3959873587) (lf 16643981366) (lf 3959873587) (lf 3959873587)) (lf 129207314768067) (lf 1908967)) (node (node (lf 85837127663781805736280084) (lf 3539303) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115288703129) (lf 990910679573217476) (lf 139104127590573)) (node (node (lf 55528894341157) (lf 14228168788) (lf 55528894341157) (lf 55528894341157)) (lf 139101174472877) (lf 68725718556701) (lf 1121531562716496056)))) (node (node (node (node (lf 1335429) (lf 16980476092) (lf 1335429) (lf 1335429)) (node (lf 30239724216359) (lf 1187975) (lf 30239724216359) (lf 30239724216359)) (lf 69823216672815) (lf 1826911)) (node (node (lf 1695919) (lf 3490073) (lf 1695919) (lf 1695919)) (node (lf 15906250925) (lf 102264782405656) (lf 15906250925) (lf 15906250925)) (lf 15369674949) (lf 13134568226422340206628)) (node (node (lf 13745439023113) (lf 3195205) (lf 13745439023113) (lf 13745439023113)) (node (lf 11363464596172608667668) (lf 138551351017536) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7449731147) (lf 61030076801099)) (node (node (lf 86441664369572614550798358) (lf 3539315) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 94905178124558541550665754) (lf 14564384981) (lf 140203773485287))) (node (node (node (lf 1351813) (lf 140204243271870) (lf 1351813) (lf 1351813)) (node (lf 22542605918217) (lf 14362402902) (lf 22542605918217) (lf 22542605918217)) (lf 35738356260897) (lf 14967038111)) (node (node (lf 82814444134824463330082835) (lf 3227941) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879702695) (lf 117659019165736) (lf 11879702695) (lf 11879702695)) (lf 127008023044291) (lf 57731273252903)) (node (node (lf 7969822190145161576596) (lf 3359063) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 34638307581975) (lf 139652339056726) (lf 34638307581975) (lf 34638307581975)) (lf 6107619411) (lf 1071986469458493610)) (node (node (lf 10805829789) (lf 3539325) (lf 10805829789) (lf 10805829789)) (lf 35738222026781) (lf 1777817) (lf 1007715))) (node (node (node (lf 237585) (lf 3260675) (lf 237585) (lf 237585)) (node (lf 8560118009301034107016) (lf 10201735192) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 869299194305052832) (lf 122060556402848)) (node (node (lf 86321931657363) (lf 3260721) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702697) (lf 128654940913716) (lf 11879702697) (lf 11879702697)) (lf 58829979607107) (lf 9076870067985174806694)) (node (node (lf 120407194820755) (lf 3514795) (lf 120407194820755) (lf 120407194820755)) (node (lf 66524279136281) (lf 136355146301546) (lf 66524279136281) (lf 66524279136281)) (lf 51132995625029) (lf 15906726061)) (node (node (lf 12013838499) (lf 10201636888) (lf 12013838499) (lf 12013838499)) (lf 106115557187765) (lf 999920078253867210) (lf 16712130775))) (node (node (node (lf 918828892453732484) (lf 3244301) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 837765199746654370) (lf 14630920282) (lf 837765199746654370) (lf 837765199746654370)) (lf 8338874188302428700867) (lf 15772459235)) (node (node (lf 47832447000599) (lf 3391803) (lf 47832447000599) (lf 47832447000599)) (node (lf 3959840787) (lf 116560715481146) (lf 3959840787) (lf 3959840787)) (lf 5167996997) (lf 15638257833)) (node (node (lf 14832345243) (lf 3391851) (lf 14832345243) (lf 14832345243)) (lf 136901614280857) (lf 990909030104334484) (lf 61030076833871)) (node (node (lf 99517145063587) (lf 14630821978) (lf 99517145063587) (lf 99517145063587)) (lf 7084401006900703232156) (lf 14832853197) (lf 8389615707)))) (node (node (node (node (lf 1597575) (lf 139104060407996) (lf 1597575) (lf 1597575)) (node (lf 56628540203047) (lf 11275395112) (lf 56628540203047) (lf 56628540203047)) (lf 106115691405487) (lf 69825364451407)) (node (node (lf 270353) (lf 3244315) (lf 270353) (lf 270353)) (node (lf 8707709976289488486564) (lf 119856968712216) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56630151012419) (lf 128108474425541)) (node (node (lf 10330428900450345598996) (lf 3227975) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 99517816152213) (lf 125358553464916) (lf 99517816152213) (lf 99517816152213)) (lf 13893198023) (lf 109412288176133265261609034)) (node (node (lf 14966595743) (lf 3449251) (lf 14966595743) (lf 14966595743)) (lf 105016045559963) (lf 16711885015) (lf 140203773452495))) (node (node (node (lf 188423) (lf 1148553160883421374) (lf 188423) (lf 188423)) (node (lf 89462576903014139050622984) (lf 15301927012) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 106115691421881) (lf 140202699612375)) (node (node (lf 14161191059) (lf 3309863) (lf 14161191059) (lf 14161191059)) (node (lf 12819226795) (lf 128654135607336) (lf 12819226795) (lf 12819226795)) (lf 15637995717) (lf 13208364209916567371814)) (node (node (lf 1269787) (lf 3490135) (lf 1269787) (lf 1269787)) (node (lf 11437260579666835849238) (lf 136354072559706) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 6107586579) (lf 68726792478821)) (node (node (lf 10805813401) (lf 3441023) (lf 10805813401) (lf 10805813401)) (lf 68723570860085) (lf 51133398278171) (lf 811059))) (node (node (node (lf 368645) (lf 3416479) (lf 368645) (lf 368645)) (node (lf 58827831861283) (lf 12080783412) (lf 58827831861283) (lf 58827831861283)) (lf 5033730115) (lf 14765719712)) (node (node (lf 117108525670547) (lf 3391797) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953460909) (lf 12482723894) (lf 12953460909) (lf 12953460909)) (lf 120410416455883) (lf 66527500754985)) (node (node (lf 981871590655615122) (lf 3457381) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 31339638497305) (lf 139654620758136) (lf 31339638497305) (lf 31339638497305)) (lf 1531274456545771588) (lf 139104127639757)) (node (node (lf 8338730055520019054755) (lf 12080685108) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 103916399665325) (lf 999919527894007962) (lf 1144050661371723990))) (node (node (node (lf 253959) (lf 3162383) (lf 253959) (lf 253959)) (node (lf 3020251173) (lf 15436226662) (lf 3020251173) (lf 3020251173)) (lf 55531042021443) (lf 15504007363)) (node (node (lf 84022336846697872777953286) (lf 3178813) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12148170899) (lf 126456320278586) (lf 12148170899) (lf 12148170899)) (lf 7315497029) (lf 16712016101)) (node (node (lf 12684861589) (lf 3244397) (lf 12684861589) (lf 12684861589)) (lf 136901614182553) (lf 1540282755446358086) (lf 69826438291535)) (node (node (lf 125906229436579) (lf 15436128358) (lf 125906229436579) (lf 125906229436579)) (lf 1564735) (lf 139103053766869) (lf 8523833403)))) (node (node (node (node (lf 873787397950718084) (lf 8523604031) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127004935774371) (lf 1105974) (lf 127004935774371) (lf 127004935774371)) (lf 140200686117023) (lf 12913148743045081579550)) (node (node (lf 1450129) (lf 3178785) (lf 1450129) (lf 1450129)) (node (lf 7449485359) (lf 136349643374616) (lf 7449485359) (lf 7449485359)) (lf 12027736546106338197510) (lf 128108474179749)) (node (node (lf 88520954929301) (lf 3244363) (lf 88520954929301) (lf 88520954929301)) (node (lf 846777897163571348) (lf 138552693194836) (lf 846777897163571348) (lf 846777897163571348)) (lf 16040714439) (lf 109412288167125515646877738)) (node (node (lf 12819095703) (lf 3187075) (lf 12819095703) (lf 12819095703)) (lf 855787295844221098) (lf 136903762043033) (lf 16040960177))) (node (node (node (lf 1237127) (lf 8389599297) (lf 1237127) (lf 1237127)) (node (lf 89464347826477860678565896) (lf 15704580202) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 106115691389089) (lf 140202699579599)) (node (node (lf 1220629) (lf 3522857) (lf 1220629) (lf 1220629)) (node (lf 16040583343) (lf 12080037940) (lf 16040583343) (lf 16040583343)) (lf 118760544960648) (lf 13208364209366475784230)) (node (node (lf 50031738707987) (lf 3440987) (lf 50031738707987) (lf 50031738707987)) (node (lf 31339772813353) (lf 128658162139236) (lf 31339772813353) (lf 31339772813353)) (lf 14295916691) (lf 68726792478765)) (node (node (lf 2617548835) (lf 1105925) (lf 2617548835) (lf 2617548835)) (lf 35738221977629) (lf 104576584825608357357961290) (lf 2023635))) (node (node (node (lf 1417361) (lf 3547567) (lf 1417361) (lf 1417361)) (node (lf 129204361732267) (lf 12483436602) (lf 129204361732267) (lf 129204361732267)) (lf 6644359235) (lf 6778806339)) (node (node (lf 117110136316053) (lf 3522869) (lf 117110136316053) (lf 117110136316053)) (node (lf 3691421747) (lf 14630469686) (lf 3691421747) (lf 3691421747)) (lf 129207314784459) (lf 136904835916005)) (node (node (lf 4093911069) (lf 3408231) (lf 4093911069) (lf 4093911069)) (lf 66524816023593) (lf 1531274456545656852) (lf 15906676909)) (node (node (lf 55528894275619) (lf 12483338298) (lf 55528894275619) (lf 55528894275619)) (lf 139100906021021) (lf 51133398294557) (lf 136905775325369))) (node (node (node (lf 1302673) (lf 3293455) (lf 1302673) (lf 1302673)) (node (lf 7315234853) (lf 16644186232) (lf 7315234853) (lf 7315234853)) (lf 13758931139) (lf 1876069)) (node (node (lf 118207768879251) (lf 3309887) (lf 118207768879251) (lf 118207768879251)) (node (lf 1482805) (lf 139650460008506) (lf 1482805) (lf 1482805)) (lf 15906480331) (lf 16712016041)) (node (node (lf 1302559) (lf 3285391) (lf 1302559) (lf 1302559)) (lf 1116994424494424216) (lf 12617996332616565440534) (lf 17114718443)) (node (node (lf 125906229502117) (lf 16644087928) (lf 125906229502117) (lf 125906229502117)) (lf 35738356211759) (lf 14832804045) (lf 2072701))))))
set_option maxRecDepth 524288 in
private def p2458782 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x218446a8993062631844fa8c6713c200844df821f16d208840138025061627541b28835140a20e450083e518db0b642294835938e26fc41a863f0c82024241ac9c7137e162c25886c30122107c41a4c6198ba1f6a45acc5b13e10c4e3ed86d1034e26fc0138025004222d44fa8c6713c20c2c4ea836505b212ac22982470d960c4c0f7831b0f8619dc05e801e916b1f6c3688027004a1b4c4f88c2d13c20b6445a4bff907a2ffa001cc2b0005237e29d88de982f139c2eb48df8bda1742197c85f11bd000e4ec800313d2305c073832d065e31844fe8c6b8da23102634c3730fc531864e88c610faa31744fa4c6193a2082c6308c5d13ea319c4f08c690cea27e43f987fb0ff228144ee89ed083618dc4184c698da21b1c3be878513f21fcc5024c67907a28143168c658f0a20b2631c78d0121318636889d10416271c4df8c5d13ea12ac3658c090d9a19643e1867513ca1dac3c387890f0a162c4fc8091140a183c31c882313da26dc5ef88591311317e3ad87ac98bb1b440d386d313e230b462dc9e118af0b6462b4c5987ce01ba62bc9c7137e00842ca87ab0caa195c3d6862b0c5e1d743af809100de0afc0bd844e8007000c4ec4c55804e00943ed8995134e235c185400393d2305c4e88111030a039c196832f000627f4629c6ff1881314642e892a989f255c4c18928989b24ac625c94f11b931264d38924988f1f3c3f14c4586da1f9a621cba911b531062cb8c318f9e1f82001c9e913a200a4013802500061ebc3d887db187226544f8885711ae2494185855b13aa279437a81fd18621ef43e986a5140a1fac3f98a010ea227e2618c5390b1a16143168623140a1fd44f640039862000a61fc75b101d30c661689e897ff2ffc2c24c2d8b2a069c41e865517ff18b4502400393d227441058027004a278400187d513ea21344f882d90dea1f6c4ca885711ae22d618589d5070f0d940fe8246860b26cc4d8400393c227a44e8820b004e009400189dd060a2ffc4fa87db109a26544f8885711ae0c2c4ea8365079e0e1a182c20b1861000e4f089e913a2082c013802500060c145ff89f50fb6264c4ca886110ae23b446b838d06160ea44ea8365109a21e61c389f0909b196c61c4387937e00840fe831d0f8a0bdc17a86a70906007a182c70113a1000e4f089e913a2082c02b89c5000626f41508387060a27541b28c2d00fa21e443d8849109a230c45a825b0436198c61c89f103fa1bd461ec2d9048d30ee5f18992987300a40138691186f2ef43ed4c2d980630b261ac6370b1530b61508055138a30d46168845113e06b261ac20b17fe27d2619c2d9049930c65ff89f50052009c3ed899510ae254c37d89f1185f196c3484c2d80ae01540018001112623040a1825b0ede198c4ae89850d6a12546048bdf13c9305e6158c16979320441d2880f0c0e14145e44c1f932222d260bcc1f13d227645f9c20b182e27f4073821317e5305e36b8c1713e9307e60f8c2b81de2762614c86111d9307e60f89d8984f009c012830a984b12ac6044c07980e22f2611c30b13a9308636f87e0983f039c088820b042627d45ff89e8981b1d444074bff8faa00a40138025181a12ac4ca8c0910ae279449289530ab61ed43488bfe983b169c3f04c1b893615dc28a86b4982727d4105811101ce03bc4f48c13182e2fac4fe4c1986d21f8a60bc6d10faa1b644f8866d182b12ac3654c1393d227d40138023047e22f442d89991819245e4c88916981b2fac6064c118cc61eea607c52f0c22126c2bb4c0d8fb627f2605c5290ab5302629c858f0b0d301e42d8c0593321f6a601c8611803264c3ed4bff93e219b437086ca97fb1e143d54bfb8b2a2fe63168654860b009c012830517ef1f6c5facbbb11ad2fce5f589f497e30f942294bef8faa165c5f6c6e50fc12fae3ea84ab0dd6166c36587c30b0d2fa624d86630ede1ad2463c97f118d2f9e17083b7060d2f9616f833f04260c2c35d88d517c726cc4ae4be18cb61a3a5efc7f90a521eea5e3c4fd178d2f7629c85910b09243622b84ef09a211f448d899f12192f6e35386a50a061d7c0374bcd8a3e2f325ecc7990a3e02425ebc26d0e652f563be873297a724944a9855b0d2202fc0ec832297a3197439b8716979f26cc4b64bcd857e02425e5c7cb10592f26144806e978f13fc4064bc5884610840484bc387ba2f063b1880e977f1e2c4164bbd92a62eee4d38994977303d40798bb0976f0cc435b8bb591ce2ece4c189629763085410b8b7396e6002a5d7c0bf0ab12eb61d081a30ba12eae0a985d09753216c4ab4ba781de0cca5d2c33b1747084c1984ba18af215645cbcb97125d2e7e282872a973b0e843e0882e973718f431d80909733215c46b8308972f21844914b7b8016079c5bd4b958bf601ba5c9c72d0e660a5427f806e97231d5c4074b8f8b3a161a5c6c2bb03ad2e2e3bf872c97131f2c4184b878f2a1e4c0484b8590f22e0e02d884910d92e06421800a96ff03345bec00b16f7016c421899f10d51d664d988e08eaf1d643ab806e96f3139431d85ce96ef0bcc1e783a096eb12ac2c04b7380fa211c4d0887896e321e403e4b6f90b226a25b6c9851366264a5b5c46708ca1caa5b4c5430a8a007a5b3c21f0d952d960fe86a696c70d5456c4b6195b22d7e1af8aa696bb2d6c56c8355157d2d6e1a183491585) (q (ReplayFast.packedGroup 6 0x32c61b282d908912ffe2af8bff0bd522064a6885580fa21544404c8d8fa620d464689e4995330ac6544caf876e0e3a656c32f061d32ae2af89e4991715046454ca993d2166c4f48ca78f9e31fa652c2df0615323601480251919328e1ed881499431d7403748bf87ca204242fc85f117d327e46a830a800730ac0014c2f8052009c6174c9d891e1a8a64dc75d0f5932663b08c88992f2dbc46c4c9596de249a649c65b0d69324632d86ba991f2f2445d4bdd8f2e20b243cc4ab0d890cae36886d310f10ca615d8090864f185c3b98822800727a40018137004a008c4ec8bdd13c20ca41fb832706560474446885711ae323c63b8a04991f0fdc20489dd004e00941858b7713a9318e4e389bf18c5302647b83cc91730da43f24387934e235a194c00301ce00a4012802311720ca4196811d111a223c42b885d11ae24944cd8387140a1f4c316883513ca156c2928beb8b2a16121c3cbeb13fa30243ea89f5042627441058027004a1f6c18586d10da6275416c838698131654014802518122794646c55b17fe14944f68c8b8c4616125f5c7cf0b362faa604c539138e26fc0108c090b0a1474255862f13ea024410989d1059a20e450086010e02195c2b387ad0372122c6444387870e27c245cc003026e22e419d834b069e274462389fc9793269c4a948b980520094011811d11162234430885711c2249419887b905be0b9c2ad89d513ba27941e788b913fa2f2461c8a049793008c012811d11162184470833105ce277416e88391792280245cc591117132263b1806e9173009c01187cf0fca1f841b483730da227544e882df04760cc43ac88b8990f266c641c94f111d2f765ee89e898ff1bf43f04c798eda1afa63ac5ff1847122c2b34beb8fc2082c5f58c229127267c4494c2393ea1c0c10989d097bb27641a3800301ce0094011811d11162234430885711c2249463a8c2317ba280441f89fd19060fdc19887d3138e26fc01480250f720b9c63f4bdd87ee10ac4ec81370052009463c8a05107a0cc44fe82dd0f720b7c17387cf0ab627544ee89e507b60e945ee82b70346109a63fc55b13ba27945e2863f17b9308e073832d026e31fc6114c858752204263fc88d10ae249463cc7d300520094316883513ca2ffc2ad855f13da14942ec85d098eb222c43088e118f231d463f4c8390762812640c63f012131d609b8c77140a100c19882dd05be0b9c63a89d498f30cb463c4c7f940220fc41d89fd140a1f3c63ec62d106131ee17983a098f331dc611ca05107a27f43e78597111a215c46b8027004a1f943f08c7913a20db46114c7984261b944fa4c77938e26fc3e98c63905e20c4320863f18c5000e615800298eb27741ed83a098e32ecc35d4c6b805200945fc4bc9938e00845e44c558f161ea25fcc5270ab522f642d88bc970f1eec46a89b3130922564e389bf0fa6106c20e841f13ba02443fd863f13f22e1c4164433890a159a189c9c70042204440786090c1604463b3806e81f71f4c41a4003862627a421980fb13b2000c088818501ce0cac4f083f7026e015c02a89c5004e0094011800117f22814204840f13ba05044498845119622544e88b7713aa0c2c46b885711760b1c11b4895912a27825fcc7cf034e009c012802318e227b444a89d117f2275418588d710ae22ec635823a97f31f3c013802306d21f9463585910476279445f8bff137b217c4964895834e0dcc60540fb93d2069c07d8bf9140903ee0c28055000226f41fe8403028203ec44a89a1110910ce18989e90006044462a89f5086627643ea89fd07ee069c09b80e7138e26fc63a89d116d21b4436c89f10cda12ac36287890f0e024431781a498eb27f44f083f7034e31d450284091072277450083d505b2113a63ac7d518df1e144174c5593b2044400189fd113e2744219832b13c227f40d38c6f13aa315436886d318af315c4f84c738c122032637c9e107ee31ba638c9c7137e150431b85d10bae162c0d2883708d213f428b8b8709d531be1b281a718170b642284bef934e2692189c9e9062627f4001811101ce2fbc4ec4bf98b2e2fe25ffc029004a302a5f7cbff13a231bc5f789f498df1f3c63787cf0052009c0128023047622e445d886110ae23844ae892506621edc3dc86bb0ab612544f285910a72161a637c6d118cf166c3f04c6186da1f8a62dc75911a9311e37f8c469873106c5bb4bff8f9e165c61c82df17fd311642b895e98731f3c01380250662238443088d506162ffe4ea870318890c4e4f4800302220614073831313b120d629c858d0c5a1612189c31313a220d43ea89f5113f1b5c5b448358626274402a89c5000220d443088e106620b9c0a08893108a227c5b486d713ea319c0d64b69804e008c603823a906b271c4df8029004e009401188b9124608ec36886d70db227d44f8866d0956302436289e50f121e1c2ad8529012214944f686390b150c4e02a89c500020c4c3ea87d313ea281441a82e70282224c422889f107a06b241ac1a70662238443089930fb61b4436989f1107a316a189c1a7026e0c4c16e87b70f720b7c17389d513ba20d44fa8c6713c20d941e78c6c906b20d44f08365079e2da44f881fd06392da63698c38906b20d43ed86d3107e27c4500875b07b6203a41ac029004a265442b89250ab6279429c858d17fd0c4e0d3833111c2) (ReplayFast.packedGroup 6 0x294c0f181dd03ca295c2d68d2112a629fc36c8a671a3a197429385b903b2282c4e380930106018402e89cb067621245418127149e346c2ec8cc106462f4c07284770036028405b80b3001613ac421884510d6016c2ef85d514dd346e68e8d1b0ab211dc6824cc194f624944a9859b14a6078c0ee81e514ae16b453f86d91a4219744c38a670a4e347419d884915060f6c52f87fb0f760bbc1f28a630bb221b43468735101921b62ec81dd03c6282c4e3809d012611dc0058843108a21ac02d85df14de20f43298627150d21263ed899b10ba223c4c98861125e299c68e85270cba282c4e380930e6e1a3423b85af149e34142ac85e700b621ac43688451092210c450800b01d215e408b8183107e06b2093c12719820c8a690c59514d5347e10986ba9a3b197439c84790d19346e32e868d0abe155c39c852b1a09346637287e29a2f046c68ac8e11366222a689c65d0a4e16e42ad80bf0641341650589c70126030c0648b7c99830f6c52f87fb0f760b9c52d48598ff60b9c3dd45b985ba0bcc3dd87fb14bd166e0ec809f0136166c53b8d0514fe1bb4124824f04160cec1b9836d14b6298c52b82df130e25bc53d865d0cfe027c67f8cc10f561eb4543876b0e6a1fcc20187170f760cc4264852511ca21644db88230c1e16e453785f10b9d34162cd8a77130e076453d865d013e026c3748a5b049e33fc54387f3107a298c1b28a5705be1eec2ca85a11a0934461b28a56908f26844234b85970a01f2687c4950af53436077857a9a1703bc19a46b985be0cca2cdc925013e166c35c87351a131c043d64d078692296a682ca670a4e29aa2cdc1d9013e026c36886d30d12093c53f836d0b4e166c2d98a5714ce29ac5278bf981962fe235cc95303b229ec32e868d08e21ab404f809b0106020450787010f560924260824f0ed6082c24a833b0d72257443089930fb629fc2cd822b003a12ca681c35505c20eac1834d018e6a2f8267fc09f17f933f6435805a99f70cec3ed4cf9813e33de36887ac99eb183c3294cf38686296a678c41b089d33be2938ced819615625c0c845170133ae1a78a5a99cf339c4cd4ce9813e3302673cc510ab1339604f809d107e298c404883907520edc543844f0836297a671c0cb0611338612982570b8216fc09d813f099e132c5be491b933e246a66fc46509f6124a66ec53b0ba131ce66d8c590ec231ca66dc811101e182c64c4cd98176041262cc3e918b1335e3c482230d8d33466688cd58c0a1d944064cd182223342669c1b90c0e1942668c80d101e181c62c4ccf905a20c420f8bcc982712c46094ccd8a0a01bc303876899971f5400e84af0d8a1b2c3c48224999314042494cc78f121eaa660c05f00c21da43d64cbd997a1d943b38cc0998b19b43534cc3997a1d8c3b08cc1972a01bc65fc3e9102132f6406880f07ce2e5265bc193033e113a5cac5fd172932d628d87aa92db20244d1886112da261438b85b90f7532ae3c587aa99530dc40dd8132991b16bc32a4c8989521b125ddcbbb0fb53206315864c98db06ec6364c7781be16940974c6382ea14146444c5d85b2112a62bc4830d4d30be16787aa985b1eb415987a298571c04127421d843a092a609c7870d892ffe247857097f727e439b89f097e721744cd4b69852201ba4a2c8611362208a45ac9971265227e2d987e8912b2e5c2bb4851936624ba426c36f0b3e1f9241acbe312a1204e40989f4800730ac0014813985e27c23cbc87d12fe23f2195c7bd062707f437a86a480b31d8c02bc3eb101d015633787c8800732a44fe8003069e2762001c9e90006039c65489fd191a278402b87d300aa281202bc9e9191a278402a8a05112a318a02ac7f70fd61fd43f989dd140227b44fc83d50e9617c4409400393d2000c4ec8ca913fa0d6c013802500460b7c18588d511ae2374430885710ba23844468995125604743ed81a70da201543ea87d313ea281444f86d3107a22d44e84055995227f436880eb01ce271c4df8c2d13c201545028c7707ee107420f83310122082c5f989d118ba129c4fa87970d9901564f081a700b201544e28029004a20e40d688a11092251402b89f5184a2ffc4f240578da2227c3698c5713a1000e4ec80e7195227f44ea8cb513c20d3c4f489c7004a008c01080030f821f543e989f5140a227c65b89d1023a0d940d3805714020f94407881108a60c7c28282d302f201ba02bcca9107227f2001c0e7195227f44ea8cb513c20d3c0018057140a20d450083e51022176418989f513d2271c4df8c63083a107c6408c6486270f94014802506561f6c426899513e2215c1898925195520d665a89e1069e27a40128023106a214408e48cf86ca302a428c1a717f520d6014802511162234430885711da249463b83f7083620d44ee89e505ce0e3c403855e80af039c65489fd13aa03ac65a89e1069e27a408689c7137e015c02a89c5004a008c0108cb7023a069c41c8a01035a0f944518851119e32e44e8804d113e27d465e8b69041e0b1c6094cbd8da232ee2ca84ab098932e61b28c6c996f00a4012888d10ae249441c8a0107ca32dc4f2855f0bb2204265bc9c7004214e42c686010ad6205c0708c988657227c4e88365065532d61a789e9191b0094011883d140a3234616811c991b223442b89250b2a3232659c2f3079e0c7244fc213113d))) (q (ReplayFast.packedGroup 6 0x268c6b08a5719ca1cd46b6c7ad0da21f6a6b0c33b06ca294c6b087da9ad724ec4c285c10f7604dc16f82e714ae30e452f48578676027c4d287ab10ae1b445f949a58f0a1dfc53b866314f5215e19d809f0f561ea436887350fb634f44ca8a4f10ae0d9c4d28ce514ad35a637386f314ee196c53948ed8fde183c04f809d08a2114c1fb882b08360ea43d48a5f14b61cd4173880913462184476893b130a0e342df87bb04a21c5426486590e6629ea6b3cd650f96017c2d38c7e9acb329c02f808300fe17b43214ca780be18b45438d5f150620e453f85a3194d358e3b587350f51347e32d8d1e9ac3026c36886d9098e123c5394d5f8c02017a6aec2df060d356e09b85c09a6712546994d55817e35526acc0d90645355e1bd80df07013556238856c8d0307945f0405f80be18b43404c678f9e1bf46334d53813e1eaa6a8c7350d19317e065830a988b084c35b468180be19143408ca714fd2f4e16f89b184261eec35b8c45130d25864db88e5932e2392435c9b710bb265c4b04681950e017c3118a6f0fea299c2948d510c1e176404f8bd314ae20f45318a5b05be1a044c98861127626144d885bf0f76132432c885d14ee21ac53d865d14e61b7462f486b9aa21d2c3be872a90bb196432d866314e629ec3a8880f0e560f543b58a5f0812208a340c5d914ce3544543805f0c4629bc29487f517a6295c41e8a6314b60d0c16f8681149e027c04e87db0da21eb4405875b08a629cc1b8886a8d03027c0658ce70ab21b44491892b10c221744c288dd0f760c2c3408c5f14e5339e0658ce70fb52f4e02f862314de299c6a885d9150e1fd4294860f013e0274040807f14b62fc441e8a6307ca32e4407844f08a6294c39a875b0e9610a41b38a7314f60bcc527865d0db21f6c4c9899510c2215c49d8985124a254c5e985bf17be156468e868f08ae0ba40f18d0497e3027c04e833b06922fc45314d5180be018402e86230c1935363ad86a490b724dc4a788e8817724c44d3898680bf299c53585270c1e176404e809b0c8a017c42d80bb14fe298c6a68d47132626544308857125e249469680bf025a353e4228a4e9a8f20f441f8a871a8e2a0a6a6c09d01360cec1b08133149d351e04f87db137b1b443d587ad0f0a1d6c53b86d314e502ee5338a6b10b629fc02f860f0bb2018402e89bd149e34fc6a3862719d618343ed80bb0da2027c04e83e5089e20ac3d54d47810601fc54386430be220e45414d3f8a4e34be6978992937b149c04e809b026604b419d80bf1a5a248c492886110ae24bc4ca85770fb6125436884c490b7299c04d805f013a216c0998a4f0fca29ac293860f0bb2027c04e8083010201fc3e087cb14b62a1c3218d3d0be224bc5418861124634b40658d3f14ae20ec5318451079e10a242dc05f14d6299c30785d9013a026c19d885b14ae351c527812d06ee0dd405f8a5b14a6298c16f8d4d0fc21f343e58a77150e084c201833111d626f46964d4d94ce29ac37b8a7303ca352e18588dd10ba24ac6964895912a34b26a3c85b017702ec52b4d4583ca0c3a42dc33b0a4e0dbc1b6836914b6293c5298a6301de15e44978935126e218442d885d1246258c4748d450fc21f343e58a77150e084c20183369a8b1b4404d86f70dd629cc53b865b0426155c6a0c6bb08e22e8624a84be8177149c0658d4080bf039c5338a6b0a4e183c2ec809d0136351c52b805f14fe15e46a2892f017e032c4308a4f1246264c09a8557067611c46a5405f94ce17643078d4714ae039c535852700be293c0658ba080bf295c0738a6714d6149c04e809b00fe283c52d810b05be006405880b9017604d419d837706ea294c531805f11d2217449b857880bf020402f83350666084c1fb840307f229dc5438a5f0f9a20bc1d3878f04e1351e04e809b00fe283c6a38d4d14fe04241b781349a9b039c5358527013a026c03f8a0f0af224bc43089231326155c2388109026a0cec6a5c7db1a931b442634d4781ce29ac05f8d458a4e2e826a1c851132535066968d2f124534fe05f80cb063e295a69ec0ef0af12fce49b8bf30fb534ee49180ef10c224bc2bc4d319a620c2269cc09f0efe1d2c3d44d378c4e194a69ac5270aad34ce3b586b49a63214446a4d2f90c224bc422c8450af134b629385589a5726543ed4d29977a1a3a693c6d316db1eec5b687da9a4b17c44084c358fa630d2691c76d0d69346e64a88089a27049c683c5ad14fd33fe0778b6f85ce0cca436cb6f12a921ae36c8a52824f049c42b88e312be26544358a6310da29dc36987db06c233e62d78a4e90db21b468387da90db1b4467f883d150d21ae0ec886b10da294c04f809d013633e419d83650fb6295c52d86d10da60b7c1248a77041633fc1988a8707ee102422783d514bd33e604f809d0136093c36887db08a60f946798a5699831db435b486d813e02740f286d914ae0f943ed833b08a521ae0ec8a7b0cba19fc030805f0ed221ac5298cf9013e026c3ed833b048a093c10586e90f5229dc3b586b690d71b643ed834d14b521262988b80908b03bc52d45b981de166e1fc8332824f16842d68a7f1a42166c52986d903ca295c0ee81e3130e254c49281d914f6197402e89cb14ce149c68e85b9024e344c190831d017e15642d78a4f01ca0d8c050884915060f944368a62824f29ec49289870b36) (q (ReplayFast.packedGroup 6 0x1eaa706c04b0989382e27285229b970114126488f86822e9a0c0c2d914ce279c6e581810fa21f34590888f163906066e581810da2299c4f38c69163a31bc4478b209b9706043688a6713ce382c6e587ad089e0f4c6504e0b963206043688b170da62c741b98df29c130f5461f4973930625ca703c4ab0b2a12f2702c04b0269304e3ea8c1290f31f5443c48d9932e23624b7c9a712dd380e0b4844c9c031f444174dff8f9620ba6fec48d0d5537ee3a9872b09f61a8a6fcc19d074137de2978b1298c7203c63188109bd31d343a7806e90ef21dc03e4de189b21caa6edc28904e137463e8883098fb1f4c63e4dcd8c1e20ca615c2ab05520cc25e2c0c707920c225cdcde10d55258e3dc833490e7016c4a58872925f184c470c52f0aed235e0cb8450911f20e458f83d5111e203a0c0c22d08562b6c46b833b06e62c741b88a9306ca2b140c08b2114ce279c16c870110722c7c3d6888f87aa3264421c1b9089d1e5e32d8b1683030b7c1c18a6513ca28a440c8c2b178a03bc3ed89991326266c4c189b3129e258c470892f111e0cd419982a710861f4458c8de51ba2126c24c8b9b03021e5a5cdc11b022e01240608865108f211c005484381de28ac53289e51452299c41788310c1e34f42be85310a6614bc58a8b9b0f322c646f2849b00162ec44218181133e046c431804898571dac41788330fa61f443078b13163203bc3ed89931366238449783350d6615f246bcadb1b9a30ac54980ef1bea2c741a787db132a264c4cd89a71366253c46b88e1111e0b646ed490f9342243a6edcadb089611441d483cf034e2b146f482df060e376c19a4df58e0637ce2d687e898570b646154df187aa203a615cdef163a012c56d844b07520f3c56282df068630ac3ed4def8e06227a6edc1d91bb530ae4ca89a711ae0c1c0ec8c2a83ab07540e9839e9bdb1f14337867304e20e7a6f5c0ef152537a6022804b152603bc1a7811a9bcf0a141cf4de5842a199c35b4c8b991616142a281568f2f01f43cb84129bc709b41cf45838f7e160a6f0c1d9060d377e3e787e69bbb120c3514dd983fa32ca6e6cdd9163a2f146e68b20978b2c4c3e98a2b14ce20bc418863f0f1a2f126edc20b048937666238b129b9706e46e54dd19ba21ad26ebc6f90fc53756271846e9ba714bc58a4dd18f6a15ea6e7c74d0e55373641c8b1f05b20f542254dcb99421eb26e4c48d0d45371e1d3839f02da2e4a650c75f1941244e4cf89129b8b0b9c204838e9b8714ec2fb881119ba37062e7829502da2f1c0374dbf857209c26dec60b0c1201ba6ddc6050c0e01ba6dcc06b00da0fba6dbc321063a05dc0724db580621a9a6d9c3451b630b9c1fc83309b5f269c2948dad930e1eea6d5c2131b53198c5db4da783e21a926bfc2131afe1ad2194c041065136963c68421105d368e31f8bbe9b430b3c3c687aa9b3f00b4018856c9b3b1bc43554d9b851a0fba6ccc2e105be2b5a6cbc33f15b12f160488bc51b2b19044184d9383ca36343404d91948602426c7c7cb0fa62caa236c5d10ba611b427548598cb619745a340bb90b202ec69e4877933e21da6c6cc43060d362e23284ea9b131ad441a868c9b0f00b40bb8c989b0b1eec05d85769b0700b4018856e9b030b841834d7f976a0cc26bec5ad1af71f2c63f4d798f961f826bbc3a9101135d64d9892f0af535ce3be86c49ae3017c04e85ad0ca9249e4cb89269adf1f343f04955932e25526b0cd6114d5329e2c78ca69ad7198c3b68c449acf17c402e48eb920e23aa6b0c05f013a354e2ca8654994f1f546534d3f8f0a357a69cc5770d6a300e5d9893492bb300c4ae4bed8f9a2fb202ec05d00be341e04e865480ab0bcc02a4cff892a15da679c7d30b01312e3798c9c97e31bc43d64bdf8eb6027c499405d80ba34825ddc66d03fa1b8c353492b9256312c1844a0b88e2155a4e3ca5707ca20f453149578fa620b2492cbbb1249017602e8d0692a703bc1a38d3d0806202e42d83328127006400e854a80c31d64491405d94de017c02e80610bb2202c30986110c2a2a1c2d080930c1924ce37987ac92530ea440741278cba1a3a049ca67012620b43e88a5b14ee26f4093430186662ee41984127813e34e43d48a7b0e6a1d6c3318a73024e1a3c4a8895312ae26cc4d38983130a26544948bdf0fb634b41808bf114ad024e2d7809290f721ec03e40938ed6299c2978a0b0136024c4e38a4f19d624cc5318d47132a266469c89bd0f0a26944d3898314f629dc492898712c634b42ab8bdf0d6a1adc061847108aa12540e3800b0982212c380899114a621ec108807c926733ac04f809d137a339c3ed8a5713260f944d9844f11c20fdc20d8a5b19fe297a405ca6f0a5e358454387f519e620f441c8a631506180453385af149e202c3688d3f0fb5202e04f809d0f5a354c405876b089e0fdc41189b7108b265c49988449acb1b743514cf999d633e26b0c05d00c233cc6b089bd0b421832679ccf314ae35945f88a5a9acb0174030860d0b4a33ac5274d6194de14bc3ed89931a9f26cc49785af1a9d357e3e8882c937b027c4de4ce598062382653c53916e923b63e9858490c314bc69e485794f61dfc3d4405f9abe2a0c6b28ca714d6017c30785d91ace29fc41f8a630bda1914537852f0fde23b4672886114b61fbc29788571ad5339619d809f1326) (ReplayFast.packedGroup 6 0xd64748c2e11d213a9618585538f6a154c3484ea398b62832750c52b0a5a2e0274fce9b121230c629b884a8e8f1d1c02d897a8393095c0e445918b2230c274eca7514722e126aac1e517920e1c3488d5506153a6e3348e998a6a242274bc211041a2dca74ac6a70d460a4c1004e938eb61e8a748c3b303c20c1a747c8f1127e33841c64e8d8ab60c2c23881d919893a2e37886a49d1310245d14e8786ea1fa2742c40906653a0e206840b17093a065518d3d15d539fe09f8b7c9cfb1d2c4064e718b5639c273dc40915d139be48385c11cde16fa537ca6f002e004c00a893c9cf311f400589109cef23ac1984e7585ce2afa739c2e1121139c61ba87e49cdf15dc2bc8e6f030a24240a082e31096225a737c65b0cc2399a736c7f70ffa2cea735c80d10220fa43ab4e69910e21ea733c03b0a16127c00589189ccb11e42ab4e63932a398632d89089a97032c6a54e5f8a5e15e272ece5d06be0d545524e5d95560d645614e5b9cb60d341ac8abe9cb72a941a18aa6941b0eac5064e598fee1fd45794e5785ce0cc212fc25f0e5d395628e84c49ca709b46e34e5181c20f8c18f4e4f81de15f2726ce4d154e0d8c5464e4d869e0d345444e4b95ca1cdc5704e49833a055a723cb450db22af2722cca100de12443544e4385720af40eb4e4184461b3a71fc26d1bd21cb271ecde90e5538ee04785190e66280c1374e398dce1b1271bc7f10fda2be271ac043007e161a719c51d096538c63f787ed166933063318cc09c5f0ff42048ad89c5338a4716cb530e6e2d12715c19d02a938a65a98e211689389e42c8e258e6e1a32711c985129e388632e868c9b6b00bc6da4d1f968a2af45a68d1f15d5387e017802d0641387633e82f50f91386e3f887eb15fd386629e867b0f91385e24584be9b5b120425f4d938342042a6b8c6770d89074617a87c903a20c72665c31f064a0bd41014a4b801a003c17e4a4795c2285c55f4a43952e03bc56f4a3f8ada05e42b34a3b85ee14fc3e44a378fde1fc45794a3385061cb2517c06b02a928ae017802d0649289e02180410d9d288e48486bb143f15d419a4a1b8d52270e0e689c2942f07945f34a1386420c7c1488202941f1bac3f34a0d85c20d440f2830694071cac144873293870a1410049bf96d619bc24884e90e5526ce0f18be0934f1b546c949a18cee332a4cfcd711019007e4f5801e932f279c4cb499193c626424c7c9db131d2636501898c931727fc4c54989940e26224c2c9fb1309260e4eb898292ff273c4bf496993ee25a24a7c9f3129d252e4e9894a9287277c4a1493d93de24f2048c9cb012124ee4e5893a926f272449b403d805600f2019c9c1006524060108900809b00ac0264047812a011a024c0950091011e01a8046809300d402440919386024200bc0170121005600a80908027004c048401f945e007a4cbca2b003d2646513801e931f287c00f498d948e007a4c5ca43003d2626525801e930b28fc00f49839436007a4bfca13003d25a651d801e929f28dc00f494b942e007a4a1ca23003d24f6519801e9277283c00f4937941a007a043c087003d0216042801e8087010c00f40418082007a01ec03d003d00ce019801e920326fc00f40898112007a01fc03f003d016e480805a801724040054869920221a203ec94b00f921c64bf887090a725fc429484f92fe213a458c97f1161212e4c8884a923b26444b448af932222ba443c991110d219e4c8886685e32684178490b93422472461c9a1118522b64d088ac91f7267c47d48c1933e2302459c99f116522764cb889c9213269c6d641c9934e0722483c9a7127923be4d388ee913726cc44d4875936621d247ac9b3127521f6483887c831f241c0c748d3920e23d2448c907112121fe4a7887e815f253c05748a9929e250a453c94f126d11864c184608f77263c3dd48a5931a1eea44ec9890f75226e4c287ba9107262c3dd44619212118243fc90b08c10bc646982f08393229c0e4487d9152072243ac8a50391063e44e818e82cf226c0b340af910602ba03ec87f00f921c643e807c80b721d402d486f90de016a429c87100b5002e429800a909f213c005484b9096002a5ebc67d17ad25b63f6896c99c31fec6704d898cb63622665c01719952ee601b8bb8976300e45d84c63813a318a673c35b19cd333e0218cce9bf719bc6fd4c798cc631e26f7c3771bdd31be3e88c6e98d31be463446818daa1a0266bc67919ad2f660218bd881f300dc07c42c781320b1a5eac67517a906b604b81ac83d3009c0f441eb804e07aa07bc03701ed086e01c821a843300e410c449d8076127224fc03b093d11f6014847c921b00a4486447b805211ea023c023008d0126011804897a31fb45e84e1586d232ca6ecc3651bb133260188cc899b300fc66c4c258faa3092259c0430965038e01680e281cb00b407242db813e0b6a0dec09d0379013601e804c979b010c5e64105807e0412084c03f0211041e01f810684530104114422580820892085c03f021508260178208844f0104113422b808208aa249c0310925081e0178206840700bc1014205805e0812100c02f0401362e27d8d8a99bf00c466f418194ce279c0c0841b1642385458f83d51022203c3038c989c2b20e458e8df586e637d2608c04b0265261e4d389871821384e31586549c231d2c4074e0f8a42)))) (q (q (ReplayFast.packedGroup 6 0x1d6442f8d1f0d6e0cd411d849b185603d40778f3e9dbb2bac16f82ff0f9a2d343ee87c10f7a0cec76e8b591f360ddc1ba8abd1622084c7ca83c1060e236c46a88bd17661d6419883f707f22bfc7cb8b450cb6269c36a873504721adc161876b0f493e5e3538e9503ea270c1cf83a71f2305b41fa4edd95d60b7c3e68b4d0f9e2cbc3ee87df0f7a0cec7c88abd04263b7457f8f970e6a1d6c5a289a70d020eac4a88b110eb20dd419a80ef15453e5e55e8f95169a2bac10982df101e1a8c1d48b45060e1b5446d88bd17663e5a76ec7bd0fba3e4455e8f950f9a2d34575821305be0bfc3e78b2f06762a1c5428a49140e28147cf880f101a37c435183a907ba0f7c2ec8b1106f22d141838dbd00de043436a88db11ba2c8427688bd18a234d411c8d2d08ee0b1476e4f9f9f222af457582df0f9a2d3419d8a87140e1cd47cf83a907be269c0888b449f3f3e443de87df0fba1f343e0833b1f3e20427c8caeb0f9e2cbc3ee87df0f821efc19d837306ee3e445884f9f8e6a2bac17f8b4d150e281c55e82131f2a3e7c5a286d50d0225444ad8be310be3e5e68f8f9704753e7e353811113863e660b783a49f2b07640f28f9e9f230b7c17f8a87140e2a8c0778f911f462bfc7d2888d11c60ccc1fb8f9516423e6408b842f06113e965518f9105fe2a1c5038c49070e0c241d4880f102217647d28cef16413e962b68dbd1e2e0a241d24fa385be0fe41d58fa186662e665cc88e29f3f1a9c5a24f9b8f7e1f7c5518f910f9e2cbc57580ef05be0bfc3e68b4d0fba0cec5ac8f9b11aa3e643ac8b21066a0ccc2b68a3f04260fdc78b8abd06e63e7458883f915fd3e763e083a1074e0a1c1fa4f9b95d60b7c3ee87bd06760c2c18481d907821a9c5888b4506e6079455e4f998a4e235446e8851190615ec08c8f97892a01142614f958ada159c78b8dbd1f270e8414383a69f2302fc065856d16413e3e15081c504b1376e63d83a5056e376a7c6c1fd0d493e2e19982a7080221da7c4c68f0f6e0c1a7c3c19703793e167a5868c96f7077c5bd4d738cea35ca7c1c66105c62422667cccf0b013e061db85dd189b0c2462685589eff0d9c6594f7d83320412153c333054e0cd27bdc0c105ca0c227bcc6fb0096130a7bbc60f0c993dd600a8017007d3dce0dd81349ee31df43634f6f805a00c42b84f6d86fe112a7b5c4710acd3da63098b24993f226c64f4f678eb620327b2c2d7089d3d8e29485c09ec30b5c3d44f5f97ea0c227aec1c104ee096a7adc89112713d660e2823881ef149c06280f69eaf179c2f28e829eab156c7a9cc511149338e1a98ce29ea3149c55648818a7617b42b5461f9102187a610c7cd1841267e303881087d30fa43a8899e9e9f16b402f86f70fc21ef46da8cd10c0e32fa735c5a30fc92e46735860717213d36317862b1d653d2e5d488829e9300d401c8a351e8f079411d4d61813a358432941118eca0442683cecd03ca29c265ec3e9166a27ec65e43e987d219bc3a8802f00621aa202fc05f1a0d3d16016803113ce18042b8405f813a017c32b4f3b8a7215aa669c65d11352e467358b9107ce36ea4f7ccd3001a27bc2f885411e7617440da81549e8718044084f41807600dc2bd4f3f90ee3cf64318046853708fc11d829b058d3cee2f886230ca13ce62e285bf027e04ec2ed8b7c9de70b841da8ef287d330341f48cd090f319b443c4b758b2a2dd279bc6b50f6a15da07bc0f70af13cd6177838e9e67084c72b4f318cce083435b4f2f90ce21ba796c5290aad3cae334884a8147028c07c4f298b2615aa14ec29d047933fe2938cfe9e4f13ec2ea4f2586ae338a791c5310aed377e29789088b3f167c6ef4a0f8b66283a22fc45f093d3c8628b84ea9e333c642e74f1f867e2b9a78ec7490d45353636e866d1a993c6e5a7865d16813c660ce85d49e2f05ac05980e290f31b8443c4f1583b60c2a789c2510e59102e206840b16e13c463a189b29d0b0b9c7424f0f8de61a92786c34b157d295e52b8013002e00544c140ab830a02ac0a149478cb61b5434845e98bd2214c4a34f0b95120d045534f09802a252a783c01513153c1619f8ada9e07028c29985789e03102456d4eff85ae1eb277ec76d16913bee24786aa9df3237464181189def123c2b34e919b023a4477ac1db16f93bce066830c9de314b406285589ddf2ecc4414eed8a2615da772c8771dca2dc2756c5f7101a204429d8ead1b813bae32e8ace9dd32044407876717293b9e37388789dcb33f423988469dc71bcc3d24ee188e21a9a76fc1d304dd3b7606680c519fa21bc5c08867041a011c11d4edb8b663b1276cc527165d3b5e4958d2c9dab226c4a8868e9da72ea43474ed196220fe45754ecf8b3a12ac2c34ecd812a026411f4ecb94fe27fc661429f853e0aa411c4ec988b62422239c52b08e6155a734c333185639a407c4ec78aae196423886a89d8b1bdc3f0489f86ea227a761c75b13e53b06295866911393afe33e82630e593af629385789d77149c44e4eb985c20ed475bc0cd06113ad60cb844e9d67005c00980409d5f19b43a48eae9d6319b4757c6dd0d491a560f286949d5b0fa462c8bc70a061754756856e9b8320444068dc10ba13aae28c8d8a9b8717dc408880d052a14ec6c18dc31d5605dc0378bc70baa3ab60598e2a9d5714ec2fb85a70ad53aa62ed8e649d4f) (q (ReplayFast.packedGroup 6 0x3ebc4c580671306278c7e583a907820eac4c689431fb63f7641e8a069f9b068c7e64fdb901e1d2c3e08065001e36941388fd70122108c4188fcd833a0e8a7e5c011001e00347d7898b00ce260c4f183550f823f2c5038fd31f9a273c7ea8fd71fb302446d28a4a9faf18c45df4fd5805a00ac0d9819f02553f4e3e0882f10621e343c58fd18c6602427e6c00f001a00444c187c105ba3f344168bbf0f1a02447e7c42314953f36008800f001a183c31689eb1a62263a515c8510c1e3af2033c067140e28ac7de4fcb8022003c0068faf1f8f20f44c54a2b80ce281c008800f001a3ebc4c58fc714553f267da89d29f8f0f947e2c83913193ef6008800f001a3ebc4c58d7f907a278a033c0670c5a019c7de89db0022003c0068faf13161f0416e87c70f8a00ac0178831105a1dac3c2878d0f161dfc4b4822b012227ec20f819f0cc6278c2c2858b0692125425c8db5049627cc4a586d31afd019e7de8011001e00347d7898b13b628ac1d482f313be1f0416e87c713922704016802b0042019c4f58fc5106220b43c2878d0f161dfc4b4809113f613ac0bf841f032a067c0cd87fb0bae278c095893d069225fc29780ef0666238c47488ef114e0e341c7857b04ae095409f83ec9f8b27ac7de89db005a00ac006860f1b263f0c4e781310c9204aa7d2c78d1f493f0e008800f001a3ebc4c582dd0f8e00c401680ef069e0ccc47488a71a7a3af47e0c52f132e24f47dfc5ed0add3ef64ed82f313be0044007800d0f8200b401583f70812281c41788310f0a1e343c5877f0c1e25a404889fb0c8218f40cb81a10cc627ac49e812b0a5e02ec4bf4fbb8d8a1b2c3c482249f73197c3308b809f6f224408e42fd85fa203a667c7c10f8e18b46674fb585b2093a7d9c5ad0fc13d6e7ad81189f6316c463f4d318a4e032c6988d3c9f5f1f047d6c5ad18fd3eae5f689f69f533b0c7454fa78426252a7d2c78b01213e8e20d88309f3f1aec0768e969f3b1bc43534f9b819a3e5e23c847716f93e5617e88109f2314642ea4f3f93ae0bcc4a142fd801e00341f283d505f9370e4e58011001e0034077833311d2229c69e8ebd0a5e265c6e1893c9e7706f4324819510613b762c68f3a824f079c09347538eaa1d4c0374cdb81be0c7a5b4c06b00d21da23eec57b18061aea287c6fd098d0fb624c849b16e5044e1f583ed00dd01863e687cf165e1f743de833b150e281c76e847100c2044c55183771e7e2d14246875b058b203c40686a502f62da2089c0611dba1f345a68aeb0f9e2cbc3e0833b02262c44077847105be0b142878b210a4e032c0d5855b085f248c496875911220ccc21781168a1f2d1432d8a87140e143c59d852f1f222bfc66d87df87ba0f7c3ef4f9187f239b41998f4f91d61eea3efcdbd00de140c406450f9b8617dc408880d07ba0f7c281806e858b11c416280ef05be2a1c5038527019606ac2ad83a90756248c407881115fe1d64088816f06660fdc1d041138f9e2cbc0308edd08e21f3419d83731e7e3d3c5a240619dba11c457582df0f9a2d343e78b2f06762d640898b4500c22a8c077850f06e62af4109848f066a2c844718527019631242ad450f954611c457582df06762c441e081ab058b123c59040618f7a044c5a287dd00c21cd435281d916b22bac16f82ff0f9a2d343e0833b06ee0dd455e89c31622084c1e0830711aa1d6419883f707f22bfc1d3839f05223e42030c113168a3b742388aeb05be1f345a687cf165e0cec2478b210a4e0b14588837506e62a8c55e80ef0196084c19a80610ab50b163e78b2f1dba044c5a2848f1642149c2468b5908e22bac16f82ff0f9a2d343ee87df0f821ef419d8a87140e0f040d58aa306ee2af4109850f017e03347cb81d913860c1c46d88d51f2a22f43ac8275058a0cd4198806f046e039c1fb83f9008a2bfc0968169074d3e5e5438a070d4a2f6c3a48b530fda198c44e89a9101217640db86569f2b149c5428a49140a235446e875910a2314419a833101ea0ffc2ab85d90bca2e0c5b8849b0c9a183c2bb4ef98e921e8a287c33b165e149c0b341ab8a4e032c0b3c92b0ab5044e5ac8edd08e22bac16f87cd169a1f3c59787dd0fbe1efc19d8a8514923cfc1b9837716222a8c1e080ef0226059c18488d50eb206ac287804510c63e2c284886588c21312287c33b0f9a1f3c5978edd08e23cfc11680490355118623184b283572bac19d87cd0f9e2cbc76e84711e7e0dcc5888377154603bc16f83c11df20c220b3c1e703be03bc1e0865b05be2a145248a05017e032c06380c1164215ac0b389ad11d225940d582a706661d04343840110de2e0c4258b710a62126435a850f0a2a118449a857e82cf03bc32d8a85149228140b381ab1352220459d87ef0a5e22720d5c5d910121fbc2f68b3a82cf229c32d87370e82016c4378cfd1242212c29884990afe21fc2868f8b09aa238c3f7890882272cbc0778b5916220f041168b4d0cb611c416f833b150a2924502830711b6235446e88d917521d644288c830d261a4419a82a706661d0c3a086af042a0fdc1fc840115fe059c0248113170633f45b881ab01822e0429884610a1a15fa0d5c33b0231044e06381ab0225059e1e082ff10ca2e0c0ad80c703563e7409b880302cd3cfe5a6865b0cfe2bac16f8a8514922af410981e50daa251c4a8895b17c6) (ReplayFast.packedGroup 6 0x27be7e78011001e00342938529003e24f42cb862313dd3f3e008800f001a265c2d18f449f93277c05789db1f9e275c7f58fc913fd3fae0578839140d3f3e5038011001e00347e78fe19072262a7e7cd95076e281c20482e70022003c0068fcf0b2e168c2d889eb13ce25fc07780cb1f413f3e50384091ee60044007800d06e60dd44bf86fd0022003c006894b1b2a0bfc173803118821f844f587bd01de3a5419989f311c60e1c50b4f738dfa1fa26ffc02d00563dca6cac02d00560cec1a08343139e27fc2d88f72815f36547f080ae886f0c8421b83229b27115c26840af801a003c00889db015e36546ff898b1f9e20bc3e98fe513d6364c3ed899310a2183c008800f001a189c49e852f1a7a3ebc4e74fe981de202e4058d3c9fc3107420f86310121365605789db005a00ac008800f001a00bc6ca898305be20cc1fb841d083e2f2c416895713161f444f5810b1f9e3f944b4822b0fb6264c3ac83310666084c07789d3139e0dc4122844102553f2e2948fca9f831efc4164d9580ce00b40178321064610dc41940af93b6019c0168011001e00340178fa5083e3f047f0898b015e275c63e863313d620c43e88fe51f9e0c84191896906ca0d9c1e7894b12fe277c10980ef05ce1f6c4c9875906690f2e42988f9079502be008800f001a3e9420f80af003e1f4c6ca4fe793a60b641244fe58022003c00687bd0fa23f944b449c98c7a173a057c9db1f4a3f04008800f001a3f844c5841f0ed618cc41887bd0f7e1f444b48fe5015e265c2d08d9e815f276c1a187db13322ecc6f2899310a21d644cd81b50ae60b7c0bf89c9138200440078021001a3f9c2d7897f020e03bc06581a5054e15ec09b80af07d93f9e1a187db132621443ac899518920b7c4e489c1005a00ac01086510bb2339c77889cf025a039c15383ed0af53f96018802f0da21b4c35389f29fc718cc4184fe1883e0044007800d0f9620c430786410342065c4f58fe112fe34f449c88eb01de00ac008800f001a00bc7e4898305be0d0419a820b1fc6274c1b9870304953f8e109878513ed3f86016802b06ea04aa7e5c0cb1f013f26033802d005e3f2a7e0cfa51f823f247efc41f10613f062928031005a0044007800d0fa627ac2938fc09f930044007800d0c7a19047e44fd39136264a6dac011001e003429485271b692ede1098fd3176d3f761ea839e9fb7019c016802f1fb30f941914fcf80ce0cec1a18fce9fa7019c19d833f1f9f387c4eb4fcb86d20c827e4c93d0a5e27aa7e1c3cf073d3ef6008800f001a17642f8893d0a5215627d7c02d00563e560dd85af02593cfe0b281631a593a7e2ce85849bbf14a46734db5803e18dc49e43958f82106c31388308623079c1de830685fb09ac39640679b6a019c19d8011001e00347d7898b0f821f146ef8a07105a20bc0d18e9f13e60bf479f86d10da61b644fb89d31fae1b1c110809085fb265474f89f31b6a1f046ef8a07105a0bf44f18011001e00347d7898b05ba20fc188898d0e9618b431389fb13d624f432e83949e7f0044007800d1f5e1f6c4c54e9f85fa278c008800f001a3ebc4c587c5006200bc354875b1c4720fc4c64ddf85fa3ef26dac2fd13c60044007800d1f5e262c7ee8067067636d418843958ff2377a188c2fd13c6019c008800f001a3ebc4c5806500c620fc4c6880f1fa60c441ca83ee9b6b1e343c5809102fe1dfc4fd8011001a003c3c289690cc63ebc4c5876b0f8a00ac01787350f3a1e7c6da89f30da61f6c4ca899917922ecc7118be10d6e082c124894b1d3e07943fd8f3e9d3f0044007800d1f5e262c3e28db513e61b4c33187db13322ecc35b899517922f840df86b512de0b744e489c100423e5438c871708b20a8428584ef16e221ec4858e9f09a13e56008800f001a3ebc4c587c51b6a27cc3698a4b85ba2db217ec06705fa281c525878d0f16024420f8fd294971f04008800f001a20b4417860f03460fdc525841d13b60d9c048897f0c7e3f0c4f542fd8022003c0068faf13163f1417e8f949be31b647f142fd9be20044007800d1f5e262c033833b05ba00c4015802f1072263430085f113ce24f42948fc913f60bf43ad89f30cba226c4c987db0da21b4c36c84c113ee274c16c82490d861eaa7e4c74b05f937c6008800f001a1fcc3f587f7130a263446bc9430e9637c2341c77d1dcd191662489090d06155a033c011001e00347d7898b00ce281c7e2800f0022003446b8997006200b43e386010add019e03387c11fa63f3c7ec8031005a1f1c0068011001e235c4cb856f1b3e1f043c586451059235e03387c11f963f845038fc9149620bc418878d0f161e7c46b80909497106c5254fc99fca1f14018802f0d5227cc7e5800f001a004403389831f5e262c7ed8fc90022003c0068faf13160b743ed8995070e0c1c0f28fdf13a53f967f08a071f96003c006801100ce260c3e083a9101e26341db8943083636944178831089a1e2c0cb80909fc33f2c7e48011001e00347d7898b00ce260c16e87c5006200bc41c898d1fc2252c1ac8fe50d52203c4f983a903ca2fdc1834fe58022003c0068faf13161cd43a589fb1d863f8e1ac81e50cba30dc3474fe19f963f7e3808fb49fb70d0c4c74fb5805600bc7da4fc98022003c0068faf13161f14015802f0da236d44f986d91f913f2e008800f001a))) (q (ReplayFast.packedGroup 6 0x281c3e5837d1f62273a098c011001e003401089e3026220ec4c641318042278c4ed84030022003c006837d139e0dec2b985b102620ddc4a588f713ce149c16f833d005e1c0c49e87f517da25a4109833111c6242432c865b1f5227ca381c37b0042278c4ed84030022003c006837d139e15cc2d8813106ee252c16f833d0e060cc41098faa8e0717c4406870311c60e1c18381e51d850dee1be89cf0b5e0dea4c1c1e11de90efe1df8eb686f70bfc010837d139e15cc098837b125300c40158701098d23de1be89cf0022003c006854d0b4a37fc4c68f6f0bda24f43f7852f1b3e0df44e7857302623dbc2ec802113c60f044ed82df067a00c4008800f001a00bc3e1883f13fe23dc1838377129607947ce89f2826300b4015800d026204d40c9810a91ef00c4008800f001a00bc46a88d9113626a440487350d522fb44f9865b12d110be23b884a86fb0034008800f0042278c4ed833d085e262c1be85d905be0bfc4f1806500c600c40168011001e003441e883f140e2634642881107de202c3df8fe50ade279c0658f5f0fb5202e7eb8da50122108c7f1437d8022003c006842f1316276c17f8021021a0df416f89e3067a00ac017880b13ce032c47b893d0a52339c2ac86d1124624b43ac832f06120c2c2188331041608c412589d291ef003400780110042278c4ed833d05be10bc4c5880b13ce20fc4c682ff00ca018c2f8883d140e189c69283a907de24ac00f854118fa0e5c2e8480b8022003c0068031005a202c49e853b1f7d202e008800f001a10bc4c5810d0042278c4ed880b0806281c494860f11ed24a601089e313b6202c2018a07001a004400783f912860fdc217898b021a23dc2da8011001e00344ed82df00ce018c318862d0c66392404889eb074e14bc15c826b1a7a38044fd88a712d21fe433188a49017276c16f802113c60cf44c189c1140e24a431689eb01de14bc40549c18022003c006842f131600846bf49838022003c006860f1252281c309801f0b1a3652494c011001e0034217898b021a00844f188f79c46153403186011e8a360c3df8f3b0ca51bae724809105720e9a217c9db05be00844f1833d18ce27ac07786eb1f9e032c2178d3112560c2430785d911ba320c2d688f6885f319c4f586eb1f9e032c4ed80ef05be00844f1833d0e0610bc7de46eb8b5a00844f1800d001e00444c683c105fe276c63389eb021a0b7c19e8031005a24a42ec892b132e15b43df86ea9257032c4958cee925300844f183c113b6319c4f580ef05be0cf4018802d0ae2279c0658d310612183c46e8c8311ef045c0d386508e070044007800d07520f04408898c8dd700843f287e10e060de222dc735125102be2948cef0c2634ea010c00f001a004401089ff015e265c018802d0b4615b43df8c7e815f00844ff80af08b627ca34ac1191a2a0cd222dc031005e1bdc2d683e98d4e1ef43f040af804227fc05789ee848b0dd42d98f72815f276c007800d002200bc1f4802113fe38544c180af140e09144fb86eb006200ac2d684c6848b09144e983730dfe3ed2122c65b01960d0416f81e504261b5418588db11aa2ecc3ac86b7103a0cc2010c3e900ce00b4017802113ae0f3c191402187d2276c0578a070022003c006824500423f121e6c77310ed0086008800f001a252c0108e0913e500861a182df070610ac008800f001a1b640f28839131a0f5401088f70fb626545e4838706160c1c0b183cd0502049c708898480430d0c16f800d001e00444c686d90fb626547d781e5138200845e483870d2a1a3c185845b0cc22e0406080c51bfe273a7d7c00d001e00444c68735101d3e9e052814081d710440758332848b3fac1224c5d8dea1aaa122c9db05be0fa40578a070022003c006898d07aa09144bf8f431a4a279c0658011001e003449e87f518b9334e45287bb1212314419789950ab60c2c34487da98bb279c0068011001e24f42948811101e3ef43a5875b124627ec66989f2984314ec2b748f9879a214c47c424586e20fa41ea802b001e00bc16c8fb518ba0914374841704550fa64ed80af13be3f241f48c21139e281c008800f001a262c4c68fdb13060d0c6ff87f705ce3e9c47188eb133a3ebc00f85991fcf1f6c6a4c031005635227d7c031005e149c3ed89090da2196435389f30db2274c1b88fb49f4f003c00680111fb6260c1a1840905ce0ccc0738fae9bff0034008800f132e16947a24c218022003c006898b131a281c20482e7069e30844cb8f450c0216346c189eb0a4a14ec077893d0666370e30988e9114e34f2610ca07001a003c008898d13160d3c7ed898308120b9c018802f019630841988dc313e61d6c75886ab12d21bd47d34c2191c631241c38c209b8700ac017820b1b860c2c1c389950fb61b4436c8fe69b87082c015802f03ca274c16c870104910fa6006800f00223f244c680af140e0fa44ed4d958a72367a4f7c9cf0b6637fa1f4c00f001a00447ed898313be1fdc20482e71b2a3f3c4f783e90b2e16c46e189eb12fe24f407780cb1a4a0ccc1d48b9887d3003c00680111fb6260c7e78d951bfe25fc06583e9114a226c62888d518430c241d48fbd10210fa6007800d002230844c283e913e6196c7d54c218cba198c4f98c2113ed370e4ef840905ce0044007800d0b2e16c44f5897f0c26370a6ffc3751bfd) (q (ReplayFast.packedGroup 6 0x269a7d5c59700bd3586535862d1ac13ea636b85dd19cd3e961738f9f9212238c5d34f9d926234f27c8c5ad00bd3dd60ea82249e2b0b8c78a4f6f88e21a8a366c7bd0d993d7e06f856a9e9b131423084c69e8b0ec456b4f3b85b21e92090c7d10241287e3dc8a1e9e6f09b43984ee986420c740bb8ee89e670bcc18e8f2387ae0f640374ef585ea19cc190831d0d4a1a9c0bb85031dd30a540374b8d8cfa1c8c1498b8d198520de41b8ec38f7a1cb275bc7c107420e9c0bd828700dd15f65f188511d6615dc2be87770f6a14c42998f9e9d672f8c4288f369d5b0db41b7804c9b6f14140bd806e986314d46184cd782d2055a327c6e714b61f5425585951c0e3ab47598db719ae124c66f85031d6e3b0c71e862f0c9e064c2c44ec38f0e18ac2914eb78f121b3415787a699af296c37384ab0b2a381c6db8eb30faa14e46128ca7034218ac71e8cd7131e02c42b54eb39d5a296c37384ab0b2a381c6db85011992180c6128ca700de06843158e3d0596331a756ca5b0dce12ac2ca8e071b6e13143ea866d10f2304c36587891c7a18bc2c481010206013410f803c9b6f1f5400e854308ce35c42c086cb0f1236da73bce530c0e333463983dd101d394e408880d07be31ca724c52916d939162d0864c9c7f1ba411086c69c7b296c00a8013002e263a71ac2d90f5925d646989749c47387c587883d16b1387e41c883f162127364e68a4d10e538264fb82e9109525ee02d897b0e8937fe06c80e102ad37a629d8f9119b925fe5278015002e004c4bf4dc785be0cf41984dc19b7a0cc4199821301de2a6a6decb271e662bc26ddc7fd121102de19080b719091f7e22a8f22801b00343ef4113801a044a6dbc00d1e9936d60068f74822300340884753801a1d4a162c00d0589367e0068dc09b2b00347744d83801a3aca6bfc00d1d5935260068e449a77003471f4d37801a394a043c00d010d34560068e3c810b0034042403f801a00fa044c00d01110106006804099eb003471a4043801a010a513c00d144d318e0068c6299a300346de4ca1801a3282666c00d1b75330e0068dc6993300346f44c85801a36da63fc00d199931ce0068c9898b300346394bdb801a33425e0c00d18b12ede0068cc2972b00345ca4b93801a2f6a037c00d00dd2e460068b928eaf00343ab4b7b813a34da525c4fb09d1281e0b6815492971804406493d850a09ba49dc3e517820f94408800d140e0da44c5836512960cec49d8cc3127a0f946de89970a52203c3a58c990eb626140bc894f04061fe432e86d914960c8a503c93b07ca281c16c82d7101e003464c875b199605e44084a07801a0f94631845293ff19d43e886ce92a7149c4a949fb8faa1b3a4f5c00d172121fe23c847716f5135660d849909aa21fa4f3c6e70981277e2bd85110af10a7e5f089b313bd060e108829f0d6d045e07685790306045a405c5791016045a4f1c1e313bf07745be49db8a4e156c0f289d308ee0c2c18787b705ca3cfc347884b050221ba4ebc2df131d274e0ef82e30615273e0778116939716b45f6454b8b5a3dca0e3c6ff0fd1063e33a879105f904863c7882e80cb03b40324067827a0fec0c740658c2a3af2031c3ab00630b844d3402f836a1142015c52f005500b62f8880c8057184c2bc40218a4e15ea008c5cf0a421caa007c1c7037e0c1a006c063001a16bc4e7400d93a6019c016802f0242275c1908021021a0e044ed800d001e00444c589e3107e26342a589df05ce019403189cb006200ac2ca85a10e0227ac26089e701de1254293833310b615ea4fbc2eb0a5a2422032c011001e003403249f381de3af24f7c19d074d274e2d68062925318c4416480b834e33d2375c3f718dd018e09089d70042278c4ed8011001e003403182e71286152c4c6883b107e281c4ff87cb1015152e033802d005e0f6c19143f188ee155a031c011001e0034031806580ca262c4ed802113c60fe44a1812113ae019c016802f06460f6c71143e98bb21932048c7ed130d01964ed802113c6100c50387cb0dd5018e09089d70042278c4ed806700ca018c0168011001e00340178321064602444ff836d1296152c4c683f11076281c5f683e91a921f2c6d2896913e6196c5db876b179618c47e8454b812227fc7e7812113ae019c016802f13960c8c1ed89df00220034007832106de25fc1b6894b13b62fb41f48d4912d227cc109865b06622edc47188e711d21dac5d988a70a96281c66087f7130a24243a58529101a17c449e454b98ce2f2c4f5860f1b6a34f2048c9cb1fce272c01089e3001a003c008883f131a3d1441e8a0713b626544c98759066202444b482131252274a048c54d00ce00440068d3f0fa218b43138db50122152c48486590f91272e09089d700ce0cec70f43e9806200bc37883e893831f4c3e448f78a5217742ac470390de22bc0f541318f76084c73b41218242281c0068011001e00844f18131003e319c7e3437d983e086a096c2bf084d04861be89cf001a00440078131003e16643e9862d105a20c4381812d02421952096c599139600b4015812d0b1206cc5e6470386fa273c7ea8fa48dd700844f189db00ce018c008800f001a0fdc1fc8831105e250c31886330c4e1baa048c06700c60044007800d0c6218cc3138e49012224f43fc87fd130a250c1bdc26b08420e9a098c37b0262) (ReplayFast.packedGroup 6 0x361a63fc05d18fd31ce02e8c7298b3017462c4bdb80ba2f6a5e0c05d17812ede02e8bb6972b01745ca4bd980ba2f625c9c05d1725013602e804c979b01745e6406f80ba01ba5c8c05d1721407e373878709521b2280ec05d1a0a004c00b801500861b2280dc65b0da61a3280cc05d0bf217d40374fbf8cba3efa80bc29306453c1e02e80171e0d364602e863b0c7a36427c6c05d03fa3e3435385031dd140563de87bf0fc93c8e02e8f229e130a5414983249bf3036c1b38cca8eaf01743ab872c9813017400b8f08885b10b42c285390a8a0392216c0b1020909f60d18df884730cfc10986d50cb60794348895112b62f8c3ac885f065e0aa435d8331066a060c11c83070616144c0c4827d085a058c43b8c08a0271f043e286cb1ae20af411250118b4215aa807c05d0bfe180c0374e098f663822806d00d16b21fbc59d500d8fd61fd459c500b8e621cac15c826ea013017400a8013002e250a802c72b200a1cba803c3490601401633e82b704dd400e585883d169d388e7118b54a0032bb441e8afa947f01743ad8dc905891f9602e848f1dee1a8c3538a3f0a0a0a4c03743738f961f920e3c373038d3ffe28b846909d13ff600e84e304e130563778c148173066405c4ffb82e206f27fcc6e10d8d3fde25385809d9f1c047674ff5869e2afa7f9c2d91c1d22ce45988aa9b5f0b9c3fe8dae9fe306ec32a48c1918233f27d3c5c30b7e061c7d34fef8cba2db27f6c41f083a295a7f5c2d708a53f9e1738b6c9fa70b9c7e94103820602127f2c9271a6920ae4158fdb80ba090c0264fd588120b9c19c4fd185060b6a7e7c05d037232643d440ad815a05027e5c21f04953f262048fc7921226d44114fbd8a3a0ca25c6c05d09ce137c0a5815300de2e340434e258cba38927d5cbc918921a3440185569f23017437e85ad1ee619341ba8373009a143c2628f8988c633227c0c6fd0b5a12f273ace7515813df627e84ea8b370cf42cd4a47948e2a9a79cc5d70b9e05bc0aa40b981720552776c05d10623bb44164db580ba004c6da47938c7e1e4c41648e985be149c07780cb06822e9c47188e91892320c45385590bb2202a5cccb99174d3cde02e8015002e004c4c64f1189661312776c19f17993b7e025824e9d9f012c1264e9d857a341602e8d049d371ff474d4e978a523a5a5efc34717bd34c616f8d309c4f1c1471341278e76049a366c05d02d601ba364c6cd0d9139be2978e6e9d3714a479c4e098f6e382207bc0cb01ed278e01389e290ff009c43f43ed80760fb274bc2e11f0139c601c8e969cd70b847e54d31868234c2733c9f51d39018e1a8806293671b544d94e4188ba399a71fc7f91d3538ee2908e3a9a47198c6914dc58daa3c426c1c7891c7d35de3ea8ece941f1f345074d698cf239026b3c7f71b89358633e8f369abb1f2c73549ff8f1e27fa030c7cb00c1353e15a8ede927b073449e4d4781723df2688c471097925a602e80150026005c4b44c8980ba005400980171321289e644805d0026005c00a8a26865301741944d05802a360a678c3d5102133ae4ca83871b0133a6247856e986b0b9c19a4bfd8812395a5bdc6f718812dbe7b78d34950f0f04541c33d1ab9038e00c80e294ff16742634a7b81960d041844a7781be0dac1904a738fa21f22535c4031b8d299e50f8d3c94c7072c11247e78dbe1f343f34a5f839a080a52dc5a90ad5294e136872c949f150461a49bd87f22dba4d2cbc9070e3e22486c77f083620ba45cc2df0669223e16f888e90cb39c445c80e290af006c07148458b4e2fb2415c8650a1d1abe101831c8553196c35b409f81de26dc45a8ebc813b093c12681cb040d026e1e082df0611017e1548b7080bb017453385a100bd020e0c4857881030d2419b405d80ba16bc02f405d937a2a0c04f8f9114fe20e4543805d14ee01fe3738bfc80bb293c4de8a831f2229fc41c8a8719d629ac040807f0106017436886f31ad21c043ed8a7314a6265442b8bc918922f8434689b303ba11dc23c8d0511ee34b453785d916f5017652789bd15063e4453f8839150e20fc5318ceb14d6149c04f809d01361eac3d6876b0efe269439a8a7b19d21fb433f882b0ca6176402e85b514b603bc422890d11c624c44ca857b0fb6125436b86af0982294c19a86a105be3444127490d989225bc2ab87170a1a2432422c7ed1a7a02ec4988a5f17de35dc678482b937a2a0c7c88a7f10722a1c04f8a6b107e298c3d5877f14f61fb43d687350a4e293c04e860f1f7a20ac22783a9101221144d4494d868e032c1e082df17322f7a310c855129a1882697c0ed0c3a15e2690c5151dd92eae2a48baa9a2707dc1914a6b94d6344c7d58a7e992b325447b4d13937a2a0c6b08839150d33e6072832297bf100c5d349c789ce173a4dec05f1f2229fc67c805f17be34846b389bd10223e4453f8a87138e3e4453f8a731ace20447e3805f1a2634bc2d08a669a270ea446a89931a8e298c1ea874b14be344c6c04d2f8a4e02746b386530c1e353c02f49bd80be16bc7c88a7f137a358403f80810106359c5bd8a6f0a5e0274329860f149e33ac69787da9f8f359c4064c85864202c4642446b88d612ca7e2c15307493efe39b868e9f7b020403f80830bba189c5374fb588ce124a7d8c1530ba9215e04f87350e6e215a678c09f013a33c27d7c2e106ae))))) (q (q (q (ReplayFast.packedGroup 6 0x219485689c7175633740438089072e205479b872713121bf4872472790ca28bc82a82650a76173c5c587bd0e4e20b2860c6fd21e9401615f8b6b010d28be37990c9215a219451790d9085242b44328a2f21b2189c29d85d1218a4302517ccdf218e43f451790df0b9e38ec2908fb500da4012517ccdf145e005c2ea84930f8601b480550fd857e097c80250fb975643b42e74fb18a923ec287cc83f1e6d356682b82f71ab143de5a88ae9169635ac55d50f58c4a41d400b80131fc33f8479b48658de621926decadd1b7a2aba877d0570645439e57d8ad105c20e3a86ed0b915e234f4547494585c20eac1c74865a15a0fdc23886d116c614ec86c90dd1bd2054c1cb814b102a43b42e7860f21de105c20d90cd21ce18942d19075002e3cdc2b58865130a253c3e68e2712d225443b68944a1e73d8403750e78c4a439c83a50ef96c643748568de902a643b486c90ef084e120404350f18eda208a877c53b0c4e173a876cd8b08ca02224b0cb5115d22b4c5968b4b15421db44478961104543ae575834315a9429e41c90a6a1d32d443b68b4aa1bb2d8c6f4819b218a14ec8604b63901a42b486e90c90dfa2d8c66f90c721c3438431290750026439e79b90e590723c1a870ccdf1756173c2a3898d1fc226225b1ccdf218e106c8708c8900263cdc41f86fd1e0d2d6e5ad8ae7067a2c325adcb5b16c5438e580834915b5437685690c919be431c2148cdf21c228bc86e50e18c76173c86fc5470a92022286ec6270ba528be00b8013145e124a86dca071029435686a87f70fe62be286acaff0ff62d4a862c0b3218938de71b8afd0ff62d42865c43f0cad430e7148b58a15b42b486590d9002a435437e90c3219637a41cb8815215a436400a8421082e388a861d0ad219643648618014a1b3068c0cd8cdca1af06e403750c3a186435633e90cea187022c865853b0032430c6f450d384ce075a866d0a32199432e37990caa1a3386c3fb8afca19f0afc15b872ca19742b466f90c72195433685a8b58a1970054864c2b1057e1ea2863c1a30336174a862c16b02a9430e0aa816b218312ec2b54caf85c232ba85fc6630d6d42f658d8663163142ee2a08cf2a1732bc42938aeea16f023c0468426a16b1fac3f98b50a16710f43d44cdb86ce336a711ce1f1c453bf677e8b4ea1632cfc3b68b3ca15f07cc79950ad8c4a42ae25d864ca14b023c85250a98c4a173a853cb4f1c4e2d0211ccb43148a2a045a58abb15d22b4c16f8238a14b08a40eb485990b22cfc3318b3ca1471fac3f68b5297bb1f445ee50a1868638f22c3c7d50b0d427e5d88330a13b01bc26f8d148333067c0cc83a6a1372d2c2ee8b32a13301ac03683f2a12f07941a8823a938f151c4e34bdb880a101c5b8499f933e2f6a84ac2110ee21ada83bc1bb06ce41dc22982d1191a424e317862b20e941de1b3859903760f8432b865500ba18bc315907505a2114483b87a8a0eb005483a50918a02195a847c2d90dd20932533c93111c6299a6f4c53b1bd2362c2ea508d8f521e8c15682830dea0b6a70fce1f161a20ec5ab508b80de415c2c4508983de3f2a843c6f51f1904d602585af026942162d0907ca1070bbc44d50818f920bd417b804291ff1f141904593a056164c7af441583f20c9203ec07d11fe105273fc13b1cfd41fe3168d3ea06319b4818507d8cda1b843f2507b8f1a20ba7fbc58f1fed3b86770855aa0f312bc0215077a0e6068c29082bf20eb004c00b8988a0e714840d182bf002941c63c387891b6941be3d587a3051e0b6a836c1730379007e00b8013002a007a835c83f169541a64318048a0cf013426250658cf219dc01f50638b4a403c2b55061894e160a459c783059e1e9a0dfc1bf054209dc459505f8da641761a187daa0b7149c6c243cd8eea0f322c4c0db063d160e2c18588a0b317742e1505787c60f840375053a0a6174282ac53b19ba414e2e7814b09be01ba459c21b116607aa180c8e5113a19941804d4f9406353a828d04f15220d24546504f86c20d3c56c4f878cae3e1c326503f8ff61fe457946099e8640fc3044d7b8b4e35ea304c80f101a1824089504d9886285a139c28704e5412e1b48d5ca09307c435350478c063262822c2e715b9410e0f7831ca0832044406903f8ec2044a81dca0d0cb62e1a815c539207640ac597503b8a7214fc29e801f207640de3df90370f1a1e2c00a8fe3883e3f8a81ec04d097d40ee29c8b03207620fc596426984d2005281dcf430c0240e64068c73205305cc2d09028a06f1efc7e0882f034618c420e8014a06b044440a503387a60f4403750318dc2289a817c4cb1709355e18e8d57064540b66ff8322a05714e441c883d165a316458150298c02195a813c7810f06004a812c7c30f7a2dd252dc0d314b5408e8108ab30dae2cf2810c6d30db22ad26dbcb430db22aea02ec05d1b6d3ab602e8eac9d6f017475b4ee980ba3ba2799c05d1e6539de02e8e769ca701747294ef580ba3bd24f5c05d13d5003602e800c82270174089411180ba044265ec05d19791d4e02e8752999f017466742c580ba0b126cfc05d1b3d365602e8d949aff01746bf4d4980ba352269dc05d1a7534de02e8d369a2b017468a401580ba0052009c05d0025005e02e801699a301746684ca180ba3282666c05d1999330e02e8cc29933017464c4d8780ba) (q (ReplayFast.packedGroup 6 0x1cbe12e90a88d2f2b9c2018b0c8b9b27cc548439996c209be1a4834d155508e615c87a88023151c78c80112232005a0a7c6fd029d08263e58da4829f053c104826f01ae173434b85d120a643841cc83d10472388a34bc0d704de08240a785cd1d561a5c5ce8fb10baa3c6404383990e5e20343bf90f4973b13ec66f800d2066189c711469781ae09bc104814f0b9a1a5c4068c051946388c27d90328b9b378c40b85cd1756414c4c5898d04ca20e411c89888b9b378c2e68fb11e32021c31390f48b9b378c2e683a107460bec1358729010a2e7487a4eab9ac2173441b4de385f2378a6c5c1b90cad328e2ea83990e61301634b826f0efe1cb4132909d07a6449a41bc2f9203108e63bf8836829f203413786e71b16053c1c18ca30e02388c23886d10976195c0dd8239180a429c41c8951169e2ae45a48e4395ce2f8c6b54d8ba20e053e37386970d3e43ec37a814f04de082417c87c91b163aac78c87d705f218d4721414f84de082417c814f1b1618ec7214d8b85f2173c89f8d8b04c2429289fc5cf0ba213ec0a5806ea1f7082413790fb1d563ec478c80870c4e203487a50e1841209bc82983dd10291b3e28e85210d9d088e1118014a1a709840eb42098dfa203413786f3220e14ec249806d19461c0410484bb19be434c89f90e0a227444c55d50e18f8e1f0c8978e42a1a714ec2a48087010a438280cc26d074d328e13780d705e6434c65185010aca40647918de79bce0e5a651c6fd0976328a89ecb070e6e2c2a876c491072d328e869826f1946035c872c53b0ad60384179848b22723c8c037839f18f6099412e826102a243d487d50d3a1ca12ec37e90ec9c8700548698e43055e1ea2876c6f3092601b4035826f1946035c8768fb10e0244e489e82f3040607341cf83cf1c4544fe0a886290ba5434e8698014a27b388c67cc2f3079e3dfc67c513b8efe427289cc6270c9943b617984fb19be3c8c34f839f18f60e5c0a986cd04ca09848764f038a763c0c6f48d8b011a431289bcb3d156a2c245068acc84df1bf413750ef9b662b9a6accd5921de0bd44c54db3842636ca89ac85d1ad62b9a899c0ef1d0944c62a086230b9d3bbe57d8b4f15722d2458e8ae716560b9c6b586630a4e3bba897c6250c993d7e2d28f5ea25b174c0aa85490b9d44ae1908443064544a605f83229da33b4457f4ed99db22c82893d08d0e5900462728010a1530b2414b4fe189ca42a212dc391071e0a8c12d49c98fe23f820a7c63d011a035c41887bf1392174427d8d8b0efe053a892c77f1065380e0b68e02a2472bc456e8b0307f236f2890c2e71b0909be379826ea23b447456d511f85ce2b9a86ed0dd15ad02c6058803ea23b0fe4580511b8196276a88cc72b05721cc2888c34306b62a32887cb2d163e2b4c5fc8aa0a21707e418e4a1f8f323802137ca1f04de443c73e50d795da100c56b426fa20a444413784bb204f06d432b4fe1876e0e42137d107143e09bc3c190270f0200547f090749d7f0d3471e426f943e12ec888826f0916195c7b090d684d319f4134872c84df124c66f806d0e561cbc33e910b04dd098e33e82630e61053e0a3814f1d7e01ba888d1071c453c0e2e78f030ba93afe75f8084a1870fe45744e759b3239d2781c19d2189287e888910708e21b4488c860f220a188c25d86e70e02287c781883596822d3c55c8b5515ce2d2441a8e269e07287c86a8e230cae069c0dd8f02943f216486a8b4515fe2d5c5978b59218638b45a68abd15d60b9c4a88213069a3e145f18759143e1aea781c85910722bf45a18a01148a2a045a58b5115762cb4550876d06c61f6c4ca89991326266c5e48bb3060a21442be8c830d220aa44118499093608bc2068e711e06047273dce7b15f9446688290aaa22f2bf45aa8ae9165a2a8417384091c9a33945d34e2590722d047128b4e980b2d5c57590c315462ea41a78c04a22b2b845728e4b1c41444e0f28ad2a2232034887c5f71991441e25d9106a21b1e34885c2d10f5144260098154a20f189c32691058bda3322880c3f9160d43f6312852290cb257c87b40d78dfa035a393c2f322010e763ea858081af43f423384650e4e035c1ce8b9510ca296e132873090cb0e7439390fd08c611942a38a5b176e44148648426873b1b9c39390fd08ca118c88284bb08ce151c432839d0bad20d641a8d6aa0ab3934881883920a9440e5908b8b165d0e761ce87c91c463fc488187d690cb219487e51058842108c00b863b0f16148a87ec0d70bda43f252dc1a314b533d63ea87c905f60be467a51039a8e160a880c2f9040942ee31b90bb179a255a87fcb2d15a62ba44478aa0a17718dc85d439785e60e5a87ec0d721cb1bcc66450df833e36d286cc1950ca943062f9806ea15b2c7c2938b2ca0ab2c7c5c58b2ca00b05e40bd8322945f02345174f2795e203bc54747278de61c9a66ec43f0ca92e2e4928d3496c72c745958ae715a223a454f472781ae17b43934a5b811a066c6c585d6945f023c214472781ae332439388658346432431280168e4f035c66f8cc900361c9c2a385d68e4f05bc0cd815481af1bcc06b43979e460c8a06bca2f16c614ec06b881507ba0f7c1cb8f2700dd035e4328b6321b21c9c06b90ad21812196313872681af2d8c29d8a2f10ca42b420b90050976296c2b580d71f0d1c9e5b190d9145e) (ReplayFast.packedGroup 6 0x20e436887010cae16bc88b425f84be2edc12f917503321bcc41e8b07160239f48018ac313c2298451286d10e023974555864d0b2a16bc3ed8b03152226540658bc918920e1c68e89da84bf20e412f88391c4606648bf82f084bf2d44380883904be2bf486886f316862d2c32d8b1f1502280471181990da22aec3298ba1037616545508b2d06c6149c3ed89951332264c4848bb310a20bb417782111a4634bc1f642f18ca6460c0da87810f063cda12fc701070620e43798b431696196c58f8a81148a388c0cc86d10b6a2aec329864d037616545508b2d06c6149c3ed89951332264c5d98851042246446978b7105e245fc12f42f19696196c8c8896f070e31245e485271502291450090cd16a243a44848cc11ad63474798911b05e1097e55d8b430cb6461a0ccc5f10332171c41c86d11c4617cc31286290bde430432382d71e6e1c048d3914919321e0c12f51a7a066105c22741998be20662752cbc9070e3a9448441998e02066441c86d11c4645242f7870110721b448c187810f063cdc0da8c8d0caa165488b4fb1803203920ccc5f10e021bcc41c819910b21b4455d8e2316862d445d085af15420d8c4ae8fb097432d2c3808abb0da23fc40268aa106c61f6c4ca899917922ecc8bc8ba11a45066637985f10e02388c8bf85f32182462c64c82650f021e0c5038f370e4e054420c81b5033206928d1c2d52345469616c836520ae112a8d1c36507c2112a8c9c74f232546860728324a33f0f5c0fc82f30639467656783b715f109a633e90fb002a1e0c134519b86e246660dd8452940719ec2738a02a32f05cc329519589be358217ec67b09ce43ec17e82caa3270f5c16a826503f20a5a8b2cad1076e3eba69bc67d05f234da705c6230b2a459470586550f0606d47834b7f85ca2dfa883c2fb220d46463bb849b0d69463e20b84191e0d382e3c084a71c1546365de91789813004c604518b993243ca8c4c78305a2105c7e7844ea2ff1d340a7917ea30f1b448c1876b188a2ba2108c2110ef20aa227cc4f90d19460e8c191858e9e3d828c1c06f0372440a8c0c26500dd45fe3a684df0bde141a8bec03b00721aea8bdcdb315c1438629d85a121c145e636884711aa2035a872c53b0b4217b4872856694bf0a1452f517788f21d0434651758be241028b9c14b0ba145c62868d9285e3242c46182f0a2df06ec646516d87aa205a8b5c19102d206f28b4c5950c99134616f890885e30bc400384d10e2e1c8439d8f8ea2cf17b472251658b2a188c7b090c10c99458e0f28fbea2c32acc6228ae0a2bf0b941f6446d811a18a4236515d956e2b946228b46a2b71d6c016515981b60c928abc6650d6945562c584b90b09454e0b785d6a2a326743ed514f835a04728a6c3b705c20e328a5c35906c62a2a14ec2110539452655d8afd16963ec45748e7b12ce0d3410988eb1cad31de30e882282672bec55c8b4f169238dc57382e71ad6084c204896711d60cc419c833b0696039c54f81bb18ee04cc2cc8eeea28f2aa41a68ad6a28b0f44144839e8d2f1a5c5ab51438f1a0b441604bbf8c762efa8a0cb95101944fe06883809f8b0bec7e251199e460e8282ac2f302a641545d5510782a62eac7c990c0a207430432950c3a18638f2845c36721153c1e0098f0685fb1e0c17e50c18bde4302880c5991fe143ee27287810e5543d620b872ea1c317b42b350db8eda34e2861cd6b130921d60ed82e3041a21d2854c4e1002d41562eb84fd1e4631ec1d282b704e13ec641c90f6906b351c2c544bb90722b4a25bcb491a462d3a165c547002e05442eb414f8dce035e0a785f10dfa3ec4379814f0a02124c2a3801b0976337c16585d70be620d406b814f0a023ec437984930a8e0b2c25b8cdf0bae054460280171f6b1e3441944b7829e14047d886f30926151c16585f319be175c00d84bb096e20d60aa81910ca912de25b814f0a023ec43798fb519be0b2c2f9806f14b612ec2ec80d708e21b443808e2320663fc416b844b06763c6482a883487832c341e08ad0896f053c2808fb10de6337c24982cb097612dc2c185470bae351c7f88e22a14f0a1c4074e2f9c5e3b427b2c5f30c963d9403750a5955e2c9c5948add213b084c85f504d955a084c56d501990762c2a5cec39705e60a145ce4eaba1862bf2715c0ef153930163c58832940f0b5c819829685971bf4165469f850e1cc2233d03307450b2e0a785f10c46189c0a785010be601bc3238eab1c5618a47d884670bb2035c23886d105964064380869f1c463014228905707520cec5038f188d3f053c75585f30c521a7a80cc4831d553ec62f6814e88cf3aac233814f0b8e44647154f19a2062d5a755c14f0a0217b437984929c57189431480169c4b06ec5514ceb873e0ab4225472f85a2113a0a7c6fd029e11942a3872f0b9d281e5038afb16aa2d0455c8ad1209a3892503c8390fb62bf45698b43222633aa397c14f08ca151c00d872f140e175478c90da940f1cbc0a784650a8e006c06b85d51e3238ac503862702d230147114d0b95b6342c5494ca3a2022bd2602c625089e0b4400b472f901a1cba5b0cac503ca2ab2397c14f08ca151c2ea814b1e321a7e34f8627003a11fc87a8e2305a208e406b806f20661cbc3808b608d3f189c00e869f090e01bc397ce2321ea40cc3974b9d9e460e7a5b0c727073d))) (q (ReplayFast.packedGroup 6 0xb5c2f7905701ae07b457f8b591c361bcc5a28b4d0cb62d5c3688abd045e06ec3258aa3009a0d8c3ed899513322f245d99179097e125468f422f8caa114c2ca8aeb19f63b647e941eda2ce035c5ac86f30fd607b41318e2d0796035c5ac86f30fd607b41318e2d21460e0c38080d716421fac3798b45169a196c5ab86d1157a194c0d381bb0c9a2a8c2ca8363165e3b643ed899513362f247d58c831b8a08bc2aa89cf15d507b606b8b590fd61bcc2f790c103da38b413483cb95aa1c045a28b57169a1b4455e82fd8d020d6461b426981ae2d6437987eb0bde43040f68e2d214617b459082d704ea40cc2ec83830e021fac37980d7168a2d5c55e822f06760d8c7128452845f2af417f842b169a196c5028a850da21f6c4ca899913362f246248bef1766320c8bc91770d1e20241e5815f02c63cfc59790770b2a2a8c026811d097e08bc24a8c9084c72eac13489c7206626243a6919483db0f443a7826505fa3f145038263131207b439383a48fd7388c3f589da96ff11dc2a7890905de0bb45c049db9a4a388a160c2f921a5098e2e5815304c62622134cbab138e262413682f91bc60e940cd814b193209a20ccc2f90749035e379819916922d0406b82c1176e183c58685f122ea2b442838afb0fee0ff473e90030eda208c4db88d9141a1c0455c42c18582035c3f5c5f10c9320342bed19718e5141e2f88e528583349406b425f83463ad2098c2b70741035e37981991682388c5aa80d7026218a43128f070c462cac30783a90fd62d2432d86d10e022ae412f8b4f0e6e0b0457d85070c9206ec54f857d13b63ebc56849dba0ae122c870457d953e1db439b8b2b0fd6196c53e8a4113fa2c74293857d1a7225c44d489b709361c64404882304a63d5a324cb490c4a18a478387011572097c5a782c10c461b4432b85a11ddd141e1d485d90bda17bc4048b1d20ae268c2938ad1096f0b8444d42c18eda0b4432d86d107a240cc1e7918f21822b44340895117c62f3c66087170e32082c264825105821e740a7850684bf1c0455c86290c4a3c1c16883a922fe1e0c108903320ae462c3d48afb15a217cc39a82e10cae269c2d78357153d04c606b81991c461bcc0988b4082672f3c38b413187522d543f58b490cb629f44fe86d10e02459c55c8b1d02622d3c39b876d02662bec25b8b2b04be06ec0dc81b5153e15f44b889a917a2202426485d9225915f6293865b12aa22d442e889d1c42306c6978cc105de11dc738425fa2ce2c743808ab90752194c8818c8d0bb20f8454f8ad106ae0b84495413387520f441e7910315a206ec0f28681153e256c0658357195904c68b38b1d22fe40cc82b918315f62b443ce87810f060b847058f07165606d42938653191a226c2ec8a9f124633ba06bce230de606645a080d7026218a43128f0705a2188c59585ed16aa2d2436887010b422ae432b81bb009a2a7c1088b4f0e6e097c0998afa84bf2d2454f8ab90da219248728f6c84230b443c18fce8263459c06bc19916aa1fac71186f316822d243688131169e1cdc3b682110c4618943148f070e020b447778b1d0c462cac29386250c1e2d2432d86d1231e113c0dc8d39092a097c23880d71f0a140c16e914500dd0846379819916822d5409887eb1c461b4438082111dde12de57d8ab916aa2d3c39b8b490b2a3fc40268a9f026704cc8b242118e022ae45a48b4f0eda2d5439b8b1d0fd6196c53e89fd0da215f4329864d0376165454f8b2b0c92149c4ed8ad10d0225445f18851113612dc1088f311a5e457a4edc76d0e6e1fac32d82f3073e094438c913512e115f63808ab916aa2d3c39b8b1d16921b442ec85f30bde430416b857d1656276c0dd8a9f0c92441c0728b7f15a233bc627868096ff0bcc6f3464987ee2b9c1a5864893b7114c2278c8d06760fdc54f8ae70c9335ac10980ef12ce23ac19b457da18217cc3808ab9169e2d2436885950caa3fc40da857d15a21a0472189508afb1c0402682f30afa0a248a282931f8a10fc8d0457d829e3d8425f84a7179a3c1c12ec25d073d04c60cc8b1d16aa1fac71186f316822d2432d917f0afa188c312862916563c1c29382d10f063f3c3808453089e469c55c833b07ee2bec57382e7026117de47183308afb066458e8b550fd6388c3798b411692196c8bf91830f3a1e843c087831c163c1c59581b50a4e114c2278c8d06760fdc8c78a9f15f63e945734199833215f42fb8f431cfa20346398d8702da37a4610457d833220e43798e2316862d2c32d85ed1502291450086d10e02459c2d08abb0c1e188c32b8b2d03762a841b187db132a264c5e4857d22f2125412f42f183ca0d647528d2a83330bc45db819889db2fdc6c0425f8c9206ec81e419984be188c17891750c1e0664379883d0da22c1c5808b09144a29844f08ac31606196c2938e7d20061fcc3b687011a72397455584990fb626545e48c49070e24247c18d1d13b50bc612f860f0de620e43688e2316962d0c58f86230c4a18a432d8b2d1e6e149c16882f1219a2d448748d390e02125424c8abb21a22e848a48527150229145009033079e13b456983590fb626545e48c49070e24247c189db824e2dfc4ed50d19072105c8a44ba18da2113c225864903760cec02687db231a12fa178ce2304be189441c86291e6e0b44311819922fe1e0c7e782d1234e) (q (ReplayFast.packedGroup 6 0x31a43de86a6995b0edc2938269113e10245cc8a9d0122238c2d687e9038e0cec6e08a889733032c1a08b988c3b386c73a8b1913ca29945148ac515b63c0458d8cad15260edc447834111c623941c388ef012226dc7bd8be71afe14c441181c104aa186c30e8b7287d339d457f8b2115aa2bac55183b70b5a0d041f4892a97131f2c5c48bbf1e7d0b3e77a824b849e092c167822aa29b16c41b787e8a29307645415117a1de09a488b912ca28f0ddc3f451438ebe1a8a8a0d0e5068e2a2a89ac83b15d544b62d687e10fd2195432687bd105606dc8608b931942446e14587aca20b16b43f491051055445e1348fb38f963eca2dcc2e7068e16e2877cf9104d23104877510990762d32877d0ef0b5a09a48849105991a1934094850f098a118c882510984d235e4415c6550c9a05d486081bd011a022c41590fb8f5a1eac3a7879aa1df09a46f946b38d6615ea872c33d06822a42870c2e71e9e36ca5efc2e71212238c5ef40e5816605ac07250d38daa3efa5f2c65b0daa2f92137c5050f59044e6ca826f02253c267a98556816b0a4c784831d016a0392868c33f06ae2a32867c2bb045539ce7398aa097cb07940658be4a18b0afc21450b18a7617b42d185669ddb3bb467950ab8162284a853c28b051a0c8a4c4c013131142961ab81aaa147229c4525077963e2c0441d8b209fcf006c0824f019e022bba7a8d0b1168932b658d876d164109a637e826896ff1d444064b7985160a4422747eb8f7a20b2134c0d704d21dfc7e0882d0f7a2de441987eb16fe433c4eed0c11c1524965968765907e2c0a31bc9251a5915a641f8b0084d309a465680d684df1d942fd880c84d315a406b90770e0218dc71b86d10b6a1bcc42c826915ee2ad458c8b2715c60d342938fe684d3428c41f8e3710b209a457c8b2904de2b92134c85904d22bc455789e914d228b45898add164a2c0c173916f214e26544cc8993179224244fb8bb30eb2389c7df8459214a378c0ee88470ede2f6a134c85904d2277452e8aa915de42e48a38ad715da084c8b787db151e26544cc899301de24244fb8bb30eb2214475e87dd05d2425419b818d07d909a642c826f1c962b6c57089d914b228745538ad90a4e09a48b790a684df3d44853916f04de1f6a853ce4d0fb53d46173899514463d4448450a39c6e2bf45968b4b16a22ba455d8663069a288c3ed50779c6e2d3c2b49076a1070cfc56850778e022ae406b863716562d243318b5515f61b4458e85270de62d0483b876b15ce0b9c4d850778e6e198c53e89fd10662b9c1fb82e70426024444188e312be2ea419c909519222f8407a80f303ba0fb2826c0ef06960cd2393c0cd0e4d3e8607980c51f4140f6478838e9d77107420f8f068ecf3aec59541f58ece07d43544ff78a3613aa7e9cb4716162b946d98ab69b3f17c46cf4fcf82da01ba7d7c5f11f82367a7d2c65b161113e627a84f89edb2b2c32d8acc9eaf32241fc8e3c91bf198c25b45698bda237c8558653032215a25cfc4df173d3cfe20e841f1e6d3c663e98ff68ad314ec2f688df0b4243142b44eef811e3ad604684249ce72c7c5968cef15a539768778b489c871e3420e88329c4b19bc87d4e0b8ba2194c0c881692211135e26b806e9bcf2bbc8268e5715b5378e6de8aaf069a2b726bfc7f122992de62728d7f22a62de23abc77f0e961d5c4164d7f993243ea25bc7fb096d34e620e907a9447264c3ac8999176626541a6821305ce288a67dc359142d262600a8017129d18de31b898893671cec4d9432d8d760cb444d4cad8be232b24c4c5410fa626248aa8bbf10621e3486f4cf1811a023c3c58425106532b66568cc18f7e367a656c82d0f3a203261bcab3160e45ec57a4c218c4e17cc5fbc1b90ca52e861b884508eaf1d5c8a040118cf6139c008475780d21dfc3de90a70ead2dfe3bf8627105a1ea43de8a3293b71f0418f49c7883a450a4c4c63712ad252620f863d106521a607f803e8fd732643a785f3220605a42e84727818a21fa2f5ccf11afd135632d8be110fe1a321e5c86912210bf678b8de8853f1fdc739422f80b625242f541ed8bde193206bc70101ae1bcc5ab81ed157a2d14368917515aa0d643ed8995045e2edc58842639b0e2032117d17515aa0e1c506850715fd07b638080d716b207b43798b57157a08bc70d8aff1c462d145a6865b0da2188c312862920ea098c14f82fd0fb626545e4917921c10bf65978b4d1492281454285b516423b6413487da853f0d3457542698cb626544cc899313362f245f78909176621446e2917720360bbc134847710120eec14f422f9c46035c3798b5903da2d5c312862920ea0b441318abd168a2d34368822f05fa2b52131c2d10e6a38b43c187a8845f18943149075082e2d145a6865b0da20bcc1e78ceb174233ec24a89991766347a0f6c7eb176e459c11780d703da2bfc5ac8e1b0fd61bcc2da870104c50bc6551834f15d5098e5908b45169a196c5ab8a49140a2a143688abd0ca606ec3268aa30b2a0d8c5978ed90fb626544cc899313362f246248909176621448bb8dc505da09a478c8d2d08ee03241318cfc84d3196c48482ed05de2f248bb85e719fa246c5bf8b811c4e1352117c0d7164207b457f8b591c361bcc5a28b4d0cb62d5c368822f15aa0b8417887011579098e7509083170108be38087eb2182) (ReplayFast.packedGroup 6 0x2d5c31486251e0e183c5aa83b70a4e0a7c49882e10fee226c46a89b512be0a645208a7d13fa0b443d587ad0ed61e0c39a8823169e202438c8409081a17942f3825304ae21cc4378e83116e221c24d919101ee1afc186823104313b8e5d2805f0c4e2bec58e8b2b0a4e2d243078ee30cb62d048ad8e229dc72d5c58683fd0fee0a7c4da88231c461db42f88e7d169d32f63a48ee2974b017c5d2862522f232f280cc5ad0dee459265ed0190be232f473e8858a033189c80c8b4d161220ec5a550198c4e189431486630cb6196417f9147231e46543a4901916a146562d686fd0fd230b43d686a5002a0a2c1208200a31f196c5a1918d90762c1a8a3d075168a2d4c3a48c2c974b017c3138625174a2c645938af7169a149c17087f7113623548bc82e116320bfc58483ab19c620ec54d8b4b0b6232f489b86ff228d2e9602f86270c4a2e948bc8aff05fe462c8c1c5f1101a460c408518b95da461e41d8afc974b2e945db9186a2cb45943f0437986f21fa28c3c5f110220bfc4069183852a0fbc8bfc17322f716b432b4ba580be18a431286270c1e2e948bcc2450dfa45c62d681c722bf01347a64ba5a0ee2e94877cb2f1db72c0c698c83b16592e96293915f174a2c3c5ac8b430fee0ff414f89b510461dac87790e8974b149c17083b70fe2226c3dd88d511d634c42d88edb10762c1c3788def0fd22aac7178ba515b13b6e5a286fd1db6459603087e89a63459441d8a911a622b628afc52705c245c48af8b0f16b21fdc44d88d5141a37bc55d515f8b62149c17083b70fe2457c44d88d522f220ec37e8c2d1bde1fa439a8aab0676269a8bccb11141a37bc55e51718a4e0b848b88b0f16b22a841d587f7170e338a8b8c52705c20edc3f8889b11aa459441d8a910b5a032c184833b1ee545965888ce31545457e83a883b191130b637e8c2ca2ab20ec58f515390b6223a8a0ccef154536560098017002a265a65ec6f11b292dfe37e85b31af122c677884d48eaf14c424c8d8480bf03ac1348b490eae017c32d8b410cc62d3c32c8b1d0e9222c446e8c5122de2cac54f8f6f17f122c65a78b410e922bec2da8cbd16aa0edc1708b1d22de2a7c7928e351571017e3ab80eb00be2d044cf80eb11622d52381c3b70fe20b840658cef1e4a0c3440185e50bce1c6413b82570e0522c63ab80eb163a2bec1708b2b0a4e1fc444d88d5076e2b9c53d916f153d017e3ab80eb15f609a4765805e822b25cc441405f85c22d245aa87f1076e2c745958527121224c44418bb31136222c46a892322de2a7c0658f2517f233bc184830d157211e42ec85e706760764344805f05b2194c074824f034e011408a475781d62d2445885f10eae196c3318b4116fe2d3a3abc8b101d62bec5868b2b163a17c41d582e10a4e1d5c44d88d519c619342d78a9e916303ac5a482691162196c3318b41169e3e247115139891a01ba893c5af1c193e263a4877f0f4522c60758afb165609a458e82e116aa1fc429387bb11a623ac44d88d5161a0eac5a485b51c463e245738b5b1cba0fe4541859b1b8e08546bf8caf04ee07ac4588eb9113202aa7c4cb1d05c20eac6718a9f0cfe283455c804b0b5e445c2628f89098d0fee1fd8944a22f16bc89c50b5819a15624b0d0b512c12f7e3fb8bdea1df1d248774a3f8de628fa6fcc3e31bf1416629490588f271f4c3c94cd580b23334820499f933e33545e0509f866603d4079909e9d1f1fe47474a238dae288a877c66f224d15f602e857c99d7105c6754f658bde3d925c6c725171937e60348df89bb70bcc6ed4a0780da281a5cec06d17393c0e2b28f02a12b198c84a50598fde4162809c01d2025166e16f859a90eb199c43a50b98ec63d824e4c2e1139132be3f88cae96eb1f545ba4ff98cda3fe2849c6d30fb5164e2b98592982b1f5460a4f1586b23c5269dc67d1a7538be1c18e2ea0d310ac8a041f58ce607d27d7c6271f5d3ff6277917096b70bfc5ad4fb38c5a424a77ac08f1ff9364e2778d9299af064466b4a4b88ca292a02ec29500b91d5e3fd87f7169e1d5c5ab405f983629f452089fd03b2077c0f281e715722e0c67e82d917023b7c24c8a9f0d761ad42bd80ed00bd3b7e1b88ede9c4b1dc410b90be9be71d247124deb95fa36f641f8aec9a4b21644844649965e2bfc5518b111db22bac1738f4f0b7103ae07585f10c9234926cacd950eb620345ca8d11851a1eb2656c309096e2352634cdeb162503ae1348c4101d52e665748db3157503ae134911701d62e261b48df2909314cc424461d83ee3bd21f4c4951a2103ae88b90ef04d216d473a889f01d62bf45008a81163e2cb45698ae915420d040778b8916b239ec7428b9911c60ecc1da8c4919de443c27a822e81d709a444f8e751f660fa40758b1315e22b745638b2f152a10241db80cb06820c2446a87591bea36f21f4c89f0cde1d2471286a30b5a118471a906681d709a47d9889f1cea0fa430e8a5d15ee2bbc51090b915822b5c57c8a8f0122032c1a080ef111a238c498811901d60a9c45c89df10ee084c834461d84d2227c7d983e91cea18746348acd15c62a6c1db8409173131a6134889f1f660fa430e85271c3639d46348abf159e2a2c204809101de238c199833b1be531a62938269113e0edc6568a8d15ca032c33187bb11360cbc4918f25061a2fe455381d908e2)))) (q (q (ReplayFast.packedGroup 6 0x25a46ca898923ca295c369899321421f6a7dac6271a7d3ce62d7864c88db189c5e588310be2066c8638bc708d91e6631387991e7209a43c691b510653ce63138fb49b3f31f415f895697971efc3138d9e943f19b48404a0f8f7a455a31ec12d0c76287c507863d1795287e50f82b10dca331a74fc6d70fb52e860d88ba08d73106c63744eb91b22a0a0aac0130d723ce4009815509d53796453857a982319b436e86c48e4f040474f44058a82067c0cd8c11149d00fe009803e867331241c387270aad08ae1738de5221221248f88b81042e1014079833883a7074c11241cb9d9e3b7c0e5822aa3ef2b741a18ac6a3eb21bc67e884b23e203cc15351f39702212c67e889704a60ecc0a1839089af052c26b4285850a09c2010c03b006e008451651f190ee2e0407989dea3cb007c0098017002a40244c48a570a4e47944c251ef8e9219bc7b751ed972607ec0374b5f86922d7a1d6c3ad17051b7e36f866d059525f6425897ca3d7112c228903320ae0a540b983f2a3d32bb425b8ac2a3cf03dc54f51e58cba12da8f1c3a91505472637791c8a2cf189c8b34c3b9876424a8f0c8e31171304660885d6a3bf1e1437386c8a3bb012c7a651db9686251c55d501780ba405a649cb4319262d2a8eccb5b16ba2b42824c6fb20913fd68888ff51515450e370866d2285304628b84690d71136e1b88c1082ab01ac26d808502a90976210825c8f5f1ef4418471d8f5e2bda38dc71b0e39328e5a8865d168511be252846e94e719645398858911f2b84651888ea3af013426051d5883a1e5441951d3909224223abc6650ead41ae8358b089f6b10847da51d185aa07e4127498193021dea8e7c36b1f191ebe56683b71695003600688108e371ebc38d51cd8f1e357a3ccc7d10f3220b28e5cb4f16821cdc5aa51c984421b228e3c2f3072e0f5c14283a497971e145e551a78dda1f8a89bc013002e00f280ed13715ed18ee31d8bdc983b1bdc60e4a0f8dca283a0f6c1ed08d20b2a2e6c5cd16011e463c88732941f1e1480e436f86de283a8cac08b010a0bec8a342af8f120abc3d551718a3a14843625147a28e0e9a157c2b3055e1b1a8afc2b505721b1a8a0cacb111f2c94570888f153144b65978ad515d6223c5515105913e16b426281c70099342e6858b12a0272c848a08b2e9f23272c0964f7384ca1d3c3964df38d861e9a5d2c2cb06522f3436340418082010c365403f802e005401f482b95960b7c57043f5894a404a165c6cb1d3a1b120f6c51b0a2e1b12096cd7d18ce03ae3ec812d174a03aa096c5ad025a3dcc12286fd06d245c43128f9119ba07b2121c5ad038e227c8af41ed8b5a1bdc3f087c10f7a071c0f6903323760e7c0a589c300de4514745412d8b5a1bf43f4812d048622dc8a68625105504b6096862921b1090e16585ad0dfa1f843e087bd0fd239dc6f991050c4a18a47a691c90dfa37bc12191a70f561eb415c8b6907ea0e7a6f9c6fd225a189431491950ebe3284860814b22f605cc1d042cb8b5a1bf43f087bd059637cc8828629025b04b48da84269be71bf489686291be50b2e2d686fd0fc21ef43f48e77059637cc88286251e9a471c8e4c379025245ec2f785c91d6d471e37e8def0486469c3c187aa9be737cc3a49194a38b198c38c51c386da1fa2854c4a1215243f22e6cb030b9a2b62165c6290595440e31287ab05ae110488151c18f821ef41358cc2a37f0b6c141828d073d46f61498206a3771efc75b85d0a373018456a51b7a3662ba28dac2b10f5546ce41d8ad8a34f322479b801f1b2a41d471e897f129a295a164c2c9234d1d4e33782650ea61cc2883c8d5150529ee16f8a7aa0a7430482942cb85960544883883701090b2e045808d05952e164fc8a3d14f22e124f8c9f1146a29c45c2403f808600fc2c551b195a62ba416f8ad315d22a848d7c34118bd46b6115824c97332bf45cc8b0e826304c41d251ab8f5a1e8c15982daa3531cdc5674f7d915607aa35cc5d71efa174219ec33d0d710fd614a83f49ea73d4c67651a185be2ba2217c927113a155c17582e9085d461e175884a912b149c44a4fc594be080c1488fc4973f2e7c0374dc98eba37228c1c06903fe2e4a8bcc2f31e463ccc18f81ff01b601ba8abc6a9029e1a928a3cf9304e1442624c9156879701241e5847ca1df18f483bc42310613c7601d803700721f72165c4e705951c9e39383069dc70b7c5754db38b5a1bdc3f4464999321ea2075c64901d618948bc46498c922b0457680eb0c4e45d48c38afe8c933b8c32480eb0c4a1bc445bc5ad0fd23ab47a646499dc6192458488b722ea2d2a45bc0eb0c4e4422324cee322ea03ac31390ef01d6189c4a986490cb622da4a9c7f10fee2d62324cf1d01d6189c30785270c9241dc5878ae905ce254c4848aa111c645346d986ff157541de293883b15b21bf48a680f7152119265888aeb0c920b9c8a689090dfe238c6d98abc9e3b45d4075862720ed3b8e075862715aa3b8c8c18ad29dc720ec5614d919dc62efc6c88ebb20f53b8e4188bbf1d750b3e0fe82ce9d9719bc78e45758aea1aea45bcb43231a2d12443cd3d10b616e207bc2e7214634f202fc05f174a2c745a48afb0c5218943138f0701ae3b8c07b865b0cc62d045a7821985a21d243c187a481ef189c5ab87f701ae0b845958b490ece25c44d48ecb0c4e) (q (ReplayFast.packedGroup 6 0x9a45a4805f0cc60244568895f02aa2c346c88ebb036a25243de88cf0ed62ae462286d5168237248c18c2100dd055601f87991e0e3ebc57d8ae705ce11b48b38b1d1656149c5a78fb516922d5404888e30c4e16e48038a9e807f0e54313803f0c7609a40aa878b220620ca0aac3950c4e33c401fc7990c4e05542a087d318fa101401f415584560e543cc8155165226145728703083e06d438e833b069a114416c8ab68e3b261457c87031fc61f445a38ae505ce189c38e8ab704261b5c3ed89930eb20cd48b78e2a8e3b26147f187bf036a107c57c8ae505ce459c58d862705b2233c5d0919d159e2a7449585d91c151c0e41f8b0a82ab0e543cc862717723ed41348155003e2c9c56e8b03123e198c20f81b512921efc3b587030e3a2abc420c6d712ba311238ec9dd003d1c0e56e91f7069a233c5574155872a189c7da82690f322ee411587ff1c6e459c42087bf02aa2f3420f81b514461c745d5852712921dac0da841f02fe189c38189910fb61b5c8508aa6932329644ec8ad70cc626544cc899301222ecc4288e7505de233c55386d7217e306c8848e708e07198c29389490ed606d420f862713221f6c84986d713ba2aa44e88a5105ce45bc44d889d1512382c32a892311aa25c438190c11eca0f8455249dd836a107c31390a09323149c3138995012239d470586550bde415c7b2471d8f320e548b3862704562ee47da826910821efc0aa8bcd036a107c57189910f322ee47da8ae314460e548b38627045609a442087bf02aa1ffc5e681b5083e1ef471b871d13ba21647058c210caa43045c982911ec927763ed8af705ce29d44fa852712921dac0da841f0c4e226c44e892311aa25c44ee902122de2a6c70586550e0643047b283e11599277616c8ba1089e114454d83a906ca29ec566471d872a3ed457b879917722b8c1738a230a4e459c313822b04d221043df87ff179a1ef471b8995070e349438e918313b91c763ff8acd0e3a29ec8b78a9a94471e641ca91670c4e08ac5dc8fb504d221043df81550ffe2f344a4876b036a107c71b8aef15b642f458c8c3314460cec1a6845105b22ab2511ca230fb530ce31391670dae42845564a2395b60b9c5148a6513ca05fc4ca899314460e1c4b780910eb2214455685310a660b645d08451152631a46858365054e08545d88ac507da212c5e28e4f149e143438b4bcda2ce189c13488410f7e05543de87ff20d62bb45808ad90a4e0b9c0488995179a401c8284bcd8c4e424c3ed8b070dae2aac7058baf8be643040fd8b9297570cec22882d713b9264619d834d08a20b6455a41558c4e005c00a815490831ffc71b883110820fdc2938bab1fc64024682801512d238f417391370122238c5d7833b069a26425d7cba722de25fa5d5c3f720d632245768ad90cc60654173890911c62eac646905097572e9c6468a90932330cc604491f803e3f8c58148419b2a3f8c58043958f32189c7d783950a821f4c63e884112ad0e567d787990c4e0e544c28bb913222c2a1cac22b0f32189c5dc8395123e264620d8c04923f247c3cc822b17720e547da87ed0ffe41ac5818bbf0f16198c3df899109ae01b41458b0721260cec8578b5c89af189c26b4991977e1efc8b38b010a4e1e2c3138ad91f5e2644491889b05be2b0c85480891756054c82a85ef238e0a2c0688b07141f414484949918f162efc3138991141e2eac5ae90c121260a2c5834a0f977e1efc8b38b010c4e26445d5815320aa17642f78baf238d26463c58faf2152264248fc7990456459c5dc83950a123ed43f686271f5e1ffc4ca899913262ecc3ac8bbf0f161efc41983f7083641ac5808b0315b2198c293890905be2b0c854891f160e0a2c50790550111247e56c91671602149c3f6866312120b7c56189e1144a29845e483830b6a1b4c39b8be1123e076419d90511e6617bc88b4a0f8f7e189c0fb828b141e43048b98ca0923f149c3f68663121225bc5e486d30e6e406c5f08e2508ee3824462891f10f6364c07a871f066e09dc7c743959f6a3ebc8b38969003e365471e801700260054644852708360e548a3814b179a295c4eb8343012226543ed905f0da21b5c4c48c09194238d25e6c3cf19f20a141cf4bb9907e08aa527c73d0e7e21ba4c2c017002600544c249bb8e1a0e32115c7990c4e08ac2a087d318fa255c2028841807e2f3428d90bb149e175c283c5991a8d08ae3cc86271f6a2ee4134822b011a1e2c4199103084908ae2838bb915fa38dc3cc91671f6a189c1348b511696198c58f8b2d0a4e29145008a8110323cdc0bf8ae905ce2424471893112be420458788411e7e3f8c0da894913761efc3b5822b0dae2aec850c2d9089e382c02e87aca10316e45509007836632325dcc50716a21e648b38fb51696198c5968a4514022a0458f86271f5e3cdc2848bbf0f1620cc57483f708362c3c1a490810bb217bc860828b16861b4c8498bb90c6e264c24a8499017e1d6487e90070b960b7c8e38ad285171d7c507828b0f512ee629386d321262e2c4cc899308ee2ecc42886bb177215ea840cbbf0c4e1e2c419841b0f7e3ebc2e886530296445c0de44d7a182173c26b85d09f5f189c211815121de46ec3df85ef0ba1141e3cc86271f5e17c45e5883108da2f342838a4f2262146c6da450788da2f2c3cc91671f6a141c7eb915b22ea) (ReplayFast.packedGroup 6 0xc046048e2f1e0e1b5c01e8db519ce3e544bf4db3860230247178f070dae25a44cf8c8892d300fc5378301181238bc7838017002a004c215835f107e26346d9875b1cee26242ec8ccd0c02203c4a18a57132e0a443fe89d70fb614a44ca888798923b1c484430186023c4479b4301802a005c0098301132e180400b801500260c044cb90391e850c061248c891c5e3c1c00b801500260c042ec8db3129e3b9c83a8017002a004c01f8a6f060217744c685d9101a19fc7739075002a005c009803f14de0c042ee898d0a9a010c01e876109261c042604301802e0054009898f06023b9c83a803f14de14a47178f070492322400a80170026010c49b8033069225a44a184250ffa0b9c41f898d18fa007c66a888714ae25fc1d58ed71e7e253c19c89950fb61b448934f3f907e26343ad8db30dea18147158659058926266448e2f1e0e005c00a8013107e33544c649699c5e3c1c1248c891cee43e2180c017002a004c788898d1cee183c00a801700263c444c68249191238bc7838ee720ea335452b8e3d13ae0d5469f8969007e29bc2948f3f126e24040198943084a1ff41d58c7d10662624184801f0efe0c1c75c80c50c2218544c283010cc623c425b838d1246070413b82551dc93cfe00a801700263c444c68f3f1cee250a4c4c8d51136196432d8a3f13113cfe1248f569e2309246448e2f107e3c1a773ce2f1e0e092441e8c889db3477c4b44ed1802e005400989d705ce295c61c89429d5b1c0426242498e020922126cd432125092616c8d05002a005c0098043007a0934124836509821eb435091bc82ab0b640aa4e4b9c5e20e47834d919c5e36447834e3785c240ea717c015002e004c021803d1c1938b6281806d235538ae16f87bb1e120cbc23886ab03b2478c4074e0d8b5a1bf42624e0b9e86180414a880c9c1318042b54df3869a263a6e9c3690fd136ce41f8f67131936460098017002a010c682883d107232244c68d911cee33544f58bb7133e265c4a18e5914ae2614537894f0a520b8432e8909132a36cc3b5876d12d21b2471e86d120b936ce00a8017002620e44c68cd5107a32246c88bb714de265c2948a571cee250c1708e5913d626144cf894f0cba22744db898f0026005c00a80431b6a1024411860f0c26007c6cac5950b05364600b8015002620e466bcc59131932c62988669121105ae5bb83cf02ae335c035816b196213a41cb8a5f0e921caa6c7c5950956160a6bbc17b0c1934962808652909b1f3c4264d19809a131a686cd771dce04048384d0b8f720d6c1844cf995da20fc66a8afc99530f9461f4c69936e208a619c7c1223130867a6808d1caa3046326865502ea06f245bc7cf0f9a16b437b88b71b66023c1b48ead20de147c262469f899a1dbc38b446580ba05ec33d86a90a02119434f806e979b14f4244856f00ba1aa25e5c6d90fb62ef47df4bbf86ca467a5dcca6d007e2a12286c7ef000e029482c8f630a1a134a5d5c5a31101290e12a838c875b0ebc1d64a3390762a82511ced9007e047a48fcad91e8a2ba208fc91f023e2c4a4eeced11c5e435a4ecce4b15d1274672b8f27066d26467168b5893172cc459c8737166925265218b22923f047c6e94815961e177458046df8f9a30443c386de8f3318b4326400d8c020032261c7f30fea2cd223fd10b00dd0d1e19d8346821f0b7c4a8895b0eb2217c19788b90476043c185444988aa12721eec62b20c10b4e407880d07ba3332166cfb90cd21d12110c66b1211081e3e691a6833f129424184c08257012c1b8822105b2423c76f8d05036204ac14884528257012c07e82d906e2423c76f821f040e06c40378ba108a6067c0bb812a840f01ac0368207091a32846f984c081fb16bc07e41cb86e2072a07ec0fd009632a2125c63f19e503f638080fc81af00fc06b421d87ca205208fc5290a4e2c8a07ec0fd0b5e012c08f808d0202087400e8f10843b16bc1b8811f0362381407e804b033e092c18d844c823f16bc1b8811f0376381208fc0fd0b5e0dc402580d101b6047c10e80b1059a130c251810a843b07bc10e80150216129c26242cd816211fc82b806f05a6112207ec5af06e2012c377822101fa36d42548e0c81fb1bbc1b8804b211216bc07e8085094a1312110c221059a093238ec4a9098118f638082d919563b3c467841f065111268d6808f01160b3412683290891105682b841500dd18ee00d810a8c4f10742284429833e10a22fbc35b05ca030418545eb8a42195226bc0a702c62df2236c6f70b4e4052202c529167501861b68ad500c21f821a3c7cd1a310b0624a8d0c8517082c36442698be217aa01fd1670c7a00fa114c347153d00fe01f8627239a1dfc4168fc10f7a08a4134822b218244ec2e881690ca508a63bf8627045108ae3a78a330f4908a67b9905283e70a3c14a844e80bf07fc352403f8c4e017c31d878b106600fc13491031ddd00fe313805f007e1e2c41983f722ce2c745df8d8f0a4e2f2c5aa8ae70f7e1ef431d8b49011a2d3c3cc841b09ae2c34145822b04522ae4109834521520e5416f8ad1058207cc7e2898a858301b416083971e6644fc4c54395812217da115c05f177e1e2c3df84d705aa055638087aa80bf00fc3cc86271e0e017c2028c7c80bf00fc3cc8f071f5e2bec57382e708da2d548b38b4f163a189c59585271f6a))) (q (ReplayFast.packedGroup 6 0x5ec3028d1100dd0906378875b17e2235c3de87e3101a203c0bd828d088601bc2808d9d048246aa46bc75b0de2235a3bdc77b10192fc63ad8bf09b931bcc6e44f658a0a0a4c64c8ca10ed13d6e7268e5b1eb62aac41f8cd515753d6e72d833b03763d6c55e883915763cfc79e875b04393d6e19d8f57837637e63138ebf1919189e168862699530f944078ca91bf231ca7a2cab70e6e2aca244c4890d5136d6282805d1b693cfe66683e71fd53cf60dd836707ca32e42298df905ae31cc666821c9e6f06ec2d786569e23180440b4f0786d64562479c39311e6170a42dc0ef069634f442d8e849dcf165c6bc4a1f895e287a630c6f918c135963368d649db30bd417b80849da3333440640d581aa021275fc6311d7d3b1e33787491d153afe319801291e722a447942fb85f60212756c51d0342004a6f2cde511491e0e3c0878300253a662d08595144511d6423847517053a1e3698ce49ce30bcc1d24e4b876e269a71ec2e71e9e395a2a2c72d0a361cc227fc72d0e6613fc27445438a8a150c04245ab8b563a1a715c5a722c937ce51f875b0cb238aa458cbc9189222c26e6c4230842004a320c641002536d61d0914502de01ba6d9c2df235d367e7ad8ebc982f151c60b419984da06626a7c6651d310a7620f841d0539346e3df8fd69a0b14fc29e80850f86123c8244ce9894a335e24084bc998b0384644c6030ad530f68b882ca83db1b8c0f640b78f8e02da60cd0790962004c1e78419029a31ea391c67509fe3ffc391467791ee177468d454988320e7a23fc419002511be2a48547010907b63368f8c810f1f3460c404180820224281850503da0d94043821f03de1ba461e41ed81b214fc2b7408783da0216042808683db010429e80890a0613fc33b846e81130d94728905708fd01063e287c105ea0bdc374804109021ba43e082f705ea1f1402087c71912316437482d90f820bdc17a87c500821f1c1b2905708de33140f640878112021c0094cc588a606548f547238e461b12644c4ff08dd31de3a687a29817302c7118c378efa055260ed0330832113a605c6750efa1ba41158ccd1cf930260dd85af09b5167e1ba859e976b288c5979013172e3a02537cb210bba2cea52bcb1d0bba2cda4ebc7890f0e004a486c40b18ee2dc2367c6750f0e1f448e6890d0a321b3c6a78bd4937f19d47b8499795ee2c2457185b91535263e33a8d14931b411457849898b423bda4c3c62d106525fe2d7804b1d5925f60778ba710b600aa4b4c0e701f5253e6b58bb50079250e1b5804b0df607f48e7861d059e33143e082f70906010200fc6410c7e007a49dc037007222e450e493786e2302a1efc2d30222181c1ef88109203184c86d48f988da30723a8c66f0ea2235e40686a30ef7140416246b799c629ec56c468b91ca227432d8c3689af3bbc41785211061116e28185668087159c2b585030d9900563168d9e802734146c89075002a005c0098043003e3b62180c6d922c50a06185830702c60a0447c401f9c5e3c1c14e8c89003e20f483a429d8602005400b801308b6263414e88d68603005c00980151c5e3c1c1808c090dae116c4c6893b14ae0d643ed89991766007c8619074853b38bc783830118121b5c0098017002a116c4c6893b14ae0d643ed89930eb2007c14e907488b7007c7259074853b263c01ec34d04262ff2019c7b705c60b944258e7110f61de435b401f860230247178f070dae36d400b8015002600fc537803d0fb62654019852f0a52007c07d8996807b0c046048e2f1d7e3c1a019ce2f1e0e005c00a80130602302436b8033133237cc3ed4033802e00540098e2f1e0e00f44a7865b007e29bc14e8f370fde24245e48819060230244808033117a2ecc22d90d3128e263c32d86d7069a084c62282eb05d2060c648851308aa25f43bd445b802e00540098e2f1e0e00f44a7865b007e29bc14e8f370fde24244eb8a5717920c046048dc517de312436b8937120200cc0ec81dd08b6265c71e8989002e004c00a82e71286275c52b82dd007e3b441e7902c88b71fbc2ee88f722ee155c23b868b09ae202214ec3871792005c00a8013007a253c7178f070602302414e8a5706b2275c0f2868108b60c1a14ec017002a004c49d898882d71fe44c3415993261d64109834d13322ecc36b86b70f6e0cd419881890cca1af479888bd01de03cc1f68b811e7a0a7201ec301181238bc78386d7002e00540098969191237cc01e8cd7060230247178f070dae25a46448013002a005c6f9803d1c7a1f6c4cc8bb3007e25fc52b816b0f6e3b44622815902ae37fc3b5841b105e180c3df8ce882d725fc52b803f14de36d40098015002e38bc783830118121b5c4b48c891be600f407d801f0a5e1f6c4ca816b012226143a4877f137d25fe01f8a6f1c5e3c1c1808c090dae004c00a80171b6a37cc3ed803d01f6007c29787ef132a275c0488909130a19643a48c4a807b38bc7838015002e004c4cb8db31e6e00fc53785dd0fde14a41808c090dae25a464487db132a266462489071766155c238803d14ae38f40b587b71da2311409b81590ed63d8c20d8dcc82d70c046048e3d042638bc78386d70fb6264c3ac8995007e29bc3f78017002602444848331130a19641fb87490efe1aa4396816b127900f600a80170026265c01f8a6f189223dc05f85dd0a52) (q (ReplayFast.packedGroup 6 0x1ffc1108c3d8c6630f287ec7350dce42f287ccaf90e6e2bd244ac5dd112943be315862f00254396664864ca1b718e431a801286e7272c59f87ed0ffe21641b990ab21b6430c096898b1f823d4c85d80cb1056437644d892311ed436e1b985a3038e013439a8c670dfa3834121851f0f4543663688e3520450dce3ec87ff23960dcc1ba918d16fe26421b9c7ff239643644c885b306e543663ff91cb048a463286bc2d7201d42f64eb87a2987b107c6e847a58c5618bc4eb801305a21e92110c83913210406174822081ff1f545b385870b02040407f8c3c96cf1f543e18b670a851e9e4eb87a6a15f42f48578f44a1ab10e43d450c796521cdc59250c396361cdc58b50bd957642be85e90af13b20d3412291caa17b430c55d90bd161d430e7a290c3217a2c1a861cf450e6e2c2c85ec34513b142ee8d48acaa15f27648578abb06962a82857cf45069642ae54e8737153142a682b844d089606e4850c2d700dd426e75f8832a11f0b9c1a68feea1131b9c3d14e839d06102450e4f71836a3dc2840cff120f3443475f4f9b85aa34226f9c75f189535e60dd893699f334b42ab8ef11f3523e670e80848def272c67c8a8f11f204b45798aef04822bf42ee8df30dee16b46338fad1af21fa45788aff15ae02bc560836d116d41c637b8c9c91f323e46f94e598ce202126f9ce591af637ca72ccdf315ea2bdc57f824118ce2b5c8c585a3038e2aa41228e5915823c9e37e8dd29cb30cfc10985a31e4e22e44718fad0f7e35526f9caf7025a2bcc6be8aff1cb233e45478aff15de41c4576852915ea196c1208afd0bba37cc7a9c3690a9537ce5608e751ea533e66be8aff048a4002358c7b70d620cd2167c6fb059d2d6e0ef87b11f0504d65ad8241026a2bea5adcaf9048241e4578803f15e614bc57d8aed005a33545608b5b1cea33e475f878d1be62bd483d8fef155141ee3808da09be71bcc7494cf999aa2b0473a8ad7007e2bcc297802d0a7e34fc5778af702d6265467c87db212616bc3688af50c9a17646f950798c5a31f400a903f8b2a4364212502992b2314469a402d9c6e00b46ced0791b3938de57e8953007e28da016c02d0a1a2bfa016c74b005a3962286c74b0efe39f46668e371c2101ee29487ef0b8216fc286814100f6134a124c2d90e0205543d6874b0eb61d8c6398c7f17ee06e4290825f089e0afc1244f8d8c5e04046c7413599aa39d456b8ac1007e2bcc62c899f15de2bd47c68a8f205240fc09a502993d62be209ac1bb0a520d0c32e8fef19a62aa405f837102693e3601f8af318b22bbc294899f15ea2b5c66a8ac1068639d408680cb1f1a1efc3e089eb14e636746694cf9885633e483d8aef1e86382c81483eea0f710ac67c8e7515ae2b0454783611f1a1ef43e887d315ee2bc451f88e915ea10c48498bf50d6d3e3654780cb0a9a2b5c7c683f720f6183c3168af122a6437283dc03f15e614a469f882d15ee1dfc6ce8af90cc6334c4528af518a21d6c2ac85d9101941e601f90d4a0eb0b94062830a8f631ec43da87b91d4941ce69f86e91b423afa838c42b2003462c12090008fcb163c3f24a4385ce212c423887b17b6290a5bec7fb23e50b360128b7c800b0014166410f8696043a688c7f31a213e8616f8fa0a0d33b64855494f8dae253a34fc6630d3d3c660a69194931f1df44c7453f8c023912075c03f01d5055e29c8f1881b314f40ab408581b202120a4c149010905360a68084819f033c04240d381a60212068c0d10109054e0a9808482af14fc04240b381660212050c0a10109006e00d8156820f006c08340198032055a082c0190209042e00c810aa0cb2ac42ee8aaca0c320545824bff81ba180c5ff505d8c2a03d475e5055963e1fbc58a5053a3622c7a824c17302d206626e1c11f16722ba487f8aa11b862cb2822c5dd015d38be58285291601007e3e5801f20ee38ba81dc17302e20c8a51dca3b1c32021270dd09b1631035630e80d5063d254e4a98e1b15f90bee41b907317ad0be617c82fa87bb16541ee4fef8db23fba480c52f0cc624026aac2df0cb60cfc36a8d549e8f084c19f86d51e8d2df62e085bf02ba115c5be503985be079444d91069dab0b7c0f28ed49f77106c22640ff81fe41921bbc1a317490bf637f8f910b461fa47c8837706da0bf26b7c5a7038d1bb67c885a30dd930564eb86c886a730545468abf06a62b62376c6ed1add0bf65d590b10bda0bf217bc2f505ed35c62578d70840f0ddc1034e319c623eec5a8502f87520e8a816c3a5026209c2261c4c316a61fe459d50218c5a255a80ec63f0f16255a7ddc7f91671305683490e51585087e10f8c1485ef0bdc83c8fbaa02b1334817500985c222927a8cf5122c13ffe3258f3e9fd718145e04fd787f238f2120c6fd0481072610681c89f8b2ccc2948b189f832cc42948b169f6b2ac42948aac9e033c045904faf8f061ea2736c8591b3a242271bc28d0f51382656a8b4515fe2c4455e8b4d1cda38da131cf430c02098c7044f95811a022c3cd48d795520b84552424191ae31cc120917f102102f605e8084985f275c61780129f1b41ec75f88308483235c3b1874b048231fa775ceeb15950a2e24a828a9ee3107c2274f6995fe0b8456a4d9da07e2be43fe8b34880b10145904d11881243c25f8cf6916611a2e73a88d90d16407246bc80d101e) (ReplayFast.packedGroup 6 0x32c52685b1040e3b145384207870e081c5288a1720330cfc52c47e78a9a04b403a807300e2014c0278051076e0b84184830d06763e0452685b10fce27c40f2820714a13e068558a589d930c2475bc34314b139562ee8839177138ee6248557107214a45dc4e2d891e16842b685710f86176428786a89c5711647644e0989ee13d4404487584ae21d26e9c2d103764664228805d219131a603680690c1930b668b88b8984338640424baf8dae2af237cc03f18421be42f88e228df319b401f83790df22eba610c6dd21820b5c3af87ac97f70de455e835916ad2fb636e80d697cb1984176889a916f214c43788991096115c7d3415f82be058c08e40d381a615b23f0c01d0cfa0a0a363cb350bba2c6a362c48d098d1a2e2d386fd22c90fd61fa8ed8896312c4575450f8e6a20221bcc6fd06f1066e0cd801886f3272c5a685ad024a374c44f8ad5154601345758abd0dfa38ac7069019164212545f28b4485071cb4398851b09d104a62d689cb0fc21f3c7a641258dfa143c716850f024a0de42d686fd0fd20a0c8bd864d025206cc0db8e551c1a004c2318c2d1942124a141c50f024a16b437e8379229a09046be8bed18ce3eb409687bd0f8235dc3068069036e46ac32a82830e921b1c83785eb0f350a0e03491ab201a124c5b48283003a38ec0478e0f216e46fa141c60f023e190c045827d20de38243b582828a8701b428291aa8a1f3e042d686fd0fd20de428781290caa14743078657024a45341208d7d17da319c7d6812d1c6611ac3e091b9201a047c321801d0116068c0ce8e9520de1dac3cd82830a861d3475b428393ba1a2c634412586f216b437e87e91f5a1efc141856d024a143a141cfad0f7e1ef437e8591108a0de42d687e91afa120424586c51c1a04940948bab20c6195414186c7811e022c3214283a0de17ac27490fb0f361e7c14187308d8b1184047851f20dd0de637e85ad009a3834263846317f60de424988450b2230821bcc6fd0b5a3b1445b83788a8730b48df87ac89630b7c44d40ed81da03a45b942238f86150c36286c70962088a85dc137017942be49188510055216e309885a80cf03b403350ab876e29ea72cc77d0e592f3633f87d91c8e1b4c6058b4c975b2eb409885d10baa14640094bad82a22eb2305c6d702d634aa1f5c32107d60c92244c6110c2a21ea1f5c7c5179a3b62088ccd107d604420fac6731cb104463058cd1022207fc0fa83230f8a122476c41f599a207fc30581110aca1aa40fa8e58a09719e43e449578fa6255c41784210c8140b641f8ad29fb73afc83b80128d4f1a9c35586730ce232843af83d3029240b27e0d00f0c993d163c68ebe87cf1cd440783e71da13c3615f90de9dcf065463e4e4b8a5e3e7a6c4c1b5002535765668b33163239ac54d4b7fa1a23c3454549d9952e032c58a437384263f5a110c22104122b845728373108a168c57181c7009a2a9c36a89d915d61db4706850f092a11c46c449d98b46071c553884515c6412c4ec8d5d0dee39d455f833b1c9526462d187e886e72b646bd9134844335ec12291b315d508261b9913d0ffe26443ff8209239608845bf90aa84431ffc1b9913d04422642724c6fd0b5a3922110c10d0ffe08248e586fd06e6088439a85ad1dce39263d687e91bbf3f6c61047278a5e1854076857882af1f4c32081570e4e004a66bc4a319ad08261b990fc803f082480e801e97f701ac2808f86932320ec4c849d98f96082475f8fa28c8318fc320498b85b234224aed00f1c8920067b0900e86e71ffc1b991cb107226445fd82d11d7e0b5c11088012046257485d803f1316200c8b790ab13b219348078ddf2185276674c85a113b12fee3ff837323960884400902312ba42ec41c899110061cd462a910d1d7e004c0da86551d3232342d090ab13b3339c86148018ffe0dcc8e5883913221cd4886895d21761ffc16c837323961cd441c899118aa004c0da841f08a2276416f833b1d7e00fc4c588010442216486c86550fb626547248909218614bc2c690c692bb1ffc1b991cb1072264439a895d1e8a0b645fd841d083e2e225fdc2d9119e06d48868b8998aa004a4aec7ff13b21ffc1b991cb044208b481190af1072264440088590e6a2e245fd82e721f2106c4ae8b3d188a1dac6ffd10d21352fee1108b3d167e08b481187ff215e00fc4c5885917f6431c638c52f16d92fee1098bfb12120e544af83f7188a1dac4c34bfb8c5a00fc2928c711f812e263ff8373239608841169023215e20e44c8803f1316200442c8737168e084c5c48bfb12121494294852f2186431c3168c7181f616340738cf3066a125463888e697f7088411690230ffe42bc6954b8984421ffc1b991cb045a408c85788391322200c16e82e721f20f3c20d839f18fa297c8638b89218644a431b4b898ffe0dcc8e5883913220b9c87c841b18fa431c11682dd079e0e7c52f8c3904421cdc5a38a79147a42bc01f8bfb064637fc045909321361dac0ac4373900a088442c87ff1712168c1b989d9038e1cdc7a290af168e35ec4c8910b1ea642ea885c6d505be079418388db11aa2ecc3ac8c45103a2e8a5c4c24521561bf48858b892175442e11090c30ffe04b44c58529100a200442c89d9170f0b7c5c38a7a84431ffc11089cb2395441e6d291039d7e20b2110c22121fb20fc89e4221a1fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x357a152c38305c20a845f783b70fe21cd440481af007e408415285630fa20de4319882c8ac72d243338b4f12121d2432d8b4086f30de43188bdc86f31f4415080131b062ae415782a1070e1b745a08f1f142d06be2ec803f0efe1e143c5878d1d7e004c32981af194239b2156c03f05420b8415683790f0a158c5a48667012200fc59b878b0a522c7407d8f0d18f9158e1bc878b0f1a004c3c282ad007e0a84170883f0ac63c3420f8b0912ee024407d89848ac7158c63e89c48ac70de43c5878d00261e141568705007e0e1c1db87ff05c20bfc1c180911cda41ac0da856303b2360419d845105b2396a2b1c78d1d7e1ebc3c580130d4a158c35449c5907e0de401f82a1130a1e2c3c68013036a3afc40c8e990ca92616455852f1605199e3338b3692ef2c247178090918329044fe8b7291572cdc41f8b048e8b20fc51245bb907e2caa1bcc2ad10320a843f882e1070640842dd86ed0fa20de459380911156288a1bcc6ed0fa20a8401f82e10e8a2d241bc8b368e8b1bb43e887c10f7e408401f88190e8a14bc5118b33115741e4419829d18aa0b5c220900f0ca51d163f882e10e0a0e1c04889090cb229cc571834317ce1c0e0ec8f0e8ddb20bc416841d1d7d16ee01f86ed107e2c14581852f01222424584865d0fa231bc2dd8b068ddb00fc59b8b2b0a5e02444848b490cba1f446378b410b7720b426b81a306523fe2156c03f05420edc17085bb0d161dfc81082ad166e2cac586852f054223bc3f882e115ce24241fc86591e2635fa156c77f20421fc4477803f107e2c14581852f121219643968251071a0fdc84d82ad0f511a2e3818b4e8b7700fc150820711de0e1c5f787f1076e0b841c1868b0dda2d3c1048b35147a27e459f874519f620245f38ab70bc2178c0f3886f0b7639b437487e7987a42f2376c8ef0efe37fc1fb841d1afe3afc1288ec310591a2e1508387076e0bfc37681d91b021a2c3a2cb4f06862b92376c6ed083e1074009878b0de31bcc3d146ed8ffe41e4721912510661e2c4c286ed0ac61ebc3524563836a349401f87a11ee2194c32a85631aed1bb63d786a88d1719bc3bf872d13861a1637a8f3a8ccf2cac1bc8b488c8b0d0c56f459191de38fc38685908b7716dc61881c1139116ce3808f3a8b2339fc1c843798a5e0242150c37905421a2a1bcc2a10b2235f4030c3790dfe01843f445918b220a846248d7d16762c8420285dd19da16ca2c8c2a1007e0de437685908b6716cc551459185421a2c096430da2e20dda152c65912110a8618685a310760e1c1db82e105420a9458386f10fd20cec5f3830903b202fc2dd42a5861a211441d82a116120e1c3f883b705c2196c48482a51556365c50b42a58b460bfc37f8def0b220d4c58183090a5e02fc4408b0485430c3442285a3040e23bc1c387f1076e0b8417f81c7048a165c5f3830903b202fc4408645142e16ec59882a5146a291c6b38409054235fa2ddc5a30de23b143de87bf19122e4a152cd4f1c7e2cf47638b4685430e1c2d181c7048a165c18480a502ba076c05f81d9184e2fbc4c1884b0bc2231440487350e7a3d7415082a5066223944db88230b76242432c8e8b0b4622046338bf08c8b0e1c1db82e10b2e0c245f38c27040e23bc5f787f1154e2a2450a8ab51562359c20480c11a9e35fc13b81c11cfe2e042f088ab10121d040f5459785fe2dfc785430d9f22272c41d8387061a165c58a8b31160a191454b90ab15bd1916378889e8b2f0c3441d838705c2165c5808b1716321bc456d889f18822a4c08f834102d62f9c58d81d91d8d165e41d8529053e19641db85290bba165c583838715c229ec1228a988b2f2fbc1db87f110121cd462486f10aa7282c351430d97de1fc41db87ff061a27d458c8a391666386c7e288090e6e1d043a1820711de0e1c3f883b705c20a7c7c1865f0d0a39fc12d8ef311810c3641d87f1076e0b8432d8909023e38bc3228b15061a3ed42cb81c6861b0e1c5e481e50daa154c1864645823e0e1c1db82ff0a52165c0e38b61155a3c146c045ab8cea3962103c64514fa1b3c103883b14c1081e1038a650c8a29f404a8097070e199c5f38d6f14a2079453886f10b2216ac52c8a69149a1d140778d1722651d166bd8a848d9f35f4542466794b209141a08a4c8c8b0e1c1db82e10c8a02fc7644645870e014c027807300ea0144038864513e233ec528820714ca2fbc3f883b705c2199c39a8809107220fc2ec8a851772298476e8a690a5e242432c865b0cba29d453c86cf0dd21f4461e8ba50241199e1c38053009e01cc03a805100e219144f88cfb14a220fc4c58a608c8b081c532838717de1fc41db82e11d6e2f9c18481d90b6302fc716420797de1fc41db82e1040e20242d88a7d10722ee4294864514e21f9c53885291212282403a807300e2014c4e2804f00a2312436e8e671a9e05ac3338ef10e8a212c4bb47e78b6229f43f882e117de081c41c8bb90a52242432c83b710121cd435184711c7516c62d88a6d0a522fbc10383b70fe2202403a807300e2014c027805105c235f4542883b14c21f9c733816b1212196c53887450de225e4620889f14b227340578a688fcf35f4542883b14c20e1c372889f1f0229322d8c54d070e16d40968bb9107629843f386e50196227c52642078a9a0e1c2ee8a6d1caa29f409687cd0fce) (q (ReplayFast.packedGroup 6 0xd9c526811d111a320c624899b0d0629c4336811314da044453287db0a521b44770411181c2044481a46838db21f6a1afc33b06be0c741f28a60840f0c8453082071fb22a02103c32114c2081c526836300a201d40298073009e01c40438b850fda20e45428bb9187a275c35c8a5d086e44ac4c387ab14b229a436e82e70a5e3fbc4f84207840e16465308321907e3354540420786ce0c82043c6e70bd2021c103443581de046a043ca81010e298441f8351939629f2043c08714fa20e42c84207840e17a454086830dce19d411689bf22be074a103c77d14aa17a454086e70cea01d4039807100a6013c02885ab13e21fc4391820710a6082c3a242078752026404b88bb117a081c4828a5d19862e441fb83d314c20d4421a47f180a2014c038807300ea013c37385ab13e217a454087c11ae626fc5ea846904160be44298a5d000a22ea391c05100a601c40398075009e1b9c2d589f10efa29542f48a810cea1fc410588531176241c1038a5d074a2f5409b84c90e5a3264391814b0fa21f54536900d150a29a429786130b891c8e64c814b0e45214e0f28099012a406411b47f18dce17a45408745937e1a0e3e687d114fa199641c8a848b571d242d545e98dce1df43a587a28bc30d3452c45bb850e33322dbc099012e0fe421a45918b222a122d8c4810ad9143e5ac90e91925017e337805e89e73b64044420d9e6208346488513093910a633a8682857706d47d742ad86ce4662152c26507490a861b28cb284b716843df8c7483b701bc8078c22838312c44c940618b5a0182002c7f1076e0b845f78387054206bc3a281d903822d5c15d8abd17f633ec1848b45017e001475c82ac800b0e1c1db82e1035e070415d8bfb061202fc1508b57157a33ec5a2874503b63a9c524802703b2081c5f78c490fe2001412d886f1862242415288090bba0ab2152c2a512f5096e2da8bfb061202fc70485e11c5a2c842028556800b0e1c1db82e1035e070415d8bfb061202fc1508b57157a33ec5a2874503b22fbc3f88b3b000a096c40485e5055b38b4590425b8e7a16c45a94005835e07041c382a116ae0aec55e8cfb168a2cec5f683b705c22fec18480bf0e8a076c7538a49004e07641038bef0fe233f412d88090e6a001459088810b1a1a94597865923a50016013887312f233f40ed8ea1018a2424002898284b71d140138387035e0a840e08b5705762af4753820710a6226443988c919fa33ec5a28b3b17da0edc1708bfb0612076c52488ef0fe217a475080c51212260c156866516a6096c5a68749028605fc85e42bb835e0a8470f81af03820a845ab82ff21d606bc0e082a116ae1d140ec838717de2f243f883b705c20c2405f82d913161c040aa87351dbe202455185d901962c8471685a1168a15c4813847113ae406c5a641e19316017435441c1854206bc70f81c11072078415081bb157224dc0d7838309e60aec2148c0889e70a8455c827786e20b6476741e1854220e40e08745004e0764103890711de0e1c5f783b705c207940f0827706760c2457380bf1ace10240ae8d7f168206ec52087f122de16bc379850f0cae38b430785d910121cd43d682d105ae3644860862f166e047c2df8ce109e625ea13bc2a10e8a070441c81e5168206ec1c38bef0fe20edc1708ae7067e0c2405f897722de16bc379850f0cae374c0d08d9083830a8441c8a9f04ee07022d8c7490b7509de15083b70fe22fbc3a281d903ca2d041c382e11e4a2c741ab85b1061107061508839153e2b9c1a0883905422a7c1c383b705c20c240658f7b178a29043a28027040e23bc5f787f115ce359c2048d7f038209dc4c28809138a21bc2f488af109616dc0f5865f121127165f783b70fe20b841508839070e2a7c18480cb163a261440485d9017e178459b853b2021261655c85518e6a262a287d16f1e6e14842ec850f0f450ab601285e50aa20ab44374745835e0a841db83871b021d1470f833b07062b9c19f834115722a7c16c81bb08a228bc4c281a322dd261654f81bb05b211441948ece92ef16bc097474585fe20e487546c780ba194a2ddc66f22ad158e31691d50ac516463e8878f0dd9158e3e987931fc6004a156cf2b12110a963f8866b0e7e16420d7c03f05422fbc3f883b7055a1cd440485d9035e0a942b188ab0a5e1a6c2dd89848d3716343cc46678e8a29022b1c2a5035e2fbc1db87f1055a1cd440485d9007e0a843ff82e105fe0e0c2b1862d1d7e1e3420e82d10f561a6c19d8667166e14bc595469b889642648f546678da21ed42928735070e2f2418480bf0ade11c434d868d164a31c45984563854a2fbc1db87f1055a1cd440485d91c890dde7218376854b06bc5f783b70fe20ab439a88090bb200fc40c82a10ffe288c52b862d107e418472182a506ef1e2c6c48652854b20640d79021144506be3f882e1055a0a94484883f07062fbc1db8735101206bc01f87ff06ee41842b18e1b0fa21bb22b1c6630cb61b1c3a48b170bba2cc21bbc7f105c20ab41528909107e0a845f783b70e6a20242ec83770ac6391475f86670d53168432b4667842206e465088588ac72c24331865b0d161d245834379a06e03621bbc7f105c20ab415289090cb220fc1c383790c623afc63787d11b060ddc20e86dd155633ec583437987060b841568bef076e1fc439a8809035e) (ReplayFast.packedGroup 6 0x1b1e1a18a1c8d4320e45224665869e287204dc09b148200fc5248665148a20f45db8a248ccb026c520803f1072292204dc0d70d5a04b45d580bf0bda14ec1208991148a0cec50e86651ebe227c50c8a251276316c04d4665825a28744c8833b175602fc01c8035006e00ec508869502321ee46ba888a8bc304b42f68bab0b4645ec897817104863e1a06bc0d70dfa29022dbca35006a1bfc50a8f471439035e35687d901ae28c429786d1007200dc01d87dd096a196c51a86f50b23285426ec34d1439034e339867101a512d63ed8d431e810f96174918686df1b9c66382b118dd0c8651b87fd167109261368265029a051426e806e840f19bc51f41139de203cc85740f784822cda03acadd151a2b6c56f80cb0c262252039c5e51cc901660778335066e1ee40c68d3c8047013c0118f2f0091013e0278a7d0dca013c53e805914a2081c6fa8a6080e31f441a840539c1e1932028c5ff0cad013e02c8a51009e29d437780f704922a143c28da12205013e07b824917722a1452c811300b2294403a807300e2014c02780510e020d446d08a5d1d7e0d7c5308321107e295454083ab0a7e14342db8a65170a240c29488de86bf1c046d08ebf02aa262c16c878b002606d43638f7086a3441c6d2878b1fb50ab66828ef6840b1bec0fe831d0f8a315c76c40f7855a08141248a850fa603dc534424980b2294441e883914c22a040e7c98b04921d845e040f794ba1f043df87bd14b2044c3ec807500e601c4029804f00a215cc3eb8819177214bc07b8a61064220fc52a8a810a1a0eac51f8b850b6e29cc25b890281ef297440c8bb90ffa14bc01f807100e6014403a804f00a6399c52c82e700b2294416c8701039e03dc655860f053a390c419801313163dc40da83770a0a07846bb40f790322ee43fe852f14b20164528807500e601c4029804f00a20b643808cab053a05546bc877f149a2e1433180f6839f296402c8a5100ea01cc0388053009e01440e78a3f14aa27c4731905e840b29641568a5d05ce0164528807500e601c4029804f00a21f443ea8a8514d21fdc204883d10722984540899f040a27ac5db89f1170a29b432e86131f8e0d1e3b58154855b0d1c1568a6108360d42156c83f05590d1e1568347150a1f0402c8a51107e29840aa898b104a36d41bb4351950a0d1e41c82ad9cee2a02134c14900dd0816297852714da09a45324201932a424a04ac0970129073e1f28c631971044e19d805914a229641a1834f069229545268a6103760b646bc82ad20ae0f9454086650223189c20f8ebf0026194c2828c5481331bd464d409794ee07bc06c409581be29dc0fc9062810f3cfc32b4059810e29f4038807300a201d4027805300b2399c36b8099012a29641a68213180e08f2043c6e5040e29840438a5500e201cc0288075009e014c02c8e67012a025c1228c67149a43445348a5901de084c6164087840e3d4c530405980b22954043835114f9021e02c8a550226298404387ed0221021e0898a61010e044641f8a80810f01641168111039e021c36e87c51d2a1a843bd408780b22954088805100ea014c039804f00e2021c5c2822d0409044e02c8a550222014403a805300e6013c0388087170a08b40898a7d040208164f8888115021fb40e782048403044c53e81110f8208043ad83471501080636e8059022629f408887c10f8a08b475881cf040201b41a382c515010d46120835f1501044e02c824106dd016602c81130b22016408887c1045a0d1c6548a80868f20e425a42f78902159a02cc9cb14fa0d44526808702220bcc6ce834705ba014403a805300e6013c0388b85045a1784540860900b241045328b950fb629b44cd852919063fbc17b86dd14e1178653e81110f8220fc41c8a61096b2a1421ac7850dd90bde52c87c10f8a025404b82f7086a29a21a8c111045a1b441fa43478bc20d1c53e411180a2014c038807300ea013c1a889f1139629f436c811114aa0d643918d06822312d4540805100a601c40398075009e0d444f889cb14fa1b6408881d90e8a0c8453083631e7a293225ac05100a601c40398075009e0d444f889cb14fa1b6408881d9010e2e147df895b10be1784766436f86de2a021a8c1110cda08b41a886cf14fa1fc43e884b48fe308b408883510dc219b471c86cb0f12298a36fcb7904011b3e370866d0f9a1b7c365808b14c512d65428839147e2a021a8c3510cda04446e486e1045a2114540875b0d4612d4367911b00dd1b3e03491ab0372333432b411180a201d40298073009e01c40438b85022229543678a7d0fe22a04440885314e122061ac81e50db20c046478ecc90a71b3c53e87f11502211636e866d107220fc5428a610fa21e1461e82af144d1fc60888a550d9e29f43f6c35900a201d40298073009e01c46a689f103ca1b643a2cecd0e4722f44cc86828d9f1b3c372c24115011b3e088836f94aa0d7e1038a61068e1b9404a8097113e21145268a65019604744468c4911ee3e44536420790761b3a088c11106a1044e1b78a7c8223014403a805300e6013c0388207017e0444540811313e21b64190883914c22a141af8a4d06ce3d5a1afc36306be321c3ed435f812a025c1b1811c82270444540866d064220e45308a850fa21b745c9900517ee0abc75f4111840e02fc04a809706be0c8453083e5063a))) (q (ReplayFast.packedGroup 6 0x28542c8c0210b42026c512801f14720b640f0c15513ae06d40f0825f84be195226ec4dd0da201dc5208021003e28e436c8a350cda32746f98ca10136289401085a1201e362a26ec0770fb629021edce430025035676c80d4859f01dc5208021205628b400f8a390cda1b843f240ff8136289462c8020813701dc520809b107e291204dc077148228741a48021006e026c010860101fe394c51040ff8042180440688e3070e03fc66a875b1432283451a40ff80ee290400f8a39142a20f48398a48813724ec4de8a1914420f6c7a1402180ee29040108a4901fe01dc520809b142a00845248839039e291211dc6c71431026e0108a4900ee290404d80ff907a289204dc09b0da201dc52086d9146a007c51c866d004229246e48839148a1d6c5e088170f5a0b5c66640d78cda0fd46e491832115026e03b8a4109ba01dc52087db143a00d401c8999117a08ec4cd8c8313261d640108a49006e3f5445c8335066e286416e840303b2288451283cf006a00dc1918f7f01ad00860108a2d003e41fc51c408189561bbc5b38b7480f31bbc255859d01fd0086514807714822874010834f06920d0c1a68a11144a286407e8a14804315cc010893911d6007c51c8039006e1bac19b4077803e272c51c401f80ee026c516801f00f228d436a8c53142901e604d8a2d16f601da00fc09b145a01dc00f865b16f628d200fc077013628b401c803522fa259c42f8079146a007c0408a150b6e3d2484b8357144a167c5084081803e45f44b388eb00ee026c5168c47067624ea00fc09b145a01dc6298a1922fa259c50a8a1d013628b403b884d142223ac42f8039006a00dc1a58335066e08ec17381d9003d01e64b388eb10be026c51680770f9e00e401a803700f228646308a15010208ec0ec8a1d066a0cdc173801f8dee38545128403003e2922040c09b145a01dc4268a110f9e318450a834b143901e64b388eb013628b403b87cf143a24ec19d833f1bae285203bca41013628b401c803b059e29243328a11010210ac35e8a3d0cc6164450e8077142a0dc416c807911ce2ecc35f86bb0ed609ee36887aa80f3287404d8a2d007200dc49d833514320b9c3508a2080ef01e401c803500ee00dc36b917d12ce217c475823d047609ec16388cb11f60cdc19a82e7082516462c88a1d068603f450c4081944a290404d8a2d059e29243e98039006e00ec3168351143a28841fc80810cce239c5228bb30e45199604d8a2d14820b3c5248c7d07ee287401b8a41059e29243328039066e239c5d986cf013628b43e9803b0c5a199c5228723905a14343b58a3d0cc61afa367c09b145a0b3c52487d30d9e1c8c3a2cd390c811c8e04d8a2d059e29243e988308c7f18fc60246cf813628b41678a490fa6368c14e46bd8fa61dfc3c9829d105d1a863e983cf05e63e8c6758640859f28741678a11069e1af41a78723146a1bd43918a35007200ec36786a08e4700e401d86d319221b3e4b388eb0e451af63678a14859f28743568039006e00ec35e86d10dae1b4c50a8a3500960b3c3a2833711ce2ecc350cc79147a1d44350474587ee100c6bc8a24859f287419d8343059e286235ec039006e1af44738fd514421c8c19d834306920d3450c8a25142a0f3c6364723806e00e441c88b9148a335450c46bd807200d401d88bd176631e464886bd147a28d43b587490f521e8c16186f5142a0d3411e46e58de63be2367c6d7007200d401d87db133222f45d9823d18f2324435e82c3147a28d43b58cbc896b0d9410282078dea07f482b875d1bf9035e05f81191421026e04d82071afa292204dc09b146214bc7a084b514821b4c51a809b14621b5c50a86cf148a035c3a48a3d0eba14bc498816b05ba1b943918a188dcb07f477483650ccd035e3678a45096a1b4c51a86d7142a081c524809b1462035c3728a29193a3bec32c81fd14321d142978f408e8b026c51886cf148a1fbc297893112121c8e16f8a1c8dcb15cc01085dd1262312469a84710d5607f450c883f19de00145128a1114423cec16c841b04ee1e2c5d08e9c8d9f12d43698a350dae285406b8573007200ec3ad880d147e19643678a29004224d45d986bf0ed63a4a367cefb03f63342103c4b5013628c42978039006e00ec309857f126a2ecc63c8a3d0d9e29043698a351072081c52246cf807600e404d8a310a5e00dc309857f126a2ecc63c8a3d01ae1c8c35f865b0d9e1b9451a4723807600e404d8a310a5e00dc309857f126a2ecc63c8a3d096a035c2b986ad0ed63be451a86d5142a16b46f781c70fd2377c3d546cf807600e404d8a310a5e00dc309857f126a2ecc63c8a3d127223ac06b87b70cb628d43a4883b144a227c5088a1d066a0cec1a0834b0fc628641958a14896b026c518852f01ae00e401b803b096a2904367857f126a2ecc64886bb0d7a28d4331876b1df228f2367c6131afa018225ac09b146214bc06b8573096a28a40108f1d1262198c32d8c49147a28d436786e58ea22912367c5dd23de34d225ac09b146214bc01c8037007612d45248613107215fc52289350c0239f45d98c79147912d604d8a310a5e1ab401c84b5148a252c3008cd518b21d6c73b8e7d143a2d745128a211b3a21647eb44b58fb2026c518852f0cce0d7c3678a1514220d8c25a46cf837616948b786a91d7e4204807841d03e5) (q (ReplayFast.packedGroup 6 0x15246e143e58f9620ec030436d8b4e08821a9c83b1671071e2c88220821f11b408781c70b463c9c09241c78dfe0db44c8410f8a9211ac80782410f96168c03087cd021e2d2c41d81c71611043e235900f0b46043c0e3c1c705ae0134094c6fd1c1a1eac28f8128821f168c08782410f9601848c7835308d6403c2ec82410f96010c806807500c21f343e0859707ca2b0c54886130a5e0b7c7cf889d07ee277449f8d5b1f25165e120859701de28ca2cbc40310b5043e12087cb00c21f3c5928ac7152a3b6c03a83410cb61f3c1208b2d0f9601840e38aaf0426079436a810f22162014340446b84821f2c021900d0b4601d403087cf0f9a1efc2b3847108d6165c5938b2516062b1c12281c7152a2abc10981e50daa043c4a345978a921f343e787cb00c201d40218241201a168c3df856b017e11ac1f2852f1e2e165c5848ac3160e0d4c54882df0cb603bc43787ba8b2f1efc2d1856b1e2e1f343e787cb00c201d40218241201a02fc23583e50a5e217c0e3804d0b2e2b344ea8f6d15962a2c55280ef0696084c36a887111d60cd419b82e905d6104420783ed0fb9165e29780750f9601843e6859710e62a6c077886f127200aa439c59700ea0b7c02687cb00860904806887301de2a2454c81e50cb6327a439c86f10e324e42bf84951c1921be03a82df0f9601843e0832f11d60c241998e8507520fdc1d086f687cb168c02180750f9e1f343df8b3116662c145648245038e165c4a48ab104260f9242fc60f1c8911ae1208d3108060904235885b90762d2c5a18b3915a6196c29782df1e9e0cf2235c24101de20ec2a48aa0825b1efc807845b00dd010e096804287cb35548f040438f9e1f34235804285fb03bc1a583368087010c17e8124803f007c1f2404f809e230242ac01f009e22da244c01f009e1222076c01f009e03b2429c04f003e33e2427c01f009e290a426c04f003e4052166c01f009e0b321d6c04f0759212e00f804f116111d6027801f08e92126027801f1219211e027801f1305056600f804f02b100ce027801f0065211600f804f1f2d0a060278280905f013c00f8b7c904b007c02791f48c43007c02786208673013c00f83388fe3013c52747ed809e427a3f4c01f10911f9600f8e788e8f013c3a3442f803e10ba117c04f045d1356027801f09a9187e027801f0c3d01f6027801f00f91f8e027801f17b51f8600f804f1cfd1d4600f8fb8879b007c02783cc8e47007c61846eb803e013c4f146cf803e013c43f46c7809e007c7c546c3803e013c74d43ed809e0fb2360c01f1d411af6027801f1d21102e00f804f08151a860278e828ccf007c0278ee48ccb007c0278e688017007c005463b803e213a2f0c01f108d16de027801f1d1d16c600f884a8b4f007c5c0459f803e013c5b8459d803e013c43d4591809e007c43b4589803e013c42a4587803e013c4384461809e21ca02dc04f00b50dd6027886e86d3013c5c14221809e33f20ebc01f1cdd053e00f804f19c103ae0278bb080871f3c3e680eb0f7e075c2b3856b1bd2010c0a787e906d20dd478b40438f9e1f3407587bf03ae159c2b58f031bd2010c1498e15048a3c5a0ebc7cf0f9a169c075412d8f9e1f340968def0dfe1782096c5490f9e1f3407590b108d61efc7f08461009a383203ac1d700ea11b409680750b461efc1108c990c0615ac0b8917a825b01d43e787cd0f7a1bf483885491c9208843d18781048501d63e787cb00c21f3409680748a9337bc122812480eb1ffc8db80751ea62afa03ac7ff236e091437e8075092a441226ec5210c8511ae2f680ea87b70f3c2a44315862a2d02190cd6109fa1f8218acb490cb60742167c5af23ad07460e88b4884e7403c76e423b8a5e216a0ebc24115d1074657d8b0d1572438457341b1a23e2bea0d0c701097904be399851909fd00861b38021006b06ec2ce80350cad042e1908e3681fb3b6418e409ba03a0f6a049c58900dd021e2ce8d0d095626842c3867910d101fe01f8367079e0bcc61c841b00ee380c0d8801b0032034418f4077879e3eea010c3671eae008201cc5a9007100ee5968637163d00861b3807f19aa021c049803b00ee3cdc27e85050b5e06ec848865500da00843d184bd0bd63ab4321812f01361df42358e33003a402a04dc315063609cc7ca84a50d821b0c0eb80d080430d9c66a80871e6e17fc0dd85af0caa176401080fd0da21bcc04d80bf025e068431d810b20d1024e1b3807719aa021c0dd85af0caa3cdc28285ff00da01fc07e87d9079e113420c80130a4242243d187d70de6024a04dc09b0c6e03fe58f88391641026e59788391659024e1e783671efe080c04981d0810f16bc82b803900fe06ec1b38657007631a4179908a80ff45bc1b386250c52004c03bc5af0376374c32b40398072336a010c077069a16bc0108ae906ce06ec41c8df915d500de76c87c70b5200da03bc0fd1eb500ee2d781bb0cae3fc46e9844d006a3afc51781a30c8500e676c87c7006f037c2d840359fe2374c877402183760d9c043401f80ee290404d8a25003e008450e834d069e285407e8a108043007c03b823b1481007e26e899310a2008400f8a39006e00ec2d08035059e41f4292857a806b164450a84dd133222f403b8a41007200d451a86d9047a0b0c07f8a4500ee290400f8a39107201fc52444dd89ba) (ReplayFast.packedGroup 6 0x2c840ea82cb1446086a165c6f90dc219b43ea88790956150436582bd21b6162c6a385d0843716d45518ad515d62cbc10d8b5908260b2c20288e285972bac5518b2f01de01845ab8ff515aa44b449b82ca882724c4202cc49070e33bc4038a7a85972bac55180ef1d02277c0c6862084372bac5518b2f01de1be456a80cb00c22d5c16f8ff50cda22c43ac8851066a3a042bd820b0c1e125466086ca83ab2b5406e8b211546032c0308b5715d60b7c7fa86e10d5a2cec20286e303aa22c442882cb165e44b40778e81066a24dc4ef857b0912307c48b849f001211544cf821b214a10c458842cb8dc2037459082df01961b8c33687d510f212ac365820b057a0cd40738fb31b1d075637080dd16422b54202806116ae2a8c7fa8aeb05be032c59d86e30cda2d64537883f11ee3a5c6268b11124624b457f83a910a2224420987d50956381c60982cb0d96120c20c81d508523c62209cad516422a8c065806116ae3fd45758b2f225a2ed407781170c2224dc209858711f91b8e3ac88b08ac31e14370866d0fa20c36186882c81bb0374842448f93ae40c206ec0dd091e450c80785a10ae1037668286e10cda32742b0848f1942037468c41f183e21b8c7e546fd81b21bf24dfc83f15b126863e88ff8932f17042df80a5099e132c42340d38b52034a4c0c7f9130126466508f60909f1ff44fe8ad1076e20244d489a3113a30a429a8537071e35fc09e8257109d260e36e830c930322742db497b9d463972320c7d3203a3694009864120ed24ee3ad8d4d0dba07fc8d547cd963a14a40b540079012387c01f8a568003001c00087cc91ff085c1ff83308bef0d6c0658c5f0bee0c3c17185a7078e088225ccc990f061e8c7b084b900de1364291479581a223fa34ec387132a1a0a34dc7950c81158e13d87da88770b443cf909a887335f45a4803f1666106c20e841f08722bdc0098ae3037606e422087fd0f160b9c54d8c550f560d3c6508c990da2216421d85631f8a2db22b1cd7d169200fc599869b127510ee21c81b9083a107c009844118aa31cc5a58d7d0f161eac3688ae3169206ec54d834f130a10fc21d841b15ee3d9418e8acd000a34aa21cc41b15ee2b8c173841d083e004c3c5803f16661ff475f83f71afa2d2432986550872158c80786030b4a16347b08ca119322a6c5938859069e392a21cc41d083e004c21c805d18a9158e20e841f00261e2c75f865311be2d2c20d8af71afa2d2401f8563156a32e416c919b159a44446ae4563807e107420f80131d7e194c3c588df18d22d2c32a898515c6106c57b8d7d16920d344c0897b0a0a2b343068983200a05e42b1831f0ed210f434e87aa930b1f043764983869a2bdc17383f7169618344bd8179159a0c7c1b3843d1b821eac47586d122a126066be8b4915c60d3458c841d083e004c75f86550ca61e2c20d8af7007e2ccc3d487a3216610e43688fff0fb62d2c4ca897b18922b3447b80bf13b61bb24bdc2ff0b5e35724bcc2d7183925de1af9022927731c4593493785be0a9a486c5a1221a3afc4ae865505ae06d45c441fb8de6123c2d082ad098e07ec02642ad8de6123c2d0900f055a3462482c0db01a22e4a481c4cb0bb616fa47dc65711bf42e466648cb85b2466a464c72d1fa21ea2461c1e51b651f363e6847c918302940ae8140840b08145dd848d20ad0e263fb82ef0712178441186190b3d22fe5e7889b0e2e1c6417688b7899e132c129836c9163248c46a8e8c913f16c4462414d829a0e8244ac4790bb634d21e6c9b5120e26dc49385df0ab205742e042b5879a08820e9c2b503a50bd617a8d128a7b230c2cf44ad818a03341b641978b220d4a0bbce2507d904b636b81590fb5048e2568dd481c718040bb829500de195c32681970a06159c29e80d9025a048c83688bf01c5048e326819702ee01bc79b80df02460fbc70b910717b238ca069c48f18961f0c069456b81b215aa445c4a909892206373878506de41ba439d00d1c62441c439887fa382426a43dcc4515bd21de32d833f867e442a021c0431f5921ce3ff900d146e1fbc20d8043115516262c4898090e30bcc7e142458f721ecc5f18851048921be1a58ba290b71d8440b47d984aa094c4264125841e04923e7c51d08591f3602d89108f97068c7de47978a723ca237fc2f520951bf6042856a812f1f1c04b43eb81be0dac0fe83ea8a9712442a545ad8de63bea2d1c67d0e61165e2c68b2c81a319c433980d08a971d74355454983de0a82236cf23026111ae7a88b3c880711bc0a985d487cb06c444d43538e7e1cf4110432d9cb62ae48418ae6848b0cb42bd42438f820cac0fe8ca1200a40ec329424182fe0502094c65b1f3d04962d8859c821f265c59340f78c76226203ac7971631010e12080f7048a010c11680f70f9e1f3402685ad0dfa152c7068129048614742238654808703dc08780431bea2ab2021c0f7008601d46fa8ab080eb049407b810f008601d43e580610f9e37d45528aaf157641940578245151104967a980f7821e1f2c03080f7160209048aa40f780861f6409280f70f960184021835316090496087804300ea1f2c03087cf07ca100c581824102490f9612087cb00c21f3c1f28b030086043c03a8125a0c2049456180af0a922a421f2c3e5024b16b437e91c302490f9612087cb00c2043c02187cf07ca)))) (q (q (ReplayFast.packedGroup 6 0x18a18bc31718410a1638c87d90e2d07360e682848a7b14f412c464583be0db231ec50508b515e629790a30af10c86136805d064117de08480bc8afb3784037457585c204f444e903c861f0094013830e8ad71bdc57d406180c22d5a1b6c4cf09960db2188c3550621158e33e8a52823f14944e0811e89bb07d434c90ec88271f4469f898318dd0ac6358857a85070f3c1798323063e0d94101409b8fa61d143e98fdf013506260c4818d1d79018e0318ade835f24f475841438b2a3042031c06308262b22031c043166e06bc58283490562018c4f6883f107a2ce459d8d3f166639dc579850d166a3674331814300c634fc5998043166e06bc58283490fb6417c1418b310eb63e6c768414387f20eac16f899513260e1c4778759077e166c6d88309001e0e3c06281850286242444b852b0b610bde45681ea8563010c0d78b150ac6018c29f427b81b20bdc37e406389ba2b7c2098ac905be010c59b81af160a0d2475f82b11646018c13d907b06de2ac459982130dae15ac4cc899317661d646d888b915e60d448e08b351cee198c59c88730aea226a2b5c043166e3afc1b78b3320f62ac436b81af160a2b7c1a487da8827010c0d785f6856306bc5828043166e18b42094063926e0ac413d81af160a010c59b84dd08422bcc2be8b3120f60dbc3d48ab116661cd4031883f0ad62b222fbccd50ac515f615884ec8ac722ac59c44ed8de61eaa26ec043166e06bc5828413907a2cea13dc27b1e8a2cea141cab1035e010c59b86d10db21b5c5988b330eb6353488d91aa84f706bc5828043107a2cda134d181050506be0d7826907aa09ec59c43d58f3e1d846398bc10c0e06e42278653057e0dde0d18521002509ee0d782690f3e010c59b883916761e343c58ebf00260ddc02e8f7084d306bc0218b3713162ac41ea8b3909da09a42ec83d51672262c0218b3704f62b24209899518920e1c2b184dd121a22c22b1c3d51672010c59b85af210222c226ecb1500862cdc5588359152e01344ec8ce70abe1ee408f847118be165426381e50de62cc2209c043166e09ec564898b15620d643ed426980862cdc13d8ac913162ac41ac85630fb6104c59985631e6e0f5459c898b156206bc13d8ac9132a001457982690afa24343548e45036a13722beca9704f62b244ec857c84d30f5459c804304d22cda2bec043166e2c544cd8c83132621444cc8bb3132a0e1c13d8ac906b206bc3b589ed1646047c8848637101617942f380e9108e17da209c3d51672010c59b8413035d158e1ea8b3913162ac40d78043166e13b636b856287ab010c59b827b1592262c55883590afa205c79b83a907aa2a5c62c8af3162a0b847928387132a1a0c276457d80862cdc13d8ac913162ac41ac8ccd05ae1eb436886f30dce2cc459987db0cb606bc3b58999176621ea04cc2d90131158e59984138f0a22c2134c839082506be2b181af0afa18f41348b3900862cdc65081b9089e10ec458463d966219142be8269167206bc0218b3704f62b240aa8ab10c7a26545e4800522c62bcc59a88b11083462484d463d84d22ce431e80430d062cda322c043166e1b64322457d875209a459c863d035e010c59b827b1592158c39a857d166232841e98af3000a265441c87db16761b4421d87aa8afb15f4322c155156115f61348b390c7a010c59b827b15921b640f289a51a55158e1348b39035e010c59b87a905a2426c458426984d213b64cf8b3084d309a40d78043166e09ec56488df102e1cd43a58c73166a06e432e844d089e0cec16c8ab109871a0c36c81e51a5109a60218b3704f62b241d483d517822bcc3b087a30f521b4416c8ab106b20794276424984d60994124801309b23bd413441af80862cdc13d8ac90c8a010c59b81af167623f40d78b3b10820fdc0218b370f521eac46f874b0eb61d8463986d1166a130c5988bc117ee183c4a187db1562264c374830521e22cca23fc41708fd06be420841b083e107475f8af3002606bc62a88df0afa20420d7c043166e09ec5648b39035e26542b1494380862cdc13d8ac903ca1b6441c8b3911be205c39a874b166a1a0c32e8d289083210415889379d7e068c87786431676010c59b8a2f1cee23f641c8b3890830b645588441087a010c59b827b159219543298fff16722104458c839167521061fb8043166e106c56f8af31b320014471899511fa2e8c341820b16662684598427b80862cdc2b58839167622c40218b370ad620e459d8adf0c7a09ec3b5878d0efe1e2c59a829d0026198c0da88cf10822ac213dc043166e15ac41c8b3b15be18f413d893711fa23ac4ce894305b23a7c558494380862cdc2b5863d0ac524de0218b370ad620e459d894915bd09ee0218b370ad620e459d8adf0c7a20cc84d89870c1e0b4413d89430fb6264c3ac8851126e2526109835f1561250e1b381bb0c4d24de5918adf152e25244b18d3c91fb0fdc20d8e5715e522c621a8b3291230b641b2844a8df31d041b444358fa210d2102c365040915ae66a8b388867036421986fc863707bc18d856a807306ec2d2805120ae00e231ec6f90676010c59b883911562cec56f834f069a2a5c55881bb0c79044608890568df32b240218645166d1b8e0fe87951285127e8c191aa8827190459d440581e60fb2165c4010b3d086e2c6862d1dda03ea0eac0dd0dc2) (q (ReplayFast.packedGroup 6 0x48e33d81228fdf1b9c44543db85e60f6a0abc53902ad163e2c78cd68fd71e1c84442238f7e088a2d4c5a917fd1a7e3fc869e882b0d9420a419f8dc2067a3ecc5a11c2d0b2603682c88dc70dac37147558f0a268202fc75500bd1f5e5e68060843f19e410f47cd8faa35c23cfcc731ec91a1608486848f2336dc1f1478d9c8e01823bfce5b09711d9e2418f788b9f173c03145d78bae018a1aacad307c60d54587404390d22e3a003c043000d1cce0218efc8e53010c4bd47258086213a37bc0430f991bb602191d8865b010c19643e580860f920d8c0430361013e021804e8d17010c345469780863c6a342c043181517de02191ca8ba7010c72e45c980861d9a2d1c0431d75151e02186968783010c1e0452380863562286c04321cd13fe0218b6289fb010c6ab44e38086388a26cc04320050e0602183808973010c55c4437808627f2213c043161910860218b4e86ff010c1bf440380862b9a1f1c04316a90e9e0218b2a8737010c58e437b80862b421bbc043153d0dce02187d68643010c5a4431580862d020e8c471203502b62df85c3030e02b20cdc0eb07fe0cda094c0430629042e36a8ed48213010c085877f007e018c81081290a1a0044084819b213631bc15b81d1161a2bb45838ad916060b9c32d852f1212265483d8399212507463bf810b204204a42868109033631bc15b909b002200fc03181d106422bf45968ae9168614bc1a4865b06e641ec55d4321907e0746021877f02164084094850d0212066c63782b72136004401f806316562d04297865b20f6074215bc043056d0426021810902520c8403882b68643010c084877f02523bbc0d182b7a0d62d22114c65f0cc220920d1c03f0cea47340d18ebf06520adc4ff879108d213fa084c04302521dfc810810b007e018c35681091b9a1434008822915ce06c45958b0d15f62d04297865b1212074447185b9037a2a7a134c83f160d08a609481091b9a14346f5877f0252143481089250efe042c09483f702121434810803f00c614bc00886ad04d20b9c1148b070cb6242447189950dee16bc17d839917462aaa17dc70123b908a617380110d5a0d2441f8b430cb60dcc7cf8abb154206f6380804b0b5e3d320a6c04320a22b9c1148b0c825f010c5738b2b23ce2bea084c1290efe40843188d1b19e220b43e0812f0c9a194c04685af021206f48b58ffb209202f427184a10a4504be3bf81290c6233c441687bd1ee61f0473b8d1b011a4084807812f02f205d40b7817b033205342918c8d094217da134c9bf15d10536318812919e239dc3bf882d0f7a3dcc807812f02de1f040bd83a5011e1c943d18701119104be3bf803f0c1a13f468a41298efe10d4376812f0872107c414829d064204a4823890c825304bc20f877f0dda20a421a8439053a0c842ec916f06be106c1fb810b13d600444c29021007e20645118129204639343ed814d05f631a413443218c9a2fdc25c42fba1aa0f8c64c412980862b9c0d88b2b15722d0454f834b025109a61fb90231c9a1f6c4ca8993179231243ac8de70ab202fc0a68227086e332c0ec8d012165089e57a8a9915c22acc173886e829b264c3ac89951cea39848a0412f8efe1bb43de909b04220b44313844f025e1cac68a805d07c6010c1af8f3706fd04be3bf909b224a18c421a803f221a1d3439284e9138e00741af822682171bcc7c4401785ca0db2008c0111c6200fc8664011802240343bf8016819f0be40a640178022403408580cf025e005c33d8320802f0044806810b019e005c17c837b1d7d005e008810b002e04bc12487bd220e4032124c72d04921caa067c011201a1fac008900d1066010c097872d0022042c00b872b049209ac03187ef201a2ba417d8b4316aa0fdc211841b0736004c58784e309b20d2413483770f7e1f4c3e88b2d16961b4c67287b306662e9c07380cf15410dde008882d20190bee097866f0e5a0bec84640cf819e02f2190c72d04d63afa17dc2fb00224034085841b22490bee008810b201a04bc337872d002e1cac1248c390a32292c3428a1a825f1d24021801100c61fbc5a1873516aa2804085900d0f661d3c3208b2d15d2441c3e88b4b0da604bc587834903360fdc21084231052004c284895d20aa1f6c4ca899317921d6480d84770fd904be0978c98833721fc1a8412f88360f4c42040178022042c00e826d0cfa04bc00b81990642465c5c840178022042c69b801d04da19f409780110216066c0b790490ca5004601f8953002e054400882f902a609b433e82fb0e66330c2b18b8d09ca11fc21342fb807e254c00b81510f05004601f8953002e05440a584e70a8e00442e787830cf6280c5cf4011807e254c00b814b0b9232640084017807e254c17d8377182e139c00b437785f6151c27390c10ba90bee01f895305f20bec1d2819904ca11bc8608bac85f7010c01f895305f6388c81984df17ae17bc20142fb808600fc4a982f905f6139439483a708fe388a17dc03f12a60bec2eb85d308de09b42d1805d03310bee01f895305f20ddc17d90c108050dde1328f93074a0afc14a87310f860ddc2eb40179406148433d826514b60a541d18fcd057e005a3b0c7f50b8918fe4c3863f0f1a004a3a2c5570ab2032442246fd808627f457d8b4f027e04ec1b646f78086283c58646b185ce3d3c4de4699807e) (ReplayFast.packedGroup 6 0x3724037811f052214f21f9c6230ad610241f184210bae17442f7817b20ae11a41f9837b05220014471895f092e1ef408f853d9726135e37084b8892f162c2c0859901ce0ddc1a0833288d311a479043e78ad604dc05c8caf0b0a23c42cc88d921560dda13fc3e7017907ae33582ce837f14a4760889d0cd61c3438587e111e504ee47889b7027502f626b86ed06f615ac213884f0736108405e85f707c6138c34c8529000a238c39f867f0756100c1fc84371b8e082c3aa83210ba6198c10a84b70c86235406681eb150d02f639a80bd0be2203205ec56b084e135c1bd83ab0dda100c1fc81b11b3a213c1cd8421086e1cd42948639037e0c8433186f707ca15d4321889d0d6238f44af88d5017e033447880e7042e0854541850d071a076413f81370e1202f439c8687059e088435a84970b2102f618a86f50a7a1a943e187c50ce202f2275c27f1a2204ec30b87390b223df20dfc639045a213c1cd85290ad6109c26b837b07561bb420183f90362367421084370d5a41cc03084eb053e12dc44e8e3d136a23544788a83071a09fc0df8739027513ae2b5842709ae0dec1d5840307f206c46ce84210d2e1c346a6838d03b213ac4784639909e0e6c294856b084e135c1bd83ab08060fe40d88d9d084212e431c882d064235340ec8a8311aa30a44dd84b6905b198c870463989720e6c294856b084e0eac6ce8403062a1a5c81c44d789ae33542fb413b871e0e3409e813b0e12095411088230c2e164226bc4030ad6109c1fc81b11b3a213c1cd8421086e1cd443d8eb1064221f433184b90dea0c4c66a832b0a7a1aac3e187c50ce20f8c23883b109c61a6426b85dd0a5226041f2889d0c1e248c47887af105a15741c78f0d0c7121ee0fe84b90ad63674427839b084221ec43ec403084e0c8433190e10a521a6466a84e290f707f449d888109c5169e33585a690e711c46b241eb83d622bc3f8485587ee113c22581bb06fd1f9e36e87e6909f1cd4069894b0bed065e09d813d032d212618f832303fa0e02423c4711e1120be37a87ac81a3100c25c833b06960cb41bb83cf05e645e418f80d11b91203e2048daa8ce7084c826453d8ce6369a151c2a30a7917f637a81fd0626137435545fb8bfa17ea3dbc31f063a039439147b385be084c1bd831309711e3e3a9837a8dc31b4436e86e08f173ec417a475385be100a2fdc5fb00dd1c8e738813103991b866b58320810f1b9c0434639817e42ea31ac6390c6a004a35ec80f101a17ec5e046798cba095c0ef821510f9170e0d88fc88b5b19e467a441f8e460dd21d6c38d07260eb420f45a9827a04ec0e3441f827a167a1c5c7f9120e0e2c26785be8717241c4848f6305da1f82156c0c3104907ee0fd841f034741cc44041218f1e1f4449481a30241098e4b789070f721edc3d9871f0716170a0fdc109083e1af434c81fb055a2b3c5658acd06f639dc73a826302d60802131c699103214942948e9904c62b12156c41f0dd907ee566841f15860dec37087532059034e0fd85a91942034a0fdc1fb055a1d7c2d647539582042456786630d321fe420f8ac30eb630fc7688abf12960a34562852921c2342455246e19cee1b82056c9070ff204040b582eb06da02b2370c41f0d7b2b0c816837a814b19ac3348c49120e34b469a84751ec602943f2441f883e0d7c552441f86f6107c22086bd0dae31bc56644419fea35e4196441f86f61b847fa86bd0da2107475f8fed083e0dec084878b0f561e8c22082d905ae194c5528c7f0dae2b343e8848e8dc3107475f916e8d7b2afc1bd89d50d320d7c55286bd132a26644c98bb30eb2214437082dd1cea01c420d809b159a2b1c0ac876b213620cc886860f1b6a218479b8a8a8dc31a640848acf154a1b841fb8753158e14bc0b5843515991d4e0848acf0c5a261c6e8876b213a2b32370c69902122b3c3fc833106662e8c10580e7159a1d5477589090a5214bc56280fb158d1af63ed837a868b2d7c201834509711a9e1d384030ad61a5c2978e3c8c870b84656434d8b4a14ec13142298f6a08a2122c7f90699002636a8008815b1ee405640e381c6252a0d4c7b70489019e0d4806681af1b8406b40b580d202d2124c563049111d63fc84748c1b01a43a945b58b6a190a2eac5b50c1900662da8018803716d400d44e98b6a13a2031c5d500c517462e8806282a7054c03145c78b8e018a270c4e100c517d62fa80628bf317e403145fd8bfa018a2e5c5cb00c5051e0a380628297052c031415182a2018a2fdc5fb00c518e631c80628c5318a403146258c4a018a311c62300c517ce2f980628be317c403145ef8bde018a2f6c5ed00c5139627280628c6b18d403144e789ce018a26fc4df00c511be23780628a831504031453b8a76018a114c7b704510096012885480f7177403d434d804a265a187c2e1105d0a1618786bc841b1fe414240098012083219cc339189902b63d980ac81c7038c7a1412d869a04b230acecb0d4d0f3629483cc880b03d420240678c2a019a043c079010d00ee01d83e281af1b8c06b47fb8ff6423a422c7f7109102d614a80b49083378c1d346ef8f1a347a0edc5a103b512b63ea8a1e823f1bd48f6403f807e047a23ac52912050b3e01284ac81db0b3c25e4003800603b2014c02908e9009e013884682571bbc0954825805221123f2c0290fc9))) (q (ReplayFast.packedGroup 6 0x3d3211cc1b513ad071637a84b8830f14843d1414785a20af43d440d185a208e205cc01b016502b639a80ad01a2051405c86f3028e05b62f785f321421eb20a3c6f3047a1bc43d682b3002618940f5851b088e173c30e846e8173034405c80ad028a267c1f1869900c2061c20184210e6a0dec16f81c5028e17bc2f9903300de0b5c3d686d10dba1bd419084b9042621546d4414788060dec056869900c2034405c8145133e0f8c0c384210e7e1fcc1c1884f073610dc39a816d1e6e0ddc53d88db176625cc11e8259217a0c843318b870a4a149c1d386230ba2051c6a38c79092a365212cc6f509ad08f6314820f836a194a0f5c6250ca505b6056869900c2100c0b68411081e0fdc1bd80d1017205144cf83e3084210dc39a83a907920d4c2c8850903d606ec87a801302a218a41d087c70ba107ae0f5801302fa06d41bf844c83d70b44225882f06fd05b639a80b901a20514056899f07c60714201837b0d3201840c38421109e0e6c402816c838b0cb437a8e3482db0b7c4cf83e30e7e1cd40b68a7b037f3cdc1bb41978cd207aa0b6c69900c21fcc1c1843711b623544b983050eb2208c19883330c1e039c0a3889b0cc60c8436e90bd02a206d420c81a4828f14943da852d0a56173c26487211f1e071444f414581a202b405c87350bee17c48b640d1815a1a6403080b901a2050641d842682770a6412c40ad817202b4068ce7707c502f687a8012815b213c1cd852901720e0c2018421086e1cd4104873f0bba02f4030816d0972051c0df8353112609fc06881b9036a42f41908213015a257c63c84950f5a03b416b913881a31084201884f01720e0c1cd852904121cfc2ee80bd00c205b425c81bf086e0d4c449827f028e1fe439a838f217a05fc0688907028a0ddc09d83a70c2617042df81410e1627da09dc7a52201034645d81470842100c42780b907060e6c29482090e7e177405e806102da12e40df843706a6224c13f8735071e42f40bf86ad0fe2247443387370ff2034436d87ad058605141bb804701ae45bc11e837b0c1e083c16f884d027616fa0a2c7ad05ae42f4086804d033e0be40cb8419206601bc0a283a0871f108420183830a52177403084b904fe10dc19083e7042602b4819895f21ea31e406886f10f3614842f5916f0b2a0ddc1d3861314cd09fe21b86dd0dc20c84056895e837f02f40a3816d04121cd40ad81bf04fe01bc1c786f307cf1eb43d182d11f2a004c290851f1a4a03b21c7c1b503760134379848d0de21eb426082d10a3e004a13fc2d7126506fe0ad8147041202e439a86dd217a06d40df897900dd06fe0a382090e6a02e40cbc6dd217a10640da808b1d6235940e684871a4a0be44f7418784121cd43b587330dba1e8a0a3c0bd028d05f637a82d9036a326c60e416d817a1cd44c581478ffe138a09dc39b0bba1cf439f85290ff21cd449f89271d82227433582cf07cd02f61048735017a1dac37840bd81720d443de80710642213c104840308421cd405e82df06f60cac09d841b16ee0f3c03f887101ca0bd45ce8dbf0de104ee20182df06f61cd43d9813b17c642fc368849e82770e6c2ee85290e6a248c3798553073502f603883210cc60d443de8641074e0e6c2ee85290ff2100c37b889b12be248c46a80bd084e04ec1bd832b097226c43688b6e82770d443de84030e062a1a05ec071064219041d3839b0836051c6bc84b506ee33bc1bd40b9909e0e6c2018421086e1cd46ce856b036202f413f85f707c602e434c87e70bba14a419086630dee226c452895f11aa22a409d814705b212d462a837b0b4642ac6bc8376828f0e6c34c85290972084c4d886bf0da2125442380ec82771dbc3b88707032e416205cc42104fe0f8c39e873f036215ac6ce884f0736100c21b8061081202e42ee81bf100a04ea05cc06104fe0f8c2fb80bd036215ac6ce884f0806108439a80b9030e1b7485e816d0cd219ac386866d0e6a1b7485e8629036a1cf439f839b071e23c4401892707ce02fc167837b23061a8c692905700de17cc0a3817c87cf0e6c439855c82db10243dd88d3071e1c240b68fc6871f1024402838c82db22744db87bb11a6226c49186290e7a1cfc3848255100a200c6b3816d040f15045ba4187817215ac20180610812108413f83e30e7a1cfc05e81b11b3a213c39a83210e66198c0488fc711361eec402880312be26d449188d31ace0e340c3825502da15cc30f85110d7e084c4c584b882db0e6c21b83a70c3621141b4815d0ab102e6427839b0a4e0e9c31187b50a4a15ac2018061081209fc1f185f7017a06c46ce8421086e1cd40b682070f7a1f54190873307ce173c2e884c9026e0fcc05c815b06a61b0412b839312ea1c8205cc56b01720e3a1f9c4fb22021a8c1bb86d10dea12e41a5880e871f1024210806f08d2047c2c184b90b320e3c437837687cf10242f785f300de047c16b84b9071e2e8c437833b23320dda1c7c8e311ce00145d9837b0dc2460a103c527074e188c29282070bae17442f785f300de11a416b858b0b0232dc2cc8fe71fee3d82103c527074e188c292820700d606e42f986510b9e16642348834840f02e45f5416d8736149c1d386230a4a15ac20483e31b3a10841d483f3026e05b405c838f11e2239442e84970b160f9c2c2837b0b3212b41038377064221bc25c44978f7a) (q (ReplayFast.packedGroup 6 0x5cc66a8e771cea27740e5800d107a400401689e116022c1c5818ad9158608a47d285cc84531d2c3be86750e5a09441c582290fb61b443d142298a4e26544c98c49070e23bc484875910a2225475c838d20ba0ecc114438b8be239f20b9c00d02e61d6c73b89dd1b3a1804302838b1622288c5978aeb16a62bfc5a6866305ce43847cf8abd15461bd4378804b0b5e09621c5c60102e639dc6ce89dd0eb6003441e84d920022c045818ad91612198c173852707161db47e386130be1181666a81ca8c0305cc167c75b0dba19b43bd8d6482cf2b541d58d0302ce235446e8c29113631441c6866b0cd2155c12985db059d05ce006817310b239dc6ce85cd16222d145118aeb15fe2d341a482e71a4d1736006883d20022c045838b0315b22c24173852719aa1b4c48481cb1a5505ce00686e71cee27746ce817316222d145118b2f15d62d4c57f865d06920b9c3fd8f9f157a2a8c2d7804b12fe131c24a84a5224233247bb41738dce003441e84d920022c045838b0315b2149c66a87fb03962b0c5558173107a13643fa8b01160e2c0c56c85290cba184c16f88a51b0a3fbc4538495155625fc2e645f79636197458b41738be220444068c7302e607ac3298629185d174e0a886290ba1172e29487fa8a171fd430b850b0b7d16062a086230b010a361cd83a70a4e0a322e1c4ab239243bc04045ad8cbe0b3a2c2c60f19fd14fe3148012805b1fdc01644e18a523aa2219c26d019d0fbe31185f10a82173a146cd2f06ed038e7d880e51bb5003614686090c023d0c70585a10436038c2b8800d07de05cc32b428d8866180414684e10f2d145e4718995111e424c08743fb8ffa04f41fd44ff8a2e13a20b1c163060d12be3ea839d0b0a12bc2d68868869b137c031832d865a05443c1428d869a1694300853f0cae06dc0d98c730b6a3c440478521051910ce30085a10865138630088111b0e252a10dc5390fa6086a22ec7fd005910ce7c3865702e62042206c6d316890ffe211801a857b138415e43fd886601ba1d7ce1911f20c8a1c4ceed11d90d161a28399084d0d7641c87db15a60d6c55042d38376169402842cb83ca2f2a0c6cc0100c1020e0c68082858b0ffc16542b3811a1f3a14cc7f90e0a02b421b8717116e1c62131c39b0a521fe438280ad086e220c44e8fc712e624fc2068719041a177c0a7421d8806170c2b54043895616543ea87890dce1f348e48d6904461314021804c80af00c4688860f22d100c60188321199a1d8c30280570cda1b74162405784c600c419085f10c0233343b187f300ae0e6c29481b10e0a1a5c44d88d5113a25c418a84030ad602b421b82ff043a072c75c82990ed6275c0bf820c85331d8c3d142639786333210ec6d10dd23b5425c40318d5a00c4213876d0cc617c4300839b0a52333413a85d90fe61c140568437043a227447889710e2e47142678e770ad60ff415982570c320eba10ecccd0ec60b4c666856b05c2015e02b837a80630c841318705015a172c1bb8031197e31ca018c1cf0972087440b916d133e0d741bd83a90ad600c418a42638642172c0e7804d09721fcc3b688190e0a02b433184370bb217c43008ccd1fd6237c1cd827505ae1d8c7ca85290f5a267c368831504c6192c27f879b05320afc15c829703b22f844a8830517c62f3c44d8d231e621c5c8e2869f05ba11741c48fdd0ad513fe18a8705015a147c25f84711c420f364a88be31ad6100a131c39b0a521fcc38280ad086e113c1fb90c9002617ac2ca83a709fe184c2b588231f8e0bbc17689b5079a0db413145cb8fe61db433185cb1782232c25c8f37199a174c16b876319ed174e62c839b037617c479f852906ce100c5e9837a8b97181479b45b3901a204414a85cf0ba22f1c7e745a389ca173a27fc3a706ee0fdc23f841b09fe100c03083cf197203bc25c802b069624e447583370416084c80f83208b07007417c8d3b17ae09b482483d30a323e64329457f803a34ec5eb806b09d10ebe2b58421015a1c6412a8717086e083426686fd075e3cd402745538cde19f435744538bde09fc82b82d70e9e0aec229453d8e02091a28dced92086021206cc7c7208603621f9c4df0e6109261248b76865b052c1278d3b02a5093e273867b0e55072e19686ed049e072c1f945118f8a19ec0a983a489f7099452d847f0b96119a26dc4e508fd127e272860d1ac2127a0c7c18f0cea158c39584e509ce137c23f801309af40cc06740b1837616bc058448790722b52220c12b011a121a1a1c72b1ee6137c03741cb839616ca1a0c4bb15a9093e19d832d07e60d0437682d9013b012c380809d0526093a07ac0f501e6013a0f8c91708be15fa058c04b1c0a136c0f880b1094a1d9a1a0c44106820d0c0fd8ad50eb612ea1a0c441065a1bb41bd834106ee232c02e8f368993012c37d8a7e895b19b4609449f84fe11bc24bc4e5057b18942e741cb84ee1c0416c82bd03961e1c09544878e020b6404787a7039511062018ff5065a1bb4220916f12fe1f2c13b444b8bda14ec4c4435985fe0d643bf43f39fea0dec1bb834108050f9e23f83a086bb0d741ab8427043a0dea1c7c0010ab90b6e18986f3093d0a363d487a3051a1c0416d438b901a138a1bfce770ad50ace29487f307fa208c4da890708ea0e2a034c06d00d2175213fc5ef0be601ba12cc4c50a3e) (ReplayFast.packedGroup 6 0x3a9c23a866b0d860da43f084cd0e2a102c1c9413f8e1e1c4436183b3071900b6428905c801f14a46fb400d805a33540fd817b08060b7c34c810908421fe40078f670bb230fc1d4875b001a0e6c294842707be33342b582911a9a0c8441681c50531045608a8718804b14a462485590aae3bc448387f9027e11cc012413f8ff214a462489071de215642d8836d112e3e9a07bcc49027e3bc407b417b801e00b466a81fb0d32003437681a3021230fc7b3875b075217640bd8ad916022c2458582df0a521fe4331860b1e121eec5558471065e1bd45cd417b801e00b47b385d90eb630fc0848cd50dda1a640c5852902f6071c12c8ae5199a1fe4331860b05223c24553847118b909660e3818b02f6003c0168f670bb230fc1d4875b021233540fd86ed0d3209644ca87db0da21b5c14c8ab71f36333214cc5290ff2198c78487bb08e20cbc8a486aa84b3071c0c5802d0d3214a40078f670bb230fc1d4875b19aa07ec1c38a8303b20f7c22e8886838f335473b8e7482f700b434c8529001e30fc7b3817b0bb21d6c08481a319aa07ec3768b4715c61fe416f83df199a366c1488887132a35b20c5c00f005a30fc7b3817b0eb604240d18cd503f61bb40068b1916362b6c1ef81351b3644740c588e31a12379a0c5c2df0d3220640b5852514461f4c3168e9907110616336841281e3077c183400f805a0424016869904b210843fc8697015a33540fd840305be072c006839b0a520c542138437001e0c8437b889b114a220c471892311aa22a44b988ff00ae138434f81c704420da43638591058a0614078818b0662171410a836c838f079c1de8a82801f096466a81cb005a1a64006839b084e07ec637807107ee15ac1d5907f0ad610843fc869708060b7c2948315086e0e9c3538fa11212226c44185750c86238c498892311aa25cc06684e11b02003c14c81e7185634840e34259805a042412c42cf80ea36ec5774259805a09643168c7d002a40fc016864104b3068c42c8cd5005a07ec3768819001a288c73b8e751b3a24244ca85170fb61b44811804b0b5e368412c82fb1d6a426a0d1c1a300590ad624a80ec855b0bcc1c087b682cf198c0b3428781920ab2114c5150b11085e3dc83f1003d04fe2948c49027d05ce4cc8bb30442244c00486c082cf265448489991766264c0d489f7020205da09ec65d0e7604f209fc9070ab223047b1413d83c61a3a07ccc6b13d102ae68e81271d721b0411040a383ca1fe4294865d0fb63fbc4ca82e305ca2f2462481270d22209402bc5290bbe42d2016c0a300c2151c02b874b005a20340b385f0805b100c66a837b05be072c3a58705001a0e6c21383150bd20c8432d8e770ad600b41d5872909720e2c294889d0f763f5c3588b870aea23c44db832f042e14341c680ab1b0204fc07c8f5d118e2222055c7f50c26208c3b587010f45015e0518061084200c47b380a30842100c006839b00c2109c34b80ab06421ccc73b856b036204f41d382870dee26d402b413d8ad61fcc01884030a4e2f7c10e83770c1e3ce2055c0a3062a1a5c03084210fe602b42018547001a0e6c21384370d5a39dc2b581b101560e9c11485291212226c3dd889d11c62354469897119aa0dec0e583ab1d7225141fd86b7041a04fc3b98664815706c42b587f30806149c484889b0f76229447188d511a622a409e8cd506f6072c1d5833d14d63ae45068945071a003c055825506fa225a09ec527036215ac3f984370c26087423a87730eea0eb41298713029e1d842ef813d0569028e0068173014633540e582cf050e059c17b8b2115d62d3456a8b450a520b7c32d8e7715fe1ff448489950671059e66a874b1cee19bc606880d02ce36e41888ccc85ef05cc16782870fea028c66a81cb0e96003441e8b01160e2b645848ac30a52196c16f890911c639dc4ee8ba315561c047cd88b3199a43bc8b442cf8bd2028a0b3ce7d0b763842051c1730ae6003473b89dd1b3a059c14382cf16222c845758b5315fe2d341a4852905ce20b4331816b11361eec71e86b1132a23544698215067219fc66a8ad50756340c1fd8ce30c860e34051825305ee221219cd09316890b3e19c82cf0c0a05cc0b382871cee36744ee800d107a27845808b0b15da2c242948cd5187e0b9c4a7876d0cc605ac8f48ac307521eec44e8e3d136a235475c8575060e003c4698971042e13ac10642cf859e0ce641e8ad8859f059c42c8173050e39dc6ce89dd001a33540e58e75107a27845808b0b160e2bb45618b090a5212dc3b686d31c7a254446a8fc7024e347410b8eb90c2e18640e342878be2150431185b282cf39dc6ce89dd02e60034114828716222c845758b5315fe14a41a482e7059e2d143ad8d4d1aca33540ec847102cd0b3e1a4865d0d6238f4073820b0dce12ac6c7862f18290a1e1678229001a335432781cb0faa367426c883d20022c0458385290cba38f410586e709563054365862f204908a63ea8cd50be2150431183ef0ba20a1c234822907390a1e6dc885a8453141c2c5417382e61d2c66a82291cee19bc606880d1b7233342f8828706230a442a2873108ca13a2114c17319aa072c382800d0ffe39dc4ee8e75045228145888b21168a288c5978aeb15fe2b541d587d71f421f6c4ca8bc9070e0ce41df8311141a2af43428b4d0cb6135427c87468453))))) (q (q (q (ReplayFast.packedGroup 6 0x43479b916f04561eac63b85d90c1e044c16185d502b6075c330865f0ea2002c31d886312422264023807b117624c411b828b125d01ee2938c49120e0014039807b1a59075e006852720b60fa4784412b804e1a5c056839b06f60c54041800100c20f8c2d781d700961fbc41d812b084d075e000800d0dce0e9c293806107c612e40f2840305be20ec4418427175245bc349860f08e20ad46c24027810601e401340ff886a2c1a03cc78502121b9c2d7836f0f561e8c75f828f18fe1932013c00101fe020c04380790216009c041820703ae0b12103c08302cb16bc373877d0cea05920ebc001001a1b9c0e5877d09c620e43d18f3722de08ac50287d7165e2af439a8c990bb2183c3ed86370986056c4ca8993018a197c002885103ad01e600090ad0002009c08581cb15d21df433a8083021a1b9c2d7807902cb012c4bf84c7094a337c6e7849280f3000400682df168628043c88abb22261f6c4ca8999070e242445e90750ea2218c023823f05861eaa013c0830216072c0b2802700f2088a013c00116b22d4403c800d00022d0c50085990f222aec01380a315fa188c2a084ae82cb059408580010106081c111c83900210596000810b01062cb45a88ca3215a072c0b28001040f25fc254812b09c50596000800d168628043c88abb22261f6c05184c31fde265439c873b05c62f24624838710a61a44117855502ca3512043cf8d0dce021c4eb8222838f000425d408380020034041869903f6042403881c707c60e6c1bb80ad0ad6177406583b7192a20220e3c00101061e1408481fb040e2c5c58f81c70bee0824261883f155a055458042078d3214a43c28071021207ec103883f0622072c73a834102aa2a421a0c00d0a5239ac57a8af90cba0e2a188c529040e08240c5831115322a746f88a88862317742948e6b19ce2bd436c8aa8840f00040068b4319462a8457e835b01960b846694083810610a4000820707360dec1f1840305be1a5c1888082867300347aa4311801a1f5437384ab0b2a160470385290bba211a103c001040e03fa167caef03022c02103c08308520004165810b010600340e582cf16a62a8c575865d040d0b3e0e58839001a00045748ca31542081e16f838b0a4a14a43118b74826b188c10340838002072c09a83e3062a0dec1cd837700c20e9c201894d084e020c3be82cf02aa12e214cc3d305310b3e00082df07c607946a585dd0455020e00682df07360e9c2938377062a02b42108697010624247cf88211f3904d600080ff000204d4165cb43058b20e45a24135821604d40e582c515461a1455e839315d50b1608581350efa20e4162422b8efa19d437387ab18ee08ac168806f04fe06e45fb81eb0a7d0b160008ae909c605540008aa10f222aec1ae8bf5118504d6000810b026a03fa0e7c839163d04d600681cb039e20e45a28b5314462a8c575865d0269073e000800d15d22d0c6518aa1215a04d616f838a821700041a040ab8002138a018c151047a3e4c13f401180022d645a28abd05962d4a006c011000300344cf8cd5000100ae077802a8003003462c800d13d6000418a8697058a1084056839b06f6073c25c800d0a521fe40858061006202ac1ab81be8217073c25c800d086a100c08583208157108429481cf09720034018837f03ca0b8425b88d518be06fa000c0010589009e32e87db132a2f241c38b5b01560a7a000c1cf001a00040138359059e04d455e8ab7155a39dc21a87f90a52235c1be42cf839e00040138359001a2cfc58b8b450ff214a473b84351cea0df209ac1cf0002009c1ac800d071a0b7c09a8b1b16a614a473b843508ba0df209ac2df0db2073c1ac800d0ff2197419c8b2113ca0c4473b843514462c4c09a8b19059e1eec10986791362238c4af88b90d761dc4202438d839e009c1ac8adb15ca1b64051802783f62b52000c00d039e20643fa8027039600045598ab7154a2ab432e82df0a520e2c54481bb1e6e16bc1c68feb0c0e333446f8c7305ae17ac3cd90c9089d0e2e0658cd28003009c0e5838b15962cfc58b80011cee2bd21cec47f002606d422640018812253c59e8001071b16bc1d64001839e013454c80010da223a465d8b24871739dc01381cb1cea0e2c58d8acf15f2079429486d90fea1a0c4ca8c49070e2d6c14f84e11d4e16b4185438b9cea0e340e5838b06722bbc4a7839d16310eb600681bb1e6e1b9c47d8ccd07aa3bfa1cec7f51fde1494043800e871b0e7473b838c873b072c58d8acf153a0e4e34e88c2871b39d40e7804d03961fd440c865d07160ce45778f011526253c7258b1916261b9c65d438b958a172c5604027839e2a9c5708ae503961b6455f80a315b5000617080cb0a52339c3ed85df0bb6265462483871c7e156c753830b0002009a131c26308410e2642c846a86fb408c42c8b6c86731b64051426386421ccc3318262866314a430541cf839e003213cc7f50661020e3f983a706ee03bc16f839b0196149c48487bb1f3e0454498832f010610244ef89d3061209e415143318c2615e2188c09b00190bde0ec820b0a790b1600686bd0ec631cc2fd8cbe853311fc22742918b42131a12cc66f09f6139430641c795260d6c56241c585f245120d1c5410c6a168c2e881510025062e8a5877e81630dc4058417b85c2184c624838711de241c14f8cb100ae) (q (ReplayFast.packedGroup 6 0x3fc41c8b4d040220e455e81e5169a2f241c38681100a3b8c18341638f061e8a07fc487015300040088ad322262d6407f80a8824301ec80785ff0e9e0b5c0b182bb183a1e0a07fc001169608040008b4b024220f455d8a0117920e1c340894709ee03fa090c0010e0a2aec0908200839301ec8238163900201ea090c00114022f241c38681128e3a9c6c084f7076a1d1a054c00116b220f4889801115a6408c432800101522d4455d8b4b14022f241c386810e7203fa054c00116a22d645a58abb14020804170865b17920e1c14f8681128e26cc6c0830b08b21ce41da80a906ea07242d840ffa3420a02008c00100222d0c41c883f01fe2d12008c00100220484271877d02aa0004008812109c601140114011802241cc0b1883f002207ec0118071008a2c2c5768aab142e310c1804163800200446518163001a000434c802300e2088c73a85730a5e2424471835f161e3aac03c90fe82c70004651801103f61e4400680010d3201c457e82e118e241fc59640458b42058a008c0010046138c022883915aa004416c85a103c1011600084e300462b4c5ac8ca316a2011457482df0206073c04e8b2d0bda2a840b2c0ef04f101160008ad309c6008c55d91130f22011426141638dce0594103900f052a0a3c3d589d7036a097a022c00115761ce439d87db00022804215899513320e1c45e804515d20b7c0b18ca482570034000812a846f18b465342238002086c596421f8dd21cd4104877d1e75033e067801282071ba42d08ce9043e040c2e14211a31243ba103c6e702ca3bfc807404597921d1c230865d11a21a4414d8471008a1b9c1484103984a040c4eb41cf8d5208e40aa418f83720a620b2c6e70b423cdc813804d13ae1fbc3d582d10025047600686970ea6226a04ec09d088103363be818e80eb00045744073873e119c3e08cd91915015e0068309192e2022013c09d1315008e02b8315004e0e6c1bd80230396000400681090ea602b41f186990bba14a4190865b01e201d4065807306ee1b4436a85af0972012c42384c680eb000400687530d3214a486e83e280e7003434c85290642196c0628f4b09a9008e0e580228093003433b4023800200340138057062a0c8432d839b06f60f8c0b280230e860f1c0f3830711b6235446c8ba9113626a4349854f1011008e000816500ae009c1908315073601d436a84b900c2196c1bd83e3086e138c41d898b02aa1dac04e8377019601cc2ca80cd039e14a431191690caa176413f81a70e9e108402488db11ba25cc6288c8317a2157c08e84ef004501260658c5f13a61a24360855f10c624b40248fb6839f0034065889b067223543448c5e80e70004006839b06ee032c1f18437074e149c484889b01e22234498892300e60da401188a1051a453a04ec2d906e202720b2c0570f1d01d6000832106f60c541f181650f1e138c06680750e860f1c0f3830718862f82066c001001a16541f183c90bce033407883090a52236431189a922d21954404827f0e6a02b416b82ba80eb000400685950ae6196c1f1843700ea14a4311916f22d219541bb85d9034e032c0e78b5b13a622344af88db023a2ea48bb83690046245400441cf8a5a1b0441282210abe313c8bb416580020034190865b07c60e9c29387531136254449188d502ca03c426a874300e903c61e485e7019a313203ac00d0cb6226c49188d502ca254426a8075100a03c20b2c0c51de2201c1844075801a196c44d895109aa20944018f0880af009c02b8ac5162e01d458c86d301062c8408481cb00022c7c1048b170fb6130c4ca883f155a001416740838002073a02bc001001a015c5a180830d320424013882b107e2c1c0fd852906be0d641be4057804e020c0b2805720461b4c1af818b907e2c2202bc08302120594104802700ad028e31f90c90025015e0fd86990a521774673883f0422028c10387db132a312402b884a814704240fd8699153a2a441af818b01462a22108c10903f61a645a38a9b1612081c1af80a315690596000802716961b4c006800101060594084802710b21a6429481fb02561f6a0b2c00103f60d541af83588107000404182ca8297052c64c832c8107042c013808302ca088c10886d30db208dc5a6421180020034013810b010605941118839169a196c271916f006a188c877837115d614a41688211157908de2d78ab50e02012c4bf84c70946332441d8f371611088e000800d16961b4c32d84e322de00d431190ef06e22ba429482d11576084616f8ed51ac626c20e0c001234105960858083040e009c0e08164840f1bb41ac916f12fe09dc3e58d788383003441c8b4d1446196c0e0909282cb0004041810b02ca0cec1aa835918da3cdc02e898a82cb003400080271696196c856810b212604ae4ca91a11211020e08580270396020c09586d302bf20e45a6412b801a020c41c8a05169a2a8c575865b01960b7c8498cd3132a14b429587b117920e1c5ad85b103ce45dc5e28374810700040068a0115422d2c57480cb0da6196c82f82df132a266c1c58ea5179231241c38b5b13ee320c2958d0b0d8207940f385b110c601240af83750d9e13e42af407b8b2a45a432b821121dd009e04180790106021c095802706f60c540418165039612e40008403074e01841cd83e3086e050400081e505be16bc373877d0e0a) (ReplayFast.packedGroup 6 0xb7c29c8421062a0c2c326862f0cae051c0dc840b088a116c14a44458512451424583a2881711ec01141478b1a09dc32690ef0cae03440a384450815122e00d82f8888b0b641d484450a7a07646c68fbe857309dc2c6853905b205544c5870122d2014c877847f0572102c23dc63d2065102e1d18f171db90cfe16f865b09ee11cc08a837f03ce077c20882a312e61a7a0d0c0230b1a004418a865b06f60c2c00283b712be26d40d0833f08e21764710886d05010cfe8b4860f1a22100a12fc011062a0c8403080ff06160dec011825f09720cfc1d3852f0806196c43b880509610fbe2d086a9204e3cdc72281b9009a16d428e8c991b5a13aa19fc33f024215aa19fc4b9062a0c8432d830b076e0cfc201425f8402008a0e7c7810f5103fe01180ff008a04e601185ed039d03fe00880ff084202b41bd8315064204e425c83cd0d0104e607f80110272008c2f682c70ad6071609c80230bda1aa4722898b04be06e43128481091601bc23f81c4858f00441d3837b061600144718f3706ee44cc2014139847e008a07fc0230bda004411f84ef01fe08ac19040ff80220c2c1bd856b076e0b8418a80230272269c07f84b88273004418a865b06160dec2b5800512be0e9c8c888bb05c210ac21b80230a9a1d0427c84b903ca285c0c188db11aa2ea46148359128e14c41638139121e11ea09cc30b06f615ac1db840b0b3e04e41f742c7942e235461481e50e821d0c00288bb01521a8411088cd1afe1fa41638f5889f303fc01144f79da60dfa277c5ed02bd13ae2d08e450d52409c79b8e3303721e0c02687d921e50df63e9879312ae373434d8830801b00341be4327801a0c9a0bdc00d02f504fe006813e822b003408a40f7801a03da0b3c00d02cd0876006821c80d300344164001800201a21aec00106b9029600680a489d300042ea4129801a04a2271c0011d5504be006812e89c300343584007801a001a26dc00d1c950406006810089b300344d844d5801a22fa1f2c00d07c913460008596899700345f244c3801a38aa01dc001007512ee0068f9e8967003487042cd801a0b32258c00d1da912be0069008895300347f744a58002414a24ec00d1a9d124e0068e3c88e700347e3446b801a3792234c0011029119e00090ac88cb000448f445d8002328a22cc00123b5112600090fe888300343ab42b780020ada217c00d238910a60008b98883f00347844413800239ca202c00d085d0fee00685c887e3000487443ef801a14321f4c00121ed0f8e0008e7a87bf00044b043d58002443a1dfc00d20b50ef60008790875b00344fb4393801a3d8a1c8c00d1f090e360008b6887170034760437f801a220a1b8c00d11490da6006889c86b700343dd4359801a226a1abc00d12110d560008a00869b00342e04341801a1c7a19cc00d0b7d0cb60008b5086230034411430b80020f8a180c001161d0b4e0008ad2859f000455042cb80022c7a162c00116950b0e0008b5885770004596429f801a0e4214ac0010ed10a460008b42851b003438c428b801a1c5a140c00d1011088e0008aba840f000457e40a98e861be2008c00101522d0c13480a9040e042400888591056088c4bb800d0d3231c459242238136081e00080a9059508064c5904701fd057e29d814b02be136c031415f8256052c81984670742099417c806f09ce17e403141338ace15b42ec80bf00ad04ae2fa874d0699049e0a583a1026211fc31a84e50bad02a60118011015207ec09981270256086c0fd86990402003432d815f121214bc3b2415f85be26fa095c0a9004600440fd81330436000432d8699165a14bc0959092824f02a400881fb024e0d7c08482090266057c100418d8bb23cda0afc00d0cb61a645e4868101362abc553852f09a1049e054835f000202a400881fb0266444c1008001157604245a8842b0266196c3698bc9070e1a040938739212600045a88a010d32264c09587b9060e0a041da8875083d04ce00082b706be000400681091696082442c869920462ad404d8b2715c614bc76a40a98002138c05480230266057c2f680fe82bf063456a815f026602a4011820703c22cba103d093001a264c32d8222831b20e4103415f840e00440af41338046063411f8023031a00441038839169a1b4c5a98ad504122164054828b12be0004011858d0ae62d4c56a8a05041205544c5802703421dac551847109161ad4714876912a2256c13a8bcf065e1a7c5e88aeb0266132c16f8915178a0da2145c6d3140a2f244b7800517c2049c57f81df04ee2a8c0aa876b15d62f4416f84cb070e02445e2841e8343055469981a0831b00441038839169a2b5442c80a9165e063410080230bda2d341048bc9203611c412f427791960b4c819425f8002008c2d081551316009c0d085710a3e2da442b84b2831b0034369818d044714bc2584207800202a40118b5909c6088c0f0800100222d2c32d86d314022cb410390931332264c5d9875910a2324c8c8881b103a15dc3dc85310fda2ba2111c00100222d2c61d80010022138c5a586d30152081c28741d19316068439a81d0826700344c58223093a1cd44a884cf026508fe2f686231c89088e4c584491aa1081e000849500222d2c32d86d3004616844c581a10e6a11c43468bbd2125078603d9047131503fe2d08155204e1e0a054c0110152))) (q (ReplayFast.packedGroup 6 0x34c165852905c20b1437980c1065a198c0b584b712be248c09c86d7083e15641118471019613241674139865a0b146738d23059e12544bf83e8821702ac09c801101a61bcc01d80c11e6e042c0a7c14f0586054657f8aa31cd62c820a7c00f02820b8441c8355058a0aec16782cb07e20cb430980cb0cc60efc321836908e6126c1da83b3127e11d435041419072081a09cc011015604762ca86570c9a06e48778ca1018f0b44499403b802200ec063830b00c204740838140823b031c1bd8011007604e4185856b076e0b8409a80dd074e0e6c0a785d9125604720a7c62900c20c2c41d820f084d04e6063837b002200ec4eb830b0ad60014471806110f20e9c2019133023b0ddc09c80aa818f004401d80c70156041e09a8145023a06d4314841902a200c40d2810705f1047636e89d7029e06e408e414f8dba275c05e811d99421e8a05ec5f307a607ac05e40e9813240cc46540c78156031c08e8ad515fe3da4008803b00a62d4c0a78aa3165e0b0c0028931111a0edc50280dd1642288c06581ab125603c418481170c8613d42ec88d50cd219ac4058c2901d20c3a0a7c011027200ea063c1c7007602ac008813510720aec06382cb02720b3c03a83e311d104e68b78f370c5217cc13f89d71321031e06e801080a71b742d58749043206ba01dc0ab019e00ec190806106f604e400880530e66031c1cd84b901fe0e9c0298421015a0c2c33f814506ee053c471840302c70b7c339414f8a4e198c624896f01222fe4677828b05c60b9427a810388ae1f9201dc139019e004401d8ad501560b0c5a6867f00a62d4c0638663157a1b5c07f8b2f14461f6c4ca89991326266c62480911766214464182e305ca425460d8a23165e0b0c59081451546404c0658bf90bca045c3f286210fbd00ee0e380ab007620e4162403b819e04e40088053018e020c081867f028a20e416782bb08ce088c1f8832d01961b5c331803b0fb626544cc8c49070e0d5c5d983d51e2a0b9488484f50fc905168b781bb1e6e1894314827f0592004a029c66f0e92052c24f847f00a620dc3c1846f0ba617bc12c827e818f1bd406385f3194205b209cc0cf002204e45a68ad515fe3da40558b2100c20b0c00289950de60edc07f813314462d4c33187db06b2190c36b88d501962af45f38aa305b2076476f4139819e004409c837b073615ac055830b076e0b8419080ff02660e9c21080ad0a4e198c1fd86431352032c140818d06ed04e608e80cf0156004441c835505a60b141658467040e0b8409983f1065a198c25b837f124623544c989731d721f6c36b822313161cd4650828d051617cc1298f37082613c411741338de61d240608933036a18a416b827f0ca504760558103802203fe311916901fe17cc65040ff8c4645a449982d704fd033e0698010818f0b644178ca1037207ac14c40c18e92058a02bc5ab13863aba029c14b106e1cb43958343049e09ac27283d3019d009e0a585d709ce139417c83e6804717e4037401180220dec1858023004e030402980710ad6001447180710ad6109c20189bd01ce03ec1d385b900f20dda029c011061603041e080270212051434b842106f61d4c34c8315086e008c19080530972031c36885a120f63afc326865512ba176413a82d50f5632ac3b5801300ae06cc1bb40c780220c2c06083c1004e04240a2869706f61d4c34c83150046031c2b5864106a20e9c3df852f072211c42d08132818f004418580c10782109c0138109028a1a5c210837b0ea61a6418a8023000a238c201859b07f2039c07d83a709b614bc1bb811d0722190c2d289a308e202fc2b885d9050103060088027018210d419040c18022009c08481450d2e0dec18a8053013b0d7c25c40538ea61a6418581e5134e1b5427b83b70a5e15ac32083a6804f0044030837b0046009c055804508060b7c029856b186e09dc081869702720ddc0b283a680a70044201809d02060e9a013c0ff0da20044030837b062a0c2c21b80230642196c36a84b9015605544c580270ed61cd41bb840305be053c2b58201084207147ca838d00a61764807827500ae0f2406083a70c2614bc26d83690822103c49f884d06710306807828900ba17fc2d0858f00e60be423f83dd1a8e0e9202bc28100ae26a44d580c1018e23644b983070c8a2f42029c2d90b420ae432680530b69053e1bd82df13161cd40aa876b061600141db840911c626d41888ba70c1e0e9c722823f03c217644b6842081ff03fc05541479ee615f207fc01100c20dec01180ff028e053c1d381a10806011416f856b0a5e0c54185821f186e09dc210869706ee136c27b837f103a10440f381df12e60a3415184cd17a10686008814f074e008c2018045013b0044185837b000a238c899809d06ed053e01180450207040c0114147802201841bd831506160c8412f8421028e12e41e69162828f0044030825f0e6610840568315064203fc1bd8147074e184c297814f067e100a0a7c011074e14bc3098733084202b418a83210cb60dec21b82e1058e12bc08a85d91152053a0a3c01100c2097c3998421015a0c8407f837b004616340d0856b04ee100c16f8147201e17fc30182d902aa262c3808f950f3e01cc1fb847f1b5218ac1058cdd048d01ce14483d103e6191c039414780461634640847f00461634008837b0806) (q (ReplayFast.packedGroup 6 0x1a7c1f287250a6e14d43f185e104ae0a7c2de834080672a6c544860b1539009604d80178156005c008804703aa011c56a803b0066033c0078aeb16422cbc04683830022005c36e86ad01d2015c5a980250c1e45ba012c2c305be03c42ee8a05004a24c472f88e101e6125407684711a6a107c491866b11ea390419c40258bba0b7c483835701620092023c0cf006600ec008867f008e016c185837b06ee0e6c1d390450805016e07b8839103e0b4c15d82cb059e01d416f80ef019602bc4f98d9f0bb624c44538c49070e266c1ea84a506ba130c11a83ca808f023401d8033019e003c00b86ad002219fc0748057018a0dec1cd8403015a12e40238420804b17745f78101004a0f1c140404786160b7c1d386130bba10dc086842b22de044c45d88e3126226d402386690cd6016c1888333064e1dd407a405b8cd619a41d3861306160fdc40e8411081e016c28484cd0b6a0ce40ce8941115225cc4d6871b05020944817405b81ea07c42ce40478616177421b836906e224fc4d48c5108ea0ce414084cf07920f1c230805b06ea23444b5891110ce1b6c23e80470aba091414d41138bba0b7c6248bef120e04041ab828108ea0ce41e483c7032e0e3c1b640c5801e004436e86ad0cfe20e41aa82d305760b2c03a832d0c260b7c2d78f370bb2075c08986690cd602940058931123224bc22f84950a1603b449f84711fc902c63858338811b033c019803b011a02c4055408d811a054473a8839027102c6008801700a639d401d8033019e003c36e80b1024a0b0c56a8b2f16422af457f8b53076e17740028ed701e224c4062916f0c1e238424a80ed08e234d420f8923125a19a447a832f08ea0a12092ce75001e45bc2d78f370c1e1764092830b086e0dec2b5839b080602b421083b7000a102414085b7136a26044d1838b062219ac61488f5027d049673a800f10720d54169820705760b2c11183e300ea0cb40bd811303ae238c49889b50cd219ac5fe905d064e0492058c0110162005a0a8c2c302a22b5207bc0f710720704169413985860f8c07bc83905760b3c4be8074806700cc055408d86f604e42b540818b2a12ac04090668067004400b814f0dba12b43ea866d055e004a00bc0ab0066023401d801101ee033c185839b0bba01841d3861306f61bcc0be8377019633bc00b89230e92030447a898b036a0e4c09b818682fb1bcc1d3852f064201841bd8f3722de06ec074817d083206740c38421015a1ccc7ca86630f4601740bf418788321bcc3a488370dbe1aac246848309ad05f68b78f370b5e1bcc1d3852f00c2184c19080c10b6a10840568733030e14743318ca100ba12f40b7847102fa26d418883f702ff0e8c128840305be04520bec30b073617746248bef0dee15741818280802f0c2c47b8923179e14a41908437084202b4399866300920d6414583c707920b8c00b4033806602aa0b2c18b0589047622a8c788067023401d801100662d3456a80f7165e04740be8abd0dae14bc16186f301a62c842ee8b8b19ce1f6c2388aa3132603b48b788510b0904765a68b2f0a5e0b0c37980d301822c845a985dd0cc6047480989231dc60d6208ec2c301a62c842ee86f3165e45bc07485b50a3a2af407686d708e22e2a07bc08d0076031c00840338066071a04cc62f036a1634028865121ae3072019c08d070600ec00886f301a620e41aa82c50596031c15d861300661d24060898b0de205fc111876b0dae1f6c4ca8999132631245d98eb31e62442424a80f701da17642388f3707a900ce00880c70576184c06982cb0a520b141aa83f1065a026411186d70c161f6c48089991326126c24c8bb3060a214401981890621026604c898b01d20b648198ca10372113c1fb83de818f053c379811d018e05940268035028240cc221826e82cb04742ca80d30de6131436284a709d2004c168818e828345bc0dd90f521dd031e08e859501a6026416c815509d206e42f5818e811b02ac0a08061018e00ec2b5830b06f6001447183b705c20c84046801101a6053c1cd83a70bba24ac1bb81bd0319050605580c7007600440a082c315aa2bfc7b48005076e26541618b4d011a034c0a78b21165e177449587db15461b5c2d782fb157905060a081c6829f06d40854141818e00ec008814101a620e41628355036a1bcc08582bb0c26059417081a107660ed40da810b05760b1422082cb06aa3cdc0a782cf0e0a1d24065898b04461b5c31b87db0bb626544c98221070e241c428891b1e2a1b0c60784d2834306d408582bb0de60b141aa81a102cb17640b2874913161bc4111876b025a01d20d0c1b502160aec37982cb1e6e053c167866f0e923dbc0d5410b8c5e354a063c0c7021615aa0c6c4b91d12100a09cc39b061639ac1bb410b802200ec1bd830b076e0b8419080610de6034c1cd85dd01821084056873304c6198c4b640c78216176401d80110de6034c063813905a603040b2c20705c20b0c15d861305960b140a7832d0b5e198c0eb4139890e031c00880d30de6042c2ec803b10722d3457f8f69165e2c8400283b7125602ac4ca8aa30fb645bc36b85b51fe62af2063c01101a6042c2ec803b02722d3456a8aff164214a405582c3076e034c59086f301822d4c3318643096e032c4d18aa3050245bc39a80c721dd04e6008810b0bb200ec41c82d3040e) (ReplayFast.packedGroup 6 0x2bbc088d05d02cd042e04d803c820b016c01e40fd95ea2b846d78b1681ef001416c8365037635e40888c6c805300f44bb803d021200a45a38b3d15ee216434c80f7156a2b8c173807d164e14bc254407d8b1a01f207bc03d15ee1a6457187db05ce26541ab852f164e10e402340298162408c01487da812300141bc8cc503b60f844868293097e024420e829d1d7e128466e80fc812300141bc8cc503b60f84486828f089e159c26386470f3a20ca03ec00506f2331401c87d30c5a03ec6678fc107c20b5c7b8863f085a041466e8a12805300140589023007a042442c82090d3226544cc899317922fbc4b78bb30eb221441bc803901ee01f4113901b08e2042c420852f09960d6417382ef151a2b945538091212a1a7c6e285d90e4e167c014810d87760a02085c00500720de43e9862d0b1a03e46798cc50ada0acc14e407da046042442c807c81f318b42c689871a6633ca03ec00507ee00e4026837912de2f2421581090d321684486843b0c7a415c7b8863f00fa0b9c1ab852f155e2c941098d41203501f634c8819151a2b945538add212a1a7c393807c81ef001401c837915ae2aa45478c4504261dac35d849501ee0fdc14e89d10b1a092a07bc699130e20cc578860f10c102c61af803c812316847b59114807b02ac00280910586081c16280b1096a088c36b807519ca00f2048c005012220e457f8a05169a02c425a8abd01ee2c842948aeb05ce03e4597812d0c161dac3728b5281f32af457582e7164214a4060860b16a503de06980b08123001441c8aff169a02c425a8abd0dae2bac173844b01fe288c3ed8995012204cc5a940f381f22792060c6f3029e0302078c00515ee1b5c25a8aa8816302ac00280b101e20b1410382c305220aec369807501e6008416740f399ca44ca078c005016220e45a68a05165e2bfc5a2865b0da62bac0758021154503ae17380ef0fb626544cc899306ae2ecc3ac88510a6614c45d38c35054e101c10a80eb07da1ad4727876f045103161dc8280816b00142d0827a816302c405580c5058a081c14882cb00ea196c1739093132a03c403a82c50586264c3ac803d044600141b28623004245a44c580b504fd03160588839169a2c8457f8b4515d6196c1739093132a0314078c52906ad031641c8aff15d60b9c5a28b4d0da602c459080ab13261d640788ba3157a2d1432d8aff15d60b9c4ca8357029e0314862815481e32d145a6865b1642265417383570da60fdc062c005168a196c4ca8bc922ee2fbc3118a050ae603148b485d904fe0a0413a91a3077605cc55e40e9800a188c0dd83670b32114c32840c5800a188c1048595029e01ec32a80c5088e114a067c5290bba23dc26580cb81861d12062c7351f5e0822058c0b1018a0b1410382c30522088c03a8e870079031605890230ae620e411f8b4d15fe2d148498aeb05ce2d345a2865b157a28144ca8999132612741ab8bb30eb214dc3778c4517460aac28984070b3e16742f08009922e0022058c0050b1a14e4662809d01560d9416c8047145e14f40a78328813b00140fc81ef201e0ff2023c00505b20d942c68539234a224446785ff0c7a0c6c0da8c810f523a7429e403b881a2d32012c2ff0009005e1ac89a2802b09841d140118ba6125c00940058396005c0088185002a0c2c01283c1002e0424056842103f61d4c34c80110642198c00283a70a5e0d644d180d3000d001600b87d3002a0c2c01283c1084e0424056842103f61d4c34c83510ad6100c01d800507f21774471833d12d20e6a00ac015002e1e140238010811b1e143e8830d18dd011e2b08e00802b005400b802503f6042434c8011008e0c0415d832d03820b14297866302d60d6447188d501a60b2c305822320f63afc04682cf19c610c4224408d81a61bcc2d7804b191a193436281b709d1011e00a8025002e07ec0848699019e003c0238165107e1a2c2348b0116062b64548866319de0b7c6288370808f005c34c810903f6009400a80cf008e004404683510f7a0272023c00f107e0adc3458ad9008e2aaa04ecdc90b5e0bec08f8631036e1952046c5af019e005400b802503f6042434c808d05f618c4678408d801e20fc15b868b15da2aac170860a802b005c3e9862d18ca005c0fd8025002a0c04320820707560704084832d0c5a1a6400882c50cc602341658529096e190c46a80cb060e0b3c3799169191a076400081b700ad005600b8641004a07ec34c8015013902be0a18ee702150276046883f16022bb47358a90802b005c32080250c5a33c400a90070025023610d801680af32846fe806e804b005c0fd802500ae0e9c20184350d3214bc08484210ea60c840b588e300ba0ddc0b1809c80bb016c1904057804a005c0fd8057057601d402e84350589017634c852f03820424196816b11c60d7c02d822302c60b3a02bc017086a009400b81fb02121a64067800f00ae01740468b2716322b8c54d8ab50bba0b7c06580ef19ce352c11882350d290236007808d0cc602bc05882df0c1600cc1b88aad019631442ee8d2c81632b6c5468fa9154d02be56e8047155d023658d8a9d1f522ada02ec05b087206ec2d78f372102017421d844e80b706ec2d78f3722de420402e86311d7e0a74397405786be005a023c2df0c1500ee1858281134630a44d589730ad6100c21b83210cc6)))) (q (q (ReplayFast.packedGroup 6 0x8407e814d004203f41cc8005020a0fac010833b03fa1e5407e80330d321bd418980f717262d9439a8f0708e20ea408585dd050226a44938f2c821703f48718020820b03f40108399009600ca07ec02101fa025472640fd86be00ca07dc22306c60b3a019c033015503de180834900e900ce0108033012a03ce167834f00e903c63c1864881d7189429f40338042025401940c5800a415c8d28cb9145e0afc6c4401d8bda14ec00285a1131602d431e801d09e5021e32d899513322f245d98be105ee1aea028cabd06c62a8a023c00505b214e42c68cc5013a011c29e8a2f219e0ca400e81b500a213ca019c83905e100be3798ddc805300141b281ec804300840178087057600a410381090d3214bc21a8301030a01e422e82cf006601d2043c02120fe00a2010c005005e021c15d82c30156081c0148021018a035c11182cf010208ec03a4021800a00bc04380ab005200f423382bb0586081c03a83e300420b9c1678139097608ac22e4087815600a4020c087008103161028004816f178c08640b18f160012057c00508de07bc05b402f80521b9c01780af02121e140c2836f21121eac75f909b051e10940ca8c7f0ca502be01780aa814300143369182805f00a421a8005005200f43738021008220e45028aff165e288c5518b2115d60b9c0178b450cda081402991831b9201345a9806f033e056c05080810bba02c44918927015e26a414040b18bba03bc17388f70aae030c23889e7092a15ec2358931127219a433580a511d6178430887e3174d02be1dc80ef05ce1d6442888f5174e0a9c3938385109a4162040c0050dce19b48c18dc900de17cc04040a1800a1cd440183531aca3ac423881f7083e028433485a6805f001417380af16a61fec32e8abd09760d940aa82d907ee00bc4eb40af807a2c843be822b0fae42242ee87db0c6e1cd45c58995132603240618bef099603144124081800a1b9c33691831b9201bc0dc823d03d6275c009807d85a213b2022c6e713ae42f43d5838d05a20b5c03780130a061c72021c00502aa08e465c40418dce053c040804321dd00f600280450082262a01bc7db132a264c1ab875910a20ac2014c029006e02c403e803d040e0b3c16282230dae0424196866306aa206405780ea806f00a416280b104461b5c03e8301007a04241968663040e1a6403a84290966239c294852f17660b2c01b82ba816300a403e8301058a00f4084832d0cc6081c058807509c60b9c1678699015e136c15d40eb857603ac03a40b1800a1b8c01e804b800a0dac38085af12fe012c83d84c708c6474475f895d21c901f601482c5007a081c03a82e706be088c03e8109065a1a6406980b080fb088c36b807505ce03c41678109065a198c1aa8699103203ac15d807d016103c60028109065a1a6407b8039044602c619882ca806703bc2704029816200cc0678005007a00cc07880af005202c436881091b423afc12182b70d321a2c41f866315da2b645818a9105ce20c41fb84da81e30014014803301621b8c067c2b70dae20fc55540b1807a042401980f101f600a434c881901a61f6c4ca899318921d64079810f019e20fc5858663016103ee0788033015e00f207cd087000903c60028033005200f408486f30dc6034c078818b007a1a6400787db019e26544c987591fa603e40b540f18b5e1a643168799191a150c0ba84e880670014014803d02121a6421584b501f61b44078809501a6026c007803301fa2ad421c8ae316322c9c17385dd01de041444688e312620a9c19a806513be161c11988a30232046c06481ac820b001434c80d30136003c62483570aae19642388dc923061a8c82b806f0876210a07ec00f0da21b5c55b8aa7155a2abc33182e70bba107c0778471056a11aa07dc029007a03ec0028ae301fa2a6c25a86990de6034c58c809b001e177459387db01de2e2c4c9847110a2343c07640fd800a0d9c0dd84390c4e11448548ebf213610ec69287af0f421a8a07dc005007a025401484b502121a64069809b001e1f6c4ca8999132631245f78bb30eb2214407980cf006603ec331816b131a0b9c17682ef18361c9c56d8aa70bba34b484a80c90b22199c1a980c480672a34173803281f72b9455b8b2905ce19ca067c995189203cc007811315e102560108004805300a404a80a384d21b4c15b409580520adc01e81090052082404a80a3019d02be31680ae819f00f434c87db132a264c5e48c4917de204c6de883f160e2a445808469018a033a051cd2b012a00f4084802910b21a64051800f01f9028e3168cf10c5a042434c9169191a000463f81b3014502563ed803d043600a404a89951792204c01e810910b2206407d8dbc812b1f6c4c9875913322ecc4ca803d021200a404a88590d3200dc891852f01fb0d5c6de80f985ce26fa01bc005006e037c29c859302ae09cc07c9017219102563ed803d0212082442c8029132a2f245f78813012903ee41f80b181622b6204ac0951032168483d8ebf1c8a304432a85d903260a0407d883f08ca2bb4058cb0301d62a4204ac005006e0252014c03d12ee00a401e810910b21a640588af7163214a457182e706ae34aa058c7db007a042401480b110b21a644ca89931792312407e8813020a042c0078359131a044c1738a8d15b62a9c6e280ce8227264c4288ad715f2) (q (ReplayFast.packedGroup 6 0xb401f802100060424726883f0d32190400787db132a264c5e4885110260604010802d0107055c09f81cb083603940f58a5f02c90026016803f0042000c0848e4d107e00241c0868b15562c1c1a8825b179607640c34009807e000c0848859041200840ab813f083607ac52f816501c2008420d81eb04a2072c01681091c9a1a643ed80090ed620cc84d863304ce02e2004c999176626544b7828d22b9000e0548003001200fc01680830bba14a441c8abd168a2814551805116a61a0c0068bcb132a070c0f18c490e8a029c47b40a9801200b401f804d10722af45a280510d0626544cc8bc9176638a43778471092a168425f40958aca432c0f54015838a076c04c813f097e15b425184a7010a11fc00c8014800700fc0048209012a2164016804d010620e455e8b45169a2a8c0288b530d062f2c4ca89991326266c0f181dd17922ecc4288c830d1a425423884770152288c5978c1b00063af43108287022d02a62ca84bf092a1bba041c0831641025629d800910b2082401f802d1c9a1f6c4ca899917922ecc1c4868d08e217b42d08566811314ec0ab813f06e604141038a5f01290026044800901fa20e4016803f16422af45a28a05169a2a8c0288b2f0bba2e2c31b86830cb611e423b80c9018626544cc89930dd62f2445e8bb310a21a3c0c18065181e02a42cf40fd8156008407e846f027e02740758026801302ac2b98089007e00b4010803310722c8455e8b45140a2d3455180510a52196c3ed899513322f246248fab06ae2ecc6e2917711ee0324053882500120dd2044c0890155046e0ab853b0256052c0c581bd14be0652011c53902ae04ac0a5818b026206f40d1826500450226010803f005a393441c8abd140a2d3457584ef02422cbc3ed81590ed60fbc8c2900e810f04fc0f08419086500fe0448087023600b4010815b029a1a640ab83510f7a1f4c3ed803f132a264c5e48851102620fc0c0c2b70d162c0456c81111605056e0848086823700840168157027e044c0e580e502b5021e0558089005a008409f81130302021c0d5883902ea288c5a28a05169a2a8c5978b5305b2069c57582f101de424c4c9899b02ce1d644288c8300b21c0408d820b1b95021e089802d0356082441c8b45169a0b6417887db132a021c5e484950b2a07420d5c113004204fc04e812382ea0b641ce81b91932073a04ec41704d607aa044c02d013a02240918699107e0adc58189e115220424297904f0d162b643ed80ef132a26644c9803702022ecc42882eb0352389439383ec824702ac044c02102ae04fc08981f103ca05fc0d5820100ee022434c81cb0836006c0f5808b0399022603b8859004207c40d580bf03ca076409f809d011200b441c8175168a2a8c59781a70d1e2bac17889591906273a03bc02102ae04fc08981f1035608040bf809d1c320dcc34c81cb0036064403b409d8042190401081570156044c0f2817f0139022610481090112048c0554089841207ec04480aa83f70df401041ab836a07d204ec58d0139048e1048021035607c40f281f506e607ea044c539004206ac0ab813f022607c404481f504021214091847f03ed018e0318020836f17d42fc8197024a01ba082c1570a761f2204ac67d0a2100b6010802d020a042404a80db86a21ef42d782191b9232840c580db036e07a432b816f0309001615680048443154c00240e381c6001206cc0d90009087e391800484330b6c00242158bfa0012107c4530009081e1d78004840b092400242018a3600120ffc849000907f651d800483f70c5c00241f989ba00120fbc891000907d6141800483e724140024039807200120f8c549000907be121800483db1bfc00241eb90e200120f4c2f5000901de03b80048127024c00240d581aa00120f3c4b50009035e06b800483cb0a8400241e187b6001203fc07f0009017e02f8004812f025c00241df83ea00120eac3f50009072e61c8004810b021400241c79db200120e2ccc50009070660c8004837b39c40024089811200120dacbbf000906ce6198004835f105400241ada30600120d5d193000906965ce800483434014002419d8a4600120cccf5f0009065e1cb8004832b13f40024193a0ae00120c6d08b0009062e79180048313321400241879e6600120c2cddb000905fe728800482fb3874002417b9bb200120bbc32b000905d665c800481c3038400240db81b600120b9cb77000905ae18e8004804b00940f44165864600120b1c3250009056e18f800482af0bcc002415187ae00120a1c3d9000904fe1e7800482730f84002412786320012092c1ff0009047e0fb8004823307f4002411386ca0012087c36b000903de1b38004805b008408281090d32206404a80710c82037c511810f05960d54148832d01ee01d416282bb0da600b2087c1051032008432080df144601c40848699012a043c1cc9023107e1a2c15b89e1160e2c0c56c8b01005b424c0b3802d1325043e025810481bf00141a887bf05e6037c7af9063202e2e7485388270f510436369817680ab0dcc00280fd08de015207cc00506d607f43ca80f8821700147918c7a802309fc0084105812a02aa008c00505e6052c07e801080c700141799193029603f413f801188de018c00884df08d903f6002814b04da066433e8f230e9a0fca019c0050a820f3c17981268043) (ReplayFast.packedGroup 6 0x2bac5908b2f0bba03bc028811f03d2068400c8bf71456248a028c0030da200cc00880a10cda37240378021031600ac0ab8149044a0e8480f847e807f00cc02a8010807700cc0158011004200a401d403780660374008403380220084038802b000620e43c6402b8022008403880ab004202e4008c00300220b1436b8033044500460018033019e00ac001810900420044368802d02ae04fc0e5841b03d6034c072816503d206940e68dbf05a21eaa019c02b0022008401680330232055c01b816501ca04c41a88ebf03dd00ae0088003004200ac16286d7044605ec055402b805602aa01dc0030da200b4010866f00be1d246e4802f031601bc1c080d4806f000c368802102a2050c02b402b8022000c010817b10722ebc5a640238062008c65080b1003605b42378153014d008e0dc80bc803719c4017401980061b440108157017e049c2af84710c29004600180110146000c811835f002220e401d80028023000c14886d30589000e010801100e200ac0088021021200fc016802b00060b2c00880f30fb6264c4288075065a1a6429482c506aa0442001c02b0042004401f80030042006401180330036062c248802b058a004403a8223042600b4026832d0cc60b3c34c852f01de1f7424a86f3098100ae00c802d004200440a680510d32000c0ab87db132a312401581ff017e23dc2b4402b80220084001818b06a21ef46e4401b8042000c008802d070200dc34c815703fe0654070811f0036087c1ff80b280371a640ab839f074209c4059808b0035008e084801080330084008841b03d6072c09f8003005a055c084801901ca05940e6808f05a2063c650910c803300440848021083607ac0e586990006008c0b481911942006400d80d104e202140d24023827e055c22790f505ae37b40e6816501c23522008c02d004603cc3ed899310a2000c00880ab005a01d416782c300ee0152008c0ab005a008c16780f30fb6264c4288999176601d41618003004205ec1f480110056031c15d405181a6000a011c003005a008441c80ab154605ec026805101a62c843ed8995132631244288023169a2bac02a85dd0a52155c238804113ce0b045974055820e0082011c839005a000c01080ab02f6014406987db132a31245908abd154601542ee85290aae2bac23882130de6031c765802316a5015641c802d00060084055817b00a2034c3ed8abd154600345a98aeb042603fc011c99310a21d645908a05165e288c011402982ae00a433685ab0dba1d243be81d31d96033439586c91bf62dac27f403780da04940c3403382321bd410a854b194203840cb402380b2059a008c03300a9002629d8373020a07e40ef81b70add000e0088003004200fc0168003059e002416580210022042407987db1326214403a832d0d3214a41aa806502ce01c41624011804602aa006c01102a20032011c003006e008c161802d0522018c07e822301f61a0c4c9885100ea000c01682cf00ef00ac02082ba80c7000c22e832d005a0024165829101fa01d407982230fb626544cd8bc9075a320c68e813d026a312401682cf05960d5415d846702021d1411781610192273a01bc0230cea008404e813f00060b0c01682cf05221df400680150152088c07d8075044a1a0c4c9885100560aec0e089fa8047000c162802305860fc4148802d01e6424c4ca899917922ecc15483e90416044c16c853d03b215445f040238042000c148865b027e0b0c01682cf001a01d407990931332264c5d9875910a200ac15d8211002a088c1098c451922207424a833701ce365200ac09d027e044c091400d82ae052c1528010801300840048071015600f4004c00300120cb401682cf00420b14011800d06020d8400a8075006e00fe32082ba806f000c148802d059e0d5429780ef212600dc4cc899305d206a41758bb310a21c9c086401580060c0441e82c2801b008c00182c5001211741968291005a0b3c1aa8021027e005420d809b00ea03cc0fb82bb044614bc0778213001a04b434187dd05d20bac3b8899307da21443934015804204fc0118003058a0024148802d059e055c161803f009a01d41f4895f12ca2f24453802b057640ac26881c503b6005416b84710902116480d81d90e6a059414b8261010900fe010813f02ae044c0da817f004f03640ed40238d3202ac00180090d320b0c1f88021058a0a440168355047e0aec007822301f61a0c0ac8074801f04fc29d85ed014e07c40fb8153057a11fa004c02d00060b3c010815702120b0c0078023001201d407982bb17e600aa011c1090156000c162800f02120b0c0108291005a0b3c03b80fb00ea048415d824d0055003e0848021004600fc031853b02be04fc04480270bf2171c4c74003801e000c0388020801f000c016883901562d145028aa3001e2d4c08b803d1642177429480fd157a01445e5868303c607744ca8c49019623da08bc00f0156000c016802102ae03f402680450063106401840fd804202e609f81570dd2044c16c8ceb073a1e1c3d5400f804202ac09f8839000600b40ab86750efa1a147b98051002202a4101800f16421f6c4ca8c4911ee02fc0b2400f9ee6003c0fa80e1193102a62c1857e814f055c09880eb0ba100fe01080630235003e7b982050ac611fc0fa80e1028d002633a87d50a7207b40fe40038012))) (q (q (ReplayFast.packedGroup 6 0x34c08484210dee0174471867306ed003600183210012042421086630d32002c1d3852f0806003402d835f06ee12e407782130696020c00184030ad606c461a88eb06b5003600180090d32002c1d3852f062a0c8408484210cc602b41bc8039001a12e402686d50b4224340e280910c7a076c238848103260a241498391038e06740b58095036100361af80088017026c004c0ab0022000c004806100360e9c309800f06421084331800b03ce12e400a839b0bba14a400681570cfe100c10980130eba1d7c0c6837713e624c449a8c49120e04041d68bb30aae11d408e87e48027004400180610012003c00584030de6006c1d3861303ce00541cd85dd0de224cc7ca82d10026148428f916f01da0ddc23889f3172e3cb200dc0090016031c006400f801a002c33787490dca1e0c0178086801b02ac00180150ad60024030800d074e184c00781b104c5003e001800b0012005400687490cde01841d38613073614a42b586f31b92006c02f84030362064c03781c7081203540c6833b1fd20dda006c003002200640048015073614a42b580610642003421080ad0e66198c0d883e5043a0da44d1861912e202dc106400d8182002a004c0ab0012003c005813f02ae1bcc0a280228013002c007800d0011003e05580030ad600341d3800b00c20c840f384b9001e10843998663002a0e6c2938403043a102410984930c1e0d2c8b78376802b034c005400f8266002a006c0ab01fe002e0558003062a0184190800b001a003c25c86d5002a0e6c00e83a70c26007c210873300420ddc2018d6b180627ca010c003097204fc07b81bb089a100c1fb80211ad5007e0018011074e184c1cd85dd062a14a425c86d50cb6100c00f837713e603bc13c893105d20bac5e48c49120e3eac6e29177059a156200fc09d027e055c07b8f3722de0e7400085210a32088468a806b01250076001800b002a003400780610006004400c839b0a520c8418a84b90daa04fc1c1865b029e05042ca804d003a10840568733080635ac26c895f05d22f244b78dc51c4e0a342388477097e007c25388c50276004a00ec595029e04fc04e821100f6004c32a8001094e06e40378501097d0056001801106420c54005800d001e12e436a83830cb6018401c8377002a0e9c297840306e6084c00e8421015a1ccc6b584d912be259c1748bc912de23ac6e2828d0d3e0bf420882a2803b055c1f78e19201e180c04382d701e10056001801100720c8418a84b90daa04fc0ab865b0242163404c8539084202b43998403038a35ac4af8bc912de434c713828d03b211c4128816b0ace403c2ff8a0700e611fc21f8e12801f000c09f815700c200540ba88cb03ee1ccc0dc837707ee11fc201800f073600741d38613013e0c4200ec62b0226262c1ee91690f3e0622007c113027e06d4013400d8006004400c800b06420c5432d80610ad600341cd85dd0a52003c25c86d5003a0e9c30981b107ca08741fd89510eee1de449f8dc522ee16a41c9402190d60c4200ec003001e12e4005800d073614a42b58321062a196c03084030812084c0128492801f000c005800d07360c84030801d074e184c007401d80060e6c030800f0c1e05544c591690a0a0312007c0030a520c5432d834704390036001800b00c200341d386130a5e00e419083150cb604ba006c00300720ddc2b58321062a196c03084030362102400684b90daa21bc4738bb31ad63114210876b0391003608980468017000c008801906420c5432d8061001e0e6c00e800d084202b43998403004212e436a8d6b12be2ecc5e4896f075a26e48698e2705160a340ee847704a2002c0f5892107ee3ff41884021801a04fc0ab811305b205d446581f719d606e4057847f01d61c044c58cb501c6173c2f781ae803b000c007839b06420c5432d80610ad6100c0d88409003a12e436a821300420e9c29384d909261ccc19d834b041e06fa010c0030642084c18a86d50812008421087331b52009619d834b006a0dda010c003062a1b54204865b01d20ddc43788e7176631143b5807b230a09fa00ec00300c215ac20184090362003c1cd8321062a196c116801d084202b43998021074e0fec2938971136e0f9408a847305162544129825704aa186c42288ad121600946c986928043188c0aa91690bde031200ec113041e08f43c18154801f000c18a8061064200e411f8377074e0074006800f084202b439984b90daa100c1098d6b12be259c4b788eb085e0bf412883f703d50076001823f074e00e41bb85ed00c20c842b5840303620084210885f1a2226dc4728673003a12e2010c23f06e617b429d817d01690066001843680230c2c001c011004201c4055803300061b440088019014219b40108dc900de00a40dc813f0056194c0bc816f03d20612015c01900061b4400880a10cda00840bd8dc900de04fc016804d00561ae40cf80d5037243d4020815704fa16d480f8e0f087a3dd2019c01900061b4400880a10cda00840bd8dc900de04fc016804d033e03547588933023e10f40a4810a8057004402a80198042004409f80190006010c1de40198022008401586b9003100ae01d8033002219b46e48021031600dc015802d0009006600186d100660044050866d1b9201bc010818b006e00b4015804d02ae00fc02081b9033e43d406a88391546) (ReplayFast.packedGroup 5 0x6c43f5813f0739003e0088003000a1b9c006800b074e184c201800907361774294877d02aa1eac25c82d1001e0ddc4f9823b126215ac48380a9069a089409b901f08fe05ca007c0050efa42243a786e702aa075463b818c801b1a640558003001a0ddc004839b00160e9c29384030d32018400286e704561a5c00784b9009a07541a58045006215ac0d884090975003e002822b008605544c5813913ae31fc11e400d81ee45bc79b8dd301d5002e02080048013001406e8003080600340848697000a1a6400483770016109c0a680710ad606c41fc84db046e0e9a006c0ab001700f40024009801201e40024009807202aa002c0030642002434c8109084202b4005800d074e003c009801b06ee005400e856b06a200143de8dc903150076008801900060e6c2ee852f084e198c1d88007009226a44d589a3135e03240618927116a0da44b984d500ce303c17687710cce013c12984cf06810056001801b06ee004c007800d0012002c19081090842198c05686990dea0464201814d002a0b740d883510f7a05dc0d68b930eba06840cb86cd02e206cc41486528037000c00780090d3200341d3852f0016109c19081090842100c00d84b900d2036c2b5401b80060044009839b001e00340058321001204242108663015a03e437a8119021e0b740f9816307f60ea44d480068027034c007c011000600640048699001a0e9c297800b084e0c8408484210cc602b418a800f07361774009804b06ee100c0a680ef002a0bac174801b1352249c47288b5080a155c4f98065181e122423b819a8037000c00c8011073617742978427000e0f0c1e2843106da20947968923179e1d644288bd10d660cda00ac00300220e6c1d3842707f6136c4d48431000d004e008800300321a641cd85dd0a5e109c19084210cc602b425c86d508060d14109801313522554472885d06d238847128be90d760bac174847701ea0fb420083368027000c008839b084e0c8400383c3078a10c41ca82eb05d220948148e26801f000c0048699001a0e9c297800b084e0c8408484210cc6003c1bb8403029a03bc270856b00120d443df815700161684009825b201e062c12e8ebf18221954211916b1f25004e00585a1038a3e1a007c0030022002434c800d074e14bc0058427064204242108663015a037c1f281290ad6268c04b83b1050217640cc400d80060044004800b084e0c8408484210cc602b434c86410ad60ec4006839b000e14a41f289a2801b086c004400b80060024084800d01a6002c0d8807f027e072c20d81eb01ca07a40d28dbf00fa09c2005c003064200340f384b90012100c00583a70d32)) (q (ReplayFast.packedGroup 3 0xe008800300c2002c1d3800d0c2600241cd85dd000e10842018527000219fc00280d706ee27cc4988c49120e029408083ad1a6a11d40818338801b00040408004800f0004002802900a50006008800300120e6c002800d0a520004213800f021201c405686970ad606c41d88017000d003e055800180060014000843500c1000600180190022003400583a70c26100c004839b0bba14a418a8005001e108434b800106ee04bc4f980ef017604fc49882790086312448383ad009a23dc10b834d008a057444b824080030044001800f0d2e0014373800d00160e9c30980090736177407b8f370b5e00046e981d718fe) (ReplayFast.packedGroup 0 0x280010cda1b7404680ab000a000436e866d00061f4461e82af091d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458782 : (runProg 6 (evenMask 217) (s2458782,get4 s2458782 0) p2458782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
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
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h44 h56 h58 h59 h64 h91 h100 h112 h120 h122 h125
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u104 := (R u120 (R u112 (R u100 Z2054 100) 112) 120)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458782 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 Z3160 64),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z892,Z3935,Z892,Z892⟩,Z1540,(R u112 Z2367 112)⟩,⟨⟨(R u71 Z302 71),Z3390,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1077 6),Z4011,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u100 Z1721 100),Z2545⟩,⟨⟨Z507,Z3613,Z507,Z507⟩,⟨Z1272,Z4091,Z1272,Z1272⟩,(R u70 Z1949 70),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨(R u7 Z694 7),Z3825,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1426 u91 91),Z2217,(R u120 Z2835 120)⟩⟩,⟨⟨⟨Z35,Z3231,Z35,Z35⟩,⟨Z931,Z3951,Z931,Z931⟩,Z1575,(R Z2406 u48 48)⟩,⟨⟨Z368,Z3470,Z368,Z368⟩,⟨(R u7 Z1122 7),Z4030,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u100 Z1773 100),Z2586⟩,⟨⟨Z559,Z3670,Z559,Z559⟩,⟨(R Z1319 u122 122),Z4122,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u71 Z2004 71),Z2726⟩,⟨⟨(R u71 Z730 71),Z3868,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1477 u125 125),(R u112 (R u100 Z2260 100) 112),(R u120 Z2892 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u64 (R (R Z3288 u48 48) u56 56) 64),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z988,Z3973,Z988,Z988⟩,Z1621,Z2427⟩,⟨⟨Z424,Z3517,Z424,Z424⟩,⟨Z1158,Z4049,Z1158,Z1158⟩,(R (R u100 Z1848 100) u104 104),Z2632⟩,⟨⟨(R Z601 u5 5),Z3738,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1378,Z4150,Z1378,Z1378⟩,(R u121 Z2102 121),Z2770⟩,⟨⟨(R u1 Z798 1),Z3897,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1494,Z2299,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3341,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1035,Z3989,Z1035,Z1035⟩,Z1661,(R u57 Z2497 57)⟩,⟨⟨Z466,Z3572,Z466,Z466⟩,⟨(R u57 Z1223 57),(R Z4070 u91 91),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1889,(R u100 Z2676 100)⟩,⟨⟨(R u6 Z648 6),Z3787,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1394,Z2147,(R u120 Z2793 120)⟩,⟨⟨Z856,Z3913,Z856,Z856⟩,Z1518,Z2337,(R (R Z3099 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3183 u58 58),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z897,Z3939,Z897,Z897⟩,Z1547,Z2372⟩,⟨⟨(R u71 Z310 71),Z3427,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1093 70),Z4015,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1727,Z2557⟩,⟨⟨(R Z525 u91 91),Z3627,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R Z1292 u58 58),Z4096,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1958,Z2704⟩,⟨⟨(R u7 Z703 7),Z3837,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1439,Z2221,(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3256,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z949 u91 91),Z3957,(R Z949 u91 91),(R Z949 u91 91)⟩,(R Z1586 u91 91),(R u112 Z2412 112)⟩,⟨⟨(R u1 Z377 1),Z3486,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1129 7),Z4034,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1778 100),(R Z2592 u122 122)⟩,⟨⟨Z570,Z3712,Z570,Z570⟩,⟨Z1330,Z4127,Z1330,Z1330⟩,(R u57 Z2070 57),Z2742⟩,⟨⟨Z745,Z3876,Z745,Z745⟩,Z1481,(R u100 Z2264 100),(R (R u120 (R Z2909 u104 104) 120) u128 128)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3320,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1000,Z3977,Z1000,Z1000⟩,Z1634,(R u112 Z2468 112)⟩,⟨⟨Z434,Z3524,Z434,Z434⟩,⟨Z1191,Z4054,Z1191,Z1191⟩,Z1852,Z2643⟩,⟨⟨Z612,Z3749,Z612,Z612⟩,⟨Z1382,Z4155,Z1382,Z1382⟩,(R u121 Z2109 121),(R u120 Z2780 120)⟩,⟨⟨Z814,Z3901,Z814,Z814⟩,Z1500,Z2306,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3359,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1043,Z3995,Z1043,Z1043⟩,(R u65 Z1679 65),(R u57 Z2505 57)⟩,⟨⟨Z478,Z3578,Z478,Z478⟩,⟨(R u57 Z1231 57),(R Z4075 u91 91),(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1900 u69 69),(R u120 Z2680 120)⟩,⟨⟨(R u70 Z661 70),Z3795,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1414,Z2165,Z2804⟩,⟨⟨Z866,Z3919,Z866,Z866⟩,Z1523,(R Z2351 u48 48),(R (R Z3104 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z905,Z3943,Z905,Z905⟩,Z1553,Z2393⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3439,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1100 70),Z4019,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1736,(R Z2565 u58 58)⟩,⟨⟨Z533,Z3641,Z533,Z533⟩,⟨Z1296,Z4101,Z1296,Z1296⟩,(R u7 Z1976 7),Z2713⟩,⟨⟨(R u71 Z714 71),Z3854,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1453,Z2252,Z2845⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3260 u125 125) u128 128),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z955,Z3961,Z955,Z955⟩,(R u64 Z1591 64),(R u112 Z2416 112)⟩,⟨⟨(R u65 Z396 65),Z3493,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1144 71),Z4039,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1789,Z2610⟩,⟨⟨Z577,Z3718,Z577,Z577⟩,⟨(R Z1344 u59 59),Z4133,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u57 Z2078 57),(R Z2751 u125 125)⟩,⟨⟨Z771,Z3880,Z771,Z771⟩,Z1485,(R u112 Z2268 112),(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3324,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1004,Z3981,Z1004,Z1004⟩,(R Z1638 u128 128),(R (R u112 Z2484 112) u128 128)⟩,⟨⟨Z450,Z3550,Z450,Z450⟩,⟨(R u120 Z1198 120),Z4060,(R u120 Z1198 120),(R u120 Z1198 120)⟩,(R Z1874 u5 5),Z2647⟩,⟨⟨Z622,Z3775,Z622,Z622⟩,⟨Z1386,Z4160,Z1386,Z1386⟩,Z2124,Z2784⟩,⟨⟨(R u65 Z828 65),Z3905,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1509,(R Z2325 u125 125),(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3376,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1053 u69 69),Z4001,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1693,(R u121 Z2522 121)⟩,⟨⟨Z486,Z3593,Z486,Z486⟩,⟨Z1237,Z4080,Z1237,Z1237⟩,(R u6 Z1914 6),(R u120 Z2684 120)⟩,⟨⟨(R u70 Z670 70),Z3805,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1418,(R Z2169 u122 122),Z2819⟩,⟨⟨Z875,Z3925,Z875,Z875⟩,Z1531,(R u112 Z2358 112),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3211,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z919,Z3947,Z919,Z919⟩,Z1563,Z2398⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3446,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1110,Z4025,Z1110,Z1110⟩,Z1760,Z2577⟩,⟨⟨(R Z551 u44 44),Z3651,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1309,Z4117,Z1309,Z1309⟩,(R u71 Z1999 71),Z2722⟩,⟨⟨(R u71 Z723 71),Z3862,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1462,(R u112 Z2256 112),Z2850⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u64 Z3265 64),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z973,Z3967,Z973,Z973⟩,Z1615,Z2421⟩,⟨⟨(R u65 Z405 65),Z3508,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1152 71),Z4045,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u100 Z1833 100),Z2617⟩,⟨⟨Z583,Z3724,Z583,Z583⟩,⟨(R Z1348 u59 59),Z4138,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u121 Z2093 121),Z2759⟩,⟨⟨(R u112 Z781 112),Z3884,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1490,Z2287,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3333,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z1025 u5 5),(R Z3985 u91 91),(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1649 1),Z2488⟩,⟨⟨Z457,Z3566,Z457,Z457⟩,⟨(R u120 Z1207 120),(R Z4064 u91 91),(R u120 Z1207 120),(R u120 Z1207 120)⟩,Z1881,Z2662⟩,⟨⟨(R Z632 u69 69),Z3782,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1390,Z4167,Z1390,Z1390⟩,(R (R Z2140 u44 44) u58 58),Z2788⟩,⟨⟨Z845,(R Z3909 u91 91),Z845,Z845⟩,Z1513,Z2329,Z3052⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3384,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u6 Z1065 6),Z4005,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1710,(R u121 Z2529 121)⟩,⟨⟨Z496,Z3602,Z496,Z496⟩,⟨(R u121 Z1260 121),Z4085,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u6 Z1925 6),Z2688⟩,⟨⟨(R u70 Z677 70),Z3816,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1422 u91 91),(R (R Z2193 u44 44) u59 59),Z2824⟩,⟨⟨Z882,Z3929,Z882,Z882⟩,Z1535,Z2362,(R u57 Z3122 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u64 Z3172 64),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z894,Z3936,Z894,Z894⟩,Z1541,(R u112 Z2368 112)⟩,⟨⟨(R u71 Z303 71),Z3408,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1086 70),Z4012,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u100 Z1722 100),Z2547⟩,⟨⟨Z513,Z3614,Z513,Z513⟩,⟨Z1275,Z4092,Z1275,Z1275⟩,(R u70 Z1950 70),(R u100 Z2693 100)⟩,⟨⟨(R u7 Z695 7),Z3830,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1428,Z2218,(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3237 u59 59),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z937,Z3952,Z937,Z937⟩,Z1576,(R u112 Z2409 112)⟩,⟨⟨(R u1 Z370 1),Z3472,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1124 7),Z4031,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1774 100),(R Z2588 u122 122)⟩,⟨⟨Z564,Z3707,Z564,Z564⟩,⟨(R Z1320 u122 122),Z4123,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R Z2005 u104 104),Z2729⟩,⟨⟨(R u71 Z732 71),Z3873,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1478 u125 125),(R u112 Z2261 112),(R (R u120 (R Z2906 u104 104) 120) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3317,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z994,Z3974,Z994,Z994⟩,Z1624,Z2434⟩,⟨⟨Z425,Z3519,Z425,Z425⟩,⟨Z1163,Z4050,Z1163,Z1163⟩,(R u100 Z1849 100),Z2639⟩,⟨⟨(R Z602 u5 5),Z3739,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1379,Z4151,Z1379,Z1379⟩,(R u121 Z2104 121),Z2771⟩,⟨⟨(R u1 Z800 1),Z3898,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1496,Z2301,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3351,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1037,Z3990,Z1037,Z1037⟩,(R u65 Z1670 65),(R u57 Z2499 57)⟩,⟨⟨Z468,Z3574,Z468,Z468⟩,⟨(R u57 Z1225 57),(R Z4071 u91 91),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1890,Z2677⟩,⟨⟨(R u6 Z650 6),Z3789,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1395,Z2154,(R u120 Z2794 120)⟩,⟨⟨Z858,Z3914,Z858,Z858⟩,Z1519,Z2339,(R (R Z3100 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3204,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z898,Z3940,Z898,Z898⟩,Z1549,Z2374⟩,⟨⟨(R u71 Z311 71),Z3432,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1095 70),Z4016,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1730 100),Z2560⟩,⟨⟨(R Z526 u91 91),Z3629,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R Z1293 u58 58),Z4097,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1971 7),Z2706⟩,⟨⟨(R u7 Z704 7),Z3839,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1445,Z2222,(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3257,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z950 u91 91),Z3958,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1587,(R u112 Z2413 112)⟩,⟨⟨(R u1 Z379 1),Z3488,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1130 7),Z4035,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1780 100),(R Z2593 u122 122)⟩,⟨⟨Z574,Z3713,Z574,Z574⟩,⟨Z1334,Z4129,Z1334,Z1334⟩,(R u57 Z2072 57),(R Z2747 u125 125)⟩,⟨⟨Z751,Z3877,Z751,Z751⟩,Z1482,Z2265,(R (R u120 (R Z2910 u104 104) 120) u128 128)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3321,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1001,Z3978,Z1001,Z1001⟩,(R Z1635 u128 128),(R u112 Z2474 112)⟩,⟨⟨Z437,Z3545,Z437,Z437⟩,⟨(R u120 Z1193 120),Z4056,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1860,Z2644⟩,⟨⟨Z616,Z3756,Z616,Z616⟩,⟨Z1383,Z4156,Z1383,Z1383⟩,Z2112,(R u120 Z2781 120)⟩,⟨⟨(R u65 Z821 65),Z3902,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1502,Z2311,(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3372,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1045,Z3996,Z1045,Z1045⟩,(R u65 Z1682 65),(R u57 Z2506 57)⟩,⟨⟨Z480,Z3579,Z480,Z480⟩,⟨(R u57 Z1232 57),(R Z4076 u91 91),(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R Z1901 u69 69),(R u100 Z2681 100)⟩,⟨⟨(R u70 Z664 70),Z3799,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1415,(R Z2166 u122 122),Z2806⟩,⟨⟨Z868,Z3920,Z868,Z868⟩,Z1525,(R Z2353 u48 48),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3208 u125 125) u128 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z907,Z3944,Z907,Z907⟩,Z1558,Z2394⟩,⟨⟨Z315,Z3441,Z315,Z315⟩,⟨(R u70 Z1102 70),Z4021,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1744,(R Z2566 u58 58)⟩,⟨⟨Z548,Z3642,Z548,Z548⟩,⟨Z1300,Z4113,Z1300,Z1300⟩,(R u7 Z1977 7),Z2716⟩,⟨⟨(R u71 Z717 71),Z3858,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1454,Z2253,Z2846⟩⟩,⟨⟨⟨Z88,(R (R Z3261 u125 125) u128 128),Z88,Z88⟩,⟨Z961,Z3962,Z961,Z961⟩,(R u64 Z1597 64),(R u112 Z2418 112)⟩,⟨⟨(R u65 Z399 65),Z3498,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1146 71),Z4041,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1798,Z2613⟩,⟨⟨Z578,Z3719,Z578,Z578⟩,⟨(R Z1345 u59 59),Z4134,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u57 Z2080 57),(R Z2752 u125 125)⟩,⟨⟨(R u112 Z772 112),Z3881,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1486,(R u100 Z2269 100),(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3327,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1013,Z3982,Z1013,Z1013⟩,(R Z1639 u128 128),(R (R u112 (R Z2485 u104 104) 112) u128 128)⟩,⟨⟨Z451,Z3555,Z451,Z451⟩,⟨Z1200,Z4061,Z1200,Z1200⟩,(R Z1875 u5 5),Z2649⟩,⟨⟨Z625,Z3776,Z625,Z625⟩,⟨Z1387,Z4161,Z1387,Z1387⟩,Z2126,Z2785⟩,⟨⟨(R u65 Z830 65),Z3906,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1510,(R Z2326 u125 125),(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3378,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1054 u69 69),Z4002,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1698,(R u121 Z2523 121)⟩,⟨⟨Z490,Z3595,Z490,Z490⟩,⟨(R u121 Z1249 121),Z4081,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u6 Z1915 6),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨(R u70 Z673 70),Z3806,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1419,Z2170,Z2820⟩,⟨⟨Z876,Z3926,Z876,Z876⟩,Z1532,(R u112 Z2359 112),(R u57 Z3116 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u64 Z3219 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z921,Z3948,Z921,Z921⟩,Z1564,Z2399⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3454,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1116 7),Z4026,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1763,Z2579⟩,⟨⟨(R Z552 u44 44),Z3661,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1312,Z4118,Z1312,Z1312⟩,(R u71 Z2000 71),Z2723⟩,⟨⟨(R u71 Z726 71),Z3863,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1465,(R u100 Z2257 100),Z2858⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u64 Z3268 64),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z975,Z3968,Z975,Z975⟩,Z1616,Z2422⟩,⟨⟨(R u65 Z408 65),Z3509,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1153 71),Z4046,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u100 Z1839 100),(R Z2618 u59 59)⟩,⟨⟨Z590,Z3733,Z590,Z590⟩,⟨Z1375,Z4139,Z1375,Z1375⟩,(R u121 Z2096 121),Z2760⟩,⟨⟨(R u112 Z784 112),Z3887,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1491,Z2289,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3335,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1027 u5 5),(R Z3986 u91 91),(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1650 1),(R u57 Z2490 57)⟩,⟨⟨Z459,Z3568,Z459,Z459⟩,⟨Z1210,(R Z4066 u91 91),Z1210,Z1210⟩,Z1883,(R (R Z2668 u36 36) u56 56)⟩,⟨⟨Z633,Z3783,Z633,Z633⟩,Z1391,(R (R Z2141 u44 44) u58 58),(R u120 Z2790 120)⟩,⟨⟨Z847,(R Z3910 u91 91),Z847,Z847⟩,Z1514,Z2334,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3385,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1069 6),Z4006,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1715 u36 36),(R u121 Z2531 121)⟩,⟨⟨Z500,Z3606,Z500,Z500⟩,⟨(R u121 Z1261 121),Z4087,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1938 70),(R u100 Z2689 100)⟩,⟨⟨(R u70 Z679 70),Z3817,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1423 u91 91),(R (R Z2194 u44 44) u59 59),(R Z2830 u56 56)⟩,⟨⟨Z884,Z3930,Z884,Z884⟩,Z1537,Z2363,(R u57 Z3123 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u64 Z3173 64),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z895,Z3937,Z895,Z895⟩,Z1545,(R u112 Z2369 112)⟩,⟨⟨(R u71 Z308 71),Z3424,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1089 70),Z4013,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1724,Z2548⟩,⟨⟨(R Z521 u91 91),Z3617,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1290,Z4093,Z1290,Z1290⟩,(R u70 Z1951 70),Z2700⟩,⟨⟨(R u7 Z697 7),Z3833,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1431,Z2219,(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3254,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z945 u91 91),Z3953,(R Z945 u91 91),(R Z945 u91 91)⟩,(R Z1581 u91 91),(R u112 Z2410 112)⟩,⟨⟨(R u1 Z373 1),Z3477,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1126 7),Z4032,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1775 100),(R Z2589 u122 122)⟩,⟨⟨Z567,Z3708,Z567,Z567⟩,⟨(R Z1321 u122 122),Z4125,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2064,Z2736⟩,⟨⟨Z735,Z3874,Z735,Z735⟩,(R Z1479 u125 125),(R u112 Z2262 112),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨⟨Z141,Z3318,Z141,Z141⟩,⟨Z998,Z3975,Z998,Z998⟩,Z1625,(R u112 Z2462 112)⟩,⟨⟨Z431,Z3521,Z431,Z431⟩,⟨Z1174,Z4052,Z1174,Z1174⟩,(R (R u100 Z1850 100) u104 104),Z2641⟩,⟨⟨Z609,Z3743,Z609,Z609⟩,⟨Z1380,Z4152,Z1380,Z1380⟩,(R u121 Z2106 121),(R Z2776 u56 56)⟩,⟨⟨(R u1 Z804 1),Z3899,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1497,Z2302,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3352,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1039,Z3993,Z1039,Z1039⟩,(R u65 Z1673 65),(R u57 Z2502 57)⟩,⟨⟨Z469,Z3575,Z469,Z469⟩,⟨(R u57 Z1226 57),(R Z4072 u91 91),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1892,(R u120 Z2678 120)⟩,⟨⟨(R u6 Z653 6),Z3791,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1412,Z2161,Z2796⟩,⟨⟨Z860,Z3917,Z860,Z860⟩,Z1520,Z2346,(R (R Z3101 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z902,Z3941,Z902,Z902⟩,Z1550,Z2380⟩,⟨⟨(R u71 Z312 71),Z3433,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1097 70),(R Z4017 u91 91),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1731 100),(R Z2562 u58 58)⟩,⟨⟨Z527,Z3632,Z527,Z527⟩,⟨(R Z1294 u58 58),Z4099,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1973 7),Z2707⟩,⟨⟨(R u7 Z706 7),Z3840,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1450,(R u112 Z2250 112),(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3258 u125 125) u128 128),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z951,Z3959,Z951,Z951⟩,Z1589,(R u112 Z2414 112)⟩,⟨⟨(R u1 Z385 1),Z3489,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1139 71),Z4037,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1783,Z2594⟩,⟨⟨Z575,Z3715,Z575,Z575⟩,⟨Z1336,Z4130,Z1336,Z1336⟩,(R u57 Z2074 57),(R Z2748 u125 125)⟩,⟨⟨(R Z763 u48 48),Z3878,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1483,(R u112 (R u100 Z2266 100) 112),(R (R u120 (R Z2911 u104 104) 120) u128 128)⟩⟩,⟨⟨⟨Z188,Z3322,Z188,Z188⟩,⟨Z1002,Z3979,Z1002,Z1002⟩,(R Z1636 u128 128),(R (R u112 (R Z2482 u104 104) 112) u128 128)⟩,⟨⟨Z440,Z3546,Z440,Z440⟩,⟨Z1194,Z4057,Z1194,Z1194⟩,Z1866,Z2645⟩,⟨⟨Z618,Z3757,Z618,Z618⟩,⟨Z1384,Z4157,Z1384,Z1384⟩,Z2117,(R u120 Z2782 120)⟩,⟨⟨(R u65 Z824 65),Z3903,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1505,Z2317,(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3373,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1048,Z3997,Z1048,Z1048⟩,(R u65 Z1684 65),(R u121 Z2516 121)⟩,⟨⟨Z481,Z3589,Z481,Z481⟩,⟨(R u57 Z1234 57),Z4077,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1905,Z2682⟩,⟨⟨(R u70 Z667 70),Z3801,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1416,(R Z2167 u122 122),Z2817⟩,⟨⟨Z872,Z3921,Z872,Z872⟩,Z1526,(R u112 Z2356 112),(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3209 u122 122) u125 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z913,Z3945,Z913,Z913⟩,Z1559,Z2395⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3443,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1103 70),Z4022,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1746,(R Z2567 u58 58)⟩,⟨⟨(R Z549 u44 44),Z3644,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨Z1301,Z4114,Z1301,Z1301⟩,(R u7 Z1978 7),Z2719⟩,⟨⟨(R u71 Z720 71),Z3859,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1455,(R u112 (R u100 Z2254 100) 112),Z2847⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3262 u128 128),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z967,Z3965,Z967,Z967⟩,Z1608,Z2419⟩,⟨⟨(R u65 Z402 65),Z3501,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1148 71),Z4042,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1827 100),(R Z2615 u59 59)⟩,⟨⟨Z579,Z3721,Z579,Z579⟩,⟨(R Z1346 u59 59),Z4135,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u57 Z2081 57),Z2753⟩,⟨⟨(R u112 Z775 112),Z3882,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1487,Z2276,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3328,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1019,Z3983,Z1019,Z1019⟩,(R u1 Z1644 1),(R (R u112 (R Z2486 u104 104) 112) u128 128)⟩,⟨⟨Z453,Z3563,Z453,Z453⟩,⟨(R u120 Z1202 120),Z4062,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R Z1876 u5 5),Z2651⟩,⟨⟨(R Z627 u69 69),Z3778,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1388,Z4165,Z1388,Z1388⟩,Z2135,Z2786⟩,⟨⟨(R u65 Z832 65),Z3907,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1511,(R Z2327 u125 125),(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3380,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1057,Z4003,Z1057,Z1057⟩,Z1699,(R u121 Z2525 121)⟩,⟨⟨Z493,Z3596,Z493,Z493⟩,⟨(R u121 Z1251 121),Z4083,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u6 Z1923 6),(R u120 Z2686 120)⟩,⟨⟨(R u70 Z674 70),Z3809,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1420,Z2185,Z2821⟩,⟨⟨Z878,Z3927,Z878,Z878⟩,Z1533,Z2360,(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u64 Z3220 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z925,(R Z3949 u91 91),Z925,Z925⟩,Z1569,Z2401⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3467,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1118 7),Z4027,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1768 u36 36),Z2580⟩,⟨⟨(R Z553 u44 44),Z3663,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R Z1317 u122 122),Z4120,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u71 Z2002 71),Z2724⟩,⟨⟨(R u71 Z727 71),Z3864,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1466,(R u100 Z2258 100),(R u120 Z2886 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u64 Z3271 64),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z976,Z3969,Z976,Z976⟩,Z1618,Z2424⟩,⟨⟨Z417,Z3512,Z417,Z417⟩,⟨(R u71 Z1155 71),Z4047,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R (R u100 Z1846 100) u104 104),(R Z2619 u59 59)⟩,⟨⟨Z596,Z3735,Z596,Z596⟩,⟨Z1376,Z4147,Z1376,Z1376⟩,(R u121 Z2098 121),Z2761⟩,⟨⟨Z786,Z3895,Z786,Z786⟩,Z1492,Z2294,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3337,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1032,Z3987,Z1032,Z1032⟩,(R u1 Z1653 1),(R u57 Z2493 57)⟩,⟨⟨Z460,Z3569,Z460,Z460⟩,⟨Z1216,(R Z4067 u91 91),Z1216,Z1216⟩,Z1884,(R u120 Z2674 120)⟩,⟨⟨(R u6 Z638 6),Z3784,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1392,(R Z2142 u58 58),(R u120 Z2791 120)⟩,⟨⟨Z849,Z3911,Z849,Z849⟩,Z1516,Z2335,Z3087⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3386,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1071 6),Z4009,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1716 u36 36),(R u121 Z2532 121)⟩,⟨⟨Z501,Z3610,Z501,Z501⟩,⟨(R Z1263 u91 91),Z4088,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u70 Z1940 70),(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨Z682,Z3821,Z682,Z682⟩,(R Z1424 u91 91),(R (R Z2195 u44 44) u59 59),(R u120 Z2833 120)⟩,⟨⟨Z886,Z3933,Z886,Z886⟩,Z1538,Z2365,(R u57 Z3124 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u64 Z3174 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z896,Z3938,Z896,Z896⟩,Z1546,(R u112 Z2371 112)⟩,⟨⟨(R u71 Z309 71),Z3425,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1091 70),Z4014,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1725,Z2554⟩,⟨⟨(R Z524 u91 91),Z3620,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R Z1291 u58 58),Z4095,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R Z1952 u104 104),Z2703⟩,⟨⟨(R u7 Z701 7),Z3835,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1436,Z2220,(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3255,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z948 u91 91),Z3954,(R Z948 u91 91),(R Z948 u91 91)⟩,(R Z1585 u91 91),(R u112 Z2411 112)⟩,⟨⟨(R u1 Z376 1),Z3479,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1127 7),(R Z4033 u91 91),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1777 100),(R Z2591 u122 122)⟩,⟨⟨Z569,Z3710,Z569,Z569⟩,⟨Z1328,Z4126,Z1328,Z1328⟩,(R u57 Z2067 57),Z2738⟩,⟨⟨Z739,Z3875,Z739,Z739⟩,(R Z1480 u125 125),(R u100 Z2263 100),(R u120 (R Z2908 u104 104) 120)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3319,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z999,Z3976,Z999,Z999⟩,Z1630,(R u112 Z2465 112)⟩,⟨⟨Z433,Z3522,Z433,Z433⟩,⟨(R Z1187 u56 56),Z4053,(R Z1187 u56 56),(R Z1187 u56 56)⟩,(R (R u100 Z1851 100) u104 104),Z2642⟩,⟨⟨Z610,Z3746,Z610,Z610⟩,⟨Z1381,Z4153,Z1381,Z1381⟩,(R u121 Z2107 121),(R Z2777 u56 56)⟩,⟨⟨(R u1 Z806 1),Z3900,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1499,Z2304,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3353,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1041,Z3994,Z1041,Z1041⟩,(R u65 Z1676 65),(R u57 Z2503 57)⟩,⟨⟨Z474,Z3577,Z474,Z474⟩,⟨(R u57 Z1229 57),(R Z4074 u91 91),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1895,(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨Z656,Z3792,Z656,Z656⟩,Z1413,(R Z2164 u122 122),Z2797⟩,⟨⟨Z863,Z3918,Z863,Z863⟩,Z1522,Z2348,(R Z3102 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z903,Z3942,Z903,Z903⟩,Z1552,Z2382⟩,⟨⟨(R u71 Z313 71),Z3437,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1099 70),Z4018,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1733 100),(R Z2563 u58 58)⟩,⟨⟨Z529,Z3633,Z529,Z529⟩,⟨(R Z1295 u58 58),Z4100,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1974 7),Z2712⟩,⟨⟨Z709,Z3841,Z709,Z709⟩,Z1451,(R u100 Z2251 100),Z2843⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3259 u125 125) u128 128),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z954,Z3960,Z954,Z954⟩,Z1590,(R u112 Z2415 112)⟩,⟨⟨Z391,Z3491,Z391,Z391⟩,⟨(R u71 Z1142 71),Z4038,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1786,Z2604⟩,⟨⟨Z576,Z3716,Z576,Z576⟩,⟨Z1339,Z4131,Z1339,Z1339⟩,(R u57 Z2076 57),(R Z2750 u125 125)⟩,⟨⟨(R u112 Z769 112),Z3879,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1484,(R u112 (R u100 Z2267 100) 112),(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3323,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1003,Z3980,Z1003,Z1003⟩,(R Z1637 u128 128),(R u112 (R Z2483 u104 104) 112)⟩,⟨⟨Z448,Z3548,Z448,Z448⟩,⟨(R u120 Z1196 120),Z4058,(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1869,Z2646⟩,⟨⟨Z619,Z3763,Z619,Z619⟩,⟨Z1385,Z4159,Z1385,Z1385⟩,Z2122,(R u120 Z2783 120)⟩,⟨⟨(R u65 Z826 65),Z3904,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1508,(R Z2323 u125 125),(R u121 Z3028 121)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3375,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1051 u69 69),Z3998,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1687,(R u121 Z2519 121)⟩,⟨⟨Z484,Z3591,Z484,Z484⟩,⟨(R u57 Z1235 57),Z4079,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1912 6),(R u100 Z2683 100)⟩,⟨⟨(R u70 Z668 70),Z3803,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1417,(R Z2168 u122 122),Z2818⟩,⟨⟨Z873,Z3922,Z873,Z873⟩,Z1528,(R u112 Z2357 112),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3210 u122 122) u128 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z916,Z3946,Z916,Z916⟩,Z1562,Z2396⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3445,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1105,Z4023,Z1105,Z1105⟩,Z1758,Z2570⟩,⟨⟨(R Z550 u44 44),Z3645,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1303,Z4116,Z1303,Z1303⟩,(R u71 Z1997 71),Z2721⟩,⟨⟨(R u71 Z721 71),Z3861,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1457,(R u112 Z2255 112),Z2849⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3263 u125 125),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z972,Z3966,Z972,Z972⟩,Z1614,Z2420⟩,⟨⟨(R u65 Z403 65),Z3505,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1150 71),Z4043,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1828 100),(R Z2616 u59 59)⟩,⟨⟨Z580,Z3722,Z580,Z580⟩,⟨(R Z1347 u59 59),Z4137,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u57 Z2083 57),Z2758⟩,⟨⟨(R u112 Z778 112),Z3883,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1488,Z2283,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3331,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1022,Z3984,Z1022,Z1022⟩,(R u1 Z1647 1),(R (R u112 (R Z2487 u104 104) 112) u128 128)⟩,⟨⟨Z454,Z3564,Z454,Z454⟩,⟨(R u120 Z1204 120),(R Z4063 u91 91),(R u120 Z1204 120),(R u120 Z1204 120)⟩,Z1880,Z2656⟩,⟨⟨(R Z628 u69 69),Z3780,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1389,Z4166,Z1389,Z1389⟩,(R (R Z2138 u44 44) u58 58),Z2787⟩,⟨⟨Z840,Z3908,Z840,Z840⟩,Z1512,(R Z2328 u125 125),(R Z3050 u91 91)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3382,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u6 Z1063 6),Z4004,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1701,(R u121 Z2528 121)⟩,⟨⟨Z495,Z3598,Z495,Z495⟩,⟨(R u121 Z1252 121),Z4084,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u6 Z1924 6),(R u100 Z2687 100)⟩,⟨⟨(R u70 Z676 70),Z3813,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1421,(R (R Z2191 u44 44) u59 59),Z2823⟩,⟨⟨Z880,Z3928,Z880,Z880⟩,Z1534,Z2361,(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u64 Z3221 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z928,(R Z3950 u91 91),Z928,Z928⟩,Z1570,(R Z2404 u48 48)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3469,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1120 7),Z4029,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1769 u36 36),Z2583⟩,⟨⟨Z554,Z3665,Z554,Z554⟩,⟨(R Z1318 u122 122),Z4121,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u71 Z2003 71),Z2725⟩,⟨⟨(R u71 Z729 71),Z3866,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1476 u125 125),Z2259,(R u120 Z2889 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u64 Z3277 64),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z977,Z3970,Z977,Z977⟩,Z1619,Z2425⟩,⟨⟨Z421,Z3515,Z421,Z421⟩,⟨(R u71 Z1156 71),(R Z4048 u91 91),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R (R u100 Z1847 100) u104 104),(R Z2620 u59 59)⟩,⟨⟨Z599,Z3737,Z599,Z599⟩,⟨Z1377,Z4148,Z1377,Z1377⟩,(R u121 Z2100 121),Z2762⟩,⟨⟨(R u1 Z795 1),Z3896,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1493,Z2297,(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3339,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1034,Z3988,Z1034,Z1034⟩,(R u1 Z1656 1),(R u57 Z2496 57)⟩,⟨⟨Z463,Z3570,Z463,Z463⟩,⟨(R u57 Z1220 57),(R Z4068 u91 91),(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1886,Z2675⟩,⟨⟨(R u6 Z647 6),Z3786,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1393,(R (R Z2143 u44 44) u58 58),(R u120 Z2792 120)⟩,⟨⟨Z854,Z3912,Z854,Z854⟩,Z1517,Z2336,Z3088⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3388,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1076 6),Z4010,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u100 Z1720 100),Z2541⟩,⟨⟨Z504,Z3611,Z504,Z504⟩,⟨Z1269,Z4089,Z1269,Z1269⟩,(R u70 Z1941 70),(R u120 Z2691 120)⟩,⟨⟨Z686,Z3823,Z686,Z686⟩,(R Z1425 u91 91),(R Z2196 u59 59),(R u120 Z2834 120)⟩,⟨⟨Z889,Z3934,Z889,Z889⟩,Z1539,(R u112 Z2366 112),Z3158⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458782 ok2458782)
