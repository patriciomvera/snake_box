import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s1080711 : Store4 := (node (node (node (node (node (lf 1204357) (lf 139101174472861) (lf 16040960209) (lf 1204357)) (node (lf 7896026205551422750854) (lf 963883583311200390) (lf 10201636888) (lf 7896026205551422750854)) (node (lf 8486322024707295297670) (lf 8120901657) (lf 125356405981236) (lf 8486322024707295297670)) (node (lf 846776247694688404) (lf 131407277777095) (lf 126459138850916) (lf 846776247694688404))) (node (node (lf 1368199) (lf 140200686117039) (lf 1024121) (lf 1368199)) (node (lf 10805813397) (lf 14832771277) (lf 11275395112) (lf 10805813397)) (node (lf 1053944579064422562) (lf 6241869909) (lf 138550679928886) (lf 1053944579064422562)) (node (lf 35737953542169) (lf 128108608659625) (lf 35737953542169) (lf 35737953542169))) (node (node (lf 1695903) (lf 106115691421881) (lf 140754200363192) (lf 1695903)) (node (lf 1318945) (lf 114912791199888) (lf 12215001142) (lf 1318945)) (node (lf 12819226795) (lf 122610245099679) (lf 125357211287616) (lf 12819226795)) (node (lf 136902151184537) (lf 15906726093) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 99516071190675) (lf 14161600707) (lf 140754603065566) (lf 99516071190675)) (node (lf 125906229436579) (lf 999917878962077846) (lf 105564391079976) (lf 125906229436579)) (node (lf 12148170899) (lf 8634112179769926238370) (lf 15301640276) (lf 12148170899)) (node (lf 855786745484361882) (lf 16040943847) (lf 855786745484361882) (lf 855786745484361882)))) (node (node (node (lf 1335431) (lf 9298023808194401632412) (lf 17248886993) (lf 1335431)) (node (lf 119307280507029) (lf 1663051) (lf 12483338298) (lf 119307280507029)) (node (lf 8560081976655523119240) (lf 51683221266506) (lf 138550545711156) (lf 8560081976655523119240)) (node (lf 30790016876566) (lf 1044962122311188646) (lf 128658296356966) (lf 30790016876566))) (node (node (lf 756683911430455428) (lf 140200551866543) (lf 1024101) (lf 756683911430455428)) (node (lf 14832345237) (lf 15906611405) (lf 12886007872) (lf 14832345237)) (node (lf 15906218155) (lf 139103053766813) (lf 12482936890) (lf 15906218155)) (node (lf 66524816023593) (lf 15638241449) (lf 66524816023593) (lf 66524816023593))) (node (node (lf 1319057) (lf 141300197744825) (lf 2072701) (lf 1319057)) (node (lf 864779649745649808) (lf 14698569923) (lf 16912621692) (lf 864779649745649808)) (node (lf 16040583343) (lf 140202699579551) (lf 138551351017536) (lf 16040583343)) (node (lf 1531963) (lf 130307900350637) (lf 1531963) (lf 1531963))) (node (node (lf 810733704834072708) (lf 55531042054213) (lf 141304359002361) (lf 810733704834072708)) (node (lf 8412490009117514285188) (lf 48934106603593) (lf 126455112319016) (lf 8412490009117514285188)) (node (lf 12550824083) (lf 125909316706469) (lf 16912449620) (lf 12550824083)) (node (lf 106115557187757) (lf 17114718439) (lf 106115557187757) (lf 106115557187757)))) (node (node (node (lf 1597603) (lf 69823350956091) (lf 1071986469257216176) (lf 1597603)) (node (lf 120409073885339) (lf 129207314800843) (lf 14362386518) (lf 120409073885339)) (node (lf 102816082665643) (lf 122610245066955) (lf 12214403126) (lf 102816082665643)) (node (lf 855785096552431766) (lf 57731273498697) (lf 136355146301546) (lf 855785096552431766))) (node (node (lf 1417373) (lf 7084410014100092207262) (lf 827445) (lf 1417373)) (node (lf 14966595743) (lf 16040730831) (lf 14630838362) (lf 14966595743)) (node (lf 12684992677) (lf 138553297830044) (lf 128655343566906) (lf 12684992677)) (node (lf 136901614297269) (lf 129207851638955) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 10403094675) (lf 106115557171361) (lf 140754468700348) (lf 10403094675)) (node (lf 15235063971) (lf 51682952798278) (lf 117657945423896) (lf 15235063971)) (node (lf 12953460911) (lf 15772459235) (lf 14630469704) (lf 12953460911)) (node (lf 105015911276715) (lf 15906676941) (lf 105015911276715) (lf 105015911276715))) (node (node (lf 100615985504407) (lf 125357547602052) (lf 141304358969537) (lf 100615985504407)) (node (lf 100617059377319) (lf 66526426882121) (lf 139649252048936) (lf 100617059377319)) (node (lf 101716973740197) (lf 1062977070778040484) (lf 128657222615126) (lf 101716973740197)) (node (lf 103916399665309) (lf 17114718383) (lf 103916399665309) (lf 103916399665309)))) (node (node (node (lf 1351813) (lf 140200686117051) (lf 1859795) (lf 1351813)) (node (lf 981871590655615122) (lf 13758980293) (lf 16644087928) (lf 981871590655615122)) (node (lf 129205167022243) (lf 999920078253801626) (lf 125356540198966) (lf 129205167022243)) (node (lf 35737953558569) (lf 57731139051561) (lf 139654889193596) (lf 35737953558569))) (node (node (lf 1302663) (lf 9371810785588483047582) (lf 141303956185273) (lf 1302663)) (node (lf 12819095703) (lf 14966972615) (lf 16912539772) (lf 12819095703)) (node (lf 11879702695) (lf 8523604055) (lf 12885491776) (lf 11879702695)) (node (lf 136902151184565) (lf 1062978719843958954) (lf 136902151184565) (lf 136902151184565))) (node (node (lf 12013756563) (lf 13624713411) (lf 8523726910) (lf 12013756563)) (node (lf 15235113123) (lf 122610110881943) (lf 138548666662936) (lf 15235113123)) (node (lf 7084346957107568115856) (lf 15504007363) (lf 16912449608) (lf 7084346957107568115856)) (node (lf 855787295844221098) (lf 139104127590605) (lf 855787295844221098) (lf 855787295844221098))) (node (node (lf 118209782210711) (lf 56630687899719) (lf 17249018049) (lf 118209782210711)) (node (lf 127005875364007) (lf 5973385241) (lf 12080185396) (lf 127005875364007)) (node (lf 103915996881045) (lf 1892455) (lf 125358956118106) (lf 103915996881045)) (node (lf 106115557138605) (lf 140203773485231) (lf 106115557138605) (lf 106115557138605))))) (node (node (node (node (lf 1335429) (lf 139100905971885) (lf 17248936169) (lf 1335429)) (node (lf 48930482233367) (lf 1035941177349128326) (lf 11275378728) (lf 48930482233367)) (node (lf 57727649128487) (lf 136903762043033) (lf 126455917625396) (lf 57727649128487)) (node (lf 846777897163456660) (lf 128108608413863) (lf 136354743648356) (lf 846777897163456660))) (node (node (lf 1630343) (lf 140200686117023) (lf 991333) (lf 1630343)) (node (lf 12684894365) (lf 15906513101) (lf 12080701492) (lf 12684894365)) (node (lf 11879686315) (lf 8389369947) (lf 139650191573046) (lf 11879686315)) (node (lf 66524816023605) (lf 16712016103) (lf 66524816023605) (lf 66524816023605))) (node (node (lf 1695919) (lf 106115691421873) (lf 140754200232120) (lf 1695919)) (node (lf 4362346521) (lf 14698602707) (lf 1187924) (lf 4362346521)) (node (lf 16040452267) (lf 140202699612367) (lf 126456722931776) (lf 16040452267)) (node (lf 136901614182553) (lf 15906726061) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 99516339626131) (lf 15235342531) (lf 140754603065534) (lf 99516339626131)) (node (lf 125906229469349) (lf 999917328870719638) (lf 11274879016) (lf 125906229469349)) (node (lf 12550856883) (lf 130307766132963) (lf 15435874388) (lf 12550856883)) (node (lf 1548349) (lf 17114718443) (lf 1548349) (lf 1548349)))) (node (node (node (lf 1597575) (lf 9298023808193998979228) (lf 17248886961) (lf 1597575)) (node (lf 119307817394327) (lf 120410416455883) (lf 12885991488) (lf 119307817394327)) (node (lf 8560118005452542083208) (lf 122610379350227) (lf 139650057355316) (lf 8560118005452542083208)) (node (lf 855785096552530086) (lf 1071984270166769830) (lf 136354877866086) (lf 855785096552530086))) (node (node (lf 1286277) (lf 140200551866527) (lf 1024085) (lf 1286277)) (node (lf 14832607389) (lf 14027448523) (lf 1105992) (lf 14832607389)) (node (lf 11879686309) (lf 138553297944780) (lf 117660227125306) (lf 11879686309)) (node (lf 106115288719541) (lf 136904835899561) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 1450129) (lf 106115691323553) (lf 141304224653533) (lf 1450129)) (node (lf 864779649745617040) (lf 14698569875) (lf 105563317338136) (lf 864779649745617040)) (node (lf 1450033) (lf 1144036915261587614) (lf 139650862661696) (lf 1450033)) (node (lf 105016045559963) (lf 139104127639757) (lf 105016045559963) (lf 105016045559963))) (node (node (lf 1237015) (lf 125907840311491) (lf 17249067261) (lf 1237015)) (node (lf 1368103) (lf 5973401673) (lf 128654135607336) (lf 1368103)) (node (lf 6863008549520194945170) (lf 130307766132933) (lf 17046683732) (lf 6863008549520194945170)) (node (lf 106115557187741) (lf 16040911055) (lf 106115557187741) (lf 106115557187741)))) (node (node (node (lf 873787397950718084) (lf 69823350956087) (lf 1153052362329948336) (lf 873787397950718084)) (node (lf 120409073901723) (lf 129207314768067) (lf 14630821978) (lf 120409073901723)) (node (lf 129205167038635) (lf 122610245001371) (lf 12214501430) (lf 129205167038635)) (node (lf 855784546461073558) (lf 57731273498665) (lf 138554169589866) (lf 855784546461073558))) (node (node (lf 1679517) (lf 9371810785588751548590) (lf 696373) (lf 1679517)) (node (lf 10671579287) (lf 13893198023) (lf 15301927012) (lf 10671579287)) (node (lf 15906218149) (lf 1826911) (lf 136351925076026) (lf 15906218149)) (node (lf 136902151184567) (lf 1071986469458690250) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 14161191059) (lf 9445602264933327044768) (lf 139104060407996) (lf 14161191059)) (node (lf 11476983971) (lf 51682952798230) (lf 119856968712216) (lf 11476983971)) (node (lf 11879686313) (lf 15369789635) (lf 15301640264) (lf 11879686313)) (node (lf 105015911276699) (lf 15906676909) (lf 105015911276699) (lf 105015911276699))) (node (node (lf 118209782161559) (lf 1026932878448541828) (lf 17249050873) (lf 118209782161559)) (node (lf 127005875314855) (lf 48934106505241) (lf 100067638165556) (lf 127005875314855)) (node (lf 103915996995749) (lf 1044961022799544484) (lf 136353804124246) (lf 103915996995749)) (node (lf 139100906021045) (lf 140203773485287) (lf 139100906021045) (lf 139100906021045)))) (node (node (node (lf 1613957) (lf 106115691372719) (lf 1859763) (lf 1613957)) (node (lf 10537361557) (lf 14832738507) (lf 16912523388) (lf 10537361557)) (node (lf 837765199746654370) (lf 990912328639266970) (lf 126456051843126) (lf 837765199746654370)) (node (lf 35737953558553) (lf 66527500509225) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 1433735) (lf 9371806279240076607646) (lf 141303956054201) (lf 1433735)) (node (lf 14966579351) (lf 16040714439) (lf 17046757502) (lf 14966579351)) (node (lf 12819243183) (lf 69825364451415) (lf 12885590080) (lf 12819243183)) (node (lf 136901614280873) (lf 1071985919098699946) (lf 136901614280873) (lf 136901614280873))) (node (node (lf 14161240211) (lf 14161584323) (lf 8523595838) (lf 14161240211)) (node (lf 8338730055520019054755) (lf 999917878962176198) (lf 139648178307096) (lf 8338730055520019054755)) (node (lf 12282405043) (lf 15504007331) (lf 17046683720) (lf 12282405043)) (node (lf 855787295844221082) (lf 139104127590573) (lf 855787295844221082) (lf 855787295844221082))) (node (node (lf 6715326495144419672198) (lf 127007486173379) (lf 1157564759124410560) (lf 6715326495144419672198)) (node (lf 6715398561535624495238) (lf 66526426865737) (lf 12080283700) (lf 6715398561535624495238)) (node (lf 846777897163571364) (lf 60480119693382) (lf 136354072559706) (lf 846777897163571364)) (node (lf 106115557138589) (lf 140203773452463) (lf 106115557138589) (lf 106115557138589))))) (node (node (node (node (lf 1597573) (lf 139100905971869) (lf 17248919785) (lf 1597573)) (node (lf 3246879176145877778440) (lf 1035945575395639430) (lf 12080685108) (lf 3246879176145877778440)) (node (lf 3837174991453258285064) (lf 14564376728) (lf 128654940913716) (lf 3837174991453258285064)) (node (lf 34088619008038) (lf 1071984270166999238) (lf 138553766936676) (lf 34088619008038))) (node (node (lf 40134926082057) (lf 105015911309487) (lf 991317) (lf 40134926082057)) (node (lf 14832378013) (lf 14832738501) (lf 12214919222) (lf 14832378013)) (node (lf 11611234469) (lf 8389369941) (lf 105565599039546) (lf 11611234469)) (node (lf 66524279119913) (lf 136904835915945) (lf 66524279119913) (lf 66524279119913))) (node (node (lf 927837191354318982) (lf 141300197744829) (lf 136904768684216) (lf 927837191354318982)) (node (lf 88521357631641) (lf 14430134467) (lf 15302008932) (lf 88521357631641)) (node (lf 12819226791) (lf 140202699612319) (lf 128655746220096) (lf 12819226791)) (node (lf 7084382990303170461848) (lf 139104127639781) (lf 7084382990303170461848) (lf 7084382990303170461848))) (node (node (lf 99516339658901) (lf 14161633475) (lf 140754602934462) (lf 99516339658901)) (node (lf 125906229502117) (lf 1777753) (lf 11274977320) (lf 125906229502117)) (node (lf 12282388627) (lf 128108474425541) (lf 15704342612) (lf 12282388627)) (node (lf 68723839311931) (lf 16040943823) (lf 68723839311931) (lf 68723839311931)))) (node (node (node (lf 1335443) (lf 1564735) (lf 1153052362330144976) (lf 1335443)) (node (lf 6789122479188201341064) (lf 129206375243971) (lf 1089608) (lf 6789122479188201341064)) (node (lf 8560118009301034123400) (lf 122610379350219) (lf 102266795671606) (lf 8560118009301034123400)) (node (lf 855785096552530070) (lf 1071983720075411622) (lf 138553901154406) (lf 855785096552530070))) (node (node (lf 1417349) (lf 140200551833775) (lf 1024053) (lf 1417349)) (node (lf 8117414157133615939732) (lf 14027448519) (lf 1106004) (lf 8117414157133615939732)) (node (lf 12685025453) (lf 121510666272924) (lf 125356808634426) (lf 12685025453)) (node (lf 101717107974313) (lf 16712016041) (lf 101717107974313) (lf 101717107974313))) (node (node (lf 1712273) (lf 141300197744817) (lf 140754468831452) (lf 1712273)) (node (lf 11208532131) (lf 414379549934518292) (lf 10201137176) (lf 11208532131)) (node (lf 11879702701) (lf 51683221241888) (lf 688200) (lf 11879702701)) (node (lf 103916399648939) (lf 139104127639725) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 47832447000599) (lf 112163408068740) (lf 141304359002305) (lf 47832447000599)) (node (lf 56628540153895) (lf 8120901719) (lf 136350717116456) (lf 56628540153895)) (node (lf 1482805) (lf 128108474179749) (lf 119861129461846) (lf 1482805)) (node (lf 139101174472891) (lf 16040911023) (lf 139101174472891) (lf 139101174472891)))) (node (node (node (lf 1122437) (lf 69823216705591) (lf 1153052362061512880) (lf 1122437)) (node (lf 120409073868947) (lf 981897982156300482) (lf 15301910628) (lf 120409073868947)) (node (lf 102816082649251) (lf 999920078253867210) (lf 117659958689846) (lf 102816082649251)) (node (lf 1515577) (lf 66527500754985) (lf 138555109113976) (lf 1515577))) (node (node (lf 1679533) (lf 9371810785588751548574) (lf 2039929) (lf 1679533)) (node (lf 12819095707) (lf 14966972619) (lf 15436144742) (lf 12819095707)) (node (lf 15906349229) (lf 6376087639) (lf 138550948364346) (lf 15906349229)) (node (lf 136901614297257) (lf 1071986469458690218) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 10403111059) (lf 9445602263833815416992) (lf 1153060608667254972) (lf 10403111059)) (node (lf 12013854883) (lf 48384350666774) (lf 125354526933016) (lf 12013854883)) (node (lf 12953460909) (lf 15369789603) (lf 15435874376) (lf 12953460909)) (node (lf 105015911211163) (lf 16980484301) (lf 105015911211163) (lf 105015911211163))) (node (node (lf 100615985488019) (lf 125358017388676) (lf 141304224751809) (lf 100615985488019)) (node (lf 127005338427555) (lf 5973385289) (lf 102266661453876) (lf 127005338427555)) (node (lf 103916265447589) (lf 1062975421309026468) (lf 138552827412566) (lf 103916265447589)) (node (lf 139100906021037) (lf 131407411994831) (lf 139100906021037) (lf 139100906021037)))) (node (node (node (lf 1122439) (lf 106115691372703) (lf 1728691) (lf 1122439)) (node (lf 12684861595) (lf 15906480331) (lf 17046741118) (lf 12684861595)) (node (lf 1053937981860438178) (lf 999919527894007962) (lf 128655075131446) (lf 1053937981860438178)) (node (lf 31339772715033) (lf 15638257893) (lf 31339772715033) (lf 31339772715033))) (node (node (lf 1695879) (lf 292768064666533936) (lf 136904835801273) (lf 1695879)) (node (lf 14966841503) (lf 16040845519) (lf 10201735192) (lf 14966841503)) (node (lf 16040468655) (lf 122610245099727) (lf 117660629778496) (lf 16040468655)) (node (lf 136901614280857) (lf 15906726117) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 7748434236364146507923) (lf 15235326147) (lf 141304358756543) (lf 7748434236364146507923)) (node (lf 1351717) (lf 999917878962176150) (lf 98967321215016) (lf 1351717)) (node (lf 12550840499) (lf 15772442819) (lf 14362001492) (lf 12550840499)) (node (lf 855787295844155546) (lf 1957999) (lf 855787295844155546) (lf 855787295844155546))) (node (node (lf 7896026202252887867526) (lf 127008023044291) (lf 1106053) (lf 7896026202252887867526)) (node (lf 8486285992611741450374) (lf 8120901705) (lf 117659824472116) (lf 8486285992611741450374)) (node (lf 846777897163571348) (lf 60480119693350) (lf 138553095848026) (lf 846777897163571348)) (node (lf 139101174472885) (lf 16040960233) (lf 139101174472885) (lf 139101174472885))))) (node (node (node (node (lf 1204359) (lf 7084401006900703232156) (lf 15906709681) (lf 1204359)) (node (lf 3246879176145877762056) (lf 3837319124235667931144) (lf 12214902838) (lf 3246879176145877762056)) (node (lf 101716705222821) (lf 16644776088) (lf 136351522422836) (lf 101716705222821)) (node (lf 34088619008022) (lf 1071984270166999206) (lf 139653278580836) (lf 34088619008022))) (node (node (lf 684626317392527492) (lf 105015911309471) (lf 991285) (lf 684626317392527492)) (node (lf 12684861589) (lf 15906480325) (lf 12483354682) (lf 12684861589)) (node (lf 12684992683) (lf 139103053766861) (lf 12482838586) (lf 12684992683)) (node (lf 35737953443865) (lf 16712016101) (lf 35737953443865) (lf 35737953443865))) (node (node (lf 1187977) (lf 106115691389105) (lf 1153058409375531192) (lf 1187977)) (node (lf 106113677910169) (lf 14430134419) (lf 16644186232) (lf 106113677910169)) (node (lf 16040452263) (lf 140202699579599) (lf 136352327729216) (lf 16040452263)) (node (lf 9150449853405299277976) (lf 130307900350669) (lf 9150449853405299277976) (lf 9150449853405299277976))) (node (node (lf 702645114753925252) (lf 15235375299) (lf 140203706269886) (lf 702645114753925252)) (node (lf 6641602578041397330052) (lf 5973401685) (lf 125355600674856) (lf 6641602578041397330052)) (node (lf 12550824099) (lf 128108474425509) (lf 16643981396) (lf 12550824099)) (node (lf 106115557187765) (lf 16040943791) (lf 106115557187765) (lf 106115557187765)))) (node (node (node (lf 1597587) (lf 35738356244535) (lf 1153052362330144944) (lf 1597587)) (node (lf 7969714099905612644488) (lf 129207314784459) (lf 1089620) (lf 7969714099905612644488)) (node (lf 8560118009301034107016) (lf 122610379350171) (lf 105565330604086) (lf 8560118009301034107016)) (node (lf 828762948696850582) (lf 1908841) (lf 139653412798566) (lf 828762948696850582))) (node (node (lf 1679493) (lf 140200551833759) (lf 827477) (lf 1679493)) (node (lf 12819112095) (lf 14966989007) (lf 14362402902) (lf 12819112095)) (node (lf 15906250925) (lf 138553297944732) (lf 126456320278586) (lf 15906250925)) (node (lf 101717107974297) (lf 1117020816129425576) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 10134659219) (lf 106115557171377) (lf 140754468831420) (lf 10134659219)) (node (lf 11476967587) (lf 1761367) (lf 10201235480) (lf 11476967587)) (node (lf 11879702697) (lf 15504023779) (lf 14362001480) (lf 11879702697)) (node (lf 103916399583387) (lf 16980484325) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 100615582834835) (lf 1026932878448541828) (lf 17249067257) (lf 100615582834835)) (node (lf 127004935774371) (lf 5973401625) (lf 138549740404776) (lf 127004935774371)) (node (lf 103916265447603) (lf 1062977070778040516) (lf 125358687682646) (lf 103916265447603)) (node (lf 103916399665325) (lf 17114718415) (lf 103916399665325) (lf 103916399665325)))) (node (node (node (lf 1220741) (lf 106115691405471) (lf 1153051262549885104) (lf 1220741)) (node (lf 837756402579759250) (lf 1053955576194228418) (lf 15436128358) (lf 837756402579759250)) (node (lf 129205167055019) (lf 999920078253867162) (lf 119858981978166) (lf 129205167055019)) (node (lf 31339772813353) (lf 57731273269289) (lf 139654620758136) (lf 31339772813353))) (node (node (lf 918828892453732484) (lf 9371810785588751483038) (lf 66527433523256) (lf 918828892453732484)) (node (lf 14966579355) (lf 16040714443) (lf 16644104312) (lf 14966579355)) (node (lf 8707709976289488486564) (lf 8523604059) (lf 139650460008506) (lf 8707709976289488486564)) (node (lf 136901614297241) (lf 1071986469458493610) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 14161207443) (lf 13356277955) (lf 8523726942) (lf 14161207443)) (node (lf 12013887651) (lf 122610110881991) (lf 136349643374616) (lf 12013887651)) (node (lf 12953460905) (lf 15772475619) (lf 16643981384) (lf 12953460905)) (node (lf 102816351084699) (lf 16980484269) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 118209782145171) (lf 1630279) (lf 17249050817) (lf 118209782145171)) (node (lf 127005875298467) (lf 8120901717) (lf 105565196386356) (lf 127005875298467)) (node (lf 103916265447573) (lf 1062977070777794724) (lf 139652339056726) (lf 103916265447573)) (node (lf 139100906021021) (lf 131407411994799) (lf 139100906021021) (lf 139100906021021)))) (node (node (node (lf 1237127) (lf 140200686117047) (lf 15168323762) (lf 1237127)) (node (lf 14832345243) (lf 14027432133) (lf 10201653272) (lf 14832345243)) (node (lf 1053944579064430763) (lf 1810525) (lf 136351656640566) (lf 1053944579064430763)) (node (lf 66524279136297) (lf 136904835916005) (lf 66524279136297) (lf 66524279136297))) (node (node (lf 1433759) (lf 292768064666533920) (lf 140754200363224) (lf 1433759)) (node (lf 8191210140627843104918) (lf 8781650092566125297862) (lf 12080783412) (lf 8191210140627843104918)) (node (lf 11745452199) (lf 140202699612375) (lf 119859653066816) (lf 11745452199)) (node (lf 136902151184553) (lf 16980484331) (lf 136902151184553) (lf 136902151184553))) (node (node (lf 46732801155093) (lf 13624729795) (lf 140203773386943) (lf 46732801155093)) (node (lf 125905424130211) (lf 972895731106496662) (lf 102265856147496) (lf 125905424130211)) (node (lf 12148170915) (lf 15772442787) (lf 14630469716) (lf 12148170915)) (node (lf 846779546229620890) (lf 69826438324327) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 7896026205551489900678) (lf 127008023109831) (lf 1187973) (lf 7896026205551489900678)) (node (lf 8486322024707362447494) (lf 5973286937) (lf 119858847760436) (lf 8486322024707362447494)) (node (lf 828761849185206420) (lf 57181517430822) (lf 139652607492186) (lf 828761849185206420)) (node (lf 139101174472877) (lf 17248936173) (lf 139101174472877) (lf 139101174472877))))))
set_option maxRecDepth 524288 in
private def p1080711 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1a142008697045a088410682d704461a54237868508020b5c10680df07e204ec110822d0d2e088c271846f0d0a100416b820d01be0fc409d8221045a1a5c111843101be08842378241032a06640ce84430606132a120c0ed0cad088e1d385410a3216042738201833216c206fc68508021704106808705ae11bc0228349044608bc05c846104020904162828305c20c0c30480df07220e9c2a085190b0213541fe84e687230b5c237808701be03fc20e841908021a1402283490c3a11040ca81c507220f3c1eb84950a3216042a984d509ce047c2ce80ed004a0e5c06d80dd0209037e20c83ad088206ec24285010b3a0f3c06f83708c1311bc0438609075a11040dd842f09f518262008685008a0d2416b80b904820b1414182e1060608bc111820d085e14ec2b18513099e13941fec1a70b610e462d5841704060562120c46f069211841ee80b9045e1a1420085c105ae19cc17182770c120a0c131841f072216ac0b9816f0d1211041c783ad0d3209021c8c3dd079e0ff422081bb04820e4434cc37b0d2b10bc2b144e3885e144a218c42f09c909062c0855309ce0e5c1bd408785ae10042378685059e05b4043833f0586119423084e30b820fc4022822f017219ca043c16d08de10c41208009001611f425983a7079e110422685ab015618dc04381f5065a1a2415080e7020e105a120c4010d0a11bc2f384010d0a170412042d788021a1423783e90cea17f41d1846306920b5c1c585ff804217fa305c3f10452118a200c3470b79090604384010b55021e04383f107de0f8c342846f059e182c120833f05860c9c23284e3008a02d405c831d05c6097c14b42418c1602ac12080350659090630580ab010e0fc41f7816d0d0a081c1208349008a10cc2564689874e0dda120c46f0d0a0fbc1f884650482088c2208045074e1a4a305c685089210d42d483cf0c1510061e786908403100434440878d0a11bc2308463068e0d241008695088210fc1728303010e06d4118813b0d2f103c20a83d50581021e0ca816d038a08b402284a909561284256849f004a030c02f80868d2b0e9c3484693896610bc256469188661a3e21885608d130b04150844c840308840ff82010486011423e85a3006e113415084128d0f12dc02246738ce60b8a132c3170632099414b467b84b20a5a305c6890d1a182c218867a8c1711442d4860b085e1a1a305c4950c161402346c585085e15a2345c279066a0b42344c46b08de1652343c5a908a213ec247860a8cf7161424a846b0b5211442d182050a0210cc2b044c78cf6131a342c4c30cce1312341c46f087d075e0eb841e8d03058c20f467f818608fa33ec4790bf10ec61d8831c8cf710942614679869e197a33bc2fd086d19d623583e908c119ce141800f0022098c338c16b083d19be0f982308cdb0cdc22d466b82ba107a334c161083d199e1e7804d009611cc1d384168ccb0cdc22b43a1869e038c1d083728cc7084422c4661873a0dba32fc15b083d19761ef84568c63085422d446d88da18c232dc00f012a192a32cc15d03b5195e10681848cab030c17f834c8c330c0c30c465384d20b32262c42f09891946006800f06c1193e061834c8c9b06ec220464b852e0c72324c2110be9191e13c83df06f5191619c84568c870f7c1be4641874611cc220463f88e6113231ec3330699062603681888c7709e4168427384b20a6413945e58402179231cc2a3053e0dba315c3ed01ea0e1a13fc27f0c5518de152826c8c6b0b1413e8635070a0b8c1f683eb00f2011231ac01104fa0e141c483ed01f518ce1f6841489c7007c01182e3095d0e4e1c983d907b6138a1ccc38f0032006c24683970732125c24a8555869e0dca274c39307ae0f54271c5ad006e08042284393889a113c0ff85ac87230e442aa839909d10e461c8839309c516b619485ac8c63087c232462f873618b60d484368c570fac1c24629826200da313c21308b118960de84408c4703ac0c746218606111230fc213030918761f185c88c37084c2fa4619837a110a30bc21308b5185607183a906e1184e108845a8c230f5c307c203089d182e10282030c1518361a8841e8c170f5401b41e782ba079c0bd460984ae0a0a303c1b1088918160f984528c070f4401b45a387aa168a300c27906fd179e23185e708c917fe0a280448bfb0e8c21f45fb8362110a2fcc1b9088517de199845a8beb0ce422d45f383e6076a2f8c15b036206322f7c3db006d17b619982dc8bd7055c12a45e985260c72086c1bf02ae04322f3c34907e201122f2c1ff006d178e0ad81ad031d17860dd8444850f09dc14345df867e0b8a2eec1b30881176e0d984428bb30f1422745d7837211e422045d582b606c40c745d3854a00da14ec29b053917461b98371054e0f4c01b45cf86e60dc4153826c8b970aec2e545cd82320eea2e5c1490089172623784608b8f03b41be429d853a11322e2c46b08c9170e08881dc8b8308ac11480448b7f0d6c20f45bd88d616ee1f784608b7311ac23045b788d6118a2dac095062d16ce03681868b6303b40c245af80da0b4a2d6c327006d16ae235844e8b5311ac22645a786ba0a4c1dc45a588d211822d1c3d7006d0f361e683cb006d168610a84588b3f097412c83b28b3b0b14163801285db167417b82ed0ab916762b382e70ae5166e21184250ac1) (ReplayFast.packedGroup 6 0x6ca10cc21908e21192017c08b005600bc224833083671074002802f0b92187423283f107de0a5c022816f816a0c72058c42d0945022e247800100060014045842b0935022e058808b08ea0e04228408b8162022c24e8491000a000c000816f0323031c251416f8672057435240c78866123a058c491011612740b184890162192424540b188ea1774045849d091e124419c82e7015f123421780050006000424a839f0c76129a045c02d005611a422880af02b6058c103846d0366087c2ed8463057a0c1405880710116011409e82528163005c00a8191011a051c0638044815f11a4228848f000a000c00080af02ba10cc25140af870200ac0028003000219bc0b780af0162127a1c0c003000207f40f6816a816319bc2448487000a000c000863503fa122c107819b016216cc0098333000a000c000833f08fa123c24683210ca902c6243866f0c6a07f42458489041e11a4220841d000a000c00085a508ca05241188041017202c400982e3070209c2058c19b0b6502be2348443002e005400080af06061a6404680b101911bc62178494815f16942328149046202e4057808c87930f241e380368ddf080c10280368ba7113c2268203040a174a314c44f089a0dc405586288ddb09e41bfc39706fd1bae13c806c8dd3076c09381e08c1319640ef81410c111b9e07183708dcb02cc03d46b388f21aca371c0090016007a2f7c3d90bdd1b861d184448dbf184c27b460386a2180c1a8837506e2100c2cf826c8dbb0e7c22240b7816e0c5236dc3bd06dd1b661ba84b507711af616586bc816f02dc18d46d7878a114a36ac3c506e91aee16186ba83cb079433f44bf897e001c005800909450c8e19283228da7002424946d1801212c2367c2c306061aea366c451089e0f6c2d646cb86a20dc22f6c18708b601ac2f646c984da0dd2363c54b041e148a353c3030d4d0b4e19c82d28d8b002c00380208d870d3c1ce8370846b11442268235062d1b061e6844e8d7f0ad433d46bd82ca107a35dc07305b918e631c80ca8d7301cc0c646b7874e10fa35ac0ed0c851ace1d385dc8d630b9c175854c8d5f0e9c1b846ad8382111a355c2bb05011aa61a7839f07091a9e0db8442877f0efc22644e18ade0cd42bc44dd836e11020d1c4e10352068c26e44e189c2069427b457f8afe0cdc19c856c8aff15dc19a857e896f03d41c643bb80860ad41dd84b7023502ee011801f05bd01fe05d807e8d4b0bcc352450f8422085428742f388b618c417946a58a4a185c28642a380320a8a351c03f06951a8600c801702fd1a7e1af815f083d1a7601e803906951a6e20184050765135e26b82fd0602133226bc4d705fe155a34cc0bb0101011e0be818302be03a2014c047005119be000800302d5196e03b818c8c6f00cc04b46358032005c0c144bb804600841c644b5819e12d225cc17f02fa04c407444b7876604a41dd44b5824a039a100c20f040112ce1ac863485d30ba431d40138922004a256c48f095912a624584a8894b121c252449b893612e2258c499096d12be24e84ba8957123425544a3890a128a24fc481093d129e24b84b48943125425944938906128223fc489094d11f624984b0808b11fc022401d802a0072014c0150051009e00a8026808b11f4022400b80160112004c0090089001e0038044802712bc00944ad895a004a254c4a9002512962528012897312e400944b7896e004a25dc4bb002512ae25580128947128c009449f893e004a25ac4b5002512ce25980128943128400944a7894e004a258c4b1002500ee01d8012807300e400940238046004a010c0210025007600e8012807b00f4009401f803e004a2e6c35f0b9918d6005863487fb008c1fe462b8596196a274c47709d117ce1a8866e8bcf05742f942c186b618aa0f3c4750bcd037e0dc81e6809b013406f4285803618da140c02305010a0e011828484e3008c1414159803609c2014c01d0051032e02682c080cf005c033404b80960562024c0490195009e00e80268b97008c2e5407b803e01ea03fc01f00fd01f600f807c81ff008407f40fb804203ea040c01f010109b600d826c8193012406441018042040207ec02101f909be00d826e84eb006c13a40e9803203a2073c01901cd01a600b80688cf70a6433d4273803609ca34bc351078e0dc20d0c0c3034208fa34ac0ab0662082e01a820a8d270efc22742b1881e0ac420b468585c61572339c4210ad119be1e383b305320dba32bc0b703b50f0e1e083c3006d1826094811c8c070a941ba437b84f20dea19dc33b05a10c8e191855e8b3b06fc2ce45e783da113a034c051013601a206ac0d501a607622e7c41b06a20d5408e81d88b8307740b3811c8b430b0c20f459d88f2138e1d6844089ab0eac22044cb87a6180a218c0f3031510062d0845905e708442874235862a04d404e829d006d08ce11a803f046501b603682f305a90ff614082ad057610421c8c033006a081a1bec0bd046d0b860bf817b014e019a16bc5cf0547006c1b940df85460b02043c08701be007c01080390076128c2ea82d705c216ac1e7869285c307f433742d785ae037c25a801f0042021c25185d5094a11bc11184a101da12ac1cb846307ba0df2120c20f0309088e1d6864c81bf1004342846f0bce1004237868501be0fc409d8697075a037c09d83f108de)) (q (ReplayFast.packedGroup 6 0x199e1c386ab0711124e190857a890f124c24340a78926029a246c49309190816249820482bf124c0af400189260002236c49308d90f3624983cc8793124c1e443c389260f0a1ccc493073108d62498234872b124c1ca400989260022003c493000d002e249800a85ab124c16a42a389260a8a259c49309650a1e2498286847f124c11f423d892608f210fc493043d073624981cc835b124c0d640278926009a2e5c4930b9500de24980368133077c0ec80b501310e2e24981a7000e002c00480230715196e1a98355096104ce249846d089e04cc0c046578926002c368465589260d0c1a286868c9f124c07186e706e60a9c053448b8926122a324c49300161b4a2efc493031e0e242ef838680ab027c02a44a3817a195a05fc3b90766050c08d407d80fa02fa23fc4930012001c005847e834b124c0d2844c86ff03b41bf40b382d2059c25140558166015231ac39d070d18a604881de8c470f7c282414d829a104a301c0b900b917fe14d82968bdf0c7418a809f012d17b6018833080ab015404b44498926001c22440f181e2062a1fcc22d07f2118a2f2c4930012002c003849a8bbf02e42e54147828e069e24981a6865f059432d432b865600cc19745db877a180a180c3010c9d0eee15e83ba896f0f7c22c448986b612da138c35f0911035e15982708107035c0414185819e06122e9c0550dc90e4e2498009000e002c25342f78926001c005800905c10b4e24985fe834f00241c941058ad216641698574810b0bdc21b4025801a038414a401b8186069c0128085003604122e8c0fb071116d60b3841e8b6703b437645ad88ee113a2d2c2810711168e0ad8073035e063a27cc15b052a1274006800289d30e9c2eb44e388f21ab2265c1c309c5132606780e8898f0b0c2ef44c585861a02169c2e705a509c612f827089870b1c20f44c18592107a25ec2cb0b6912ee1498314893b05fc02782948933098c13844938926131a24bc09503bd0bc6178863a892b189418244938986131421586670991124604a831a891f0eb40da8440831b143429b86b50a61000e0c780030319122608c83b8814f05fc0bd80a7091112360ae817b091707bc0f8803682bf057c1aa817f02f60dc41b980a7054e122609a8036890f0aa40558036890b07d4227420588a211340fb8286834b0694102845089071304004800700161292240c35306aa12920abc47702ae105a23ec4bd0012002c003849e88e313e431d84fc800300042e9446d80021bba224c0010dc50f3600085ee879300041e443c380021b021ccc0010c5108d60008234872b0004366439380021b1201dc00100750e06000869c8073000401c401f8002007a01ec0010079008600080208177000405d40238002008a170c00109750b5600084ca854700041e1429580020b82143c0010b4508fe0008392847b00042f2421f800213a20e6c0010b5906b600085d0806f000401b41a580020f320c8c2990529020e0938082830f027404b4185824a046a0a5c4b1020710942564099813e0262063c195086d02c60be8181037603a2047c35707ee0112015c0fd028e040a00dc06b0c4500060008495085e123a00cc27905a9005e2378440802b0af41d9400588ce100c232400180360064047849900020f3c3444003828a03f2000c0010006001424d808f093202c400a802b002e00640d8817e811f123400280030002031c24981910cee00ac0ca81a5011d031e0018001000a094c00a802b002e00640d6817e81170d4436a4015818e1214045848b090e00ac00b80050006000400c8015041e11fc0c081f3093610ac2474015802a031c242802b032a1a82017c4730bf9005606384850116122c0158017000a000c0008019002a12640bf8181037a078c33f849e802b121c0c38185018e1214045848b0056005c00c818103c608fc11e802f002a10da09fc4330959042619b8616820704fc1da4015829603ac00a8019071e040c08484828323006c00c838f072a087a045c00100060014045849b039a0642045c0050006000405880050006000404584210961094e21384a2843f155424b408b8056005c00c808a839b00ac00b801903fa0602047c6a10909022e0dc817e8107073408d4045822e0ed2017c0c100d6005c00a82e50106023c240402b800a000c000802b0962106c00d80190842108c24d8495079e0dd2016c27105c500ae01780c7090a05740ad8489090e022c31a802b043e083410a849d08c611941f883ef06920112015c02d005611cc23c8208843f022c063848502b6121c017800500060004220844304460e8c1818493094e127c0d9c19d0b61022e045848d091e106c21e82a3092a09a400280030002031c24281bb092606f424f802507320b940ad848702ba12240dc848b041e06542d88497050e106c1c280af87120fb407d408b818e12140ad848702ba12240dc848b041e001400180010376124c0ca808b074616c4253408b805e10fc063848502b6121c0ae84890372122c1078195083a11bc2f6849c805f106c00d80050006000400c808b005e126c10f80af0886112c24783750de102be10f84910002000c002802f09360b9424781b308e602bc220421f892200040018005005e126c239848f0836087c21e82a30de1087e24782e7036602bc21f41b3800a000c000833306720cd424e847d08de) (q (ReplayFast.packedGroup 6 0x11741a1800b0b0a0c42178c0130a12003c16482f08c8f1594323856a859b017c166467b88421a32323c4b70ac517de05480ab030108ee020823a8a130a1400944a788ee126622f856688ef109c21284fa88bf10cc28341af835e1b92211c2bd00150c460a486aa8477010c11d42f184b201620e9c4230b0610a42ca41d1808202d433d831c8397004c0a2c2a504e9040e236867080b30c7404f80b5012d004e0e580bd0206004c0e983650dfe07440a2820d08f60bc415e800b00b107460e983650206004c0e5845f05e20ed418881d10c19072e081801308f6072a1dbc48b03010bc61d983b70832075418d41cb862a0c6420c81d50771016600380588207004c23b83650dfe05140e580bd0776002c08141cb802611dc1b281450932040a0b5c0b500720b2c18b410388f609b401a80be80b317dc257401383a60e9c0a281d306da01641788709041a040c009816b06660ad437c84a7059209ac18d81d50396024401b8155026d129e22d84ae892312f437c83148027040c384801304710bc6021814102761c1433d8245063600ec0e5809104d61bba15ac007056a0912009c36502d60ccc1578365098a11ec12284b1073a004a157c1630981091616584908027004c25582f1094d05ae25e86f9062a0b240a541038e1208a40b583430caa002c003810282d708a438484bd0df21c4c00581030cad016602c86f302d508ce2c885570b16191c2b9416b83a60e9c0b5421b8b2614842c686b509dd07e60fc8569086614220fcc42d085613ea0d5c2e305b60c0c2e9416b850605ac38481ab0476010c33d81450e0a052402c81d306da07e410d85850491086e0c186f706350636297818d09bd06ae0e983a700b2074c1b682330506056c10d81ab02f60af41578243048a104a119c0590e12074c1b681450dea107416482cb04661c0612984b08deb074c1b281450e0d11ee14c825904d908ce37a81ab05321b9437b831882d701640e9814504420d9411982c9059605ac24d42338e121c1c1a1800b000e17940b5c42b0959016638481d306ca051402c8233046e010c382867b02d611ec229831b013a025c0b285a106951bbe09b803688f7074c1d3847a8ce71c042ca447b80b21c2411b813b0292010c1184421884a19ca118c58508f505ae3848059046e010c33d81450e0a0c5202cc1d3074e1bbc0e9836508be1c241a185850cf6117422681450e1a107c18d8059046205ac11685e508421952118c3650cbe1aac118470d85920b2c0a54709808219ec37d46ef828a1bbc38482c905961c1401c82308e130c5c18a80b50cf6010c11846ef83a60d940a2822f0e0e0b2416586f90ddd1c1e20f8317062a016437cc67b04b200f2372c15b02fd188e31185028c6f164c1ef858c8b0b0a7c06540bb81760e02139c01f0005074e23b827302b20b2412e831b03a6107a23bc2730df61b940a287070b0a1be411b87150c6e1c4418a82bd08ee1c3412184548df309cc37d87130c6e1c2418c458584e61bec2c286f90e2b09cc18d831905920b0c16583808b0b09cc38986370b091c4e1a183150e230b24165803c8b0b161400580070bca1c3e21484a08c6f002c003863704dd1c3623b8412830f061c229470b884a160a384c45d08991c1e01f8273028a1c1437c831a8def014437b470585920b2c01d47038b0e10bc2b54701884a15a237cc15904ea003c31b46e5853e09d20fcc13b029207e4122829f08251a1e22d859685071b94210842d0a0d051614180110df21a1c1aa836d028a002404980bd063219ec147826c828b059c0a2811501b51be614186f88dff05240a083b48dfb1084378c42b0acd1a36378859689a3134434646f980220564136835506da00cc14c86f90df702f405a83188df3003400482d3012e050418d841d01b51bde04d8096823f00c408f428380220a0c145826c85071a1c1d382828deb07e40d5817a8ddf1bd418c428380820a0c37b8011001a08341368033012e0c6419986ee8def0a0c0208011001a161437ac097006609b2379c453048a11322c2c3430631108e21084230b090926124824708251bc62c884b70b150a0e00882830ddb0e9c0ac42838d0e1bb414183330de1068e0d184368de30834377c45b0da7165c1c1c4250ad50a0e34386ed041a0e0c369828307ba11642cb84210b311bb61a183ef0da60a0a372c595084e142223dc47b08251b8e2cc83390ae91b562b582e70aed1b4e1aa81670b411b4619c85728d9b0d6c2da468780220562268c42908561582177c4d105ce0bbc26744d18aba0be4268438387060a2c34343838632072c229428386da0d540b3801104da0a6414f8319057e0754141838301b51b1614f826c8c5305741da83c1054612ee245862889330b2425d42df88320d3c16f82dd0572126210ec0090439119e1f984668d83106c0bf41c780de071a2dbc3f10b6d19de117807503250bee2b582fb0ab50e6e1cd86768d5b051c1c446ab8276104a10ec007001612ba10dc21d05a6056c0d5821b0892063a097c415081a04bc02546a18016001c004801281d30a54033803101d1102e1568280880b03840bf42fb85f610da08dc3b70766036408d41fb8816101409b41f983f607e401b469d862e0c54048828f006d1a66228844d03d70f5423641e983d607a401b468788a607de0fb867f83ea00da337c46b0409) (ReplayFast.packedGroup 6 0x13ac28e82010a8909261db83cf010a158205dc0bb05d9062e1db83cf010a087c009818b084e09220c5c3cf06a20dd40c5844d072a04c40e640bb85ca0b0c33d83b505be0d4c1aa80770175083e0ad837502fe0d4c1aa820e876b0b9435d84d6833f08540cf85b086d7056c161865f06a60d541b3820f0d81004e1b58012856b0ad425e41a3868616ea042c015076e02141a883750706060c0c5c3510752100c25a83b48307060c22640c7844e08940044085876e0e3c1d4821f010a0eec1aa835308360edc10f83a9071e031c32d80950316068c2f3418b8b2213b42c586b50a3e190c075818b0347083434640c787760d9c20d83b7071e068c0f9817b05e2031a0d1c3b7043e0ea40d143bb87760edc2cb801506ea0e0c21143bb87520e3c1dd858b0b2213b41ef86b50a3e1314368845687770ea41db801506ea0e0c10f81a3871e0bc40d143af82d2125a1c1c60501ca0732090c15d012a048425e430b812a12f40ed831d01560afe14d833084eb001c32b404587ce01120fdc0d705c500b600584490059053614883e50765051601a85ec82830d4c1aa803b0b9d049e05b82e282430c7414d848b020719640ef8141023902de1a98355003d025e164800b01260c7200ac0b7054a09d41ce80138026051405b4013816e053400a8013000a02dc18582bf07760db40088259039a003c19482c9002a0c7404b803f043e040c2ed85a7024e113a081c36d06ca0484081865f08ee1222081c2a50ce2040c0fd800086170afc1dd82590592005405b82a506150afe1b68015016e0a9423d826d0592095c18e809f012600dc1c181f5072a102420182bf03f50e0e05b82a508f6005413682c906150c4e27280ed0a250c362168504857f044415f42fd824e0ee20f4c1e903b909be293863b0a5d08ce34884fb085e140200ac015016e053615283a704e9005605b82a504ea00540a68013016e0c3c1db81cd04de08cc0c3825d06660e7410f82fd0396165a17ec39d076e087c1378015002602dc18781cd0466061c12e8333039605341c1425d83ea170a119c14d016e0edc0e68015061e004c119414d816e0edc0e6826f06860d14235858500160fc40a6423384a60bb41c783a9073a087c11984a7091108ce0fa865904650056137825d016e0c342cf801502860f7400583450666115c369426f850a02da0c3c33d0682002a05bc0b70c7e02dc0a5c3a709a102de0a582590592003c13783b7063602dc0c342f1884a0bf42a641898a26062426740858b2e15ac2a584f1035202120e5c1cb08ad09be0a5825905920c6c04883b704de1814141c59b093109be135867f08a5094e178859b085e159a0ebc5450c2e14720e7c46f0c15052e376814a82b3075c1dc414b802617d40ac8253039e19cc0a5826f053212c20e7c271062616d20a5c6f3075e0564339814b0dae0a0a0a5c36502b2052c2fa8673039e0a640fb8282839f0c6c0e783b88b6b059c35542538ce6056434e828282b3094c0ac44b1848a1c02129c14b0bea0d942da85f50296124435f8245096219cc12946c78126078234ec14b0bea1b1c34e46f3873a0562377c169083d1b1e0fa8452829705641d3814b02b11ac62a182130a35052e1ce867305060b2c0a585f50ce611ec1c782710b520b0c119c4770466165a355c11903c119ce1428159074e19ca351c51308561482343c599085615aa33dc2c30cbd19ce2fa8605076d191602186a2841f083c001421b84361662318c2010a41139e273854104021462311c15b03621b9420f80d1097117d60ac83bb874e0eea2a7c6b10a9e0bd42ae4509830205ec0de8066894f142431684a68ae3080428f4509884a14ea1ddc2850775129e21284e4877705641ce83bb094e0edc28485970ac3087c12445098776129c28483b6884f109c27a84f70c46198a284c21f07061094294853b0422191a253c159076e11341b2847b0d35122612485968847109c28541cb88b6072c1ef842288bb1b1c29b44238a5e08442a1434b8da2165a11fc34b0cc608fa00ac29100290eee2d483b78dfa19ca0e3c1c70a250e3617b848905c1083e027801e838f083c29d41438766050c1dc41938a5e18c428d418b8326062c0e3801e8697152c322853c862315c40e585f4855f14b41088540849314cc2a382110d19072e29882110a89016600380968027142402c82c903aa07440e5836d002609240e681f5026e097410f85ab055e08e209bc141027604da124c1cb00260a9402c836d066202a412481f886170c7404f833083ab097412c82c907721bfc2cf81d5063a02f421142f18e16158215fc2bf001509be1d4826e849b08e40e8c0bd03a109260ae83b6830707340fa839480b3004c0e5836503061bfc284801100b20eec05e800a847f191429540598592003c14980588307072c1d38182847711d411f42378ad608c6219850a83070c440e5850900220bc405e801306da0a9411d8183046207341a58043046e048411f823d049a04da118c20d0cf5060e18881cb0a120bc405e801306660db4152820d067a002c0a0813b0306073409b846d08ee1a1a0c1c2830026072c28482a505e20cc405580a9017a0cf4005813b02921614188836d03060924118423b8622072c284825700260bc41b2838d094e02f4185867904760d2a1c6c0bd067a0b4c005814907190c4628482f1017a)))) (q (q (ReplayFast.packedGroup 6 0x7ae01f8093062e0c7414d8695028a0cc40ef80a902de07ac14b8011023907ae14981190071064e0cc861e820b0eac37340bb820a02ec2b9834b0ace086c2c540db81c6036a05dc1050176141c0c98595038b11ac30881cd03d616a20c9c1050de106461a886da820b02ec08280170666064428181c50b1e064c258858d0d660c420e2c343068a08541c941918322087c27484d08323005c27e820f09f5041605d81050a06158c258842b0b190416082852b0322005a082c0bb020a0712107c33305ce11c2082c0170666083c08284b106d6142a082c64506fa07e411085f100d610ac0824221866610ac1798598841f083c25880550465083e00b8345068607e4107842f08de088c0cd83a709cd083e1078449034e17520e2c017066602ec29d84fb02da005c1a28343038e11bc0f28223045a0bb205dc1c50ace15cc05d858b0666086e1748556842b08840f241c7800e002c0e3420f845a0796237846283a3001c00580090955071e00484ac838b10cc21685690d1e01561d38054832b11cc26541918a520b9c199826e82db184c2b5404d881e013420a40bb82da005c05d856682d700340b5416582ca19da0b7c095061505ae0b2820e820705740814133806a04ca0afc15d0c11054e05e816a824f1064093414f85d61a2a059c15d0165053612c8190826b04d4243412f878a1b2a05dc01708bd02761de814c810b0d441e2836f038e0dc202cc351078a02ec1b84017802e0b34239805901960efa02cc01708e60b3402c82c3019608d202ac473072a0f3c02a844d06a60734098812d0d121b1420b4059802e11cc166808509ba0162042c01708e60b3404280cb043e11cc226823508a20a1c1ea82c9013a110418c8265038605bc02182ab025d032e1938329039a0a1c227812d0195021600b821f096211cc16680850586110411a81c5064e0ca40e68153050e032e20b82b10195021600b82cd00b311cc1da4055845e0f3c1cc4017802e01540dc81f880ab005c02c805500b21344166801703f206ec0d881d1021e02142c6855904360e5c2774085859a13440fc8017036201640e8810f029e06f40ca80850429053e0a78524810b02142a584db08ba079202ac43b00a9043e230846503460fc42024017859a110423c801703f2134416681d1021e08fa0a7c5310a6e14bc2868213096d043e16684d103f2005c0e8842b021d021601380ff010a143c25b410f8a52158c29d856b094e198a00bc2cd002d042e070815e80b30b3402c85d703f10406003813e81ff038c0dd80db82be043c085814f0201016607f85350a920adc07f84d103f2172423783f107de016406d85e4856f1664371861281ff03fc10ac42b0ac503fe16684d103f2074407f842b042a15aa0e8c351077a0dbc1b8847b01ca038405f419b8d0611bc24a40ff88560b340cd80ff08de13720e3c47b030b050c0c283b881ff03fc294419b859a14a408f82b708de070c220411f838e144c29d84cf0336128207fc46f08ca08341668441032a10ac25040db88de119416684410b920fbc1f8861d044603fc0e88419083a0b2c164803901c206b408f80da83a302d40e88317063a0a6c14b8353083e05c41b944a18a760794267440983621102202c2c3081200b204dc42d0a15019e028809b00cd0ed6182843e80d301a40464363895a10bc25042cd800a0e9c1da420f80ee000a012c395045e11b2009c3ab002606c40ad836305960b24139815b01c20094202820f00ca0f32134c26905990ed61198005076a12c62398611039a1a620f5c1eb08a10d8e1d581b106c6197a214c2c3062e0c5406b81aa86c70d9c1b1820e862310a42c040558586015416e423f8a6a166431b86630a91085618883df047d06ce10a81b2856f14ec15b852880ab0b6c06b8054894f15941ef856a880314d427786310a910ed60a5800485db14ec15bc51304021392117c3d90801015618a8055063905be15b8296810b0ed42c44059845e1192002c253000a02140b783b6800b01642c58085000a0cfc1768573066618ec2ab44998ae2162a0b7c3cf02dd0926115803903070b2c124416f88d6060a0a6c351029901661298085076e0f3c2d485ab039a080c23b400584a6004c04283b7079e11ac20185a90b5616f40e68327065204b409880cb06ea104c20c835307e2001402c829702dd125e14d831c891311ac3378485839a0f5c242440388d6100a231c3f108c510de0a28120884f160431d856e80b30164005864a884708b4231422f87e208bc2f24409817202d40fd831c88070f8c23043b1883202541d883ae88030c9c22643c18cc614ca051c0a1014605f2138c3c104e10afe18e80a9057d0eee32886ee810b0214129436b8dbe13d2138c28f04e10c2e0b4830b0c06001a17dc15d097600da124c1690615072e113822504e9044e0ae848b022506360038648831711b4229411383b607640488113006d049609284c8810b0edc10f8085031a165a05dc0bb031506361d484f10a9606a41c782fa831703940e686d6817704c41e2835101c211b414780be810b0edc00983cf010a062c05d835106ea039407081cd017e1b5c147846c8177062c1db83cf010a087c1d4838f049210942b1818d0176072c1ef856483970e3c1d4821f077610dc0ca836b0396198c19c853c8777137c3168524831b063420083df076b) (q (ReplayFast.packedGroup 6 0x96110818300260e8c03e802500860fac039838504f60ab401e816701de034c06a81e10122019c23c8415049e1102033c3a300ce0ff416a84d080fb0d641ad834f0e1e126a012c2210306004c1d180d108f2005c0b382c10012024c0ed85dd08820704128807c802f11e4110818300260e8c00b80210592023c0a28025001605441f6804c81a3004c1d180970022059c160800901260784065c0d30b49025e110818300260e8c00b80210592023c065825f012e0c741f68091070e0cc409c82a905421042010c02100460e22047c315062e024c03a825f0045005e0c18017011e0f8415182f705c2024438285e8819708840a2801307460e241c2802107da051c164811d012619ac34a81dc803f002c004801e818f0d641ad801e811f060c00b808f0016002401186ad071902861c380f501a61b1c1c540758712051c1c24073870e0aec1c440678096048c09681d880ab028412a4017802e024c0c185b50071005e01f80410459004e0098017067e11bc0874017802e087c2688017043e13a40fc404588fe120c10e818d08fa06cc1c9402d838e10cc25f401f8046007c1714025808200fc0498039012e047414d81e8802f00b411a84b1004a005c19986a50d0d00b611a84b10026009400b8341067a00b4268815b03620e9c085844505b2000a016c3ad0bc20b640a9402580aa004c16182210282057420f806700e60094022856b0a96166426d8703064a03c4061863d00590116110802500e6004c02a814100ce0b0c0ae841f008a031c00982c30776019c0ae841f044210a406b814500ea0d8406880d9052a0bec21d843d0552026e150807b882e103409e804a80eb099c131809a808b031c016c35506a6004c09b8023024d009600980550282019c022802506661c0c065802d00f501ce009814104420c0c0de814b0889019e161815d083e01cc0d8816b09f2034408983530c4604940338074828308840fc411586a60d5425640cb8a76185c289409b858606ac18e402d8c2e032a012c15d042a0b0c34f841f004a086c01d80390059015602a809a819710bc28c409b875a134423980ca80f710bc2a0405d88e6123a02ac3ad0026015402e817900f6166404d802701fd031e19980c70d62116a03dc013075a05e402a805d004e03fc03d8503085a163203dc013075a05e402a805d004e03fc03d40f181e2153417c84cc81e30bd417f84ce81af0b0c06b407b8026011403d40d785b60b7406b8114808b0b0c1a8826f077a11ec0228159063a0c6c0c3828480f7031c199807a818f19740eb407b80aa004c1618429028a1a54063820d0306050403d841f05c607ec0b38023063a095c04882d506dd031e22c84b7061a18da02ec2c302c606d426280f106a60d54089809500ee0cbc02e8227018e0ad419e82be831f06f43104179838618820bbc3ab01fd054e2f182d30be104de00982c3086e10a205bc6b50a2501ee2e980b700f6107c01f80b90b81048608e81dc823306d426a4117863a17fc18b40f182c6089407841158ba60c72063c16900ee089411381a7031d01ce0b186cf00e606dc35c833d018e000a089c01f0042063a009c1130026087c2684113802613a4009823b03f1027631c84168027004c11a84b10aea10ac2ae407f88de088a03ac17903bd018e0ae835f0232018c31483e50012024c0ef82710915009604a84190762009418e4013846a004c25884d080df089c03a85f080c70f9c08b8628804b0a3c2454013846a004c1d3819a802b0d141244013886a02ec11a801302ba00541d3802500de0bbc04e806308320d4c1aa8113012a01fc37483d301ca05140f78153026e0ad2089c35506a61204257849f067216ba03fc15d0242025403f810302ee0172031c15d02de018c00880e1035a00cc2fb81f101220bec32c81150472010414b86fa80c705bc031811282df00c407281ac8227122c01b80910205027603783a7060a1112031c3d106de02741e8806280df10d405d823502220f441d381bd02160054012806f0b1e148c04e837701c613c42d9855a813b0a6413582a5048a12ba037c235074e06f400a8025088a0b9419c806f013a186c2a1409d8672186c31d853880df146c31d851080c70dbc14c826b054a0914252861b095100961d38435017606c42228305074e06c4085802506a610640ae806301c601bc001406382220f441d381b1021606bc3448061054a0e042484025836205740bd86810d7a000c164801e802b10d405d8235002605741a88015074e027413783bd008a0dc407080e5004a044c245803703aa08e425180390596018c0b74025851e09ac1528245095200942524111837a04420bdc3ab0376193a088c15d091612340be80e500ca00da012c61b095d00561a881b10d7a08541d383bd02161b9c139401382ba00940f9822f002a004c0bd844b064e0ca40e683830a1212341658095075e10e42f38111049a0dda0bdc1f30c0a0f341ec83db01220bec2f3815f022a08e405e804104c9004e00a81f302ba06c4009810b02f60e0c1e6809102bd00561a883c507060dd400a8370840b1ba408e40cb81960812148c43309ed01be03780b684df0e9c0c8423f868a08ac2324235846a08ca117c469072a08bc0fb423580aa07e2116c293012d088623984850409086e14883e5042a173401e421586ba1302107c65d0b25) (ReplayFast.packedGroup 6 0xd241a38006805b0d441e2844d06de0a941cc402382ba07cc0ef8103006200d4094832d0c090036239800d002a008a006c1f3089e1144154801d02ba003401683c3006e057c0288132805b00c405480b0804707cc2278451055200740ae8099025200dc05c80a9019e02c200ec15d03e6113c22885d9079a0f6c04f85f701c2040a005c3370c2500261e283510db1001e0058009000e12b400e842504e900760058009000e0d8c004800b000e12b40118075008a01a425f83a7003a00b407f807108561792038c3a708e60f3c036826d053e00d403d406d86ee11040ba844e808b00240058007008a175c09f84be808b069c0058009000e0074036818d005a120c0228095072603b41c781d100e218043504071808a0e9c04384d0808b069c0058009000e0074036818d08f200b42418069097e06e40108071074e074403986a10c320114059807c80e70e4c1c780ed0c0101c603485d7097d01b61d6810c805b11240d385d5005901a6004800b0201010601081b1008101960fe83cf0b59014e09a80ab06ba0dd4152825905fa00da026c5410af2042428c4021801e0082024c599066e15f2020c03f001e12c41d185d700821504217853a80830104019c513006615aa020c041085e15e2020c42f0a3204242c3403f801e1342019c1090abd00a62a485210b3204242be40218c82134200bc517042614fa007c00f01c20e8c008834f05ad003e1a783a30042003c30381b102b6023c00b86a901a209f412b827b01f20c14014836f0126031416a401780d200841ff8070801f008401f827d004200fc12b83a100d20d3c1d1836f07fe034407d847308de09dc2eb800f0dc206f43228041002e012429080330ae9012621580d28083153c02480530a7a1454084856c807f0d3c1d180b501e60102007c06907460084182843b0a9e11bc239800f069e0e841b7804100520b541e883ff00ca044406880fb007e1914040808d01820134074857f069901a6010834f0746102432684410082095c130855502e2107a029c33b0a2e154403684d28093156c291857700da136a019c55900da1362010c34f074600840b0817b00f200cc204804108160a0402480fb00e50126034863280830d3c05780b4806701e41a783a3004205840bd816f0bae11cc20f805300ae00cc16a803706de0a7c02080f107d60fb414085d08083058430381b1060a05f4048806f041100ce1d1834f0066010405a83ff04da0dba020c47307460d3c0108161083e0b2c195807908de15fc02d805700a605ec2eb80410122012417780ad03e202f40bf81b10d461a940514091837a024405040bd865601240568175060a1b72051c57701aa136a020c07900820a0203ac0b507d601d203cc3a3069e0084163866880e30d3c1d1836f07da0fac373816f04ae09ac0058389005200dc07d86070362056c0518071060a12cc03c80bd0be101c603880f4818b01c406280f580ca0232079c22307fe1b9a078c387082201a407d40ef8926159a074c3230afa0c842b440df86ae0e940474043813a010c09e863908190276158809c81b311cc00040d783fa11d422740d5859e15fc2d740cb86a20f241ba80e501c202fc14d8036812f03941b8402587e2108a00fc025003e025c00940938016024a05cc5f70a1102d61a7839d0709007e1db80250b7a0edc06b80d5004a032c161801f016a03641db40b5858602e405a80c9098d007e003801e81b300942e240d7804a100a06ac3b701aa035c24480ba81af071423b40d5804a19d2065c0250196004c1fd85c881a30d3c31a40cb876e00941f885b8809b0b2412f85ee804b0d0c1a28025009a02540094075873e0d3c03a404d804a0d141a18655084a071a012c34307e2009400981e508de0e8c09d804c804b00940e283b6804b0cfc01280cb08ee02ea065c3b70452032c337402581a20e741a78343068a00942db83b681a714a408f856881a30a0c0e281d281970734187825c81930c74159825f022d031e1a7841e814300a4046409787d2172204ac3a30129024e1408074811f03cc0da85df086101f607484b8802b004c047809700820d141158093047e08642338469002a00441ad81670b7e078416180d305020e241cf84d0802b024c1158345007e010400a807d0592057418b80d1028a048204bc08f00260e8c23781cf034602561f4838a8123028c064408f8442004c047834f09a1023e00b833300260e8c04780c702ce0b040048341012602f40f080a101a60f741c4827708ae15dc36a82d0811f0ae415e838480fb08140f04069827a04e41c340638312157200bc0130442005c20c835b06ae01f404a84bd00c60c740a280430516025a031c095012212f200bc0130746005c063800d0022059c160806300820fac13f8073070a03bc07b80cd01a6102c01482390102037c23c84150496091c121844703be01a4182406380260e8c06381670022088400b8025042e024c04782c300c60a040b383a30712033406981df03e206b42684063818e005c110816700260e8c0128217011e0b0c04980630022034406581de81a31a5413280330415018e063822100c607e2063c0130746019c110866b03f1025e198811d01560eba048c4970c55023e33581ea80cf0b241658020804b01d416985cb070d005e00983a30442060c01282c3018e09fc3668017012d))) (q (ReplayFast.packedGroup 6 0xf3c03280e506da00c42cb83690a8e0384005851f00460734229818b02e609ac01c82cb018d008e0048425021215ea005c009084a165c33c806704b615ec01c805b0046002c2994007801210941e78065000203941b680310b2e0da407184ed06f2001c0ad8025002207342d08605017500460048425002100961b4836d01ca0f3c00b83e5004a01640a68184804b056c0f986050396076c1528072802f0f3c2f9859f050a062a003c5970a8e147c07681928003002421283cf000e0364000846b0b2e1b0c2c580650a8e11ec00b8371025e0d4c2c8828507be007e30283c0802f002421283cf000e0364000846b0b2e1b0c2c5800506ca1a6c008c57b00661642003c3cf0d860024212868906ee022c1ba858b071e0ea42c883550cb613b42ab80070b2e0f7c1bd86430ae603ac076851f0b4601dc18382de800f13b42c580650a8e0f3c2d4846b0b560074307846d0a660a84100851f004a03f4025816508260fbc0034009801210d423b842104a6004420d80170ad60f3c23585ab000205cc1ba4017801211dc008815b0a260574294841b0056158c21a8253084201c40cf84e480230024008843504a60bc42a683a909ca108423b80650c5e14ea008c009086a094c21083cf0022002421a8253084211dc00b802d06de00c42b5801f0a5218140e682a50abe00dc04f85e7041a19b200fc009084214ec23b843504a600b4018856b03920844042802b0c8d005e0088009086a094c2108477003e005c2b580318b5616a4235846d054a0a841bb80e300f5005e0158563001210d412983510aca0f7c29d842108ee00c43028016806300ac2b1856507be00fa00fc009086a094c1a881150832004429d842108ee00d401880e50406062c0c0806100a2013c267801f008215aa00fc01f0659010618f8301065a0ccc19c80c90d0900fe0048421039a19942af402f803a0f140d285d9000202ac065402d87b6025a015c009002214ec23b8421086a094c1a7807109ca06a41cd854c8023002421a825308ee019421040098ace0024008803f03f100462b38009074611cc320802b0b3a175c119834f079e0dbc1b8809d02aa093c073845500220a12015c0090ace190423983a3005608cc1a783cf013a010c1b8812b020e012a015c567001200bc23983a30c4a010404383048013159c009855f0ac600242b280530ac6002401580750a2600b40fc84d1074e111c34181b900ad00b6015807500de19f4015807500de00b42b183130a2601a4272823309f60e9c0cb84e300c501d62fd807480df00ac03780758d6e08ca037c53b005a139428981990ac60c4c00682410a5101a6015802d09ca158c0048565088610fc1c783a709a208cc04381b1016e15aa015c02b0026157c034805f010e15ac19b8563001215ac32e856480d300ac18184cf005a13942b1854d072e0b9400980090aca144c35a85c70ad60f7404381f909a203a4274853b01860d34199846080bf07e426883a7081100b601684d104660eb4239864c805b00b408c80130abe158c004856500a711bc2b58033866e1972016c563005a00cc0fc851300a61574004859d010e015e29d856b094e189a029c4cf0a9a1bac2894033805a06540fc402d875606ec06d83ab004e063c015c55d0a9a004c2af814f0ac5002601584d106a207e4004802d01ca03841de826f006609b401584d104b61832019c15d02c202fc12c8038805b00ac2688351077a1aba015c00908e600ac119846d0d2500ae1a883c50bb2113405580370262014c36440178cc614a2004c02b002e08cc01684730796113414e82a5001100b61d584730059005e01583cb002e004c2af800d01ae00cc02b84e500fe15ac19b86a480af00cc289802b0796035c29d800d0a52005c1008562806700ac1e580d7001a005c009855f006a00cc23483f9053a0f8c08d40338a7614a4005856a8057134401583a70d2d00ae26881f901c215341a883c7020a139400b856300660f7401583b3051a00e40b0841f009a015c2ae85d504f20dfc289405d866e0c22019c4d103f2038400b856306a20f1c08284e50a9a0e5c02e828d00720584019841e80bb03842b18351020a13941cb81850cd600ce026837b0ab9005e1ab803303f213441e3839f020a0dbc1b8829904d6038401c85f3030a050c00b83f5000e199c037806880670d5c1e58033073e17cc1b78371005a0f741fb83f305320a9423a856b07720174229853b010612d406f86270a2500ce1e58233001a035c294853b00ba0a3c14e855f08d200cc0b6405d8796035c29d800d0a520d5c1d983dd07e6198c2b5404d858e0b1401c403388d20cdc2b5401782d2130a00ac015065611cc00a832b001a01d400b8033075a0ed400a8195065500ce02e8087009a00cc29d404d810e0174148804d0c2e08da026c43309e5005e00a832b002e157c19b83350ad6021c2ae401786660054195801708c211940a4822b0b7a001a00bc015065600341188015065601d4006831f066e15fc27f855105ea005c353811909a609a401d40178aa20bd429f8017032a134c02f81a103c6113c1e78653009901d600a832b037e07b40f3847505520cb405285ea80e7027c01b403d8216056c372803d0006022424e403d869e15541b882a7014d00ee2c383370af100e601c803d0076001a038c3cf0c2901a606680fa808b) (q (ReplayFast.packedGroup 4 0xa1c1eb840700aa011a002c2af08b5000e004842f084a160c26882330006154c17a84b1060a13840de8021084d000e004842f09a208cc212858308e601d423985fd0b02003429682230bf2139a000c001001210ac0fc84250b2a003c2c68013074e1564002847908de1a1c17a8049000e056c001817b06a2083a001c1b10216056c30385490b1a13bc1cb803d01ba000c03580190aea0c0c00d84d8800f00242158028800b0024215855903f210942ca800f0b1a004c1d3805f0d46189426c802702ee13bc2d9819d0aea13a401484010b62182c106804508c9000600080090866109428383a708e60f3c226844f000a08f40ff82a505421a241b7815706aa039a002c3cf08e6113c22683a7000a07d40fb8015013500161e78473089a02ac1d38391040e0e640988353050a1a22000c3cf000211cc1d380d900d900061e78009084a001c000858b069e1982000c009084a0004003800b0b2201942a380e5079e00141b380310b2e00441ef81cd003d00161bc8009084a000407080e309da001c00580650a8e0f3c1b780050af6155c008846b003a14cc24c82f50cbe013434585728023002421280110b2d002e004842506a200bc0c8846b073a001434d85970af603bc144805c800f0004004842506da001c2c5800b07c2005a005c009084a) (ReplayFast.packedGroup 1 0x20024217823309a210942c184b1001a11cc1118003010e161c01d80050bae06e40fe844f03fa)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1080711 : (runProg 5 (evenMask 217) (s1080711,get4 s1080711 0) p1080711).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h48 h58 h64 h100 h106 h112 h120 h122 h123 h125 h181
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u181 := posOk (f:=f) (i:=181) ((endpointIff z 52 (by decide)).mpr h181)
  have u65 := Z2
  have u70 := Z248
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u205 := (R u181 Z3801 181)
  have u207 := (R u181 Z3803 181)
  have u211 := (R u181 Z3806 181)
  have u212 := (R u211 Z3830 211)
  have u188 := (R Z3862 u212 212)
  have u208 := (R u207 Z3875 207)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u69 := Z3894
  have u140 := (R Z3432 u206 206)
  have u148 := (R Z3508 u206 206)
  have u155 := (R Z3574 u208 208)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u173 := (R Z3738 u212 212)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3786 u208 208)
  have good : Claims4 f s1080711 := ⟨⟨⟨⟨⟨(R u65 Z21 65),Z1523,(R u120 Z2888 120),(R u65 Z21 65)⟩,⟨Z526,(R Z1794 u100 100),Z3904,Z526⟩,⟨Z950,(R u48 Z2242 48),Z4056,Z950⟩,⟨(R Z1320 u122 122),Z2626,Z4147,(R Z1320 u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1569,(R u58 (R u57 Z2947 57) 58),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u70 Z670 70),(R u70 Z1946 70),Z3946,(R u70 Z670 70)⟩,⟨(R Z1056 u69 69),(R u48 Z2330 48),Z4075,(R Z1056 u69 69)⟩,⟨Z1387,Z2677,Z1387,Z1387⟩⟩,⟨⟨(R u71 Z312 71),Z1614,(R (R Z3100 u122 122) u123 123),(R u71 Z312 71)⟩,⟨Z739,(R (R Z2059 u100 100) u112 112),Z3986,Z739⟩,⟨(R u71 Z1150 71),Z2421,Z4095,(R u71 Z1150 71)⟩,⟨Z1420,(R u120 Z2782 120),Z1420,Z1420⟩⟩,⟨⟨Z450,(R u65 Z1681 65),(R (R Z3258 u123 123) u125 125),Z450⟩,⟨Z880,(R Z2221 u123 123),Z4035,Z880⟩,⟨(R u121 Z1252 121),Z2537,(R Z4116 u106 106),(R u121 Z1252 121)⟩,⟨(R Z1480 u125 125),(R u120 Z2833 120),(R Z1480 u125 125),(R Z1480 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1531,(R u120 Z2902 120),(R u65 Z26 65)⟩,⟨Z557,Z1852,Z3912,Z557⟩,⟨Z1000,(R (R (R Z2297 u41 41) u61 61) u173 173),Z4061,Z1000⟩,⟨(R (R (R Z1346 u25 25) u59 59) u155 155),(R Z2644 u123 123),Z4153,(R (R (R Z1346 u25 25) u59 59) u155 155)⟩⟩,⟨⟨(R Z190 u100 100),Z1575,(R u58 (R u57 Z2951 57) 58),(R Z190 u100 100)⟩,⟨(R u70 Z677 70),(R u70 Z1951 70),Z3954,(R u70 Z677 70)⟩,⟨(R u70 Z1093 70),Z2365,(R Z4079 u106 106),(R u70 Z1093 70)⟩,⟨Z1393,(R u120 Z2686 120),Z1393,Z1393⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1620,Z3158,(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z789 u112 112),(R u121 Z2107 121),Z4012,(R Z789 u112 112)⟩,⟨(R u71 Z1156 71),Z2427,Z4100,(R u71 Z1156 71)⟩,⟨Z1428,Z2786,Z1428,Z1428⟩⟩,⟨⟨(R Z472 u106 106),Z1707,Z3291,(R Z472 u106 106)⟩,⟨Z894,Z2225,Z4042,Z894⟩,⟨(R u121 Z1261 121),Z2577,(R Z4121 u106 106),(R u121 Z1261 121)⟩,⟨Z1509,(R u120 Z2837 120),Z1509,Z1509⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1538,(R u120 Z2908 120),(R u65 Z33 65)⟩,⟨Z616,Z1892,Z3920,Z616⟩,⟨Z1032,Z2313,(R Z4065 u100 100),Z1032⟩,⟨(R Z1373 u123 123),Z2650,Z4159,(R Z1373 u123 123)⟩⟩,⟨⟨(R u70 Z277 70),Z1581,(R u58 (R u57 Z2955 57) 58),(R u70 Z277 70)⟩,⟨(R u71 Z721 71),(R u71 Z1994 71),Z3962,(R u71 Z721 71)⟩,⟨(R u70 Z1100 70),(R (R Z2381 u106 106) u112 112),Z4085,(R u70 Z1100 70)⟩,⟨Z1405,Z2745,Z1405,Z1405⟩⟩,⟨⟨(R u65 Z399 65),Z1625,(R (R Z3207 u122 122) u125 125),(R u65 Z399 65)⟩,⟨(R u65 Z828 65),(R (R (R Z2191 u41 41) u59 59) u171 171),Z4022,(R u65 Z828 65)⟩,⟨(R u120 Z1198 120),(R u121 Z2519 121),(R Z4104 u100 100),(R u120 Z1198 120)⟩,⟨Z1465,(R u120 Z2791 120),Z1465,Z1465⟩⟩,⟨⟨Z506,(R (R Z1743 u100 100) u106 106),Z3297,Z506⟩,⟨Z929,Z2231,Z4047,Z929⟩,⟨Z1297,(R Z2589 u122 122),Z4127,Z1297⟩,⟨Z1513,(R u120 Z2841 120),Z1513,Z1513⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z1564,(R u121 Z2942 121),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z628 u69 69),(R u70 Z1938 70),Z3934,(R Z628 u69 69)⟩,⟨Z1048,(R Z2326 u125 125),Z4070,Z1048⟩,⟨Z1380,Z2663,Z4167,Z1380⟩⟩,⟨⟨(R u71 Z308 71),Z1585,Z3096,(R u71 Z308 71)⟩,⟨(R u71 Z729 71),(R u71 Z2002 71),Z3976,(R u71 Z729 71)⟩,⟨(R u71 Z1142 71),(R u48 Z2388 48),(R Z4090 u100 100),(R u71 Z1142 71)⟩,⟨Z1414,(R Z2751 u125 125),Z1414,Z1414⟩⟩,⟨⟨(R u65 Z411 65),(R u65 Z1673 65),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u65 Z411 65)⟩,⟨(R u65 Z837 65),Z2203,Z4030,(R u65 Z837 65)⟩,⟨Z1210,(R u121 Z2528 121),(R Z4111 u100 100),Z1210⟩,⟨(R Z1476 u125 125),Z2796,(R Z1476 u125 125),(R Z1476 u125 125)⟩⟩,⟨⟨Z519,Z1754,(R u120 Z3308 120),Z519⟩,⟨Z942,(R u48 Z2236 48),(R Z4051 u100 100),Z942⟩,⟨Z1312,Z2594,Z4133,Z1312⟩,⟨Z1518,Z2847,Z1518,Z1518⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1525,(R u120 Z2890 120),(R u65 Z22 65)⟩,⟨Z534,(R Z1795 u100 100),Z3906,Z534⟩,⟨Z958,Z2259,Z4057,Z958⟩,⟨(R Z1321 u122 122),Z2630,Z4150,(R Z1321 u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1570,(R u58 (R u57 Z2948 57) 58),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u70 Z673 70),(R u70 Z1947 70),Z3948,(R u70 Z673 70)⟩,⟨(R u70 Z1086 70),(R u48 Z2332 48),Z4076,(R u70 Z1086 70)⟩,⟨Z1388,(R u120 Z2678 120),Z1388,Z1388⟩⟩,⟨⟨(R u71 Z313 71),Z1615,(R (R Z3101 u122 122) u123 123),(R u71 Z313 71)⟩,⟨(R u48 Z758 48),(R u121 Z2102 121),(R Z3994 u106 106),(R u48 Z758 48)⟩,⟨(R u71 Z1152 71),Z2422,Z4096,(R u71 Z1152 71)⟩,⟨Z1421,(R u120 Z2783 120),Z1421,Z1421⟩⟩,⟨⟨Z453,(R u65 Z1682 65),(R (R Z3259 u123 123) u125 125),Z453⟩,⟨Z886,(R Z2222 u123 123),(R Z4036 u100 100),Z886⟩,⟨(R u121 Z1255 121),Z2568,(R Z4117 u106 106),(R u121 Z1255 121)⟩,⟨Z1481,(R u120 Z2834 120),Z1481,Z1481⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1533,(R u120 Z2903 120),(R u65 Z27 65)⟩,⟨Z560,Z1880,Z3914,Z560⟩,⟨Z1001,Z2303,Z4062,Z1001⟩,⟨(R Z1370 u123 123),(R Z2645 u123 123),Z4155,(R Z1370 u123 123)⟩⟩,⟨⟨(R u70 Z274 70),Z1576,(R u58 (R u57 Z2952 57) 58),(R u70 Z274 70)⟩,⟨(R u70 Z679 70),(R u71 Z1988 71),(R Z3956 u100 100),(R u70 Z679 70)⟩,⟨(R u70 Z1095 70),(R (R Z2376 u106 106) u112 112),Z4080,(R u70 Z1095 70)⟩,⟨Z1402,Z2688,Z1402,Z1402⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1621,Z3198,(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z790 u112 112),(R u121 Z2109 121),Z4019,(R Z790 u112 112)⟩,⟨Z1163,(R Z2433 u112 112),Z4101,Z1163⟩,⟨Z1457,Z2787,Z1457,Z1457⟩⟩,⟨⟨Z474,Z1725,(R u120 Z3292 120),Z474⟩,⟨Z898,(R u48 Z2228 48),Z4043,Z898⟩,⟨Z1263,Z2579,(R Z4122 u106 106),Z1263⟩,⟨Z1510,(R u120 Z2838 120),Z1510,Z1510⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1541,(R u120 Z2909 120),(R (R u65 Z34 65) u69 69)⟩,⟨Z622,Z1895,Z3922,Z622⟩,⟨Z1039,Z2317,(R Z4066 u106 106),Z1039⟩,⟨(R Z1374 u123 123),Z2651,Z4160,(R Z1374 u123 123)⟩⟩,⟨⟨(R u70 Z278 70),Z1582,(R u58 (R u57 Z2956 57) 58),(R u70 Z278 70)⟩,⟨(R u71 Z723 71),(R u71 Z1997 71),Z3966,(R u71 Z723 71)⟩,⟨(R u70 Z1102 70),Z2382,Z4087,(R u70 Z1102 70)⟩,⟨Z1408,(R Z2747 u125 125),Z1408,Z1408⟩⟩,⟨⟨(R u65 Z403 65),Z1638,(R (R Z3209 u122 122) u125 125),(R u65 Z403 65)⟩,⟨(R u65 Z830 65),(R (R (R Z2193 u41 41) u59 59) u171 171),Z4023,(R u65 Z830 65)⟩,⟨(R u120 Z1202 120),(R u121 Z2522 121),(R Z4106 u100 100),(R u120 Z1202 120)⟩,⟨Z1466,(R u120 Z2792 120),Z1466,Z1466⟩⟩,⟨⟨Z510,(R Z1744 u106 106),(R u120 Z3301 120),Z510⟩,⟨Z933,Z2232,Z4048,Z933⟩,⟨Z1300,(R Z2591 u122 122),Z4129,Z1300⟩,⟨Z1514,Z2843,Z1514,Z1514⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z1565,(R u121 Z2943 121),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u70 Z664 70),(R u70 Z1940 70),Z3936,(R u70 Z664 70)⟩,⟨(R Z1051 u69 69),(R Z2327 u125 125),Z4071,(R Z1051 u69 69)⟩,⟨Z1381,Z2667,Z1381,Z1381⟩⟩,⟨⟨(R u71 Z309 71),Z1586,Z3097,(R u71 Z309 71)⟩,⟨(R u71 Z730 71),(R u71 Z2003 71),Z3978,(R u71 Z730 71)⟩,⟨(R u71 Z1144 71),Z2394,(R Z4091 u106 106),(R u71 Z1144 71)⟩,⟨Z1416,(R Z2752 u125 125),Z1416,Z1416⟩⟩,⟨⟨(R u65 Z412 65),(R u65 Z1675 65),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u65 Z412 65)⟩,⟨Z840,(R Z2217 u123 123),Z4031,Z840⟩,⟨(R u121 Z1246 121),(R u121 Z2529 121),(R Z4112 u100 100),(R u121 Z1246 121)⟩,⟨(R Z1477 u125 125),Z2797,(R Z1477 u125 125),(R Z1477 u125 125)⟩⟩,⟨⟨Z521,Z1784,(R Z3313 u112 112),Z521⟩,⟨Z945,Z2237,(R Z4052 u106 106),Z945⟩,⟨(R Z1317 u122 122),(R (R (R Z2615 u49 49) u59 59) u179 179),Z4137,(R Z1317 u122 122)⟩,⟨Z1519,Z2850,Z1519,Z1519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1526,(R u120 Z2896 120),(R u65 Z23 65)⟩,⟨(R Z552 u140 140),(R Z1796 u100 100),Z3908,(R Z552 u140 140)⟩,⟨(R Z975 u148 148),(R (R (R Z2271 u100 100) u106 106) u112 112),Z4058,(R Z975 u148 148)⟩,⟨(R (R (R Z1344 u25 25) u59 59) u155 155),(R Z2641 u123 123),Z4151,(R (R (R Z1344 u25 25) u59 59) u155 155)⟩⟩,⟨⟨Z161,Z1571,(R u58 (R u57 Z2949 57) 58),Z161⟩,⟨(R u70 Z674 70),(R u70 Z1949 70),Z3950,(R u70 Z674 70)⟩,⟨(R u70 Z1089 70),(R u48 Z2341 48),Z4077,(R u70 Z1089 70)⟩,⟨Z1390,Z2682,Z1390,Z1390⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1617,(R (R Z3102 u122 122) u123 123),(R u71 (R Z314 u69 69) 71)⟩,⟨Z766,(R u121 Z2104 121),Z4002,Z766⟩,⟨(R u71 Z1153 71),Z2424,Z4097,(R u71 Z1153 71)⟩,⟨Z1422,Z2784,Z1422,Z1422⟩⟩,⟨⟨Z459,(R u65 Z1684 65),(R (R Z3260 u123 123) u125 125),Z459⟩,⟨Z889,Z2223,(R Z4037 u106 106),Z889⟩,⟨(R u121 Z1258 121),Z2570,(R Z4118 u106 106),(R u121 Z1258 121)⟩,⟨Z1485,(R u120 Z2835 120),Z1485,Z1485⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1534,(R u120 Z2906 120),(R u65 Z31 65)⟩,⟨Z574,Z1884,(R Z3916 u100 100),Z574⟩,⟨Z1002,Z2304,Z4063,Z1002⟩,⟨(R Z1371 u123 123),(R Z2646 u123 123),Z4156,(R Z1371 u123 123)⟩⟩,⟨⟨(R u70 Z275 70),Z1578,(R u58 (R u57 Z2953 57) 58),(R u70 Z275 70)⟩,⟨Z682,(R u71 Z1991 71),(R Z3958 u106 106),Z682⟩,⟨(R u70 Z1097 70),(R (R Z2377 u106 106) u112 112),Z4083,(R u70 Z1097 70)⟩,⟨Z1403,(R u120 Z2691 120),Z1403,Z1403⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1622,(R (R Z3205 u122 122) u125 125),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u65 Z821 65),(R (R Z2139 u41 41) u170 170),(R Z4020 u100 100),(R u65 Z821 65)⟩,⟨(R u120 Z1193 120),(R (R (R u48 Z2458 48) u64 64) u176 176),(R (R Z4102 u100 100) u106 106),(R u120 Z1193 120)⟩,⟨Z1459,Z2788,Z1459,Z1459⟩⟩,⟨⟨Z484,(R (R Z1741 u100 100) u106 106),Z3294,Z484⟩,⟨Z907,(R u48 Z2229 48),Z4045,Z907⟩,⟨Z1269,Z2583,Z4123,Z1269⟩,⟨Z1511,(R u120 Z2839 120),Z1511,Z1511⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1547,(R u120 Z2910 120),(R u70 (R u65 Z62 65) 70)⟩,⟨Z625,(R Z1900 u69 69),Z3926,Z625⟩,⟨Z1041,(R Z2323 u125 125),Z4067,Z1041⟩,⟨Z1375,Z2656,Z4165,Z1375⟩⟩,⟨⟨(R u70 Z279 70),Z1583,Z3052,(R u70 Z279 70)⟩,⟨(R u71 Z726 71),(R u71 Z1999 71),Z3968,(R u71 Z726 71)⟩,⟨(R u70 Z1103 70),(R u48 Z2383 48),Z4088,(R u70 Z1103 70)⟩,⟨Z1410,(R Z2748 u125 125),Z1410,Z1410⟩⟩,⟨⟨(R u65 Z405 65),Z1639,(R Z3210 u122 122),(R u65 Z405 65)⟩,⟨(R u65 Z832 65),(R (R (R Z2194 u41 41) u59 59) u171 171),Z4025,(R u65 Z832 65)⟩,⟨(R u120 Z1204 120),(R u121 Z2523 121),(R Z4107 u100 100),(R u120 Z1204 120)⟩,⟨Z1468,(R u120 Z2793 120),Z1468,Z1468⟩⟩,⟨⟨Z512,(R (R Z1745 u100 100) u106 106),Z3303,Z512⟩,⟨Z937,(R u48 Z2234 48),Z4049,Z937⟩,⟨Z1306,(R Z2592 u122 122),Z4130,Z1306⟩,⟨Z1516,Z2844,Z1516,Z1516⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z1566,(R u121 Z2944 121),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u70 Z667 70),(R u70 Z1941 70),Z3938,(R u70 Z667 70)⟩,⟨(R Z1053 u69 69),(R Z2328 u125 125),Z4072,(R Z1053 u69 69)⟩,⟨Z1383,(R u120 Z2674 120),Z1383,Z1383⟩⟩,⟨⟨(R u71 Z310 71),(R (R Z1609 u64 64) u160 160),Z3098,(R u71 Z310 71)⟩,⟨(R u71 Z732 71),(R u71 Z2004 71),Z3980,(R u71 Z732 71)⟩,⟨(R u71 Z1146 71),Z2419,Z4092,(R u71 Z1146 71)⟩,⟨Z1417,(R u120 Z2780 120),Z1417,Z1417⟩⟩,⟨⟨Z417,(R u65 Z1676 65),Z3247,Z417⟩,⟨Z845,(R Z2219 u123 123),Z4032,Z845⟩,⟨(R u121 Z1249 121),(R u121 Z2531 121),(R Z4113 u106 106),(R u121 Z1249 121)⟩,⟨(R Z1478 u125 125),Z2806,(R Z1478 u125 125),(R Z1478 u125 125)⟩⟩,⟨⟨Z524,Z1786,Z3898,Z524⟩,⟨Z947,(R u48 Z2240 48),Z4053,Z947⟩,⟨(R Z1318 u122 122),(R (R (R Z2616 u49 49) u59 59) u179 179),Z4138,(R Z1318 u122 122)⟩,⟨Z1520,(R u120 Z2886 120),Z1520,Z1520⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1528,(R u120 Z2898 120),(R u65 Z25 65)⟩,⟨(R Z553 u140 140),(R Z1823 u164 164),Z3910,(R Z553 u140 140)⟩,⟨Z988,(R (R (R Z2275 u100 100) u106 106) u112 112),Z4060,Z988⟩,⟨(R (R (R Z1345 u25 25) u59 59) u155 155),(R Z2642 u123 123),Z4152,(R (R (R Z1345 u25 25) u59 59) u155 155)⟩⟩,⟨⟨(R Z189 u100 100),Z1572,(R u58 (R u57 Z2950 57) 58),(R Z189 u100 100)⟩,⟨(R u70 Z676 70),(R u70 Z1950 70),Z3952,(R u70 Z676 70)⟩,⟨(R u70 Z1091 70),Z2363,(R Z4078 u100 100),(R u70 Z1091 70)⟩,⟨Z1392,(R u120 Z2684 120),Z1392,Z1392⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1618,(R Z3104 u122 122),(R u71 (R u70 Z342 70) 71)⟩,⟨Z771,(R u121 Z2106 121),Z4010,Z771⟩,⟨(R u71 Z1155 71),Z2425,Z4099,(R u71 Z1155 71)⟩,⟨Z1427,Z2785,Z1427,Z1427⟩⟩,⟨⟨(R Z469 u106 106),(R u65 Z1685 65),(R (R Z3263 u123 123) u125 125),(R Z469 u106 106)⟩,⟨Z892,(R u48 Z2224 48),Z4041,Z892⟩,⟨(R u121 Z1260 121),Z2571,(R Z4120 u106 106),(R u121 Z1260 121)⟩,⟨Z1508,(R u120 Z2836 120),Z1508,Z1508⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1535,(R u120 Z2907 120),(R u65 Z32 65)⟩,⟨Z575,Z1886,(R Z3918 u106 106),Z575⟩,⟨Z1003,Z2306,Z4064,Z1003⟩,⟨(R Z1372 u123 123),Z2647,Z4157,(R Z1372 u123 123)⟩⟩,⟨⟨(R u70 Z276 70),Z1579,(R u58 (R u57 Z2954 57) 58),(R u70 Z276 70)⟩,⟨(R u71 Z720 71),(R u71 Z1993 71),Z3960,(R u71 Z720 71)⟩,⟨(R u70 Z1099 70),(R (R Z2378 u106 106) u112 112),Z4084,(R u70 Z1099 70)⟩,⟨Z1404,(R Z2697 u100 100),Z1404,Z1404⟩⟩,⟨⟨(R u65 Z396 65),Z1624,(R (R Z3206 u122 122) u125 125),(R u65 Z396 65)⟩,⟨(R u65 Z824 65),Z2170,(R Z4021 u106 106),(R u65 Z824 65)⟩,⟨(R u120 Z1196 120),(R u121 Z2516 121),(R Z4103 u100 100),(R u120 Z1196 120)⟩,⟨Z1462,(R u120 Z2790 120),Z1462,Z1462⟩⟩,⟨⟨Z503,(R Z1742 u100 100),(R u120 Z3295 120),Z503⟩,⟨Z928,(R u48 Z2230 48),Z4046,Z928⟩,⟨Z1296,(R Z2588 u122 122),Z4125,Z1296⟩,⟨Z1512,(R u120 Z2840 120),Z1512,Z1512⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z1563,(R u120 Z2911 120),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z627 u69 69),(R Z1901 u69 69),Z3928,(R Z627 u69 69)⟩,⟨Z1045,(R Z2325 u125 125),Z4068,Z1045⟩,⟨Z1377,Z2657,Z4166,Z1377⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1584,(R (R (R Z3077 u59 59) u64 64) u188 188),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u71 Z727 71),(R u71 Z2000 71),Z3974,(R u71 Z727 71)⟩,⟨Z1105,(R u48 Z2385 48),Z4089,Z1105⟩,⟨Z1411,(R Z2750 u125 125),Z1411,Z1411⟩⟩,⟨⟨(R u65 Z409 65),(R u65 Z1670 65),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u65 Z409 65)⟩,⟨(R u65 Z835 65),Z2201,Z4029,(R u65 Z835 65)⟩,⟨(R u120 Z1207 120),(R u121 Z2525 121),(R Z4110 u100 100),(R u120 Z1207 120)⟩,⟨Z1471,(R u120 Z2794 120),Z1471,Z1471⟩⟩,⟨⟨Z516,Z1746,(R u120 Z3305 120),Z516⟩,⟨Z939,(R u48 Z2235 48),Z4050,Z939⟩,⟨Z1307,(R Z2593 u122 122),Z4131,Z1307⟩,⟨Z1517,Z2845,Z1517,Z1517⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z1567,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u70 Z668 70),(R u70 Z1944 70),Z3944,(R u70 Z668 70)⟩,⟨(R Z1054 u69 69),Z2329,Z4074,(R Z1054 u69 69)⟩,⟨Z1384,Z2675,Z1384,Z1384⟩⟩,⟨⟨(R u71 Z311 71),(R (R Z1610 u64 64) u160 160),(R (R Z3099 u122 122) u123 123),(R u71 Z311 71)⟩,⟨Z735,Z2005,Z3984,Z735⟩,⟨(R u71 Z1148 71),Z2420,Z4093,(R u71 Z1148 71)⟩,⟨Z1419,(R u120 Z2781 120),Z1419,Z1419⟩⟩,⟨⟨Z437,(R u65 Z1679 65),Z3257,Z437⟩,⟨Z875,(R Z2220 u123 123),Z4034,Z875⟩,⟨(R u121 Z1251 121),(R u121 Z2532 121),(R Z4114 u106 106),(R u121 Z1251 121)⟩,⟨(R Z1479 u125 125),Z2817,(R Z1479 u125 125),(R Z1479 u125 125)⟩⟩,⟨⟨Z525,Z1789,Z3902,Z525⟩,⟨Z949,(R u48 Z2241 48),Z4054,Z949⟩,⟨(R Z1319 u122 122),(R (R (R Z2618 u49 49) u59 59) u179 179),Z4139,(R Z1319 u122 122)⟩,⟨Z1522,(R u120 Z2887 120),Z1522,Z1522⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1080711 ok1080711)
