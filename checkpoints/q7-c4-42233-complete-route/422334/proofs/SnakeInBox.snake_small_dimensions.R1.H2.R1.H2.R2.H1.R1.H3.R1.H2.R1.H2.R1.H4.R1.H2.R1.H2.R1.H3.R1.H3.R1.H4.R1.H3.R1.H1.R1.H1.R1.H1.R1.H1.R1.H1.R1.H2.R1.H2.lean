import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1831535 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 68723839311925) (lf 1013431976714698912) (lf 138550545711156)) (node (lf 981871590655615122) (lf 4765294659) (lf 1007733) (lf 981871590655615122)) (node (lf 1351717) (lf 8781650092566125297862) (lf 3383707) (lf 1351717)) (node (lf 434227) (lf 68725987057755) (lf 3359067) (lf 434227))) (node (node (lf 1543675923) (lf 139101174472885) (lf 1613989) (lf 139650862661696)) (node (lf 12684894365) (lf 581699) (lf 204517485223988) (lf 12684894365)) (node (lf 10994736874783114616866) (lf 14698569923) (lf 3195163) (lf 10994736874783114616866)) (node (lf 828761849185206420) (lf 1135030266232406172) (lf 3359083) (lf 828761849185206420))) (node (node (lf 85772108734610) (lf 4228341791) (lf 1941613) (lf 128657893703776)) (node (lf 14966595743) (lf 129206375243971) (lf 14020088513050675347516) (lf 14966595743)) (node (lf 12684992683) (lf 999917328870719638) (lf 3408183) (lf 12684992683)) (node (lf 35737953542169) (lf 123710025195727) (lf 3187075) (lf 35737953542169))) (node (node (lf 101715631349911) (lf 1144019871287591070) (lf 1040495) (lf 101715631349911)) (node (lf 123705863954585) (lf 14832738501) (lf 140203773386943) (lf 123705863954585)) (node (lf 11745452199) (lf 122610379350227) (lf 3547567) (lf 11745452199)) (node (lf 105015911276699) (lf 9371954918371161129118) (lf 98966247473176) (lf 105015911276699)))) (node (node (node (lf 13020446866) (lf 95507501207548606221221916) (lf 876643) (lf 117660227125306)) (node (lf 2214830107) (lf 13624713411) (lf 1007715) (lf 2214830107)) (node (lf 11611185315) (lf 6510223437) (lf 3260685) (lf 11611185315)) (node (lf 12148170915) (lf 68725987057693) (lf 3342687) (lf 12148170915))) (node (node (lf 10403094675) (lf 139100905971869) (lf 24025776198) (lf 1917034)) (node (lf 14832607389) (lf 5839118407) (lf 8389615723) (lf 14832607389)) (node (lf 129205167038635) (lf 12617996333166656897094) (lf 3178785) (lf 129205167038635)) (node (lf 1396149973103820822) (lf 69825498701915) (lf 3375473) (lf 1396149973103820822))) (node (node (lf 1237015) (lf 8523341871) (lf 8389500973) (lf 139653681234026)) (node (lf 12819095703) (lf 129207314768067) (lf 139104127525053) (lf 12819095703)) (node (lf 15906250925) (lf 5973401625) (lf 3522871) (lf 15906250925)) (node (lf 12416622745) (lf 140202833862871) (lf 3416479) (lf 12416622745))) (node (node (lf 972878684850667668) (lf 11806208975238779568176) (lf 8523735147) (lf 972878684850667668)) (node (lf 123708011454621) (lf 5302214727) (lf 140203706269886) (lf 123708011454621)) (node (lf 16040452263) (lf 121510733439131) (lf 3375433) (lf 16040452263)) (node (lf 855787295844221082) (lf 12986944728738600517712) (lf 119856968712216) (lf 855787295844221082)))) (node (node (node (lf 1679517) (lf 139101174472891) (lf 1859779) (lf 138550948364346)) (node (lf 2214830101) (lf 15235342531) (lf 811059) (lf 2214830101)) (node (lf 11678310562) (lf 15034097870) (lf 3244303) (lf 11678310562)) (node (lf 837768498751226002) (lf 123709890977949) (lf 3490145) (lf 837768498751226002))) (node (node (lf 12013723795) (lf 9298023808193998979228) (lf 109412288176133265261609002) (lf 123159664394326)) (node (lf 2214846487) (lf 1477229061658427460) (lf 8523833435) (lf 2214846487)) (node (lf 129205167022243) (lf 12617996332616565440534) (lf 3457321) (lf 129205167022243)) (node (lf 1515577) (lf 69825498701855) (lf 3482023) (lf 1515577))) (node (node (lf 5838659603) (lf 140200686117051) (lf 139104127639757) (lf 5838659603)) (node (lf 53328528793625) (lf 7315628109) (lf 139104060407996) (lf 53328528793625)) (node (lf 4228259887) (lf 15101272217) (lf 3522875) (lf 4228259887)) (node (lf 34638710399019) (lf 122610245099727) (lf 3539325) (lf 34638710399019))) (node (node (lf 50031738740763) (lf 106115691389089) (lf 139654017663150) (lf 50031738740763)) (node (lf 1008911880453062808) (lf 14027448519) (lf 3227907) (lf 1008911880453062808)) (node (lf 4362477615) (lf 122610245001371) (lf 3162443) (lf 4362477615)) (node (lf 1548349) (lf 12986944727638820388896) (lf 139648178307096) (lf 1548349)))) (node (node (node (lf 1433759) (lf 139100906021037) (lf 1859781) (lf 119859653066816)) (node (lf 10537361557) (lf 178125984538690) (lf 1859763) (lf 10537361557)) (node (lf 162731479400456) (lf 6107586579) (lf 3227925) (lf 162731479400456)) (node (lf 101716973740197) (lf 139103322218653) (lf 3424615) (lf 101716973740197))) (node (node (lf 29138736029715) (lf 4362592303) (lf 1071986469458690218) (lf 123159932829786)) (node (lf 6375596059) (lf 12175328513094859710530) (lf 8255135803) (lf 6375596059)) (node (lf 7315234859) (lf 999917878962176198) (lf 3375413) (lf 7315234859)) (node (lf 532537) (lf 69825364418639) (lf 3473779) (lf 532537))) (node (node (lf 117657945956498) (lf 140200551866527) (lf 1135037413930401964) (lf 117657945956498)) (node (lf 10625756950164884652056) (lf 15906480331) (lf 1720444884832075838) (lf 10625756950164884652056)) (node (lf 11879702699) (lf 52233044189211) (lf 3408193) (lf 11879702699)) (node (lf 105016045559987) (lf 140202699612319) (lf 3441023) (lf 105016045559987))) (node (node (lf 120409073885339) (lf 869299194305052832) (lf 202317522370640) (lf 120409073885339)) (node (lf 11476983971) (lf 16040714443) (lf 3449251) (lf 11476983971)) (node (lf 106114751783085) (lf 999920078253801626) (lf 3424599) (lf 106114751783085)) (node (lf 68723570860085) (lf 123709890896033) (lf 117659824472116) (lf 68723570860085))))) (node (node (node (node (lf 1335443) (lf 68723839311917) (lf 1013431976446263456) (lf 139650057355316)) (node (lf 981886983818403986) (lf 5033746499) (lf 958563) (lf 981886983818403986)) (node (lf 3557072931) (lf 1712209) (lf 3178765) (lf 3557072931)) (node (lf 3959857203) (lf 68725718605901) (lf 3391835) (lf 3959857203))) (node (node (lf 1812111379) (lf 139101174472877) (lf 129757540286628) (lf 1753174)) (node (lf 14832378013) (lf 647239) (lf 1777849) (lf 14832378013)) (node (lf 102816082665643) (lf 14698569875) (lf 3244315) (lf 102816082665643)) (node (lf 846776247694688404) (lf 1826911) (lf 3391851) (lf 846776247694688404))) (node (node (lf 98966248267922) (lf 8523341883) (lf 8389501035) (lf 138553498501216)) (node (lf 10671579287) (lf 129207314784459) (lf 14020088513050675216444) (lf 10671579287)) (node (lf 15906218155) (lf 1777753) (lf 3424567) (lf 15906218155)) (node (lf 3825639449) (lf 140202833862875) (lf 3219847) (lf 3825639449))) (node (node (lf 119307817394325) (lf 1144019321196232862) (lf 909391) (lf 119307817394325)) (node (lf 123708011454623) (lf 15906611405) (lf 17114710238) (lf 123708011454623)) (node (lf 12819226795) (lf 122610379350219) (lf 3178821) (lf 12819226795)) (node (lf 105015911211163) (lf 9371954918370892693662) (lf 102264782405656) (lf 105015911211163)))) (node (node (node (lf 204809) (lf 106115557187765) (lf 811075) (lf 119859250413626)) (node (lf 1946378261) (lf 14161584323) (lf 1007699) (lf 1946378261)) (node (lf 12148056227) (lf 794705) (lf 3326221) (lf 12148056227)) (node (lf 12148170899) (lf 12839366271999406604316) (lf 3375457) (lf 12148170899))) (node (node (lf 12013707411) (lf 7084401006900703232156) (lf 24025874502) (lf 2064508)) (node (lf 8117414157133615939732) (lf 118211393151171) (lf 8389615707) (lf 8117414157133615939732)) (node (lf 102816082649251) (lf 12617996333166656897046) (lf 3522851) (lf 102816082649251)) (node (lf 170428060811286) (lf 69825498701911) (lf 3408241) (lf 170428060811286))) (node (node (lf 1677910035) (lf 8523341855) (lf 16980484331) (lf 139654889193596)) (node (lf 14966579351) (lf 981897982156300482) (lf 16980476124) (lf 14966579351)) (node (lf 12684992677) (lf 6510288921) (lf 3359035) (lf 12684992677)) (node (lf 12953526425) (lf 123710025162911) (lf 3441021) (lf 12953526425))) (node (node (lf 972878685320454294) (lf 11806208975238779568160) (lf 140203773485263) (lf 972878685320454294)) (node (lf 123708011454617) (lf 6375989319) (lf 140203706269886) (lf 123708011454617)) (node (lf 16040583343) (lf 121510733373595) (lf 3424585) (lf 16040583343)) (node (lf 855787295844155546) (lf 12986944728738600517664) (lf 123155503644696) (lf 855787295844155546)))) (node (node (node (lf 1679533) (lf 103916399665325) (lf 1859747) (lf 139650460008506)) (node (lf 6241394717) (lf 14161633475) (lf 679987) (lf 6241394717)) (node (lf 1368226) (lf 1728595) (lf 3326223) (lf 1368226)) (node (lf 1482805) (lf 139103053766861) (lf 3514795) (lf 1482805))) (node (node (lf 14161207443) (lf 1564735) (lf 131407546245291) (lf 128657222615126)) (node (lf 4228128799) (lf 1477229061658427400) (lf 8523833403) (lf 4228128799)) (node (lf 837765199746654370) (lf 122610110882003) (lf 3506473) (lf 837765199746654370)) (node (lf 4362543157) (lf 69825364451415) (lf 3539313) (lf 4362543157))) (node (node (lf 5838725143) (lf 140200686117039) (lf 139104127639725) (lf 5838725143)) (node (lf 53330676293663) (lf 14027432139) (lf 139104060407996) (lf 53330676293663)) (node (lf 7449485359) (lf 123159866687640) (lf 3277117) (lf 7449485359)) (node (lf 94905178124558541550665770) (lf 140202699612375) (lf 3359103) (lf 94905178124558541550665770))) (node (node (lf 50031738707987) (lf 106115557171361) (lf 131407344681134) (lf 50031738707987)) (node (lf 6644080675) (lf 16040730831) (lf 3326211) (lf 6644080675)) (node (lf 4362477615) (lf 120410684874907) (lf 3342667) (lf 4362477615)) (node (lf 35738222026805) (lf 123710025212065) (lf 102266661453876) (lf 35738222026805)))) (node (node (node (lf 1695903) (lf 139100906021021) (lf 1859749) (lf 123158187999296)) (node (lf 12684861595) (lf 13758931139) (lf 1728691) (lf 12684861595)) (node (lf 1333096279248764936) (lf 14698602707) (lf 3211543) (lf 1333096279248764936)) (node (lf 99517816152213) (lf 1135030266232520908) (lf 3457383) (lf 99517816152213))) (node (node (lf 1243008891927830546) (lf 4362592287) (lf 1071986469458493610) (lf 128657491050586)) (node (lf 86441664369572614550798358) (lf 113813212455107) (lf 2072701) (lf 86441664369572614550798358)) (node (lf 7315267629) (lf 999917878962176150) (lf 3391797) (lf 7315267629)) (node (lf 4362543129) (lf 69825364418591) (lf 3277173) (lf 4362543129))) (node (node (lf 117658348609682) (lf 864796144299262110) (lf 1957999) (lf 117658348609682)) (node (lf 106113677910173) (lf 14027432133) (lf 1720444884831944766) (lf 106113677910173)) (node (lf 11879702695) (lf 104576584825608357357961290) (lf 3440961) (lf 11879702695)) (node (lf 103916399648923) (lf 140202699579599) (lf 3473791) (lf 103916399648923))) (node (node (lf 120409073901723) (lf 869299194036617376) (lf 202317522370608) (lf 120409073901723)) (node (lf 12013854883) (lf 14966972615) (lf 3482023) (lf 12013854883)) (node (lf 11879694508) (lf 990912328639266970) (lf 3473751) (lf 11879694508)) (node (lf 68723570860077) (lf 1013431976714764496) (lf 119858847760436) (lf 68723570860077))))) (node (node (node (node (lf 1597587) (lf 68723839311901) (lf 1013430876934635680) (lf 105565599039546)) (node (lf 981886983952621714) (lf 6644392003) (lf 958547) (lf 981886983952621714)) (node (lf 3557138469) (lf 6510223439) (lf 3195149) (lf 3557138469)) (node (lf 483379) (lf 68725718605853) (lf 3440987) (lf 483379))) (node (node (lf 3422724115) (lf 139101174472861) (lf 196819964149830) (lf 1785946)) (node (lf 12684861589) (lf 712775) (lf 1769656) (lf 12684861589)) (node (lf 129204361732267) (lf 981902380672499858) (lf 3277083) (lf 129204361732267)) (node (lf 846777897163456660) (lf 53332690034775) (lf 3441003) (lf 846777897163456660))) (node (node (lf 98966516703378) (lf 69823216705583) (lf 7315742797) (lf 139653010145376)) (node (lf 12819095707) (lf 120410416439491) (lf 14020088513050138345532) (lf 12819095707)) (node (lf 11879686309) (lf 6510288983) (lf 3473719) (lf 11879686309)) (node (lf 4362543129) (lf 123710025195679) (lf 3375485) (lf 4362543129))) (node (node (lf 828750302635278484) (lf 1581121) (lf 909359) (lf 828750302635278484)) (node (lf 106113677893785) (lf 8707854109071898132676) (lf 17114710206) (lf 106113677893785)) (node (lf 16040452267) (lf 122610379350171) (lf 3260741) (lf 16040452267)) (node (lf 102816351084699) (lf 1843297) (lf 105563317338136) (lf 102816351084699)))) (node (node (node (lf 147339658756124) (lf 106115557187757) (lf 811043) (lf 123157785346106)) (node (lf 4093878299) (lf 15235326147) (lf 1007667) (lf 4093878299)) (node (lf 12148121765) (lf 123709085573325) (lf 3162383) (lf 12148121765)) (node (lf 12550824099) (lf 123709890977997) (lf 3408225) (lf 12550824099))) (node (node (lf 14161191059) (lf 9298023808194401632412) (lf 1925227) (lf 2080894)) (node (lf 1302559) (lf 13826056386) (lf 8389615675) (lf 1302559)) (node (lf 129204361715875) (lf 12617969311018801217558) (lf 3375401) (lf 129204361715875)) (node (lf 170428463513622) (lf 53332690001951) (lf 3441009) (lf 170428463513622))) (node (node (lf 2080579607) (lf 106115691405487) (lf 15906726093) (lf 2080579607)) (node (lf 14966841503) (lf 1053955576194228418) (lf 16980476092) (lf 14966841503)) (node (lf 15906349229) (lf 15101272279) (lf 3391803) (lf 15906349229)) (node (lf 105565532881048) (lf 140202833862863) (lf 3473789) (lf 105565532881048))) (node (node (lf 972878685320454292) (lf 11806208975238511067168) (lf 140203773485231) (lf 972878685320454292)) (node (lf 864779649745649816) (lf 7449862223) (lf 3195139) (lf 864779649745649816)) (node (lf 8781505959783715651750) (lf 122610245066955) (lf 3457353) (lf 8781505959783715651750)) (node (lf 846779546229620890) (lf 12986944728738600452128) (lf 128653061865496) (lf 846779546229620890)))) (node (node (node (lf 13691617436) (lf 103916399665309) (lf 15772442819) (lf 1572928)) (node (lf 6241361941) (lf 8338874188302428700867) (lf 13651140117477859147826) (lf 6241361941)) (node (lf 1425575) (lf 6107619411) (lf 3178773) (lf 1425575)) (node (lf 93091568025198314593337380) (lf 139103053766813) (lf 3359079) (lf 93091568025198314593337380))) (node (node (lf 12013756563) (lf 4362592315) (lf 130307900137643) (lf 138552827412566)) (node (lf 6375612447) (lf 1477229061658411016) (lf 8255266907) (lf 6375612447)) (node (lf 1053937981860438178) (lf 122610110881991) (lf 3522857) (lf 1053937981860438178)) (node (lf 466997) (lf 69825364451407) (lf 3391859) (lf 466997))) (node (node (lf 10256777031044749778962) (lf 140200686117023) (lf 16980484301) (lf 10256777031044749778962)) (node (lf 53330676293661) (lf 13758980293) (lf 2089087) (lf 53330676293661)) (node (lf 4228243499) (lf 1794139) (lf 3350935) (lf 4228243499)) (node (lf 94905178124558541550665754) (lf 122610245099679) (lf 3383707) (lf 94905178124558541550665754))) (node (node (lf 10404224882845128286226) (lf 869299194305118384) (lf 139654017433774) (lf 10404224882845128286226)) (node (lf 10699552943005631807523) (lf 13893198023) (lf 3350935) (lf 10699552943005631807523)) (node (lf 4362477613) (lf 999920078253867210) (lf 3359063) (lf 4362477613)) (node (lf 68723839311931) (lf 123710025179297) (lf 105565196386356) (lf 68723839311931)))) (node (node (node (lf 1695919) (lf 106115557138605) (lf 1941701) (lf 128655746220096)) (node (lf 14832345243) (lf 13691822274) (lf 15168323762) (lf 14832345243)) (node (lf 1400875) (lf 14430134467) (lf 3522841) (lf 1400875)) (node (lf 846777897163571364) (lf 1135030266232520860) (lf 3506535) (lf 846777897163571364))) (node (node (lf 99516071190675) (lf 8523358271) (lf 1062978719843958954) (lf 138553095848026)) (node (lf 10805829787) (lf 120410416455883) (lf 68727329366077) (lf 10805829787)) (node (lf 7315365933) (lf 972895731106496662) (lf 3424565) (lf 7315365933)) (node (lf 466969) (lf 105784551419033653416149022) (lf 3252619) (lf 466969))) (node (node (lf 1253401) (lf 1144019871287689390) (lf 909419) (lf 1253401)) (node (lf 123705863954589) (lf 14832771277) (lf 1720444884026638398) (lf 123705863954589)) (node (lf 12819243183) (lf 104576584825608357357961242) (lf 3473729) (lf 12819243183)) (node (lf 103916399583387) (lf 140202699579551) (lf 3506559) (lf 103916399583387))) (node (node (lf 120409073868947) (lf 869298094524989600) (lf 202317522141232) (lf 120409073868947)) (node (lf 15235113123) (lf 16040714439) (lf 3514795) (lf 15235113123)) (node (lf 12886352046) (lf 999919527894007962) (lf 3490135) (lf 12886352046)) (node (lf 35738221977645) (lf 8302034753247350751392) (lf 123157382692916) (lf 35738221977645))))) (node (node (node (node (lf 1597603) (lf 68723570810909) (lf 1859683) (lf 1523770)) (node (lf 1286173) (lf 13356277955) (lf 958515) (lf 1286173)) (node (lf 99517413499043) (lf 6510223439) (lf 3244301) (lf 99517413499043)) (node (lf 12550840499) (lf 68725987057741) (lf 3277149) (lf 12550840499))) (node (node (lf 10134659219) (lf 139100905971885) (lf 24025874530) (lf 1835104)) (node (lf 14832345237) (lf 5839052867) (lf 8523849851) (lf 14832345237)) (node (lf 102815948431523) (lf 1761367) (lf 3440927) (lf 102815948431523)) (node (lf 170428463513650) (lf 53332690034767) (lf 3285391) (lf 170428463513650))) (node (node (lf 98966516727957) (lf 69823216705567) (lf 8389501005) (lf 138554169589866)) (node (lf 14966579355) (lf 129207314800843) (lf 14020088509751603462204) (lf 14966579355)) (node (lf 12685025453) (lf 53332287348761) (lf 3506487) (lf 12685025453)) (node (lf 12953526453) (lf 123710025162959) (lf 3391869) (lf 12953526453))) (node (node (lf 972865490711134356) (lf 35738356162593) (lf 8523735087) (lf 972865490711134356)) (node (lf 123705863938201) (lf 6376005711) (lf 17114579134) (lf 123705863938201)) (node (lf 12819226791) (lf 121510733439179) (lf 3342661) (lf 12819226791)) (node (lf 855787295844221098) (lf 53332690051105) (lf 1245208) (lf 855787295844221098)))) (node (node (node (lf 1417373) (lf 106115557187741) (lf 1925347) (lf 128655343566906)) (node (lf 6241361947) (lf 13624729795) (lf 811091) (lf 6241361947)) (node (lf 98967590576290) (lf 14027440332) (lf 3211535) (lf 98967590576290)) (node (lf 12550824083) (lf 139103322218715) (lf 3440993) (lf 12550824083))) (node (node (lf 10403111059) (lf 9298010295745849426076) (lf 109412288176133265261609034) (lf 119861129461846)) (node (lf 2214846491) (lf 14362927298) (lf 8523833451) (lf 2214846491)) (node (lf 129205167055019) (lf 12617996333166656798742) (lf 3424553) (lf 129205167055019)) (node (lf 170428463464470) (lf 69825498701903) (lf 3457393) (lf 170428463464470))) (node (node (lf 5838675991) (lf 106115691405471) (lf 15906726061) (lf 5838675991)) (node (lf 8191210140627843104918) (lf 7315497035) (lf 16980345020) (lf 8191210140627843104918)) (node (lf 8707709976289488486564) (lf 14564384921) (lf 3440955) (lf 8707709976289488486564)) (node (lf 1531963) (lf 140202833862815) (lf 3506557) (lf 1531963))) (node (node (lf 1269787) (lf 11806208974138999439392) (lf 139654017663182) (lf 1269787)) (node (lf 1008894837821505688) (lf 14027448523) (lf 3219847) (lf 1008894837821505688)) (node (lf 1450033) (lf 122610245066907) (lf 3490121) (lf 1450033)) (node (lf 855786745484361882) (lf 12986944728738332016672) (lf 138548666662936) (lf 855786745484361882)))) (node (node (node (lf 148439304618014) (lf 139100906021045) (lf 15772442787) (lf 117660629778496)) (node (lf 10805813403) (lf 1613893) (lf 1859795) (lf 10805813403)) (node (lf 162731479302152) (lf 6107586627) (lf 3195157) (lf 162731479302152)) (node (lf 93091568025198314593337364) (lf 139103322218701) (lf 3408231) (lf 93091568025198314593337364))) (node (node (lf 7748434236364146507923) (lf 69823350956091) (lf 1071986469458690250) (lf 139652339056726)) (node (lf 2080595991) (lf 58829979623499) (lf 8255266875) (lf 2080595991)) (node (lf 1053944579064422562) (lf 122610110881943) (lf 3195179) (lf 1053944579064422562)) (node (lf 3825639449) (lf 69825364451359) (lf 3424627) (lf 3825639449))) (node (node (lf 86871620378770) (lf 140200551866543) (lf 16980484269) (lf 86871620378770)) (node (lf 53330676293657) (lf 14832738507) (lf 1720444884832075870) (lf 53330676293657)) (node (lf 7449468971) (lf 52233044189259) (lf 3375425) (lf 7449468971)) (node (lf 94905178115550791936065562) (lf 140202699612367) (lf 3408255) (lf 94905178115550791936065562))) (node (node (lf 10404368998033204142098) (lf 869299194305118368) (lf 7449747505) (lf 10404368998033204142098)) (node (lf 11476967587) (lf 14966972619) (lf 3416479) (lf 11476967587)) (node (lf 532529) (lf 999920078253867162) (lf 3408215) (lf 532529)) (node (lf 33539064504365) (lf 123709890961569) (lf 1474612) (lf 33539064504365)))) (node (node (node (lf 13825851550) (lf 106115557138589) (lf 1941669) (lf 138551351017536)) (node (lf 10805813397) (lf 1630279) (lf 8389566517) (lf 10805813397)) (node (lf 58827831861283) (lf 14430134419) (lf 3162395) (lf 58827831861283)) (node (lf 846777897163571348) (lf 1135028616763637916) (lf 3539303) (lf 846777897163571348))) (node (node (lf 99516339658901) (lf 4228341807) (lf 1071985919098699946) (lf 139652607492186)) (node (lf 12819112095) (lf 120410282221763) (lf 14020088513050675347548) (lf 12819112095)) (node (lf 11611234469) (lf 999917878962077846) (lf 3359031) (lf 11611234469)) (node (lf 4362543157) (lf 123710025195735) (lf 3449251) (lf 4362543157))) (node (node (lf 84628054252200188107210760) (lf 1144019871287689374) (lf 8523735147) (lf 84628054252200188107210760)) (node (lf 106113677910169) (lf 15906513101) (lf 14093884496544365527102) (lf 106113677910169)) (node (lf 16040468655) (lf 104576584816600607743361050) (lf 3522881) (lf 16040468655)) (node (lf 105015911276715) (lf 8265145767599913156766) (lf 3539327) (lf 105015911276715))) (node (node (lf 837756402579759250) (lf 1597507) (lf 202317387923504) (lf 837756402579759250)) (node (lf 8338730055520019054755) (lf 16040845519) (lf 3547567) (lf 8338730055520019054755)) (node (lf 1466419) (lf 1810525) (lf 3539287) (lf 1466419)) (node (lf 35738221977629) (lf 1013431976714764448) (lf 128654940913716) (lf 35738221977629))))))
set_option maxRecDepth 524288 in
private def p1831535 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x7523c8c0c701011e3e06080ee8f1b05940b480fe8b07007417b843f0b0604ca3c5c4ad0952183a3c4c0d707d91e1e25584a90c751ba620486e88f0317543c0478588ba10ba3c1c0c700fd1e0636486048bab090c26d45c98616002c15945c385fe11d42dfc01907c516f620b85bb831212722dcc4ad094e184a065c0cb00b516de02785e88b6b12ac256860a821f03dc08745a7846a06e4134459385920a522c1c437028610fa2c0c0d7038a09ba087c13f021d15f60c282350372069c2aac53f04d100362aa800c8003155400044f38b4e13ca2b2c5a70ac913c62de84f08a3316f428c45378b8614da28bc5c30a2d12562df84948ac317242da45518b92160a2a6c5c90a9914ae2ea858081eb158407a45278ac2154228ec5610a39142e2c9857c894316ec25044958b6e1252284c5b9092903d629580f48177149c05d400d8a160032283c507001913ce284800c800313cc00044f189e20002346c4170d19157e191855e8e3f0c8c38f4207893e081a35cc4b30d711c7624f871c8d2f127c34b46578966195a3bfc4a70ca9144e0e385128e7f0b5439f41c181ae0704135477d81520e843bdc01304611de616384368eef052413e453d8b7e14f22d1c3b30c4914362e485a2802f143400b470b8792139a15ac2a50e150a6616a842285030acc15a82810531081e1c4820709851dd622184c08ee70e04312471786161c5c3774771869e12923b7c64d09391db625384c089db13b400046fb89261bea3b5c211099903ee07d80f903cd1da62558767870212fa3b2c04f0bcd1d8e20684268ec304c40f3475f85fe007a3aec4430c511d6e18d849c8eb302f404b80ee8eaf038c03d80ce8e2b11e42cac7150b291d5618a86248ea711ec26087358b8e16aa332c1ef03ce026c332466384b2198a12fc375029a026c343801484bb097c00c825c8b631c5c32b459b809e0d2419645998e6a1362246c42b0b32166c2df85b10bb2151424684d88ea30e5c1cc80148e9f0044009822a8e9b0c2c22e844308f11d2e0d0819d014a01023a4c60f03ea18723a3c1b9030a08d40d345b58b6a12523a2c73908491d0e1ee83db003d1d062738255003d17061bb837905260b32286c5c10a191cfe14482cc8e7b060c0ca473b80d601b4013805a8e7319fc0d346ef894e1bba39bc4a7097d1cd639a85da8ad716fc2b545498ac2152239ac67d0849157e002802f0abd1cce25784d88e6300d403f472f86521094396c67d0af515762d7855c8e0f0d14383472b8e02135a394c201093e130a2d7c5b10b5d1c9e0c5849c8e4b08dc26c46c588c20a9436284d68e47000c00383248a23144400b45918b261642390c4a9088612fa38fc00500fa157a2d0c5a108610fae06b86fb0e360faa38ec4ad03f2130a298c4ad0a611c6e2ba858a891b12340d347198d2a171238bc4790ba7174c38ac5d50b511c4e23a84368e23061c0f4470f8d9a135a386c45d0e1710242124709869e1b4237bc4af0ded1c1e18583e889ef125421384f70b691c160d387038bb2150e2df85428e03176437fc5bf0b31151e2be85930a8d1bf60bb81188df7013c19546f982ee11ea37bc45f09ad1bd6191807e8de70e3c267455f859a0df227fc4ff0abd1bc623484248ddf0eac26b46ed861611e2375c30b08fd1ba6234842689db170c27645058a0a005a373c04f03551b960c081a88a07140c00646e3854a0ca2354c31b0d5115c62e08570806300c402b46a1844a1a82370c31b073d1b7636e839708aa132a36ec6a70db91b7e074839907fd1b7626584cd07321a8236dc2e105391b66111845508ae19bc00a86d7844a133a111c4cb099a088c337c3950cdd1b5625886c88adb16c42b646b984861ae2369c23d09b11b460e484a48d9f12fc366c69f0b891b2e1d586c9847a136a363c3ab0d721b1634c83288af316fc2bc45758baa15d208dc17702351b0e15284248b13103c24e4513830e082c0ce44f58b12005c27a85128d8316542ea85688d5f0c6c35746bf850e0ab235ec221099d14d627f85348a5f16fc29746bb898613e627c853c8d730eac26d46b789ae1ad634f858a8d67059c00f46b1838e129229dc5c90a751abe1df833a8d5b1a7c26c453f8a7e17542ab451f8b82147a355c4db05da1362287c01700ee143c290c5c30a4114c60fa84c289f713ec29846a987a20b1c1be46a788ae00522e3c5c90b8d1a2634485d289ef13dc2cb46a587460cea351c3c906751a8611180148d3f17542e9469d87a60d022a5c1d30a0314042a5456f8a6613f627e856e8d37112c26646998af216fc2ec4697830607e40ca46958baa1652349c2e100291a461a884a48d0f0b5c343468f85fa1a2a346c131087d16862e285d50b411a2e0b5801e8cab127c32a46898baa14b2343c2d909951a1624d81db06ed1a0e09181ea8d03096412b801e8cff151433ec5b10b35194e32980008cf701f41bb4679809e06a233bc3d7003d19d608784228ce70dec338c32306420022337c393002919b610d86588cd7086c10c80148cd30634333c18f0011199621c843f029a0b6400a466388da1986235801e8a0b143c277c00d09de141232fc45d084d197620a82c90879196e2ea853e8cb3114c22880148caf090c26c465584021302329c01709da170c28746518a1e005a27cc4f90b95193e1468289086d193618e831f0011) (q (ReplayFast.packedGroup 6 0x143e34a85750a1d148e1a485228f5f104c211465985c602a400a4317862e1eba222c097010110be10c84cc8453196411484ce856f120c2408445056e10ba3edc01f07ba1aae12a84e682a710442098008816b136435580b502a619423ecc1810366069a3ebc5f50afa17ca3eac7970c111f4e0d0802d0e9505d60ba85048fa302a404e81ea8f9f12c41d984d68f9b026c03f413f827e04ca3e5c2210146133a3e4c0a301dd131e10084c682c3030c0404111822205a40b047c7862a0ecc19547c5862a0e9419547c386ea0bfc21b47c188d60f5c27540b5816602d426d47bf893e05dc10087528ab3171c2ac47bd8a8e0cb23dbc4a90a9d1e960bb87a3861611f2082c1fd020a06523a7c05b01960324273416182c210e239ec16b04c11cbe097825703dd1c9611e818103661c1236fc543034d1b76100826880a706040d9823b00a606a20e6c1cd094902e61a880b88aa715240d544f383961a42104c4f30aa6082236bc2a50b351b060e580648d5b19fc3cb44f788ba102427b46a582be05ea34bc0eb00c91a4e1e184e68cbf0e9438345a7847a069a2abc4b30e4914f625387288a4f0d343584525894e11843a9451d82ee169a280c50b0b3513ee152870c87eb094427340f181e203b41fa80bf09cd13d6227844d002913be20581ab00a213c21ddc1f103450ee6196872d08510aa636082b280bf013c152800b0b3615ec2bf84fb0a3a152408c805f04ce06b2153c2a70552194a113c227045200521dbc4cd0996089c1148692876b07a40a081ee876307d42be40c1818203b21c1c44f089a06740d080a500290d6616b80148457165423d41fb8186015a0fbc4090cbd02e6075806c80ef08ac01c86a5048601da05bc6ad0b8901de0da81f90966060c1f2835900ee172c2e2853d0a021a7c34b81f703a6075412284d9020602e405b4077896607ec03b435989660ed435586cd00ed055e0ab865085a3017c28e857e83f70edc1da81f90966060c38e81fb06b20e0c1c281d509de149c32885df048908ae259818300721a9427a822b0c3e08dc0f981bf076108ae1d181cf07720d3411582d10c4508ae1c784cb099e1d3c0a6822b013602841bc840105de0c3a1dcc6dd0966185411b852508c21ab42ab42d18966060c1dd83b90766186411b81f3037e14942ad85590aae14f42a6869f0e7a065c0fb81d5048a1364081808b05a113d631586d7069a188c1d986d90c490ef627a83bc8dbb06c425246d787461b7c36e46a78f6e0e642674539837e14e2352c4b30e5d175625985d488cf1b741cc86d687630ec429241d183a21362122c4b3048a119c26c458788aa1a9a2a7c4090ac1152e1c783bf07fd14e625982370a4a1e9426d43b18ab615642ab853d0a9a1a7c0fb873d03aa0ec40e9452583e61eb228cc345054a143e212848f0651023e0e2808e83f707ec22484c089f3071406b826c82a3054408c43b18d56136408180b902ae02de328845f016d0ebe14e8422871713e40cb42d188be143c328417182e20dd2087c423021e10f2103c417093905c6063837a82730b4427740b78a6e048201cc0390bed02560c287a2811f08dc044c1f501ae09aa01cc62d0c4e00e40e780890b72090c312838107521c7436684da807318b401c862680ef060c0fc871d09820b4409c8077011e02540ea81970a7a153a03bc38b09e6161a01cc0890486073c2dc81b5030607e401c82070b96171429e85010a3100e61aa818303f200e426d85d90bae14f42a185c70a9a06a438e81d5016e0e1c03b403986aa060c1d585250072188c2e385e706360d3c3524039875e0ec40c181f90a4a172c2e2853d0a021a7c0cb81d503a6136401c81708a4b0ebc1d8818303f21c742608387027213bc328846709b217642eb853d0a9a01dc0ea4139830604e203bc18303ee065c27980230a4a01da09cc1f70272152c29c47bb8cfa14223dcc3530949022604485f68f67133c26684570cdd022604486268d4b15042eb81a909b6012435247b1846a18823b8c1cb0ee107de0fb81050e79022604484b30c5914660cb808b03a9143e29085370242075c0118076815f103c227842281131ecc315862d03060d5405783a307620ebc1d586230636097c1c9866f0f621b6422b8615046e07cc04487b909b2156c2ac853d0a9a065c0ea81d30046022c0b8c1570a1d02260f981830bb2175c2ef853d0a9a13fc0cb81d504d207041358023011205c401d85190a211ee626681f10d42185411b87ac84bf133c265825f06ed02be0c183550db2185411b81f3037e02bc26d479f844a0e4c1ca879e8f6f196426647b585ee1cfa3d9c5f70c4e18b43cd872f075218923d8c1b1038612941a785e68f5f0c6427847ad82ee09a22c0c1770b011eae38d87068f530d1431346998d32135a3d3c46109ad1e9627f85de8e5f175412181b50e061e5a291c2a50e5d02be2ec85d70bbe14f42a684ff032e07540e0826b0112008c05780770076146429147a3848606a23d0c40908d215842eb84d68f3f196435084cc8afb05dc2be40018002159a3cec4f10a451e6e25984b90c7d1e660e584a4844b132c26782250cb11e063138625074a188a322c4b30962182a31cc4b30f0118c632287990c720ecc318479987520eac31746458c8a18dc1d2863e8f2f06140d34795824a10ea332c1310cc91e4e307861d046a) (ReplayFast.packedGroup 6 0x31439f837c84c70f8c00e826281970274062807e806b032c42a803510c210ea065c855006a032c29488838cf60022440c213034510ee10e84370876125c0f1837a90ab00d420c884b019621542c1c0cd0b06007a42ac0350832032c294881990c20a7400981328f2b05ac3ca8818806b032c01a841910c21f84004832110a91ff638087fc845705dc22e84430455217633d885b06e91f8619187e0806b132c01a84190196220442e487790ee18b2431c8790072218c308488187461e2c119887f8c5a136c2ec86ff0dd218a243ec6e90c8d21ee3ba862890bb19c442e4745836a1d1243cc62b093e17da43bc5f700ee181a43ac34106720d3c0fd4873834a211c1bd48718c22192c03b860090c30b54144829c806b00d40658253083219c4430486783ee1902430c8670cee217201ac03504b91e0e2218648806b219c2108419019621841d183d707a61cfc338849d06f600d44238783013621be0c8886d834a21ae0e4832f8c52188c19785e690d313ec30b486780361cfc42448658c56218e31685f7104e181a430c0cb0ce20ddc1ba80c50e7e217e00e825a90bb12741bb8375006a216e144800890b311a432348578ce20dec03e800890ab0dec429c1e1093912de25b84b3095e183a25bc613096e1922423c029108d1e2e3c58611096e191a428c0390c0d1ace008801304590cbe027832e8197032c00386b308261084427801f00f603341bc873f05860a72427c18d02ce20de09580fe8a4720dc29146b381961aca426c46109b1212e0b581630871148e291864a8d67001c14e84130842004416a86b31093033406283788d67000c00f86b300fe058c1bd849b01fd211e04c807e908b17c4422849f0072184c304860f0bd61832422c5f90bfa180c2458840908713ec2ca874c908317e427d85fe8197001c209842101960af41d7483f8812109a41ac4090c51032e065801d003620d4131483d89f218a241ac4210826032c00d800700061d6c03f8011075d1d6e1eb83788a47129c2578646819720d4003841308420a743ad801105aa0f441e086950ff20c4c26580ca86570a9431940cb8746000c19580cb0686148c2f8c64b0c6a191c32185eb891613ea291c8370466188c31684db0bb215e4371432b865618d432385230bdd0cae4198233106e188c2f884db0bb2176c2bc85af0656013c2f5883b8e9a17b22f8c6490a4617c241cc11501fd032e00e801b04c2032c28981cb008a01a241bc4a70952192240bc695073a0c023adc75b106a001c14e881705aa1a541ce475b882606343ad4835831a007400383d70826108408a80ff053a078c16a83789067188c2f383470c4d20c60c081a6902f001c14e82d505b60abc18047e78caa1852370c213102d14a6190852885f7125c19e833b05f61f9a041c31b063e0274370808305c60b5c34a4759831600223a9c4430f7d1b761878404843b0bfc066868a828b05dc3a94143828a05ea09dc10b03410206171813b04f209d405181cb002a050c0f581e70eb202f40c7838f010104ee1718149002a1f440ac817a827300fc0cf40b5843e087400a40938402129c2ad85cb0bb21b74135877f0e5204ec05a809302711cae19180088183101406083fa8c1712dc25a860a89f311a439586e8841f05dc27c412d825a007a106c20f041a0052104c12703cd04f609e8208905f079c0f48129105b01e400a482b862a0e9437148298136020208cc177023214bc2ad851c8b33120c24084610b31209e24f807685bb0ffc20182dd061d2096386867f03511a3e1e4870b09c609643478339067e0c7c02b48238e6a11e234ec2f906360df434e8375104302744044305847a090c30f85130c210ace151830505651a8e1a686a2903f0d14371481d847a137240dc81b0c9612ac31f481b894e12c431e4133887a10dc0b28132903310dc40c843a8a37145c28d4819882e058c09942298452132a245c67d0bb616742858461068a0eac24586e28e5b0eac362432f854a0d2427d872d065d20260618808902f01e40f641af848606140d74815861e0fea387c4a70e1e1cda366c5570d9a0bb2409c34d0671204602783b8901f06142f9480d8192096a405c00f07412026017807e8fd3139c3f484e2900f1dcc31347bb896a1eec386480587b6200e23584e2900311b427247ff82d611ca3f4c0c90d1d017e1a4805e80ef135403b47df83261f7a15dc415057511c60dd87e888df026400a439d88de0074238439b873600441ce405f8372017a03bc19300ed1f7e26a80388f4312bc3d0452388ba148a15dc2bb0fbd18e60e78638898f127c2634105837e04122c1c2ff0b051bc620486f08ffb11a43994695882e1a523f5c2f50fd504fe07b813e83f700bc0fd42118422133a3a5c00302161d2a3fdc23d0fb11fe60c6849c8fef0ea41c083e88feb0a4c16546cb894e1b2a28ec1f50a391fce2a9859e8fe3085c269469d86361a723f7c18103551fb61c086d50d9a1cda36ac3a90da91fae14782ac832f08040c0819682eb05cc0ba467b864619ea08dc00b038a046a176c4ad03ea1302173c2e705da11e23f4c23d0cf114a616483748a47102429140d98a5203623f3c29105591f9603e81ec8fc7156413547e180fa0dea245c48b09ad1f7e226829b086e0bf414a47dd8c261ba43074695826210f210ac187033a084e10982150029))) (q (q (ReplayFast.packedGroup 6 0x61c43c81dd0bb2175c37f85c710fa17dc422887a891b03ec144832106f601e40b8848d07ae1a1400f448d891a03ec144832106f601e40b8828d01fa1a141d1801f07a20cae31685230f4e176414b87a906551b9e0c3820b038e1b9a246c0fb06420a240b883c1003e0a3407e803506f601e43428321051205c41e0801f0d260efc1bd80790746048e291800705360e743168113002a077423081230bb2176c0b686ff0b5e05bc443847b08861232373c1e702b209d2342c42105360dc61068371002919de0c3849c8c831b9c2f341dd8dee07721b8c1230ced0776364861c81fb0c840b887c310a903ee07d800306e203f43da837506ee217439686850e7e07740a5801d083220e2245c6490c661904230848b0d851ed600180fb01fa0dc43da837b03b6082620c849c81fb0dc407d8003006a03f442e872d031a082207ec7f1031a079c07e849c8fe31ed442b437186e2000c07d841910c21fc21b8c003006a1d84441803500061d8442b83710cce07a23b0c18d0ec11fc61bd81dd08791e360c687f08e5b0dd41bb82d510591cae11e861c83ab049c07f40fb8646000c43088a50996125c21083af05b6004c008831b055e218400181d5006a0a5c395878d01f504760c084f681f70e74291831b10f2126c18988110f5218b42f8862308c2168441a80fb00f607a40f781f102391686396864081f703ec0f8831b0f5217c43168523102d047608e85a0902f0cac2e5877481f7126c24b81e901f60dbc40b883690230c6c24d8313092e0c143a2801f106e04ac07d81ef03e208c41b7840107f603ac1a188a70bfe17e42f082a508122042453c62910f2060441a84950b961dd4315478d8842126c24b878c8b4312a422185a10ee9211610086148f1b139c27283d70f1a11ca3f8c13103dd075636d81d4860b01ec1e2837883ab000c01a88450fc21fc40c3841908420ebc2898011114607c40ea88a5093a18b418d88ab060907560c3849d115a19c40ea88af01fd07560ee812b03aa1d6c45348af822a03e43c681ef06de13aa456c7e1114922ae4468733847a1852182c8a908c2148c24688ab0e660c143ba85cb0dfe07da455c5d90dfe1ba2246c61d0c660a940dc848c9153148c32586210c921e0c22e8144906f20dc00f48a787b2007a452c6950011216e21b880f08e921160c382d5042610840f387110b0601f4237812710b516fe00e85be82b7056c325456b8486181a001c0030db6132a195c56b0dfe219c374832a9033184c2be8620891b08f424647318c96184c301849f00711c4e2be861c8d67203c3e1871282b7184c1d886208007108420c888b006a0ebc36d800302b51a5e1d1832e82b70b6c009801110c21b6c21084190e621acc0ad849d06360c8c4228045103201fc02d837907460cbc0e5869682b7218439884210832071c0d080c706460104368806304f605ec0ac815b01fe19c2448c3510d611ace00886b310ca1cc445181a30646031a445c035083210841d786db10c20044398849d09ce13941ec83d71122222c23947a98f52188a451c1a3033a0724020473189360dec0b8873091430ab419f45f388c2155a0fcc4c303f217cc3948604913f1e2c443889d898612fc221874883b321f438081d881971834065861a9137110c2d848998baa1bdc30747178e2e18323d8c7b10c25211e377860c90330f141bc80bd08011f0e16387c28cef05e40a7458187561822001c861053a206421b843d101e00440018847003611d2195c30b06560ac20ebc37706f60f5c39f41d589d619dc1bc41558bce160430a412183ae07540aa8120912f19f421448958c12185c11a87d4903f188c40f86269123126c3c686709117218442ac80f003d0a9e02882a690a708d430a484780fe04b417f8378901f10dc0b2843c824b11b409284388cef0be439f44db847a1812013c02700110f8e20b812d0871031e1ba80c706f5078e0c0880e818f031c42341d98c22191c2348656819711a42ab4035806a0b84065885506420a2414681e307c6108433b84db001e076400f82610ed60e841e088528d83210438c888a8c6f18dc30141d982ba076424e44db864200141bf82330cde00542918079014e028c1be85830c5a0e8c43c84db0bb2175c37f85c710fa222c3948615049a007c1e8805b0d820cba3a2c3c1060119de190867710a518de31b864908120a9422e81810e891d7e1be809d0741078e1468289064210f4425864f03c60df4066875e8cef095c33b485390a60df2447c12908790f8e06683e2910319a424e4583830e220212ec84b025210e421e82c708e9077e22e87be83b3077c0ec814e819700d417084190842097442583af000e160c065486d86c610dc17f84748eb30d8c270843681970c840654263893a16f43ac40cb800a0b24065425d884200d4170888f019a21b4448826307820e441c7801f002a058c0ae814f10ca02d412e4263819a098a448c3bf11220e8405380a910c606940e3825c91270e4400a486d90aa001c002888f006a0d841d1842108320b841e983c3093a06441db83a1014e02a443648918db20972447c03510aa0014190828901952236311862d054a1662445c7210bfd222605380a90345221e32384fb0c6920960278824910b05ac27148558842106401a82e1075d10ee138840283f307e40fa85f48197032c1be43e38036) (ReplayFast.packedGroup 6 0x916154842483a318ac0a2878b06aa074431685bf0c0e11841f2875d07f218cc1b88701048907463c5862d0f5211842df83030812110c41e81d10c45091626b84d9048a0b9c12383bc87f318a40e8c40909f6165c33e85c70a1a176c3ba81d108610c0e2458633091e16820a2c65d060605143154303881e0c6c1fc41458d8e18b432e841909ea113c0be84410b7216fc30384610b620c0c20080e902891d2e0e3871783121d2a366c1c906a200fc073806c8d8f18b42df85b908c21ea432e841908821b1c38b86088d8f110423086cd081e197436383f987f216f408846c78626126c1c181c70c2e090c363861a8833103c211841902160442345c6ff0af2189c31183ab0a310316273845509c60314402868a9047208c25f4145895a051430a483f87621852330c4e709c6094c12a8660835b166c02781bd035a15fa064c3490bcd01ae075835100d61cec06482768d8f0a9436348218636208419d483d8c121b0c33e85db108d20e60028056906f15ac316482186721fac41044698c5211a4316482d803600441c682bd0dd11fc637f86c28a13142433e86c28abf1fc430a445589c6157c273439388aa0e4c265455f8abe1ffa410c37510420df233cc5430cf1205e307845d10231be4302480b85f20b323bcc01b10bd1d2611a86788e271d24389453d85fa0be429e447380360064239469d88d61de22afc2fd0d3900be017855f06fa0b5c1bb48098932106c0ce478588121e123f8c2a50fcb1d1c33f84288fbb09643e6c009050f0c8c143425b817e096a3cbc7970c0d04de0a78136818b0f4c06480c502e20df23e1c3c3072203a4200441784ae105c00447b58252164e21c849903dd1606190859281971604065475f826203fa2f9c61f0be61842393c09f0142067a0eac18d03a91c1e0c681ec8deb058c0f446e986ea1bd41bc41ad8a9206b2370c20d049a09e2369c20d105d1b3e16186948ccb061c370801486cf125c1b3888e882f105c0c68664850f063c1434685830e084c4174593882a164a341c09701d9199e00d83c50b810fe620782c907f214a41be809d09e905160fa81448707107c1c142eb807e0692173c2e705d616b437f86f0822319c4393800881f303e4088465d883a000a309c7a7094e187c230881c8b870a94214453d852a0022217c6e9030219fc2d34421831e1f9220cc32107f30b2414a843705fa216a1cac695026203fc163843902d211d21a0c6cf09b104de0c3807d026e19ea143c07d0cf60ed40f4837d02fa02a416b83a082fb0e3444941718fd60d020b2c2c5003d053e009880a826f0df416b821301fb1c440f68163026903ee0a5823080ff0c8400f807b06f900d6217866e800703f401a84e701f604dc1c78171000603f41908287072a0a241be88090682001403f801b08320dfc42d862d08c2059431383ab0c4504de0b8800305120c8407e80fb05c200d409b86930ebd04de07d82e101fa10840b8800306420a2414383f9000e001420c837f006a0df404e807f002a0e8400d8019017a216c09b814f05ba128c13b814704f5053e25b817d029e07c440c81d90a7a22742dfc56b111914f623085cb0b8a1bfc34f872d0aae1f721fcc81306720e8425180a7015206944314371907e18ca0b8c0fd006a139c0b8430189360da41da428d8616189a0b8c421083203f407d82e1006a0ebc430800506420a1c1be809d00f60054447836102e202741ce837f0742204c43c828d041a0dc400f830106060fe413c816f0c5614f423e847f08c21e0a29ec5ab0b8e1236390862886c3084c0c388a2851b21e41bf862b0a461b0414685cb0b8a1bfc34f872d040222a4195c4610da50a3625f82238886082632485ff0a7a18720afc2a5085503f607e83d507a20f4c1df80fb06ca0d8c1b083a305c200d420c801f10b60824337822302be0a3415ac6490c42184c0fb867f0e8d0a3625b883c84130e8424680a90146148c316837f0fa2056413c87a70bb2175c37f85c710fa1ed40edc7290c29048e10681ea81fb03ec1d1837f006a03f434981230cde133427282190282116c445865d02cb188c31482b50b3a16443838626824703ec170803501fa1a4c1d080a9014e0f641eb836306c20e8c20c842104120ebc0028007003e203c43787d102ca139207ec0fb02460e3c33780fd051a001c2df83a305c21084436862d08c2076c25b813709ae17642bc86d902fa053c1138877090a207a0edc0fb02460646337817184321eca07ec0fb06ca00d407e412381f60d8c1d184190246170c21b832a81fb000c07e86670769048e20c80fb06c60e8c170837f006a0e441e083c507e60a7400a885b003e001c3168523073a1e9c2ec85d70dfe171c0918171113e223442987dc82e305e413c8113028205b2091c6850245057e10c868281fb063409381ee81f703ec002832105120a340af80fd06e9057e269837b02e212740ed87cc81fb03ec144828d01fa057c0c887c283af09e435284e483230f6419081d7000a1f3414483d30746001c2108209032221ac43947c382be0e8c07d8289051a03f4246c62d0f1622642ec86ff0fba090c43f415f81f60a24190837b00f205c401a848d07ae057c00f47b58cee17da39fc45d0c51057e210829b041200540ed81e5029e057c272472d90d21872246c48d01f60a2419083a3051a03f429182090c5a)) (q (ReplayFast.packedGroup 6 0x75e031831b0b1205fc0eb86150bee18ac3168461047a06cc25381b68417103c359847b06f5075e15d840f089619ac17784d280c7018c31141b78e0a1362069c38b0985018e0698249038e06dc0c3820b033e144c086824b0d6209440eb80630f71092e0698249038e06dc0c3820b033e144c086810b0496082c0c382bb105e0054237824f049a029c00f82c70ce5092606986d904921682125c6270c5217ac316424981a61b640db826d01a61b6431385f70c5618b423081b5094e060437785190bb2092c12485430dfe1fbc3b182a708550aee1eb82ba8a331c14426447b80f213d215dc67105750f5e22686ce83a3118426e40d3836e034c0e883d7028a16821f3c011001e11621ebc14504d90eb6207818702161d7a1c4c187042608540cf810d005203f201ec03d001107461c480d3028a07421cac6210c9619243c1846903ee165437c41d183a217c21c4c0d3036e061c1c38388858707241ca42bb881e1134161880f10b61acc43682bb06fa01f44524395830e084c10a819f021a00fc00a43898ce216221c3c40f030e042c0988395089e113433240d381a6188a177c66f0252223c12e836b03d509b6136868107ae200a136c41707cd05ce11c817304d906fe15285c881a706dc30a85f7037e163c2d685cb0bb20bbc23184610c5a0e4c23d862b098e189c1c383890c4e1ea414686eb02ea034c1d683ee85df0bbc30a447b872615b2177c62708f60bbc31643e78f82157a177c3930ada0a3423c41bf8bee15e437f82ef036e118431683930ada18ac30a8177037e080431386eb0b5616cc28c85c709fe131c1f3826e8a33207c24785c288f70eac40e42ef836e11ec177862c88f718542fb83930c5615b428c8627040206fc0bb86f908f616ac1f385c7098d11ee23d855d04dd15b63158441088615b228cc6ff0af21464313456d8c52103c20b869d0ad9157e2af801e87271ecc1c9866a806b00d4265456d803e09642af4417882e063c03e872e8abf01ec3c683d980320f643ee807f859201fa20bc46d025e105c20a82c9087d12b63c68008880f06e42d343e38bee0514123862a856312b4259864a836f06dc30386230562189c31685bb0d710ac636c803907ae0f6400f862b04a6139423681d0852f20fc31541b78c0e04942fb883f028a18aa092c607007204941e183a303060a5c1c784cb099e0ac43cf86a105be12dc311862d08d206dc1a8832e836f10142b580eb09be179c2ec81b70cf10ac630a85390c590a5e01c81250786064c43241258072157c092848303262142092c3d707b2049441a85b1003d04961ec83d7091e101c24483a3106a007c23681250c56112c2d44125803e11b43118193051a1ea440f82a50aee15ec2e3856d0fce0ac4220829707c6049433a4089811218aa2d4c4e50eb2132a2afc0390abe16a41d186070c5a12cc23084d70b770bbc2ec45a987b20f5c2d445b184a620022d4c01f04a6139423686d90b430744315455f8c0e157c31144ef881a13ba27cc4af09f10206040876a899310243dd448b8366122a08cc1b9023103f60c380fc810313240404599849a1b9a20bc46d082d11161e786aa868b0d14415425f84ca097a09dc189027502f605e84448a7f053432c450f88c61942242c5d90a8603163118615018a179a218c6150bee06cc3cb4243848618b2217c7650c450ef60a9849c811f023c31343558c520c2c44d43038c0e06be311862d0bce15ac02782a5035e06b42a2848f112d0bbe230868a85cf1004341837884bf02640dd85e083bb110423c413f901e04fc21e408990a618542f381bb0c4e188c30a85e7011214fc06240cb869a0cec3f48812818b06140dd8748813306cc0db85e4811f023c303402980520264020408f8c5618b442985e70c2a1e5c29f808e8073031401c80cb07261ecc27384e304be132c190844b0b0e202c3ff809b0eb5032e01c80c50f661b6432e866f029602bc1aa4039818a00e41c786f30726132c2258587013602842e0837905de100201cc0c50db2197401c831b10420d3c3d9814504be07c4337814b015e20643eb8469019618143078155837210ba065c6570bbe189c27f815480731b64065862d0f52118401c86090c1a181415283ab061605dc28785a908f900e63d480390c46121425986c5054a0eac2cc82370c35032e3d486d90cba0b9c15a8461096e0c0c20483bd0bb2077432b80ca85cf112c20c41458f660e4c11340c5886203140a282e70d2608cc271845b0b42184431a8601054a06d4356842a8b4310c4062814505ce078c34984e308b608cc2d0835509e617dc0da85b106e30dc433f87d48b6306d42f38629054a20922d0c6070d26138c235816b0e8220fa2aac6170ea618ca173c62b0862031417381d0891715543ec445586a203ac0e582dd00361cea218c14510c9031618d80c4884b0c6c1bb83750fd621d21fcc4610c9505b60bc816c877b1bfc3f883708763104c2dd435589ce138c3bc87fe828b18ac0a2865d06aa11540e8869309c61ffc23982f305f21de441687c3038e1ac405a80150dd2202408683f70eee108a1aac14505cf198412342a98762186a123c83f0c0d074631486271086188a0a2c62b03a20c6c0a2862d08c2091c2938813053e0aa4221870d0cfa1bfc2ed85ad0cae205a154c7130c1d091e3c586290c0e110c230828d0b61) (ReplayFast.packedGroup 6 0xdd442e8113030e01ec03c81e501c20054004816d02c9038600982d90ce9033e013806301c204d416382bb019e126c19a86d2826f0a940d641358a5219ec452847b06f1038615d840f072205f427a812904ba223c1b5812281a704d439640c7821a0d82023c6350c96187c023864680c7018c01380e102fa04dc13080c7092e19c4084884e818f009c070838d01a6018c09b8261003a1c7c1bf8035018d04de01380e102fa0dfc0698035050e0c04063c2470012104424e8187072a21e4291846103221b0406380fb054a1552063c1910a4604dc063822281f71cac19b872081c3009c01a80d30a46018c070849701f608cc3388261109e042c31b8461032204dc26c814f8bb2110c2a1861d0ff617fa09bc46109b217642eb86ff0b8e1cb444381358efe210207dc0e106420abc24d867b01a60e740318027006a002407b807906e603ec0f381270256005400f830d0e8903ee190849703e204d411880fb0492004c1d74135821619743d784410c5a185409a8523018e08f444684c0826b191c20481ba81ef0de41da81ef10c204ac07b801f0f5e0af422c40e1848e0ddc03c83750cf6018c0138009058a0afc187840101da0d441fd4047854a011a069c027006a103c069839102fa13d41b3888f04ba091c16487cc81a719ec29480cf01a601e41b984f51149034e01380cf09360aec294829d081e018c01a8379058e0c3c06982330e7a09844258671040e13d405083fd06a204da069c40f0f1a1a141da81ef086a19d2067c5290cf6075a063c5cb0b8a1bfc34f832b0e5901fe0c081b301a5018e013803500f6006c070806300fe148c0638233017e2234316861508c213642ec85d70dfe171c44381351092199c1698400818f01ec1438059019e0fdc18283770cce218415f849b05b200240f780f70f5d01fe013803501c2006c00c847500f601fc0638233026e0024191818f0b1104de30a862d081e06340988145070e10e40f6831310f211040f880dd094e1db42e2869f1099037631a805f0bdd031e03f807b050e12b203fc019003601fa031c027006a038403d801b00c6148c316846101ba08cc05f888d0c2a13642ec85d70dfe171c4438135018e212209ac37f071a0e440be872909861c7c020884103e2061c08681a281bb00d403d828702a6016406780dd026a126c19081ef076a00240be801501ee0c1416c8298826b12740c381cc80c7006c00c847500f60aec03180dd017e13d43da801481c3009c1a8801b01c20b72063c3fd05a6199a031c01b003211d403d840f05760c3c1fe839102fa13d4094825d0b2500d61c786f3006a084410d866b05be1a1c20083fb060a0d44076402780c6009c1e9803907ea018c01383d300720c6c1c98247084a053c063813503d60f6400f413580c6009c1e98039072610940a780c705de04d417a8153026e1df421041eb863616243e081e10d51031e1c983d304ae105c14382ef02a60bd2013c1eb018e12dc01386d90c5a1184313862b06aa181a063c0630636103c24e80270f3e07ac43281c70b7a062c32e841909ea107c10f81a5014e00bc06342d78dfe109a0f5c1eb05ae0e8c31684f90c510cde38c86f085af0cdc0318425029e07ac013831b048e0bbc17a8411001201f4143837d049a0b5c09a820d08410bd618d8247093a061c32e867485df0b8c22c41eb80c60cdc18d8247057616240c782ef07aa0f4401382f500c60cdc18d8247057616240c782ef07aa0f44013820d003e04bc00481eb05920d9410542ef80c60c6c1778424866f1b640134335849e0bd6126801e85df0e8403c802f06f902060408210859b18343a3861a855318443a3861e854f0444313424788261fe2103c6f503d907ee30087fb0c3d075e0a987f9001104de209813702a506ee30f88590c8e109c11e87fc8323064430f4145831a081a088c34b0bcd023e18d833906761fac15340278c5a009c0fd8039074606ec08881b10bb2150c0eb8145011d0766408847906160aa4321411183f6018c0138039074606ec2ec854303ae1c5c32e8145094a0cd4088824703b104462078581022107ee3168063069e1b440138039074606ec2ec854303af15ac21841bb88c218e426d84dc82ab18540dd85e6806f185401b85f6805f0b24004402780c60c6c0eb802f004e0d0c1a7862d02aa061c1d8849d02a604dc1d186130bb2176c37f85af05de219c316887d1076035c314828d05e904de031831b026e10920aac6150c5205542fb41918c8e0554300402783ae00bc2918063063612940d8862d03220e8c0e885d90bae176c2ef86ff0b8e16bc27f887d10ce0bbc11e81fb030e0ec4368849d1076104420d82fb01ae009c1dd826a83f721e42fb820110f50646031865d06360ce419d824b0fd6053c1be807900fa07ec00a81530da20b8c24e818d0ce9011e11e87fd0de100de0d986e4805f075c031814506f610442098037001201f430a85f70c5a18a4234802f095e0e8c39284d6806f0dec2098411093205140eb8063069e00240c8807d063619ec3f083d1066e0b3401b8011008d0bd61f786b50ded07460e886f70e5500be18d8339067600bc17a837c86f705140eb8063063612740bf86150bee18b43148469047a06cc25781b685df13e430e42a783f60df20ebc0630636075c136c1870b11092e18d83390fd60dd2124c14d0461)))) (q (q (q (ReplayFast.packedGroup 6 0x240c5849d0c9a188c15280790852179c2ce80430a160d14313406989061b0c38087ce806721e4085840f089a009c31284870906041c1608009031612743268033005a188c361859d00f2142c2f38345039201a41a88626820f042c080840f004e1894241813f101e10dc33b864d0c461b0c2ce859f0cfa142c29a85db068a189c08387cf0c59041e23581070086046c2f342878b22091a01ac6210402110427a86550ba213fc01a82330ec2026c3c641138c7e0d1c089426b892e10e417c843c84bb125c18e831b087210fc16c82ca84b70ca419683a50b6d09463d58344823b08a408e86a6849f1894313862303761ea432f871b0dc5082e2f085fd0bea0586185820a8073004401c816103d1092e29187a6849315e40dd881e848f18b43138625051a1fda121c1310e0d08d624d87d282db0ea4313414d829a189a090c16d07f501ce29b84ed00e60482118c30b0702208a117c3150a11089e22285b10437007c1e688028103094404040fb829e1c2c1e480fb08ce1de412d82dc829f053c2c383990436133a111c77909ca0bfc2734217868e0faa0f2c625085e12c423081e481fb15e440f409d830e085c26684cf0d36161c22b809d1112042c07e4149838e049c11086bd043e119c0a4421f8442049c0e385870433107c1754149829209dc27380a30f1d052612a82530f9209f40a4817a8417035c1a583f084130f2407d41fb896a153a087c44b081e043a0bcc14f0cda05e20f5c4d9036e176424882d683cb1f1c1d98698811f0c5425883b30d89017e047848f00bd07461d581d082db028c07641418a7e02a420a842305c20a2400a8141087901ee0b6807a83c316c440287da83bf0c2c00580d707e2163c0ebc52f0df907461a381d082270c5408941d183a21b2a0eac5ef0c86187c31e863501ae05f4005804f05a107462ec85430af21bec23841bf804e06ee3aa8622835b1ec412184da832f16dc317419189b2135c0c883b30c45064611e8618831f0a8c231842a827b129c39b84c3059e023409e418d8c42180c0cb864a82fb013c1a387c482f3133c229875082db15a42ba834482cb0a84151865282a7201c315414f899a132c10c8750829b0a341f441458df2174c32b413b8932126c14a4135804e0f7a02dc00500b504ce17982ff0805049e11084cc824b1334265811d872e089a089c3e5064e18fc318838107d5032e24d83c90195024e2a18092821311ac15640b3881e13d4211810d02160d6409940b1816602c40d44107803e111430a40fb910a1c2a07bc62b0c0e07d428e8559098903163118607085e1ef406240b7816e109a075c2350c1d038613a827b041a02d40a680a1045d0226044860681a713ec31140cf81aa09aa03fc20100fd031e25481de816f16543d2408f80f2124c02f407d8e2a1b0a03dc347037d01e615281bd009e1fcc21440638c82188a01cc0110ef500d63d68620805f08f40db4027806a00bc01383c300721a4c12c825707ea138c021801f05f20bcc1738079071a0e440be8323018d010e0e48690806b009c01783c3007200d4349825907ea138c03183510d0211ac17c82f305ce05f403c849b064219c41b486db0212049c3d7804303d901e61be807d03c20ef2031c3c30d26095c271865d022a1a0417983fb02fa018c24b867102120752031c2f9048e0df403e81530a79011e1788402805f009c01783bf069a011c3b8808e808f009c01783bf00720c6c4098047030e12741488027077e00e40c3831b10260d3412587eb071a0e440be837d042601f445181070011011e013802f077e00e401a887906360efc01a8813053e0d3412587eb06fe0e440be80630a4601e41ca80fb008d01e6291864b0c3e191c195870103ed01ae3108603040205dc24540598c96187c30081fb07f206e40c085450cfa109c24481b6808f21342eb85c70412110c39b404387ce0922017c02f004e04941f18039078a011c181402f804e01641e083c5005e010c1f9838d02fa007c0bc86e08087009c0178059078a0e8c021832f008f072c07583510e75010e01782bb041a010c0c38513038e16640868143033e005404f827c8087009c01782bb041a103c02c804700860db4164888080870aec106840f07821f84105885b00860dbc27a80e90155011e0e5806a805f009c017838f02fa01641c8838d06c60d941e283c10746018c3168047030e084c103801e80c7103c09484f50879011e02385230c26053c03c402f804e01641e283a300c600bc19740798f4e17642eb86ff0b8e034a031c02700b20e8c1a880630c5a07442ec86ff0e5a1b442ec86ff0e4a2102031c02700b20f14017c0630b120514105818f005d018e190832306de0db4004868d0e7a1e3202cc0cf004e018c01a805906fe0e3403c823308aa01ec0e38717071101ee29188790c5618dc23080b7091901e6013805902fa0e441c6837f00c600d40678287018e21e4315845501c2123c3168461091a0b5c2e54059804e018c067803500b208cc127824d08aa01e418986710e96148c43c807b0c6d01e633d824706ea059400440598cf6009c03180cf073a00d402c815300f10166013867b08aa01643ab8313093619c407b802901c2071c09d40e18a4621e403d8649023a180a03dc46100f6060431188350a1101ee42085e10bf21674152850080f319ec123849d06ee) (ReplayFast.packedGroup 6 0x1a40f182b5005e13dc30e402f88c200ba01ac62700ae0d3c18e84a5036200d41e484e709c6020c3ff813305fa01da041c3c9100a042416e807780c20cfa01ac64d00020c6c18f8313103602140c0803508c201dc01c860509ee06dc30e82330f1a1d8405e809b01061e441ff40858bea180c230823d03d500e60c0881b036600ba01ac31b10361934325839502b606d40988035007209ac1e580a280af015c31380850c5a0c4c18d85f70166015c2308625096201f408880c10d6e0532060c07d00020dfc0a982110c0e08940c187a10c5102ce02b8085063602cc088862d0c2a179c146862500fa035c1f7858b0d3e1b52059c62700af02cc233834d01660304252808500ad030600d80e307960b7202bc31b10360c7c18e849b0626125c02b80c1067e1fac15682f10876100c1fd827301d202f436d839f03d20b8c0f18423027e023a060c31b063e193424d83c7003e0264095824d03de20a40f340a386360c7c32680a3043a1e34414876081670d340e6409d813a04cc1798120815f0274054c0bf05b900e618d831f063a193424d849702621a5421c826b0fd60b2c23a816b00720cfa04ec2dd002203b204cc00110ed021618e8099015202141a6820907921a3c40687791141021605480850d02201418d83130139021604c808501521de404c80a9005607343ff833309c5021604c80a90636054c1198001010a02cc2c785cb100a02bc34085b503f1021604285f70a8620c2059c1530b1e172c10580af0f0e076a057c61f0bde058432140a98152139a055c4ab046102a604c83330399028e326812d04b9026618d831301320f741ed801f0b62027631286290bee12d40c0808e8133139c12a8253003e20141fa831b062601a40f1808f800213dc314402b805600ca042c25f013217d203cc493091e0c5403c85e880fb05b431240698c16183c25c863a80c7190444a401185ba0044051881480970d3407d4033818200ca020c21909e900b606681348057027422582290d360edc05480b280070f341484001800618a40fb80270c4a000c39f802b005a189c1468001094a0d0c31485970b3a167c37f850d09fa142c29a85490b5a0adc1a2874d0c461dc42f3800b05660a042b185650942070c24381ab034e01340a880168003000c3148487090606c40e581c70bce04442fb800b048a07dc15085970b3a167c28684fd0a6a152415b811703560a04081804b000100b6243848309e6179c23388790a4e01e4311402b800618a4243861503ee06e42cf86ff0a9216b420381a70e8e18b4119860700561c2c0318043029e21e2015c61502ee1cfc146847c80530bfc09a40098ba61bda001c0f110f200b400180b50c2a084c30381f10af9000e004800301e2010c43c4009800603c443c85e70012061c303862b10f2121c241800b00f2046431185270c2900260788879081e002401386770c4a00ac31680290216193431180c9011d00a60788009005618b443c840f0cee068c28980290c2a090c11e864d111900ae0788879081e19dc2f38003090e120c11386150056068c014824300f21934311402b8bce071443c84870202042c08d864d0a5a188c32d8640801303c4001862b0c0e00243168227107d002600180f10bce00b40208101001200aa020c879004e189423080690c46149c30a811b0d12155a015c0f110f2103c0ce8423038e110430a846102890026020829c800703c443c80030056066c0c58199030e0024016810d002a040424080270736054c07b861500fa189431380f10c56179c08881bd0016021408b81e1050e14ca015c02d01e221e4001810d002a042c00785e70c4e103c013802b0c49021e3268676810b179c243862300c6151c0be404185161622004c0f10c56111c01688790006043400a8087089200342b384bd02160404313840f051a009c1cd8041030e06640c5819b0c0e15f4004861500fb0394055806501860212020c6250c4e003c2f3802b80f61dbc311400f839204e2004c5e7022206f400581170ade0a02001c62701e2103c315802d0012003c22084bd0c0e108c1d780030c4a120c327845b0afa109c30a859d0cfa142c2ed83450cae188c0f0862c8013003c0048606801f189c0788879005a121c28982c3042a061c2c186150bce00a40d881e90466083c36f855a801303c443c802d090603e40d2819d005606240078009002a13d4020828d015e1c24327862308b601f207cc1c7052d003e007887901f2071c087c1a5013e041e13b827d02ba05ea07cc1cf0c56189c240861501ee009c3b940f1805a00ce207844b0d36132c0548015029605041d7402d805a00cc060c45109961a1c170810e806700b422881250c4e049c30a809d0c0e009c31284830e8e1f942a28543054a19f42ec8623084e1b5422d862d09c61d0c343879509c900b643c840f089a009c31280130022120c240803308460b5414d80c10c4e054c016862d08c20ea408384d6805b103c013843d01f2098c24d80f1039206740d0802d00120c941d681e1045903c62f38111046a06c40e381df0c29030643c840f089a00cc21182db05c20b5400882890c5a010c113880f086e0304078846b08020a461e7801e851321e401386250906120423080690c46149c30a823d09b2041e16b85d8806721e4085840f089a009c3128487090600cc22d84370582)) (q (ReplayFast.packedGroup 6 0xd3425283e5005e018400d83a3007d006e1a684a500c201240d887710006006c0a780330c02180c25380848067000c3b8834d00921294030801b029e06c41f2805d030200cc32586210fde080424f806b02ee15042a28543047608e429d867d0ab606340c7826f002e024406c40338c2617642a181aa8037000c1a684a50362181c0d6801b0a961e6c01982b508c2137c2ec85430129006e0d680a302b60164413808480070f9403484a50006010c00d802f0d460184023401b8036012c001804300ee011403681e308ba102400081bf0a1101b602280770006010c03484a50396009c0a7806d0c32187c2fa849f0302020a036c14f008a01dc001804300da0224300406d808a053c03b802700f618f40c080010105011603b800300d2006c0258043094a072c0d880270c7618742ff82a5030201cc036814f08b6191c3df842b093e111c22485970b3e08bc2e38549008a1ca41c2850680e70604152861d0096181c07581f30e8e1f942a085450906102c206853b0a9a19f4082879303a6057c0c7807300e2055a03bc01b00ee18ca00dc00300d212940e580c1017a004420782231096006a03bc003008617e403484a50396185c0d8807b03ee18d42cf814f0a92225202fc63308ba0dc2023c3c9007f0ce402382dc8007000c01f822707921a5a01fc22700d2129427184e70ffe09c4099400380d200fc06080bd0022103c3bc884b000602ba01fc069007e0f2402f807708e6027202fc0690d1d00fe013803f0c32185c39685e5054a0c54280859c807f188c02f80270126181c0a78079011200fa049c2a5106a1f92044c22b09f501ee22180c680bf017c2f6401f88ca143a00dc003003e006c054407789d21de4057406d89ca138c12b800280d30d34311807b00d208cc1a681bf06a20d0c03b85410aee1b8c1d180890c0e06140df8027034e05540de86610bd201b42f7408980f601a42718467044600ac3ff407780f6181c0348233069a06fc0008351011206140258561081201dc2f6857f009e15240de81a881130a9403d834d037e0d441a18227018901ee03d807f829e18aa03dc0c100960d340df83510686009c197807b0b2e167428586230b8e143403b84430f0a0004152832d032e0d5c390407b869a0304069862880db00040368077054a132203bc6d70bd901b600085770c5206143db4069817a0d341a8869709cd01963f184c2805b0bdc016405b834e124421340098886117c1d480090dd9015e0d98068808b12442774041893e015a01ac4d5049500c60e88112803b127c03f4005800a011200cc62d0c46179c1a481e480230064008844b004e00d431685f708c2206c26c85d90a8606d4418401980ca08cc02d8011004e113c27a844d0896103c20e8837041a01b410680010882054c00c8279012e036c0f481230cd204bc21a801f02760aac020401982a600040bd86a502b2007400c81e7087e0f8424d803102e20106318862d00ee010431a407788c21c3a036c0e9020e09e4251817b02b200743e886dc80cb0004119805b002200d422784f5089a112c22080e503960194070827702de07c405280b90e62149443840658396083408340398c5a118440d8615037200e4042405b8022016c399862c80b7112c00880271036110405940118896009c0088035088201940f081530c56189c30a800100b601b2032c011004e112c032406d898e1da42fd40658f02054c127406381fa172a02dc1770e6a1baa020c63d0c8601ec2f7403f81ba187a008c0c1017a089c01384f5089a103c111803f01ce0d4400880770792000c1e784e1014e058c21f806700b60b2a01fc0350182078c05e8233044e112c22081cd069a010201ac44b0882024c01a817f030e00fc1138043017a032c1198041837e055405a80410b96150c031404181ba000417685e300be182201fc0350316024c044806d039213d401f804101421d3c032406d839213d401f834f00da028402040898896009c0a98035030e024c220808903c2185431585b501ed022604483530d6100d6049809f0182112c22682130186026c207849d004e1394271803507460eb4326883302a609242c7814c818711b42358433003e09640f340c1817a096412b821a813f026c04984f5089a107c1c184a3111206c40e380c100ee028404f81a281831134013840f093a088c3fa844b0882030406184e509c610fc066812c81871274189864d0002054c41981d50b6a12fc2e585430af20b3444a82a504b50306207849d004e112c220845b08da10cc08a80c10c9a00040a9883303aa16d425f85cd0b5e0762060c10b01fd02f627384e508da000a05ac617026e179204dc1c90705024e049809b089a084c013844f0896110405a82330e2211bc20f8582816b206c059c62d08c213642ed85af0df21852049c09b030e113410984f5038e144c39380928137112c013881b09ea110400080b5035a056c05980bd02a61b340aa809a816b113405a81c7089e13d420f810e817b11841a0409384fa024c13b40b385521c0c2f940a3856216e4308409b8c0e18b441b82b1030a1462049c15d0285020e1528315099101de1ff8405079a0c3a034c0930fb1015e35d81948097009c02b804b0c75015e25a8628809712d4312403582ce0452017c0570ee200d402b834f00020c6c18986270096129401981b1029e) (ReplayFast.packedGroup 5 0x146c02a4015816208ec032400f805618ac30a80270c4a12ac0a98001039e06ec0368623001e17dc0c08729040206cc00e85cb0b8a01042a184950a56014c079835d06b6008c0338006801f009c0dd86250056054c315806d0956000400781f100c6130a007c02b0c56009c0dd86270c2a054c0368623042e179c0e4804f030e00c431284ab001e067c01e84150cee0a2c14980510b8a14ac1ae806f03da07a40948663002a113421b4051806200ac3158627004e0e6c31280010ed211044478437002a11ac18882e4806300ac31586150c4e009c31284ab02a6000421681cf0c5a01f43f686c90bb2175c2bc85c70aa2130c39481f1040608142fb818700e606ec027862306ba0d6c018806f059e179c0f482070a060724130851f0ae2067c056803d00ea09fc02882b905d20cc2039c02b0c56009c0a9862509561854316807d0d92175c2e385dd0b2218ac25586150e5217dc313870902c2179a012c175036609bc0b981fd0a09004e012801280bf08e40d3405d80ae001201ac4bb0cfa1bfc2ed80730069015e001862d0c2a08f402b4013804206a2008c003081e0044440805d002500b6008840f010e04c41d6843902d20452014c6610022103c016802909c2037c0e5827b04ee051c3524045888602aa003c023011601d2002c62b000e01fc03c85f70006047439f862d0c0e12cc132800500be12941a684850089017e0d88607023a0614001805e80f301fc00181930131017e31686290ad6011a003c62b08ce1852002c351094a072c0d88003000a010c316814f004e00ac30381ad00be18940038079076614e203cc61d030a011a03bc02306b901ce22184ab0b4a172c3c28357097d01b63138623074a01ae013862480b7118402d40698c5a012c40d81790c890176147805c805b1394016843680bb0aac42d404f8e4616f2023c73903ed00c618a804f00620d1c3e2857900b900362a885c70002054c39084bf09860d741ad8449088e023414182e9001a011a033c2850f3901860ff80ce80bb16142e585d906ba0d6c2ea813c80b3179c02c8622800f001c2fd4059854a013c1a481bd0b360ee42bf84910aa50126303807d0ba9011e2b982b8808b009c0c8403f804e00fc31680030976054c2e3871c807f064c0e784d5013100e62d186228067071c110827504fa02fc3e580ee8037110c3b34013869a0c74409833d079620e2003c4b109aa001a002c005069a1b42003c5f503720212002c34d07ca00bc001877100361abc19d833d05f60f1c35f82ad000e004c00280e707e600cc21186750296134401c40338b0e00e2002c067080a029c0024013861e0b7c00986748037))) (q (q (ReplayFast.packedGroup 4 0x7d4001862d046e010c2f381c5001605dc13481d70ab500260c280d1009a090403881ab0a8602ea003c011001e009c3128007009618a40fb85970b8e004c31580810011004e31380010035004601386250002001c008400f804e18940008007001e004600180050c5a18a441a8469006a109a007c007001b1cfc3138835016e1852004c62d051a189c003873f0c52009c312804b00fa002426b862b0bb61dac2d781dc800f001c001862d004e01a4006826d005a0c4c01c800f0c2a08f40dc86c90bb2150c37f805a801f13cc02c400d800e001400183e5004e17dc02b84f3003200bc0084007800e18b4230800c800f001c01381e1037600a402c400d805618ac0138625095601f426b85d90bae1bfc2158427091e0032003c007005a003a003c02b0c5600c400783270c2a189c01386250956054c00081cf0bee06043948201036600742e585cd0b8a173c2e880410a861bfc2d7852b0b2213fc02f8015002608cc00b83a3074e13ac288865108b61484003801f00421d8c18b4021892a0d7c079828509e1007e2a181b300421fba00bc017063201da00bc1b3003e005c3c480d706120c1c0124017802e00ea00fc0d501160fb4137835d08ee123c21340178a2a145c00b801f060e0fb413387a2802718542fb81b3006e018400981c10076) (ReplayFast.packedGroup 3 0x4400283430f320442004c01107ca17dc0098625000a003c00a862b0ee200ac146873f0bce002c12281c30c521cfc0038607030600340478427008e0c64004859f047e059408f810301e900562fb8005000e181c01f85ab002a07843a68628802b001c303803f0b1a0f94123400f87ca004c00280070c0e20d40f0862d0056003c3154013800e181c0c180010c4a06ec31187a90f021b8c2bb81fb007e18a4015862a8023189c00180070131003e24f87de801b001c30384b900d50016002800f0c5600ac006400f800a001c30380010c2a189c01387730a62172c2a18746800b001402e85f6800b001400386070c2a)) (q (ReplayFast.packedGroup 2 0x1140a4862a800f000c1468009000a001c005862b004e00cc0b780490bb616bc23f8441024d002e00184d5054e001c01382470b161a7c0244003800a002400386070006149c44881ae8013009c312801107ca17dc009800b00120e8c1d4862d000a0784003860703061dc42f381c30c52139c11980468017) (ReplayFast.packedGroup 1 0x400280030c4e0004004870900da188c013862502a60942002c005043e0022000c0030c4e00040048005000e18b401386250d620d4c0f0873f0c52)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1831535 : (runProg 6 (evenMask 217) (s1831535,get4 s1831535 0) p1831535).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h42 h59 h60 h64 h91 h106 h114 h116 h122 h123 h125 h128
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u50 := (R u114 Z2541 114)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3917 u42 42) u106 106)
  have u66 := (R (R Z3918 u42 42) u106 106)
  have u3 := (R (R Z3957 u42 42) u106 106)
  have u67 := (R (R Z3958 u42 42) u106 106)
  have u8 := (R (R Z3993 u42 42) u106 106)
  have u72 := (R (R Z3994 u42 42) u106 106)
  have u27 := (R (R (R Z4066 u42 42) u91 91) u106 106)
  have u124 := (R (R (R Z4120 u42 42) u60 60) u106 106)
  have u115 := (R u124 (R u116 (R u114 Z2675 114) 116) 124)
  have u120 := (R u124 (R u116 (R u114 Z2684 114) 116) 124)
  have u100 := (R u124 (R u116 (R u114 Z2687 114) 116) 124)
  have u84 := (R u124 (R u116 (R u114 Z2688 114) 116) 124)
  have u20 := (R (R (R Z4037 u42 42) u84 84) u106 106)
  have u36 := (R (R (R Z4102 u42 42) u100 100) u106 106)
  have u51 := (R (R (R Z4117 u42 42) u106 106) u115 115)
  have u56 := (R (R (R Z4119 u42 42) u106 106) u120 120)
  have u68 := (R (R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84) u100 100)
  have u19 := (R u51 (R u27 (R u20 Z907 20) 27) 51)
  have good : Claims4 f s1831535 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1494,(R Z2485 u128 128),Z4061⟩,⟨(R Z628 u69 69),(R u1 Z1644 1),(R u57 Z2915 57),(R Z628 u69 69)⟩,⟨Z845,Z2005,Z3341,Z845⟩,⟨(R u57 (R u27 Z1220 27) 57),Z2332,Z3733,(R u57 (R u27 Z1220 27) 57)⟩⟩,⟨⟨(R u1 Z370 1),Z1520,(R u116 (R u114 Z2583 114) 116),Z4101⟩,⟨(R u70 Z673 70),(R u51 (R u36 Z1749 36) 51),(R (R (R Z2972 u42 42) u50 50) u60 60),(R u70 Z673 70)⟩,⟨(R Z1027 u5 5),(R u121 Z2107 121),Z3443,(R Z1027 u5 5)⟩,⟨(R Z1319 u122 122),(R Z2381 u106 106),Z3801,(R Z1319 u122 122)⟩⟩,⟨⟨(R (R Z469 u66 66) u106 106),(R u27 Z1546 27),Z2753,Z4142⟩,⟨(R u71 Z721 71),Z1884,(R Z3180 u64 64),(R u71 Z721 71)⟩,⟨(R u70 Z1091 70),(R Z2222 u123 123),Z3574,(R u70 Z1091 70)⟩,⟨Z1387,Z2410,Z3866,Z1387⟩⟩,⟨⟨Z559,(R Z1585 u91 91),(R u56 (R u51 Z2811 51) 56),Z559⟩,⟨Z772,(R u70 Z1949 70),Z3257,Z772⟩,⟨(R u71 Z1148 71),Z2303,Z3620,(R u71 Z1148 71)⟩,⟨Z1466,Z2432,Z4016,Z1466⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1502,(R u57 (R u51 Z2499 51) 57),Z4080⟩,⟨(R u6 Z635 6),(R u65 Z1673 65),(R u57 Z2923 57),(R u6 Z635 6)⟩,⟨(R u114 Z878 114),(R u56 Z2025 56),Z3376,(R u114 Z878 114)⟩,⟨(R u121 Z1251 121),Z2345,Z3757,(R u121 Z1251 121)⟩⟩,⟨⟨(R u65 Z399 65),Z1526,(R (R (R u51 (R Z2618 u19 19) 51) u52 52) u59 59),(R (R Z4118 u42 42) u106 106)⟩,⟨(R u70 Z679 70),(R u51 Z1763 51),(R u57 Z3110 57),(R u70 Z679 70)⟩,⟨Z1039,(R Z2191 u59 59),Z3469,Z1039⟩,⟨(R (R u27 Z1345 27) u59 59),Z2385,Z3826,(R (R u27 Z1345 27) u59 59)⟩⟩,⟨⟨Z474,(R u27 Z1552 27),(R u56 Z2768 56),Z4161⟩,⟨(R u71 Z729 71),Z1895,Z3204,(R u71 Z729 71)⟩,⟨(R u70 Z1099 70),(R u36 Z2232 36),Z3579,(R u70 Z1099 70)⟩,⟨(R u124 Z1417 124),Z2414,Z3875,(R u124 Z1417 124)⟩⟩,⟨⟨(R Z577 u68 68),(R Z1609 u64 64),(R u51 Z2817 51),(R Z577 u68 68)⟩,⟨Z781,(R u7 Z1971 7),(R (R Z3262 u123 123) u128 128),Z781⟩,⟨(R u71 Z1155 71),Z2309,Z3652,(R u71 Z1155 71)⟩,⟨(R Z1477 u125 125),(R Z2456 u64 64),Z4023,(R Z1477 u125 125)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1511,(R u121 (R u114 Z2522 114) 121),Z4088⟩,⟨(R u6 Z644 6),(R u65 Z1682 65),(R u57 Z2927 57),(R u6 Z644 6)⟩,⟨(R (R (R Z947 u67 67) u84 84) u115 115),(R (R (R Z2062 u72 72) u100 100) u120 120),Z3385,(R (R (R Z947 u67 67) u84 84) u115 115)⟩,⟨(R Z1263 u91 91),Z2359,Z3762,(R Z1263 u91 91)⟩⟩,⟨⟨(R u65 Z408 65),Z1533,Z2722,Z4124⟩,⟨(R u7 Z691 7),(R (R u36 Z1820 36) u52 52),(R u57 Z3117 57),(R u7 Z691 7)⟩,⟨Z1048,(R Z2196 u59 59),Z3512,Z1048⟩,⟨Z1375,Z2392,Z3830,Z1375⟩⟩,⟨⟨(R u27 Z490 27),Z1564,Z2787,(R u27 Z490 27)⟩,⟨Z746,(R u6 Z1925 6),(R (R Z3208 u125 125) u128 128),Z746⟩,⟨(R u7 Z1118 7),(R u124 Z2268 124),Z3596,(R u7 Z1118 7)⟩,⟨Z1430,Z2419,Z3879,Z1430⟩⟩,⟨⟨Z596,Z1619,(R (R Z2854 u115 115) u120 120),Z596⟩,⟨(R Z791 u72 72),(R u71 Z1991 71),Z3321,(R Z791 u72 72)⟩,⟨(R u20 Z1168 20),Z2317,Z3661,(R u20 Z1168 20)⟩,⟨Z1481,(R Z2461 u64 64),Z4031,Z1481⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),Z1516,(R u116 (R u114 Z2570 114) 116),Z4093⟩,⟨(R u70 Z664 70),(R (R (R Z1718 u2 2) u42 42) u50 50),(R u121 Z2943 121),(R u70 Z664 70)⟩,⟨(R (R u20 (R Z976 u19 19) 20) u52 52),(R u57 Z2083 57),Z3415,(R (R u20 (R Z976 u19 19) 20) u52 52)⟩,⟨Z1297,Z2371,Z3787,Z1297⟩⟩,⟨⟨Z424,(R u27 Z1539 27),(R Z2748 u125 125),Z4132⟩,⟨(R u7 Z701 7),(R Z1875 u5 5),(R u57 Z3124 57),(R u7 Z701 7)⟩,⟨(R u6 Z1067 6),(R Z2217 u123 123),Z3563,(R u6 Z1067 6)⟩,⟨(R u27 (R u20 Z1380 20) 27),Z2399,Z3839,(R u27 (R u20 Z1380 20) 27)⟩⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z1576,(R Z2803 u120 120),(R (R Z524 u67 67) u91 91)⟩,⟨(R Z761 u8 8),(R u70 Z1941 70),(R (R Z3233 u59 59) u64 64),(R Z761 u8 8)⟩,⟨(R u71 Z1139 71),Z2280,Z3615,(R u71 Z1139 71)⟩,⟨Z1455,Z2424,Z3883,Z1455⟩⟩,⟨⟨Z616,(R Z1637 u128 128),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z616⟩,⟨(R u65 Z830 65),(R u71 Z2000 71),Z3333,(R u65 Z830 65)⟩,⟨Z1191,(R Z2326 u125 125),Z3719,Z1191⟩,⟨Z1488,Z2476,Z4053,Z1488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1496,(R Z2486 u128 128),Z4062⟩,⟨(R Z631 u69 69),(R u1 Z1653 1),(R u57 Z2916 57),(R Z631 u69 69)⟩,⟨(R u20 Z847 20),Z2011,Z3372,(R u20 Z847 20)⟩,⟨(R u57 Z1223 57),Z2337,Z3735,(R u57 Z1223 57)⟩⟩,⟨⟨(R u1 Z373 1),Z1522,(R (R u114 Z2592 114) u122 122),(R (R Z4113 u42 42) u106 106)⟩,⟨(R u70 Z674 70),(R u51 (R u36 Z1752 36) 51),(R u124 (R u116 Z3098 116) 124),(R u70 Z674 70)⟩,⟨Z1032,(R u121 Z2109 121),Z3445,Z1032⟩,⟨(R Z1320 u122 122),Z2382,Z3803,(R Z1320 u122 122)⟩⟩,⟨⟨(R (R Z471 u66 66) u106 106),(R u27 Z1547 27),(R u56 Z2755 56),Z4145⟩,⟨(R u71 Z723 71),Z1886,(R Z3181 u64 64),(R u71 Z723 71)⟩,⟨(R u70 Z1093 70),Z2223,Z3575,(R u70 Z1093 70)⟩,⟨(R u20 Z1389 20),Z2411,Z3868,(R u20 Z1389 20)⟩⟩,⟨⟨Z566,(R Z1586 u91 91),(R u56 (R u51 Z2812 51) 56),Z566⟩,⟨Z775,(R u70 Z1951 70),(R (R (R Z3258 u123 123) u125 125) u128 128),Z775⟩,⟨(R u71 Z1150 71),Z2304,Z3632,(R u71 Z1150 71)⟩,⟨Z1468,Z2433,Z4018,Z1468⟩⟩⟩,⟨⟨⟨(R u36 (R u20 Z161 20) 36),Z1508,(R u57 (R u51 Z2502 51) 57),Z4081⟩,⟨(R u6 Z638 6),(R u65 Z1675 65),(R u57 Z2924 57),(R u6 Z638 6)⟩,⟨(R u114 Z880 114),(R u56 (R u36 Z2028 36) 56),Z3380,(R u114 Z880 114)⟩,⟨(R u121 Z1252 121),(R Z2351 u42 42),Z3758,(R u121 Z1252 121)⟩⟩,⟨⟨(R u65 Z402 65),Z1528,(R (R (R u51 (R Z2619 u19 19) 51) u52 52) u59 59),(R (R Z4121 u42 42) u106 106)⟩,⟨Z682,Z1783,(R u57 Z3111 57),Z682⟩,⟨Z1041,(R Z2193 u59 59),Z3486,Z1041⟩,⟨(R (R u27 (R Z1346 u19 19) 27) u59 59),Z2388,Z3827,(R (R u27 (R Z1346 u19 19) 27) u59 59)⟩⟩,⟨⟨(R u27 Z477 27),(R u27 Z1553 27),(R u114 Z2784 114),Z4167⟩,⟨(R u71 Z730 71),(R Z1900 u69 69),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u71 Z730 71)⟩,⟨(R u70 Z1100 70),(R u36 Z2241 36),Z3589,(R u70 Z1100 70)⟩,⟨(R u124 Z1420 124),Z2415,Z3876,(R u124 Z1420 124)⟩⟩,⟨⟨(R Z578 u68 68),(R Z1610 u64 64),Z2846,(R Z578 u68 68)⟩,⟨Z784,(R u7 Z1976 7),(R (R Z3263 u123 123) u125 125),Z784⟩,⟨(R u71 Z1156 71),Z2311,Z3654,(R u71 Z1156 71)⟩,⟨(R Z1478 u125 125),(R Z2458 u64 64),Z4024,(R Z1478 u125 125)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1512,(R u121 (R u114 Z2523 114) 121),Z4089⟩,⟨(R u6 Z648 6),(R u65 Z1684 65),(R u57 Z2928 57),(R u6 Z648 6)⟩,⟨(R (R (R (R Z948 u67 67) u84 84) u91 91) u115 115),Z2064,Z3390,(R (R (R (R Z948 u67 67) u84 84) u91 91) u115 115)⟩,⟨Z1269,Z2363,Z3763,Z1269⟩⟩,⟨⟨(R u65 Z409 65),Z1534,Z2730,Z4127⟩,⟨(R u7 Z694 7),(R (R u36 Z1824 36) u52 52),(R u57 Z3118 57),(R u7 Z694 7)⟩,⟨(R Z1051 u69 69),Z2197,Z3514,(R Z1051 u69 69)⟩,⟨(R u27 Z1376 27),Z2394,Z3832,(R u27 Z1376 27)⟩⟩,⟨⟨(R u27 Z493 27),Z1569,Z2788,(R u27 Z493 27)⟩,⟨Z749,(R u70 Z1935 70),(R (R Z3209 u122 122) u125 125),Z749⟩,⟨(R u7 Z1120 7),(R (R Z2271 u100 100) u106 106),Z3602,(R u7 Z1120 7)⟩,⟨Z1450,Z2420,Z3880,Z1450⟩⟩,⟨⟨Z599,Z1625,(R (R Z2855 u115 115) u120 120),Z599⟩,⟨(R u1 Z802 1),(R u71 Z1994 71),Z3327,(R u1 Z802 1)⟩,⟨(R u56 Z1172 56),Z2320,Z3670,(R u56 Z1172 56)⟩,⟨Z1482,Z2465,Z4049,Z1482⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),Z1517,(R u116 (R u114 Z2571 114) 116),Z4094⟩,⟨(R u70 Z667 70),(R u114 Z1725 114),(R u121 Z2944 121),(R u70 Z667 70)⟩,⟨(R (R u20 Z977 20) u52 52),(R u121 Z2102 121),Z3424,(R (R u20 Z977 20) u52 52)⟩,⟨Z1303,(R Z2376 u106 106),Z3789,Z1303⟩⟩,⟨⟨(R (R Z443 u2 2) u42 42),(R u27 Z1540 27),(R Z2750 u125 125),Z4135⟩,⟨Z709,Z1879,Z3158,Z709⟩,⟨(R u6 Z1073 6),(R Z2219 u123 123),Z3564,(R u6 Z1073 6)⟩,⟨(R u27 Z1381 27),Z2401,Z3847,(R u27 Z1381 27)⟩⟩,⟨⟨(R (R Z526 u67 67) u91 91),(R Z1581 u91 91),Z2806,(R (R Z526 u67 67) u91 91)⟩,⟨Z768,(R u70 Z1944 70),(R (R Z3234 u59 59) u64 64),Z768⟩,⟨(R u71 Z1142 71),Z2297,Z3616,(R u71 Z1142 71)⟩,⟨Z1460,Z2425,Z3884,Z1460⟩⟩,⟨⟨Z622,(R Z1638 u128 128),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z622⟩,⟨(R u65 Z832 65),(R u71 Z2002 71),Z3335,(R u65 Z832 65)⟩,⟨(R (R (R Z1212 u72 72) u84 84) u120 120),(R Z2327 u125 125),Z3721,(R (R (R Z1212 u72 72) u84 84) u120 120)⟩,⟨Z1490,(R Z2482 u128 128),Z4054,Z1490⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1497,(R Z2487 u128 128),Z4077⟩,⟨(R Z632 u69 69),(R u1 Z1659 1),(R u57 Z2917 57),(R Z632 u69 69)⟩,⟨(R u20 Z856 20),(R u36 Z2016 36),Z3373,(R u20 Z856 20)⟩,⟨(R u57 (R u27 Z1229 27) 57),Z2339,Z3737,(R u57 (R u27 Z1229 27) 57)⟩⟩,⟨⟨(R u1 Z376 1),Z1523,(R (R (R u51 Z2615 51) u52 52) u59 59),(R (R Z4114 u42 42) u106 106)⟩,⟨(R u70 Z676 70),(R u51 (R u36 Z1754 36) 51),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),(R u70 Z676 70)⟩,⟨Z1034,(R Z2112 u106 106),Z3446,Z1034⟩,⟨(R Z1321 u122 122),Z2383,Z3805,(R Z1321 u122 122)⟩⟩,⟨⟨(R (R Z472 u66 66) u106 106),Z1549,(R u56 Z2756 56),Z4146⟩,⟨(R u71 Z726 71),Z1889,(R Z3182 u64 64),(R u71 Z726 71)⟩,⟨(R u70 Z1095 70),(R u36 Z2228 36),Z3577,(R u70 Z1095 70)⟩,⟨(R u20 Z1392 20),Z2412,Z3873,(R u20 Z1392 20)⟩⟩,⟨⟨(R Z574 u68 68),Z1587,(R u56 (R u51 Z2813 51) 56),(R Z574 u68 68)⟩,⟨Z777,Z1952,(R (R (R Z3259 u123 123) u125 125) u128 128),Z777⟩,⟨(R u71 Z1152 71),Z2306,Z3637,(R u71 Z1152 71)⟩,⟨Z1471,Z2435,Z4019,Z1471⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1509,(R u57 (R u51 Z2503 51) 57),Z4082⟩,⟨(R u6 Z641 6),(R u65 Z1676 65),(R u57 Z2925 57),(R u6 Z641 6)⟩,⟨(R u114 Z889 114),Z2039,Z3382,(R u114 Z889 114)⟩,⟨(R u121 Z1260 121),Z2357,Z3759,(R u121 Z1260 121)⟩⟩,⟨⟨(R u65 Z403 65),Z1531,Z2700,(R (R Z4122 u42 42) u106 106)⟩,⟨Z686,(R (R (R Z1795 u67 67) u100 100) u115 115),(R u57 Z3112 57),Z686⟩,⟨Z1043,(R Z2194 u59 59),Z3508,Z1043⟩,⟨(R (R u27 (R Z1347 u19 19) 27) u59 59),Z2389,Z3828,(R (R u27 (R Z1347 u19 19) 27) u59 59)⟩⟩,⟨⟨(R u27 Z480 27),Z1562,(R u114 Z2785 114),(R u27 Z480 27)⟩,⟨(R u71 Z732 71),(R Z1901 u69 69),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u71 Z732 71)⟩,⟨(R u70 Z1103 70),(R u124 Z2255 124),Z3591,(R u70 Z1103 70)⟩,⟨(R (R Z1422 u84 84) u91 91),Z2416,Z3877,(R (R Z1422 u84 84) u91 91)⟩⟩,⟨⟨(R Z579 u68 68),(R Z1612 u64 64),Z2847,(R Z579 u68 68)⟩,⟨(R Z786 u72 72),(R u7 Z1978 7),Z3319,(R Z786 u72 72)⟩,⟨Z1158,Z2313,Z3656,Z1158⟩,⟨(R Z1479 u125 125),(R Z2459 u64 64),Z4027,(R Z1479 u125 125)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1513,(R u121 Z2531 121),(R (R Z4091 u42 42) u106 106)⟩,⟨(R u6 Z651 6),Z1687,(R (R u57 Z2929 57) u59 59),(R u6 Z651 6)⟩,⟨(R (R (R (R Z949 u67 67) u84 84) u91 91) u115 115),(R u57 Z2076 57),Z3412,(R (R (R (R Z949 u67 67) u84 84) u91 91) u115 115)⟩,⟨Z1291,Z2365,Z3784,Z1291⟩⟩,⟨⟨(R u65 Z411 65),(R u27 Z1535 27),Z2736,Z4130⟩,⟨(R u7 Z695 7),(R (R u36 Z1825 36) u52 52),(R u57 Z3122 57),(R u7 Z695 7)⟩,⟨(R Z1053 u69 69),Z2201,Z3515,(R Z1053 u69 69)⟩,⟨(R u27 (R u20 Z1377 20) 27),Z2396,Z3835,(R u27 (R u20 Z1377 20) 27)⟩⟩,⟨⟨(R Z496 u3 3),Z1570,(R u114 Z2796 114),(R Z496 u3 3)⟩,⟨Z755,(R u70 Z1938 70),Z3211,Z755⟩,⟨(R u7 Z1124 7),Z2276,Z3613,(R u7 Z1124 7)⟩,⟨Z1451,Z2421,Z3881,Z1451⟩⟩,⟨⟨(R Z601 u5 5),(R Z1635 u128 128),(R (R Z2857 u115 115) u120 120),(R Z601 u5 5)⟩,⟨(R Z814 u19 19),(R u71 Z1997 71),Z3328,(R Z814 u19 19)⟩,⟨(R u56 Z1178 56),(R Z2323 u125 125),Z3716,(R u56 Z1178 56)⟩,⟨Z1485,Z2468,Z4050,Z1485⟩⟩⟩,⟨⟨⟨(R u71 Z313 71),Z1518,(R u116 (R u114 Z2579 114) 116),Z4097⟩,⟨(R u70 Z668 70),(R (R (R Z1741 u66 66) u100 100) u106 106),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u70 Z668 70)⟩,⟨Z1004,(R u121 Z2104 121),Z3439,Z1004⟩,⟨(R Z1317 u122 122),(R Z2378 u106 106),Z3791,(R Z1317 u122 122)⟩⟩,⟨⟨Z450,(R u27 Z1541 27),(R Z2751 u125 125),Z4138⟩,⟨(R u71 Z714 71),Z1880,Z3176,(R u71 Z714 71)⟩,⟨(R u6 Z1077 6),(R Z2220 u123 123),Z3566,(R u6 Z1077 6)⟩,⟨(R u27 (R u20 Z1383 20) 27),Z2404,Z3854,(R u27 (R u20 Z1383 20) 27)⟩⟩,⟨⟨Z527,(R Z1582 u91 91),(R u56 (R u51 Z2807 51) 56),Z527⟩,⟨Z769,(R u70 Z1946 70),(R (R Z3236 u59 59) u64 64),Z769⟩,⟨(R u71 Z1144 71),Z2299,Z3617,(R u71 Z1144 71)⟩,⟨Z1462,Z2427,Z3885,Z1462⟩⟩,⟨⟨Z625,(R Z1639 u128 128),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z625⟩,⟨(R u65 Z837 65),(R u71 Z2003 71),Z3337,(R u65 Z837 65)⟩,⟨(R (R (R Z1214 u72 72) u84 84) u120 120),(R Z2328 u125 125),Z3722,(R (R (R Z1214 u72 72) u84 84) u120 120)⟩,⟨Z1492,Z2483,Z4055,Z1492⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z1500,Z2488,(R (R Z4079 u42 42) u106 106)⟩,⟨Z633,(R u65 Z1670 65),(R u57 Z2918 57),Z633⟩,⟨Z876,(R u56 Z2019 56),Z3375,Z876⟩,⟨(R u121 Z1249 121),Z2343,Z3746,(R u121 Z1249 121)⟩⟩,⟨⟨(R u65 Z396 65),Z1525,(R (R (R u51 (R Z2616 u19 19) 51) u52 52) u59 59),(R (R Z4115 u42 42) u106 106)⟩,⟨(R u70 Z677 70),(R u51 Z1760 51),(R u57 Z3106 57),(R u70 Z677 70)⟩,⟨Z1035,Z2170,Z3463,Z1035⟩,⟨(R (R u27 (R Z1344 u19 19) 27) u59 59),Z2384,Z3823,(R (R u27 (R Z1344 u19 19) 27) u59 59)⟩⟩,⟨⟨(R (R Z473 u66 66) u106 106),Z1550,(R u56 Z2767 56),Z4160⟩,⟨(R u71 Z727 71),Z1892,(R Z3184 u64 64),(R u71 Z727 71)⟩,⟨(R u70 Z1097 70),Z2230,Z3578,(R u70 Z1097 70)⟩,⟨(R u124 Z1414 124),Z2413,Z3874,(R u124 Z1414 124)⟩⟩,⟨⟨(R Z575 u68 68),Z1595,(R u56 Z2815 56),(R Z575 u68 68)⟩,⟨Z778,(R u7 Z1967 7),(R (R (R Z3260 u123 123) u125 125) u128 128),Z778⟩,⟨(R u71 Z1153 71),Z2307,Z3641,(R u71 Z1153 71)⟩,⟨(R Z1476 u125 125),Z2439,(R (R Z4021 u42 42) u106 106),(R Z1476 u125 125)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1510,(R u121 (R u114 Z2519 114) 121),Z4085⟩,⟨(R u6 Z642 6),(R u65 Z1679 65),(R u57 Z2926 57),(R u6 Z642 6)⟩,⟨(R (R Z892 u66 66) u84 84),(R (R (R Z2060 u72 72) u100 100) u120 120),Z3384,(R (R Z892 u66 66) u84 84)⟩,⟨(R u121 Z1261 121),Z2358,Z3760,(R u121 Z1261 121)⟩⟩,⟨⟨(R u65 Z405 65),Z1532,Z2721,Z4123⟩,⟨(R u7 Z688 7),(R (R (R Z1796 u67 67) u100 100) u115 115),(R u57 Z3116 57),(R u7 Z688 7)⟩,⟨Z1045,(R Z2195 u59 59),Z3510,Z1045⟩,⟨(R (R u27 (R Z1348 u19 19) 27) u59 59),Z2390,Z3829,(R (R u27 (R Z1348 u19 19) 27) u59 59)⟩⟩,⟨⟨(R u27 Z484 27),Z1563,(R u114 Z2786 114),(R u27 Z484 27)⟩,⟨Z735,(R u6 Z1915 6),(R (R (R Z3207 u122 122) u125 125) u128 128),Z735⟩,⟨Z1105,(R u124 Z2259 124),Z3593,Z1105⟩,⟨Z1428,Z2418,Z3878,Z1428⟩⟩,⟨⟨Z580,(R Z1613 u64 64),(R (R Z2853 u115 115) u120 120),Z580⟩,⟨(R Z787 u72 72),(R u71 Z1988 71),Z3320,(R Z787 u72 72)⟩,⟨Z1163,Z2315,Z3658,Z1163⟩,⟨(R Z1480 u125 125),(R Z2460 u64 64),Z4030,(R Z1480 u125 125)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1514,(R u121 Z2532 121),Z4092⟩,⟨(R u70 Z661 70),Z1693,(R u121 Z2942 121),(R u70 Z661 70)⟩,⟨(R (R u20 (R Z975 u19 19) 20) u52 52),(R u57 Z2081 57),Z3413,(R (R u20 (R Z975 u19 19) 20) u52 52)⟩,⟨Z1292,Z2369,Z3786,Z1292⟩⟩,⟨⟨Z417,Z1538,(R Z2747 u125 125),Z4131⟩,⟨(R u7 Z697 7),Z1860,(R u57 Z3123 57),(R u7 Z697 7)⟩,⟨(R Z1056 u69 69),Z2203,Z3519,(R Z1056 u69 69)⟩,⟨(R u27 Z1378 27),Z2398,Z3837,(R u27 Z1378 27)⟩⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z1575,(R u114 Z2797 114),(R (R Z521 u67 67) u91 91)⟩,⟨Z758,(R u70 Z1940 70),(R (R Z3232 u59 59) u64 64),Z758⟩,⟨(R u7 Z1126 7),Z2278,Z3614,(R u7 Z1126 7)⟩,⟨Z1453,Z2422,Z3882,Z1453⟩⟩,⟨⟨(R Z602 u5 5),(R Z1636 u128 128),(R u56 Z2869 56),(R Z602 u5 5)⟩,⟨(R u65 Z824 65),(R u71 Z1999 71),Z3331,(R u65 Z824 65)⟩,⟨(R u56 (R u20 Z1181 20) 56),(R Z2325 u125 125),Z3718,(R u56 (R u20 Z1181 20) 56)⟩,⟨Z1486,Z2474,(R (R Z4052 u42 42) u106 106),Z1486⟩⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1519,(R u116 (R u114 Z2580 114) 116),Z4100⟩,⟨(R u70 Z670 70),Z1746,(R u57 Z2953 57),(R u70 Z670 70)⟩,⟨Z1022,(R u121 Z2106 121),Z3441,Z1022⟩,⟨(R Z1318 u122 122),(R Z2380 u106 106),Z3792,(R Z1318 u122 122)⟩⟩,⟨⟨Z459,(R u27 Z1545 27),(R Z2752 u125 125),Z4139⟩,⟨(R u71 Z720 71),Z1883,(R Z3179 u64 64),(R u71 Z720 71)⟩,⟨(R u70 Z1089 70),(R Z2221 u123 123),Z3572,(R u70 Z1089 70)⟩,⟨(R u20 Z1386 20),Z2409,Z3861,(R u20 Z1386 20)⟩⟩,⟨⟨Z552,(R Z1583 u91 91),(R u56 Z2808 56),Z552⟩,⟨Z771,(R u70 Z1947 70),(R Z3237 u59 59),Z771⟩,⟨(R u71 Z1146 71),Z2301,Z3619,(R u71 Z1146 71)⟩,⟨Z1465,Z2430,Z3886,Z1465⟩⟩,⟨⟨(R Z627 u69 69),Z1640,(R (R u56 (R Z2885 u52 52) 56) u64 64),(R Z627 u69 69)⟩,⟨Z840,(R u71 Z2004 71),Z3339,Z840⟩,⟨Z1216,Z2329,Z3724,Z1216⟩,⟨Z1493,(R Z2484 u128 128),Z4058,Z1493⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1831535 ok1831535)
