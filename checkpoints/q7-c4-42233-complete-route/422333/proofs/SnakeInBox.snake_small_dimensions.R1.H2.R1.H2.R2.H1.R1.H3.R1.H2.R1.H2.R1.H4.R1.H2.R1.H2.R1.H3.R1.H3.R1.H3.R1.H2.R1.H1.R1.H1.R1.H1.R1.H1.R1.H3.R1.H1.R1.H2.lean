import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s1866923 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 3195149) (lf 286727) (lf 286727)) (node (lf 8560081976655523119240) (lf 11274993704) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55531042054213) (lf 8634112179769926238370)) (node (node (lf 1712273) (lf 3547567) (lf 1712273) (lf 1712273)) (node (lf 16040452263) (lf 14630469718) (lf 16040452263) (lf 16040452263)) (lf 15906480325) (lf 136905372803301)) (node (node (lf 2214830107) (lf 3473785) (lf 2214830107) (lf 2214830107)) (lf 11437260579116744491030) (lf 8120885333) (lf 9298226494919463764140)) (node (node (lf 15235113123) (lf 1105992) (lf 15235113123) (lf 15235113123)) (lf 68723570860077) (lf 139103322218709) (lf 1851570))) (node (node (node (lf 1089541) (lf 3162395) (lf 1089541) (lf 1089541)) (node (lf 102816082649251) (lf 125356405981236) (lf 102816082649251) (lf 102816082649251)) (lf 56630687899719) (lf 130307497435301)) (node (node (lf 29138736029715) (lf 3342673) (lf 29138736029715) (lf 29138736029715)) (node (lf 1080961229026328720) (lf 126458870415456) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 13893198023) (lf 13355938164155175485482)) (node (node (lf 14832607389) (lf 1105925) (lf 14832607389) (lf 14832607389)) (lf 31339772715033) (lf 8120770585) (lf 132507192090855)) (node (node (lf 125906229436579) (lf 16107233392) (lf 125906229436579) (lf 125906229436579)) (lf 1135011022429913260) (lf 6376087631) (lf 17181909176))) (node (node (node (lf 1368199) (lf 3457321) (lf 1368199) (lf 1368199)) (node (lf 7315365933) (lf 136351656640566) (lf 7315365933) (lf 7315365933)) (lf 50033081278531) (lf 1071984270166999238)) (node (node (lf 47830433718291) (lf 3375461) (lf 47830433718291) (lf 47830433718291)) (node (lf 12550856883) (lf 138554169589866) (lf 12550856883) (lf 12550856883)) (lf 1008921229322190992) (lf 62129722712109)) (node (node (lf 12819095707) (lf 14227767301) (lf 12819095707) (lf 12819095707)) (lf 136351858475188) (lf 121510733373595) (lf 62129722695729)) (node (node (lf 56628540203047) (lf 704529) (lf 56628540203047) (lf 56628540203047)) (lf 4228341791) (lf 6510321697) (lf 140754468700348))) (node (node (node (lf 647215) (lf 3359031) (lf 647215) (lf 647215)) (node (lf 4228259887) (lf 15033172040) (lf 4228259887) (lf 4228259887)) (lf 5436448843) (lf 66528037642341)) (node (node (lf 50031738724379) (lf 3375473) (lf 50031738724379) (lf 50031738724379)) (lf 101716973740181) (lf 51132995624981) (lf 139104127639781)) (node (node (lf 2617548835) (lf 16643981317) (lf 2617548835) (lf 2617548835)) (lf 105015911276699) (lf 68725987057749) (lf 141303419347153)) (node (node (lf 8486322024707362447494) (lf 589848) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 4765294659) (lf 6778806307) (lf 141303889133792)))) (node (node (node (node (lf 548899) (lf 3326221) (lf 548899) (lf 548899)) (node (lf 1400875) (lf 126455112319016) (lf 1400875) (lf 1400875)) (lf 125907840311491) (lf 107598678076773038304280612)) (node (node (lf 5570207763) (lf 3211591) (lf 5570207763) (lf 5570207763)) (node (lf 3288719401) (lf 15704342614) (lf 3288719401) (lf 3288719401)) (lf 5436465223) (lf 1117024664621465828)) (node (node (lf 6241394717) (lf 3375485) (lf 6241394717) (lf 6241394717)) (lf 855785096552530070) (lf 6510272537) (lf 7584211051)) (node (node (lf 55528088969251) (lf 1106006) (lf 55528088969251) (lf 55528088969251)) (lf 8389107765) (lf 139103053717709) (lf 8121131061))) (node (node (node (lf 565253) (lf 3293467) (lf 565253) (lf 565253)) (node (lf 837765199746654370) (lf 136351522422836) (lf 837765199746654370) (lf 837765199746654370)) (lf 127007486173379) (lf 1062975421309026468)) (node (node (lf 46732801187861) (lf 3359067) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691421747) (lf 138553498501216) (lf 3691421747) (lf 3691421747)) (lf 16040714439) (lf 131407411962027)) (node (node (lf 2214846487) (lf 196613) (lf 2214846487) (lf 2214846487)) (lf 8120639541) (lf 51133398278219) (lf 132507192058031)) (node (node (lf 125906229502117) (lf 16912539772) (lf 125906229502117) (lf 125906229502117)) (lf 1564735) (lf 105784551419033653416149022) (lf 68726792364093))) (node (node (node (lf 79174032212100) (lf 3195179) (lf 79174032212100) (lf 79174032212100)) (node (lf 12684992683) (lf 12482953274) (lf 12684992683) (lf 12684992683)) (lf 12175328513094859710530) (lf 1071983720075411622)) (node (node (lf 47832447049751) (lf 3539301) (lf 47832447049751) (lf 47832447049751)) (lf 12550824083) (lf 6107603027) (lf 68727060930661)) (node (node (lf 14966841503) (lf 14630469637) (lf 14966841503) (lf 14966841503)) (lf 11584834534455804051498) (lf 999920078253801626) (lf 13577312605488242360368)) (node (node (lf 100616656707747) (lf 15033573472) (lf 100616656707747) (lf 100616656707747)) (lf 105015844192430) (lf 141302345490641) (lf 25636487262))) (node (node (node (lf 1695879) (lf 3522871) (lf 1695879) (lf 1695879)) (node (lf 7449468971) (lf 16107044936) (lf 7449468971) (lf 7449468971)) (lf 5436448837) (lf 66527500738601)) (node (node (lf 10404368998033204142098) (lf 3482023) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101716973625493) (lf 121510330671253) (lf 139104127639725)) (node (node (lf 3422871587) (lf 1187975) (lf 3422871587) (lf 3422871587)) (lf 855787295844221082) (lf 68725718556701) (lf 9445818464107210014896)) (node (node (lf 57727649128487) (lf 15033171992) (lf 57727649128487) (lf 57727649128487)) (lf 6644392003) (lf 7181459523) (lf 3219847)))) (node (node (node (node (lf 1597573) (lf 3260687) (lf 1597573) (lf 1597573)) (node (lf 10994520702001000833058) (lf 138549740404776) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1026932878448541828) (lf 107598678076773038304034852)) (node (node (lf 10134659219) (lf 3195211) (lf 10134659219) (lf 10134659219)) (node (lf 62125695672361) (lf 123159932829786) (lf 62125695672361) (lf 62125695672361)) (lf 7449731147) (lf 1117024664621449384)) (node (node (lf 10537361557) (lf 3473789) (lf 10537361557) (lf 10537361557)) (lf 1515577) (lf 6510256201) (lf 7584211023)) (node (node (lf 55528894308389) (lf 15033491552) (lf 55528894308389) (lf 55528894308389)) (lf 103916399665325) (lf 9298167940976408625308) (lf 7852564565))) (node (node (node (lf 1613957) (lf 3227941) (lf 1613957) (lf 1613957)) (node (lf 1417261) (lf 116560447045686) (lf 1417261) (lf 1417261)) (lf 44535120453701) (lf 56631493189671)) (node (node (lf 117110136283283) (lf 3277149) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959873587) (lf 136354743648356) (lf 3959873587) (lf 3959873587)) (lf 62127843434569) (lf 1071986469458690218)) (node (node (lf 4228112411) (lf 12080021509) (lf 4228112411) (lf 4228112411)) (lf 3825541145) (lf 50033349713947) (lf 1080995317913796782)) (node (node (lf 8412526040113556504708) (lf 12080021521) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4228309023) (lf 123160269373598) (lf 1711436585126035516))) (node (node (node (lf 1286289) (lf 3326251) (lf 1286289) (lf 1286289)) (node (lf 15906250925) (lf 126456320278586) (lf 15906250925) (lf 15906250925)) (lf 129206375243971) (lf 57731273498697)) (node (node (lf 819742003734659206) (lf 3457383) (lf 819742003734659206) (lf 819742003734659206)) (lf 29140480991253) (lf 5839151171) (lf 68727060930605)) (node (node (lf 6509830175) (lf 15301640197) (lf 6509830175) (lf 6509830175)) (lf 11584834533905444192282) (lf 53332555817045) (lf 132507192107217)) (node (node (lf 127005875314855) (lf 16107044881) (lf 127005875314855) (lf 127005875314855)) (lf 860289795624386718) (lf 1153045214564941984) (lf 210014103650366))) (node (node (node (lf 927837191354318982) (lf 3506491) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879702699) (lf 119860995244116) (lf 11879702699) (lf 11879702699)) (lf 100344827939109294114947140) (lf 62129453998121)) (node (node (lf 120409073885339) (lf 3473779) (lf 120409073885339) (lf 120409073885339)) (lf 828761849185206420) (lf 120960574849172) (lf 139104396091597)) (node (node (lf 11208532131) (lf 11275395112) (lf 11208532131) (lf 11208532131)) (lf 1548349) (lf 139103322218715) (lf 958563)) (node (node (lf 89464347826474012186542088) (lf 16107044888) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 13624729795) (lf 15772459235) (lf 3350935)))) (node (node (node (node (lf 1335443) (lf 3178773) (lf 1335443) (lf 1335443)) (node (lf 129204361732267) (lf 116560312827956) (lf 129204361732267) (lf 129204361732267)) (lf 1630279) (lf 130307497681093)) (node (node (lf 12013723795) (lf 3375437) (lf 12013723795) (lf 12013723795)) (node (lf 132503030849709) (lf 131956025983066) (lf 132503030849709) (lf 132503030849709)) (lf 14027448523) (lf 59930564976683)) (node (node (lf 12684894365) (lf 3408255) (lf 12684894365) (lf 12684894365)) (lf 66524279136309) (lf 5704851481) (lf 61030076833839)) (node (node (lf 95119098552483) (lf 15436144742) (lf 95119098552483) (lf 95119098552483)) (lf 139100906021021) (lf 6510338135) (lf 1693419988130267192))) (node (node (node (lf 319495) (lf 3227943) (lf 319495) (lf 319495)) (node (lf 3288703013) (lf 125356540198966) (lf 3288703013) (lf 3288703013)) (lf 99135754491495030974873608) (lf 13208364209916567142438)) (node (node (lf 954862087049461892) (lf 3375457) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12282405043) (lf 136354877866086) (lf 12282405043) (lf 12282405043)) (lf 62128917192777) (lf 1941613)) (node (node (lf 10805829787) (lf 12482723845) (lf 10805829787) (lf 10805829787)) (lf 136901614297269) (lf 12765561280206010400794) (lf 1974385)) (node (node (lf 56628003282983) (lf 12482723857) (lf 56628003282983) (lf 56628003282983)) (lf 34638576148527) (lf 6510338141) (lf 141304224522429))) (node (node (node (lf 1679533) (lf 3424565) (lf 1679533) (lf 1679533)) (node (lf 8707709976289488486564) (lf 138550948364346) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 129207314768067) (lf 62129454243881)) (node (node (lf 3825410069) (lf 3441003) (lf 3825410069) (lf 3825410069)) (lf 93091568007182266614972436) (lf 102157552558725185994768402) (lf 132507057873125)) (node (node (lf 87046200935750735069642768) (lf 15704342533) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 103916399648939) (lf 68725718605909) (lf 132507192074417)) (node (node (lf 127005875364007) (lf 11274616856) (lf 127005875364007) (lf 127005875364007)) (lf 1441185969646010400) (lf 1859683) (lf 141304224686305))) (node (node (node (lf 663569) (lf 3408193) (lf 663569) (lf 663569)) (node (lf 11745452199) (lf 128657088397396) (lf 11745452199) (lf 11745452199)) (lf 15906480331) (lf 128108608659625)) (node (node (lf 120409073868947) (lf 3375481) (lf 120409073868947) (lf 120409073868947)) (lf 11437260579666835947558) (lf 52232641470487) (lf 9298240007368016167116)) (node (node (lf 11476983971) (lf 12214919222) (lf 11476983971) (lf 11476983971)) (lf 8389107771) (lf 121510733455517) (lf 811059)) (node (node (lf 128104447402149) (lf 100066832859176) (lf 128104447402149) (lf 128104447402149)) (lf 1613893) (lf 15504007363) (lf 3514795))))) (node (node (node (node (node (lf 548871) (lf 3244301) (lf 548871) (lf 548871)) (node (lf 8560118005452542083208) (lf 119858042454056) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55531042086981) (lf 1876069)) (node (node (lf 1204243) (lf 3178821) (lf 1204243) (lf 1204243)) (node (lf 16040583343) (lf 15033172054) (lf 16040583343) (lf 16040583343)) (lf 15906611405) (lf 132506789388457)) (node (node (lf 1946378261) (lf 3539321) (lf 1946378261) (lf 1946378261)) (lf 105015777091751) (lf 5839167513) (lf 9298240007367613317292)) (node (node (lf 8338730055520019054755) (lf 14227767303) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 68723570860061) (lf 123709890928797) (lf 8389599349))) (node (node (node (lf 73733) (lf 3195163) (lf 73733) (lf 73733)) (node (lf 129204361715875) (lf 126455917625396) (lf 129204361715875) (lf 129204361715875)) (lf 56630687883331) (lf 1062977070778040516)) (node (node (lf 46732801122323) (lf 3227987) (lf 46732801122323) (lf 46732801122323)) (node (lf 1080961229026295952) (lf 128657893703776) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 14966972619) (lf 131407546245323)) (node (node (lf 8117414157133615939732) (lf 1089543) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524279136297) (lf 1794139) (lf 132507192090831)) (node (node (lf 99517413531813) (lf 16643981319) (lf 99517413531813) (lf 99517413531813)) (lf 1135011022429913244) (lf 6376087583) (lf 16712007864))) (node (node (node (lf 1630343) (lf 3506473) (lf 1630343) (lf 1630343)) (node (lf 90673421238059478307651620) (lf 138550679928886) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 58829979639883) (lf 1071984270166999206)) (node (node (lf 30238650343447) (lf 3391845) (lf 30238650343447) (lf 30238650343447)) (node (lf 12282388643) (lf 136355548954736) (lf 12282388643) (lf 12282388643)) (lf 1080978823360118928) (lf 68726792478821)) (node (node (lf 14966579355) (lf 14228168788) (lf 14966579355) (lf 14966579355)) (lf 1531963) (lf 122610245001371) (lf 13577312605488510992464)) (node (node (lf 88859811084653856798556166) (lf 1187926) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 4228309023) (lf 12986944728738600452128) (lf 1153060608667254972))) (node (node (node (lf 9961593105864873607174) (lf 3408183) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7449485359) (lf 15301640264) (lf 7449485359) (lf 7449485359)) (lf 5167996997) (lf 62129454227529)) (node (node (lf 50031738740763) (lf 3408241) (lf 50031738740763) (lf 50031738740763)) (lf 103915996995733) (lf 46734814781461) (lf 130307900350669)) (node (node (lf 2885984291) (lf 16644087928) (lf 2885984291) (lf 2885984291)) (lf 105015911211163) (lf 68725987057741) (lf 141303419314385)) (node (node (lf 8486322024707295297670) (lf 14227767320) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 5033730115) (lf 7181492323) (lf 3162371)))) (node (node (node (node (lf 9518817198302440767492) (lf 3162383) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 58827831877675) (lf 128654135607336) (lf 58827831877675) (lf 58827831877675)) (lf 125908377182403) (lf 107598382910851810972958756)) (node (node (lf 1812127763) (lf 3342663) (lf 1812127763) (lf 1812127763)) (node (lf 62125695688745) (lf 16107044950) (lf 62125695688745) (lf 62125695688745)) (lf 6376005711) (lf 1080992019110461608)) (node (node (lf 6241361941) (lf 3391869) (lf 6241361941) (lf 6241361941)) (lf 828762948696850582) (lf 8120885321) (lf 7584211047)) (node (node (lf 55528894275619) (lf 14630469639) (lf 55528894275619) (lf 55528894275619)) (lf 8389107757) (lf 139103053717661) (lf 8389566565))) (node (node (node (lf 1122437) (lf 3359007) (lf 1122437) (lf 1122437)) (node (lf 1053937981860438178) (lf 138550545711156) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 113263053914246) (lf 1062977070777794724)) (node (node (lf 83418980732527781374738436) (lf 3391835) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3959857203) (lf 126459138850916) (lf 3959857203) (lf 3959857203)) (lf 16040845519) (lf 131407411765419)) (node (node (lf 4228128799) (lf 1089560) (lf 4228128799) (lf 4228128799)) (lf 31339638497305) (lf 51133398278171) (lf 131407411994831)) (node (node (lf 6641602578041397330052) (lf 196625) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4228341815) (lf 123710025195727) (lf 1711436585663037532))) (node (node (node (lf 630789) (lf 3244331) (lf 630789) (lf 630789)) (node (lf 15906218155) (lf 119859250413626) (lf 15906218155) (lf 15906218155)) (lf 113813212455107) (lf 1908841)) (node (node (lf 86871553228934) (lf 3359079) (lf 86871553228934) (lf 86871553228934)) (lf 6863008549520194945170) (lf 5704933443) (lf 62129722662989)) (node (node (lf 8191210140627843104918) (lf 14630821978) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11584834534455804051482) (lf 120960977551514) (lf 13577312604388730732592)) (node (node (lf 127004935774371) (lf 15301640209) (lf 127004935774371) (lf 127004935774371)) (lf 105015844192414) (lf 141302345474209) (lf 25636487230))) (node (node (node (lf 1433759) (lf 3359035) (lf 1433759) (lf 1433759)) (node (lf 4228243495) (lf 16643981384) (lf 4228243495) (lf 4228243495)) (lf 6241787981) (lf 57731139051561)) (node (node (lf 120407194837147) (lf 3359091) (lf 120407194837147) (lf 120407194837147)) (lf 103915996881045) (lf 14765695172) (lf 139104396091621)) (node (node (lf 6644097059) (lf 196615) (lf 6644097059) (lf 6644097059)) (lf 855787295844155546) (lf 105180088500219139439820828) (lf 8892402629997261095088)) (node (node (lf 31339370061861) (lf 15301640216) (lf 31339370061861) (lf 31339370061861)) (lf 13356277955) (lf 7181459491) (lf 3227907)))) (node (node (node (node (lf 1204359) (lf 3293455) (lf 1204359) (lf 1204359)) (node (lf 10994736874783114616866) (lf 100067638165556) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1026937276495052932) (lf 130307766132963)) (node (node (lf 10403094675) (lf 3244363) (lf 10403094675) (lf 10403094675)) (node (lf 7583703085) (lf 125358956118106) (lf 7583703085) (lf 7583703085)) (lf 6375989319) (lf 1925227)) (node (node (lf 12684861595) (lf 3539325) (lf 12684861595) (lf 12684861595)) (lf 3825655861) (lf 8120967253) (lf 7584210991)) (node (node (lf 55528894341157) (lf 15301640199) (lf 55528894341157) (lf 55528894341157)) (lf 103916399665309) (lf 1826911) (lf 7852564533))) (node (node (node (lf 1105927) (lf 3309861) (lf 1105927) (lf 1105927)) (node (lf 3288703019) (lf 12214517814) (lf 3288703019) (lf 3288703019)) (lf 40136939708425) (lf 13208364209916567371846)) (node (node (lf 117110136348821) (lf 3342685) (lf 117110136348821) (lf 117110136348821)) (node (lf 3691405347) (lf 138553766936676) (lf 3691405347) (lf 3691405347)) (lf 62128917192783) (lf 1071986469458493610)) (node (node (lf 6375596059) (lf 12080685108) (lf 6375596059) (lf 6375596059)) (lf 8120639529) (lf 12765570287955625001034) (lf 1080995317913600174)) (node (node (lf 8412526040113757855876) (lf 12080783412) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 516151) (lf 123160269275294) (lf 14020088509751603462204))) (node (node (node (lf 1417349) (lf 3522861) (lf 1417349) (lf 1417349)) (node (lf 12684992677) (lf 128655343566906) (lf 12684992677) (lf 12684992677)) (lf 129207314784459) (lf 57731273498665)) (node (node (lf 18143619768341) (lf 3539303) (lf 18143619768341) (lf 18143619768341)) (lf 93089501971846011145191444) (lf 5839151123) (lf 68726792429645)) (node (node (lf 2214830105) (lf 15301910628) (lf 2214830105) (lf 2214830105)) (lf 105016045559987) (lf 68725987057755) (lf 132507192107185)) (node (node (lf 100617059360931) (lf 16107315312) (lf 100617059360931) (lf 100617059360931)) (lf 4228358193) (lf 9445746397716005126304) (lf 210014103650366))) (node (node (node (lf 139273) (lf 3522875) (lf 139273) (lf 139273)) (node (lf 11879702695) (lf 123159530176596) (lf 11879702695) (lf 11879702695)) (lf 14027432139) (lf 66527500509225)) (node (node (lf 102815008776339) (lf 3506547) (lf 102815008776339) (lf 102815008776339)) (lf 846776247694688404) (lf 120960574849172) (lf 139104396091565)) (node (node (lf 11476967587) (lf 12080021511) (lf 11476967587) (lf 11476967587)) (lf 4094124085) (lf 123709890977949) (lf 958547)) (node (node (lf 89464347826477860678582280) (lf 16643981336) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 15235342531) (lf 15369789635) (lf 3416479)))) (node (node (node (node (lf 1597587) (lf 3195157) (lf 1597587) (lf 1597587)) (node (lf 102815948431523) (lf 12080300084) (lf 102815948431523) (lf 102815948431523)) (lf 43435608825923) (lf 125909316706469)) (node (node (lf 12013756563) (lf 3457359) (lf 12013756563) (lf 12013756563)) (node (lf 132503030849705) (lf 136354072559706) (lf 132503030849705) (lf 132503030849705)) (lf 14027448519) (lf 61030076801067)) (node (node (lf 14832378013) (lf 3441023) (lf 14832378013) (lf 14832378013)) (lf 3825655849) (lf 8120967241) (lf 7449960495)) (node (node (lf 99517145063587) (lf 15704342535) (lf 99517145063587) (lf 99517145063587)) (lf 139100905971885) (lf 6510338127) (lf 141303956185273))) (node (node (node (lf 581639) (lf 3375401) (lf 581639) (lf 581639)) (node (lf 4094042157) (lf 126456051843126) (lf 4094042157) (lf 4094042157)) (lf 1663051) (lf 13208364209366475784230)) (node (node (lf 954862087519248516) (lf 3514795) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12550840499) (lf 138553901154406) (lf 12550840499) (lf 12550840499)) (lf 101553310987325458780586000) (lf 62129722712165)) (node (node (lf 12819112095) (lf 12483338298) (lf 12819112095) (lf 12819112095)) (lf 136901614297257) (lf 12765570287405265141786) (lf 62129856946281)) (node (node (lf 56628540153895) (lf 589841) (lf 56628540153895) (lf 56628540153895)) (lf 34638576148511) (lf 53332690051153) (lf 139104127525053))) (node (node (node (lf 918828892453732484) (lf 3473717) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1433647) (lf 14227767368) (lf 1433647) (lf 1433647)) (lf 981897982156300482) (lf 66527500755017)) (node (node (lf 1269787) (lf 3457387) (lf 1269787) (lf 1269787)) (lf 93091568025196665124454420) (lf 1744981) (lf 139104396091627)) (node (node (lf 123705863954589) (lf 15704563818) (lf 123705863954589) (lf 123705863954589)) (lf 103916399648923) (lf 51133398294557) (lf 141303419363505)) (node (node (lf 6715398561535624495238) (lf 12080021528) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1441185969645944864) (lf 6913040483) (lf 141303956250849))) (node (node (node (lf 1187977) (lf 3440961) (lf 1187977) (lf 1187977)) (node (lf 12819226795) (lf 131955623329876) (lf 12819226795) (lf 12819226795)) (lf 14027432133) (lf 136905372803303)) (node (node (lf 837756402579759250) (lf 3408249) (lf 837756402579759250) (lf 837756402579759250)) (lf 11437260579666835947542) (lf 12617996332616565440534) (lf 9298240007368016167084)) (node (node (lf 12013854883) (lf 12482723847) (lf 12013854883) (lf 12013854883)) (lf 33539064504365) (lf 139103053766861) (lf 679987)) (node (node (lf 101716705222823) (lf 102265856147496) (lf 101716705222823) (lf 101716705222823)) (lf 55531042021443) (lf 15504007331) (lf 3547567))))) (node (node (node (node (node (lf 286739) (lf 3260685) (lf 286739) (lf 286739)) (node (lf 8560118009301034123400) (lf 123156577386536) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 97926090784102505085681668) (lf 59930162520101)) (node (node (lf 1543675923) (lf 3195205) (lf 1543675923) (lf 1543675923)) (node (lf 8781505959783715651750) (lf 15301640278) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8707854109071898132676) (lf 136904835899561)) (node (node (lf 6241361947) (lf 3187075) (lf 6241361947) (lf 6241361947)) (lf 105015777091735) (lf 6510272585) (lf 1957999)) (node (node (lf 1351717) (lf 14228185172) (lf 1351717) (lf 1351717)) (lf 4094074925) (lf 139103322218701) (lf 8121131109))) (node (node (node (lf 172037) (lf 3244315) (lf 172037) (lf 172037)) (node (lf 129205167055019) (lf 128654940913716) (lf 129205167055019) (lf 129205167055019)) (lf 56630687948871) (lf 1062977070778040484)) (node (node (lf 29139004497941) (lf 3359063) (lf 29139004497941) (lf 29139004497941)) (node (lf 1080961228892078224) (lf 131956428636256) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 16040714443) (lf 131407546245291)) (node (node (lf 1302559) (lf 1089553) (lf 1302559) (lf 1302559)) (lf 3825639465) (lf 52233044189259) (lf 132507192090799)) (node (node (lf 125905692598437) (lf 16644104312) (lf 125905692598437) (lf 125905692598437)) (lf 1135011022429847708) (lf 6376054863) (lf 140754200363192))) (node (node (node (lf 40134926082057) (lf 3522857) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879686315) (lf 12482838586) (lf 11879686315) (lf 11879686315)) (lf 58829979607107) (lf 1044962122311188646)) (node (node (lf 47832447000599) (lf 3424613) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282388627) (lf 138554572243056) (lf 12282388627) (lf 12282388627)) (lf 1080987069898653840) (lf 59930565189677)) (node (node (lf 12819095703) (lf 704517) (lf 12819095703) (lf 12819095703)) (lf 34638710399019) (lf 122060556427466) (lf 13577312605488510992432)) (node (node (lf 88859811120685952352403462) (lf 14630469649) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 105015911309487) (lf 123710025212113) (lf 139104060407996))) (node (node (node (lf 1302663) (lf 3424567) (lf 1302663) (lf 1302663)) (node (lf 3154468903) (lf 15435874376) (lf 3154468903) (lf 3154468903)) (lf 6241755211) (lf 62129454227497)) (node (node (lf 50031738707987) (lf 3441009) (lf 50031738707987) (lf 50031738707987)) (lf 99517816152213) (lf 6241820741) (lf 130307900350637)) (node (node (lf 6644080675) (lf 16912523388) (lf 6644080675) (lf 6644080675)) (lf 102816351084699) (lf 68725987057693) (lf 132506789224625)) (node (node (lf 1384489) (lf 704536) (lf 1384489) (lf 1384489)) (lf 5033746499) (lf 6913024067) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 3211535) (lf 1204357) (lf 1204357)) (node (lf 58827831894059) (lf 131952670539816) (lf 58827831894059) (lf 58827831894059)) (lf 125908377247941) (lf 107598678058756990325784612)) (node (node (lf 5570256915) (lf 3490121) (lf 5570256915) (lf 5570256915)) (node (lf 7583703087) (lf 16643981398) (lf 7583703087) (lf 7583703087)) (lf 7449747535) (lf 1117020816129425576)) (node (node (lf 6241624093) (lf 3416479) (lf 6241624093) (lf 6241624093)) (lf 855785096552431766) (lf 5839069209) (lf 62129856897103)) (node (node (lf 29140078370853) (lf 14630838362) (lf 29140078370853) (lf 29140078370853)) (lf 8389107741) (lf 8265136760400524181660) (lf 8389566549))) (node (node (node (lf 1220741) (lf 3178785) (lf 1220741) (lf 1220741)) (node (lf 1053944578930204834) (lf 102266795671606) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 126457193447558) (lf 1892455)) (node (node (lf 99516339626131) (lf 3490139) (lf 99516339626131) (lf 99516339626131)) (node (lf 3557187619) (lf 128658162139236) (lf 3557187619) (lf 3557187619)) (lf 8781650092566125297862) (lf 129207851638955)) (node (node (lf 6375612447) (lf 11274616837) (lf 6375612447) (lf 6375612447)) (lf 66524279119913) (lf 52232909905995) (lf 131407411994799)) (node (node (lf 8412490009117514285188) (lf 1187864) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 516155) (lf 123710025195679) (lf 1711436585663037500))) (node (node (node (lf 368669) (lf 3260715) (lf 368669) (lf 368669)) (node (lf 11879686309) (lf 123157785346106) (lf 11879686309) (lf 11879686309)) (lf 120410416455883) (lf 62129454243941)) (node (node (lf 100065692762246) (lf 3408231) (lf 100065692762246) (lf 100065692762246)) (lf 1482805) (lf 5704933395) (lf 62129722662957)) (node (node (lf 1318945) (lf 15033171973) (lf 1318945) (lf 1318945)) (lf 11584834534455803985946) (lf 122060489179290) (lf 132507192107241)) (node (node (lf 100617059377319) (lf 15435874321) (lf 100617059377319) (lf 100617059377319)) (lf 105015844126878) (lf 1153045214564942032) (lf 25636356158))) (node (node (node (lf 1695903) (lf 3391803) (lf 1695903) (lf 1695903)) (node (lf 7449468967) (lf 16912449608) (lf 7449468967) (lf 7449468967)) (lf 6241755205) (lf 66528037642313)) (node (node (lf 102814874558611) (lf 3391859) (lf 102814874558611) (lf 102814874558611)) (lf 846777897163571364) (lf 14765695124) (lf 132507057823949)) (node (node (lf 3422904355) (lf 1105944) (lf 3422904355) (lf 3422904355)) (lf 846779546229620890) (lf 123709890978005) (lf 9445818464107209818288)) (node (node (lf 57727649128485) (lf 15435874328) (lf 57727649128485) (lf 57727649128485)) (lf 13624713411) (lf 106993846205060452603936802) (lf 3260675)))) (node (node (node (node (lf 1335431) (lf 3326223) (lf 1335431) (lf 1335431)) (node (lf 10994736881380318601250) (lf 102266661453876) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 8412670172895966150788) (lf 128108474425541)) (node (node (lf 12013707411) (lf 3293515) (lf 12013707411) (lf 12013707411)) (node (lf 7583703081) (lf 126458467762266) (lf 7583703081) (lf 7583703081)) (lf 7449862223) (lf 61030211084331)) (node (node (lf 14832345243) (lf 3359103) (lf 14832345243) (lf 14832345243)) (lf 31339772813353) (lf 6510256153) (lf 7449960551)) (node (node (lf 88253503491431971867082756) (lf 15301927012) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139100906021045) (lf 6510338139) (lf 7852433461))) (node (node (node (lf 73735) (lf 3326245) (lf 73735) (lf 73735)) (node (lf 3020251173) (lf 119858981978166) (lf 3020251173) (lf 3020251173)) (lf 5436416071) (lf 13208364209916567371814)) (node (node (lf 810733704834072708) (lf 3318163) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3691405331) (lf 128658296356966) (lf 3691405331) (lf 3691405331)) (lf 62127843418185) (lf 1062978719843958954)) (node (node (lf 6375858207) (lf 12214255621) (lf 6375858207) (lf 6375858207)) (lf 8120639513) (lf 12765570287955625000986) (lf 1080995317645164718)) (node (node (lf 1368103) (lf 12214255633) (lf 1368103) (lf 1368103)) (lf 516143) (lf 122610177917086) (lf 141304224653533))) (node (node (node (lf 1417373) (lf 3375413) (lf 1417373) (lf 1417373)) (node (lf 15906218149) (lf 131953878499386) (lf 15906218149) (lf 15906218149)) (lf 120410416439491) (lf 66528037642343)) (node (node (lf 1677910037) (lf 3359083) (lf 1677910037) (lf 1677910037)) (lf 93091568025198314593337380) (lf 6107586627) (lf 68726792429613)) (node (node (lf 6509830173) (lf 15435874309) (lf 6509830173) (lf 6509830173)) (lf 105016045559979) (lf 53332555816989) (lf 141303419363561)) (node (node (lf 127005338427555) (lf 16643981329) (lf 127005338427555) (lf 127005338427555)) (lf 4228259873) (lf 1153045214564843680) (lf 141304224751857))) (node (node (node (lf 270353) (lf 3350935) (lf 270353) (lf 270353)) (node (lf 12819243183) (lf 125358553464916) (lf 12819243183) (lf 12819243183)) (lf 13758980293) (lf 132506789404901)) (node (node (lf 120407194820755) (lf 3539315) (lf 120407194820755) (lf 120407194820755)) (lf 846777897163456660) (lf 6376054855) (lf 139104127590605)) (node (node (lf 12013838499) (lf 12080701492) (lf 12013838499) (lf 12013838499)) (lf 4094124077) (lf 121510733455565) (lf 958515)) (node (node (lf 89464347826477860678565896) (lf 16912449560) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 15235375299) (lf 15369789603) (lf 3449251)))) (node (node (node (node (lf 1597603) (lf 3227925) (lf 1597603) (lf 1597603)) (node (lf 129204227498147) (lf 119858847760436) (lf 129204227498147) (lf 129204227498147)) (lf 56629748359235) (lf 130307766132933)) (node (node (lf 801725406134829203) (lf 3178833) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 132503030833321) (lf 138553095848026) (lf 132503030833321) (lf 132503030833321)) (lf 14966989007) (lf 13355938164705535475786)) (node (node (lf 12684861589) (lf 3473791) (lf 12684861589) (lf 12684861589)) (lf 3825655833) (lf 6510157849) (lf 7449927759)) (node (node (lf 125905424130211) (lf 15704580202) (lf 125905424130211) (lf 125905424130211)) (lf 139100905971869) (lf 6510338079) (lf 17181909224))) (node (node (node (lf 1122439) (lf 3408169) (lf 1122439) (lf 1122439)) (node (lf 7315267629) (lf 128655075131446) (lf 7315267629) (lf 7315267629)) (lf 50032947060803) (lf 128108608643239)) (node (node (lf 1237015) (lf 3195235) (lf 1237015) (lf 1237015)) (node (lf 12148170915) (lf 131957099724906) (lf 12148170915) (lf 12148170915)) (lf 132506252353743) (lf 68727060930667)) (node (node (lf 14966595743) (lf 589829) (lf 14966595743) (lf 14966595743)) (lf 136901614280873) (lf 122610379350219) (lf 62129856946257)) (node (node (lf 56628003266595) (lf 1187912) (lf 56628003266595) (lf 56628003266595)) (lf 4228341815) (lf 6510338081) (lf 140754468831452))) (node (node (node (lf 253969) (lf 3506485) (lf 253969) (lf 253969)) (node (lf 3288719403) (lf 704584) (lf 3288719403) (lf 3288719403)) (lf 1053955576194228418) (lf 66527500754985)) (node (node (lf 32437673631771) (lf 3309933) (lf 32437673631771) (lf 32437673631771)) (lf 93091568025198314593222676) (lf 5704933445) (lf 132507057873101)) (node (node (lf 88521290514576) (lf 16107044869) (lf 88521290514576) (lf 88521290514576)) (lf 103916399583387) (lf 68725718605901) (lf 141303419347177)) (node (node (lf 8486285992611741450374) (lf 12214255640) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1441185969377509408) (lf 7181475939) (lf 141304157634800))) (node (node (node (lf 1319057) (lf 3473729) (lf 1319057) (lf 1319057)) (node (lf 16040452267) (lf 136353669906516) (lf 16040452267) (lf 16040452267)) (lf 15906513101) (lf 132506789404841)) (node (node (lf 981871590655615122) (lf 3424633) (lf 981871590655615122) (lf 981871590655615122)) (lf 11437233557518980268054) (lf 6510272597) (lf 8855504637150434525356)) (node (node (lf 15235080355) (lf 12483354682) (lf 15235080355) (lf 15235080355)) (lf 33539064504349) (lf 139103053766813) (lf 1666395640378834994)) (node (node (lf 6789194545579406164104) (lf 11274879016) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 46734412161093) (lf 15772442819) (lf 3383707))))) (node (node (node (node (node (lf 548883) (lf 3293453) (lf 548883) (lf 548883)) (node (lf 8560118009301034107016) (lf 125355600674856) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 117111747289283) (lf 107598678076773038304280644)) (node (node (lf 1812111379) (lf 3342661) (lf 1812111379) (lf 1812111379)) (node (lf 1450033) (lf 15435874390) (lf 1450033) (lf 1450033)) (lf 5436465227) (lf 136905372803241)) (node (node (lf 4093911069) (lf 3219847) (lf 4093911069) (lf 4093911069)) (lf 855785096552530086) (lf 8120967255) (lf 62129856929895)) (node (node (lf 29139809902627) (lf 704519) (lf 29139809902627) (lf 29139809902627)) (lf 4094074909) (lf 139103322218653) (lf 8121131093))) (node (node (node (lf 303109) (lf 3277083) (lf 303109) (lf 303109)) (node (lf 129205167022243) (lf 131953475846196) (lf 129205167022243) (lf 129205167022243)) (lf 98530627489893313900199942) (lf 1044961022799544484)) (node (node (lf 46732801155093) (lf 3424599) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466419) (lf 136354475212896) (lf 1466419) (lf 1466419)) (lf 14966972615) (lf 130307900137643)) (node (node (lf 2214846491) (lf 1187973) (lf 2214846491) (lf 2214846491)) (lf 3825639449) (lf 52233044189211) (lf 132507192058063)) (node (node (lf 125906229469349) (lf 16912449543) (lf 125906229469349) (lf 125906229469349)) (lf 1135011022027194524) (lf 6376054815) (lf 2072701))) (node (node (node (lf 756683911430455428) (lf 3162411) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11611234469) (lf 116560715481146) (lf 11611234469) (lf 11611234469)) (lf 12175256455500821782594) (lf 1071984270166769830)) (node (node (lf 47832446984211) (lf 3457381) (lf 47832446984211) (lf 47832446984211)) (node (lf 12550824099) (lf 138555109113976) (lf 12550824099) (lf 12550824099)) (lf 5839167571) (lf 68726792478765)) (node (node (lf 14966579351) (lf 1089622) (lf 14966579351) (lf 14966579351)) (lf 33539064487979) (lf 122060556427418) (lf 13577312605488510795824)) (node (node (lf 96218610196643) (lf 15033171985) (lf 96218610196643) (lf 96218610196643)) (lf 105015911309471) (lf 141302345490653) (lf 7449862207))) (node (node (node (lf 1433735) (lf 3473719) (lf 1433735) (lf 1433735)) (node (lf 4228243499) (lf 15704342600) (lf 4228243499) (lf 4228243499)) (lf 7315497035) (lf 66527500738633)) (node (node (lf 10404224882845128286226) (lf 3457393) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103916265447573) (lf 6241820693) (lf 139104127639757)) (node (node (lf 2886000675) (lf 1105937) (lf 2886000675) (lf 2886000675)) (lf 855787295844221098) (lf 68725718556749) (lf 9445818464107210014928)) (node (node (lf 26940786663461) (lf 14630469656) (lf 26940786663461) (lf 26940786663461)) (lf 6644359235) (lf 6913024035) (lf 3195139)))) (node (node (node (node (lf 1335429) (lf 3244303) (lf 1335429) (lf 1335429)) (node (lf 58827831861283) (lf 136350717116456) (lf 58827831861283) (lf 58827831861283)) (lf 954875284410613892) (lf 107598678076771388835266596)) (node (node (lf 82814444134824463330082835) (lf 3162443) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3288703017) (lf 16912449622) (lf 3288703017) (lf 3288703017)) (lf 5302214727) (lf 1117024664621465768)) (node (node (lf 10805813403) (lf 3441021) (lf 10805813403) (lf 10805813403)) (lf 855784546461073558) (lf 8120885273) (lf 62129856897071)) (node (node (lf 55528357437477) (lf 15033171975) (lf 55528357437477) (lf 55528357437477)) (lf 68723570810909) (lf 9298167940976811278492) (lf 8389566517))) (node (node (node (lf 1351813) (lf 3277089) (lf 1351813) (lf 1351813)) (node (lf 1053944579064422562) (lf 12214403126) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 126457663250566) (lf 61029808365607)) (node (node (lf 117108525670547) (lf 3178845) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557187603) (lf 131956697071716) (lf 3557187603) (lf 3557187603)) (lf 1712209) (lf 1071986469458690250)) (node (node (lf 2080595991) (lf 11275378728) (lf 2080595991) (lf 2080595991)) (lf 66524279119897) (lf 52232909905947) (lf 1080995317913796814)) (node (node (lf 8412526037914533249156) (lf 11274616849) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 4228309039) (lf 123160269373646) (lf 1711436585662906428))) (node (node (node (lf 9887797121271134814212) (lf 3309867) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 12685025453) (lf 125356808634426) (lf 12685025453) (lf 12685025453)) (lf 120410282221763) (lf 66527500755045)) (node (node (lf 100066162565254) (lf 3424615) (lf 100066162565254) (lf 100066162565254)) (lf 33538661834789) (lf 6107619411) (lf 68727060930637)) (node (node (lf 2214846489) (lf 15033475168) (lf 2214846489) (lf 2214846489)) (lf 11584825526706189451290) (lf 1810525) (lf 141303419363565)) (node (node (lf 127005338443943) (lf 15704342545) (lf 127005338443943) (lf 127005338443943)) (lf 105015575691422) (lf 1013431976714698912) (lf 210014103650366))) (node (node (node (lf 1695919) (lf 3440955) (lf 1695919) (lf 1695919)) (node (lf 7449600047) (lf 14227783764) (lf 7449600047) (lf 7449600047)) (lf 7315628109) (lf 66528037642281)) (node (node (lf 120407060603027) (lf 3424627) (lf 120407060603027) (lf 120407060603027)) (lf 846777897163571348) (lf 14295793812) (lf 132507057823917)) (node (node (lf 6644129827) (lf 11274616839) (lf 6644129827) (lf 6644129827)) (lf 855786745484361882) (lf 123709890977997) (lf 9445818464106941382832)) (node (node (lf 89464347826477860678582308) (lf 15704342552) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 15235326147) (lf 15504023779) (lf 3293443)))) (node (node (node (node (lf 1597575) (lf 3490067) (lf 1597575) (lf 1597575)) (node (lf 102816082665643) (lf 12080185396) (lf 102816082665643) (lf 102816082665643)) (lf 1026937276964839556) (lf 128108474425509)) (node (node (lf 10403111059) (lf 3342667) (lf 10403111059) (lf 10403111059)) (node (lf 97318524526761) (lf 128657491050586) (lf 97318524526761) (lf 97318524526761)) (lf 100949364644900102929465414) (lf 59930565173291)) (node (node (lf 10805813397) (lf 3383707) (lf 10805813397) (lf 10805813397)) (lf 31339772813337) (lf 8120868937) (lf 61030076833871)) (node (node (lf 88255274378863047984037892) (lf 15435874311) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139100906021037) (lf 53332690034719) (lf 2039929))) (node (node (node (lf 188423) (lf 3211559) (lf 188423) (lf 188423)) (node (lf 7315234859) (lf 123157516910646) (lf 7315234859) (lf 7315234859)) (lf 5436416069) (lf 13208337187768711561254)) (node (node (lf 954848892909928580) (lf 3342687) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3959840787) (lf 131956831289446) (lf 3959840787) (lf 3959840787)) (lf 62128917192781) (lf 1071985919098699946)) (node (node (lf 86441664369572614550798358) (lf 12214902838) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 101717107974313) (lf 12765570287955624935450) (lf 1076488969238724782)) (node (node (lf 56627600613411) (lf 12215001142) (lf 56627600613411) (lf 56627600613411)) (lf 516127) (lf 1843297) (lf 141304224653501))) (node (node (node (lf 1679517) (lf 3391797) (lf 1679517) (lf 1679517)) (node (lf 15906349229) (lf 136351925076026) (lf 15906349229) (lf 15906349229)) (lf 129207314800843) (lf 62129454243913)) (node (node (lf 18143619768329) (lf 3391851) (lf 18143619768329) (lf 18143619768329)) (lf 93091568025198314593337364) (lf 6107586579) (lf 110016382146554406048989228)) (node (node (lf 6509830169) (lf 15436128358) (lf 6509830169) (lf 6509830169)) (lf 105016045559963) (lf 51133398294605) (lf 132507192074449)) (node (node (lf 127005875298467) (lf 16912449553) (lf 127005875298467) (lf 127005875298467)) (lf 1441185969646010416) (lf 1153045214430625952) (lf 141304224751841))) (node (node (node (lf 401425) (lf 3375425) (lf 401425) (lf 401425)) (node (lf 16040468655) (lf 126458065109076) (lf 16040468655) (lf 16040468655)) (lf 14832738507) (lf 136904835916005)) (node (node (lf 120409073901723) (lf 3252619) (lf 120409073901723) (lf 120409073901723)) (lf 1499191) (lf 5839052823) (lf 139104127590573)) (node (node (lf 15235063971) (lf 12214255623) (lf 15235063971) (lf 15235063971)) (lf 4094124061) (lf 139103053766869) (lf 811091)) (node (node (lf 101716168335525) (lf 98967321215016) (lf 101716168335525) (lf 101716168335525)) (lf 1017924579749298371) (lf 15772475619) (lf 3482023)))) (node (node (node (node (lf 873787397950718084) (lf 3277077) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 129205167038635) (lf 123157382692916) (lf 129205167038635) (lf 129205167038635)) (lf 56630151028807) (lf 128108474179749)) (node (node (lf 1220629) (lf 3211601) (lf 1220629) (lf 1220629)) (node (lf 797232803100295312) (lf 125359358771296) (lf 797232803100295312) (lf 797232803100295312)) (lf 16040730831) (lf 13355938164705535475754)) (node (node (lf 14832345237) (lf 3539327) (lf 14832345237) (lf 14832345237)) (lf 8120639543) (lf 8120967193) (lf 7449927727)) (node (node (lf 125905692565667) (lf 16107044871) (lf 125905692565667) (lf 125905692565667)) (lf 851282596235411612) (lf 6376087639) (lf 140754200363192))) (node (node (node (lf 1237127) (lf 3424553) (lf 1237127) (lf 1237127)) (node (lf 4094009381) (lf 131953610063926) (lf 4094009381) (lf 4094009381)) (lf 58829979623499) (lf 131407277777095)) (node (node (lf 30238247673875) (lf 3260771) (lf 30238247673875) (lf 30238247673875)) (node (lf 12148170899) (lf 136355146301546) (lf 12148170899) (lf 12148170899)) (lf 132506252353741) (lf 62129722712141)) (node (node (lf 10671579287) (lf 1089608) (lf 10671579287) (lf 10671579287)) (lf 101717040857256) (lf 122610379350171) (lf 62129856946225)) (node (node (lf 56628540137507) (lf 14227767313) (lf 56628540137507) (lf 56628540137507)) (lf 4228341807) (lf 6510321745) (lf 140754468831420))) (node (node (node (lf 385055) (lf 3522869) (lf 385055) (lf 385055)) (node (lf 3288719399) (lf 14630469704) (lf 3288719399) (lf 3288719399)) (lf 1053962173398221003) (lf 57731273269289)) (node (node (lf 50029725442067) (lf 3285391) (lf 50029725442067) (lf 50029725442067)) (lf 101716973740197) (lf 5704933397) (lf 132507057873069)) (node (node (lf 123156108116112) (lf 16107217008) (lf 123156108116112) (lf 123156108116112)) (lf 105015911276715) (lf 68725718605853) (lf 132507057856721)) (node (node (lf 8486322021408760414342) (lf 12482723864) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1441184869865881632) (lf 6778806339) (lf 141304157569248))) (node (node (node (lf 1450129) (lf 3522881) (lf 1450129) (lf 1450129)) (node (lf 12819226791) (lf 138552693194836) (lf 12819226791) (lf 12819226791)) (lf 14832738501) (lf 136904835915945)) (node (node (lf 1286173) (lf 3449251) (lf 1286173) (lf 1286173)) (lf 11437260579666835849238) (lf 5839167561) (lf 9298240007368015970476)) (node (node (lf 12013887651) (lf 589831) (lf 12013887651) (lf 12013887651)) (lf 68723570860085) (lf 123709890928845) (lf 1859763)) (node (node (lf 8560118009301034123428) (lf 116559507521576) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 55530505183301) (lf 15772442787) (lf 3178765))))))
set_option maxRecDepth 524288 in
private def p1866923 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x319448e4c6f876631aa636c6ad0a9931ae1548c490626319a634c6c9170a30ac3d54c67921e219417d4869910221a2632c8d10c65318e356836e98c3026c07d4c5f8bde317615c878098b7176c36487e498b3064416c4c5796921f22623cc470f990b2e165878098ab239c43e4c538c9a2e145fe87cc98a32ff43e44c4f96c21e62626c7050f95312e33b864298930e243c787ae988f2d243cc4c45923a310e3a488e791d2239a620c2bf0f0130fe1d687ca987b1aec61dc5dd0c1130e63bc82f8901f203c0314c378cea188a61ac6bd0f5530ce43c83d897d3006c07c8be89863116457c83650a99242e20586230c7e0fda41ec83d121530be35c8624985b0dfc3d749c38d0e1e724dec9c3135a14344de4c2b966e2422614c913169e0b52613c743122b2454612c91711c1308e39a86ae98430aec1b44c1f97561eba60ecbab0f91306e3838c198bc618ca60bc2a905a9305605882f298270fe42774c1197ee1e02607c79303222cca606c6a906dd302e0f38744981319dc39a4c078d72181a602c1bb0c691fce0dd877d0c6a1fcc4764c0387662e8c600c2f917ff246c432c8ff10c92ff648d8bfb91fe233a5fcc79103220b545a58b3497ef006400d860097eb0a540f948a5914a23e25f9c2950e892fc638487c897df0cec1854bed867a1e7a5f5c5710f812fa622e854c97cf0eb45ac487f923e0f643fdc7fb10fd2f962108be38e2a18ca5f0c5990f912b6e56d88c497bf0ce415c82ec97bb12e43a14bdb8e2a18d25ecc3ff0c0d2f5e26887e297ab164c2a24bd387560bea5e8c6c30f592f3e3c285dd0d7619843034bcd801620dc3f3c9070fcd200640080629797031417e4aef884212e43a188e1122e2bba5e4c2a905f52f1e38a8bae978b029416b4bc386520aac1b98aea8fff1ffc02747e58802181a3f1c7e50fc5223e05382d68417082c10785350a6603840728445087e2bda3e7c3ad0f9d1056482888e87470fb423a841487430e8c02a83a097831f043df858b11f91ff63d789090ffa24545744bbf83a208125dec72903aa190a5ddcb1908b52ee623f840e976f11fc20a4bb397662edc4fe866514c52ede3388663140d2ece5d98aae976b17bc3134bb394d219ac5064bb1973229943358a089733194432989fc960b15f4582485f90be2e643cc4baf87661f2a5bfcb7f12512eb63d58bab968e24225d4c70b16e52e9e31187b509d520f6486883c974b16645d1c3b30f99229e47f88a6914b245c4524023804e008c32c8ba1852a07d25cfcb3711812e762108632973717c43c0448d891612325ccc7fb1205205645b87f180c61fc440a4b9786fe0d2a5cac77f0d612e4e38e87c897230ce43d14b7f96fe25125c7c0f906dd2e36376805a908b1fec422483f91fe20fa5c5cb4711812e265c387ae911b00a4013888c91fb1bc447e4b8795b621625c2c70b0c23176c319460b8c161dc43084b8383a2190a5c0c5990f992dfe286893c91731f245a388b896fb09fc0384b7b8d021e725bcc67b0f392dde19c87a096eb215c43c448d891a1f2242bc90d10ad2dce5a387ca9187243446148fd8de6016a41dcaf3107518ee38a863a90c3218448b88768feb1fd447e4821920a20825b8c149079d2dbe3e684950f95203603180e9101a208e483882296db2d243e64b6b8ffa24543e64b69881a016a5b3c2b906720c22420c3790f5d1fde3fb884096cb1df442a891711d52d8e37b805a96c323ec5afc90d12152d765a3885496b72bcc42a47f38fe623325acc5950f9920e641c884096af1c143214b5588b215325a9c56d0a8d2d4616c8b4f8ff6217a5a6c33d0f452d2e463885a969323e45a3c91712292d1620f8632911b176c306483991d2240216ec8f710710b4e169877505b921ae1a488438ffa21aa3fcc8430ff222325a1c6e10f7d2c46588885696830ae419c830a967f1f6c3ce4b3d904e213646f884c96770aac1bf82d496730aa418a81bb05b218dc42a8b37922e232a59ac79108021832599c5db0c112c6623b8b1896630aa448a891b0ffa1fd442a887710ca0b5c1ec80d305f52cbe12e8210965b189c31284810dde016a595c6270c4a12042074b2189522c82594c2270d6d2c9e2ee86bb0d3d2c962ee86c30d392c8e2ee86c315ca1a7448488d5922e2352590c28300e12b963c78ae4963f11e4125805a963b11e42a54b1b9196245c41d4b1988f21ef258bc35b0a8d2c562fa87809627230c588c90d11f52c3e43388d191d22342586c1bf03822b7e56f800a96170da40a48546961303e42a348c78fee231a583c0c505f52bd6005819315e92c162bd805a96070e645764b018d621adc12b847900b52bfe06289e895fb18cc2108a60900320343f4c04f0fd2200257dc7070c691f8e3f1800a95f317f422c86b495ef002c57ac04f0fc624143ff4af3922e2182578c3ed09d52bbe465863295db1ba4373805a95d71e2416a4ae9877a1f2a573c6c915cb0e243d64ae3894e16ca570c45507ed2b7e03187e7120e203256ec80d00c52b6e3fa890e95b30fbc1f686ae95af072c3224ad58caa1e62569c7850cc21e62568c40b09dd146e5688a830a362972568c5070a162982567c31f0652284a566cacd15622ae43268ac2959b2b345558655155d2b363278661156d2b265648acb959629bc2838a729597144c2808a82959329f454684fd154d) (ReplayFast.packedGroup 6 0x2a7c2a98a9292cf279c0628a34920f241c4b387aa92db25a42c784ea92d313bc08f84ea92cf1eb41bf8a1f0aa628724b2c8e90a0e23c24b1c3ed080e252a4adcaa7151a14244f9495786fe1b2449d8b870f59254e02b80fa929f010c020864892971abc4908702922f05cc48b49438be21ac4312817f122d24ee0c884ba926f1934504493385e20bbc12981ac925f1164229853d082213aa483c9070f5524ae155832503220b52493c3ab06360f5a492ca2f05860b1445e492388b20fda490c6af04961ada48bc2470355243615883ab063606ec17c886107ad241e5268553149524161548bf891ff194c5dc48f78f1a2eda47ac64d170923ce3c18798803f257c00f48f1928e23da477c94311e923b649b88f291d7259447848e9929e23ba46fc96311d922fe4ad88ea917b24fc47448bb9266237a45ac92b117d22b64ab88bc9157254c45d48a9925e22d2451c93b115921d64a588aa80e3249c454403d924a228a019c923006500860108874805700ac01e40498056012200bc01700e1005600a80708027004c038401f9342007a47bc989003d23d64c2801e91e725e400f48f19352007a477c991003d23b64d2801e91d7267400f48e99302007a46fc975003d22fe4b6801e917b266400f48bb932a007a45ac971003d22b64be801e9157263400f48a992d2007a451c967003d019e033801e80cb019400f40438086007a020c041003d00ce019801e90eb248400f406980d2007a01fc03f003d013e43a804e90a321d4428483590ea20d2031c8b500c5002e45a800a912b22d444a4829916a20a2404c8df1011201646f88048fdf237c3f747ed91be1fb226cc8f709b11fae47b87ea906323dc418481d91ee20722f6c9070bd9224648388909093241c424481b920e206a423c905108d205e47f8816913724344764899921a22aa436c90d10d9204e48b8812826f245c09b4881922e22a2121c881048521ce4408872811f22ec0474853917622b224bc8e9092d1df647a877c905723cc3be481791de1df2409c8eb0ef92046478877c8bdb22f42f64809917e17b226cc8a309b1125e44d849688e32264238424390a6090a09bc82b026d023e40b808e80c7204c03148059022018a027c809009d200e401804e8fdf2014027400b8fde002a3f6c7ed00151fae3f5800a8cb7195432d8a68965317fc5944bf98eea33ca5e8c64d18d12cc618b8b30977b19ac5fc490b8bf2242a5dcc79318fd2e7e2ed8b9e961b00e4586449b8086126a04dc09b18212ede32b8c5a95cf1e2c57340a58f1e02922b2c78f0ac92cee3c58bd08c77178c31d4b2f8c9a32aa262c78f1859130e3298c0e898317ec5de44bb8f1e2cea0acc07502b102ae01280aa832b009c0ca4197804e065a0e1c0390385071601c81c4884f00ec213440580521012217c079097500c60188bb8885b00c45db442b808610aa209c04308590a96021842e854700c420940818102131214fc081098102d604084c2805b00b405a40b9805a02e205bc02d016d01fe03f829e82bb01fc151407d80fe0a92023c07d02b900f601e804682bf01f40af4049807a0122590c233165d103e0218b20819700fc06540cf807e033a066c03f0199078602081e083b701040ed40d1807e0342150c031081d02ee01680ba836701fc150402f805e06ca0efc04103bd078e02081e283bb01040ee44118062104220bc031082d06c601781b0835b00bc0d641af805e06ba0d5c02f035531f623a8c7c874700c41d14cf38ef20acc0ca860899e3055c19383d899df04842c88ced80b20e9a675c4570d6933a62cf8a6e99cf24543e5443188621d0a672c4570bee1cac3574ce394b633862828a6e99bf16645374cdd8d0a1e8a46dc8e911b5336e353854a99b30b5442cc8ff10b1235e48688d699af050c1b44cd58dba1b7c02d4cd3843e0d9a405c80b00c53346125822a9833108460c45658aca0e3c3d7426d84de09b417c40a5814a0e3c16b4ccf82160b5a403c04f116a201a666c6bd0f59332e2a98a7099931da423e876e984f12e46138be0998f14344f14cc597e22eac61a47e78fce002a5cacb9506cd330e130825f05f12216483888499831aec53c4cbf82f605e41b34cbd922a1d1265dc5530f5532e61238366996f06fc2f38634996b1c543e44c25844e0d9a465cc25119532ce53789e30a1a296a658ca6f0a16296a657c4cf14e132b63a287ad171b2d7c47146fb86de0d9c0898b008ddf1bbc5c646f98df2016437d4cab8bb61c2c31a4ca983a20c1a653c66517e5329615883bd0695328e02b80550df932862bb87c10797151c2a2825702262c6402d43c9879601ac1e44c9f8b4e1f3264ec77918cb31943e54c9b8c72233e46788ff12361f2a64cca05154a293414a83ad07ad126e215849b09521daa64bcb1115d532562c5858900b5324e2c2858700b5324602b8059073d323e25c87070cae1af43a14c8d85e20bb408e80b699170de45294b2b965600c43134c8986360ac41d582f8990f1a1c5f648ed91da1df25bec04116f9321615582a91459320e3ca879314e931fe0c88c7f181d0b2e00d801d059532062ed85dd1569202e482880a98ff2d2c16a4c7d87da11725cfc633173e181a63dc02d023a23f263cc02d006213c263bc2ab05a931d61548b0698e71b0c3d5474b852a1d2a638c64d0c0d231647f88c498cb)) (q (ReplayFast.packedGroup 6 0x36ae40988c10c11369e1968da5865627ca6d1c34b1b33036c2a3405380a6344626d8ac88b7b209441387eb109a0a3e6cb821280a734441928d1100a60a3c4de8da30b2616643e38da51b3221ec6d387c106e216f41ec4da78afa0dcc6d3894711f936961a1870505561efc3de8371192215f463b839f10aa215c127884310f20d2c06d8da51b4d36a62fb86b09b4f33c41eb829513e136963b6829f093215326d1cd11051e366448d8c5a9b3b1004305428f851e064462d85990b3a367454286e10dd62a2c3848a889b3b0d0c3df87bd0afa0e7c3df824f06e21f1c2cc81910e0a368c42b887919e20f5c54282951b3a27c26d1c7bf049e0dc40c6818703221c1415585231b120b5c05180a7150a36744f882950e121c4c1eb887910da0d2c1a48b3d81d22cf41094d9d8d021da2147c28f078236726cfcaaf0e122ab2147c523051d014e0298d9f187d36862ee8a889b3f246c6ccc85906e631da029c053187d09760da8bda80a734446cc859b0b3a0eb448d88591b1206442918053123e1fec1b983d907ae01d414a825d13261bac4cf4053923621646c4891910da06340c381910556148c1a187bf0f7a0dc44de857d05ae0d2c1a4839f014603a402988271046213448f87fb12362fec0c283d907ae01d414a828903ce07b456e821317b6264c4cb899f0bde19dc5964d998f92247c3fd8d990782363a6cec91f0ff6363a6cdc37b031a31da6ccc5231a221f24147c91b123221b448f87fb10b236241558d51075a0dcc67883d718ee0b5c1a5834905120a3c0c380a301d22094413884d0426365c4b587ea9b2f132c2f4c5e9102d36562cc8a009b27029c6788b7505ad36462ff821d0d61346e1b98d1b0f99363e1b9815107b1363606289d89b170c443d04d8985560df4683c0a905ad097648f87fb123221b448d885905560eb41b9834b06920b5c1eb808701d209746834d87802e004c02046a185ae040c1a544678d3e119c3504d8590462124109834f010e03a26c1c84915b936062f886e50c5135fe2f786750c4912de36584b70e85217e0c8866910be31da6bec11d09d935ee0c8860a9af3246c69fc85905ae34f604f84ec80a308cc0288d2499bf247c3fd891910da246c42c82ab075a0dcc69e405180a227fc66f8d3e9aef09a440643cb8f820f2c3de4d3f8556148c1d68373064a34fc3e64d3b810e34ea6bacaed0f7d01461a1805118f132862518c7c80a315dc3e087bd04ae0d0c028839e98f315dc3e087bd04ae31e46508d73023a016c58c854b0126303a6b9c57709d935c639086409adf1c245744d6d90e6247a6b5c0a713b135a66b0889b1acf135c3f54d65875a0ccc6234d6389721c243a14d618bd2135444d4c5798ae1e626afc6270c4609540d54d5d941e351c5614d5b852a0f5a6acc1f503e605840e24bbb8dc22eec64a87bc9aaf06ec5ed4d55957a12e45334bbb8dee17c43df8253049218a435886b5081612945dd4d53882a1ffa6a8c025004e0b626a1c6770d02350c25c8ab6846708cc6874d1d84160d22119cd1d0a3608cc6a7caa91a4b34945474d4d970233c46a5c7fb123d08ce1198d49943e32666918a1a8467340c1a182ab046628145488a83099e0eb41b983250f9a246c48f8859102e1fec63b85d9193206143758d458d0218926a0c6770f3908ce68182331402316c48f87fb075a0dcc19283d7052a3502119c5050a12297c15584db099e0eb41b98b811236246448f8859102e21b43fd8349069605bc07080e51a8a35243d2831107ae0b5c12e82330156207c42685e3042535263408a6913fa351e14a832507ad35163ce8d438cee29926a0cb7b151534fe48d8919123e216443687fb1a7b0b5c1a58cf107b2040404381271a7703a4055881d104934e62f18715113624643e44d37895210aa69ac5ef0cee1902699c40b07ed34c62f786229a3b3474697ca9f1a5b2a14695c50913d5141e5548ac70a0e2a3a694c3c1077e200268ecd031a3a28045ae8a1a8fdb02ac3f6881e9a4f2aa4692c50514d9347668e8a1f1a47141450b4d218562342a68ecd2116ba3472690cb5d1409347e0728af69a3b0eb41b98b811a37247c3fd8cf113b1243614a890c9a3329fc5548d1789fa2a3a68acd0701cd344e50f84fd1435343e6878ce399c629ca688c4fd1401343e6878a830a2a2792687c50309fa27a2686c9a91a17226c48c4d098bb6226a5aec3ad12562d743e64d0790462b72191cd0706460cb45094d0793ee0c644fc492b86e624aa681cd031a0b2a442cf8a829a0716542cc8a809a030ac417c4cff84321aca67ecaa70aa62a6a67dc3ab06f20f5a67cc2270df512ce25b84b3100133de51e86c3147133d60ea864899e733543574cab80de128c63fc6b7124208a2634c9f113da323c4f04bdb8bc62f6a5dccbb918b70eb43e64c2d935228fc5f88a3c98231c1c34e4c0f828603ea5fccc810d86181a5dccba314592ede45f88ab170b1774303497992f22af43618aae93530ef43e649a589561cd44d0c06b0b6526762ff85b1857a1e022d7c5b100da16ba4ccc06900ca16ca4cac7550eba1aba4c8c5fd0f01256e0a380ca8a37146c4ad40d1828e03424c6c5f90c812626332866f1561261615e878102ee0bb203dc07b005526064be89f9063a27624bec331063627724bcc6bd0d922ab24baca0f14ae28a44ab8ab092e3) (ReplayFast.packedGroup 6 0x37ce1d68d4786e6351a40cc86d05562a644cf895d075a0dcc19283d907ae0b5c63b834b0692366c0aa8289010e061c0558819108e1f8c6b08212915f0eb44574be797ce2a626eac0030a3637546f2c91f0ff637ba6eac32b0faa0eb415587cd0f962dbc2ca859d1316271454c83731bde3754389887b100a21644138bc505ae02840744dcd9a4a0eb429184db1bd615dc3e685931bc90dee155837b1b9937766ee854496c32d842624df1922e1ad26f0c5d90c6915561628780892f15546f044418fd21ffc56e87e30e22110424b4c59813e31626f7c3ad1bdb0dcc6784deb864a337a35fc4b50d7e1d0a6f4c2c31bcf17fc3c04de58a8e378e6ec84ec9bc3038429a4ddf828602726eec1430a95376e402882e9bb30444049802c9baf04442784dd585560dcc678834b1b9f21b443c4ccf8556333a6ddc6e10f89333e1be8cce9b2711bc3f44d799092084a5e2c2ab06fa2f126bbc2ab1b2534fe1a78ccb84121ac2001c0031a912a9e1c087ad046e0d224d9c3c1077e2b724a4c5091435250e1588bd2920f0eb4458429f88e60a7a458c37902ae0f62426c9b30026005c00a88ba9013250c3c0471f887a14ca001c00306222134192800280a3158466540038006014438f8a0514060eb4363471f80060aac028837f0e3e2a441d6880910aa2d3c4218b4712260d2c3e68527098920261d6880906fe31dc6cd893b030a061c54f88b11522271c4a6898f05560dfc1a18907098a1ae4237855f1006340c54187cd099e246c48c881710da17641a5862501ca19dc3f585e51541202654882ab06fe2b2445884c510be21544218808916324245a388af9a061f3242fc37f05560b5c04f880d898a153c2764809968e0d2c29387cc800b21b4002471f800601441d686c7138a262c4a485650e3e279c2cd87cd12322d7c2dc471f85560dfc1d686c71292262c4e28a710ac213144848843168e0d243e587cd16de09a42ce8dc08d8f154c2ca84c50cbb2eac3e64563825e022c07444df8bb6194c306408982623442002c08701120d3c44d82671b95000e26f852300a2000c50283ad1b76271c4a6898f05560dfc0028aa7011a243c484885910862d1c16b834b0f961f345b78103010e1c7c099880c811b0aac1bf84c50f5a11bc4358007020a042c1a582d710b221ba002ca73138e2534155837f000a02344848843168e0d2c09987cc811b0aac1bf84c50f5a153c237886b1a7e001c43781050695001e2b587ef11610016002890f0fea001a002ca7306fe217c4e3894d055613143d6854f1a7e21bc002810b05ae2d3c481800791e619cc530400588de0aac1bf856b115e22cc4588821009e366c11b86c710aa2d3c1a7890301d223cc0028007011a197440488128007137c2918051075a000c2b18311109b374c3d08a0e8d4300544544563925a26bc155837f0aca36543e6891b123221645af886d18ee0b5c262834b069208d40b180870ac6200c40387ef1062213c413819701d22cec02f821280070c9400144d9802a237a001c6a10a460aac1bf85650b72243c484885910862d1c6a88c771b360b5c1a5834917021f2c3e68187010e09a42ce80e9104a209c40e884d0156084c34d881709b2000c4e0859a8b730aac1bf84c50a9e16e46bc87cc8acb0aac1bf85648b7316e426246a19b9e35da2b2c565121e242442c88430d4135de4c189bf1282148c1558cdf0f9a278c2cd871b8aca2e1c052459b8b361674155837f0e36243c484885910862d1c16b834b06921f2c0508d768e37166c2ce82ab06fe13143d6856310d61fa44038add11ba1c6c3e5891b123221644368d1106951c6e155837f0e3609a438983490dae21bc42c893a90d70aac4354dd3865e27626e8c32b13b9373e19589e29b9b063416d4dcb8d2e084a6e4c4ed14f9371663b8d9b030e2bda6e1c40b09d534461558d9b05ae1fbc043882701d1137e02883ad09be28146888dbb05560dfc6e187cd1236246442c8b5f05ae139c2624dc38b4e2a0a688cd11140a148c6e28dbb138e2534155837f0e3e370c3e5471f85560dfc389871b0e3e09a45528aa315420d242fb867b10de21cc42c891318ee24ec3d68185185e2a7a6e2ca05138e25344c785231b7637126e3c2ab121e242442c881710860d2c1a4816f0d36084c026818d01d2028c16d4dc585560dfc6e08b6f1b87246c48c885916be21b46c48d9b098a0d2c2b38dbd10421ffa6e0c2ab06fe201440588271b8213143d685670ad21ffc435cd9b046e21ac42a4dc18556243c4848859108636f41a544df85560dfc2b084c51212210c5a3834b06921f2c3e68b810b3a2804487852306fe0c941348859055631dc6cd82d71b7a061c26f8827102e213434d82129b7f02a416d4dbd8556362416b80a301d136ee19589e89a272344408423384260d3a028c343046601444d98a2b1a2631e450c4db98bba28926dbca270e16288a6daca250e12289a6d8c7c10f7e1bdc58248b78bc2177c3f3405184660d0c0288aa9139222dc63c8a72916f28144e3898f0556148c1b98325116e36c416b4db38e2a2a8a45bc32506e60eb4155885510ae210c5a3887906960d243e587cd07b204cc13484950202202c3f8882d116e056428185a89b63029c4f44053954a1c24551405180a2014c68b4daf899613343f34dad8be21892029c05100a608ca6c9c3731b25))) (q (q (ReplayFast.packedGroup 6 0x240c3e687c917e213143d68dc71bb61c143888abf0d721b3c4b089a313aa25d42f88d29020a34fa052c37f055616dc16b809f177602943e6891916be2032052c2ab06fe0b5c25d81871b36354426d80a51236246448e87f516be376c26287ad1346275454d8ccf0aba1ffc3f78847103e29ac002841b015502961df83bd0976061c6cd82ab06fe0b5c26d89570f922fc43858711014a1c7c267881b106e071403989b3007600dc4d184fb114a376a039c07300ee27543378ddb107207ca40dc81b1092084c3fc834f10de21c440b88530bda0fa429d47f981ca0384055471f8976061c6cd82ab06fe0b5c54d898b1bb6333c5b040a58f921c445f883bf078212ec0c38d9b05560dfc16b8d51014a02844c584cf10be243c48487f51102376c4d189d5101e34a43f5855d0e3d10e63fc843893170efc1e08a9b131627146ed89b311f621b46c246c7969e240c479867314d107b66e58bc303da284436385930fae0d0c7068a03111f167c500487d864e223a363c7d71b160dcc1d682ab0f9a247c3fd891b10b20b5c1ec809f029a1a6c6b589fe8d371f5c2c084f30bae174424e847b0169169e26389fe83db2f0c1558dcb03da169c4d389d7158a0eb41b983250d8d169e70787d70b260d0c70683250b4e215c43c8df88b4f169c3eb8ba90d3624ac542469b8b4616846cd87d70b260aac6a0887d188613241d683731ab631dc43d887910ee061c40b886d168e0d246ff87cb0d361c2c1098997139a360a621ca77075a356c3858b7310ed21f63eb8d410b0217342578a87075a0a546ad86590e16310c43e4ba99bca0eb46ad8d4110ee2ea454a45a78556169c2d2859f131627141d68373064a356c43d887910ee21644368b4718ee0b5c6cd834b1bfe1f2c0c3810315ba1c246c24e0f8fae164c1a18b5d1c1b15c42e887bd0f8204646fbc257073d30f61f58410977715b427648158cca30f22d4c8150b512d7654c89d38b3e2a2a0f6cbc31b9607b44af8ac483db07b44afc3251bed07b63eb82ab06860eb41b9832516ba1f34557891b123e21645fd87fb18ee0b5c1eb81ed03ce257c4e9879d13e219dc0538ab714f62f6c63c8bbb1579382e2638a8e987b064461e4e098f922fc43858ab497872f0c5008a0f0a1627f2703cbcf17162fc25e1c32505562f0a363c6c71ab538161a287ca9c07231c408407980f201dc3a44e0194ce145c53c4dff877e1c4c3e54b638dea2d8a6feca8b14d2142c5614df58bc6226a6dfc53b0a660394070855715ed0df6155837d1b7d357635d8606978737d45e18dfd134627541d68d5c9bfb376c4818dfb8ff637e61d68d5a97870c941558ac3133e25744e88a69075a0dcc339879911f623e442b886d168e366c5e182d706960d245b787cb030e04cc043810304d2018c4028add0fce213c41382131ac203a26fac3251bea37de1d68d5b1a961f326facac314d219cc6b24deb94da2b1c29089f49abb35741b986c790f621e443b885910da2d1c6cd8c7706961b1c1a44d5b86e6356a6f2c92b152535761b98d5c9bb719bc3cc4dd58cf61e8a6e6c331120d3116389828b1889372e0018d489b8f0e046dec6d10f59302e59786c918162cca622cc450f9536be198815707b934060dd8d00836f179c0db86349b530fb46c7c475082135e66ec84f09aef376c0ac4d3b904e213c2f88af90d6a114c68d818505b6028c27080e9102e017c66fc16f1b9522be42c82d686f7159c2b48d2909ce0dea044c807109e0dfc15580888007000c38dc9e914c21434541441b877e0f041bf82ab065622bc05284bb05ae26cc0038803030e028425887eb08361102363cb6f0f96061c09982690acb2b743848d788a2b2d7c431400380062764001851d13f9000e001837f055615941d686c70a2a1c6c2b084c51212210c5a3834b0f9a2dbc3e581331a751c6e4f1851586fe0aac38d832b0d8e145466f87cc9a7725ac4d582ab1212210c1a482690696243c42c8be700c6201456e884f104e371c2668daf01d2061c6df4d1b854218a238dc5611a2e166e5c384c48a2b0cac28a82ab0e361b1c4a089830b35345e195888e90332e1c16b45158a2a26fa2dcc6770f45022625d808910311596001837f0556136c68b85950b3a0eb468d83250aca16e4487890910b2210c16b8d3b0695346e19585b90656244c3fd88b09a2f136c1d686c71bd61f325f3c025004e0b6a5e2c64b0f452cf610487050e26084c4278807139e36a44e644b380f212ca40cc34f030e084a2dec3271aed000e0018d9500060eb468d40038a36000c40c85bd1a2e29fa2dec2ab0faa16f459e83ad06e60c9414a83d710f621e443b885910da2d1c16b8c771b360d2c3e687cb16de040c0c381330b2a1c4c384898b138a361456e4b3d855629ec54c899f12ba27445f38595099215441d6837312322d7444d886d11322abc2ec8349041614cc1048abd08761b8435a45bd8a462f1459e891b1232247c43687fb1be621641558a7b133e25741d68373064a363c1eb82d718ee0d2c1a48d9b0512021c0c385bd1b792cf629182ab13e2316c2ce83ad06e60c9414a87cb07ae1c4c384887b10f221644368d9b05ae31dc1a58349010e040c0c38b3c978b379419583ad170235dc53748199b9a206469248af86562f146cd87e89033136c28d80030faa3754457891b1232247c42c87fb1032) (ReplayFast.packedGroup 6 0x1f2c5b787050e121c2c5058a0901b2243c484885910860d241a58133100a018c413884f02de0b6c1be80a3111e03a20b2c4db125a26bc1bf82ab1236246442c8b5f10da13143d68dc706920d2c2ac85670ad21ae436486bd0412280c3f78807140e34ec505407380c225bc4d7837f055601cc0b2890f121221643fa8843168e0d241a58dff16de08ca0b2c96f125a26bc1bf82ab098a371c2b385690fd2059442c8dd304d10596437891b069637fc5b7813315b9023658882d680e7018449689af06fe0aac3e6891b123221643fa8b5f10da13146e383490ace15a4403883302c901864b7892d135e0dfc15585b700c2283c039808d123237fc3e58b6f0e0a1c243858a0b14120364487890910b2210c1a4834b02662014031881f109e05bc25d82db010e040c19380aa82df058c11a821281b317dc1bf87ad0d721b245038677101101ce49689af06fe0aac3e6891b123221645af886d098a1eb46e383490696041436786c9000e1fbc403852b103e20cc40b816f032e12ec16d80d90ff101864b7892d135e0dfc15585b700c21f346ff87cb16de023447d8073121e242442c884306920d2c119c133101e20c40b2cdd315a62bac0b18235032d01ce1bf87ad0e76374c479406186fe0aac48d891910b22d7c43684c50f5a371c1a4834b0d9e1b2408287ef100e001c40f88330a56205c0b7819715d60b6c19787f8800b05940cb400183da372c002807300c20eb4000418796e62422000c325000102361bf82ab16be21b426287ad1b8e0b741a586cf011304140034001830e02340448b7f000221541454001898a15a46e38567100e213c1bf87ad0d7a15641558843168e08cc1a48dff0002084a145c089098a0dfc155826989ce0b5a044cb7f0112061e4ab837f1396061c4e686771bf221ec43c85ef10b22d7c25d87ad030a30ba0c3c6590e16339c03c40898b6e0224046cdfb12250226046859f130e0b72030c073075a27444ae899f011201841bf82ab0516243c484885910862d1c25d82d71b360d241a587cb16de061c051813304d2203c03187eb109e0a3a145c37f055613143d685670ad221ac40387e911ba0a2c36b893b10aa210c5a3834906961f2c5b7813304d22b72145c2ab03e621646cb82d7014637120f9c86f123607ca044c06114f627444ae899f06fe0aac2db8089121e242442c8843168e12ec16b8d9b06920d2c3e58b6f030e027c043813304d2203c03187eb1776213c54c82130a5e17a2044c9d112ba274c046407392be0dfc15585b7133e25744e883ad0f9a246c48c8b5f10da13143d68aa706920d2c030810508de201c46e880310b20dfc155893b09760b5c36b8187010e1a5c3f58d691b2e001a030c32b13e100160f68dcb000a01840448da500e6018404489d5134625841bf82ab051616842d182dd121e242442c8843168e12ec6cd83491bfe1f2c0c3856485bb168c2d0837f055613146e385270aba157c1a587e910e62b7448f8dfe8517018404489d5134625841bf82ab15360a2c487890910b208cc16b8a7d013e2eea145c061011227544d1896106fe0aac2db808d04662154145423386fe0aac4218b47069637fc5b781331b8101ce03080891b4a01ca052c6c90e8501ce030808913aa268c4b082dd169e244c2628dc7014a2a6c2d08072814b153c4ea89a312c2164c1bd823301490dee6e48dd90a8d0b76044837f05ba167c54642dd85560b5c04f8a9b177629f4145cd1713e508ce2d28a8c81130dfc155832d0cde376c47d890111f22d7c42b886d11ce2d1c26287ad1b8e2f9c5758dff199e1ae436786bd030e02241a487cb0e162cf2044cccf05560dfc5f387c700f21ffc04488470a4e08ca0f9c3490d2a1f2a030cac3065a1b1c1bf82ab00c229ec68b89f080c30cb4155837f05ae027c5dd8b5c806b29ec2808a8a800b07b41bf82ab1b9616dc6fe8005006a1f3448d8919107e21643fa8b5f10da13143d68dc706920d2c35c86cf0d7a0b7408282ab06fe2f9c1a184bb05ae376c0c2818713aa25d455f87e90ffe1fbc2f8889f108e207c31282130c96017c030828b188a0994688842f03e6156402287f8806b00d416ec32d151900d601a891b0fea376c546403588361f244e08a8d0e221c2c6cd82ab1aa20efc1de837f0cde376c47d890116be1fdc26287ad199e1b3c39f88031a520b7401a8d58800b372c0f68dfd1b4e0012052c5690ace34a2039c55d0abe34a2002c37f0556106c16b80a5000a1f3448d89190fea2d7c6ed84c509ce29f2002c71f00e6133c1bd8005123624643fa8b5f1bb613142ac8a7c86f727544df8ddb0ab22d82002c7c90e2212ec0c38d9b05560dfc16b8d5112ae26cc0028ddb14fa362405185591a521f9c262843d1212220429940058f921c444d988490e162fc41df83c105560dfc16b8d5111f624045af889b098a1eb42f683e7199e157439e8005088101ce1df8d9b055635441bf8073123624643fa8b5f10da376c26287ad13aa29f42b485670d7a0222039c3bf077a0f0438f87c917e20dec38580728e3f268c280898280e712ec0c38d9b13aa01cc6ed81c511f61c7c41b437b8f921c445f883bf078212ec0c38d9b05560dfc16b8d5113661c7c47d8ddb14fa36241bd8d85098a21cc489471f85560dfc16b8b5f10da13146678d8488370dfc155834310aa2d3c4218b471226)) (q (ReplayFast.packedGroup 6 0x2d8e0068b6290e700344394d75801a35d2297c00d0a5d11ae006846a879700341e54d87801a36c267cc00d1b0d33ce0068cf880cf00340334cd5801a33ca032c00d00c900fe006803e80d300340344041801a0102021c00d0085253e006894e992b003464a46ef801a1bba649c00d19251bee00686fa991b003466a4bc1801a3232596c00d178123f600688fc960b00345824b1f801a2c7a581c00d1659016e006805a960300345804aed801a2bb256ac00d16050b8e090811506d501c60388ad505c613ac6c2c481082101c60068ad505c601a403886eb16c61bd447880b509da361408b85cf116a14244744d85801a01a417186e10dea11740388b6315aa019427681110a9616d26b8c59f0f912b5645e858111d2141447842e391e222f417185810a0a23a2171c7bd05c61f5c43ac8e9136623c2171c7c510ea007c17188de934f11d422d49998492269a171c00d0efe010402184ed05c6266445d88570f120ca447d8ad51ae21e624ccc371054e027c17188bb0f120ca416b4965801a266243acd8510ea25943de4d1d822603ea43ac00d1b0a01c46c4800d00d216242bb845b10ea01c464a854f1b0a23a4153877f006600f40108371072e092445186b5117e16541d688f1099e2e0448c886d113234726c4cbc112cb1f544b24d858b021f643de4d83848e08a26adc00d1ab535c63258645115935ae08a80fc992f0c641548c970f3135a605984ec9ab71c14385894f11592bde17782f3067a06b23d9c8bd11e2143445a440387121eca1ffc40307f60ffa0c4c18f03122bda4ebc9d711bd166e2cd84ba92eb17dc39689749ab304fc06547518ea2174a5c9c54f189123fe1b982ab11fd16962d28b929a7f00ec00f4b6983ba0a045b44d3b8e2a1f2a68bc3b7100134462cf87cc8bd319fc2f44d078a8a12ac357412d825604b43e641b384ea06ca63fc27f03b931e63c78295071232b2633c3d70f5a31165af887884d709ac622416982d2058416a4c4584be0f5a621c2b5099a226a042c08515ed30ee1ca82f2986f031417f49d793ae22d2617c78d0ab21eba605c7d516f12f9e3ed8b7897a30a5425c8748979b0e140c682d483872f340e14bc3870a0b5411c83d6975308941b74b7390f22d7c6244b6984f21ac25b0c283079d2d762a785d096b70e241d982a90626246c48f81e790b221943fd82d505f2079c5a5c38907ad2cf6115836c965f0aa418983b101920bea588c795070e341a4a3c67f0f4524fe343833e80231e843ce8685067d003e28188f0801b0044007800d116a251c286893e903706ec40d4afb8f1e20643d64af583b61922290c52111690f0e1e18aeb81860bea4ebc50f11e1274e5ad82d693930f8c22349c590d20bf24d9c509116926be38385e30fe5041e1ee810707ad269e1ac822893170a34136874492eb0894358496592ca237a4b7c3b305f1257e0a4814306d5255e32086450e52076a49dc5df0bc21f8a481c70b195923ce14a8926914b108460d489f8a0622d244ec42b0c91223e364801e9117204c48448898946152a442c193187521ce37286e300b51c0602b80550e0121c61cd839d00b521ae1cb8399192a016c24087bc90bf31e42bb87c10f7a0e5c1cc848100b520e6078854a903f1c143b4481b919a18d2406c36904920dba404c37912192016132816704211fe6610836d04f6334238fc1a70c491b1e3c58389064a06442dd469b87660aa46338ae48d2b19942ee87090c0e19ce65388c311c517b61c6815307bd16ee46288590c1213d63bc82d489cb2eec2b68dd90a8e24bc2a5446b8b021ef43e0825708d6016c246c47d027b17342eb813d008d11ae08c811d0d3510162318404886b380c30344319392005400988e8884f1784156881687ff062c57a42618bee35c201dc6c90f16176c326870b08621f2401d8633173e2f444668bfb005211b44618b5f11ca2ccc3d680790e86043411f804f091a16ec4508437085d00ee38584310f9219342ed86c90f160ffc249803b11ca238c4628b5f0c0e1eac1f08261111213d4213426188da22142728404826b0ce4183403b8e1610c43e4849307fe00ec3e58261026a19342ed86c90f1601e43a1880b0fe2227444584350c0e231c48887ab08d616ec217443589260f8423484270b3210ba218c70b0c9a176c364878b1236246448e88c517f62d7c4738b330c0e22345978c0b0f561eb403c823f02c211b4086880710662b940ca43ff8e1619342ed86c90f160ffc3e4891b123a231447384310c0d0ffe21089c10e16193436483ff086a1d0a1ffc03b0e1619342ed86c90f16239447188e1118a2d7c5a38b330c0e22343d587ad0f9608fc1ff810d04c21fa42f642618e161934364826b04c22cbc337c8cb0e8919a62fc85fb117d17b6249813515b917a60e8833b0405159605082af05ad14be27684ef02422da2220c5e315f510f63bf8c7e883719a43cc43e7802a005c01f437d8e42190a16ec2dd06fa27821dfc67311e50df64f9850b13c90b7616e832f8a420cba1bdca6b065f143454642dd94d60b662878a5c851f29fc145c9f50a3229b2134c2d91696137a11ac40d186d08ce535851913e507b628b850114b90596549859f150904ce54e859f151d03664fa852114d901ce2c0856d153901866e581ed000228341d6896f135e0dfc155806100e6283c0b287cd1bfe) (q (ReplayFast.packedGroup 6 0x16a580c9bd16012bb64de8aec95ab26f456a4d6b86da0d9c0a08d6a99f326f467c8013002e005402186469dfb26f42bc857500b538b62ee8e2c9df70c9c2b24ef9937a21c43df8ef784aa0bca26cc9bd002e13623f4c78f01420b5a376c7e70fd20ab43764ef58902120c2784ef3937a069c38f862709023792778ca3703762a82777c77507660bea632c7710e16195c6324eed8f1e01826fdc9bd1bf5311612b825505e9241e4838c451c793bae2fc85fb1151335e4de8aed0d611d463a787508d4326f400b86a0971b069c1784845971a1d0a1e9c14919ad07be18a81bb0ca6176c3c981910c1a23044648af3108a2d3c17c81ef07a60b52774c28103b53b9e4de857f0b06016a772c2c500322d0419c809112653b8e3e88bfd1cc13b862ba854a9dbf0ecc3e842298d6a1abc13e82289dbb1abc35985ff04f608a26d8c9bd1b621ef231bc1bb0cbe18da6efc77f028e377a76dc9bd08a6016c2b980eb0a8d3b6633f86429daf0b2416388ba9dab006c0654097827e025a769c117008d3b4635e8a249d9f19d43214ecd81e20db2287ca2913b6143c50d4ecb8e2a2892764c1bb037e0652763c38b05260f5a4c5c7ff1006202c418890513153b1600588329d873af450c4ec18b3e286a75fc14501390a7e24c829e86030ef415883009d7b3a6c50d4ebb91ce1d1275ccc1d0f553ade3d58bab17453ad601d8a269d6705442594eb1987e3abe5d58e3c9d2f100474b4ead913624643e94eab983a31ca754c0830fc505b60b682129d4f38f4752cbab18b53a8e38a8e549d431f9450b4e9f8c66108450b4e9d94323a6e27f8a169d3310843618b9e9d2f19445cf4e95942a0ac45094e9388ee11725e9c31317a5222e44587aa9d230c4c19289f89d1f01542c84e8d94aa1b245274097812e03ea745ca1313b62854744c31d075622c2743c6510c9a29a247bca271432288c47b8a1687cf26f400983e698e3176c638405180a229cc2ac8a909d0b344c60d4e83839a0c1a740c11d074d39fe44289f493a7274c5834e39937a005400b801311d538965478e1993ea14345364e11850233e64de8cf8935f19644d7400183ca000234ac6bb0d29000e1668002889717f42254c75863a38e25fcc69317f1221618b8c748d8b1b1444248158f262052398c9bd0222016a397c72f00de1cc26dfc4c91b7d37263648dc89c071e2c7124189804e06221ffc02707fd018616680608897112c70c45bb8f2616ea34dc3130d3516f63ca85bc92c70fbc4b14bf98f162fe264bc5dd1c2123fe19288fe979b1e2464b44038f1e100a376c3251799109e3c98426846b1bb411a48858f262212655c4ab19552f8e2f18be298e71e2c63948a58cae22923f2c5dd0fc9369e3948da699eb17ec67a492b8f2624aa66fc5ff1c0510161f18404846f08dc66f4d338be634ca710c6191c4126660bf89989b0705cc6c146698bee19a273ec9bd002a004c00b88ac9ab3025c6ac4e7b937a004c00b8015129d2df64de8b7c99f3005467c4c178626305a73cc2c70f012d6e3c78b5a83eb011419881f49cef16645f84bc185722f04719801918fd358e3388d629ceb0de44794e738856191256bc42b15ad39c62a784ea9cdf1e3c1bf87ac9cdb0ecc6cd4e6b82f6076a4e2c9c511a539a60b981ac9ccf0e543e24e6585520bf2731c01b005920de60f87ca838b20dc0e24e618bb618d272fc2b90269397619c8dd49cb71e2c36185dd167618241b8841b830a0bb2199c333083539663c98dca9caf1b343ff4e558766176c32981bb119e18d220dc7850835339e3848ce7194d394e2a98bad1ca316545d14e4f8db61ef2726c78f0712392e15482d692c7102c4b14e498e6a1ac2723c04517e9217e3c6838d0ad21eba146c28d10bd391636882930e89390e5a083ce9c830c743c680a707120aa44e98e389c7f06841794ba18ce201141988ba09c7b0de43d64e3b816e0bca245c48b092a1d0a71cc3b3160d38de22c85449c6b0a541ef4e3385e202445e04e31847a0f5a717c0f906d938b636186089c4b1b2471286069c57234448e8be08fcb1e4433187e49c53195c5ee4e2781f2152a712c8c712221eaa711c3ef082138861f78d849c3f0ac46894e1d9136218c5834e1b899e342c688409981321e0270cc6e308121abc25483f69c2f0aec15c83791459369633c8da49c2b1a1c19d879e9c270e5415d83669c231aec34e4d8f95b2363a707ca2d1aae294a706c91f0ff60f5a63fc30b18fe0c226e7c3ab0562249c6e783489c07089c35a4de585e20bb408e8de49bfb0aec1768dfb87220e4c02d4df9857a17d417882ed0c4a189c08e84811bcb095c02d4ddb8cda29926e9c67f169900ae19e802a9b931e2c65647e58d761f926e2c4830242016a6b3c4d51acd34566e08587192623f41cb87be826314ec2998131020a34526e0c7c10f7a0e6447e4db195da0e743e04da78cfa073c3214bd98f161b4c5ec49b7936e0054009801711d9098e2f985f511d904b63e58b6f025a098c56e4da58cfa1c0a014c029004e182a27ac60509e92c4e5698b13179d26b605880b301f922264448546916b26b400a8017002622d26cdc2a906260be26c5c11d005913d63b884f4992b26f464a4d899a020be417d81bb018a27b2680ca871a02292242fc29310010036006885e90d700344354871801a21c21f3c00d07cd) (ReplayFast.packedGroup 6 0xea41fc864b1f3e3e247d38ab30f0a2db27cfcf5f089a3f1400a85fb1f7a3d0c1ab87c518fa15141e28f9e9f9724645af8ae49f3f06142c983a90c9637ae6f58f9f1f4f1e0c5b6cb6d06693e7e5588abf0f9a2e2c7164f5f889a3d7c7e2801504f60a0c7d385f50d623e7a7e4ca6b151a14344f94fc79f8e1e0c3c78a289f8f2b1c3c48a2a9f8b05240a085469f3f00647cf8f429f871e4c3064fc19a9637327dcc9791f722aca716c78b1c593e9e7d38fbf8bfe3eca7d3c06b003a00647a180fb00ae10427afc44d003a3e9c7af85f50c3e3ef400a80f70292152463e845305413ef6163827f1f7708840c14fb995821aec5624335866a1e627dbca0715562ab451c8d3b17fa355a7dac7cd0f963de43858f7a9f670a0c13d86b09f6300045144faf8f061e3453e4fad8d7a3a9a7d5cf5d15661e4453f4fa7803a0a8402b84751f4e3ea60a481410a913e9e00c80fb0a95396652c8ab31cb228aa7d2c11101f53e8e3428d4f1a921e3c7d0cdcb0d232914524850514991136226869100da00644448f9f81f604442764b9785562e5a7baca23143628944528a16889b00747ba844d05413e762f186349f3729ec2638a8a9f3329e42f18a769eeb3d7c30f85f50d2201b400e80191a36015c07d8f619eea15227adca49098e291a5f2cf6114e91a461638b150d220b1c00e83f91eb6104402c847508f62f940bb87809f2f3d644628bfb1f261e2c3064be58a8a12ac2c98cdf11120d5c3e282c717c93e564628bfb1f1e3e4a5f2c67b1eb21a1c03783a90c9601fc3b6879b05da1f3448d88c517f63e4c7c78a6d151e2b045f28aba9f1f3d6477f8f8e9f272ab45428aab14c63e462108be29f1f18345fc8a250322282a7c5c7831f153d6e7ad8f8d8b56146a7c5c78515653e2655f8ab115722b1c69d8b8b17f13e16556871515551a461638b15058e1a447bb888906ae1f141fc8f5b0b26128c2d58cdf1f093e1e0dd8f129f0b192c3458d4f1f063c4619e8f109f073d644bc8b9f1c12246c4628bfb1dfe181c5568a85155622945314f81867a0bb25cfc979156e2af45578a8b1ede1c543c58b9e83df2acc55d8a11148628ac15481ee9eff2a3c2cc8aa89efb3dec01d8f639ec62a127bdcaa10b322a1a7bcca8b0b322a927bbc5fb0f013dd62d58d0e9b5f2a845438a09156a27b473b8d4b1b5d3dce547850515513dc655b8f1315793dbe55b842114d13db60f081829eb3320455685e315551a461638b15003a3d642a284a709561a427b5c7cd1ed32e2c30346918d121a442fd81cb0c913d9e3848c269ecb1f843de4f638b322a7a7b0c561153d2f3e5468a8515162f3c5444f5f803a0a8a7aec78b0f1a29d2647ca2f147e28f451d8c8f146d2c4e5898a289eb7151400e8f59889a1042589ca13144e2894510831f1625356e6ad870b0e1219a44564f5786220c6418589b68a4301a429084d89eab0aec6ec423b8e8a1d0c3d687ab096a043411d80069ea703c408e836c9ea32c3417c4d3f9a7e22aa7a7c05b08a633527a6c2bb0d621b746468ecd9bf63b327a5c27f079d3d2655d8559152907c60c8832503e10eee164836e87730ee41dd8adc9e8f06e438c86349d0b178c7424f4587361bcc3df4c3b857630ea7a1c8891e8331f42a54f3f8aee361c3de86e116c6044c08e8f3d9112152c63e84f09e770dc43d74eb39d660f7279cc5ef0cf2190a68fc0e11a3d3cde2fd85f911d93cd616282c300e13cce35e8c788ce7205435d86729e63050c160836f07a609241154f2f80820c3a796c4ef12d200b2795c51d15053ca62e384ea9e4f0e241ec4f259c2219122ebc0b50bad3c8e13a876c906320c44014f2188b208a2654c2b9066e32a278fc017002600544784f1d85720cdc3174ebb8d7a3aea6ccc8410696153c6cc4f1b85720cdc7414f1980b63b6e20684ea9b2706a46f28628917316b476d45c39172170a317c1d1061508f62a3854501e2114c02d4085876618bc2f28084825b0e2443d890f12362d2c1ec8ae5189208f409681091b252d761c4887b121e0f64624814d16b93c5e1eb8b7505a9334e1cb8cd29e2b0cec3d14335866a0c7c4ee46f196c6187408e84f282172cb437887bf0f7a1624438408587121e3c18982a90f96246c48c891f10b221945af87fb05f20bec6248ae517860b5c0b4810b08de0212789c71518a22f6a6d7c2951b5d3c460cd82ec9e1f1f043de86f18de221c25b2c92b0f26176c5b24f0d93ca3c2e28e8a5c9e131e5c16e43479236246446b8817068e1a7a783c0470ba9088e11180148ec7173c3b185d081fb0db40a080fc9e0b011c2e74f0387320e5c02d4e31887e200268ac39719291f663ec8d149a6f190c69b8644848309047184f0184360d9a77fc78b0f1e28826e2cdc50bfa17fc4544dc58d5e1ad413e87230d4126f64de8dc4805726f40154de5937a37926fec9bd1bf934564de8d149b8326f46e04df9937a37e2006c9bd001921ae4de886a90e326f44384b63937a2d8a439c9bd10e535d64de8d748a5f26f4297446b937a11aa1e5c9bd0795361e4de8d8699e726f46794cd5937a335200ac9bd0029004e4de8012802f26f400b46ef937a1bba649c9bd19251bee4de86fa991b26f46464c7b937a31ea596c9bd165923f64de88fc960b26f45824b1f937a2c7a581c9bd160501264de8048881f26f4207405b937a))))) (q (q (q (ReplayFast.packedGroup 6 0x29dc632c42118c93cee81090111e76417c14784c520c7289c61a8a24a0c340847f3905f2032018474e505f948e291427f8a4891f740446b280b711f53cee4848b471c0207b469d8a7691f7400417983110f3223ec47c8b5f168e3cec5608d3b1575415e08f812105e5410e81d83a320aa15b42bb9057207a410c7d1505d866e40021dfcfc71b96294c52c8a5114ae27ec50a8a450e2a0cb43e58b49077d416e7ba8a26a0b32b045368a8f157622945625057874640ec82a856d0d02146a82ac0310745414e3c48787143141460c18066a09f12ac00b504d9bd24132675c21d002a17fc675504d828a050403282c50139412e04e8064a0932104527503b87463b742b6903b208f0524822c5b3079b01bc1e64f2385063c8a821c3c90fbe2dda820cffb1b96294c5278a590d862db281fc3a31dba40f62b6851aa0770e8c81b903980360fb42265037874611fc208503585860b140344f8b9f162ac43c58ac6889b11342a6503180da050463e854c9dbb0e8c604c47f082d2db67ac87ab121e24244628b470c0e3e143e5444d822a050407d43a3889a0e8c5b690310c2a3ecc604840b1f8a3b748138069117a33fc34086770e6a1ac41af87809dbb151c1b08b9a981340d40a48b6d074640c430a8fb3204e11347d68edd0956005c45e8c0919fd40d67d68544a06737ec179503196da3f7c81883a3089a192c7e290270b260ea46d48edd0a961c142558363002e1ad445e85d90bee39f43e9891b17f62e7478f503196da0e8c1418da91db940be51f8a0d16b6289a816cb5b17453f6618f87989dbb1acc1b1854a96db2db47e283a30c2a363e7d983cc99ff004c2904c098d0230225b6cb6d07463f147ef8d8f0036004c2558cfe9b1f11341d18fc51b52152c07d805700aa388c1144cff9b1e33fc2084b6d87460a0c6c78b6c99ff016476e4b6d850633fc76e43a387462db430a8fd91e8540ae47688bf003e22a44568fd520532ff469d466f852a1c1c35e866ea04f004c2518e26a04b2c248018544982b0afc60a4f6b9f36131c7b550239582290c55d8d57142140868108a7f0f2a28aa810c78f0f1a286280fc23314f9383e5288e0f13f5407604084aca0373c7c28088eea0271ccc73d4fb194ae3ec45074cb183da32c27f7ca510e1629527f3ca59142200045154fad88ea0fb41504d01946634045004c47954a2a845518a371faa28125b6cfe7074618541e483cd00de31f45b687c50a96044c2aa80fa96db3f9c1e6844d04ea09ec1d1861f16da102c206806709da02c405783a104b2016a5b6cfef0b263f9c1e6827f07920e8c30f83a90c96311c34086770d0a2db47d68a5914fe28ac3ca80609f5b3eb480987cd2032246c27f84f717f629945f18a66a0271f3448d891f114e1fec80c84c709fe404c5228a171a8e27f280cca491dda286a5b6c33916d9405e533901589fe2a22809ca8b1ede13ea7d6ca79148e296c53d8a6f14ee10846328fac9ed71af45444c479fde164c7f383cd04fe0a0c03783a30c2a0ea43258c471f8e3fb43248f6b0f9a246c3fa87990652143a623cfef188e0e8a6b2c7870f0629fa623c6151fce0f34141827f00de3fb432483c90b26187c1d4864b16da0c4419b9011188e296453f8a110f0e3592623c59320221e0c6234b6d85722db27f7cfe7079a01bc7f75011957e29ac5468ab9201f34ec210900d97fa2f8a805ca4920132914803c50d13bd3f9e0368c7d1f513e5e155837306953dae53e8a57157e2a3455c8a290556131c6f5c5e31a1634ea306c1a31f010e8e1d18fe7089a3d0c07c90030a8a164c1ab87c506c203c41b18fc507520fe43258f6b079e2d847a5827500ce0fac20383ef00b609646f586490c1a1a2c0d18f9e8c1b061432586871eb21f347db891b118a21947cb860d151e290c4fa877518e937ae2c9864b030a37aa7b5c59307520fe41e290050b56005c71c88bf11561774361878b1ed540163c083ef12c9400e63e83ed00d1400615c82f09fff372c7fdceff1ff53ff65318aad140e2a7c6b18aae9d973b2c5114ffb95661e4c5154ff980de16ca7fbc4ed1f4a3d0a7fac09101953fce5338fdb9fb62a8a7f8ca4f140e2a7c4f58fc19f82316a483c9ed06621b0c4834fef98fa15127f6c3eb08553fae5608fe98e2a2aea7f3c3a31e8605047d284ec9fcb298c7f1ca851fc314344f54fdf9b5215127eeca671fb714145444af58cfe2bd24a9c2c10f010e8e4a983a305460fbc2a58fd986c21e027eac1bb08813d8619483131481254e7b0814112a53d867ea83a30a9205241518f61002d3f5e53084ff15053f561d18fd380d6254c2a54fd18f221e1c5584fa581263e927e6c4c7135d3efe3038435118e3d6c4888e3c9f7b0cec3d04d5d95662b046ae8ac49f1325e43d649538546105c00d89529ebf11ec20b4e3394ea144c54f4b6d9c660c2a226c44d1f8a00547af8f891f7e2db27c4c5f50c3e3ef25b6cf5f089a3f1400a8f4306ae1f1463e85450b260b1c1e2827505060ea41fc8b6d1eee3e247cfcf590c963e7c3438fcd15662b045628a2b0f9a1aec3c98f689f9f23143034fcd92f23bfc3e6891b123223145af86070f5a3e9e1c48a209f3f07bc3e68fb7123623147c74f899eee00747c48f9f1e221a2a7cfc76d08f610427c4c79b13092db67af8f4306ae1f142268c7d0a8a164c7e28015078a) (ReplayFast.packedGroup 6 0x246c48c891d123e21945fd8b5f11ce1fec6808c471c1e41cc647832f075a1dd46344d919fee00c420682dd0d0a19dc34086150c963644804902321523bb41bc8a27144627dc4868a12a1af41fc7a18c7d00da3e92804c2dd1fee4022854c9fb14a2295450a8a530e163cca804c6150d021a148544d91a1523a5468384ed1b22151c2c990091576284452181bb12fa300a804d0191772246c43290091dda288c4fb8c89142542a63c082c3058a42a44754ff780620b7433b86810c2a435c6118ddd1fed308e84d8d071845435e16e86150d0219dc0188c5d0d0a228c63e806d1fed31a65838c68914731044ce88a2827f04fc06540318c3e18540188d1a9f9b2aec5628a1115822a3c53f8fcd1485434e86a8a7a80633eb4018861521a5435653484ff1515434e02b90d198c21e02867cda9082211fc84250cd955628244958a22a1970ae419c90010f0205dc49950c994d22a942828a8aa18f141454350c5942e430e50d850d13b5401e8038a48914722a4451801f11da22b440488eaa1830a546e44c618a9637746304ea59d4a210285fc841175630fa85ec70b187d32260dd8c88a1771ebc1bc8c49142942e61bc8389142942de82c90738f5e1eac64586bd10822952837cd4b187d3cd679a8780a047408c5fe906e865f294c5608aa3141637344f742d9a0e60cbc16c50b58f9a41467458715215930b67378a228f0730b48288a5281b31e0c06c50b394a62f6c52850b194aa018451350af94a601845124ed19da2289a856c3ad14a104fe0a3813e97c32f84526413f827e152284cd0990f9141465f88a5499ff33fc45e48fb987e23ec52645218a4222f2683c4571a0d088e11190509b2336447d24ccf999e001a855c11318c142a616182c511463bb445d50a788ae16ac2a250518d623844828873495fb2bf455050a5a00a29a2133ccb1203d084e1a7834b04ce084a7d7cd51126134065248a33075634026b2cfaf1aca2b1a851c295140d33d673d8cf5129d02363c4808d0f314286048803ea13f1e1453a509d947228f45208e07147d426e357827d0d69426684b870b147e26a452a509794a226a451d4d3f802638e473e80151a7d086610c8067038e060a0ccc1990305364603587351b2142560358734a12703d40325091947200ec51f4b139ec22c4a847ce6f143d41de7ef8f4320ee13b2846c4a518f9422e5588793145142261d98a2ca10f36a46ee5085a0fe13b2841c5ff04461ac210ec5ff043a1ad26c8c0eb01ea364402d50819caa26da83fc54520ee152a6c8cd9100c93a566428e94a0fb2a245518e8b170141ee1de8a30a0f33d0c6b9907782863e9283acbfd0fa541ce4f2850b13c141c652c83bd148541be52c8abb1582290c38a8ae8a09f0eb4527502b9b52104423f85449dbb0eb452c4e8b875a294a5b6c191145510b62bb842c87a341243d78c7319150efe7458a1e87470e8c23f83bf20560fb41f7904f20620f4430f840b12a62db476e83cea0cf29a481fca8b200b14344f84f9f9f3e1c2c3848ab49f3f2adc38a8abc9857416c61590629dbb153c1d4906106e20d5c6fd83970a9a40842c98e250cba1eba5b6c05b0ae6343a1e8c3bf2056413c81883ef07d60fb400e801b207e0e8c23f854f07520fe43258edd0ada13a42bb8efd07a202047dc8f9f002e419c3978d4f095a2db480282bb1dfd419e4a98af50f0212ac8334f9f9f72254c1d4864b050609fc324868b1f3e068c7fd8b6d1a9d3e7e1d4903320c23e7c1ab85930a990f461df903f20560fbc1d18edd12a63bf48279031079e1a1c13a878120760f4281bc5ab095940ae81f83bf074611fc82a902b206e185430f86771a3640d477e502b874611fc81f9055077e40dc30a902aa0db280428289fca057192c1d486770d0a254c3c082c9058e40aa833c3610a9940ee15d903aa0ab1a04208503fa0aa40fc205861f077e413c81883ef07da0e8c23f8ac90ae6016c3c0836106a6153483085ab002d418613d827504b107b653f81ed158d2cf61e282c11679413e1f783ed0d6a3ecc56c83630a9a0524827504d8c0e231c461891111c61d145628c731579412e51c83191441411e10f86b4a08b1a0c2085043951216645515031829240c26d0cda1150940ee16381aea0731dfc2ff904a9cff2a3c5158e7f148540ce15d9032a06b3ecc10f8f3b8d621ad4675c4570e6932ae0a283e68b8b28f435e8a3e889b1c1c63c43d186be0d4c12c43bf874611fc1d4903b0c2a187c1df8fb3089a415434086770d0a346c2b684e90aee3bf465583d10b8a1a446e58c650f1e419a632ca271446285c6328a1a99571a143408fb3209a31743c08ceb206a0b1445188eb1dda2132226c01d089a32ac0a4801698bf14f435784ab0e6923ee5f08a488b8b1e044ce82bf00c9113600d845908990efe81d861f074611fc81c814920860efc82385ab0ae6171c2b8801700b609ec13a825907422ddc1e443bfa076410c205903902920e8c30f8c5f077e15c482243bf8036153c1d4864b077e3cec47d83c8877f006c0a483a90c961a0c1e488fb077e16ac2e385c51e46005a47dc54f0572415c47d4c5fa076410c20583a30cea19e462f90610ae22b2262fcc5f079141ae2b9805aa0ab0e8c81e90549c17382c53f5039874640e48215069948e018450c506794da2a3c55d8c651589419652d8a7b14de)) (q (ReplayFast.packedGroup 6 0x152c87085f7061b1ad41b2878085b306641d188a3065a00bc09f86150cee1a1468389531846150c1b4836b059208940328fc283330e8c451832d0f8a01c60178681114636a471388ab0d0e22a433d88ad07f204fc7fd88bb0322137c4608b4700d2019c01f80412056164c6ee905500b2015c1d1868d0efe0c3c7e1402f805e0c3434483a311460b640cc8c250b2604fc32589010646411423a8e270a96237c45d835d00e21e2487a86b2984b337c2a181c693af1dfc2a18c62920306642c982d9114604fc1d1864b065a0c8c822805700b211d471387c511be22ec020803f1f8e01c43cc88f9168e1a343bf830f174623b2346cf4f0e0a1f22196c2c718490c8e017868d061b066416c802f027e228c1d1864b0c2a187c68383230d060cb434784751e061a3c2a181c71a0e164c33e836f043e089402d811d12020c3481349019f8e237c45d88ad003e01c43858c568cfb0b241ac852180ce3922196cdbb0a423f1c2c990dd0a860da41648ed711be007c03889008647187c30a819905b2228c09f83a30c960c8c6dd867d065a14861638227197e060a196c593065a150c1b4836b059208940328520865b3f1c7138ddd0d5e371446f88bb0e0a0cb2191c61503320b64451813f0746192c34784750a863eb40e38f030b26275c7e382c905820d6446f832321ea1ac24ebc68f0a860dbc10f87599afa016a347c54b06ba1ad233ec02f0d1d071e16381c6861b051c04e4199a0560b64451823d043e2c241d186150c3e0c340cc8367058e275a0ccc54508ae151c07b823d043e1ac47088b09162e08640cc8cfe861b228c16c823d043e1854358861f005e0c3412c87590d1d0c3616c88a3162e2e6a16cd02d1146339445191071942377418682c707460b641b382211f1a005216cc67d005e0fe4325837105b23d92883c67d205543fe55d8f8f155543ee7cf87c8a05b19f401786889ecb2afc5638adb156133963ec851a8cfb228c30a8e79061919d62a2854708ea03c402d4319876628f2186c02f114604fc1d1864b204a164c6508e2711be22ec45688bf0f1201c438a8c5680e300fc020831106320c34476402f91460e8c0178ce512ea01c41638227002a03dc1b74071805e19d42fb88a30cfa3d5c15180710f013d5e16487809c0f228c87f823c8cfb00bc33a88a312ea17dc672813f0c963fec1518da9082240ac7708e271bba1abc35a859311be22ec020803f0e0a0d947ab8c56865b0cb462b4675805e228c33a82c7173519d601788a312ea19d4672867d1b763d941cb8399047a016c2d6840d204e3c7c44fc89f11dd19f601788a30bee254c33c8675027e192c33e85931c0d3f0e2c99027109a26dc71c902d0d41381e7e38b9b0592237c00f83231203356c62b467d91462c244eb402fa1f6228c703902b1b523774325813f0cfa389c480841100b200bc1638f8d220124061fc88df117622ac45f88a90f1217740c8832d1f86231c48087989c0f43ec4518f4301f2440c7034cbd97e21c2465e5105894e12ac32451038bf639e2703c3f9204a164c70351018bf63eec0ea80149c0f237c455801f1c0e22fa87dc8a30c2a19d47a180f921f543fe1cb87c4a1fb086c0c150fb8f0243a61638fce9b5f2adc65c8daea1cf19dc15141f983f20a125b6cb6d14213f3e033806900ca404a71ac3b3147d32e61d98a3a90eb0e2466641fd957a38d450541c7844e0dba09fc8a307460aec874813f08fe13a477e8dfb197240ca09fc1fd114643a415d84ed016204fc7bb8874827f43a427680b103fa228c873902b12ca071c1fc88a321d2399c87381fd074613b481585931b52337c7e7868701620aec325813f16ce43e40c0836706e23edc7f98adb14222aec7c38a429f6f28e41d98fb6a1f30aec3c04fcf9eb2192c7dc8f9f0f923f3c71241fd914643a40e390e71cce0aec1fc8bbb016207f433d867f0f023ddc4548669115623ac00f878b0d2907f687481c7177602c405983a31146439c73383f91b5210448158ddd08f616ac0fe90e105d71f6c09e41fd8092399c15d864b19be0054110836706e20bac173813d0fb61e043458e251f7205f40fe8b9f050e3f943c58f9f195943d63828c56838f146c87484ed0162228c1d181c721ea275a0e3c4ed21ce02c487c8da90d1a01248158ddd0b56275c15d819b002a08840e3829b06ce0b9c0fe50f9a1ce1a22874d0e9054543de2b08a78a1eb0aec7bb4adb97f22b6c59d50f3950e28045448ea3146543c653b89ff14f23a8c51850ef81ee16b42a450ed9f3e41943e5878d12362fec82c444197f61102875c91b12322fec5af905917b6333455b4c8f94ce2ad45448a3d0842323a7ddcfbb002943a645190e78576439630a8780a02329041d99010a1c7337c03490dd8d5e426c39a50cf953e2a142cc8ff0934301bc4d04f83a1ba23ec83e8bb90e2a3dea451c8a3005a433a7becd4f173e3df47c14fcf9fca246c3c58fcea1c3019c03480651a7d437e01d8a4ea1bb408c48d891f118a2fec3fd8e0f065e2fe401850db83b20c1a86ccda920fd40268508c7e914700b4151403194720ef47db402d8c2a228c01885770f8a10343c0887109da047404a802c9fef1ef46c8c7d71a1d228e16e86850cee1a0430a80311b22228c2b68fa29147192c2b6854f0fbe2ddc3d08311114631a2647c3b3193531a66a78f9f11f6) (ReplayFast.packedGroup 6 0x1f440682c92005269633b841691bf1a0420b460d94f6289c3ca90b0852f2b143c58aae845b27fc53c8a750ce62862068c02f01a215c42bb8d0e81a300bc23f822d082e237c4d0802f08fe08b461e80d105ba192c2bc84e91dfa0a5c00e83ef134a19fc7468d8b15ea18348658ffb1b8a3f9a746c8df005e3bf414b82dd134a19fc11680d10b26153c56c8af90e0a087c683c8fb12322d7c6838d4f1c931e2c7f84d079d3234943d58ea51d19269646f802f1dfa08b406885930a9e26946838d4f1fe63e7c7558d2e852f00bc29f83a3052d341e017853d15b21acc10f88a291bf08b4017847f0ada105a116c22d1a1e00bc29f83a308163bf414bc8a300fa20341648964845b0b7434286770c2a0344017853d0b2611fc2a783a30c9615b42b985ab0b5a171c15090dd002e43ec48d891917f62d7c82c8297045a42dc5bb90ed0f1a41ec70742978d0a0a5a068c02f05ba1a0423f84170ada15dc77e84e920aa006c3438e230cf614fc2c983a307f2192c7248f0111be432c0688d069e03164c4a9880d05760a8a724c02f05ba1a0423f84170ada15dc77e84e90d0e415433d85930a9e2b6457c8705043e09241238e4921960bd41888edd91f6246c4328d011dae14145548a9f0f163a6276bca4513fa29946448a2e9d332aa47528a4c9c933fec7d04e07a07a00ba6aec6c7121d07e67e8909f14f901f6163821b06dd00be017801b07da0fbc0fc807d0a890c8e325868b1b8a2d9c57a41f98f8a152c6ee878106b6347203ec1f9064600bc1f683ef00e20b741d18e071c920fb403e8fd2981f3d646ae407d9c920fbc1f6801d00361a142c9864b0cee43ec48d8bfb00fa4162116d0592042416c03090a880fb164c87d891b17f61cbc2a58c0f00aa08b403e8285036a077c7b890b318ba3bb47ba4e499afa343c703c40b20ed37167fd8fb91b96406485790b1148a3d9c5264d8b89561cca6bec5ab0b5a005a0fcc1f9005e0fb46ee832307de01c416e8ff907da377400b84ab0a9603c4687860d87de0fac00e83f90c96102c203895300b62bd47be868b057637ec3064d7b946e158451842d9a1ee2a8a0fcc02f07da37742d5801707de01c41d182dd0a9603c4191859307f2192c0fc82d90d0a19fc7dc8fab1eb243ec48d8d5d918a2fec3038f9285b30fb46ee85ab002e152c078859307de0fe432582971f56164c4a9878105761d547dc891b123223145af8b8515660b645574b859aba2e1451242d9955a21d4510429787de007432586770812254c39781df00b61d547cf8217123624741428bfb11ce0a1c127905906ce0aec81787450d7a2ad45058a3d0376323a0fcc3ef07d60fe4325840b080e016c6b1867f052e1cbc0fc83711bf60b626b1c2170d161e041ad903b04b2192613b82730c9135765c28d7b141533fe5448ce5984a29e2191c02f07da0c8c16e8681003633fc6724d079f062d9c46f4cff85ba00bc1f683ef00e20c8c340907698c7372c52c48df98c63e5448d88de99cb105c02b8c0f0a950c8e16e83230faa1ef2191c02f07da0fbc16e895300e20fe433d86870d02164c32590f905473edc0f78f9512361f240cc83230545318e5608a6d15762a3c76e871520ea30625dbcbb7184b13fc5e5c50313c12ede52e851913c92d465318a750a3227aa59cca311796278a480c3ab149d237e85a87c891930ecc50948c79bf60d9a3aac7cd03322fc471a468f87662902346cba3147119d6531850b15090c8e765871507122aea151cadb1fd107e610b81f904b1088e5b68ab283332e8c51e40719bba341c84d8016805f00bc451807103320a8c2a28547204a19d458b8c7d06ba3ddc129806f2056185434282228547066403888a3027e3284713854b06b60c8c87282a28d13289c51f8e3506260f5a151c2a31b1635ca196ca630a0a2a7a191c8a3033201c4650854b06b603c409f90e519da104216ccffb1eb23e7c3e4891b123223145af8f891ab908ee7b88f9f1c1243ac647422392a63db20ccc071005e228c09f83a30f8a06648128675058e3c020cccca10a9603c46ee83f90c96088c0cc82c7197e0d9c10d82210302005425384ab0b5619247be805b081a343a0cccca11c4e164c1fc864b0a4622fc45d8021007a23ac00f87090f1e1af40cc90e1176e19fc87388c7118622f445484db1222238c6b1823a8333389c32586150cee1a140cc42239942164c1fc864b0d021a1c33d8ffb0546088c16383670302254c0f784ed013e0b645048a23155643fc51d819111920aa418a8b5085b33fec16c8a21142e289450d8ecb1d310b667fd8f9505b2246c65a8a0a85b33d647ca891b0f923e1438a819114ce28f454484211671088e33d86870d02389c3258601117e066645688a912a63e1c4764071805e228c0cc8071161215142a3823d1c0e2c5c07b835d04a611d482a845711460b642ff910104450b6623a905508ae019c19186b10c2a1a22038c199005e228c1d18c2500e20e641cb87bd00b61f5c23a8e2712c901c61d188a3184a01c40cc83a31146309416c832d1c4e1a3c344c5f721c10cb66d482d98746228c612802f0c2a19dc683867d173501c60cc802f11461a046d482a30a960d743598755001a01c20ccc02f11460e8c19681990f8a0b645848545047a019c034821f172a0c8e39a86771b510b660cc83a311460cb416c8da91c4e))) (q (q (ReplayFast.packedGroup 6 0x85c1b34c7b8aee2cb472787bd11fa31ec0898f3c97ef2fdc7ab4fd18aee13aa7e6c84710093f0e71388ee9f430e5c10f90470efe0db27ceca5d0b3229822d4c9c70b5108fe49e89bb14ce1c543e4823f2019301e25f8c069f1b0e440d182bb05d90e0636a83810f593e1e4d985cc934b17fc4d28f8700293c8600e85fd1e413e1e39290829f0717f422c89209eff21045224f7d936608f275fc1190ba5145e531851714e9337e2298cde8b230b242c88ebf00253b3615d8ecd00b53dd64068dc499e717fc1638cf29ee30b242c849c9921e04b41da89c89edb21640964f678e3a10943194d179dfa08f203bc2bb1bf6345a03ac07500ee0f72350c0130d41122624486329ecb21c43e24d1786d20d9c0788d16980f1b740178c069cd31b541c587ac924717f44914d5388de181a68bc21f00b5301e36e84530ade1212016c64b07f2301c0164bf9848e39a24e4c85f1a2d08fe3e4891911ae2d7c48d88c51d5638b45fc8b3b164a11b411f810d091e354c4e44f4f91862d7c72d4b9f8272043e087804696cf235c5af8c73173e2c921a3c919068e2d9a75dcc3f052a3aec48e4d939e9e01646c94f4f9dfa13aa79dc0b109e1355655e8aa31aaa1d0a76eca5515d228fa747c5ad0a8d3a3646d891c9cb321945fd8ed7173a1a22724c54d022a21ca1a2cb5f11ae0d146664e2f9382261c2d44b69857218a417885f30bea4022249c5e50c65122e245849311ca2fec5f1446796d2119c0e98f3a9c2f371477e8d789a5331044564c3d816630f2233c17916d10e0e1bf82ab0691054e0a98800868b0e041c1834508ce34a2707c61d0059381e3e687c91c6a1c2c65c4dc59dfa151a45ac50d116935965368421151d358e1cb8b049a0f0ea44064cad8376355c1548c8f961e25ba5b5cb4716d63dec69d904298c70b247174c4f88b20fdc35784a921b92eb65d687ca987b3bf42784c098a8e1514078844f00b52e7e2a7843b0a89164607c8b09101a0da42a68efd1366048423b859096cf2d7c66640d1922e03440d549b38ade41aa4d2c4570e461aba451c56d09d5187e2ba90328863203477e43a388aa005a191c0591d1d0c365028aa31aae28da117cc2106da09ec11541ed84a60e9a068c25306d5025e2f985f5007d01f673a8c550e9500be016807d0cfe00bc23f89a50af219dc6d480d10a9a07b404b84e90822006c07d806b00da388c00e8c3d0ada15dc33d854f074608bc56c87051a0e3de47bf8edd11f624645af87ab0d924122117c67b0cfe19dc3998af50646432c72c41ed805a01f4017847f134a19dc71187811b5203442a68411003a15b42bb8efd09d230f433f867b0a9e0e8c1fc864b061a254c6b188c720760d6c1b28fb915ea3fec12c8705050e07b43d58ac11566177482641ed921e244446288e7170a3ff20aec01701ee153203ec02f207a099a016c07d005a3024017402d805e00b42b8807d1a1d00b6017847f01a201f430f81ed005a0fb421888df0d0a007400d86150a9e192c2a68115012e03ec02d806d00d643740ee822f02ba09641d08b412046228c8398995a1da1e341d68a4691473e7c487890917f62d1c61f8e0e8d1328045438a89146606ec7ce42a194e612e452d41ed932a187c30a807d01a200bc23f83a303da1a1468d8fad00360fac4a9854d022a03dc02d90470cfa0a84287c5711a1d0a8608a805b0c960a8226cca89065313fc53c42a18e5e00740ef854f20420ca42568017042e0a14143824f06ce0a9c7e68c2b1366244c3fd8e9107121a241eb8f9f054232b2194d0210a9e12bc833828f1366244448488e7168e3e7c3e5874305430ecc35e8a3c83db265401781ed160a15c41cb87e11b0d07b603e80d1005e11fc1d181ed00b603c409082e306d20b1c164854d2006116422b822500ca136400a901a83db01f4017847f00aa26546b286150a9e192c7d682a1208e006c451901f03da143c4d98329189d26ce3d7838920c5265634084309147187c33ec0b7206518e64ff81bb146111066248a24886301f413342a39f3a18e42108a66847712f481b413f83460bc203ec0d1005e01f42b682a30aee15e42a783f90c9604fc451801b07da0fbc2a680fb00da43747ac8d4f173e380c697413f805e11fc03e856d054615dc77e84e907460fe432588c71efa3bf433e821f15f101f6703802f0ada0a8c2bb8efd01a211fc2a783a30c96185430f868508160204451813f00fa254c3978dc501f2150407b84131a9e352421884ad0f1e019c10b82c71f760d9c0da83711b5e08ec3d78f9f1ef2243c2208c8e88631cbc20984ad002a10c44d98f1e8547381c068802f08fe1a043438e231b5215b42bb8efd09d215e42a783a307f2192c2a689950546025c7c18b672082414463142a392a60a8c463d0330576091c46342a39f6e43cc0f78f950546243c2cc8c731545265670386811b5200bc23f86871c4641542b685771dfa13a42a7864b15b22be482389950e0a09241238c6316ee0bcc17a83111d1a385c7248edd8f163d8a746caa9151e166476e4e17854e318c7468e1711f6246c48c886517f6340476b8f0116be3a648244f01941232e46c44e998bb62e72746ce8d0f5d318e7fd8c6321763a365d588fa8cfb15dc77e807d0efe17fc40680f921c101f6823821f0a82115c03e880d0cfa0daa5e3cabb15822f1c5214dc58a9a) (ReplayFast.packedGroup 6 0x379410c821d19d6092209fcf3b057e02c409f8efc81f7248c07d82a4827304d416e8339057204e470786851b26097630b861316d104e616e81350062097437c802f1146192c6a781391a5d097615c8339133a23ec4c8902b21c23cec0588efd0346400209ac28f1f820b746c786850062192c29181351a1e3e9412e8a5d14ce178c6ab425da00e3e7c12e85b7068a0d1c544868917fa0f021a3ce0506510d1635e8a89065314344f7425d94aa2af453d85e30f1a206a09ac2b91f3e434c194893d12fe26ec52d8a4514ba299c3c684c70bc61af41a387cb0b4a0ea41a28135119a0972194cd0f21a63e7c26c89950b6e0ca45248945130e29bc5008a890bc60f0448d8919123a0d1c5fd88d711ce13342658be3036e304435f87eb083e224c22343c18f921f2c6ff848b078238ba194c32909fe291a194c3291c0b178c45288cd11a22d7c46b891d199a381434f44d98d7a13627e0ce250062363c7b98e0f189e419c38586b91f4a3f047588a449f83401c7dfc70b1d613e963c68e1f20c9313e2f88629189e06a40d0822908ae3e9462080669f4b1cd484f4f738be231726c7c28f1b1e2d427b6cfe114c52cd659a8a849b1f00c401d90d2908b21143d544678572119c5a08135028a363a40dca0d147e42f440d4dcd802641d25b6c0310d150ef65068a3f217a218c6444189a1be295209cc03b222e2af2018c2dd0d021a1c018818914a228245558abb0f162db409c8f7b1b9623ec51d9097077a0ac44f6891b064221946c44d19a2262a1a5b6c18910c3299453b84ff150d06260c48a6d10c204e47b94861831229fc16e86811f562acc2ed8a6d14b21a1c32588610fb62a3c2638b6d16ee44225b6ca2b16da0aac80a48619a32062601882dd0d0e1a040c48139219e1a1c34086911ffe23ec4308f6d13fa29847ce8fc113c121865418a01146627946e6886119113db67b689d90a1228127b6c4210bb6143488d4bbd8a1a276259ac50313d5062616e868116a20b743408fab0312417c2ed8687166a27f47f48a1710aa24aa59ac687166a0de42ed84ff1402286c19282ab17792cd64a089bf130627fc50c892b064a0eb47b64189a0be0b7434086871a1e1f6c5bb8fab0bb6192c0c48a5b14ba3b5c51784c720ee218a0c4c5db1f56447450089c1130e29bc519840105623e946448fbf083a218c36988c316be310c59a885f031144762ed84ff0af5446e7d289dca02b204c4608b34998f13fc663500d948e327627f8a44920f296c27e8a5c8b4f169c50048fb8672267415c90cb0f0231fc2fe90a080630b74343868100621f6c47d8a5114122aac5508ab515761e2c48348fb85ba1a047ac864b11f629645368feb187e246c5fd8b9d151d23ee018875d005e0b743ed86810c96343c275854f193a1e2c1e88909168e41f438a88fa993b298c64e842115093276556900d202900c664e803122332a84863d0c714c900c664e80311a9d3f6e5ce8be196ce2332018c64b05ba1a043438c9d0062148c11f8fdb0a46192c16e8c9d0d021a1c0188f59047e1e2c36187151d622f8211fcf9d047d2f865248b9d11a224745f051178e2a0ae45b388cd12322f6c69d81b5075204d2018ca4f00622ddc7ff5015955a413c69d4c9d993a15b42e684eb0ebe00ba64ec2dd0d02192c64e8a5115562ad453b8a65157610041bc8ada993b0b74340864b1f1e0a2c7d58c9d14ce291488b8a62993b3e3c7d58f59202a2a147c28f93209e131c21088cd193a226a80acf8f1f56405436184ff149244547584f8f9f5629fc5238a7914ea442c7c75117a21a3e3e3618eb08ec710047c741398ada2d4c3b1813909d9387e83d8a469aaf27f45338a5b148a28bc2638e1f1aad445638a8a88a22713fc53251119eb2233c5ce510f9796296a886c71514cd442e38a8a78a21329645368a112166290a44fcf1f002a004c00b889e8deb04ec2ea457b94b628c485989fe81531bd42bd87bc814702a405151078dee067c3145101894a117287fca3f1912283287ecab5147a322450550f795122c1c4f750f5834e4172875c31f14793c865428a8b192e2a1c3838a8a81f701b400d845501f615326a9c3ab160d11b62368d529b0312a425283f700d12be672486e51b02091c57c4e4988b238dc7248f20a13f17c484f86b09823178c60850e78af23bf44398d81048e1ac2490c4571241092658082490749223e0098015111e22aa85ecf9b20ee28fa85bcfdf215142d62418544a16710847d2cc89161e18da09cc1391f4942be23b854ca153151c7d284f0a13f360c3144ccb86f22d7c4368e3d06921ae466550778562226a285c50b14c541d600a8017115510c629f843085b30b645604fe994b6297450b84c71fd141ae53b8a6f1d32296a1f9c3f30825418e10f8f7e80e317f422c807098db03e46368c629eff1ac43bf836e987b015461e48b19efe29b2387ca83151e22c452443ff9082293212fc8d111ce1c3c730825f0e89028e05183fea0ab41fc278487f90fe34ea828caed0afa413656a87c0a09313b427590459bb23d0a820c21f18c540f62298f02912b22544194cdb81e2336c766503b80762a9281bc5ff030540b656290bd14b1408e4ef884113e9406e53d803b14fd4026545803b151d337e36e8cde9ffb0b1c87e4ff9858e0db275fc75f1d7e23f27f8c27b06d13fa615588129fa7)) (q (ReplayFast.packedGroup 6 0x38921decd1313e90eae6ab8bd2831300b41d58b910312343c1d585e5005a3e941de8a51148e29247ad8a55145a1c2c1d987cb123621945fd85e71a5227ec32c871f83760c6c61c8c048bcf0ecc52a870b0f9624645af885f11ae246c5fd897b137224e48398a530ace1af46668df50bc61a7c1c582b50566201c3ff884f0fc62014211863a877b00b40c48d0f075617947d285e70be234a41d683bd14762adc50482b11cea21e443b8ccb168e31321dec9810be20de438f83ad0ef20ac41de89f90e160a547068c3e8e3f0eb438f87050e16332c43190fe8e3f0de46c745e79be238142f38f9b1ed63efa2f3ce051f3e30fc758891b0d72171415888171a86176438f45e5805a1f6c114900b0af734bc024881f0bca1e3453b857b14dd17966978049103e26043fe88651a02179426385e714760ac4780481f834e0cf46fc820704060a6c0f145e79302179c3fe88651a86344c87e8ed70ef227e438a865f1cb11ff61d6837910f6243c48d83d71c7a1f2c14386b9103d179e4f789dd13c227642f190b28bcb29dc643857a875740846e8900d204200b41d58dd118d23a7478a8eec875731a48108d0f03123a544da83ab127226e4528897b1eb6285451683b3199d0eae1bc85f1005a179c2f28945151627044c38a3314361c2c1d583131d6204b435c88590c4a061460b45e792aa265c4e688f514ed17961bc85f11d2a16dc01685230ffa131c6758a27126225cc4d88a130e16243461f8eb1217e27dc48d86b90d9e1b442a78569102e189471b87ff0bca179c0ce8ea91175363e61f90bf1232153c4368da299d73a5429185b70ffa131c28183ad13ba24a44b589ab199f0c4c0968865102e02146cd47fd86f225044df8983143228c483d8a7b0e161ff4189812d1d6211bc42c86d1199d26d674a9021136a24e44dc8a5112f63d6c50a8a2d14a60ecc1898cea936b31a48108e05136a2a2c88a8d8f151126d681089b49c0b2ad455b8f9f1b1d37c653b8a7b14f2442c6c7c6bd1d6126d64da8d8f12aa265c4e688f4821f174c08785489bcb276c4f889ef1e66276247aca2311ea27b26e8ca6f149225144e08987143623d44f24bd38be21b6431186251f5a37c22bdcf990af526d65e98d93146224d44da8977145a284c4ee88f5875a23d26c9c313063a276a5e9ce9517a6291c50a8a2d1c82277a5e9c3791b1e364c49a89b512ee284c5e989dc9b270eac2638d931a26218c42b8df510fa28926c9c9db125225ac4d589ef19d733ac0964d8f928226fc4c18a19146241ec4f180c50ac534a62f88d28845317c436c86230c4a3eb40d481a10451355e2f886d90c4618947d681a5033a08a26a1c865102e178c87e4d29834e1c7c59586e51c9133ae2f1881691ef17cc311418983120a3a2b1c2b1062623da0c4cceb1a522a142638aab149e0de46348aaf139625447d5802d0a46087482787cb1d6242fc48d89190d9e1b442b4886d0fde201c413884f0ac628e40c487a28ac721941588ca5102e0d242b1823703820c025aec86516b934a66758d291a3134be19c879e9a5331a401d906691eb0de415588f49a270ac418e8d5283130cec19c818899d731a464ecaf914ed31a668787db005a1e72622c7db0f492f4e1d688f481132a9c044834a96db29d45928a7896d32aa454f903b15412be680d8a74932b205c09648f7825a21945e948f5864e029c457c8af0259224e158889b10c631d2088c093022202da40dca9f140a2a8c7518a368c27291c53a8a6f0bb615ea10cc65f140d00b601682190aee13b42a384eb022200bc57690d68c1b2a1450d8a010ce62a222deca210d7628922d8ca21194e27da2d3c33f0f41086616e802d0432343c3eb857117d61ef45b181130a8d136652d8795142d122e6c380a910e1086616e802d0432343c3eb857117d61ef475f825719220e7c37e8113023215242e9845701690f065278a2114ea2a7c4f583ad0b79086601682dd1a1e1f5c2b88beb0f7a21c423c90b480fb095462284d905d900c63ea8f45160a3c3a016c2dd005a294455d848b0b4e383c3428a0900620f0451140318b4e0b74016848b1c1e228c5508d43157600c455b8685141229443258219156a1af42d8807d147516c6342833904ba317210cc21915f217c469445a7805a122c88c856d1fbe228a2d2c2951e2d136604a80b6891700b443043c186fe0aac3c7832509d613bc2a7809f103242ea18ac3151ba103ee2d389fd1402122c505402d85ba00b470780fb0782228c7d143c19c4a00c407d82dd078200b2245c5e3068d0f06342902120d2406474d8c9d0d0a3bb21a3cd13173900b66c780fb1ff600c41a38ac5156629b454785db084223d4466850511862aa401688a2868f00c46c783471a5e00ec86443478ada228c84390b6868b402401d901b14d23dbc74b41899ff618347f38189007609267768a20847f1c2c562421d8e162aba09fc06d212904e647b8a20826b120c38140fb85ba04d407d8e0f114630f434281390062192c09f821d062239c4634421d85ba04d407d80311c1e228c3ef87a0843317d42d8413f9c1e21cc62740fb96da04d4018864b01f61be401788a31eb2148c6978ff31a9e3e7c11f8fdb201103ee16e833d006203ec6d4902b005e1514203870309d2311207dc2dd067a00c461e80fb027e43842ff82bd03363c4427585751dfa) (q (ReplayFast.packedGroup 6 0x114c6fd41358e0604d458e42638bea17cc131801f117e23ac454885f1159269602b80550dfd217e38386bd10bd265602a81a91605044615d8dfb1bfa0bbc0d48111045d102623a840908fe3f0a4bdc4210c6d24ee14a8cbc90bf19646d188cb17e520a62f886e308a6426c86e8c2318be112c2a680f921c5207e314802f0c491f4e406822a892712e424946cd85820c1a249c28d0e91108e21184928c7306d46f0463186763372268c2a9062613440d3457b93fe0c945188639055225ba2b4cd870acf02a478144cd8ff60f72265c2c117dd131615483b30626031a233c7bd1ac61efa1e9c45902b90ef622c86b686030c8c09a425b85920f4c4068e81013908a63e687c907521c1467941a785520ecc1898994831329bc53b8a751462442c52d83b30ca24442056d009150901768488a428063417c0c485ab0b263b0c01880ad00ba29dc55d83ad0f1a3a9475387cd0a9e1ae448f87fb04522adc70285f100e243742298d1b034e28242338e75147508a6056805d15761f6c34082290d2615ea056c7d7091501760c485ab0b26132c2f1822918b624645af805d19661b3427f8f731511017626585e3045206242c98c5b123221b45af891b10ca1de43b885ab0b5a0eb44bd805d138225145478f1f108238f41bc885f154e096c2b384c5069101762c98c5b123621942f185ab09fe299c056805d077a290a02ec3ad0b26316c48c891b114e219402e40ad8d0a3b5a02ec77110da2d7c3bc8aa70eee17642c98523108238f41bc885f1996153c2b386b906920d2c39a807121ba189406d825b08a606a40d0823700b6019c4278847015a020c15f809d105202f407484fb00ba18c43ff8301126908a63ed8681045215ec56044cb831216ac2c984cb18b6246c48c8bfb16be133436684ff151e2a2c3c683791c7a333435c856915111b365348a6d0f1a0de471e8ccd0d72299c2b4cc4f0be23eb486e44cd94de29ec2668a5a89971f6c3408d2f045215ec024881f0995026e19e86850092080a018cec3006215a404d8aba8ad329dc555879103122a1c26385ad0b5639f44e68955132e164c7528ea70a9e159c2b486b90d921b0c36a87ff156e2ad43ed89a500e2019c5bb808312761f4a018cec30062026e3eb85710f8221c458c8db1031216b404d4031831216ac2d685931f5600c45478a851e3e3a9c62d90090d721b0c48d87db1512219439286cd16ee28046448a32806330940c4859314de29d41d68af9006229ec629842114b52be60c485ad0b5638342c98fab14fe3e3c57c8ea70fb61c9435c86cd16ee184a3f6c2b11a19080e0d385e7040e080c13981e28fa7294451d8d21212d175e19e8cdc89cf3dcc47d44d39d122792265d109151d0eae0da8e5e84cf193465388cb180902261338d0f0996022482f439f8bb62cd2044c5ab059a02242b887d717d61ef412b8c91073e04641d587d70bad0eae5bd8e4f1eb102263bc87710b5616b42db85930a4602241d58955139a39f455d825b215a3a9475387cd0ace15a448c8b5f10da2a9c1c184c5900e213c11b43ab8a46164c2db80890ef21dc42ec82cd0bb6178c1d58061166a1a141458c5b12322d7c48d885906fe131471e86b90c4a061427382da87572cd434083ab202d1346042896e89972184265905e899b1c2c26844cb84ce343c2d5859309961f5c2b887bd0f82095c1668c91073e046426685d689a3195c5ce44cd8fae15c43e082cd0f7a095c1cf80ff06e21ae41558b7b0db6320c26684d114ba2a1488a83ad080219443e98c0f12351346263889b123213fc88687ce899b320c1558a6f1282260c53a910b11fe0eb44ff87d31c2a246c518885910ca205c1898b0709a2134c3f644cb84ce343c2c982cd20420aac2db8523011234744e08945130e2a3c75283ad06e6159c2b48c5b1236246442c881716be21b426684cb09c22a9c1a482db1006058c3f54d1d898e0aac44d891918b51b3614d86cc81130b3481082ab137e250453f83731d4a0eb47538c5b08de24645af886d0111026e2a5809b1a39383600980171c1938be0098017002a22f2707c32713b9383600a88ee8fdb0c4c60b82d703161fb26fcc24f0ed92dee3ea8b7a8d9b1a1c3b442678312099a0c9c6cd03262cca6f8c7091d75339e35d8ce688d71f5c23545e58552179212ec61504b935b61648d6c9aaf15dc6ab4d29829234a26e8c6e91f4136b63288e989b4719647ea40c98bfa40e2063c2fb0192031c7a8498b8052262a2b1c3b30ac5336e66d805a8b2303e42c84085807202126c7c0551ef9241601489048bcb1e542f2425d8bde097212fc64d04bd16a64c785a8995b0c946564d6d8efe43a2117c2bb045d355e83c8fd09a873f1c7f34d3f802e34fa694c06b1e6133ae02c8ef88ff30aec3fc4001859a000243ec79510f9223e00b888e999f17c487343818f160e02643c78b1cd1231e02c88c698d313a486b47bb858e3eea378c7bb0de131362f18f468fd30abc3f44c39a04e2c225ebc5f5220d08d62f7823497a70d6c85549a787da269a4dec257137928b63708dac837b06f431a4189805a06244e98d0e93f7298450b8def13c1274e3eb879c93730eb461f8d6d1f2d26d61fa860092f729bc4f18d13146124e623c86fc91eb23d432f8657141923d6534865913f91ff62698bd68bcf06846fc45e5814e0c5c4e941898312) (ReplayFast.packedGroup 6 0x846598f9f21f6246c5fd8473040623d4612868888e743ec48c8b5f1c4a32cc3c6803d08121ea48698ccd202d102687d891b12322fec5af8e8e804300841d3c2bb1735003e68780110b56148400782c10f0217cc0d58e2708ba11cc02b813c83570b043c085f31c1a06aa007c631001e0ce45e087a30c2e254a007cd0f0022140c29085930c6223d487d891b17f6416448c8b5f1f3e16b42d5905b1bca2b9435c83a70f36343c0088631058216ac70687810be6003c22e8e2703573a2404b400f80b206ac3158fad0812389c00743a7858238343c08c7f0be635641f3854b078a32b422e880d074d14862f889528a071f5c2b387c080432e6c6f38c23059211640104345946628bc28689dc822303ec28180ad815a2a1a07dc9ed13e200ec4f540859a1e153c2b78573136600f40d4867c807b00cc8108d211d2e32e471a8319185630d2019ca8f15762b145368ac112f2290a010d021117623bc47588ed117a007c0108033115a23c401e86570e16108426383b3034e021464d40119a1e11f407d8fab193a0a2c008805d02223ee47388f890f560dc42a783b31d260aec58485470a8a03c471d878102ee26d2088c05d1f5632741458de702220b2407c8f7116121e041d4854f18da1c0c1b885cb013e027405e87af121e23144328bc90271044687085fd08b238dc2b784171296248c6c082a480230444687847d01f63e7c7dc8fab193a0a2c0088953068a0ea41e28e930f960ce448c8b5f1f121eac1b8854f130a15141d18600868b254c08880fb17ee343c23e82c1193a0a2c1a290e1030205f422ac36f1ab20c3a1a2cf9f1f723eac1fa854d0a8a153c86987ab121e24445fd88e708aa23d45f98f93068a282222ac33b1ab20c22088cd0f08fa03ec16089911bce438407c8f710a9a115c66d40fb9a1e11542b78521002223f408883cf00de2fa41d489b30a9e11f47068e830be61e0415382bb06c203ec2a686851f5a20a2088c8fd0752343c22a856f0a9e11f42908e0d0222348474bcf9f0f95348648d891917f62d7c82c8c4920b5044619c811091fb343c22a89b30a9e148423e8f711c1a025c69085f30f020a9c15d80fb0d0a069431286b920423e7c7498cb91c6a0c642f188fd0f5630ae4878e7117f628cc4528a2e91fb2a3c53f8a6d098e195c1a340fb91ea40847cf88fd18563a5c65c8e3506323ccc07d4e9791fa3e7c74987cb0b8a40bc73886bd08813a4e7cf87cb123624645fd8b5f20b23a3e572905a88ab2c242908e0d08aa254c04b85f31d130ea4741c8bf117a007c45688f10842195c5f144558a4238342a380f10a8a2c240088d0f1a42115422780b51e09348645f88bd003e22b447888ed12f3108432b8d20812f383416089530be6025c79745219a1e11f42f885210ae626cc4399047043e40d470684570a8211647bf8f7100ce1cd2290cd0f1c6e2c242f890a70a8e08f47068b9b06ca1b9429048298c4e095431140119a1e11f42e680f700223eac64e805d051620a44bc8e710f56153c2a34e7192122d1c734cf9f175d396607b8e8e90530044036806b1a1e11f40ad88290ade15cc4d98de7043e438463185911bf602ea2e5cfab0f5e243c46283d30271017602e8a3a87a70aa41898c9084c7056c07b8f71038e01920adc06b00da0f4a008cd0f08fa173407b806d02b639647cf8011075243b43e5891b12322fec5af90591d1e153c2b78573136631243d78be9016e416c1b882bb03520bca008c47d0b9a03dc7b88263019a052c2a387810b960aec0084e5981ee01b4342879d1052172c2b789b317d20694066814b0a9a40c422e85f30c4d20a607b854682b701b4035873501ee20a472c815b027621cc831805a9cb301b4035873501ee17c441480b50b9e15cc4d98873043e40d47bf45cd81ee0b041e3880d13663a3a1d3c057074d11f63eb857117d6119c781847d0b99393e5118a2b1d6a2882724cbfb180920068858a76853725644cd89cf1001073614d81cd0409390e2b08ce09c1b17d473c4cad9fe20db25f2cbe514c50c365508a050cbe0c325f2ca65221a27f472a8a2e91fb2aec5088a6d0cbe32b22bec7d508ce37042be88fc83df29fc5598a6d080207ba16ccfab0f5e1eb416c86c317c9379e1638de699c31eac62484410d86288265accb519721f32483c38916611446483851119c132d665a81989c0b1f2c69d84411fd537f65218c491425080e342833d040523d647a8ab7141219c45324cad958228ac55d8a11195a290a6f0c54d1d26151a6b1cac114562b143398a109a430ecc5f148cf9f3e2aac5578a3914c60ecc32b88ce9a3b0b041e28e8297c740a45f148cf95562ab44678be29a370c4c18d89f68b7b16f45134bc986262f22686ca39147a1aec51f4cdf8552276a3e8c7d119721f4465a8318927728f451f893b13f1336e1e283c71a7d332e60f8e06994f095c1d3413584ae04d262fd05108cd308e2f88c2318be152a600cc010f95324640c87ae99072fe41b34c5f81e221ca629cf4f1231313e3618eb6981f0ad43f54b3594ea29ec53c8ce713fd2c765558aaf140e19647db47d19f3e1f4257cc2bb0bfe089c4548f4d0e46005407b836d19be37ea381c0f918da1c0c2a648a98e4a08947a6485f97f206b41298c62807f0aec1ca885f2082334c020806700ca00fc721485f960a399c3738cda8e07)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39a45fe8da283bf2acc5628a1119ce2b020e9cabb148628ac508823f1a360aa40dd8c00835732b463182c700cd069e32c8c7883130aa4685410f876606aa044cae51d7901de4d28ca6808f26cc22e804680430b245c7400f9a1e003c010407597620224531404786ba152a01eca8514c62aac51c897b140d003e0078d0f008e01d415d803d04fa0a0c1b38dfb072612fc2b782ea807b343c00787db007a088403a8b77008e1f6403b827504f6043c32581a71f6e2f940c484ff21e5069e4548af9180e17f46fd8c6300cd043e66487691bf63b346318055073d01de03782a51a1e069c1b8810f0c9601dc1478fb717ca062420090f315b63392087cd0f034e37ec25f810e834f0aec610836701e203e45fc8e3a821f01bc1528d0f0fb61dbc3b382710532043c38089b30279022610c8aaa80eb011c110800f1a1e1f6401e8fab00ea1c14392827d05060a047ac808903de2f940c485c71762069c51c4075808e08840078d0f0fb601d41e285a682231f345d587ac80eb01d42c9804700de0a94110800f1a1e1f6401e87db0f3a192c03b8111007a164c1608bf712b60c3c0da8cff1e262182088c1ef17ca062465a8409123501de1128c07021e237c7bf80f900ed043e36e8c8d082e03c41dd807681130b0422a4075808e08840078d0f0fb200f47d587db08e6192c04483a9078a09ec0f7810f1ebe1d7c120811117ca06247db8409060a21ec48d86d50d861b4c68d807516de25644cd89c91449044603782a500d6343c84189230d62019c2ec877f01f22c24631854f06e21e84188811114ee28645ae857a822308ec281809f013a02f463783f2821f0f141d48f230d7214f45f281890812043a044c4730c96011c03782a50442003c68787d9007a3eac7b881110eca12fc7af807703a607bc5f281890812243c044854f19c102260378089050a077c00e845d0a89074e0078d0f0fb200f47b8804700d608847d582c1051e032c1878953036a09e40e9860107ea0d9c2a283710a9e0a8c3d7890f17f610247c98a77221641aa204c8c517f61d8c7c942a394ca29748868a6714c62f8415141118fb604444d9821705321db414289bd197e0d9c16081de860b3d640d38bb108023e54087c91b121e2b9476587ca80ef33cc4918066808f088401e800f1a1e1f643ed848d08e6011c15d8b7700ee1d5c08783cf1ee204442b785731bf6320c33e410f8e9a00bc3ab806d060a0a9439b813b15f2301c49185cf1bf6019482089b280ef343c00787db007a08840238b77091a11cc325810f097e12f420483cf0026005c00a8f1f1c5e39f44db80770766403c45f44099bf60aec07b8e5906da15cc4d98bf9043e2fa471d410f85761f643ed810f079e3dc420481110eda15bc2b989b3073f095433e410f8fb61bd407b82bb08123084406836f0eda0e4c4d98b1f21dd011e687800f091a11cc3ed839f008e1d5c08786f5079d043e687800f091a11cc02387570fb6173444f84a5021e15cc7834047873e343c007803d044212343ed8047079e04ec2ea8221007a003c68787d9091a11cc02381ef073e0f3c0a280f70752192c3af8e590a9e26cc2a08be503123edc2008f951a32243c48d8e048a8307bc7d5821f0d6217643bf80c906da027c1b882410a060f4c50c450384760f4c1f9c4ff1435069e54289511326272c0d38a20847729744bf89bb127a285c0d3c4c7034d011e68787db0582173444f84bd04761db403f824f00aa0914023423b897a1f642e682c10a7a1c042b38ca7008f011c1b685cf0a8208ec1f98952873f343c00787d9007a088424684730c963dc42818705060a17140f7839f0e462f940c485c79f6e1d8c4608b3709fe1a222e2c2c112a6032c187817d03b9159e6688b1f003a0054209823a8a7b363c64645038442003c687848d0a061f6c2d345039a1e1f647b887db05821734204889f019612f418781110eda07744de8cbe891b16ac2d6889e88e700c4007440980fe09141278366873f1a846e690811cf90c1603682630e6d09065198c25146108866878161001d06ae5478a7f145617944fa41618fb6270a09cc01d1abd04462e98b9f0a8d02265848221042e302403340858d022cfa01ec00f0d0200c659f8d0e801f343c0078021811200c2008cf1f116a38ba007cd0f002216b42d58593001e153c29f85711366008469f8fab193a0a2c01e8ccb02720dc415d8cac807b0b0466d880c8043343c0078571136600442e385730ade14f429f85ad0b56164c301803d0222008404282bb1bf632b400941118be2087c43986b4807b0b045bb87a11736203405d8305013a06aa007c0110b26044401e800f1fca058448d87d082c332cc462901721a61f945e58a5c8223003c6878033193a0444145413980ba32747d58e07015a246c48c84c7118a2d7c09c82a9102e0e7c5558ae7156d00f60078d0f002216b42d58593058200f40b08d3f193a336c7dc80ad051643ec204891b12320ce478d88c517f62d7c47a8ce51cb63e4a0b0cd0f0fae1f043de8399091a3c0a084c2c10676132c5be8308807b0b040078d0f002216ac4c8803319b6254c4eb85ff1c4e4382019c7d718bd008681080331c0e00f4204891b123e17142378ed10f52216443287fb05520ecc5ad8d9b0626305c0b083d900ea35441208197021220c2007cd0f0a0600442c98049001e) (ReplayFast.packedGroup 6 0x257a139c00f017600cc0ae806b01ee0524694857d0cf643e42d690210112164c32086450a7a1c140da81db0a9610ec65085d30f92246c48c886516be235c2e2827316da0b647218fa7143e2c8c55142739cda28aa0aec67b0112103c0ae80410026088c010415d8cf6022400b85b30e5209cc3ed82d10edd022625384ab0c8100ce0079103011202ec0ae8033026b16b46874033817604d401985b2826b003c05d8f570f023f3c2d987d70ae22fac7818bd3089e152a044c00f2206003c87c815d01760224325867f0cee0a3c13a813504ee03dc0d7806508b2377418086af005e18fc49142778026005c13b428f801e022433b867f0c9643e40ae80bb04ea0a3c09ac9750e5a089435b854308b204d40d5428f8b5a35f40098277909a39ec71c86a1003e1c144478c7884eb02ec00780890cee19fc87c859312a64084102828f1f123e9c13a8a27144a284c4fb83b319cd09d6102828f1f722b9212dc28f0f59022604482178fbe1e720d7c1470292096a04bc7d306dd022600790f902ba02ec2d68305081e085c12c8223035e008404b804307d6188c35c808884b31cb411286b70042116402142178b5a35f40098040835f003c0ae80bb0b5a103c18290f92042404c111802100860fac1f88273042e06bc4a986f91f7202ec2c9828f040a1eac7c4854f06e2152c12c80f100b60b442424217801e02ec2d6815d202609d410b427384ee09cc32142d18b921e72147c909168e1d52111c27904fa190a10bc0bb1f7243e4044c593051e1d5448c8b5f01122b9450c415d8176003c0379105094e12ac320867f0f02254c73540bb801e343c5f3800f017617dc2f78d0f08fa3ee42fd85f902ba171c334806700ca007c47588ab0e66356c67c8b670c9619fc4718bf30d410576687847d001e02ec2fb85ef1f723eac2fd85f900da01bc03480f91ee22c242a683a9079e153c25284a10b9a192c33f863d1dca057410b81870f56088a10bc2d11b6902ee687800f0176085c33d87db0e4e12f43b7876704a23e1a11eca2103bf2a1451c888513d505760ef8fab077636d47dc823d15ca243c462815c87770eec6b18ab287771f2c48d8919118a2d7c7c48fa7047a38b4512439f8c1a2a2a11ecfb91f95085e11e821686b714645344287873e29ea10bc00f0176343c10b847d050e19dc37c802f0a060fca168cd9f166a3ee481081df0f56243c48488c5168e2e140ae8401032227f2143cd0f08fa003c05d90f900de0a8c15285450a9a15bc4d980f900d210a41fb828712a6076a143c6410e0a153c0da902103a21e04153828f0092105c0d286250d7209443d58207121e0c444328287184a11cc5194287967229ba131c8c50c1e0b4440b421788ae1cac49089b30a8902ee00780bb006319ec018410f843e1b7c35840bb821e007405d840882bb2cd43e58d9f1c5a1152087cd0f08fa003c05d85c71f9e043c33f867721f206bc37c8fb91f56192c0ae87810582081410b80f706ca404c131854f13661eac12c8913050e1fec1ad8e35144e283451f831b16950d6e3d58909168e2444473890f118a1d146cf8b850baa2cd4200861684c730242a2825907e2192210bc5c71f9e19fc33b90f9035e11f437c854d0a8e0fc44d983bb042e41841b5415d9a1e11f400790f9017619dc7dc8fab0cfe192c1b8878105820d6c58b854d0a9e10ec10287af121e244448488c511ce236c5a3826302ba367a131c2631c6a1d148518b25063108162c88a4282bb2e142ea86d31669043e05d8d0f08fa003c14085c7008615041f583f1136605742a6806b081e1bd44148d0f08fa1be47dc800f0c8609dc38289b3042e153c87c90210daa0d9c12c82a7058206140d78049040a0c44087828f1f4e1eac48788c50712289c50c8ea11449043e810810f0f5e20dc487885905aa2322087c10f14851b5603586d48deb085c03590f904e6073c6af86f9035e096436acbd30f011b4e200867d94d2185e3848a668bab1f1c3aa45918766077a05dce790175098e13185911441098e13185918f9624648178b5f0d921eb2131ca390baa281a11ec2c71eee003a05dc00f04c619dc687847d047a3df405d86170b221cb444f46179612410400989bd12e916464a78459129502ee7be805521f211f405d42639a1e11f4007823d1efa43e402a8263017701ac0ad806501761642131c40f1ee2098c02086e508b2005c396894a8b8f03e42e38b088bcb015c67645d596b61f2a2e9c67b176a188c0fb874f0f3d173632383030f45172e2ee87090ae5171e8578be88b8b290c6bd8dfc881f0c145be840f0c85169e65685908af70a0c39945738d3a3a343e5456786de05e473940418082010c32245418a8a151c07b830507e2010a29ec57d0646003c33d86450c821ca4708822b01ee43e4677836a8a0710a4570448d88560a02239cd9306b911566ce8a66874701bc03683a30a890f9e51082a91471098e7b8826312ea005c00a804307cd0a06322864105021cca204c00f07e735b43c043e79e4a33d21ddc73315e90e7e3848a7886bb0ecc60043058c8a384432042eb803a38dc81242a5894a128432042a38c8612a432242999b26383a084c27502110a168868a6482130f9c08442758676347211ec0590ade08f2138c0fb13e908ee01d8e55141908862f1869e843319645f941ef95762b145088a431582)) (q (ReplayFast.packedGroup 6 0xd206cc593032a2b1c5218755063e246c3fa80d90f3219b45364195811a17bc093901f0bde049c6584169a0a62b3c1358798824f3cfc2bb87e11e52355c2068f430b8a03c4129408d824e023401a8ac2811b164c2e685d30b26049c04681c30b6e07e40b4819514fa2afc5208a57151a177426387ec832b38042c985dd0d761e0c3848831197a246c48c891d18ae231446b88e71ec2182434e869f0e8607ac11c846302c610dc243842f032a083e41a88a08387145c5584169824e07e42c981c3024e07e42c9816912c2268c53e8abf14821a3c54685dd0d762fc44188ce7098e32f448d89191886226c1fd8293118a1ff20b4c12703f238042c985dd0d762fc4384891b18ae23141888acf0c120aec1ca841a811b05a42e981f90b2602340e1cab11b3e213451c408d8b26023416681c303f217741078a7d1482295c41884dd0fd9083e35d85dd0b26148c3c18709106232f448d8919123a315c46288d711ce182434e869f0e8608e40f5876908c60f8c1078487032a2254223408d838607e429f81f908ce28a452b883106e60232233cacf15a609ae47c8b470f05070e53c8aa30a262afa0b4c7e10c5a164c233850b0f820dc41ca85d502d21c0455f416982d238cc5584169931207e433085dd09c625844d18a7d148228a45898bf10552246c48c891f1806310c42c8d970ff605a413581c28bab1f843e0837103f22064046c5d514f2266c4e78abf147a43ac5568a25179a0aa404645d583f2138c29fcab11b3e412c62b44e38bba14fc53e8a4114522fc41548f611236246444d885909c60b5a29fcacf15a623e45a38bf08a1714fc58289bd0496257c1b589a1079d049e2c981271aae173456241278b26049c5618a3f155e2e8c3c2891b0fea17547ec41278c1e164c2e6856d024e164c79483f9213a174c40c8755123623144328bcf10c2142c55848618eea1e1463a89f29033427440c886117e220c448d8ab10fea3f62430cabf109b3f645a48ede9063177435d8f6917e1206684e8709157e3f6447c8b471745183e3f088190c1e2b1240cc593103217365638ac114863e2c5f885cd16923f6240cc7e10c1f15dc093c60f1fa1040609381011aed1ff648282b31d89028e1bc8a14811b028c04647d38cfe2fb23e3d0571c751dbe07b8de08ec729945e88a0882f305e40ed4107820e3aca360c2930d821d12148c6c105221d12333c76314a517563338a688ba717542e98a6a8ed729dc5188a750c9e3f623b4ca470a2629323b3c3791b311d962f78ece8bab19842ea4763948a1f9452744938d7e124a3afc5ef11391d5e14a8a108e6f195c535470395462a7c50f881514090a861508a7a8c2f1f0430b87bc894312842a641df83be2882308cab30c222aea250c4a107e23782380c66115591bd67b288711ded1b5656085dd1565077e51c890103bd019e2fc85fb00cd1b4e2f888288d4335e42a34649950636b454f46478ffa226a31ec63d156918fe14e81a3040d18f65448a671b5a2ab20cfc5f5033e1892129cb6300b61f1412986248c3b0a7410382550ed5185e6518df68c1f21ac3e0460d81ea37822eac66d14c5174e3318ab080cb172456b80648b9b2b143308ab28b9317e42fd80648b8f2b145f98a108b8b187401745678ace191a281d08f1499005e2fc8503002d16462f7840b1c1a1e0416480408afb05541ec457b8cc62f722b7c3f11319159e2fc842a8ac317e43c0454385863dda2a0d06d140914f619289d889830b0c58a43d387120f4a201c38908060aa41898818894f1af47ee449d8a0a299a242c50913c111f6545850514d10866465821888e7153c639445593ba105e28e8a2e881327842848a5c87e727b4543850d14c90eee6e28efd1bc50c8e19f87a2860314144f042d98f162a12168c33d1f190a3e8668a5084fb3884017400d801a3f4213cc78f192109de21081bb064203144e2863684e710ac182425b854a0fc418242058cfe3c5203fc72d0d6d00ce85183d68027003c05d80330bf217ec2fb801301ee05240d7401384b60814009857d001e19ec01985f70bf617e43bf80bb0b6626844b284a7093a12ac07c8c390c8e025c19181d100fe2cf44de876a840b096c009857d001e00cc2fb85fb0efe02ec2c9827301f20812139c5ef1f5617ec2fc86691e6e23a447788ab11d61584627425b801e2f9c009c0131a1d08164d08020808f21945e44021879e025a009c00f006609cc31e867f0c9617bc2fb85f90efe02ec2c985ab040a09dc07c8013195a03e40098ee504f20f142f28021101a011a102c0bb0b56003c139867f0c9600cc3bf859304ee03e40098cad0176003c01985ef0bee164c1b882791f563ee412d820484f31f5c2b88f031632389a13bc5ef0bf617e43348eeb003e22ac13ac2950d7632f2139c0bb04ea2b8c00780330bee17ec2fc877f017609cc03784ab00d203e404b85cd079d09d600780330bee17ec2fc80bb0b5610ac139c27316fa15ec323427384e633e4323806704f20082139cd8b04fa008403341af80d60194164809682bb307c3e44135a02e0a1a019c0bb001e00cc33d8089026a007416384c1002a03dc0a48566826b003c05d80330cf602240ae872104c204d40d742598766290a0d7c40f04b233e20aec00f006619ec87c857d0176057403585ad01ee06bc020827307e237741918cef0456) (ReplayFast.packedGroup 6 0x16363eb848106e20304642887d10aa14645228af30a3228bc25ecd1314b912063e085871ae90e56501892b15250bb627f8a3281fb1acc580876d07ea12f422d40b7872a0aec05b801900360bb407e80b115ee016420bc41109dd0f5603783ce85db03f405b8395016230540d4822f992a13b201fc0b70036006400985bb1612389c79d803f194102de05b80fd9b2208ba05bc0b71cce03f45b180b31876091e31084f281fb03f405b822f1cce1f5412386fd090213aa123cd6915d9086e743863482e713ac27684810e6103f605b8e670576016402a824b0dee03f47e88e230f0102de11787d50fae0aec1ca854f0f6a16ec6b580b7192a0b4410f824704360bb420b87b306721e6c31587810bf236bc58e807507aa43cc2108be4816f1f1c0b982470f6602dc2d485f30f0102de3d980b700b60bbc57b847f0f3623da117c3950f8208bc2c685bb8aee004a117c3950f7e1f04241822f057600642d48d7500b61fe40498cea8b53015408f8af68b1b0e543df87c1090608bc15d8d6b0496325402d87c7023e05cc57b40fd85760e5407e8e12845f0aec1ca87bf0f822d0c5b186f7022a415c0d0822e8b0b443c52e457194c61aec5334569998229d22b2c6790bde1912060c0c104d5091612282008aa32bb43e243e399261f0a060cad507c502860dd87cb1802246c3bc8e48811f0aac26780e5018202842b2808f10b914fe1558b648a2f1e3c1d98313055208e2289c58109d9144602a821f19ad14063d087a30d0e1f7a271c2b91de50eae1d483aa888f3ba4322441788fe0bcc82b84e90b190f4622187170d3909b620584f1137a18a20bcc5c51145010e7158b9c8063375419e83390062111c5f380410cf6010c13683d1153e28dc0bc8909168e340c5d143d18cf601042238dd506720cf4018804304da0f442fb90f887a334b420b89e713ba0f444f74417882e34b4271851d14bd138e728891916be31cc1ffc51d14cd0f463618e5284db0aec87c8f770bf20f44136891916be1ebc1b883ff0cd231cc45543ff90be30521e8d0f90bf20aec7bb88ed09c602c442f861e84db43e415d8f77076617e43e687cb0b261c1481580690162217c30f8f3a8087375419e83390622111c5f380410cf61444291826d07fe111c020867b0f560f4435c82610bee1c8402183f10d5d0ffe233890912262d1c3fd8b8113ca119c3d3870e84db2a7c1ff8a4d13d2243c13688650a0114466ea83390622111c5f384670f4e340c5dc8919123e2d7c3fd902311621434387450b8b2a2a72280ca3713d2344c52640698bf61724033806919f1111e33d8b91088d13de5418a8f0aa62a02223c67b169a111a271c2bb0f023cdc79d8da91c4d111e60584471a4a153c01884470aa6111c33d8be709c613b427584f70162122c0218965204a31a2245c5f9091513de15e8f7689c72a0428489e6888f19ec22344dd8aa62a4c231878b0221125651b8a9f15521e2c1d9811089170fac4ab40438cf609842fb899d1882010a136ca3705620c740bc8ea5217e243c24a8865078609b42d4417987fe1eac63986b9154617dc39089750c8605e4358446d950a1e445374461898e224a0c5c461031629ba233c3ad2111118e1d98a34808301040d0867b0bde2c0c15e801d20ae35a42f78b2a80832de402087db1a1d11860c58cae808301042f7867b132a08d4205845d92d2016a020c67b0bde310402044478f3a1f6c38d441f87122bea20ec80d1d020da2023cba30766011c48d441b943e28dc1d98bc887ab3d647cf88cf08360f543e5441b923624745fd88e70c662adc5508a65156a12e435d874287ab0ecc71a8319146a28bc6868a370b2a12e465e83d50b850fee6a58dec87ef1b2c72b43e38f821ba4649439782e234da1c7c1910cca1b242dd4377883a107c56f431f80a22a74554855114fd0bee2888fd6859f1f5c135c7bf0f7a0e5c6494239871222ba0fcc67f0f3d07ae5f98915187d079e70f8b3483870a9422e415387ae0f641448152832b1dfc1fb418b8992131c5404169918638b40c586c516be17746398b3b08da0b3c1c7889b1006359c003412b8fae1efc3de858510e104a62f7867705461d7a093cbb9175642ea06ec389052a2dcc1eb40d987121e3c1d98c49025a079c48940c7864e0ecc63a808d90ca04b200ac17b0efe0a8c321872d0d46377400a4079825604a417d4035806a01e45618ab90e6e404203cc08d006a164c03c8ab7158a28fc3e8891b17f61fd4063865b1fb1031e3c3878914f6049c3f08f3e80f3023401a859300f22b045218abb178e3e7c1d9831f0caa246c5f18c5710ca3bbc27b8a8e80f301e432a8dda80f3164c06c80dd0ee21dd43c387891f3e1f4448d891d10ca2fec4738079024e25045188a7714de0ecc18f84231ece031a093c5711e7e049c794861920b6399c6ab40dd8b261f4448d87f5066903662c987e11e7e15a42458168811b00d42c98523159a02344b089a313aa2afc5208ac30d1e2ac455c87070d761f445f18ee3197a172c48c891d03820a4c24783e510da235c4738b270e861184223889710a21fc4027880501ba0ddc652408d806a2b342c980d9011a173206cca3f155e3e7c18f878518ad02362c9808d03f2070c3e8891b0fea1dac5698501063e28ca046cacd0b263f441fc88190f0a19d201ac08d0bde03645618ac5024e))) (q (q (ReplayFast.packedGroup 6 0x361c3eb85b284b7023c033825b19461f14089854a84ff17e42fd87b284b7019c01f800f0026318412d85610f65096e01f800f00ce004c6308f7680fb00fc68740698f6e1e72033c067007e3fda033c08f007e003c23c80670cfe19dc37e8ca304ae1f043eb879b00fa00fc00983c105f61722033c0670ade01a40e14067894a1ccc880806b00ce096a01fc03f1fa231a46b9403f807e15dc824400d801a004a135c7d704d5078613f81e086bb1c2c1ae40a18c5a27dc6db83b3014114fe15480d9864a036229ec2a907663c5a1c7c32515ce0e241c7890e8a2321e46f940a3944e028c4fb90c11441137e368838b120511ae223853d13b5111e193833113ed0cae6f68d4713b10a263ce893f0f4109a65138447144107d61198a7b13fe29e453b89af146107c653b822114f107162218e30821711ac047c08f0fb21c0c687408f8c26401c3098725011e137c540408f8c261c8c08582f704d2144433d86870c962dec3a8853f12aa2aac4cb8a0913da4334511804503220cac42d8b4f0f260dcc15587f70efa023c0f881f50bc222dc14481c48a7f2dec28886870cf609a430987230ea214344f589d90a7e276a391c7d516ee042a309c10b04d2144433d868716f61f545bb874c8217144433d83f30e461f540858723016e2edc288868716f6184a219c9fd177a2802134c72504d2062a13bca5f0992296a134c7d504ee2ddc3ea87250a2219ec3438b7b0f420c443a9877b150a29745008a8713ca286c1348f2a84ef1c0c39285110cf61a1c3258b7b0faa09dc5428a5d146628045438a49191210cc0858a1a84ef1dec3bb84cf14be280c4f38a3504ee2a523a9c4cf0c6f297c26fc50d13cd10ce3c9886711a21fdc43188c30bb606ec31b819103e210cc26f4751950a292450d8a010a7e2a1a3a6ca63142e29144fe853f14c91c96288867b0faa31ec00747238a221a1c19f87d50f4117162e285cc8e071f543af8b2c87f7119c5248a8313ca286c51983fb1745172650c8a7313fe291c4f1892b16ea37ba288c7d50f3913fe50589fd1f22280226cc09d0f6512066ef85c8885b36e45104333950e167c54a42758cca1aec5f988e311ae325c21d88e50fea0ccc4708b47118a19cc3018a29142a339c1d98a1304ea287424083f912a61a541f78ffb17e210b45ea42758ce61994760827489031a4c0f2801311461c0c73b8a1a888f285c3f28a188517111c320423399661e1c145823288db411c28884a5134d0a2e65987910516298c1458cb309fe11b2095cdb1090226f4095428b851613621cec59914350a2e659839d0f1a0a2a1cecd0f0fae04ac36d839d16c51c363428bec89b332cc3ca89db1966146426c46f7857a0afc3d943e383520f8a36dc7bf0f821bdc649469b8ce22f42327cce914e1141e2f886d91a8913763b88b9d17fa35c20d5c7710ae505fe0d58cad02fe0b2616487b2892b00742fd8d36891317c46f38b9b1abe0b2420587b287ab16446af41398546191469b8fed02710f26391872500210e863eb87bc8727193438684890e8507fe03683d48247259c34d8a3480a31b6436f8c8d0db61ae41d487050e4a1c8c390874d0e9e1d4c3518011028204ec1c9805115662aec091879d03fd0d0615d836c82473eac7fd80b302463b9c6a740518db6323436c87250d461c8c00883930276050436f80510f163d7477f80b302462a14773832c866b2c3c60240518e421b6c64686d90d461c9439180110726014409d814902821d3c3a686a50e0a1ae41d483a107920db415d854d06821e7c3e58bad123624642a787f516be1d443d68cfd1f4e193c19a43418f3a0d021d0c1410e0a1ae41d483c906da0aec3e58fcb144501461d486b90e0a1d343a78753078e0e8424a84dd078e1c1435c83a900a21f2c7e58a1489bb1d343a784950e0a1ae41d48eaf0f95014609d814902821c1435c83a9175a153c0918fa90ea202cc02843a1892a2acc55d83a114b112567c58d2f1ff50e860ff8d2f145623fc70a8a1083ff176c56387cb0c9e246c4628bfb0fea2ccc31a83330f3206140da8a11062207fa1c9c13b02921d3c3a687050d720ea41b889bd1f521d441c983c7074234bc7c581870f5a141a1c9c371092a0e4c1e444959ff60ea468184951a9e137441b418983122e8a173cdfb05ce13b43b5c47f09dd1da61e28ba88ebf3c0c3ea85891b810f3603683cc8e6f29a45368a6300762992396c36d06ce05041e747178e1635c2387c949143d15e62bc800e8e0319e4374c4ed1b861b2e05787b28123024479646c59c6e2c243d941dd85720ce463f806b028a077472f469d844e3fe233ccee71e3119d631286230352103402d466d8166160c27646698e1227ba330c0890609196e54f8595152500a601489508cab190c15187328c3f1c245614619809218fa075c0eb0a95183e152842a8bab1ca4393801089f3284c50a8e9509f2204a1bec5f706f9174e61289e48b9b279452e851914dd1716663910e8b7727ac33289d88b0f2a7c3328a048963142455243b985621d0c3a284b119860ee45758adc89f32d1c57989a909f2250a289c01b1e5900e677e9054806f00dc01c8e6512ed09be3e4826f0f990e6625c855310890d1e267834685db0bb4518426983221e4c2c0851309d6027c1fc826884d709ac5b1858707321f022d4ca0b067628f21efc73f07bd) (ReplayFast.packedGroup 6 0x1e3c5728389121204445a3801f0f95069e65c870b0766069c4fc40998132033210bc48514c1075637288730dc21b645cd82b905760af410b85d703aa0afe2c1870083ab161466381d51515085e5cd82bd057e1ecc4398d0f01662b420eaca33151e2a1c52488091401046676b85051a0103be0d08182817731044c887b28173167c1d98a32813b28142ca8a0280733d2453b401f8e160cca00ac8730176005400f80391a1e15e46b44039803e19dc37086d90176085a00fc0bb0a35005637086d9013a046400f80151a85007e04e86e101763f1c00f8a4d002a372a00fc09d0dc23f1c36c80150172147c7d840158dca03bc77e801f013a1b8c37085f11b4a00e400a819d0396060c353908480731b9404e80ef00723bf443980af8f6602bc27641298aaa37a43d940ef81de407c08cc6e101761b6400f87df1a8103be05d8aca803f1b8436c80bb013a1b9435c85f101de2b1452a8a271a1e39bc01c8909168e3de484c84c10aaa007a077c6e10db202ec04e86e510e61ae408c8efd007213b41dd80af0b261ecc2609099123624644328b5f0d2203bc8388e7e81df03bc61641198176343a077c70b01de246448e8b5f11ce39bc2818e29142d03be3e48ae90b26151c07780a909821eca05dc07f05b902e64ed8eed13bd00e622c840b007101fe37289b310e617c403f8019003603bc2a390a70e0216b4007867704e501fe37289b30be202e43d98e3708b235f4380800f0cee088c03f40b9817602e415e8b9a81771b944d986e30be21cc45dd800f0cee00543c040b98dca26cc2a58547214e22e435185930022130405d800f01722eea05dc01d03aa04a205cc09f0dca26cc853809d0dc21b6435c80b911463fb469a8467017631945158ea7142902ee84c8c8508ce03d448d841f10ca39fa04ec09d0232004a04ec0bb05b216b42d5887301e21b944d980110a96116416382250be21a8c37d8b7d02fe0dc47a98769074e1b847e386d90b260b245628a2b14863d84067809d0f661eec0c2819d0eae14f216cc11915910b2635c84590d4e0b1c1b7836d07520dc4088411990e603c43728efd0a96116435382c706da3d4c29740bb90e603c43728dc501762b2443980f105921a7409086e10db21b946e280bb0fba04642e842c990e603c45aa82c70dca1b8436282c90f6626f408f85a685931b1422b854d022a03e402d844b0f650b1e16382c885ab1dfc185817d18fd0b2e2c58b62853336a44b18d850d5d02360468d9a84ff0c6c154827e850b1f042c58d7484ff064411c4263855206446d5425b97120b5211cc12d071233620fdc883110e211c40587e3009e2c842cb84d7092d079e3d1803f0f42079c34087de83e706c434541e7801e05e403387db0d15031e6d98aa080cf06c434387db0f4a019c19e80c683bf06c4343806500ce00fc7f5871512aa27344cb81df15422eec3ed809f1c2a1e9451d833d0a2e3b2a0efc0650e2a2a1c03285050509073e4a689c7131e2a0c57e8a1f02d223320e1c2d9151d06c60328067007e1be40d8864b005e00fc4518b69015a3ee47ac8f9f0e6e010c6138ab68363019c3d1833d018e019401f8127815a2da4284827082270ecc1c48110814f19fc19d80a681eb364c4ee8327142502a651b859914650196033867f007e374c3ce8ffb0226019405480c70fbd02a6394872701e90196089870500ce19fc3ce89470676374c01f81271a9e1f7c39385d500ca19140d88d3680cb01942c98143183a02a42a78f4309d502a67fd87af08823aac7d3406583960194054854d20063cb2032c0f700c9049e08980670cfe374c5dd88a30ada37648468549011216b47f6866081eb374c00880f51776228c2b68dd91e81044e33f811300de073c2b38ed88227019c33f879d128e0cec188803f1ba63fec0638d4f0fbe044c3bf85f904fe03d41e781271b5210442ba8e272109049e7fd84eb09de153c04f8dd9083a42ec74a890f1212244c4328b470ff6077c83e83bf0d86107a07ac27f0bf61dfc01f89470676353c6e980f50152164c0a48481012e31a4275854f024d044e18886430c82072c0fd811300da10ac0d8cfed0a25044e7fd80111e96022415284290f66126c7b886b91b0a3a542a284ef0a9e027c85d841f121210b427c8a1a818f2eec451856d2089019603680a904fe0b2c03240a78bd2031c5df406780ce003c33f8013007e0124053833b03a217a45df8495018f09340d840a79d2a029c4a089bf130629fc53789e3018e2862053c233014e28544ed842d1436118450940a788ce3a541198113014e25044df898314de278c063c0c71461029e74a829903ce029c0e18cf7083d079e4b589ab125227bc4f089eb13ca04b411c85dd0d861004263826283870e24053887d1c82107c42c8a8903e62922089c9f504661b5452c8e0b151e224c52140a9803601b4306407d95ca0e2414c8c2880cf374c007403f80ce00fc287406780ce1f5c03e406780ce006c01f800f0f7a044c33b85ef01522d8c0e182fa8227023c01f800f00ce004c30b87d30f7a1f0412b893920fe31042a580db219617641e585930d720dc408981e717661e0c49d891b123223144368ca50ccd044e1198a55151627c451f8f9b1125019e01f800f04fe019c00990d1007e019c12d800f0cee09fc08942fb807e003c33b81138a9637742a281130112)) (q (ReplayFast.packedGroup 6 0xce451e83190012001c188866900a62b043828643036a03fc7dc8d9f0f5619944878913107e21943fd8bf505fe035c1ee40ff8e12037c7cf83ff15461e8c19c833d14160c640048007062219a40298ac109c619f435c8671098e20f43d5400981be3e7c38487a3062219a40298ac10e0a1dd43c5878f1b3e36d42f78339067a312c33e8a3d141606d4338804512de20ec5fa400781be3e7c38483ff15461e8c18884db0cd2014c56087110e26002419c833d147a0c64505829503ee21e443b8b5f168e06642c9821501fe001c1c58dbc81ff03fc1c687ad1f121ae42f78674800f273c4ac85c7000d0856367855d0f5a2a5c1758c8a83ef3b1c1eb85ed09360a6c645855d05762a5c0c6c7811776018e2fc85fb016100262a780df0e120ffc55187a3062219a40298ac1139e25644cd87110e2636d41c481f7121e244c42c87fb0fd20f7c21b84cd0aba053c2af829b051a018c56e8ec7109e0ecc1d685a90dda063400482150485053e1db814f1e4d10de451904517750f7e39f86cf0da20f7c2f6814f053507de384805315820e247cf80df0e0a2b947c486b90e7a1cec69a85ef0ace106462586250cfa0fe40fb818514162e84022843887ff19a438483fe80a7037c38489d300a60ffc33440df8cfa037c384903e81bf10dc06f8fdd02162a8a266ca990e122a5a21bc28721aa1c2480b431794d2297c53389fd14c629742b88a2f142e063e267818e84c72a445028aa3153e28dc50f84cf0d76063e2ee8262826b1e4c26783170552387206fc0df0e122a2c06f87092149037e7cf867701be1be40c78aa30a9204d21e9c51914cd063e5338abd0a3a19a206fd0671f3e19dc325867f0e12367c7dc8abd1582282c54b878b052a1c4438980df0f56321c2af855d05362a241db83d30cd2247c198814f0999037e55e878b14ce243c4888909118a239c5a388810e9612d421b86070c16063c06f855f0b8f140414d40df8bbe1ddc4e789591336140414d87f115ba225c45b844901be14e221bc43714cd16b628e89d88b4f11342cbc61509dd120624090ca8adf0b044c8856e847f08fc55d45858f16265c4e68955147632e413f456f92a637a436280cd01f2152c44480111f8a275a060c7d70181159e33b8d308a5f1c8435842f585ea32b42a3854b0946004217ac0f716150bc63848c9685df376420e426d84da06a429784ef05de102c37b426d85e209b417a42eb8576004c5dd856d11462d4c7bb82eb012515866af86270c4605c43a78c4a84db1dfc13686f6873732541cd8560889b17d422645618b1632545b181a90ac20bcc3bf86f7081618a22b0cc950352162c5b184e90c522f5c226455993f21a6c51740a1944627dc5138659014108060d28200888f00ec1c78a0887b7092c1b540a19446284c68d80a0869b2ef44fe43218cde2292185c6bd06150a0e1418caa862b1e2c3648e3c849314344f6416d8ab22102080d077145d028e18a89db0642284a026cffb2162402c7f382490d923ffc71e85b7201642c41248061143627dc33289b112e624244898b4710861fec6ff90b901460eb414a83d30e220f5c1ed880b15ba111c0808df1105a21241a5834d02b201340b645558cfe2e0a25fc5f712a50eae5f989151ae1010e7ac8aab1f0a298c0218a9e827b0ae47a788cd12322f6c1d58d3a80af015c25f847f0279152601788a28a7b033426c451f87120572287c50f0a7a143428f453d95121b0c542451f94ce1b0c531404380862a12287c9ef0d8627aa281c71d168914062d183b70f99029e02480a6825317dc09444f985d206a43108ee709e5138e31286750352068415f44c7808a17bc33b8ba117ea06140da862518961ae43828bac89370ec40a783dc89170ce415c848a80330ce415c81d70031122e1838b41028a3b52240c2b90a861e042fc80b080330c1c5a08145003111e64ce80b088c3138c87a85e7089b17cc058444b86761402216cd5d15c910ae37b82f2883f027c26c43d3876e327a1e8c713076a1f2a1e5c8730ce9054e198815282d31e4c0b442398f1e08e203ec2cd00f9098e3c9826284b71e3c12d43938bb60e4a1e0c65715dd099e2ed826681bb0c9406e43bf8f1e100a10dc5db04350eee00e848a86b71e3c1e9430b8cb211320f9c1f305b90c061588d5285f7178c1e841af81e606ba0c9c64d032503be15e80ee858b1e3c43a42c398620b1a07cc2c10ed1032e16180ca816302c43d940ed81da1eca079c0f30f65033607c87b2812b02543d9409381261eca065c2c50f65020e04187b28037006c06640198032032a16cc9e313ce30bc4fa42c993e227646a389de83ab2a6454a8a9114be1c2c714408d858e2e6a00fc08d03aa005437086d90d7218c400f42598e363c34091c5090601007e7128123143628cc54583b3003d048e12c859f0246287212cce0712322d7c12c850d15ca285a12ccae513b5023636c86e1011a1ae42f888f512a6096455d823f205a24542e342598be21b6400a808d12a6075435c901904b2167c50e8eed1495096685c88f52032074c48d891917f62d7c3d687710f1e288c6db8e9e83a71f2462d8fee834f0d6c53d408d8dc21ae436c801503aa23d404682591192069c71a408d83a60b244ae899f13a22adc5138a0d147e11ac0dd808c85930b2450989f914761c2c63c42c99a36007c0508a22803f) (q (ReplayFast.packedGroup 6 0xf6e121851a838f187c55f40eb81ee0da44068453038e03ac02d40d181a20b72115c01d00d63bf41158ddd09e2257c2278f031d01034607b806b1c1a034477e8dc51bba05240f784f107b6113c22c805b045604744af43db9c1a02340d741ef881602347a140d181ee034420582c7011a40c440640d19c1a03dc0f7880d0efe0aec414868501a218a412b83da83df090c07b806d075205241e385470bbe153c2bb86770d021a1409f8ccf0ede07bc5b585f3121243e46248d488bbf01b441486d30be61dba2e8c5f30bea0e32113c227206d1726066854a8b8f2be46fd821f019a0d0211bc509153d013e02782368b6b02dc6a4457d870e15f22c2ca1b099e2872268c637150104b6189812d10ca13422b8c4cd089515ae557808f1565126e24d844a85b70b6c55545638d0e0cf46224549928a2a3c28b8a1a8a7f32e45048a9516b63442297c7370a1a09c221bca090076281a159c0ad0b3e074454c4133957604cc11f8d6518a21842147c2b3051d07ee159843703f5071621b82b3038909fe21b82b304fd08e621b82b304710fde21b83f686ef0acc21b8376877310dc15983b88a2f0acc21b851682a70acc21b815282d310dc1598168820f0acc0834493856610dc24944c5886e1312295c2b3086e158a268c2b3086e1342293c2b3086e347a096c437056604b228fc4370566262a098c2b3086e04c2285c2b31acd13de15984371b7d12ce15984b280170acc00544f585661f9a270c2b30fd5133615987e2898f0acc21b8adc89770acc21b880e893710dc159880a88df10dc3f7404f886e013a231c4371005112e21b87fe84170acc21b820a887310dc586442b9aaa2ad432b8a6688231e3c86243ff97fa36b21f3c91b17f614346d689ea872b1a041c1c6ef0ce90dfe32f8b9c864f10dc159894514362804547853f1465036621b82b3144228e41f38951140e036455942db944628242c28aba80af13ac02b841085670acc4c342d996362fd215fc1a519290ace4b5850d12fd0a3e1598c0e850b0e7450f417180d601b40b8872c84c32ba405487c8846f225c22441a98a123c2a0cec39b09e2103420588710855065e2f881a90c4905be3118625081a06740d282bf00b505b646089090c121eb40c283711f0104160ce81a50e0103a6342846081571164163405f8f1e17bc2c885670c4e1ae40c2807c807317c440f403785ba00164368b5f0f1e0aac57283ad18921ae41c18b970412001401c86030a1e017c055803714ee003c2ed83ff14e100de1d6886d0f1e2d7c57280390c06143c01b82ab0ece2e5c06d8c490a9e152c301892e806f2d7c6248ae50d7221b41d683830412001401c86030a1e02ac5cb80370c06215c3c782ab059a0d0c1ca828f0a56342201bc0050d0e2cfc002868716be31243d38d0309ee112c62d891b10ca00e45af8c4910da0eb45cb810515ca11bc1c1878f05562a9c21b885706fe1e8c1888d51097613d401b87ff02c6191a055c67b0bee1c8413086b307e2183a02fc85706fe0aac26d887d00be003c2fb852e80bf2d7c1bf87a705b100e6002873916be312443683ad172e0414572846f0d721e3c1558aa7086e215c1bf87a700be354425d82d7100e061446e86d70d26143c6bf80ab09b613840078deb007102ae5af8ae5000a1ce43c782ab10da0eb45538c4908de10dc5cb810510ae017c6a8880711ba1b5c25d83830d2e20cc0b1819703ca013c4598b5f189221b41d68b97020a2b94237878f0556000c44d85b70a5615aa02fc2cd08d60c9c18989dd0c6227aa002cb5f189221b41d68b97020a2b9423783830f1e0aac553843710ae0dfc1428025010e201c40187ff1066213c40e8821000a0b6c573816f18ee0c9c055816d09c203a402f8237113505be0b1816f032d0b6e53d887d13e105be6248105075a1e3c166834303ca42c41628d4702de21dc02f8713168e03a429387ce800b2d7c5728c4908de21b41d68b97020a1e3c1558aa7086e0dfc42b8383050a0094401881d100e20cc3ff808709b602ac19384bb02c600040cb80050d92267c3238a8a850b1e3c16b82db064a0c9c013816313e2201c5738284886f26ec4e0850d13550ffe295889a800b181400243df8d0e18621e9c33b00821184007438d819a0db2173d0251942152a146c6f70f010a1e6ee85b30a890a164198196849b093468a8284849b41343de40eb82420474075845909b1090e2b68e58842b032c3c041f7819a152c81e82f483c31f2405c87ca83a302b40b283330b3e00ec54e41b396d2196c0d985950a1600ec54a41b39532165455241878b3e147a05cc0b908c5060e163878081770aec4c881870176089c67981e10305061e15d85ff05ce02c4179417186ce0f1c1e28010826b01bc03585b481ff0ecc0c382c481bf2a143c98a1a81bb2a0c51b8a91153e287c09a89e881af102453040538bd215540e8833b177e1dfc183824d0365002631381711abd001e83387090cd2001c1e98286800f1c2433480531582273c4ac899b01be1e8c1888009000e035c6da844112261fec06e85a90766145c63580d31e4d037638480531582037c7cf87a301ae36d4004800703ca0e3c06e833f1b3e3a2c2f7895281af002400380df1f3e1c243d1805315820cf450580d70bb217bc2fc85fb1b3e02c43328c131c05035e06f8f9f0e121e8c19e8a0b052a) (ReplayFast.packedGroup 6 0x14c117826d1436284c46481e913b509b6554878f143d094e037806b04e50946508878f13ed08be0298e250f1e3262057cac50f1e289a029c15b13a602bc02981ac83c7281c3c989f6835b037c0d18c990f260cb20d2ca851402339c544405382b602bc0d6878100a60b843d14053846602bc0d281ad0f021bdc02982bd05160fac27741ad846617ec2fc80b1035a162420b41af80de1e0473582a2834b2d340ad4053815e056c0478233034a02dc2408ca91e3a01241e6828300a506960ad80af13a6068c64c879301be274c69581a3953e1e4c50f417b8f26348a057c2330bde068c2058f3501a2056c057858b192a2d8c3d18625034a0cfa057c2330bde068c205840d04a61e0469b817b015d068e2f781af0465056e119815b1f8e3c2484585ef034606be311896916c5068e784815b211617bc5148fc7013608cc206840b1e6a29040d184e904a61e042c8811d0d96295c3e2817b06e61ae437581af0c862b0c5078705052a249c62a8bf28347068c0d6c4ed0465068e0ad823303c63f1a0adc26d0bf608cc2fc80b10efe0944068815b034608bc11980b110e20bcc0d681e30de908be119858909d9068e119825104da17ec2fc80b120ba068c117426d8f020ae4128815b9e1208cc546851b0b02056c4f942519f1617bc3c085ef04661bdc205862705be0b9413642458466188c205828c83c7160428d415b9e12290421d87750d1e31d4432891b174634442c9854515350346068823281d33b6c781409b9e123f24074809b0466078c068c39b01a2056a0f1c1e32016026c32589d301d2094421d82eb1a06316c48d891f10ca1fec4fd863107f6141417441e381d20944318809b0c9603a412882e7009208cc70681e316c61ed437441e39c1a08cc19b81e309d60afc31541e38bde1dfc206861b1e061f1464a838303c609143964383a0c23f4a19bc33704650dee11985f10dc20cde311840b03050bae1198577007e37742a58b9b17a636ea174c9e9150628dc062841a85cf192c3ce42518136192c04780e911ea09443d142c9a0160eb46f782c884a30cfc2f782330f3a2e9c2058f3481d3026c78480e92116192c4e98251065a037a128c08f0f26289c3318a1681d3026c07482dc8497092c3328936849728343298ab681d303a432589d3011e2d34128824b0b7627c2128ca010cca2a2a125c4b10a12161a074c64b13a61e9c2b58a85169a08dc2dd409b8c96389404d8f8b1ff62d340748bb28457070c3c58aaf14723fec7c587750fbe31d4432887b123639d4346900b0b260bac0b240e99f1601d404ec78b13d62f9c11b8a848137026c78489f31e120dec04dc233013a08ac6e9833d01d2026a123c9db010a1c3a115c09d1c4a1e3c4ed81a10c62284c4648a1b03d310ec119877518ea219448d8ba31a22164c50e856d0a8906863c78d48830329743388a8a822b11f433880d681df0454530409d813a0214119864b0f460c44712878f1e121dd411588f50402103420585ef17221bdc27184f9034206044fc83b303d203ac37f8c0104ae092c0da82f301de02c20f4c5ef048e08ca0c0c2330c961e8c2f784e309f22e4404283111e1219c471a8a3f0302402c0f480eb048f19b41e541e9947e1dd476e8c01123e07a43fd8cfa830308cc3ba8180834308cc3ba89e113fa29a45178295076606840c0d033016602c41e5805b01d606047fe41a1a01633ec43d88650979027604e811908fa035c33885ac82332984502867115490276712878f1a92010404e8a61140a045632f8aa0813b08cc712878f0456102c6a486f70c961e8c5c88041081a0c4404e85f1089a186c276903305e6153c805846706e204544328118822b1dd4437887b121e0d2419786990f6102763258b910f461bdc020823306220e5405984ed20ae15e408a81a109b202f4123891b013a32e45ac8a94813b192c3d183111722091c48d877508aa094404e8ba284a3197c0dd824314bd091e4328eef08a9090e7288bff12dd08ae32587a30f3a08ac12189f7142e067432f8a22848708cc2778969089a0e0a115c64b046623d45da820105d213ba100c9f7142e19c451341cb8f3a1f6c6a741998332080a0e3c251040106be0e58494833b17bc2b041998d060cdc23040d184660e6c0684181836a3002068cb63046602cc0684171816213b20adc2331eca1034119839b09d5034612380d081ef033417340eb800e071a068c0b3033900d616081af0021007603580f701d600740ad80350576025c0a4854d07ea1e0201ac15b01d6007407b80d10f4e15dc01f8ddd0a8e0b9c2278d29006a08ac78186f30f8903460ad80eb003a034412180f700d60f6c1c88593029234a404b877f033224645af81811ff6153c0b84199833232d43aa87c903be076c33d8b56872303dc0ad83db04860344075801d00da151c2a684a10a9e31f41fa89531a9e3fec0a38909168e143c277809f072202a42a48ba50806287a1c8ccb50eaa019433d828a82b703ac0ad84590bfa377477e821f208e095c4af41af878e025a0c0c2e709d505c66a781478a1e1eaa075c0f701d6151c2bb80d11b8a0b1c4068181043e05c41c88ffb06e2090c1e381450752153c6f384d9013e353c3d78909168e1f34054854906b62e9450f40eb83020b1c0a48147086203ac6ee4181858e03dc036876f02920dbc0d781810f01))))) (q (q (q (ReplayFast.packedGroup 6 0x1d140fd840481c722242d940e18f161b2414a8c66814f150c05340d1832a0b1a065c5ef072e189204dc70b0cae1372040c50d01f501ce432830080a7219463a404f94da1e2c531404b810227d2022caa90f162a7a01ecac10f1e2892011c023019627d45368283008a008c0658ab314da00f4027805300963fec16e809b087608cc048823f1722402426e868b026601cc0d88bbb0ade41fa065c023008a072a048c7db16ed013e51c878b1485011601e83450982008c16e80450672013a022c2dd0c62014c16e82330f460114065821521ca31fc2d380910b2d011611985f308163174289403d807a1044022403d807a008c0e58023051900f616e803d05ee014c0248203086502ee05d8233010a01240cc854081773fec0e180690ac609ca034ca110f16281a022c0231c4900f601182dd00a6026c022803d000e01a455d8ab5156e028635e8bf311c22d1c5d740698136011401e82dd000e0bdc4be87750ee206ec6478c04807b008c0298069009606ec17b897d0eea00f4469886905fa070c71280c501031e2c4f5403d85ee07943b88e250f1600f2034c2dd00a60bdc042804512fa1dd41d9806912de300443280c712362e0488a8a8680d30bdc0dd90c71de1013e11790c4808b079416e80530876011402785f1003e1a0428386b5048a245a027c04505ee25f40f2802305ba014c04d843b04661dd43b88ffb009601a4431886710da2344602870501021b7c36e8c8d01663fec050900b0eea0ecc027877f0d6e08241a483791c49013e7fd8233009e2bdc179817717f21ada050c2bb165237ec57b408185ee08cc3ba86af0d661dfc2fe85ff04122fe405882f312660dc41d983490176402a034c1bb12dd011617b897d0046014c3ba8045052e012c0dd835c809f26f4276404b95561e2c55d404585ba008c17b897d00a6026c21d87710be2007c35786b50e0a012c4fa8abb158a29b40dd8c05008a0b62025c20903ca0bdc3c790c521f2402c034829506f2373a01ac3ab1435008e16e8233011e042c0118aa5011e11f2011c23305ba042c0118035009e012c06f817b05ba008c119810b006a012c0278d2b01bd013e0d1804b816e0eb4805403584660b7408580530136028438587cb12362fec14582dd010210ec01a80b702b500d602982dd004600d4040823301421c2c3e5891b01361dc45fd863307ca123c48e88e71232226405b900b02161a4c3b98d030352279c4f589290096125c25b8375009d0286119810b2231012e04d87750ee2246c48c8bfb10da18d431983490696123c1f2826502ce039407184c7112213d402584488103008c06f80810f263db2040c9db0a1a07a2034c771156e28fc506833521fd00d616e80350073042c119403585ba00fc681808f000e008c029809b21f6246c5fd8f9305161e4c23e905b016e402c01a86bb0c7900d604d8d0321f6246c5fd828b123a239c48c88d7113223143b9877103aa355401487430d3e16fc105402385ba023c029809b087608cc06882eb037a340c03480a1000e43ec48d891d10ca2fec47380230d72352414581d51aaa11f4222844317ba2fcc52e893d14ca27f42628631145d008e16e806901c2023c029843b05d608cc0de8d03014243ec48f87fb123a239c48d8bfb107e03443e2854f0b1232541188023033e0b740298d0321f6247447389191132246c5fd88650e5e001c2d7809b087608cc3b987711a920a2c040847d01d2297452f893d14ca299c7b38c1b084614d4262841901b600e45178d33095a402c0658cad006903a63b884b90a0a170c5438a89128a140c0a8402385ba001c029809b0ee21a143cd8d490516008c5068a8b14d20dfc55b402380a60b74003809b087608cc3b887630c6618d427f8419036a06ec19282950d36008c0dc8d3302aa1d2449283070752041a050c2eb046606f468180d1011e17c43708dbb21ba1abc35a826d192a1c14254821f0d0a1f24699900b1236247c10a83ad10ca1fec05090c906560ba2034c43b05ba01a407485f121361ad44cc878081d30b74115868508760bac11981bd1a06034404780530136001c6a480e90b123c0c0e9891b123e2fec3fd82c9051503a60478233037a3524003868521f6246c48f8bfb0ff60a2c04780e9046508ae16e806906e210ec1758233037a340c068808f00a6026c3ce87b904da001c87d8d490456246c48f863117f61fec14580e981d20b22145c77115fa2a0a115c2dd011e10ec1758233037a340c0298e07123621943d1831101a208ac174426d8be2426c35a8a2d06f6360a115c05320ce0b7400383f3068a026c3b8891b17f618cc247891d11ce21943ba83b321ee102443f8b7f02a101a611986f100d106f62c087d713a61b6c37883a082ab156451f415182aa054424940e184661efc16587c0807310fc222809b0ee2038c29380e1038a1c640de4015802a00e20f4ca630f26285a0adc2330aee4212029c2dd00a608cc085825880a7014c33b815b03971e2c4f5828b14c5056e4fa805314da19dc145405382b6014c0f4826d0f3a2e446e981cb04550a364fa8a6d051714340e142838a3a2aa20e5c09d039508ae0e18e190f1627ac1158a0684e7349c3c5832c84db056c0f485ef0f4608cc3c086f705c22b420f4c05303d208be3c78e2483d3056c11980531ff617bc0f48631042a04e4205800883d3) (ReplayFast.packedGroup 6 0xac4600833d007e134411980c1102e05ac07789ef13c627646b0867103d60a4435f80f881df402c04787d70256001c574891b10ca0cf44e9867721fa0c44805808f0fae04ac0038ae9123621944a180bf16fe00fc2688919056208cc6b0833d0182205c2f584f5123a239c44c886d0c9619dc1dc86c10d7e03e40fa40c1807e062a01cce25011e419a000c00d1c4a0004805808f037a08cc4e9868500c100060068e250072042c5a8900b011e0304003803f09a200047ac8233055630fc4dc891b1232205c46b84c90a620bc453c4001807e134411982ab075a1f5c04785cd1c36344403080010bba246c0fc89ef00a616a2060c233201632cc06087d7011e3ef403040c18b1a174a01cce25011e27c408581a6801b38943eb808f016e0304167800d04d6042c00380390d721344084824101ea0ecc09e90d305520ecc3e5891b10b23ebc67f83b3123621945e482a9123e1fec42c8bc3123a239c4628b47123203bc53a89e314b6339c2e58b310786198c221843f070e147a077c2a91ac21324588889b0bba17ac4f58a63017e03bc2b8413d944a09a45c587ca821338943eb826b018202dc1a1813d02121f5c04780c1000e042c13580b714f63ef4116413d811e001c5348a6714c609d47de89fc82133894135810b16a21f5c0608039011e100428c89ef13e21a547de89d881f7146450c40f98d72402c29380f90d32083427b85390b4616842ad849a81f3402c3eb834f06a20dc423383e317bd03be2ab83fd096a10fc23840db91aa204c29682f08177140413784c681530724113409d991a087c06686b301f2115c008405f88b61aca02cc64d0bb6226c4088e85105610d446688e311b6097c1f08853196e0e4c36080e4808b0af471f4041a20617bc33b83d4806f1dfc0ad400381f6000c68240259092131a007c6351c8a3b22001c0450f4e1f7c012900b006e02a40018687001e00c4142800510c624647368261036a1c141be8f3903be410a007c03701520094805800f050a0014431887905d21664269400f800601143d387df001e079401b80252016164c19e83df0176012477e82030082267471b8dc52056424c8544041a086143c0ef8eb080070094805803701520ac41d68379008a1e9c3ef8593027a0c6c0018031005a003c7bd81bb19123004431886516be21b443d8ca501b6010438a832e80830eb42c987670f1637147b186df032d00de012900b008a1e9c3ef8041006e410c02c84e7000500de020813d004a402c1d683790b26017c0168f7b0bc61c5469d891b12322fec5af803716760a147b183390572179c7ce8c7f03ba197c1bf8ed517c606dc62689451506020c2ce837680bf0104012900b008a1e9c3ef80599cba000e142878f00050106687833b008a1e9c3ef8687004a402c1d683790b2601240e680411bd201643bf85f10bfa40ac02f82850c7e30f405883a515ed017e343804920160b340028e1712321b7c14e87cb040e1c146c1861d053e1aca02ccde92016164c3c0821505722d5422c828501b610f438289b880831a1c024904300b2017c7bd8d3b12322d7c01b8b3b0081017e19d8687177e1d6c2aa4059a08601647bd85ef00c9016634385930e2a34ec48c803716ce010614283d31ec5009602287a70fbe164c009801d0082410c01282c112a601642ea809d00be132c19d810902fa0c2425283a90a9a15145b580cd0a9e24242f98c731ec5017e2c980450f4e1f7c009804100b2009404e801d0baa254c02f82d4813b004c00e8d591daa15342528de080b3004c0128953008a1e9c3ef8041003a016404e879b0eba00bc33d84ef1fea0b5204ec0450f4e1f7c0098041004a01644a987a300bf0c4419c828507121e3c09e90431f3a05542f7816701de16640ab89e480b3004c4a982c1208600742c986870676042402480591ab2132c317830902fa0ea41ab8363019a2dac2e883a3121211cc7b140598a9a371424c861c804b01143d387df0026010405480591ef619ec01882850552009402f8064804b0a1402287a70fbe19ec09e80250b220672012c31305520e243c783b31ec6143c13f802515f5016605483b3008a1e9c3ef80130082410c00e85930e2a34ec48c8b671ec638340a882bb21f2033c2f9844d0a79010600e85931a2e0f246f380590dbe087c7c186c505861acc2e380cd0a9e115c142880d189200441d4890f01f221940548bc906b602f420f40318082027401841678b263dec6e5887f20160ea416087811c1a056e2f980cd1ee903be7ce813d0b262a0c6e5900b05821e0470685ef0be63dec07780cd084237146838be282ab3d8c287866b0859054605481a10766246c43282e90b320e7448389e4827b36545024107804606aa022c79d008a03ee2cc8f0c808b192c07d81070cf61a1c3408aa1153e176c3d380450b26340c00984db02a22a8c40d80c7039e0ce409e4151803a345c6f383c90dbe087c7c182c30d660e3414f8df8820f2a0c32587a70b262a940838aa11a062da43428a61140a0c845518b9b003e0b0a099caa1154a281410c8c46820f19fc33b8a05153e0e3c50f8d030576004c3c0827d00c613ba07dc7a70b26402c1bc8d03005a0eb433d867f0cee3de45028a9f1ffe038418d8b77015103c65f98bdd13f903a65308649154102ae2bb855101e220e405582f481cb1c1c6088221096e)) (q (ReplayFast.packedGroup 6 0x14e3b980230a6500f677f85530b2a003201accbb0f5a0e2450f400984b213443cb8061010208145f3800902aa281c557803506722f145428151075500d6557820502aa014a004c5c50f4e2f9c10286770bde16e45c88489000e04e40ec81d706060024205803d09da153c01a8a27151602bc0c3403581f200d4100867103021e3c0548a66807b376403b86cb007a189203bccd100ee0daa01ec91703da0daa01ac0f90f4e00d435e8ed1151200f40c340f98f4e282c50082510153167c662403598f200d2040c4d1004e0204318808511ea02a46db8a2713ee14847688034815318c419c8b9104ba254a040c02700c21e9c51080910e6e27ac28680ac80c31e2c30185c50f4e134416087970152053c0408be712ba2a2c506848108d6167c513819107120554572811112120ea45a388811ae2018438280eb0a9e33cc4c880f882ab12fc2874081810243143d380a9029e180c16083390122092c1598155157a314c87d41558c0623ea0a7c603040a05845349005015902a63c586030b8a1e9c160873900761b240a7820514ca020419986631c9e0b4477380a91eb238245a3816c81530b044c88171033602a20a7c7390c061e9c0a780811c9e1a2c5c8414f8d92180c2e2848100a71ce4268879700a6053c0a8c4bf01d5053e6b88919123a2d7c4738ae50b6104f65528a9f143e2a8c3398a0482632fec2828648825b041c2ee85cb164e1824294844502c63ab4590828f109504ae222843f0ae104261c382d682071ae42a787c4814b09343da8b95043e3252007c5db014a003c234820f085d03f6152845e81f317dc27680950f0102f60958a1a81773bb44fb4071803a01c416380cd06de22241128010815709342bb80ab058e07da055c57701561edc038406198922e1c1c4825b0b360b4c3bd82ad0a6a14cc0ae81030922018204ec1c1075e0be2041c55f0aba1c5c385891b123224745fd8b5f10da22644738423036e371c2258527108e1054266853b056e34e410984490f52121c3a14081804e0002030cc49121222043e683b704de0e2405d84bb1046142c29a803904f20abc073405d858200746f383c90ade26442bc809d1df9015e568808c804f17143c782cd0f4e009c02e8aab12aa015c16d8a3b02c2145c55b809f0d922eec199811280af017401380610b8a03fc2688057201642b400289191a222a1a02bc5c5004e018407f84d100ba255455583890f1e1e9c1a182c11322015c0b0833b156e1b2457381d1015a243c4848111099e229c2138b4711020ea41da82290f920c240418711017a04c405d84fb07ca13d202bc5c5004e018402e8aab059a111c02b8ab680bb018401385c5059a017404087db0f420c4407c80ff0212402c02bc2c1132203fc3ed895300ae15fc2c18ee71c46323410f84ef1bb20dbc1b683c7049e0f2407e410989a20eb400282ab1232316c6888165140225140c8823881f3020416680868103009c3d380ad01021cda02ec5c502c2018401387a70e6e02b407c805d06761e8c32580ff09a20acc084812d0e2e4012096c2c109a2133c210891b114e2fec27d850d017a27c45f789530e1618e2084d00b03a6001448c40ff8ada228c5dd856f21b103e616684e507661e9c056878f09a2133c5bf812c80c3009c3d3850f15ca24245a3806102c201ee03382b321f5018603080270a1e2b944878bfb118a01d47c984c309fd0186013850f15ca243c5558061141201d43634061804e0b3403087db1c2a021a030c06709a2143c5728909168e1e9c0038d710159009e1c485c50f1e021401381e50c62337407c800700f6018455b80ff147503e6342801f0be205ba030c0270c6202141c4878f01f227c451f8e3500c103e63c783890b8a021401381e50c62337403d85e3000e0b3407a86bd058a03fc758890f12222424489893513ba402c42c88db168e1fec77d814f020230443e883d109a21114221852d0a4a131c44582ad09e901ee2d4831913de01865988e96804f171404283890b6e1e3c166802702120184805810109a21484003813d02a225645058325052a196407c89030d9e055448c891d123e2d7c44c88e70ff601ec3a481fd1696157c1db83b508de118c14d8827105e16842438159123621645fd81b70a1614ec77d80e682ab35c45444151858a0c2c4848b471ae2280209ec08520cd04260138085156e2824095900b0a420422095c0050a2104260038ab50d7a23d463c40278b8a02143c78061201604040138a3b0a7e2a1a080c56d114607bc6e18e0d0199009e2e280850f1e0e2416687a709a2009c2a78ccb0b3e0c9a013c78f00c2402c7488dc3058e009c51f89f906162e6c51e402787121e3c15483b301f6009c4ae85a5125903ee69e851681f30a4c26f40ef950a28cc500837906360382060c40f04460daa043c7db051101ee61a844080a7286c542838f140100ae03d802b171900e6043810301cd00360038c1d028d0006712800d000200e4085900b075a1f5c1198053142e04ac01f8a6704ee030453285e31a7624645bb810081831f5c0958a6720160eb43e989fd19ce3504531405380a603ec4ed40538fae2ddc3eb87a105da0cf43eb812b011e001c80583ad05622ba448d88c5018203bc02981a481df27bc4f187e513d50306188900b011e1f5c095800715d2246c5bf891d11ce246444c886d075a) (q (ReplayFast.packedGroup 6 0x49a00dc009003502961638c0d0305021e3bf82c707da411a028c05505c605ca00fc05101520b1c3bf821f003e1abc56c845108b9007e02880a906ca0d64163877f006e33cc02f82250012007c008808707d602ac08580a515da16bc27881170132052a055c0a9058e021c1f584eb01520b1c04383eb00a21dfc01b8cf300be087c77380aa810f0144112801f00221a9c0548365058e0aec3bf803719e6017c10f80091a660654203805b01920a640438ee70236026405a40878132021c27681170169032605482c700a21a9c10f8195080e016c112801f00220d941ac877f006e33cc02f8009021602942d780990296045c276401f80a21a9c05482c7057600dc679805f043e032406e801f1a66065477f840701a1007e1f5842909e2007c64a8ffa81bb032435c80a9058e014410f8009068a03741f584f10a9e32547738e2500063ada06ec0510d4e02a416382bb0efe00dc679805f001234cc0ca840701a21e9c06e829881a33894000808f0b5e4072064c0510d4e02a41ac82c7006e33cc02f80d1011e042c05286e70b5e032480e40d180a21a9c35c80a9058e0aec01b8cf300be00241a28e2501f2258c0688429003e0acc7fd81131c9d03e63bf8cd5023e032406ec289010e1d842d784ac81930fac27540ab89d625b424184770d5d02a601b8cf313221e045cd80a906d202ac0b884eb1c46179401b8cf30f0217dc055899100a2104c27690a10d962e6c2758e2308f602a4356805f044a042c2d7815f095a052c00840ab806e02a41b48051043e048402d847f09de014401b821f192a02a44c880aa816b16bc0a540ab88f21072054c051006e33cc4c8821f01da024c02d876b006e33cc4c88075812613b202fc225043e007468b8efd0022128c44485c906ca2642028c03719e6014402f877f077a0b1a02fc991019a0dba028c03719e6014402f899101260dba02fc05f0efe0b1c57886b680bf014401b82e300be016c03a825706ce3d541b5407599e62e543588dfb1e061dfc2fe809308390146276805100bf120c23b86b280a300dc27682e300b601440c18cd7021e258c2774051806e016c46380090efe17dc2f88cd309da01742c74037801200dc1b08363028226446f380cd012603b45b084ed00a22bb42c481ff00bd014600481ff001200dc1b183611322379c066809301da05045b080751c4a1e042fb8b9b06ae0d1402886b30d723bd402d825505e601747fd8e4f0366044a03acc8d0d6607fc028c45b134e11dc27840438552386a01bcde700ea26441af8353054e17f4021803709a20ea4004834506860144047810b049a340c86481ff0f9a246448e891f1132239c3fd80a90a9e1ed464a8fb30d621ad423680110e0a1cd421d83f1024a159c2998537099e135c2c28a83128a2a1418982430afa06d407386451042192c33f83f701e102a608580090f9a2474473891b10ca17f43e28dbb0d720ba411e8af10d6e1c142bd840880a301d44c8835f0bfa010c01b84d10752002471280a90d6e1ad43828b610d720144036813b0292078448c8b5f113202ac2a784eb1b86101c7fd80b50b9e00d2055cbad0ee6008c3c78ec10a6502a603a804307da144a04bce6309dd01d6021803707520b1c0c180750d5a0db404b8371030617dc2ec808d00120d14047810b049a3c0c3dc84751f6a13c407a80dd035a246c04f8c9910b2392a03ac07503060b1c00481ff012e374464a80a90022051406486cb15da15441aa86b2815309ec6568ad50d65025e00481830bee17640468043006e0ea4712805d09a2000c06e865d0aa6312464c405d80ba389203ac1830bee176404682c7008600dc1d480090e0a1aa45b0836d027e0dc40478e25010e3fec26880dd0aa620da021c2bb132200246f390f9074e11e426c814500862d8403a821f06aa2bda03ac3410d663bd46fd40438d5a0d046fd847708ea13c201bc009003a0f3c01b827b068237ec2298ee0806f379c0558e25003a0ea400481ff079e2d8401b85470a96116404681830bee010c02ec027010e393a021c01d0b6500de6f380ab1c4a153c2b68efd1f0602340bf8eff06e21ebc4848b4700061f32004c2c10b8a002401b89910ade04a46f48b9b0aee15b42ba8efd00ba033410f8b69101a0db41d483711bf609c47278d4d015900de00485c5058200fc0218339006e0bbc03a880d1dfa3cf203ac009007e0b042e2878100860ce401b82ef1ab20c3c0be80cd07de13ba01bc0430672002401b82c10b8a1e0400e83a9078a004403a8dd909da15d471184ee80eb00fc7128eff1112153c2b6800301f100de0218339001200fc71282c10b8a1e0400e81010bea17bc2f980cd006e0ea41e28b6b002235244848b93111100de2f985f5019a025c4d080368087171400482c10f0201d402185ef03cd01d6451827d0f45010e004803f1c4a000c05482c10b8a1e0400e80430bf617e424080cd1dfe01d41d483c5002222242a780f98cba051a03ac2c121b6025a021c0a900120b042e28781003a0b5402183a90d9a05f476a86008087002401f8e25015201d4021878b0006143c16085c50f0217645b58111118224241b886090c0e051c0c283f90a9e2f7c2788dd905e902a6004833b0f461a14343867f03e502065008a5d0d362a2a03bcaa315422a0c2f18afc80130024000825880c32d7c44c85531976) (ReplayFast.packedGroup 6 0x5c33d9103004216cc0478e25000617540188ffb0bf20eec32186a1036a153c02d87aa804301bc0d7877f0bf203340104023806200340478ffb1c4a008c3d5890f003e21940188ffb002e00440048345218a036415482e900a20c9a011c523003e00340478e2512e200c42a98a1f002e28140c88009068a0aa47fd807c801b007c018801700220024003800d007e04f41cf8bb30a0a0c5a00dc5330046006a006c0171766007c712800300221be40188ffb00120d14006854f005e1344014803d006d00be01880170b8a0044004801d220600bc27886a11bb2038a017c0f71b5200bc2fc81af050d00a65138abd15162abc0c78a0c803f00240188017003e0cfc2dc401f807200442e28be7000e00042db8031002e00241a280430c960c5c00f8029014627da014ce91003f430c77f84d1055200a43e48d7102ca36845448a011516007c40a402985523bfc26d891b1232231442c8b5f00521eac2a78fe3170a05a41fc8a0b18b213ca021c0090062005c19140398b8a2f9c08580110ada228c0809103204a03dc37c85ab0bf20fac01782808063171400880b70576389401880430072063426840438d72143c2f7867709c500e62918009068a00c400b85c5130202dc5f38011000e389401c87551236246448e891f10ca226447387fb00a6153c02b804300ba17bc33b8dc31a6e06d41d982ff018a27c44ec829500a90176008803117ce002401c8755123a239c02190a500120d1401883430022005c05b8e2517ce001c01c875512322474473889900a60ecc48d88c5176600a4291854f00ae247c3fd88d7130201545f990a3025a282a02bc01100622f9c0048755123e1fec48c8b5f00ae17140188be70022370c2f786770112123202bc009068a00c41d98017130202dc5f38e2500ae0dc43d683d7052e0a54034405380a63ae202bc0090b8a04d45b88c21028626b427640558e8e0f74257814d0b9d00e6291859f00722474473804380622f9c0088007002e2804545818117e500e6004803117ce004400381e0806302dc7128009002e171415d8011068a00c400380430072134400e87812206018c2fc80cf0a79010e5518aa5140a04640504039816e389401880170022001c001847d094e11f403088e320da045407840179ba619fc3ce80390b8a002407a867f00220d1400b8be7000e01540f0891b10ca010c2f7816f0092269433c81c7036a25bc1548a1b13b60ecc61b40438012005c00885c517ce001c02a81e11232235c5af84d1007238941a28eff0a1e051c3d6854f06e2015c2ec877f09da027c6ec841d0a920db41d4820900861a7c51240578012005c00885c517ce001c02a81e112322d7c01c8e250a1e3bfc3d68371028e153c48d88a710ca134407a867f068a13b4275809f1bb21524267859f00be3b4c02e83eb131a015c182405f80da01ac1408655083206d427d896f018a337a02ec67f00ba01bc060405d858e00241e7836880ab1714008810100c9005e01c867f0b8a004402a801d00ca1f7c2c885ef1b4e1e0400b82c680ab01546a48009068a00e4712801103421344287803500be06d448788a7000619fc1548071099e205c2ec86450832017427d4071802200241a280391c4a0684268850f1ca62a0a02fc01100120d1471281a109a2143c01a890f01ea35244328e6500bb017457f8a8280bb0aa428784d10aa634b402889e501aa0efa02dc90f10ca002407a83450cba25bc15488c880ab13442e28009068a19fc00885ef00aa08d407e805b036a1c6c07a8c990552090a02dc5ef0eca34dc3a7890a80ab1f7c01cc5c5001203d433f8011068a023c01f810b000e00e40f0891b10ca0ba464c82a912de06d402385ef0aca0a8c7f68ba6808f00241a280f50022023c003803f03c2246c43282e919320aa44b7891f0ff6246446b885909a206b4696804700a3133c28488170bba27ba023c2a91aa22a2454589e5164e0bc41d98bc30afa0f0c13281c4807319fc3ce403784c62a0a00fc0db118100465db80111965006e15483131746011c0c48c03123624645bf816b10b2226429a8533011604bc1f484e1104a00e408480e68023007c38280370012379c008801b058e02340c180ed0126033407985f70d520f241b3805100aa042c77388c700b901562a783711a06015402d85891c4a3fec0ae405b9e06163a02ac0b7024d01466f3801100ea006e0088037132217f41b2801b0d6a0fb402882e31bad0146008899106ca17f400d86b507da0aec04b401b802226441b282bb003e1c1401b80090d7201441718aed10e63fec00d8e250a9e01545dd8eb901722eb200dc037002226441b2805105c6006a02ace250a9e000c75c405193220aec0288e6309d901460088365006e0142008c01f006e029400886a506d6095c4de84eb080e1d62008c037003e02944c8801100aa13bc203808700b5015601b801f014a00444c8801b8576398a008c037003e02944c882bb0bfa379c3828009068a006c04f811d023e045c1b580710f8a02641128e2512d2102c02a80570022052c2c987c901ea246c42c8e4d2189015e255849f0b9d015671280030e0a16bc0a583c900221cac3e483f3015a0f9c39b401b806e007c052801b07da1aac17184f08037379c01b801f014a17f435a805f213601542768057192a3b9c08d801b0b5e052c1e480110e56)))) (q (q (ReplayFast.packedGroup 6 0x27ac039887a800f00043d380271c9d000e5db800714de000c3d3808f0002002a001c007001a000c30180091939002e0058a72801300440018e25000e003453c8009002620043278eab02c20c7a004c007000600340088009176e43c2005c0070006180c27e800a800f003c52e800f13ca001c795400f800e0044001801700120d14007865108420ecc5f1849d1545003e10b8007800e005c0018603001a0044004834502c22e645f283b321e610845f18328800f005c0018603001a0044003801b001e042c03d80ad07fe1cda007c01d0006180c008801b036213440038017001a32040048345219219340078a891506007c05b80df14360aa452e8bdd11ca238c470881711ae00842968f20804300241a2800f003e02dc50d83130552000c30180df128a00445448017003606c4864864d003a1344003800d19022cdc46a8af31026398417d8f2109aa135c298843900f20ec409b80c313c9007e00780030c060034056400f8006005c3018011003606c4864864d003a134400384db001a32040048345003e38943c5800f057605b459b812301d1003e3c584cf0c9a180c01a890f122224244628bfb0262205c47388db04be22044468b3318e2108c65b82a91c8a0e4c00780e51449007e00186030022006c0d884d1099e005c864864d003a001c0068c8100120d141a180b7003e2a8c50f81a30552205c44d88111d0a23644728863119a097c21282210d822cbc65b80250421007e0018011219200740038017001a32041e08484803b000c30180110d723ee416790c90006180c0088fb9016e16f43c98009068a0aa400d81b109a2001c00b800d19021aec3268a89068e299a00dc011000e005c00680031902180c00483450496007400d8fb9007e02dc268839f0b7a133c15487930fe6007c506401d8476000200dc00d0006092c0088007001204cc23e80170006006c01d8e248037004400680031902005c004834504ce28041e0892d1416136c301803f016e13444fb81e3099e0aa402c4017801a44640018011001a2ad400b8ab70d7632043018009068a000408580270f1639a472783b3168e0aec6738a0902da192c5a64017801a2a1c00186030022002400b816104922f9200bc00d2231000e0068011000600040048345076638940478fb5123e1fec48d8865007e432468184d1000e16d41548d9b17922dfc1898017150e2a24541809d037e178c2be89e519e20f0c0ab80bf06e20e1409584b30ae6040c2e1401780120d140018e25000216d4189800d0766023c7da891b10ca221400b800d13d9005e00483450022000c712803f09a2003400083b3011e3ed448c90c9099e16d4154891d11ce001c00b842b020e37d200bc0b71a921ae4008803f09a2133c0068009068a0ecc0478fb5123e1fec48c889912362fec8648d03000e0d0c00d854f0f8a0dc41eb83d90e82170403b400380120d141d980211236246442c8b5f0006005c00e802305521e3c62483131aa2153c07d40238022143c1238ed0803b00241a283b30042246c00180110a1e00340248203003a001c47a8028803b002400880030a1e00340248203010a035c00483450766008448d8bfb001a000c00b80110a1e021418690c717f60034042800900220c340118505222a0072011cbfb0cbe41b418640178022143c5db8a790d7a29ec0428ce2800700241a283b3004224645af891b17f62edc0068011002e2b9400180230466004c538894114f229dc5378f990f561eb470d8cb70ae6157c1c582b50255008e0088009068a0ecc010801712362fec0068f9300120d141d98021123200445af8ae50006005c48d8bfb001a008c042905b00532fec4328009068a0ecc00680110bae0fcc38f84fe804700241a283b3004224640088b5f15ca000c00b891d11ce246c5fd87a7001a352400e87df1aaa01dc204870d010230646d7401d801a002400882bb004600ac101868900ee142424289ef183227b2001cbb7001a0044004879701d620047c28ecb010a008c15d8003018e0184268801d0f02383406785f30a790086006800900223a5c3e58cb51f0a0214001401780120d141d9800d0022246c43280170eea008418e8c7521ee2a1c88a8106804300241a283b3001a00444f781070e2a27b200bc91916be2edc00483450766003400887ab0f5a04341c5801700262004538894114f229bc7cc85730aba111470d828f08c5005e48c8b5f0f5a0e2c3d5810d06e2153c57288d712362fec00483450766005c0104023816611341ca40178c961e7400b87a28043003400883431d96288c5128a1b1262178c1108573142e1194210844b1f9a18ea00bc00d067a005c6e188f502e217d402280b30729005e006801100122a1458e89eb0fb608da005c01114f615a40038a7314ea003453b801309a208cc52d8651001628641cc80b71c49002e0048345055229d40068a7714b619440088a791282004c26882331eb20d0c0038a7b054215a43a188e511c623145fd881711ae35840c9821b196e135c0f8800b109e2012006c0090b8a005c018800d0d72008433b8567081617bc065813904a6076a010c00d006200442878e250002011a00fc6bb1415003600685c50062005c020400d8012003433d801f002e1714008802309a2007488180210b6600a40668de080531714004800d0046134400e801f0022) (ReplayFast.packedGroup 4 0x5d404a4011852a24c4001900b00020de41d684d10b0a167c688891f0ff60f5c18885b91b6e288c6328010801b002c004834d214a000c805800106f20eb414a800d1722192c33b817909a2167c2678d11123e1fec1eb833113c224a44f6870b0136004604190be801b000c805800106f20eb41a28981056223cc43d887710ca2d1c6c48d131ade344433b85ef13de134403f84e28017002c00180010f4e003c0068a00801f02bc858400d8006402c05e80008017000c805800106f20eb4004800b1722280454589e50cee0a541988a8707ae1c2c837400b95162804001900b068a19b4004800106f21e5c479890d10ee2a1c5a386770bde30fc1e580ea8013419c0068bb30006402c00087a7075a0de4005800f09a2002402683390572006449980b1091606d40098d110022246c034804f009620fc723401394020384542401186f20eb42cf8d111d4e247c36487fb00650026001900b000200348338379075a0d1400480ee801f000c5dd856d21b2228a006c00d06221e8c34580010006402c00780bb09022602007c003201600041bc83ad17661e9c3cb831b06620a541a289eb009627943648dc9022203ac2cf80ff09a100364f883311419002e1bc83ad086e038414a8aab07ae087483740098012276450383010a2a0c52004c0e11cea)) (q (ReplayFast.packedGroup 3 0x402c1a282b11b12250c6c68d00800f00040028be7004e4312002c0030012002c00680070c620d1423380f50009001e004800b001a000c00380a7128e0d142338311000b000400190b90f4e402c4a28a1b13ca1524002852b01a630ca006c0010f4e374c2eb80ac801700043d380090016175c6e9852e8017002400080032016002c00380a7128e0d142338e95062200342728066801700240008003201618c41a284671d2a03d4005800d89a2344448d891910ca001458389da8017000c5dd856d1146041400a8c68801300043d38003201600240058eed001a003c05d82011be228942f88011177615b400a8dc30f02) (q (ReplayFast.packedGroup 1 0x192c18880070122119c004886310ca230c5af887b1236316c5b78593005a13440b283330b3e168c1c085db1402251452e89e517b20de40a940098006) (ReplayFast.packedGroup 0 0x2dd04b22edc6598003201600040028be7010a1f6c0b0879d0f42)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1866923 : (runProg 6 (evenMask 217) (s1866923,get4 s1866923 0) p1866923).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1030 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h44 h59 h61 h63 h64 h76 h100 h105 h107 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1866923 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3373,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1000,(R Z4038 u107 107),Z1000,Z1000⟩,Z1707,Z2537⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3620,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1155 71),(R Z4123 u107 107),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1950 70),Z2684⟩,⟨⟨(R u6 Z635 6),Z3862,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1348 u59 59),(R u44 Z2226 44),Z2804⟩,⟨⟨(R u65 Z837 65),(R Z3956 u100 100),(R u65 Z837 65),(R u65 Z837 65)⟩,Z1490,Z2367,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨Z35,Z3441,Z35,Z35⟩,⟨Z1041,Z4056,Z1041,Z1041⟩,Z1754,Z2586⟩,⟨⟨Z424,Z3696,Z424,Z424⟩,⟨(R Z1213 u96 96),Z4141,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u71 Z1997 71),(R Z2726 u61 61)⟩,⟨⟨(R u70 Z679 70),Z3896,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1383,(R u44 Z2243 44),Z2833⟩,⟨⟨Z880,Z3972,Z880,Z880⟩,(R Z1529 u96 96),(R u63 Z2396 63),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3512,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u6 Z1077 6),Z4074,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1863,(R Z2641 u123 123)⟩,⟨⟨Z478,Z3775,Z478,Z478⟩,⟨(R u121 Z1255 121),Z4160,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R Z2059 u100 100),Z2757⟩,⟨⟨(R u71 Z726 71),Z3917,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1424 u76 76) u96 96),Z2311,Z2872⟩,⟨⟨Z916,(R Z3995 u107 107),Z916,Z916⟩,(R u63 Z1550 63),(R u44 Z2448 44),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3572,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u7 Z1118 7),(R Z4105 u100 100),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u6 Z1909 6),Z2658⟩,⟨⟨Z590,Z3826,Z590,Z590⟩,Z1298,Z2124,Z2784⟩,⟨⟨(R u1 Z795 1),Z3933,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1466,Z2341,Z2899⟩,⟨⟨Z949,(R (R Z4020 u76 76) u100 100),Z949,Z949⟩,(R u1 Z1644 1),(R u57 Z2497 57),(R (R Z3315 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3380,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1004,Z4042,Z1004,Z1004⟩,Z1725,Z2563⟩,⟨⟨(R u1 Z377 1),Z3644,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u32 Z1168 32),(R Z4127 u107 107),(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u7 Z1965 7),(R Z2694 u100 100)⟩,⟨⟨(R u6 Z648 6),Z3873,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1371 u123 123),(R u44 Z2230 44),(R u63 Z2808 63)⟩,⟨⟨Z849,(R Z3960 u107 107),Z849,Z849⟩,(R u32 Z1494 32),Z2372,(R u57 Z2950 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3447,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z1051 u69 69),Z4060,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1784,(R Z2592 u122 122)⟩,⟨⟨Z440,Z3733,Z440,Z440⟩,⟨(R u57 Z1220 57),Z4145,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u71 Z2003 71),Z2739⟩,⟨⟨(R u7 Z691 7),(R Z3903 u76 76),(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1388 32),Z2281,Z2839⟩,⟨⟨Z889,Z3976,Z889,Z889⟩,Z1534,Z2404,Z3178⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3519,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u70 Z1091 70),(R Z4080 u107 107),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1875 u5 5),(R Z2646 u123 123)⟩,⟨⟨Z493,Z3783,Z493,Z493⟩,(R u121 Z1261 121),(R u57 Z2070 57),Z2764⟩,⟨⟨(R u71 Z732 71),Z3921,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1450 u61 61),(R Z2326 u125 125),(R Z2884 u64 64)⟩,⟨⟨Z926,Z4000,Z926,Z926⟩,(R (R Z1582 u96 96) u127 127),Z2469,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3579,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1126 7),(R Z4109 u100 100),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u6 Z1918 6),Z2662⟩,⟨⟨(R Z602 u5 5),Z3830,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1309,Z2161,Z2788⟩,⟨⟨(R u1 Z806 1),Z3942,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1477 u125 125),Z2348,Z2907⟩,⟨⟨Z958,(R Z4024 u76 76),Z958,Z958⟩,(R u1 Z1659 1),(R u57 Z2505 57),Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3386,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1025 u5 5),Z4046,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1742 u100 100),Z2567⟩,⟨⟨(R u65 Z396 65),Z3663,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1176,Z4132,Z1176,Z1176⟩,(R u7 Z1974 7),(R Z2699 u100 100)⟩,⟨⟨(R u70 Z664 70),Z3877,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1375,(R u44 Z2234 44),(R u63 Z2814 63)⟩,⟨⟨Z860,Z3964,Z860,Z860⟩,Z1512,Z2381,(R u57 Z2954 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3491,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1057,Z4066,Z1057,Z1057⟩,Z1800,Z2610⟩,⟨⟨Z457,Z3746,Z457,Z457⟩,⟨(R u57 Z1229 57),Z4150,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z2017,(R Z2748 u125 125)⟩,⟨⟨(R u7 Z700 7),Z3907,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1392 32),Z2294,(R Z2854 u127 127)⟩,⟨⟨Z896,Z3983,Z896,Z896⟩,(R u32 Z1540 32),(R (R Z2431 u107 107) u127 127),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3525,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1099 70),Z4084,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1884,Z2650⟩,⟨⟨(R Z526 u107 107),Z3789,(R Z526 u107 107),(R Z526 u107 107)⟩,Z1277,(R u57 Z2078 57),Z2768⟩,⟨⟨(R u32 Z749 32),Z3925,(R u32 Z749 32),(R u32 Z749 32)⟩,(R Z1454 u61 61),Z2330,Z2888⟩,⟨⟨Z933,Z4007,Z933,Z933⟩,(R Z1586 u127 127),(R Z2484 u108 108),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3595,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1139 71),Z4114,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1926,Z2666⟩,⟨⟨Z616,Z3839,Z616,Z616⟩,(R Z1319 u122 122),(R (R Z2168 u105 105) u122 122),Z2793⟩,⟨⟨(R u65 Z821 65),Z3946,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1481,Z2358,(R u57 Z2916 57)⟩,⟨⟨Z975,(R Z4028 u76 76),Z975,Z975⟩,(R u65 Z1679 65),(R u121 Z2519 121),Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3412,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1034,Z4052,Z1034,Z1034⟩,Z1746,Z2573⟩,⟨⟨(R u65 Z408 65),Z3671,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1193,Z4136,Z1193,Z1193⟩,(R u71 Z1988 71),Z2710⟩,⟨⟨(R u70 Z673 70),Z3882,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1379,(R u44 Z2238 44),Z2819⟩,⟨⟨Z872,Z3968,Z872,Z872⟩,Z1517,(R u63 Z2388 63),(R (R Z3074 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3501,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u6 Z1069 6),Z4070,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1822,(R Z2619 u59 59)⟩,⟨⟨(R Z471 u76 76),Z3758,(R Z471 u76 76),(R Z471 u76 76)⟩,⟨(R u121 Z1246 121),Z4155,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z2028,Z2753⟩,⟨⟨(R u71 Z714 71),Z3911,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1405,(R Z2301 u61 61),Z2859⟩,⟨⟨Z905,Z3987,Z905,Z905⟩,Z1545,(R u44 Z2436 44),Z3200⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3566,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1105,Z4088,Z1105,Z1105⟩,Z1895,Z2654⟩,⟨⟨(R u44 Z543 44),Z3805,(R u44 Z543 44),(R u44 Z543 44)⟩,Z1293,Z2086,Z2780⟩,⟨⟨Z761,Z3929,Z761,Z761⟩,Z1459,Z2335,Z2892⟩,⟨⟨Z942,(R Z4015 u76 76),Z942,Z942⟩,(R (R u32 Z1610 32) u64 64),Z2488,Z3304⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3615,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1148 71),Z4118,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1941 70),Z2677⟩,⟨⟨Z625,Z3858,Z625,Z625⟩,(R Z1344 u59 59),Z2183,Z2800⟩,⟨⟨(R u65 Z830 65),Z3950,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1485 32),Z2362,(R u57 Z2927 57)⟩,⟨⟨Z981,Z4033,Z981,Z981⟩,Z1693,(R u121 Z2528 121),Z3337⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3375,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1001,Z4039,Z1001,Z1001⟩,Z1710,Z2541⟩,⟨⟨Z368,Z3632,Z368,Z368⟩,⟨(R u71 Z1156 71),(R Z4124 u107 107),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1951 70),Z2686⟩,⟨⟨(R u6 Z638 6),Z3864,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1353,(R u44 Z2227 44),Z2805⟩,⟨⟨Z840,Z3957,Z840,Z840⟩,Z1491,Z2368,(R u57 Z2947 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3443,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1043,Z4057,Z1043,Z1043⟩,Z1760,(R Z2588 u122 122)⟩,⟨⟨Z431,Z3701,Z431,Z431⟩,⟨(R Z1214 u96 96),Z4142,(R Z1214 u96 96),(R Z1214 u96 96)⟩,(R u71 Z1999 71),Z2729⟩,⟨⟨Z682,Z3897,Z682,Z682⟩,Z1384,Z2276,Z2835⟩,⟨⟨Z882,Z3973,Z882,Z882⟩,(R Z1530 u96 96),(R u63 Z2398 63),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3514,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1079,Z4075,Z1079,Z1079⟩,Z1866,(R Z2642 u123 123)⟩,⟨⟨Z480,Z3776,Z480,Z480⟩,⟨(R u121 Z1257 121),Z4162,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R Z2060 u100 100),Z2758⟩,⟨⟨(R u71 Z727 71),Z3918,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1428,Z2317,(R Z2880 u64 64)⟩,⟨⟨Z921,(R Z3996 u107 107),Z921,Z921⟩,(R u63 Z1553 63),(R Z2459 u64 64),(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3574,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z1120 7),(R Z4106 u100 100),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u6 Z1912 6),Z2659⟩,⟨⟨Z596,Z3827,Z596,Z596⟩,Z1301,Z2126,Z2785⟩,⟨⟨(R u1 Z798 1),Z3934,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1468,Z2343,Z2902⟩,⟨⟨Z950,(R Z4021 u76 76),Z950,Z950⟩,(R u1 Z1647 1),(R u57 Z2499 57),Z3317⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3382,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1013,Z4043,Z1013,Z1013⟩,Z1727,Z2564⟩,⟨⟨(R u1 Z379 1),Z3651,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1170,(R Z4128 u107 107),Z1170,Z1170⟩,(R u7 Z1967 7),(R Z2696 u100 100)⟩,⟨⟨(R u6 Z651 6),Z3874,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1372 u123 123),(R u44 Z2231 44),(R u63 Z2811 63)⟩,⟨⟨Z854,Z3961,Z854,Z854⟩,(R u32 Z1496 32),Z2374,(R u57 Z2951 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3460,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1053 u69 69),Z4061,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R (R Z1794 u100 100) u107 107),(R Z2593 u122 122)⟩,⟨⟨Z443,Z3735,Z443,Z443⟩,⟨(R u57 Z1223 57),Z4147,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u71 Z2004 71),Z2742⟩,⟨⟨(R u7 Z694 7),(R Z3904 u76 76),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1389,Z2283,Z2844⟩,⟨⟨Z892,(R Z3979 u76 76),Z892,Z892⟩,(R u32 Z1535 32),Z2410,(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3521,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u70 Z1093 70),Z4081,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1879,Z2647⟩,⟨⟨(R (R Z522 u76 76) u107 107),Z3784,(R (R Z522 u76 76) u107 107),(R (R Z522 u76 76) u107 107)⟩,Z1263,(R u57 Z2072 57),Z2765⟩,⟨⟨Z735,Z3922,Z735,Z735⟩,(R Z1451 u61 61),(R (R Z2327 u105 105) u125 125),(R Z2885 u64 64)⟩,⟨⟨Z928,Z4001,Z928,Z928⟩,(R (R Z1583 u96 96) u127 127),Z2477,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3589,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1127 7),(R Z4110 u100 100),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u6 Z1920 6),Z2663⟩,⟨⟨Z610,Z3833,Z610,Z610⟩,Z1312,(R (R (R Z2164 u105 105) u108 108) u122 122),Z2790⟩,⟨⟨(R u1 Z808 1),(R Z3943 u76 76),(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1478 u125 125),Z2351,Z2908⟩,⟨⟨Z962,(R Z4025 u76 76),Z962,Z962⟩,(R u65 Z1670 65),(R u57 Z2506 57),Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3388,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1027 u5 5),Z4048,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1743 u100 100),Z2568⟩,⟨⟨(R u65 Z399 65),Z3665,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u32 Z1178 32),Z4133,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u7 Z1976 7),Z2700⟩,⟨⟨(R u70 Z667 70),Z3879,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1376 32),(R u44 Z2235 44),(R u63 Z2815 63)⟩,⟨⟨Z863,Z3965,Z863,Z863⟩,Z1513,Z2382,(R u57 Z2955 57)⟩⟩,⟨⟨⟨Z88,Z3495,Z88,Z88⟩,⟨(R u6 Z1060 6),(R Z4067 u107 107),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1803,(R Z2615 u59 59)⟩,⟨⟨Z466,Z3749,Z466,Z466⟩,⟨(R u57 Z1231 57),Z4151,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z2019,(R Z2750 u125 125)⟩,⟨⟨(R u7 Z701 7),Z3908,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1393 32),(R Z2297 u61 61),(R Z2856 u127 127)⟩,⟨⟨Z897,Z3984,Z897,Z897⟩,(R u63 (R u32 Z1541 32) 63),(R (R Z2433 u107 107) u127 127),(R Z3184 u64 64)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3534,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u70 Z1100 70),Z4085,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1886,Z2651⟩,⟨⟨Z528,Z3792,Z528,Z528⟩,Z1290,(R u57 Z2080 57),Z2770⟩,⟨⟨(R u32 Z751 32),Z3926,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1455,Z2332,Z2889⟩,⟨⟨Z935,Z4008,Z935,Z935⟩,(R u32 Z1589 32),Z2485,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3596,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1142 71),Z4115,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u70 Z1935 70),Z2667⟩,⟨⟨Z618,Z3840,Z618,Z618⟩,(R Z1320 u122 122),(R (R Z2169 u108 108) u122 122),Z2794⟩,⟨⟨(R u65 Z824 65),Z3947,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1482 32),Z2359,(R u57 Z2917 57)⟩,⟨⟨Z976,(R Z4029 u76 76),Z976,Z976⟩,(R u65 Z1682 65),(R u121 Z2522 121),Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3413,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1035,(R Z4053 u107 107),Z1035,Z1035⟩,Z1747,Z2577⟩,⟨⟨(R u65 Z411 65),Z3684,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1196,Z4137,Z1196,Z1196⟩,(R u71 Z1991 71),Z2713⟩,⟨⟨(R u70 Z674 70),Z3883,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1380 32),(R u44 Z2240 44),(R u63 Z2821 63)⟩,⟨⟨Z873,Z3969,Z873,Z873⟩,Z1525,(R u63 Z2390 63),Z3096⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3508,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u6 Z1071 6),Z4071,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1852,(R Z2620 u59 59)⟩,⟨⟨(R Z473 u76 76),Z3763,(R Z473 u76 76),(R Z473 u76 76)⟩,⟨(R u121 Z1249 121),Z4156,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z2033,Z2754⟩,⟨⟨(R u71 Z720 71),Z3912,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1410,(R Z2302 u61 61),Z2860⟩,⟨⟨Z907,(R Z3991 u100 100),Z907,Z907⟩,Z1546,Z2437,Z3204⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3568,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1110,(R Z4102 u100 100),Z1110,Z1110⟩,(R Z1900 u69 69),Z2655⟩,⟨⟨Z580,Z3806,Z580,Z580⟩,Z1294,Z2117,Z2781⟩,⟨⟨Z769,Z3930,Z769,Z769⟩,Z1460,Z2336,Z2894⟩,⟨⟨Z945,(R Z4016 u76 76),Z945,Z945⟩,(R (R u32 Z1611 32) u64 64),(R u57 Z2490 57),Z3307⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3616,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1150 71),Z4119,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u70 Z1944 70),Z2678⟩,⟨⟨(R Z627 u69 69),Z3859,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1345 u59 59),(R Z2196 u59 59),Z2801⟩,⟨⟨(R u65 Z832 65),Z3951,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1486,Z2363,(R u57 Z2928 57)⟩,⟨⟨Z982,Z4034,Z982,Z982⟩,Z1701,(R u121 Z2529 121),Z3339⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3376,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1002,Z4040,Z1002,Z1002⟩,Z1715,Z2548⟩,⟨⟨(R u1 Z370 1),Z3633,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1158,(R Z4125 u107 107),Z1158,Z1158⟩,Z1952,Z2688⟩,⟨⟨(R u6 Z642 6),Z3866,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1354,(R u44 Z2228 44),Z2806⟩,⟨⟨Z845,Z3958,Z845,Z845⟩,(R u32 Z1492 32),Z2369,(R u57 Z2948 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3445,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1045,Z4058,Z1045,Z1045⟩,Z1763,(R Z2589 u122 122)⟩,⟨⟨Z433,Z3716,Z433,Z433⟩,⟨(R Z1215 u96 96),Z4143,(R Z1215 u96 96),(R Z1215 u96 96)⟩,(R u71 Z2000 71),Z2730⟩,⟨⟨Z686,Z3901,Z686,Z686⟩,(R u32 Z1386 32),Z2278,Z2836⟩,⟨⟨Z884,Z3974,Z884,Z884⟩,(R Z1531 u96 96),(R u63 Z2399 63),(R (R Z3104 u108 108) u122 122)⟩⟩,⟨⟨⟨Z161,Z3515,Z161,Z161⟩,⟨(R u70 Z1086 70),(R Z4078 u100 100),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1869,(R Z2644 u123 123)⟩,⟨⟨Z484,Z3778,Z484,Z484⟩,⟨(R u121 Z1258 121),Z4163,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R Z2063 u100 100),Z2760⟩,⟨⟨(R u71 Z729 71),(R Z3919 u107 107),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1430,(R (R Z2323 u105 105) u125 125),(R Z2881 u64 64)⟩,⟨⟨Z924,Z3997,Z924,Z924⟩,Z1571,Z2463,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3575,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1122 7),(R Z4107 u100 100),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u6 Z1914 6),Z2660⟩,⟨⟨Z599,Z3828,Z599,Z599⟩,Z1303,(R u44 Z2128 44),Z2786⟩,⟨⟨(R u1 Z802 1),Z3936,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1471,Z2345,Z2904⟩,⟨⟨Z951,(R (R Z4022 u76 76) u107 107),Z951,Z951⟩,(R u1 Z1653 1),(R u57 Z2502 57),Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3384,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1019,Z4044,Z1019,Z1019⟩,Z1736,Z2565⟩,⟨⟨(R u1 Z386 1),Z3658,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u32 Z1172 32),(R Z4129 u107 107),(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u7 Z1968 7),(R Z2697 u100 100)⟩,⟨⟨(R u6 Z653 6),Z3875,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1373 u123 123),(R u44 Z2232 44),Z2812⟩,⟨⟨Z856,Z3962,Z856,Z856⟩,(R u32 Z1497 32),Z2377,(R u57 Z2952 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3469,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1055 u69 69),Z4063,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R (R Z1796 u100 100) u107 107),Z2594⟩,⟨⟨Z453,Z3739,Z453,Z453⟩,⟨(R u57 Z1225 57),Z4148,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z2005,Z2745⟩,⟨⟨(R u7 Z695 7),Z3905,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1390,Z2287,Z2845⟩,⟨⟨Z894,(R Z3980 u76 76),Z894,Z894⟩,(R u63 (R u32 Z1538 32) 63),Z2412,(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3522,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u70 Z1095 70),Z4082,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1880,Z2648⟩,⟨⟨(R (R Z524 u76 76) u107 107),Z3786,(R (R Z524 u76 76) u107 107),(R (R Z524 u76 76) u107 107)⟩,Z1269,(R u57 Z2074 57),Z2766⟩,⟨⟨Z739,Z3923,Z739,Z739⟩,(R Z1452 u61 61),(R (R Z2328 u105 105) u125 125),Z2886⟩,⟨⟨Z929,Z4003,Z929,Z929⟩,(R (R Z1584 u96 96) u127 127),(R Z2482 u108 108),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3591,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1129 7),(R Z4111 u100 100),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1923 6),Z2664⟩,⟨⟨Z612,Z3835,Z612,Z612⟩,(R Z1317 u122 122),(R (R (R Z2166 u105 105) u108 108) u122 122),Z2791⟩,⟨⟨(R u1 Z809 1),(R Z3944 u76 76),(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1479 u125 125),Z2356,Z2909⟩,⟨⟨Z964,(R Z4026 u76 76),Z964,Z964⟩,(R u65 Z1673 65),Z2511,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3390,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1030 u5 5),Z4049,(R Z1030 u5 5),(R Z1030 u5 5)⟩,Z1744,Z2570⟩,⟨⟨(R u65 Z402 65),Z3668,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u32 Z1181 32),Z4134,(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u7 Z1978 7),Z2704⟩,⟨⟨(R u70 Z668 70),Z3880,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1377,(R u44 Z2236 44),(R u63 Z2817 63)⟩,⟨⟨Z866,Z3966,Z866,Z866⟩,Z1514,(R u63 Z2385 63),(R u57 Z2956 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3496,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u6 Z1063 6),Z4068,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u44 Z1804 44),(R Z2616 u59 59)⟩,⟨⟨(R Z468 u76 76),Z3756,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨(R u57 Z1232 57),Z4153,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z2023,(R Z2751 u125 125)⟩,⟨⟨(R u7 Z706 7),Z3909,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1394 32),(R Z2299 u61 61),(R Z2857 u127 127)⟩,⟨⟨Z898,Z3985,Z898,Z898⟩,(R u63 (R u32 Z1543 32) 63),(R (R Z2434 u107 107) u127 127),Z3198⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3563,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1102 70),Z4086,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1889,Z2652⟩,⟨⟨(R u44 Z531 44),Z3801,(R u44 Z531 44),(R u44 Z531 44)⟩,Z1291,(R u57 Z2081 57),Z2771⟩,⟨⟨(R u32 Z755 32),Z3927,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1456,Z2333,Z2890⟩,⟨⟨Z937,Z4009,Z937,Z937⟩,(R u32 Z1595 32),(R Z2486 u108 108),Z3301⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3613,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1144 71),Z4116,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u70 Z1938 70),Z2674⟩,⟨⟨Z619,Z3841,Z619,Z619⟩,(R Z1321 u122 122),(R u44 Z2175 44),Z2796⟩,⟨⟨(R u65 Z826 65),Z3948,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 Z1483 32),Z2360,(R u57 Z2918 57)⟩,⟨⟨Z977,(R Z4030 u76 76),Z977,Z977⟩,(R u65 Z1685 65),(R u121 Z2523 121),Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3415,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1037,Z4054,Z1037,Z1037⟩,Z1749,Z2579⟩,⟨⟨(R Z417 u105 105),Z3689,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨Z1202,Z4138,Z1202,Z1202⟩,(R u71 Z1993 71),(R Z2721 u61 61)⟩,⟨⟨(R u70 Z676 70),Z3884,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1381 32),(R u44 Z2241 44),(R u63 Z2823 63)⟩,⟨⟨Z875,Z3970,Z875,Z875⟩,Z1526,(R u63 Z2392 63),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3509,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u6 Z1073 6),Z4072,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1857,Z2624⟩,⟨⟨Z474,Z3767,Z474,Z474⟩,⟨(R u121 Z1251 121),Z4158,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z2045,Z2755⟩,⟨⟨(R u71 Z721 71),(R Z3915 u100 100),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1416,Z2304,Z2862⟩,⟨⟨Z911,(R Z3992 u100 100),Z911,Z911⟩,(R u63 Z1547 63),(R u44 Z2442 44),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3569,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u7 Z1113 7),(R (R Z4103 u100 100) u107 107),(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1901 u69 69),Z2656⟩,⟨⟨Z583,Z3816,Z583,Z583⟩,Z1295,(R u44 Z2119 44),Z2782⟩,⟨⟨(R (R Z786 u76 76) u96 96),Z3931,(R (R Z786 u76 76) u96 96),(R (R Z786 u76 76) u96 96)⟩,Z1462,Z2337,Z2896⟩,⟨⟨Z947,(R Z4017 u76 76),Z947,Z947⟩,(R (R u32 Z1612 32) u64 64),(R u57 Z2493 57),(R (R Z3312 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3617,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1152 71),Z4120,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u70 Z1947 70),Z2680⟩,⟨⟨(R Z628 u69 69),Z3860,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1346 u59 59),(R u44 Z2224 44),Z2802⟩,⟨⟨(R u65 Z834 65),Z3952,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1487,Z2365,(R (R (R u57 Z2929 57) u59 59) u61 61)⟩,⟨⟨Z998,(R Z4036 u100 100),Z998,Z998⟩,Z1704,(R u121 Z2531 121),Z3341⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3378,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1003,Z4041,Z1003,Z1003⟩,Z1724,Z2562⟩,⟨⟨(R u1 Z373 1),Z3641,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1163,(R Z4126 u107 107),Z1163,Z1163⟩,(R u7 Z1962 7),Z2691⟩,⟨⟨(R u6 Z647 6),Z3868,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1370 u123 123),(R u44 Z2229 44),Z2807⟩,⟨⟨Z847,(R Z3959 u107 107),Z847,Z847⟩,(R u32 Z1493 32),Z2371,(R u57 Z2949 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3446,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1048,Z4059,Z1048,Z1048⟩,Z1768,(R Z2591 u122 122)⟩,⟨⟨Z437,Z3719,Z437,Z437⟩,⟨Z1216,Z4144,Z1216,Z1216⟩,(R u71 Z2002 71),Z2736⟩,⟨⟨(R u7 Z688 7),Z3902,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1387 32),Z2280,Z2838⟩,⟨⟨Z886,Z3975,Z886,Z886⟩,(R Z1533 u96 96),(R u63 Z2401 63),Z3158⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3517,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u70 Z1089 70),Z4079,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1874 u5 5),(R Z2645 u123 123)⟩,⟨⟨Z490,Z3780,Z490,Z490⟩,⟨(R u121 Z1260 121),Z4165,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u57 Z2067 57),Z2762⟩,⟨⟨(R u71 Z730 71),(R Z3920 u107 107),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1433,(R (R Z2325 u105 105) u125 125),(R Z2883 u64 64)⟩,⟨⟨Z925,Z3999,Z925,Z925⟩,Z1572,Z2464,(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3577,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1124 7),(R Z4108 u100 100),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u6 Z1915 6),Z2661⟩,⟨⟨(R Z601 u5 5),Z3829,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1307,(R u44 Z2130 44),Z2787⟩,⟨⟨(R u1 Z804 1),Z3941,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1476 u125 125),Z2346,Z2906⟩,⟨⟨Z952,(R Z4023 u76 76),Z952,Z952⟩,(R u1 Z1656 1),(R u57 Z2503 57),Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3385,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1022,Z4045,Z1022,Z1022⟩,(R Z1741 u100 100),Z2566⟩,⟨⟨Z391,Z3661,Z391,Z391⟩,⟨(R u32 Z1174 32),(R Z4130 u107 107),(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u7 Z1971 7),(R Z2698 u100 100)⟩,⟨⟨(R u70 Z661 70),Z3876,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1374 u123 123),(R u44 Z2233 44),Z2813⟩,⟨⟨Z858,Z3963,Z858,Z858⟩,Z1500,Z2379,(R u57 Z2953 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3472,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1056 u69 69),(R Z4065 u100 100),(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R (R Z1797 u100 100) u107 107),Z2607⟩,⟨⟨Z454,Z3742,Z454,Z454⟩,⟨(R u57 Z1226 57),Z4149,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z2011,(R Z2747 u125 125)⟩,⟨⟨(R u7 Z697 7),Z3906,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1391,Z2289,(R Z2853 u127 127)⟩,⟨⟨Z895,Z3981,Z895,Z895⟩,(R u32 Z1539 32),(R (R Z2429 u107 107) u127 127),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3524,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1097 70),Z4083,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1883,Z2649⟩,⟨⟨(R (R Z525 u76 76) u107 107),Z3787,(R (R Z525 u76 76) u107 107),(R (R Z525 u76 76) u107 107)⟩,Z1274,(R u57 Z2076 57),Z2767⟩,⟨⟨(R u32 Z745 32),Z3924,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1453 u61 61),Z2329,Z2887⟩,⟨⟨Z931,Z4005,Z931,Z931⟩,(R (R Z1585 u96 96) u127 127),(R Z2483 u108 108),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3593,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1130 7),(R Z4113 u107 107),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1925 6),Z2665⟩,⟨⟨Z613,Z3837,Z613,Z613⟩,(R Z1318 u122 122),(R (R (R Z2167 u105 105) u108 108) u122 122),Z2792⟩,⟨⟨(R u1 Z811 1),Z3945,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1480 u125 125),Z2357,Z2910⟩,⟨⟨Z973,(R Z4027 u76 76),Z973,Z973⟩,(R u65 Z1676 65),(R u121 Z2516 121),Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3408,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1032,(R Z4051 u100 100),Z1032,Z1032⟩,(R Z1745 u100 100),Z2571⟩,⟨⟨(R u65 Z405 65),Z3670,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1190,Z4135,Z1190,Z1190⟩,Z1979,Z2707⟩,⟨⟨(R u70 Z670 70),Z3881,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1378,(R u44 Z2237 44),Z2818⟩,⟨⟨Z868,Z3967,Z868,Z868⟩,Z1516,Z2386,Z3052⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3500,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u6 Z1067 6),Z4069,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u44 Z1810 44),(R Z2618 u59 59)⟩,⟨⟨(R Z469 u76 76),Z3757,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨(R u57 Z1235 57),Z4154,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z2025,(R Z2752 u125 125)⟩,⟨⟨Z709,Z3910,Z709,Z709⟩,Z1403,(R Z2300 u61 61),(R Z2858 u127 127)⟩,⟨⟨Z902,Z3986,Z902,Z902⟩,(R u63 (R u32 Z1544 32) 63),Z2435,Z3199⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3564,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1103 70),Z4087,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1892,Z2653⟩,⟨⟨Z532,Z3803,Z532,Z532⟩,Z1292,(R u57 Z2083 57),Z2776⟩,⟨⟨(R u32 Z758 32),Z3928,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1457,Z2334,Z2891⟩,⟨⟨Z939,Z4011,Z939,Z939⟩,(R (R u32 Z1609 32) u64 64),(R Z2487 u108 108),Z3302⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3614,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1146 71),Z4117,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u70 Z1940 70),Z2675⟩,⟨⟨Z622,Z3854,Z622,Z622⟩,Z1322,(R u44 Z2179 44),Z2797⟩,⟨⟨(R u65 Z828 65),Z3949,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u32 Z1484 32),Z2361,(R u57 Z2926 57)⟩,⟨⟨Z979,Z4032,Z979,Z979⟩,(R Z1687 u105 105),(R u121 Z2525 121),Z3335⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3417,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1039,Z4055,Z1039,Z1039⟩,Z1752,Z2583⟩,⟨⟨Z421,Z3690,Z421,Z421⟩,⟨(R Z1210 u96 96),Z4140,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u71 Z1994 71),(R Z2722 u61 61)⟩,⟨⟨(R u70 Z677 70),Z3886,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1382 32),(R u44 Z2242 44),(R u63 Z2824 63)⟩,⟨⟨Z878,Z3971,Z878,Z878⟩,(R Z1528 u96 96),(R u63 Z2394 63),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3510,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u6 Z1074 6),Z4073,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1860,Z2626⟩,⟨⟨Z477,Z3771,Z477,Z477⟩,⟨(R u121 Z1252 121),Z4159,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z2051,Z2756⟩,⟨⟨(R u71 Z723 71),(R Z3916 u100 100),(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1422 u76 76) u96 96),Z2306,Z2863⟩,⟨⟨Z913,Z3993,Z913,Z913⟩,(R u63 Z1549 63),(R u44 Z2446 44),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3570,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u7 Z1116 7),(R Z4104 u100 100),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1902 u69 69),Z2657⟩,⟨⟨Z587,Z3823,Z587,Z587⟩,Z1297,(R u44 Z2121 44),Z2783⟩,⟨⟨(R (R Z791 u76 76) u96 96),Z3932,(R (R Z791 u76 76) u96 96),(R (R Z791 u76 76) u96 96)⟩,Z1465,Z2339,Z2897⟩,⟨⟨Z948,(R Z4018 u76 76),Z948,Z948⟩,(R (R u32 Z1613 32) u64 64),(R u57 Z2496 57),(R (R Z3314 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3619,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1153 71),Z4121,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1949 70),Z2682⟩,⟨⟨Z633,Z3861,Z633,Z633⟩,(R Z1347 u59 59),(R u44 Z2225 44),Z2803⟩,⟨⟨(R u65 Z835 65),(R Z3955 u100 100),(R u65 Z835 65),(R u65 Z835 65)⟩,Z1488,Z2366,(R u121 Z2943 121)⟩,⟨⟨Z999,Z4037,Z999,Z999⟩,Z1705,(R u121 Z2532 121),Z3372⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1866923 ok1866923)
