import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s1835613 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3473779) (lf 286739) (lf 286739)) (lf 129205167022243) (lf 99135754527527676485861384) (lf 128108608659625)) (node (node (lf 1252017190694215698) (lf 123157516910646) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 1482915) (lf 16040714439) (lf 140203773485263)) (node (lf 6375612447) (lf 12819325083) (lf 122610379350171) (lf 3547567)) (node (lf 125905692598437) (lf 1581121) (lf 15101321433) (lf 3408193))) (node (node (node (lf 147339658756124) (lf 3473791) (lf 147339658756124) (lf 147339658756124)) (lf 11611234469) (lf 58829979623499) (lf 131407546245323)) (node (node (lf 119307817394313) (lf 116561118134336) (lf 119307817394313) (lf 119307817394313)) (lf 12148056213) (lf 123159329734856) (lf 974947)) (node (lf 8191210140627843104918) (lf 4362575901) (lf 53332555767837) (lf 3227925)) (node (lf 100617059377319) (lf 6644392003) (lf 7181459491) (lf 3195211))) (node (node (node (lf 5570207763) (lf 139648178307096) (lf 5570207763) (lf 5570207763)) (lf 7449468971) (lf 5436448843) (lf 7315742797)) (node (node (lf 120409073885339) (lf 1736788) (lf 120409073885339) (lf 120409073885339)) (lf 31339772813337) (lf 121510599237829) (lf 208914457788476)) (node (lf 864779649745649816) (lf 69823350956091) (lf 1008927826794610844) (lf 3309861)) (node (lf 57728185999397) (lf 117111478853827) (lf 129757741613220) (lf 3375457))) (node (node (node (lf 46732801155093) (lf 105565196386356) (lf 46732801155093) (lf 46732801155093)) (lf 4362477615) (lf 15906611405) (lf 8523735147)) (node (node (lf 6241624093) (lf 128657491050586) (lf 6241624093) (lf 6241624093)) (lf 12416622761) (lf 123709622493337) (lf 2089185)) (node (lf 1351717) (lf 106115691372719) (lf 1008928926708908190) (lf 3506485)) (node (lf 8560118009301034123428) (lf 1468216364308684866) (lf 127558852591782) (lf 3457383)))) (node (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (lf 1053944579064422562) (lf 119310502125705) (lf 15638241481)) (node (node (lf 100066162565266) (lf 139650191573046) (lf 100066162565266) (lf 100066162565266)) (lf 1499283) (lf 53331750412361) (lf 1144045712696983758)) (node (lf 4228112407) (lf 1548349) (lf 999920078253801626) (lf 3195149)) (node (lf 1026919682362613922) (lf 11806208975238779502624) (lf 15101305041) (lf 3522881))) (node (node (node (lf 13691617436) (lf 98966247473176) (lf 13691617436) (lf 13691617436)) (lf 15906250925) (lf 12175328513094859710530) (lf 130857723322570)) (node (node (lf 7969822186296669536392) (lf 125357211287616) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 65425170161703) (lf 6107586627) (lf 8523800679)) (node (lf 53330676293663) (lf 106115557187757) (lf 6241820701) (lf 3424537)) (node (lf 127005875298467) (lf 111063963566275) (lf 13134568226422340206660) (lf 3375445))) (node (node (node (lf 10403094675) (lf 105564391079976) (lf 10403094675) (lf 10403094675)) (lf 11879702695) (lf 6241787981) (lf 893005)) (node (node (lf 837756402579759250) (lf 126458065109076) (lf 837756402579759250) (lf 837756402579759250)) (lf 35737953542185) (lf 120960776315028) (lf 69826975227999)) (node (lf 1008911880453062808) (lf 69823350956079) (lf 53332690034719) (lf 3457321)) (node (lf 89464347826477860678565896) (lf 125908377182403) (lf 65428391780423) (lf 3490145))) (node (node (node (lf 99516071190675) (lf 119858847760436) (lf 99516071190675) (lf 99516071190675)) (lf 4362477609) (lf 5302214727) (lf 7449927759)) (node (node (lf 12684861595) (lf 128657893703776) (lf 12684861595) (lf 12684861595)) (lf 12416524441) (lf 15101272265) (lf 3162371)) (node (lf 55528357437477) (lf 140200686117023) (lf 53332690051161) (lf 3424567)) (node (lf 8560118009301034107016) (lf 127007486173379) (lf 7047274597) (lf 3457387)))) (node (node (node (node (lf 40134926082057) (lf 3441021) (lf 40134926082057) (lf 40134926082057)) (lf 7315234859) (lf 128106595131529) (lf 1049465172316979368)) (node (node (lf 84628054252200188107210760) (lf 1523770) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1482805) (lf 5436448841) (lf 1144045712428351662)) (node (lf 12819112095) (lf 33539064504349) (lf 53332555817045) (lf 3326221)) (node (lf 56627600613411) (lf 7121298999747529801888) (lf 6913040483) (lf 3342661))) (node (node (node (lf 148439304618014) (lf 109961363914776) (lf 148439304618014) (lf 148439304618014)) (lf 8707709976289488486564) (lf 129206375243971) (lf 130857655943338)) (node (node (lf 50031738724379) (lf 116561655005256) (lf 50031738724379) (lf 50031738724379)) (lf 11437512784544503480342) (lf 48933972369477) (lf 1908921)) (node (lf 10625612834976808796184) (lf 864795044787683500) (lf 123709890977949) (lf 3244315)) (node (lf 1035927981128999074) (lf 55531042021443) (lf 13134568226422339960868) (lf 3490133))) (node (node (node (lf 1269907) (lf 119858042454056) (lf 1269907) (lf 1269907)) (lf 12819226795) (lf 13758980293) (lf 130307900350637)) (node (node (lf 2214830107) (lf 1835104) (lf 2214830107) (lf 2214830107)) (lf 11511056563710617518104) (lf 1777753) (lf 1720444884563509310)) (node (lf 6644080675) (lf 69823216705567) (lf 69825364451359) (lf 3244331)) (node (lf 101716705222823) (lf 125908377247941) (lf 108202919607636519910162470) (lf 3375461))) (node (node (node (lf 99516339658901) (lf 128654940913716) (lf 99516339658901) (lf 99516339658901)) (lf 106114751783081) (lf 7449862223) (lf 69826438324327)) (node (node (lf 12684861589) (lf 139653278580836) (lf 12684861589) (lf 12684861589)) (lf 1414164371881812010) (lf 1794139) (lf 3227907)) (node (lf 10773348923201055662114) (lf 140200551833775) (lf 53332689952801) (lf 3391803)) (node (lf 10994520702001000833058) (lf 126457663250626) (lf 7047274537) (lf 3408241)))) (node (node (node (node (lf 13423149193) (lf 3359103) (lf 13423149193) (lf 13423149193)) (lf 4094009381) (lf 8560262142083443769480) (lf 61030076801067)) (node (node (lf 119309428007063) (lf 126456320278586) (lf 119309428007063) (lf 119309428007063)) (lf 1387141674136010772) (lf 123709085573321) (lf 1657385143260479536)) (node (lf 14966579355) (lf 35738221977645) (lf 6241869901) (lf 3260687)) (node (lf 10846928735012546469922) (lf 5570601027) (lf 7181492323) (lf 3424585))) (node (node (node (lf 13825851550) (lf 123155503644696) (lf 13825851550) (lf 13825851550)) (lf 4228259887) (lf 129207314800843) (lf 7315742797)) (node (node (lf 10404368998033204142098) (lf 125357748158536) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 855785096552431766) (lf 12544200349672429731908) (lf 7315628093)) (node (lf 123705863954585) (lf 1564735) (lf 123709890928797) (lf 3277089)) (node (lf 31338833174565) (lf 55531042086981) (lf 130307497435301) (lf 3391835))) (node (node (node (lf 46731190509587) (lf 128654135607336) (lf 46731190509587) (lf 46731190509587)) (lf 16040583343) (lf 14832771277) (lf 1067481769849749676)) (node (node (lf 2214830101) (lf 2080894) (lf 2214830101) (lf 2214830101)) (lf 12416639145) (lf 53332287234073) (lf 17114718399)) (node (lf 1351843) (lf 96114251527134608856825886) (lf 123710025195679) (lf 3375413)) (node (lf 128104984289445) (lf 1026937276964839618) (lf 131407277777063) (lf 3539301))) (node (node (node (lf 810733705035423890) (lf 109963377180726) (lf 810733705035423890) (lf 810733705035423890)) (lf 105564995961000) (lf 13893198023) (lf 110621361574202983892762670)) (node (lf 1302559) (lf 105016045559963) (lf 52232909840411) (lf 3350935)) (node (lf 99517413499043) (lf 9371810785588751548574) (lf 12986944728738600452128) (lf 3277119)) (node (lf 129204227498147) (lf 44535120437257) (lf 57731139051561) (lf 3506545))))) (node (node (node (node (node (lf 548883) (lf 3252619) (lf 548883) (lf 548883)) (lf 837765199746654370) (lf 119310502125765) (lf 15638257865)) (node (node (lf 100615985504407) (lf 125356540198966) (lf 100615985504407) (lf 100615985504407)) (lf 1482899) (lf 16040845519) (lf 140203773485231)) (node (lf 2080595991) (lf 105015911211163) (lf 122610245001371) (lf 3383707)) (node (lf 125906229469349) (lf 35738356260921) (lf 15101321377) (lf 3440961))) (node (node (node (lf 1417373) (lf 3506559) (lf 1417373) (lf 1417373)) (lf 12684992683) (lf 58829979639883) (lf 131407546245291)) (node (node (lf 6789122479188201341064) (lf 1572928) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101716973625493) (lf 6107603027) (lf 974931)) (node (lf 1318945) (lf 4094074925) (lf 6510321741) (lf 3277077)) (node (lf 127005338443943) (lf 13356277955) (lf 106993846205060452603936802) (lf 3244363))) (node (node (node (lf 1812127763) (lf 98967321215016) (lf 1812127763) (lf 1812127763)) (lf 4228243495) (lf 5167996997) (lf 7315742765)) (node (node (lf 120407194820755) (lf 119860995244116) (lf 120407194820755) (lf 120407194820755)) (lf 35737953558569) (lf 119311307415701) (lf 208914457788476)) (node (lf 1008894837821505688) (lf 35738356211759) (lf 1826911) (lf 3162407)) (node (lf 89464347826477860678582308) (lf 125907571876035) (lf 1062977070777794724) (lf 3408225))) (node (node (node (lf 46732801187861) (lf 109963242962996) (lf 46732801187861) (lf 46732801187861)) (lf 35737416605737) (lf 8707854109071898132676) (lf 7449960527)) (node (node (lf 85837127663781805736280084) (lf 139652607492186) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12416622745) (lf 14564368585) (lf 2089153)) (node (lf 29139809902627) (lf 106115691372703) (lf 1144037465621479582) (lf 3522869)) (node (lf 8560081976655523119240) (lf 1468229558850871362) (lf 1071984270166769830) (lf 3359083)))) (node (node (node (node (lf 1597603) (lf 3375485) (lf 1597603) (lf 1597603)) (lf 1417261) (lf 128107132035269) (lf 15638241449)) (node (node (lf 1253401) (lf 105565599039546) (lf 1253401) (lf 1253401)) (lf 1532067) (lf 5436465225) (lf 1144045712696983726)) (node (lf 6375858207) (lf 35738222026805) (lf 120960977551514) (lf 3244301)) (node (lf 1026919682631049378) (lf 11806208975238511067168) (lf 123709890896033) (lf 3547567))) (node (node (node (lf 385055) (lf 100065759117336) (lf 385055) (lf 385055)) (lf 12684992677) (lf 113813212455107) (lf 130857723322538)) (node (node (lf 7969822190145161576584) (lf 126456722931776) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11437512784544570728486) (lf 6107586579) (lf 8523800631)) (node (lf 35736342732825) (lf 106115557187741) (lf 105180088500219139439820828) (lf 3490073)) (node (lf 127005875364007) (lf 1613893) (lf 13134568226422340206628) (lf 3391829))) (node (node (node (lf 1220755) (lf 109962437656616) (lf 1220755) (lf 1220755)) (lf 12819243183) (lf 6241755205) (lf 892973)) (node (node (lf 981871590655615122) (lf 128657088397396) (lf 981871590655615122) (lf 981871590655615122)) (lf 35737953542169) (lf 118761551593620) (lf 69826438225983)) (node (lf 1335331) (lf 69823350956063) (lf 69825498701903) (lf 3506473)) (node (lf 97318121824421) (lf 117111747322053) (lf 61029808136231) (lf 3514795))) (node (node (node (lf 117108257235091) (lf 123157382692916) (lf 117108257235091) (lf 117108257235091)) (lf 11215908654132681343016) (lf 7449731147) (lf 7449927727)) (node (node (lf 14832345243) (lf 139653010145376) (lf 14832345243) (lf 14832345243)) (lf 7084382990303170461848) (lf 15101272217) (lf 3187075)) (node (lf 55528894308389) (lf 140200551866551) (lf 53332690051153) (lf 3473719)) (node (lf 1400875) (lf 113263121064130) (lf 57731273498697) (lf 3285391)))) (node (node (node (node (lf 145140366901257) (lf 3473789) (lf 145140366901257) (lf 145140366901257)) (lf 3288703013) (lf 8560262142083443769540) (lf 1925227)) (node (node (lf 84628054252200188107194376) (lf 119859250413626) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1387141674337476644) (lf 6510223437) (lf 7449944145)) (node (lf 14966595743) (lf 4094124085) (lf 6510321755) (lf 3162383)) (node (lf 56628540153895) (lf 1597507) (lf 7181475939) (lf 3227975))) (node (node (node (lf 1433759) (lf 116558433779736) (lf 1433759) (lf 1433759)) (lf 1433647) (lf 129207314784459) (lf 1941613)) (node (node (lf 50031738740763) (lf 1638472) (lf 50031738740763) (lf 50031738740763)) (lf 12416639143) (lf 48933972369429) (lf 1777849)) (node (lf 106113677910173) (lf 864795044787683484) (lf 121510733455565) (lf 3277083)) (node (lf 1035927981531652258) (lf 46734412161093) (lf 130307766132933) (lf 3178841))) (node (node (node (lf 1220629) (lf 123156577386536) (lf 1220629) (lf 1220629)) (lf 16040452267) (lf 14832738507) (lf 130307833233612)) (node (node (lf 1946378261) (lf 1867876) (lf 1946378261) (lf 1946378261)) (lf 12416639157) (lf 53332287332425) (lf 1720444884026638398)) (node (lf 6644129827) (lf 69823216672815) (lf 12913153249393756454942) (lf 3260715)) (node (lf 97318121824393) (lf 954875284611965122) (lf 108203214782563847118569510) (lf 3391845))) (node (node (node (lf 117108525703317) (lf 139650057355316) (lf 117108525703317) (lf 117108525703317)) (lf 106114751766697) (lf 14027448523) (lf 61030076833871)) (node (node (lf 14832345237) (lf 128658296356966) (lf 14832345237) (lf 14832345237)) (lf 1414164371881811994) (lf 52233044189259) (lf 3260675)) (node (lf 10773348927599370608674) (lf 140200551833759) (lf 53332287299617) (lf 3440955)) (node (lf 10994736874783114616866) (lf 1646665) (lf 57731273269289) (lf 3441009)))) (node (node (node (node (lf 368669) (lf 3383707) (lf 368669) (lf 368669)) (lf 7315234853) (lf 8560262142083443753096) (lf 13355938164705535475786)) (node (node (lf 101715094446217) (lf 128655343566906) (lf 101715094446217) (lf 101715094446217)) (lf 11363464596172608667668) (lf 114912791199944) (lf 1657385143260282928)) (node (lf 12819095703) (lf 35738221977629) (lf 6241869853) (lf 3293455)) (node (lf 10847144907794660253730) (lf 6644342851) (lf 6913024067) (lf 3457353))) (node (node (node (lf 1204243) (lf 125354526933016) (lf 1204243) (lf 1204243)) (lf 7449485359) (lf 129207314768067) (lf 7315742821)) (node (node (lf 102815008792731) (lf 126457259802696) (lf 102815008792731) (lf 102815008792731)) (lf 1515577) (lf 12544200349672429731860) (lf 25502253148)) (node (lf 106113677893785) (lf 35738356244535) (lf 1008927827197329612) (lf 3178789)) (node (lf 31339370061863) (lf 11953868503918762827842) (lf 129757943210180) (lf 3277149))) (node (node (node (lf 46732801122323) (lf 139649252048936) (lf 46732801122323) (lf 46732801122323)) (lf 8781505959783715651750) (lf 15906513101) (lf 130307430383788)) (node (node (lf 4093911069) (lf 123159932829786) (lf 4093911069) (lf 4093911069)) (lf 12416639129) (lf 1549287205720621080) (lf 17114587327)) (node (lf 11476983971) (lf 106115691405487) (lf 140202699612367) (lf 3391797)) (node (lf 101716168319113) (lf 1026937276964864197) (lf 131407143297191) (lf 3359079))) (node (node (node (lf 954848893111279762) (lf 116560447045686) (lf 954848893111279762) (lf 954848893111279762)) (lf 105564995944616) (lf 14966972619) (lf 140203773485287)) (node (lf 2214846491) (lf 12685107371) (lf 12765570287955625001034) (lf 3449251)) (node (lf 125905692565667) (lf 9371810785588751483038) (lf 12986944728738332016672) (lf 3309887)) (node (lf 129205167038635) (lf 99135754527527676485877828) (lf 7047028777) (lf 3359091))))) (node (node (node (node (node (lf 141841429446674) (lf 3449251) (lf 141841429446674) (lf 141841429446674)) (lf 1053937981860438178) (lf 128106595147973) (lf 15638257833)) (node (node (lf 86871620378770) (lf 126456051843126) (lf 86871620378770) (lf 86871620378770)) (lf 1532087) (lf 8781650092566125297862) (lf 140203773452495)) (node (lf 4228112411) (lf 12550758555) (lf 122060556427466) (lf 3227913)) (node (lf 125906229502117) (lf 11806208975238779568176) (lf 15101305049) (lf 3473729))) (node (node (node (lf 1679517) (lf 3539327) (lf 1679517) (lf 1679517)) (lf 15906218155) (lf 58829979607107) (lf 130307900137643)) (node (node (lf 7969714099905612644488) (lf 119859653066816) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 846777897163456660) (lf 5704933443) (lf 811091)) (node (lf 35736342749209) (lf 4094074909) (lf 6510321693) (lf 3211543)) (node (lf 127005875314855) (lf 13624713411) (lf 1876069) (lf 3178833))) (node (node (node (lf 5570256915) (lf 100066832859176) (lf 5570256915) (lf 5570256915)) (lf 7449600047) (lf 7315497035) (lf 893029)) (node (node (lf 120409073901723) (lf 123159530176596) (lf 120409073901723) (lf 120409073901723)) (lf 35737953558553) (lf 121510330671253) (lf 208914457788476)) (node (lf 1008911880453079196) (lf 35738356211743) (lf 53332690034767) (lf 3227943)) (node (lf 89464347790445215167578120) (lf 117111747289283) (lf 1892455) (lf 3440993))) (node (node (node (lf 10182981046451145187346) (lf 116560312827956) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 3288703017) (lf 6376005711) (lf 7449960495)) (node (node (lf 10805813403) (lf 125359358771296) (lf 10805813403) (lf 10805813403)) (lf 12953526441) (lf 119311307448473) (lf 1843393)) (node (lf 55528894275619) (lf 140200686117047) (lf 1144037465621381278) (lf 3359031)) (node (lf 8560118005452542083208) (lf 127007083520195) (lf 130857387475110) (lf 3391851)))) (node (node (node (node (lf 13020446866) (lf 3391869) (lf 13020446866) (lf 13020446866)) (lf 3288703019) (lf 128107668906181) (lf 128108474212521)) (node (node (lf 18143619768341) (lf 109963645616186) (lf 18143619768341) (lf 18143619768341)) (lf 1532051) (lf 6510223439) (lf 1076488969238724782)) (node (lf 10805829787) (lf 4362575931) (lf 122060489179290) (lf 3260685)) (node (lf 1368103) (lf 11806208974138999439392) (lf 15101304993) (lf 3178821))) (node (node (node (lf 647199) (lf 102264782405656) (lf 647199) (lf 647199)) (lf 15906218149) (lf 120410416455883) (lf 1071986469458493610)) (node (node (lf 7969822190145161560200) (lf 128655746220096) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11437512784544570728470) (lf 12470404363979179180050) (lf 7986798647)) (node (lf 53330676293661) (lf 106115557138605) (lf 123709890978005) (lf 3162395)) (node (lf 819750800968704162) (lf 46734143692867) (lf 13134550210374361710628) (lf 3424597))) (node (node (node (lf 10403111059) (lf 116559507521576) (lf 10403111059) (lf 10403111059)) (lf 16040468655) (lf 7315628109) (lf 7315693613)) (node (node (lf 981886983818403986) (lf 139652204838996) (lf 981886983818403986) (lf 981886983818403986)) (lf 31339638497305) (lf 120960574849172) (lf 1720444884563640414)) (node (lf 2617548835) (lf 69823216705591) (lf 69825498701855) (lf 3162411)) (node (lf 101716168335525) (lf 125907840344261) (lf 108203214782563847118798918) (lf 3539297))) (node (node (node (lf 117108525670547) (lf 125356405981236) (lf 117108525670547) (lf 117108525670547)) (lf 97318524526761) (lf 6375989319) (lf 8523735119)) (node (node (lf 10805813397) (lf 126459138850916) (lf 10805813397) (lf 10805813397)) (lf 1531963) (lf 14564270233) (lf 3195139)) (node (lf 55528894341157) (lf 140200551866543) (lf 53332690018385) (lf 3178809)) (node (lf 32438613270563) (lf 126457260597442) (lf 57731273498665) (lf 3342703)))) (node (node (node (node (lf 11275534473) (lf 3506557) (lf 11275534473) (lf 11275534473)) (lf 4094042157) (lf 8560226109437932765320) (lf 59930565173291)) (node (node (lf 101715094462613) (lf 123157785346106) (lf 101715094462613) (lf 101715094462613)) (lf 1387141674337476628) (lf 6510223433) (lf 7449747505)) (node (lf 10671579287) (lf 4094124077) (lf 53332555816989) (lf 3211535)) (node (lf 56628540137507) (lf 4765294659) (lf 6778806339) (lf 3342663))) (node (node (node (lf 1695903) (lf 1245208) (lf 1695903) (lf 1695903)) (lf 3288719403) (lf 120410416439491) (lf 7315742821)) (node (node (lf 50031738707987) (lf 119860189937736) (lf 50031738707987) (lf 50031738707987)) (lf 105015777091751) (lf 51132995624981) (lf 15638143161)) (node (lf 123705863954589) (lf 864795044787617948) (lf 121510733455517) (lf 3490077)) (node (lf 1384489) (lf 55530505183301) (lf 130307766132901) (lf 3277145))) (node (node (node (lf 29138736029715) (lf 125355600674856) (lf 29138736029715) (lf 29138736029715)) (lf 12819226791) (lf 15906480331) (lf 130307833233580)) (node (node (lf 4093878299) (lf 1884262) (lf 4093878299) (lf 4093878299)) (lf 106115288719529) (lf 53332287332377) (lf 14093884494345342271550)) (node (lf 11208532131) (lf 69823216672799) (lf 123710025195727) (lf 3309867)) (node (lf 101716168335497) (lf 1026932878649893058) (lf 108203214782563297027211302) (lf 3424613))) (node (node (node (lf 117110136316053) (lf 102266795671606) (lf 117110136316053) (lf 117110136316053)) (lf 97318457409704) (lf 14027448519) (lf 69826438324303)) (node (node (lf 14832607389) (lf 139653412798566) (lf 14832607389) (lf 14832607389)) (lf 1414163272302936090) (lf 52233044189211) (lf 3293443)) (node (lf 99517145063587) (lf 7084410014100092207262) (lf 12986944728738600517712) (lf 3506491)) (node (lf 102816082665643) (lf 44535120453701) (lf 7047258185) (lf 3457393)))) (node (node (node (node (lf 630813) (lf 3408255) (lf 630813) (lf 630813)) (lf 7315365933) (lf 1663051) (lf 13355938164705535475754)) (node (node (lf 119307280490633) (lf 139650460008506) (lf 119307280490633) (lf 119307280490633)) (lf 12416622757) (lf 123159329751244) (lf 1657385142991847472)) (node (lf 14966579351) (lf 4362575925) (lf 53332555767885) (lf 3326223)) (node (lf 10847144912193109418018) (lf 5033746499) (lf 6913024035) (lf 3490121))) (node (node (node (lf 1543675923) (lf 126454038577176) (lf 1543675923) (lf 1543675923)) (lf 3154468903) (lf 981897982156300482) (lf 59930565189709)) (node (node (lf 120407194837147) (lf 128656283091016) (lf 120407194837147) (lf 120407194837147)) (lf 35737953558581) (lf 12544200348022960848916) (lf 25502253116)) (node (lf 123705863938201) (lf 35738356244527) (lf 1008927827197329564) (lf 3195173)) (node (lf 31339370061861) (lf 11953940561512800755778) (lf 129757943210148) (lf 3318163))) (node (node (node (lf 29139004497941) (lf 100067638165556) (lf 29139004497941) (lf 29139004497941)) (lf 1450033) (lf 14832738501) (lf 1957999)) (node (node (lf 6241394717) (lf 125358956118106) (lf 6241394717) (lf 6241394717)) (lf 106115288703145) (lf 123709622493385) (lf 140203773386943)) (node (lf 1368227) (lf 106115691405471) (lf 140202699612319) (lf 3424565)) (node (lf 128105521160357) (lf 1630279) (lf 130857454854342) (lf 3408231))) (node (node (node (lf 954862087519248530) (lf 1490998) (lf 954862087519248530) (lf 954862087519248530)) (lf 1499317) (lf 16040714443) (lf 131407411994831)) (node (lf 2214846487) (lf 12685107355) (lf 12765570287955625000986) (lf 3482023)) (node (lf 125906229436579) (lf 9371810785588483047582) (lf 12986944727638820388896) (lf 3350935)) (node (lf 129204361715875) (lf 99135754527523827993837576) (lf 15638257893) (lf 3391859))))) (node (node (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (lf 1053944578930204834) (lf 110514274869385) (lf 128108608430249)) (node (node (lf 100065759912082) (lf 128655075131446) (lf 100065759912082) (lf 100065759912082)) (lf 1499299) (lf 1712209) (lf 140203773452463)) (node (lf 6375596059) (lf 855787295844155546) (lf 122060556427418) (lf 3178765)) (node (lf 810742502202319010) (lf 11806208975238779568160) (lf 123709890961569) (lf 3506497))) (node (node (node (lf 1679533) (lf 92369177608216) (lf 1679533) (lf 1679533)) (lf 11879686309) (lf 12175256455500821782594) (lf 131407411765419)) (node (node (lf 7969822190145161576596) (lf 123158187999296) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1499191) (lf 5704933395) (lf 203417570787410)) (node (lf 53328528793625) (lf 106115557187765) (lf 6241820749) (lf 3227927)) (node (lf 127005338427555) (lf 13624729795) (lf 59930162274341) (lf 3342675))) (node (node (node (lf 10134659219) (lf 102265856147496) (lf 10134659219) (lf 10134659219)) (lf 11879702699) (lf 5436448837) (lf 7315693645)) (node (node (lf 120409073868947) (lf 125358553464916) (lf 120409073868947) (lf 120409073868947)) (lf 31339772715033) (lf 120960776315076) (lf 2089087)) (node (lf 1008911880453079192) (lf 69823350956087) (lf 69825498701915) (lf 3424553)) (node (lf 89464347826477860678582280) (lf 125907840311491) (lf 61029942616163) (lf 3473761))) (node (node (node (lf 10182981059645553156114) (lf 1474612) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 4362477613) (lf 7449747535) (lf 8523735143)) (node (node (lf 10537361557) (lf 126458870415456) (lf 10537361557) (lf 10537361557)) (lf 12953526425) (lf 14564368537) (lf 17047486656)) (node (lf 29140078370853) (lf 140200686117039) (lf 1843297) (lf 3408183)) (node (lf 8560118009301034123400) (lf 127007486189767) (lf 1908841) (lf 3441003)))) (node (node (node (node (lf 1122313) (lf 3416479) (lf 1122313) (lf 1122313)) (lf 3020251173) (lf 119310502109321) (lf 15638012073)) (node (node (lf 48929945346069) (lf 116560715481146) (lf 48929945346069) (lf 48929945346069)) (lf 837769598329962642) (lf 53331750395977) (lf 1144045712696787118)) (node (lf 10805829783) (lf 33539064504365) (lf 1810525) (lf 3293453)) (node (lf 30239321546787) (lf 12953559217) (lf 8302034753247350751392) (lf 3195205))) (node (node (node (lf 647215) (lf 105563317338136) (lf 647215) (lf 647215)) (lf 15906349229) (lf 120410282221763) (lf 129758144315562)) (node (node (lf 1269787) (lf 139650862661696) (lf 1269787) (lf 1269787)) (lf 11437512781245968597014) (lf 1744981) (lf 1908953)) (node (lf 53330676293657) (lf 106115557138589) (lf 123709890977997) (lf 3195163)) (node (lf 1035923583082487970) (lf 55530505150531) (lf 13134568224772871192612) (lf 3473749))) (node (node (node (lf 1237139) (lf 1376296) (lf 1237139) (lf 1237139)) (lf 11745452199) (lf 14027432139) (lf 130307900350669)) (node (node (lf 1286173) (lf 1785946) (lf 1286173) (lf 1286173)) (lf 35737953443865) (lf 990910679573102740) (lf 1720444884563640382)) (node (lf 2885984291) (lf 69823216705583) (lf 69825364451407) (lf 3195179)) (node (lf 128104447402149) (lf 125908377215173) (lf 108203214782563847118798886) (lf 3228003))) (node (node (node (lf 117110136283283) (lf 126455917625396) (lf 117110136283283) (lf 117110136283283)) (lf 106114751783085) (lf 7449731143) (lf 8523735087)) (node (node (lf 14832378013) (lf 128658162139236) (lf 14832378013) (lf 14832378013)) (lf 34638710399019) (lf 1008925627771322520) (lf 3219847)) (node (lf 10773132750418941878306) (lf 140200551866527) (lf 53332690018337) (lf 3359035)) (node (lf 58827831894059) (lf 126457663258823) (lf 7047274569) (lf 3375473)))) (node (node (node (node (lf 13423018121) (lf 3539325) (lf 13423018121) (lf 13423018121)) (lf 7315267629) (lf 8560262138234951729288) (lf 61030076801099)) (node (node (lf 119307280507017) (lf 125356808634426) (lf 119307280507017) (lf 119307280507017)) (lf 1387139475112755220) (lf 12396644407632502292552) (lf 1657385143260479568)) (node (lf 12819095707) (lf 4094124061) (lf 6241869909) (lf 3244303)) (node (lf 56628540203047) (lf 5033730115) (lf 6778806307) (lf 3408201))) (node (node (node (lf 1695919) (lf 119856968712216) (lf 1695919) (lf 1695919)) (lf 3288719399) (lf 129206509461699) (lf 893035)) (node (node (lf 10404224882845128286226) (lf 123158724870216) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12819292327) (lf 46734814781461) (lf 15571026104)) (node (lf 106113677910169) (lf 864795044384964764) (lf 123709890928845) (lf 3178785)) (node (lf 26940786663461) (lf 55531042054213) (lf 128108474179749) (lf 3359067))) (node (node (node (lf 46730922074131) (lf 126455112319016) (lf 46730922074131) (lf 46730922074131)) (lf 16040452263) (lf 14027432133) (lf 130307833036972)) (node (node (lf 6241361947) (lf 1917034) (lf 6241361947) (lf 6241361947)) (lf 12953526455) (lf 48933972287513) (lf 17114718431)) (node (lf 11476967587) (lf 96111964126363120197550110) (lf 140202833862875) (lf 3211569)) (node (lf 97318121808009) (lf 1026937276696404162) (lf 131407277777095) (lf 3457381))) (node (node (node (lf 117110136348821) (lf 105565330604086) (lf 117110136348821) (lf 117110136348821)) (lf 105564995961004) (lf 16040730831) (lf 69826438291535)) (node (node (lf 8117414157133615939732) (lf 139653681234026) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12819341499) (lf 52232909905995) (lf 3326211)) (node (lf 125905424130211) (lf 9371810785588751548590) (lf 12986944728738600517664) (lf 3522875)) (node (lf 129204361732267) (lf 48933703852101) (lf 7047258153) (lf 3482023)))) (node (node (node (node (lf 630829) (lf 3441023) (lf 630829) (lf 630829)) (lf 11879686315) (lf 58829040083011) (lf 13355938164705535279146)) (node (node (lf 119309428007061) (lf 109964048269376) (lf 119309428007061) (lf 119309428007061)) (lf 12416622741) (lf 123159329751240) (lf 1657384043480219696)) (node (lf 14966841503) (lf 4362575917) (lf 6510321749) (lf 3178773)) (node (lf 127004935774371) (lf 5570617411) (lf 7181459523) (lf 3162443))) (node (node (node (lf 1812111379) (lf 128653061865496) (lf 1812111379) (lf 1812111379)) (lf 4228243499) (lf 1053955576194228418) (lf 59930565189677)) (node (node (lf 120407060603027) (lf 139651399532616) (lf 120407060603027) (lf 120407060603027)) (lf 31339772813353) (lf 12544200349672429617172) (lf 25502122044)) (node (lf 123708011454617) (lf 35738356244511) (lf 1008927827197264028) (lf 3227941)) (node (lf 31338833158153) (lf 112713432342723) (lf 127558718357668) (lf 3342687))) (node (node (node (lf 46731190542357) (lf 102266661453876) (lf 46731190542357) (lf 46731190542357)) (lf 3288719401) (lf 15906480325) (lf 7449960551)) (node (node (lf 6241361941) (lf 126458467762266) (lf 6241361941) (lf 6241361941)) (lf 12953526453) (lf 15101272277) (lf 140203706269886)) (node (lf 1400995) (lf 140200686117051) (lf 1144037465621479630) (lf 3473717)) (node (lf 128104447385737) (lf 56630151028807) (lf 130857454854310) (lf 3424615))) (node (node (node (lf 1237015) (lf 119858981978166) (lf 1237015) (lf 1237015)) (lf 1532085) (lf 14966972615) (lf 131407411994799)) (node (lf 4228128799) (lf 12819325099) (lf 122610379350219) (lf 3514795)) (node (lf 99517413531813) (lf 9371806279240076607646) (lf 15101321437) (lf 3375425)) (node (lf 129205167055019) (lf 99135754527527676485877768) (lf 128108608659657) (lf 3424627))))))
set_option maxRecDepth 524288 in
private def p1835613 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c2640787e48ceb072c2ef4643951619d4018871510121c2454486430c820082546c64f0c5211442dd47138e2600c2545c525064a1afa544c6bd0d760c94191852300412a1e1aa8a858a9a1b42541c05d064a0a52387c0210f7a1c3a540c6370d7929fe28988c28feb1fd43fb87c694db29b434b46ed8dda0012377c26b00421bbc3ab478f90121e3a53ec635119529ee02480e700f929e60ab818a94ef206434c4a758a261aea3bcc6ad032a16742e743598cd219ac018877906b129ce33886cc94e318dc4654143821a03940a14a158a1e289a3edca150fb529be34c8a6d8d7a19564c087f08ca7194c013865494d7164435486670b9d29a62fb89f294cf0d341794a6592221b3c50bc34110ed0de643e86ab11b10dde1bc803306ed036e40887c50a4a1afc06d857683bb285c48841db83ba076c20d4a63892a197c2f786370d2d298644d830d1159297e161833b05551f5e25184d30fad1ff63fe86a694bb134c25189f094ab05ac52a8a0694b7002452cc00b051d295e2c8859311e51c4e403871294ab25cc1494a53874a10fa4c8c5cd132216a2528c63b0d75293e134869e949b17a42d442a3854616fa525c645076e292635d899d09711eb640287ac948f17d435d89030b551f5640287d48e5320143944a4585d61ada521ca35057a290a4cdc6451336286c35d4799900a1e62521c8110ed20ab2520c051019128fe2c8864512412036407880c947b28cc3c24a3b8ff21b3251cc65d0d9d28de2fe85de901b203435d4a35863a1afa519c7f70fe928c624a83fa945f060c30085be945b0d043674a2b8c6a28a62c985aa8e2f1c5c01847c98f961f22513c6370d7528963c083868f13002406387889447253c30e4a218876247c182850c943f0c4c35f4a1d8cce1b3250dc9631015286640b87630525285e34b88199032285640d87ee94271a443144a1193621afa507c9b10d9928362bb86bf141726043e14a0980a6282237fc6ff0f9128261d584ca940f05ac4b04a05836e1a62501c6330b5125a64b48030940313544ffc12f0aed0a5e030829693fb064c2e749fb89a612542ba49f9855627de40f8769900a1da23fcc81f0fbf20143ef45ad82d60a4c4b985ac8dff279c37f87f893eb09a40e349f384d21a624f8c3b7097127be16c89cc93db198436649a7825e269a3c4c43f0a191c06380878893d719c42e6490392061f524f4c4950d2d279e24a869e93cb19c42e749e386760ab24f0c50f075613324efc63b0d7918f62c9863d077216a2376c8090dd92776097838c924f249c01849db8432084c1c649d980ba0a524ebc30b070d1c1e383802093ab018425d4921876e16a2375c6eb1241274e40a87b10975274603082948faf16a43eb84b8939f1094210891a8da70d04369479f900e1e7a199c3a508a20f62198c33300460cc2381c6bf10161c0c40c8910939b06940f349cb88b6115c2dd49c988ba0f4a4e3c8b309d223424e2c45d07b1270e4e1884b0bee22e24e1c5fb0bea21523f1c8d30bd22352361c6c310161c0c3f187fb0c3613dc35349c187ce17724dfc685007126f60398539099d26ee13981e88f371fdc3cd49b98c6616ea4dbc3470d9d26d60c681c493671aec4d8c971101526be4b9829a935b1aac1a386d0935709a40e4499192c61f423bcc7190fd61de238ec46513211be601886f90e3926a618982f2934f12542bd47978f2e10023d5c7ab101e1f0a33bc6a90cee1b324d2c2d30d6d1d1e40287469347267c35f49a1879e16ea4cfc9030eb9267648187ac9337199c2c885cc933306942ef47c18d9a25c43e0499784aa00e24cac5130aed264e3ad87809323119c366475b901e1d6a3cbc7970fa7203c3e9472b8f961caa4c7c3cf0b7d263633885d48ecb1d9440d877e8e5b201c396498b8c1e25d24c4c6d108e21b3a397c8090e5d261e1e880288e930c3435f46fd8dfa1d224c2c4390a19260e39788090e492606407880c92ff19742ef497d887614324bdc52d0a0d1d8e38087628f631bfc3d847d78fae1fdc3d74979852e1d863d887cb0ec125de40787aa92eb0b8435b4973927a1d7a4b8c81b103125be28986be8e8b200c3a2496d85e21dbe381876e92d71d2c3cec6ff0f3925a638b879390061e4a4b3c7330ea71fac3a9496586260a4a4b1c81b0fb516b61db85ac92c316442d5432d865a00a237dc819103e1c0c37d87590efe1da414a8387011a0ab20f8c23503e1257e2df85bd08be0f4a4aec4811295256e3438959890200e24abc2010c6125562c986350c39254e0cf86050bc125462c9863b0c35253e405894d90361f8a4a5c2590071252632f88e6928f0bf4283494586de0db401c49439072018443547e18fee1f820cbc195032e241e483800492830524090493f818e141a49ec6fd0fad24ee0c982aa9273157449bc55b007124d62e085bb0c16061a48cc00502da2462499c28b12630a34006492f88aa00a2496c433005124ae34189298d0200e2493c715124b0084377c6ef0e11248e32f85ce92431ba4002491f887618ba48ec05b00c6246e002891980421ba44038706922f206c3b249158872244e2ad850492231aac1a686ce921f1914486c31d0d79242e1db88b6921310d41d4490780621bb44048714920b1c5401849038df62042480c3a50c5123fe0d285e091fb0f2426548fb80ea132a47cc0e70051) (ReplayFast.packedGroup 6 0x2d4a5ccca8b133e2a0a321c54b0a9a0c4c50f86bd0a4625b449289050cde1b3c40f881d0e2a1dc45c782f28c8320543e48576891f148c2474619924a2e6448245a38e1a1864391800100c901060b3829880070c4c38a829302c62a7414a8b61069e0d4450f8a8b0d7a148c5c786f70e161c1c391874d0e26019400180410d4e185417a871b104a1b3433b86430b45107e1a783510626152c3658717120a1bc44928b51083e19042cf861a9737139c41a4b998a962dcc38e852315fe15ea30ac61503e52e5e1e785c28c331c34482872316a20194020803f0d4e186417a4b95879e131a5c9c16312352e461e484c6971f2d8414a86f7007e1ccc05c4b8d9022202c38a86a70ede0bcc17881530c3207cc00d81670172016c14c4b8786262e2c4c4881f103a1c544c0877116aa2d8450f82f30a4e2e1c396870697170c4c38687130e662e2c50f86bd0a4e14a4383896d96c208444b687589717204440587150ede2e1c1794b8980c60a625c3cb55052a016c05c4b85894e016c25d4b738a962dca5c1c66710dd2e0633088708f7f165c2ca86ec8aa71be43df855296ff19844744b7d894a129c3764b7b875616fa5bcc15b04052d6e1858b5a96ef22bc19d888896eb0bcc057850696e71c742ba4b71876e16c25b7c66111ad2db633388aa92cf02e44b381f296d7199c59d4b698cc223ba5b3c66111592d962c988d696c70b9c16b882a96c30c3c5afc1670525097e34c869704be2bba5aec4a50b3e1a9a5adc0611532264c14a4b5983f218aa5abc30b02520e1a5aac31100c60a525a9c29501a60bca5a8c72f0e9e07cc17a803f01712d3e32885c0969b004420046478c8e124c34b4b4b826215e25a4c16b0b612d1e23d8a5296832d041794b458b3616744834b438cc224425a0c71b10491476290851d12492cfe1cd83bc92f301844bc89d4967b129425386ea967722a42fe88aa9673125426c857493ab13544ea4b3789561bc21f1c39507c52cd624a86610d2d2cce098857c891f123c2ba4b3187562cbe2df85bb045a061a596c26907092cae13487ce9653064c4f24b27892a2c9644f82d710f12c8e24a88bc8f3f10a43cf8706964312545894b1f8f9215d258ec34111451f0633387c113f52c6e1d581610b7d2c660d6800b02aa257a58bc70110492c5613482c907092c4e2fe860911752c4615f893a961f0d341564b0d89020faa585c5fd0bb92c2613489e6960f0f241d44b0584be1a72581c351069e249a379c0650de61c8a580c7210e151ef613487bc95ff04c437b873895fb235c33d88d495f71cdc0984af98f4210a2404c30b10112bde46c88d115eb151c4674ac9942e2b22579c1f70c592bc619d830d07092bbe249848d124d2bb644d88ad06760bca575c8d711aa197c30e4ae9910e18ec4414ae791d6144c4714ae5834e1792571c03708f62b8631887eb04052b7e23f847b07512b7641e8a6310612b6e097857893cb166435489e495b323a428988e095af0d041a68876942f1b445628a16959b2b3456ac8f70c7623c2569cac513da221a568c65f0c352b3e08c80c8959b23dc56388f09597295c31d85a89593222c4d68874958f164c2d44ab994aa2ae2562c6ab069a1b422b1c4830d2200cc2b2455f8ac600d42af4ac3823a0212560c11d011125264a488e8957f2af442282c5104d2af616782c310552aee31b864511dd2ae61e4843b099a18a43f5850b0c9e23e2556caa7155a1914472851311b92ade4678ab58a262342555c00b02be10f431847b78f6e2aac35d4ab3955e14fc2634ab187920032557c4cb01e6131a52ac53314a92ab65538aab8d7a0c4c435851310d12aa61d283c515412a9e50f86bb0c8a21b2552c3130c8a2a744cf86bc954700940644aa18c521fac32d4a9f8b821f2e0ab87ca953b05ac4b24a5589fe14d43f58028931b10ec21984ff07aa131a3dbc7b70d75206e271880f8c061ada404c2c902d60a4a403c33b05860e12402c28710070a24006480187921ffe21d83a88ffb138c3fdc6090d6d1fae31482250c611ef635687bc8f9f04bc167838c8f9708840c347bd86760b0c0c982ab0f731d941c247b7912a144c44947a78bda29523bec6a9131900863be8020800b1df400240318f7a00c237ac7bd0de91c363f5870c8def1fac37b46f38fd61bca2d1c8030b451bc640186f08e7f200c39f472790061c9a390c8030e411c1640187048f4320243d0474f90121d3a39ec8090e791d36403874c8e87201c3a146a7900a1a9a3c5c80f0ff91dde40787b88ee3203c3b8471990361c6239ac81b0f6d1c6e3c5877681c71f2c07146a78ffe1a9a38cc7fb0d4d1c4640086a68b471f3c2d144ad8f4e12b2071c73501c500c638d80308e1b1c6401840218e220082385c70b00411bde3868020800b1bdc00246f58dea0012379c6f300091bc63788004950f1184014499b8bd2266a37dc2c10df50d6633383588b5b17e42d64a478c8a291a4c8c591132128fe2f78a3e94f31aac543498d8b322632535c5e914d5281e2f68a06841b088453c41f1841a07c2529c45114a52a6e30586b68dd316442cd859d000a05c437488070e752a6609782cb070d2a5e07a8541004e0cda54ac4390a092a4e40c86ce95230fd434b4a8f887219f431447f7887212123f4c7f70fd12a260c683dd0bc11f960c081e88ebb0a4c38ac8050eb9)) (q (ReplayFast.packedGroup 6 0x19b45d387170e6e1cbc38287450af202e400982f50cce099434981ed033a0712098c51f1181007600188150f92202c4b886cd0626204438a87990f5a04c446084db003a018c14c81c1037e058c0b5851d0ad219b45d345698f5a1e3c5be86a7167e12f228ec4d308de12ec5be8ba689b71b341a0834f06a206ee336851c826314940984151800620543e4880b12e21b3418988110e2a1cd43b78341069e0d4454e8965052a2d840b181bb0a26054457d88c709a2199c35b85fd119106ee1898715052a06ec03188c083771b34189834f06a206ec02d866d174e2d445ae86ec83770d3c1a8866d0b4504c6291866d1605000e1a0834f06a20c4c50f8a8b0d7a148c28f85130c9619145778b030dee231c33687390d9a207c41088230fbe000c51987c9026213443a986b70ff61a742fe88b1037623241ef85d288830d3c1a6835106260b345cc84db1022202c40a87150ede1cd44b887c9153a259414a8b610d9a058c030805510f6231c16b89ed0cda199c5d38b0311922d4428c85fd0882134435b44db859a2e641a78313143e1af429185130c6e192c581870f0cda1d54366881f103a1c543b889650f762f6a06cc0d90dcd06e616488a281b3036457b854d0a8e0c4c26d81b90ad20afc3218b531022202c38a87690ede0a5415682f3007e02044c181028ad3152c2a6854707020c4c5b18569143e204440587150ede25c417982f10d9e19bc33080310e1a1d5439986190172006c06981f302c60a6230cc001007e01040f9456997361d4c2a5854d0626143c29185250ad215ac26480530c321b3c40f88210e2a28cc14a8299037a1a7230cc3130cde24143ba86bd1022202c40a871512e21f2402086188eeb192c49241b997360d343658b630372287c40888130faa28cc3ba86330c6e191443e88d711a60a24143800d15622a7c48f477597361d4c34b84951166206c3fd88d5140e234a3afc2650c961a623a9c5e70d6d06e62b585250a461b2c2a58ba7160606e45eb44db8a9a151c18982cd17320c44321881110161c543b7829512ca2d8417982f100aa058c05c87330ea625c4367866f0cc207ca188c2cd17320c4c1888a1f1022204c40587150fd21dbc14a896516c201540b18547083d0c4636582cd1732152c291856b174e2c0c18881b984ca192c3af8a330d35036606c898f0d9a19b4368834f06a227b406c81b9070212bc18987751022202c40a87150ede1f2455b80d18e1a2e9c3da874f09b6034439b477585da287c54587b70a46192c58141b9859a2a940dc8775131f20744c08ab7143d1dd61668aa50da21b344f6866d0cce2f3c58f834f06a20b345cc8bd30e2a2d8457787750a261ece50f8a0b0ae906e61c082ed0d620b5c0dc881f103a1c544c089650f6e2ab40b086330b7906e6562887f1106144c50f8811102a1c543e48965167205844c78b2481b313c45ce80d9103e207441087150fbe26043b88a330f660c4c35e86450c9618dc50f85230a1e2a2c2788bd1173e0bc45cd84c900a60a640e081b9037a2f5433385d30b9e1a742cd848d092a1c2c3c983e097ab143c26480530532058c35b8bd917aa1a725ecc66f03e61c3c3aa4bd186261af43258a1f0a1e2a2c1a8834f173613245778053052a0a640e081bd0d3a19b45e847b385762d8c1a68b9e81b31b441a783510d9a0e044f6866d17362f44408880b102a1c543b787c9069e0d442578313174e1c4c3a787b317b2149426d80d180360364068829917b70bd40b181f297b31c4c3d984af0e6e2f5c26dc5790aee125426d4bd78a1e148c2648053008224925eacb2111a52f461898a1f15162f425cec4f106260b345cc8bd5103e207438a89810ee225945b08a1f173e1af40b1852306a20d3c5c7870705ea1d345ce4bd589e22b1443e86cd0cce19b44f682cd154a1b4416b8bcf163e2f4c38a8774963f134426c86b7162622e23bac2cd12ca058c5b08313052a0d3c1a88b99174e2bbc1888b510a462c7c3ba4bd3869e0d441668b990626204450f8bd18d7a1c4c291864b0e0d2f3e271881b0ff62a9433388ec96b70b2c5ad4bcd892a199c34b4b4b9792228a407c4ed101d1476482870d0a3a1ce45a54bcb850e0032188c2cd06222d844924bc986822c561858b14978f0d043684bc5824e249a187c4750939010618780409787138c5ca4bb7976e14125dec7cb0b79145628a8bbc97830d045dfc30b153118e624886390d2d2ef605884fc977710ec0064bb99766142a5dbc1190a152d2e5778b4a976b06ac2f24bb381ce012403c4bb181ce13325d7c7710f010f8e00883ff07c61002098c13115de15ea5d6c44d124927663a781f286230c444ec4bab83d618aa599caef16652ea618a86bd04220bc2582c66f16092e9e1a8834f120911be38e846f07fd2e961868a7f825e0e1a483c51f14fd0546251805b0d4e13ec0a889069747144c4674afb96e615dc38980d915f511062a38b730aea241449286ed088212a427d4ba18a26151c50f89b10da11cde09887130e6d241e23583a1120d040e0818043017125b60c985d28f7704145c740df8626287c35e844d12da14ac06b80df05e60a5438a87728a5714ac37b87ba973f2d4c1898a1f0d7a148c4b686430da2207c40e87150ee20a4c17982f102c61c3c5c7875500562e7631b81f28c87190c5a9c3131516204440587150ede) (ReplayFast.packedGroup 6 0x25825ccc221040515b6232856c87730c74362426b87720ec413542d585aa0ae200ec01d12c92a4633f8a9097270c2c3d34b8f864a017414d4b8d84ba0e1228ec6050a392e2e2828b89890618a25c3c6810ab61b7a080c0ff02021b425b5c269063a29ba5b1c3850d7a246e4c087808487090c11b8384875b0eb448d4b618a2e1afa5afc4a30a2e12ea5aec26916af125434e431986322d7a5a9c21307092d4628f8a1e96831e044c08a34967f07fc3184b3384b20df2592c31d068e0af440f88250e2a1da43808293055606de0db8b1f863a0e120b3c1671725275e15e833b13ad043e0878088963b181435b4b03863a018428f82950e2a204451a4afb8c8a1b12523c16b148d2be600986bc955b19844aa4a9f835a179226dc32309b52a7629386ba827f13ac09f46778946018433b433f867e2d5a542c35115092a460ff862a950f0d1c1554a7f823e04641834a6b83ca07a412482769453199c5374a058d5e163a4ecc269100d1d760b582690eba1e0c1c249d1815a02a40878144861f105c187841a9337180c1f549918c1e1ada4c7c7191015260e33e8ae0924711ec2854919822e0dd20dec1bd070d245e08981448f4b08b4543479582da28a23b0c6510c9e00a232cc025004619623acc0c10a150fc61d183f08eaf1f742e743598bd2164450387a703261f4418e8963122e173c1578109855604241ac471d861a1ef230bc1830b79173618e82c902d61d722d1c5f70b2619842d4854f94d212ce3e987f082570c84095838c892f0ab42a783450e250eee22183ba8893185c2d4426b82ca246211cc3230c9a1af210ac6450b2217a4354866704d61b3c366810b047208542e6899113361f743ef844b0fa626043f989610d7a1a5c07082190e0e1c7438942158cce1aa413586cf04721b342f485910c8a08543f987f10faa26044b085a90d761af422580e10432168a10ac6670d5209ac366846d042a1b3c11c810b0bd2164432286970e261be43d28795096616a449e88130d7611242b58496896711b41ca83e084d7199c2f485910c8a207c40e88210faa1f7c4c08a3312c216a453584b30d761af434c8219029a112c11b80e1124a1c3c3ab874104d624340b742158cce1aa42f485910c8a0854366881f10421f545198a910b51085610a86670d5217a42c886450fe61fc43f787d5130225c44b085a90d761af43678219076a038411c85a3924a168a10ac6670d5217a42c886450d2e1a6424883f50b521f4449e897110261b3c35d86bd0472168c0708215124908e633385e90c8a090c11c8a6b0fb61a6233bc3130a2e0a543b084ba8b4711b42b6c10b1209153e1568243055d14760d282d903c9015602a829482c71664491413f827e02b2083c54f0ced037e016884e81b3053c10781f2805b06fc2d189d9005a0b244e8402f81ae14aa016c0df062600b406c80df020e1dfc3ac856d005d041e50f8517130500be06f8a1f0a522a9429383130d7a18cc28b896502c2263c08382f30e36209436786e511522dac2de402d805a00bc2a78b8681bf0c4c2b38a0501be0366408880b0e2a1dbc4b8896516c20bc4179834f0d9e058c08380d881bf147406f4a058a9e26244d880de93b31b9458e45a38b46274637288a28a3b15442a78313143e147427a85190a360bcc492871b120a20941a7498f86262e1c5c78b41069d260e189876f12e20bcc1a78989020e2e2a3ddc6450d2d1ed639681028f1f202c39a84fa8eeb1c6c40b4739859627422b6c3410ad91cce20283a307a91c4629684c88c8717dc321470d922221f22d1c2c90b451c1637281be8c8705ac51546198d9a27b433388f28c2f24f4388434f869e19bc36746158fe21a5a2d1c3410ada2c5c368456d86162cb21f1c4d907c515a628e85690e0e148c32486ba8ad3149418b86be891f125426c8b39091e15ec2928bc48a3b0c5426dc64b0d7912ce5358645140a25820dfc1bf10cd11062fe85bc883f0b3c097838a832316740c885ce87432ef4315439b874a11441ea431197661332120c34114fd07b61e48804838b282c2be41c18f9215e20dfc00311b106f638087cc837700f4040415382a618520cec7150529054627687fa8007000c46840d9920a19844ec40d193021d9a001c003109d010624a884a80070c4c06c80031742230428f8a1f10161dbc4b882f30da22624367810710161dbc178824105e6204438a80310e1a24143aa8733171a129c5be80b902c62e2200fc5bd0b8218241e9401d933e287a001c3410006228a00dc2cd13a1000e0018311026223042a38313143e204438a880b0ede204c3f48a330f5a1b2c2a5834f06a22e9c38b872f0036007402d806301720bd400f864b04ca07b434d8b7d0de215b4353839b0971007e50f880b0ede0c4c1a880630a962e9c397854700b602e417a834f0e1a1ce440888150f92204c3f48341083e2ccc0a984b30d4d007614c81c1037a058c5be84bb0ada1a7200dc3130a8e259414a8b6116aa058c02d841e8027267c14a4003869a0c4c2208b63000605440098513101625c43668811102a1f2439a876f06820d3c1a8801b0946145435384fb037619b41d08617003e2be45d3401b8d9a1c541a0834f06a227b433680d08027000c40a87c9101625c4366876f10221c543a38341069e0d341a88313003a006c0b3804102622bec460805b09a6))) (q (q (ReplayFast.packedGroup 6 0x12e467ac4a3119d18f60ba863c99e719ec36f49b982ee257a1fdca330f361a5c4dc83fa99e305fc1524cef8c02177a676c255035927c635189f099d71a840b585aa99d318dc5b54ce78bfe1e922a7c6430c6a153a672c91b1629338e1898c3319c31dd41794cdf8a22275266ec3730071336e2658aaf00f1336630383e511fd335e31b8af899471a146514cd586e6020c15c4cd3863a0e1a4a5c483023e252a668c36306c200e2667c43b190d33361348a6e996f0c345d28cb70f01332e079807a9993079c0f2822704ed331e34086de990700a41e884c6975b0dac36f423d8ab2320a080c14d047a083c080492d82ba05640f1474385060cb6140800c842f0cbc196419b8a0e1414060892c8203066c3a1817081bb0c743c18811103e2c7c1c3890d146a085c08080dd1759331631887eb16f1330e16d82d90029330630784e305b21ada65fc37118f928ee3388a3b13c932f632785fd1616177c642815b0c6132ee33388d4997317f42dd4cb7930225ba65ac63511ad107e134841e99671b944684cb18c8a1aea586c5df161a1782657c6a7103d07f60fe8038995b158436f4cab8bca177c2ff83ea86570cac194802896a71084493421984322d4a0c7c2c3031e2a1a654c4830071329e1818b94832f12942538196994b03040144ca387ce178a650c5350a6600a264fc075193b03bc2644c9b88be11842664c9984d2071c3a387831869325e117822d0549325648d8c0e9927147c52844158c06105420984ed0029324632a8696991f03ac62a448987be12241ff4c8d8bc21774645c257035914de29b853900513226299850a990f18bc314825304052e5612882028f4b0f3c5ca85bb0b7e2abc3d24c8588f20e9c21e4c83886600a429880bd0a0d320630285de98ff0a2c0064c7d8d0e1b7a62ac11518a931ee28b86ba98f317fc2ef47438e861cea63bc193032a05ba63ac31f04ce0e12639c16f0deb1bd43a04c718d761aac5074c6f8d7626c44d6474f945a26c4607463d833e0792246c1ab0bbd038e5078a5080b3147c52888130fd225544a8880b0e6a28cc40887d5102a18ec2c98bf70c7a16ac34b86990762053c107848d046a2bbc482874f0f422df437681f1084e02d402c8515062e15c40714c6d8aaa00e2635cc0f18d326c45e34c6788a610fa4f1c2bd13c531964c786ba98c7225c423889906b221d2630c89702d6211a62fc2bd059221125eac86110be0c345ea4c5d82360dd262dc50d0a0a03ac0644c598046150262bc645112d315602680c898a7218442e882910be3146162833b174928c62fa83b709a628c2627cc4b119131362c88a4c989721bc47388ab160620f2483c907118a145c46d4473889e143428280eb08b21502227c473089e1272624c3330a1a1414623c0eb08ba1502622c6330c522aea616c24b03cd1e9e46988a3109e0c7432282c90f4d2fe612b8038973b21dc581882a964b2c0c41a4acb920e1aea1acc64506b100b60da802c8bd717ac5fc45a38c6a168a06fc6c701bd000e148800293d71aac59247958c262b2a345c5e9173918fe31f87948d131aa44f5453d8d1200dc345453b8a76009429e4bfb8bea2fea3aec2c90eb900b6363802c97db19145374be18bea30b206fc29101bd000e3638002885710ac5f64a878d562a1a5c9c2c917250c66164831895c7120c57149eb8b3227aa490c59312412e663388be0877719ec2f24211872e0eea0a9c21102a52de61278b7882af055c5cc49c1938200e2621c2db02a1310618e8c3f857a0a4a61ec5470a2615d261dc00901912cd62fd8b3498730c4c57c4c3780c20b0414a4c35861a2762619c3130d7930c62fe86b697f316445fc4c2f92362762616c3b70a3e2fda615c31f0d791be62cb814d0b5519e637c86789853002c1f54c27875616a2612c00900f1308e50886ce8b4f147c35d41c98bf20044167812f04d212542bd87c50f8e1d1c3cc8a3303922d342d389e6984316442e74b0385962c0a549c661152629a260fc54713593076279861a98370f245544c198642305e29486be8767149c1d984b8982b0b6c35b4bcf84c22f3a609c64b04ce1a6214dc061053526ae2fd8011059e26aa608c81f103a1eb44c084b90d7626e61d589b8981f0c3435e4471863e0e12232c46508e21a5a606c43b0a09302e30088fe981309a41c64c07863a0a525fbc64517ed292631b8a48980b246c1c349218bea2482601c5ef13d13006063850a97ff298c28f8bfd8fe226045134bfb892a0edc34b84b30b512fe628f83b717ef16a45fac93d10261aea1acc6ad06b12fce0ae81ac808f02b4055804701112fc603a84c897df10641f8841a97db193c1e3862909020ea25f5c27f04fa2fa643b830d10e92f9e300865a97cb21d444e8b2911352f8e412870107092f8635486ce975f0cec40387ed975e0bc2100c2010c5d1be637c87ec97bf18144ba4bdd85c20b8c00a49218c6a248259bc46101ea00a2254c4a9166d08ee0d185de82031b3c4c48101047624125edc2830502003413e827f15c211541d283a70bca06b4517865a8353177c2ee83e503520032491c9230a0d2f6615e82aa8a4304b4290857697af224458a88a297ab210c437885d10c21ef442f4bd391aa2f46356893a979f099c4934bc581ea03ac1834359857e0d625dec4e501492e86228843c973f03a40644b9d8c8a) (ReplayFast.packedGroup 6 0xce41d585e71b6a0f0430786031a4236bc37382df042e0a0c0bcc2a502f200326dac3611b6711741cd8dad07a936c65fb88d29b5f06fc44d88970c7630026d6c0091a9936ae141800c9b53348469e4da7806e0dfa68fc6db1a3d368e55d86bb101a20443c087d50b52225c44188a9186a215268fc3611a3e368600483a51a99347e6a58d1f1aa71b8c4028374901b2aec4064d4d885a14326a5c035022e294c2864d1f86c22a5429a80370066294c520850c8b47215c2d188ec952b0eac1b0845d066627141ed8a950a1e179c3018d2115760ce4600cd0f0d76204440587d512e22b342d48d1f0d9d2a56004842d0db61432216c0eb022e03221b0c42d06c22a546a58d491a9a0f246a98da3180200326a6cd4b0c1235341b08d991b41352e6a58d53152a35346d38c0106c210b46a0839b1b41369e6a483609b4b30346d1c93f0019352e6a58a949b43252c3144d7b8c061a4254acd5306c235242168d7b1a922a526c5c11f1af72b8c01c4a95952a00e26a0c3c1001934ce2828507073634ec699437784b218a21b0c42d06c20ddc6a08d5b8792351e6ad8cf89a830d841bb86091b32351a69bc93f06f61412600c03908f630023cbc6e50ac90dde6bd837706c216dc2168d370bfa182c69f87971b22150c69f8d4106fe00dc529833905be366c1848d8a9b3f1afc28f8a811195367647b88cd117e23d45ff88ea9b370a9469d850a97cb22645f288469a6f0ddc6bd83610bfa09f469b4b81970221ca6ccc451074a0f4a6bdc377085a0d9c6bd4d9790fa2f4c4274d9591ce23a4440816310a535ee6a089370f2d0dde6bd837706c217f4305827d1b2734846c8c8d91b1f22446c6c0df10cd362e46c86d1103a26046c4c6bd1b0f18dc46b4d858c6e226a6c1c63711ed3606028800c9af71b6c6a64d41806a294c6a04d7986160bca6bbc86f10c621ac4388bff10c935d601b83749a9b10b43cbc5070a0a01441bd436186c20c0467c437b874a00321b0c3611aa610b46a6837b0f2e0dfc6ba8d791aa61e5c6af837e8f2f1b946bd85430756179c6bb840d09ce1e5c3028d1c9aef354c6bb4c6198c2217a6bfc8b911de215459a88e48f2f22cc469884f11ae234441a801115762b1c24a87969af7354c6bf840d1af535fe6bf83a5100535fe2848d7d9a7613226bdc39b0a090dee6a683611aa60dec6ba8d5f1af3137c6bb4405880a35ca6bbc4c91a7633e26bac03714a614126b9c3a307d5353636d8d4c9ae3303c4484d6f90da218c421886b10c207244144d4d86c233e408b8d3b0a0a11441d28d4c9adb06241184a9f8c0a2a7a6b5c8b31ad3134c4684d5b818e00320b1c19302c50d861b08d4b8666351e180850a86c30d841998d411a8e0dfc6a58aa3007214142aa86030c1e348413e8d3c9a970ccc2854d478666244c01c4beb91e2233447b88bf11d6164c5f0436180660ccc2858aa30a0a150c19c83ab0bce35a45f583610c06183c6a54d3b809234ea5f5c3330a1614146b480331546150c19c83ab0bce0ddc301860f1a1e351c69082a70da220744c08d6317d6356a6b4c0331546179c1b386031a1e0eac55d88a311a6359e2d4893d1acb22444098c0e95ab343c56a86d1103e20743ea8981157634926b1cabb0d7935860198d5f806e159256ac8f1119a22fc47a8ad50bd623aa551c3d707b600245514d5d8816115c1ed4335804a009c19a442d851610b26adcabb1a9e1b4440f881d0faa26042d486bd1ab322a418e886c9a9f23c443988af159a240c4874d3f9a8a222435688f4885b10b469f8d530072094412c862b0d5e353a6abc88b16d6211a6aac87710ea221c422830d04d2197c31b8a6e9aa7047c08b85069aa309a44544d479a8e0d841bc89629a9f001c2648d3b19f11e5e26c87969a9b34cc1ea4d3f851634fa6a5c3791a1e258c6a186d1103e1f5455d85a89a87215447688ef11062e643fc8b288b4723cc2d188aa92c7216c47a88f711122b340c987d112c6058a69fcd430c1234fa65dccbb0d9d352612c82510c5534fe00583d90666009469f4d4790b623c447a889d11ee22bc134865f061a2fb26a2c6a90d5622126a1c00b07a600942288d3f9a7e350608f81170a1134fe00380c90a1534f60df889d112e085444c4d3b81ce032269ccd210c1634a269bcd210c1634d63728d28885b10b41458035000e248c06480e71a4d34ce20684c89a4f1abc2644d2382ba1792216c00b1a4e16dc691842d003d34c642b889911562c544374d2f815202ac076807c9a5b16642e74d2b919616644644d23851600dc01a8d23050e0dfa694c1bf1121348e69385b7051600d400580071a460324012801e9a4f0a2c01a800b000e0ce41d585e707b20ccc1eb80250192348c30185090a8615542418d210c52343c55d88d90da2207c40e87d5130234962d486bb1a17342c4634d238ab61422690cd1111b1347e477867111d934766878abb1a2e344468dc619103e34663ea85a911a5345e47588bf11ee23d456684b314c5345610a88d29a272b7441f4d118d522352687ca5711de16644764d0d960620ea685c51f11c9342646888c109aa20d2683c87d0d5a2352682c879110e221453188809a07243435d88a10a3e229a680c27f1765013608a804d0111112631a8593089133fe28b88de99fb02b454d801899f7060c16e82a499f3248c529850a99ef)) (q (ReplayFast.packedGroup 6 0x1ef442c4a139baa2e2c5094d2787ae36ec6f9881f135f1da46f043d7913a23d442d88af0e3a22220fcc1f90bfa180c1cd83d51a4e0f5a0fcc9c503f2371c37189ae98c7318c42f4dc787360f54693c45d1b6e349a4d7c60f138a07e43a183ab135e143c6e3889718c2226462b885f11161a2c48183b89b8f382440887151b8e38464768857115620244374dc78bce201470849af8c1e10343a183ab0992014c6e38897108e318444c885f11161a2c18e82c9135d371e6e388ed10ae22ac70a886e9b8f179c70e8bd51bd616443228dc69c3f240c2d44e1d80962f2a70dc39b07aa009422e8e0c9c23347c6f5c85511521c7444141f98dc607e25ebc8bd02c6212a0fcc9c50c1616dc15b85e70e860cc4708850f1942386c448880517aa287c40b870103f20a3c028850d0aba156c01c8dcd17ad07e60fc8bd79bd62f5c4274e1b89fe1b7c6e086830c4e09e41184e11938a182c3a186af1c2137ae4488deb11560cec4424deb9bd63552708c4c9112236bc02580531c22215c455800d10de0b241438295110a1d6c3c089d89c271a0c01c4e119b5e201442788a30f7a21f24e2ce13138a0f641998e109c33234c68f88d49c2f21344508865172719145c94e1585922a92709c609139236642db801f1c2300947064d69916635a44604e0f9bae2322706c50b176e2902634cc690e91382e3a489b11459297e0c98a5e9c131afc6d7885f146a222a703cdaf1bc6217a702c6bf0d7618dc5304e03962e28b2700cbc716da1b326ffc6370d3137f656989ed113537ee44d89e511312dde5bb889c9bf3225428f888e9bef22641a088aa9beb047408a85089ba7374c3664df3914628b44484df181ee00a25c5c439171509be1378230971310e45c44def81d229026f6c4390aaa14126f5c33b114537a6283850b0ab6294a17ac833109a2cac45041f385ea0bcc11f81f29bcf213c60488a29bcb22440988a1e9bc70c744454de1912221f44518d978676365a098c13111a1377e6ea80389bb3376443d45b18b62377634c8d519aa221526edc03915ca00326ecc33b1141375e28f88e69bab18a4129862e9ba7199c44c8ac511092bce3418af29ba307f400640498a0a10e42648d330092373e01986909b9b1a0c0fb862a9b9719146194dc999e62a3c2ae86d7077618ac12780389b8f16a44818c329b8b1b7c6e085049b870854441437d986621aa08cc37d19f204642644dc188fa294a636c55918d936fe1be8cf90992157469d4dbd91160d1c43a4db986260bd20fec1fd0c5507e60fc862e80db01b40064db78a0a046428540498a0e23e40248b59001936ce1a6887a8233046469d410f815a0a0c08780a8959b23c447b8acd12062942654c883110e2ba45634c53912e0d044544c0187360f5422e8504926f14b44e2437d8a0a34cc01a8a5286c32a5435f8a5114c10be6629886a856f179c19c836108ba0adc6d983a5074632a45e98c010b6e0f0c1e485fd050a24dc29e8d3f1b6e008c17c803906fa0ca42a085550a1a121418184870462097446c8db91b77199c33088f29b731b3c4108a330d390be61428d3f0a1e0ce4128830905f214342a186bf101625c436888d89b6f00a42988d4b9b422302600c2b71b6632a45e983a3074a002c1b0850f06720eac2f38285157624dc6db803906f230041428a9f0906352a6dbcabb050a0ce42f3825904aa179469f8c009b6b150c2864937926e352a6d9c933056d0bde1b6835f04f20bda3fbc27f0fed0946128824b0461362e28680eb0a8132a61d2862f1a922404181850d023e32a26c2c5a90fa635363f88698926f0db449b4d4b8602143262ec1fb0c5d2f4e08f8d4a96cb2d9446947f7851606223b2c55b0d021fda1b4c637110d0d9e32f8b6a85ef0bfc17b8230856f0d8422e82b70b6e0d9c6a483690eca17f4305801f0a5a201469f87431a511d960058d8b12511b7627f862909061a421b4c367056e35242db836108ba143c36e89290bfa182c304801f003214b429a84c50982328440287430eca0da46a6476586720dd462e833104f2044411880a503d62f546c2889510ea211c445882d057e2f4c3b2841e9b0b36bc6da46dd89fe1b743144d4d9482261401c4929801210ec6a64367856e0d841b38d850afe17f408f85651a3a24a26d6c1bf1139369e29880289b4322cc46888d717fe23526c2c6db06cd34f669e8d850d750d9e1b08da106cd35ee44788cd01be219269eca1f06ff289c4384367856e0d841b3852d06fe17f43a18d389a3b09f469c4929806a369a1bfc36106ce14d46a588051482143452980370dc60dd21bbc21719f50d9e15b85b706c2117400f42b786c20adc1b3811f09fe0ddc1bf8ca912010dfe15b836106ce13fc1bb811f125220141bf4929823e24da1b3c2b706c236cc68e852d19420f041b3880506f2183c3018929006a00cc6bd8b59001a0a0c69e49299a920dfa1b3c361056e36cc68e83c1081611743998dad06d20d9c4944dad9b5a183c30186d91942143c19c8b59001a0a0c31581eb17aa318c1898db5943e1dd41784daf86260c344304dad86e60dc4494c9290fee00e268fc59117ed34761998dad13892a5644b874911510ade1b0845d0e66179c54a852d1a3e36bc2a1811f0aca00dc241837f056e0f0440242b787560adc2f28d1c9b5f347c1b08a9519421314296845d0a1e) (ReplayFast.packedGroup 6 0xadc17a83d31ac21f641ec83db0a82002c30786030046158c36e8205178a258a3ecc3d31ac2039422e82f50e660eac2f38e3f00161f643028b130ec62a7c6a78d0c96270f4c0728ca11c7e0adc48f8b890446087c2b2811315ab1b9c4f2c6b107211f661e980e5194238fc1e082f50a86143c1d585e71a42158c3ec8d1711ae36ec07188d28fb3039427f89010c5a07ec02443d385ea039427f854308ba143c1d585e70a5a31b41ed8dd50c062b3472f880d10390bd607284ff0a8611742fe860b0c120bd42b18d610c520efc1e989e512c50efe1e48e3e85eb15fc072427b911a212c45d887914be227a103c5cd1021039671f83a501ca141208cc5e70c221f6413e8a9e81cb38fc1d28b8b00120eac2f383bf02321b8407282070782183c30186e31a1e2aec70d8d671145081e6f48acf004a0f6c3578dbe81cb15746f48009159e03945cf86e1074a36dc00585b707860f24103827d0dc617f4305827b05b61abc67e42ef9b3e2a04474427b912235dc18988d71502204c40b8a330e02234445182f516062b72103c28f0d62366a08cc3bf1c7e0e945c582b7023200dc019856505de04641d283ab040e09ec30786031a42150c2f386e51a86329472f827d1cb909ee0198e52840f04641d2800b0012182c2f385fd11b21b942a18e5f103e1f7c690853d0a162b3c011820704f6096c0c681b11bf609f46c642ef823200cc01b85650792394208cc5430756179c636876302322c4c4b1860f0c0a2fac6dd8d211cbe385444888d715aa2074177870912aa234a4b1c5e71626258c1d58d0d84fa1f62589c60b0bfa34744b14119879204623eccabb1a521a8446985a9127a204c4488c3310cd1d8e241868e82331abc08c440d8ab200e21dfcd1b1c7e0e9428580c1176e150c5c583ab0bce357c48b8b130ab600e43b187d9077e183c302840d04fe35da206cd0f1576340c68c8810877f1f6455d83a300120eac2f38d0d081a10441df86030052343c70d8e2d03ea16a418487d3050a09fc3fb87f1009a01f411880a5189e097434c865f11ad343655d85e71ad2184400c86870bca1abc35881ab008e09fc6b78d0310221f5472a88a311a2343446347d9878617f46a5476387460eac2f383c907820f1455d8285005209fc17e83051cb209b430282311a1e058446985a90fb21f4c3b187f110ce341462088a293cb182c4f24d4f8746002c1d585e707920f041428d4e9abf1b8c589cd1b1c7e0e945db8b8b1c6a357c5894d259102147c43d4b138a860eac2f3803909062794307860b0c0a24da4f2c28512c70e8c00583ab0bce2a7c1bc89e51b3a18244b149e586f20eac2f38e5f103e207441187d513021f244f28abb1a1e34924f2c5e70fbe36544f28b131192375c4fd4e359a3638fc1d2850b01822edc2a18b8b0746002c15b83ab0bce0f241e08e35050a00e42418d4f953e24da68dce3f074a2e2c15b86e10a860eac2f386e51a9e182c3028abb1a1e348468d88d89a9f0e945db855500721b8428580c10a860eac2f38e5b1a9d397e69086189a9f150c142837904fe39746ef8d4e9cbb2aec40f881d0faa260472e8e559caa2b1c4384e5d91de21b471788a89a87258c2d182151a85396e00585e70bfa0f1c142853d1a4223640d880291bbe36ec0fa882104b628cc12e8d870d3138d61d183ab0bce0f241e083c500523964302826d0a7a38d41848e149cb307d430882fd0fee08c472bc24d0492179272acac716922162137c32b04de00a2729caa30a15394626f81189c9f22cc26b88349c9b22e446384d71075329644e8ca5061a22ba725c6350b2619845fd4e49868e2172723c86502d62132722c32904dd377e4f68dde84df07d41374e43915226b44414e3583ea38d41184ddf915a26b44434b8b976e2e2c6ef4e15994a36ec70a86cd0d5223cc3ca88ec9c2b385440e4e418ce2235a71fc933009138f6182862e994b23c43ca88f688a314142838451194938ee4438347115929de4f6866114ed38e623f84830bc938de6dd8a0e944718dc5118a809c6b073c12d4e3391560d1c4424e31915638be18e8a80981322b460488589a87220c45483471a8538b66878abb1c3616a449e881313be1b14715c8d10a3e232a70dcabb11da215445488ef1a16197c134880d1a9938564c08d628f2b1e5448189de9b8f23d442d88af11ee360c5acc65f19990806100800c938b18a46ea8690809338744e280490c06371a564cdb70991012670e80491c3524de68b81799a2a2352024c9371c3a07e43078da9159227141e582df042e0a0c02484c502f23282024c9c5081a13240248e20959307e449b86e6809327141e5840d099201dc014806f126e38740fc8049001a158c5ac4937938a387449b84df0e222b243018e149593271426f87111c3a24dc5648e15873636da564c6e51c3a271426f8711126e38840fc8e1d0c1e38ac71689c50796137c49b80490a8634844028ac9103e1da470a8c629c5b23c444e88f510b621cc5c988ae9c57271426f871100de0cb2714c81110161f543ef8971195224445f24e27908a2c5443b49e58fbe235c4f2887d0326213a712c89d11ea216c45787bd1111388e50d8a269a7317f469c4d279a7e349a70ec60b0bfa07e43a188051c3938866db8cf914a600d469d4e1d9a7e364270ac0df10de210c4308a5f10b937ce456888711e6)))) (q (q (q (ReplayFast.packedGroup 6 0x2fd62508651169e0886110891e8ecb379443344a1887630345fa8c1687db10745684203806e10e461086310c52080c327800b09420fb43b24ad18b322b426d3c53519421d845a782210c55308621c87ea9437286c6104da388722a8208dc111023602aa54accb11529367e16e81750549366e4768e0f196134ce6998d6e9b1b260438486bd15a229826c5c4610a093616229850c9aef141c26681171a7535be2838d3b099935266a48d5f8c56055c2e04d19887234625d5c30d13021dc460782f10c662eaa6aec8c1192623426a7c8a9181e225a6a1cdaf0d7934b60fd862a971710ec5c545d980461762694c13111461d244484ca791a222445d288a28fc31b6c653850c846f1f84519866b184208dc34c4d1f9b6e133268ecbb309911486290826a9a3701cc3884d198fd6193268bcc97194108e631f89030471333e19c863319c530ae35d8c331bf1305e0058cce940710ec3f5464d9942066a26ec64d185511c622685a884c7098c238446d864a305a199c4dd066501262f383ab140601221cfc46d073e0f82686c709130229442c58950999b22ec4f488e6995323a45918696994b15642834c998fd2208262cc43b0fb230345fac50d01d61d825f2c30d19992e7e03882a49733199c44244ad88ca11b43f987df0d11001600284ac96272af465083108bb301dc2ec4afb86260bc2576c5b300912b561898702959b1b4436686671c652af6650850692c70ea400642f585ea244a49bc301086a1432406c97111aa2e6446b47d988760ea4314848113891cce4d986ce8bb3328426645b1830232822d1c5070a0a030421780288b17143c20e850482331f2c08c81868a7b2f142a043d98a5e369a199c52d098d0bd621a800c856f10d401c422b804e3162111c85311d22ca4440411984560c1a072c0e508ba01242fe860307aa002c00482f50fb2328429a86050736143c15b83ab0bce1434057833318aa0324019811919e61b7c10486b10dc619742ec82b904f22aec7028da31022204c40587d514661dbc65485b102c208c41848aed0b26377208cc0490c06039422e87d90a6a17f41cd82f50a1a0ccc1ea800901920434019803500161ccc2968ca1056e0eac08c891f0446087c56a41198c0a180c2fe868f02310cce02480e508ba1f642fe860307360bd428683d5001614b465087330c0a143c1d585e71c7a0a1472c827f15762a7c0d78685159a1aec0d8c81110261f545198e551afd06be01c80c50a19012602481b105ea06bc3708c48835f14f402480e508ba06c41ed860f07b2002c004833305ea143c15b83ab0bce3124286853118aa032401a8033138a06bc35886e5159a0ae46dd8e2906c114f602480e508ba06c41ed860f1aba0ccc39982f50a1e0adc1d585e71892143429880c50052348462e853d090a00e40fa86e50a7a2aec6878acd101a36ec2d187dd0fe2173c0c6825b04ba1a620d8c1b11c3a0e9402482f501ca11742c586e11b15162e072845d05ea01242db81b11c3a0e94305800b0012143c2f3850d01d603240148541006a00cc4e282090dca09e41188309066209f47128e051b763484408880b0fbe25c44518a2d17c9121e42788d511ae21f40c98d2c8363012417a80e508ba06c430486e11b32362a137c8c5092a22c20d8c5b700920bd4072845d056e182c304801f1b320e8c142850d01d603140148c5d04fe03ac29e80290a1e179c2a081b1065609bc01c8485090e162c4f2825d126e1a7434f8dbb1b0524de3f88775930207e651388d6836314f400581b10a1e24dc242803903ea096c12e886703f2205c38088a318be0c746e383851b761dd453749378a1e121c69f886703f2204c4058a3312e2228c18e8dc71b761b3c34b8775868e0da20fcc6bb0c6e07e21dfc84d032621ea0fcc871146a22b2024c2f501ca143c15b83ab0bce14d42628ca100921b7c35886e3077e24dc0fc8009074a143405780c9006a00cc346891f03d6088c11082a512c6347c455886f11320c743ba8afa92c721b444b8a950eeb1dd46dc493785ea03941df8049056e1b7c32e86e30a5a328428785e704fe24dc1e08932926f0eac1cd850d1c7a0a1417e8305126e0974118816110ce2aec40686bb0fe220444518d050e2a310249bcabb1a1e3614469404985ea03941df85350a1e0eac2f38937009200241d2850d019200d44e28d0f1b6124de17a80e5077e14b41d585e7162624dc4b183c115792c4e6508af3926607ec48f4abd818e31fa4b1c50d05160a341bd47d98bfa180c1ed4405844618ba1e9c32b060d0bd6072845d0a1e0eac2f383d305ea0f6c3018e1885eb039417a86e107a615742ad84ff0bfa182401c8dd51a950f4e17a855b080a157415b86e101ca140422e850f0756179c2608535098a0efc1e986030c0a37241ea80191576002401c86870dc617945da8917031a093c56080a50fb2258c5fa8e05158e32a440b8859113622b43808c3492c7225c42a88b91152220c41d8abd002232623eccabb04fe0c1c18487d91caa234a3ecc93d10261b121e9c2f5077e039465084c50aba156c15b850109fe143c1d585e70fb207e4004800b078200e43088af304da258c170817f07a60a924b1cabb1a1e0a3c0d086e31c0a1b5c409825b0fd207ac57547d998ba0eac2f3803903ea0c1c1e9c3091576343c4698e1f0d890bd6072854308ba) (ReplayFast.packedGroup 6 0x33a24a4c2bd058220ba017cba9005e0bca3d1cd4b0dc625244e382d305c20b8c62787a318b1313e44c88e71156366c41e8885169f205c3808c508f4725244e382e105a61e8c51fcbe511291e8e4a489c705a60b8415d87a30a3e363465847a38f4623224e3c8d3000a1adc5a788c5112a239c4538645181e20443ea8a3f138d2d3e00286b7169e13b42f588d4969f22445a7851f1962205c3808949114620d46288ba584fa21f25a7c949111e2284419830d0c8a1af440b870104fa22846ec8ba510f52526698894905762264476886f189e2a941748856929323444a48c7305d225824a4c88f118e231445088651292243c16c82e9102e37645a788329a63234469888d49b5316444694d31800a230446988670bd634c45fa4d8d935e20426abc8e511ce08544754d4b9b3a2352699cbe10d4a292a698c4ed0d6d349e06e876913c533a61658061033b067406e45af85d21ada25bce091b5e319440887d50e2a16bc25b829898e7219c5facb2511452e961628ba497b3219c5adc891118223444518b5b10692d3e3808bbe866734c44c98e108373234c43388a3109e153c46b417b90da210c534886081930024707850c803706fc44c400591aa03245ec800515da006c199860b0bce05ec43386e3084e06e431b865f1aad05ee0028bd901922bb400d86af098e132c650804b169e05ec1474bd9800a2bb400d83330dc6182c06485e714e2219c0dc88471bba226a0dcc867109e0c4c35784c70996143c0298e0910221c540dc829494e32fd4402401b86661b8400d4985857e0b3441547b9909e228c67488d6881729c4720401b800a1824199840b0192182c4c2801b112109ee3dc8bd880370c4c6838d690dc62f943d1851f143e204440a87150ed21f2413d84950afa048c427801b18e620bc52f882a98e7006435886af015a014c14a82bf10f926163718bd4895b2c0c416440b800a182430583330dc6179c2568dbf00090cce06480050c16364a002c0c91a4e00143078333081636a24bdc5cd1022243a205c6e318e50cce2968333081628144bd810d1a65001600288d2809303942634045991e0ae2002cd271b3a12bc06485e709e2164432280491a0e2244433887d06261af4371881111461f543538ce10d1616a41cc804502ca0012024c6450b22349c6ce8d4b0192179c3718891116623446a184951022204c3ea8a330092298c34b88d70cba1b7c357837106e6132c01c8d3b1309352e29683511a660e6c5db4d279b3a032437186e11a2b38d4639c60f12c31e9c43349499c2e223a3f3c4eb0b1a029a1c9c0351b9d080e230865a8193080c1c98aed12921ac41018ca107262bb40c28b4f0c12258414085d90c1609f42f38c730dc601bc00680c90b820fbc3198b07083a109c6838ad10cbe38fc3f34bd7885e00324b0c20307262bb42ec860b04fa25845eb82bb05be349a5ebc39304062bb44a4820307260a0457685d90c1225842f3827d0c160d4469f8ca1030a31cc037800d019217041f78633160e107446b8ad10fce1c243ef87f11b2a34145318bd698e7061464b85c092c32bb43b087d88727080c68a860f05c2352c4a4820304fa34546ce860f05c2352c6f58abb0506176437081b50522179c2878ca104161b8c140800d072603241f783a9083a234c6878d070d7631946c6881110161fc43ea876f1122228c6828961061a0cec67082f1008a053c6394deb8502183c2ec8283195e00326cece5311a5352e1cd8c0101ca14141e2865b098a325a657c7ff01920fba216c42d1482372436f4c599bd6225a4a4c6af098d0d4629684df098d080e1a88e3d04061b843048d4a84070d4437083511c7a09f410186810cba2bb430586090bce1b8c3d1889117ca252442588790e3a227a5f2c85311021c74453494987de1ffc24a851f1ca218cc73085c084071824576820307de1ffc3a147a39c52223a256c8d70cbe18dc256888d10962f9444f44ad8c6e23045ff89491129109e6f9889a86a3316471e860b0c12179c27888d9116634846ce8dbb1b0e159c44888c1109e235c2cc8351103e20744108caf0fbe1c2451984a7094a1a240c88ad10c721bc41ef87a3084d0d4636686cf069e12b41a885529b3b367446b8e63116539964d885a69cc718dc6dd81311ca212544684c599c7a2bb462c87428fb317043ec8e6182fa36aa72dc3b7117d38f64698e3d1cb31b84729c21511b1394664886ba9c8321345f288a09293214c453894917c938fe3ef84869c7b34543078e3591a617ae46888b3118219142f54d159122234c68a88d904fa1b8c32288a3181e20443b48de1109e38b6161887c9c53213443d871d1141043e03a82e309ce043a2d6c84f1146219c16485ac9c4b05540064e1f930235726d9cdb3111d387672088d8991f1414647850c9c371f7c2e947ef929a1fba670c30d181e0cec6704bed84c219ac5f64e199132226c32f884713e6222a70ac8a110c20a5c4174e0f88fa10fa6bac8e9025e20fa4b3c65f11a908d601a8d74819300d400484350192143207dc385070e08d407d896688e3220443d885d13aa20aa225c44b08e137ee436859110dd37ce5308df29bbb197c31b8b6b1115375e240847d12c5372601a80330d190fb638489811a7a143c7078e2b0a0a18dc1f64dc78e8605640068187018608ac2834dbf900a36c6606822b0941)) (q (ReplayFast.packedGroup 6 0xa441898d430c6616ec2de83cd078605840c08177053200a40068053017e03da236c59d0b3616441488c5311522a9c189846d1752149c67e44a78b06011a252c89101d6040c2ab85430dca34842b384f1005e23644518c6906820c2c2938529178e207c40e87150d4e26043b884a7094a12d45d482f105321c2c0a786f0843322a439c883a805f2284466830b18d20d046358bc7089a20744c08771005d040e07584b111aa1a84081854311b2199c5078de483e7055c31541038dc623042a188910b3a166c2cc85910d420a44278873111a2228c694830b1022202c40b8ce90e2a1da43b7870110fa30fc4f189d706760af410c812d03e6040a258c4b111a91d9640e8bc6896303ac2a1829109621b8c69088d90cce1b3440e89810ec9190644d88951bf218dc32086ba896303ac2a182910962341c5fa8ce985b6234446081311a5220543e489fb116613b46218d150d6d2fd646888a3164a2302542c8790f7a212a3f1c2cb10551bce15e8c3f052a059437945ad8cbe232a290c993101112c625880ea896f22cc18585ac896322442a188c10e6212c40988de511a2228c40888150ed21f244fd88b31886054443e82bb05d2365a258c29111462a1425381311bca234446987e3102a191425b8d670f9212c42904a85950a1c64472880b121d116e22d849c8e632fd446845c78d3e171c34d41f38e7e33a437841038e621d4408181f299fb1c1c38586eb0e7e33a602d829505320b240b84ccf8d56333a60ac6c718292a4e31a8a92839313640e441638be2058a0d8c9c30361333e1a38d26982b348465d427b857a09ea5f6c6c71cbd121e6838486974f17a45f642378bd208da5d0c15119f928ee3548a3a805b0a4401649fd8d5a27f2262c4c51c41058e3568162970b002c64644e189c2346a539c6a914e524a64948c0c94bf1ab452f4b7d8946337a5b9c4610cad2c3e3558b0e832b0e040ca4b5588fe0faa59bc2fd1bdd2b5e1d28ba095ab08bc59b4a858a3e263c50f4a418cd2241251cc03f03e51db645388ad0eda227a4e5c1810b791e8e55f88a28edb18d45fd45d580c220d21f6cad711b106466a18811102e1da43808e270d5a0ab209ec5ef0be2212a075c0eb0dca00143d180eb027a1b8c1408d2111aa04c446c8ba50077199c448870312220c5418b881f103a1f7c4c08a270d76235c31986490c2e16f4385884f030a17c44fe8191182e166c006803b0de10b462df83c30e85053622e85ba827b03ac00287a3027a1b8c69082d70d6e134437282a7070223544608131112223444338de511b20c4c33388111016205401687ad0e2a1f7c4b887c919762a14366834f16e62e9c38987170eda1e4c0a6808b18860b444598b55092a1cdc2be414d91a22304277883507e601844ea82990d4a0e7c5be814d0ba904f607586e5112204f446a813110fa219c46c866715a904f637180eb827a09f444888a3000a1e8c075813d0dc234845c283ed07ae2b5c4e5888510ae30d43c0877f175625c451c49cb95ae199c1868ce887db0fb4274898a827b03ac0028a411a4204f44e589c789d6305209eca4101d61e8c6678891114636bc6908005027a21f443388d90cce0cec15e874f01ba18cc38a85bd02c230fa09ecdaf119221bc47a8885138e37dc06f82bd107a349c06e84eb05d201fc38a8c3f052a058402985bd014e04f43b04ce9945a382c40e850f0ee22dd2667c891114629045c2cd2118e6236470e8b8511ad31ce47a88f31b762e1631b874e94831b8407549cb91822244451886711b220d44e3c34119d106564a482c5105103ae46a87a301d606544608dbf1b4106564488195118203ac3d180051b4221f4451830d0f7a0fb442741959122341c46080eb1b4235a427888d10c2636bc28f8e091022202c40b87ad0e2a1da43b7870110fa228c43382bd06762e1461f8b5504320aac6bc8afb032a03ea0bec17d12bd0fb60c1861712be194425042f39baa055c31740eb9122001407582f309da0b8c35b42f381d609f4460883511a2147c4518749102e1c04628887c81d722440758d21000a06fc17984ed0b5d0bce460883518e636bc453886b138e23aa177c2e302a103ae44887a301d609f44608c431b7e36bc17788110e2a219c6d78dd9106903ae3d180051182366c3fd82bb1396384c5ee82f305d22f541f68daf000a36c46e380af148202fc075828f122a00e40ac86830b7a333c36f4dc78a0e143c6c68e089b6336c40028dc70b7a18cc6c686bc87db0fb43b38de09397272c24e84771bb9384e20c841b07e212046eec2350dbd366e3d188c109da0bcc1408d9b1b6236aa6cdc281000a366c70982831482009401180eb0cae37742824e138a0e143411584530cae0a0c6eec37b0b75366e6e486df022e2f4c283850d0456114c32b85ba96b703bc09042f39b5e0bcc19c86df16b6366c6e78ddd1bd72e1c7094ddd85de0fb440887810e2a0be46ecc7391145373e417833b1055366e0028dc9017a030c6d88761001a34c60ac85bc96b70ce436f85070a1a114c2a0847d01de0324341803902421c6e027808685e71c6c6d782f3015e2d6a38dc7710e361e0440b8de505f12d6e283850f1c12205c3808b5b05f1296617481508193141c2868453087e032452c4d27857a349a3d1c8d30f462352674c30d19d11e8e72c87a2989f1b8446c49c78682) (ReplayFast.packedGroup 6 0x34842538017050a065c46c8dbb0c32207c3ef831716b204f424343179a42236430c881d13020c5c50286b91b11281609a8618894f00ec05485590a863484275819719d2006414288d90daa228c50282e3094d281640e898110ce2434717836913d621620cbc28b194a065a497c9b7125e16ea054c03b0dca02a22c6c83d042a20ea1adc35d06b600e218bcd21140a2bcc71d858d144d05061ec819a815300ec69080a9050a161c6858abb11b20c5c13f8140862f38cc1a383169a170a2c146800d0876303429783db15421ffc6eb83ee9a070c5c4554af39b761b3a502c81d13021ee64518a3510cd02a601d80a907b2143c579828504fe1ee430581810b7a18cc46c8d210d7616362c6887c8f73058c09e8dbb086b1ee443341419b761b3c09ac81d1302228c486886681530a141458d370a0e0304282893f026a00ec044800d086a10bc2d1849b136e09fc3058a0514f600640a084eb0d6202a2579c03b18e614c41ec876115e533f61458ca5887624c2639cc0d127e31fa4dbc5bf045a16ea09ac285018a348409a85870aae2aec46c858d0d76143c283458d901625c44518dbb136d161e4448dc3110904e615e8356826b00ec14280c51a4204e409a85570b0e0ce446c88a31b7631ca2c3c0c5051a021c09085870a0d155e4998033006a155a09ac03b02720314690813511b236ec2c68339114631ce367881d130232942878a350d2309fc433458d850a03141468087024216342834201818a329209ac03500661a441008c73026a1d846968028827300ec09c80c5051a13ac67480190a0e143414585311b3209fc03e8b2f0d6202b2674c2e9153531ce01a80330d22080424d858f0a620f643b08d2c8dbb2aec36e4c6990de21cc10a886c98cf018414c4c53804a008c32d4c099c6e1aea14bc2c1052d2ffe6388dc297eb00d401980c5035e081422983d28c771afc35e8e2b0c76342a5e3cbc7116213544184bc789a6136441944578832105c22b849c96b3182c17083148af715ec4564b5785b2264209ec13d10ae17ec45d4b23914e23a4717886a95d708141834a738a1a319c283457b91d235d4591857a942723a445e883f039221624fcc2bd0586210a3bec85d110e21dc2a788448edb1db445446d58daa38cc36a8a731c751dee12681e68bd7117c1ed419794262d64285403b8bd61b8c6a585eb118204c40cb803a873f27e4367435780261afa0cbc8d111b2348446a838105da2d5c46b85990c6e2ffc51388111026202c3ef87e912e22bac4f68c15047e15342a5871700621e4c3bd83570e32065c1cf877c96af0a1443e88d911aa199c145828d001a10ec5ab86330ec231c40608db4971310e42854b5981821d820a8c2e702a12d5e21d8a210ac618a22f5c03b04fe17aa040c2c501012cf64568d7518111b7647688a910aa23bc2f88b5882c7058c47a46d59b761b52215c0250046195a0b1c8af11ee222442d8d831c3a17c40b187db13e5080632784331baa271450986dd085614340638200964b170407285bc8bd700ec2f588c111a2228c4338b3d02620c74592887d160620d43f086bf10221f7c46b88d51b42058c52c884e964b0dac3ec88d11b42310c5924b3d90ce228c46a803b1a4223643338131146a202c4b886cf068e0a1443e4a5f8bde2d5a4abcd69188634223f0c7d9128a1a04610843912ae1f8431847d98aaa2e1c3ec8038947b0c745954a0f868609841c541c5838a0ee22b5c31d071a1e043c2898114660ee42b5869a940f1a6451e838c9137098434c45eb90ce17ac4694555851a15523ecc28b0e6117ae46088d50c8a17ac4088d028e6300cc2ae8557126117ae45188d10c8a1f545038b030bd6213c41a86f389da16be30785ae8aaf10ec0d745558d0607fc63f843b0c6111b6115820281d71c54379401f912203ac2ab8d210aaa150c433846d0e6222ac47a834118d231ac368850f0c6620943808c7317162714219801f0306215c13e8c3511091cc639880eb0aae34842aa85431c0220744c0889b05a614a4451830d181e2a0431988d70fb236644e2489b81d6150c39885571a42380440f8769114621f46358a5f0c66213c39cc60b0c2d1cc6075855711b114a627487fa88db235407585571b390c5e10a88a8862b060c140814b83d2079412481b280772354017846d0076219c13e86e301d6158c6b085990a8636a446c813110fa235c3338c710c662e244e28d5f120218ac2198157003d00ee46a8867112209f437180eb0ac634846b0854311b22304098887d042a199c3818c71158a234c18a83170c66192431b881f0e0e235c3538b3d1abe052c072803a88db2354448802f08da2302293c84902c621da236c0eb0a8611b4258c27d10cd021630782d90d6e1b6c01c84ed03420ae4144808488db11b44688131116634a4252ca0b13f511b623688a310fa1c74427446d90ce2344451887d1a52262c40b84ed0e02314441a41038bd229a43ed89fc805f03ac08184a511221b942ab8d210aaa15642b3854309e200bc236803911ea22ac1198df718d231ac36885270a5220744c0877117522bec387875502a511b62a185571a4215542c8859908da236406f88d30c163484700881d13020a446a186330b7636644e288d688db13c42a185670aae348401782910662236470080df103e2074307871513021dc42c1857f08da))) (q (q (ReplayFast.packedGroup 6 0x16ec597876115aa0b945e283910c4619d20e9c5e1170a0ea417283c715360cac2a084ef072203cc0e980a28c770a2c31d8930928f23643cbca110d990f6e22e83da8c7714c421d802f081a15645db822b040618a432e850f0a860a141bc88d90d9a20744c08cb111a514c6145801f018e00bc206811f0226156401985310c0a17f4301863b14fe279410f82048a6300bc206828506f2007c49980350ab2150c12b83a7176e143c1158b731b3a2364071c8d711a61984071440d8516007c2068605005e1e5c2b28d610a6238e23cbc6e5018d103600f802f032e1e5c063419788fe120c2ee413591e217d445f40c78516007c0cb81350bfa1034063894700722a5e146800d08762edc236862901ca175c3ff440d803e065c01780c7081a251e33f81ff1409031e017801f026a180c2fe86050bce09fc2a1828506f2251c6b18d59018e21cc438885d10c2210c1a38a92818f251c6b18d591576243445088af018e377a129c24f04a6179209ac1350dcd06c635f86451ab104d600f827f032e00bc2ac8d27081a2a5c0d8828d050a00341d185bb0c6604d259bc4eb19d104d62a1837902692a5e33f81ff194a18c20d8c285036127ae12682490bbd251e408880b0faa25c46ef88cd11ee23c449088be8fcf093c12985de836300bc1bc8abb04fe150c09ac8d9026a377a0cbc02f003e00dc71c847f09061774302828517e5031e55d881d1cba26041db890d113d00be14581b10dca007c01781b1032e031c2fe865301ca155e3fb893284a32dbc46c40c78362007c017827f006e00d43f18c7f0a0a14340638a7b001a0fa41288531850a06b2128c5dd0cba06340d2808906f21f9c6cd88d8843313a420c81d50d6d07d610c88c6832f10e433e8c2107b21412017c28b005d01f65158b70805f06c4017801f00fa17f4329860504fe0c0c0c4800d04a2065c72283290072031414281f484a306c400f802f0606003403e86050bfa09fc0c486531576180c2f38557050a07d406283050072094428783d90462097435d8813146620443ea85310d3109462d1850504620e9c72b41f58606003430285fd04fe0624329850d0a0e0e9c1ec8d7503ea09441834557803e09fc01785fd1576180c30285e706120a1417e894706f21434287841d0d7e204440987d514661fa42ab85318a6224fa2abc5570d3235444a88e3b11ed14c672a89eb118101f601781b1003e095c13f8303001a14f41d183a707ca14c41ec81af0a1a01f454b89b70dca06c43298abb003e177c126865d07b207d4287827f166e08c41428161031201343f3801703ce0aec5b48d590d7620443ea87151c2a0c7443288711242218a5b4c37911b21afc61188110e2a0a4c7248e148fcf0ba43f34b3780662cda54bc1f5006609fc12481a3165e194c0c48b37046127ae1db88bf0cc222f249fcb6911e100be145802e8aaf2364367881d13021af40a0c64511a500be0d8801f005e05046d8828d0aae0034328843b007219fc5504303818e0c0c49f4937952e141a3c4c9eb0d9d06c614581b084b30b9c40741b183620964146893700190c0e6c2878884b30a2c0d88301003e06c46da830304b214342838453087e0a141d38bf51ae90c0e00f86030bfa06c468580c5018e0c0c6c48c0d08da247a6dac1b1003e36846d88257018a14341d389329b6303146854da19a4e265c4ae85de9a173294286425984b21a3a64cc61b19321b3a5fac2550bc92a4628f84b9076e22ca4a0c087128114f62828507018a342c69342b7952e0c1a0d8c01f051a0adc0d8853d0516242231dc63b17d5242600f800d18921fde1f489088a7b00dc11585fd0fc61fdc5b985bd0b76055422e82050a791fde33e828b16160fa400641b185161fdc00f86e7051a0adc1158b731b3a2aec287800d17ea00e413f81b10c0a180c5f588d315221aea0d8cabb04ae0f945f588d711a6294445988110faa062c6d089c3036228ac1db8e469b430b940d1827103c136762fe85bb04ae0e8c49947f7856e007c3fb846d0aad1fde2ab876101822f14312850c856f1fdc15b89328c77234c55d8309064e2a4431d4d25906a27544334c739a4a11c23fbc6e7003e141428380c518e600e449985a3074e095c6cb85fd0fee194c7224d9b90fa228c0ca8d5e96e32dc445e42b7806e00d415b8504952322cc0d883b71181155e2ab8a910071095e2f085dd04ae1a3a6cbc605034617826c4c3eb1bb619fc01c4d8387ca2e126bac68f153d359e33088ca96ff2dfc4754d5f868e0e7a696c6b70812079a3b6c8a9115a164c3b64bfb90f6220443c88871106164c5fd4d278bc22fe42ee4d1b87d6254c0064d1587ca0f0c3ff4d0b874e003263fc47d08f217723f1c5df0902178200fc01f0dc200ea297c7f3102227cc5138858833706543f1402f804e14bc0cd401f8076007c01d86e5005d18762cc861c959b17c44f9402f84fe00ba231c42f08c509ee47a88af111221cc42d831d04d2064c13d4a0599fa18c22bfc5f116d500be6a58a050afe00ba502c03b005e18242748b57051a31fc1e185bb136e18cc1ec85a30a862364690813515991ae64378e3111e515fe30484a7851a129c1e18c7e894f0a2c59743178cce0e7a116c22d0315065e1ec85a28153002c597402f807602a400fc02f0dca007a054c03b0dca00ec0cb857f0151065e6a580a90a86) (ReplayFast.packedGroup 6 0x30e20d9c007036607de0218005092506ce37080070dc605043d240c9957a328468e405d89c6010c00286e10dc6005451f8e13089e1414299849d046a2e1a003c6e311461b8446880170086001437181f7047207f402e86df000e3724199850d157a18844e5400780861b8c002801703ee07f402e86df047237ac00b800510ce0c740cd80c9006e11f42828c5b0a1e32840038a35030206cc409881703c628cc380825d13ba344a064c00504b62fe434680c90d66093469d81e30b62132202ec05d022e2af40c0824b0ca216f2125cbd3136d017611a8375132e017412586b303c6060455e8ca11af907f611c86e1008600143718bd503fa0bac35b826d0d061a0401c83330a0e2af426089b6866702f406187611a620a3a136c6df06720e843198651157a02bc671889084731b8400b86e316b20a040fe8239170e0fbc591423985060a0411a83ef100200320fec8d5157e109c32f8891061a281a0fbc6e1002e010c00286e3028208e40fe81f704da00cc52d8c0111220c346a18811102e1c5438082f903362be44b2805302c2132c3598cc902ba052a136c6e30086005c0fb86df000a0ccc15d826d0dbe1b84371839915d600e428786831b8a35ba1cccbf9002e2a140b081e3049a00e20fbc00505c207dc199c6df000a096c136c47d0a1a014462d425b80722fe43bd41fd8282001419c81fd04b6045c283850f15d6205c38082f9063a2a6441a425b846a0dd44cb805d04960aec0f18161150a35c20fec00505c201740fbc03319920a040d9405d846a0dd44cb8c2c80871b8c2ad855d0dae017402188a2832307dc136825a8087051c273808b1a0e12bc0fe85af17aa010c075c6090925010e62f8c630a060cec1998c590b2219144878ce10322204402187d50d4e03ac1cc8a4c8a0722144418b93108907f60a384e70a061c7c52a84c900d601cc147876103f91c7e44884e7131a21f46228ce1015e295428540eb857a0c346198af919c2204406980ea8a07051c2738d0710ce21f415e850319d2109c6c68e2e8a07140c448414789ce2fc403a82e31a2e051a281c30d011612bc2788abb0ca6051c4338c0f19c20af457c8811007e034c3b4806513c61ed438f414789ce0b8c47d80e50d6d017637188a30dc2234444886e10dc6156c2ae86d700ba284452a8bc31572051c5a7863303fa18a421985030aba156c01c8dab001a3734198804b1be12d3e00b883510fa314416287830f021da44c08c331bc22d644334a119422228a521c81100a61f5461384ca9423050450847a59122138c468830d0f4a20f4415883b0f7a16444138cb1032a3292508c8d1112220d43d2cb4f10f908e655f88d518b219144488d8d181d01762ad86e10dc60174508860b0472124e27187a484731b84371855b17de361c521405d8dc61b842ad8bef0aba2aec51f81b51486138c30786b705763414455888b105e22b445388a910c200e46d7865f0bd22be41198a6d14de08e402e84930ddd341655d88d11a1e23544488ca5981e204440b8b690faa1c0402984cb0756293441d8c5111052fbe6528a111962005c5ac4a11802a2fbc508889097df138c3048bc317de14cc24e4ca5957628fc65888a3194a2342658c4e3131532964488c0f1026205c51987011a0a31446894a3f9576228c687842711aa28fc62c865f0bd235540818847104e2d3e5a78c0e992719145364a859022205c38a8701150a0be25f2cb1f05f12dc65b8888b187221825b8caeb16d3204440b87150e02301c17c4b23900236aa575cd430772217a572c39b0c612b767088898942328444b38df2952f0f2459786b519b52a1618e82929487224437188671a86290c409850f1466228c68282bd19c230e405780531509290e68388911b5e219c7048813102e28cc38088a31a0a275c09c833b1486235c0468add10712a166f484cc94232244451830d157e281e09e8df30c6e284441e885711ce22ac134812f140d28466f98d07027a2f9471f87f314c62a1444f49378ca60392498c67f047519d633e8da28c770fac69342198fc60f9c24c8218856f31fc1d38d2683eb18140d282d9190200342f0895d074e0ae464785810d6d074e31985bb1575072633f863080fb007c017807d0aba0dbc3718cf30dc20a2c062836f0aba00cc13f8507126e08ac575407d83920a1403e41c98dc600ba03ec28d00f905ae005803907d61a1c572407d805e18ec044801f056e180c30280190bfa179c2ad854303a600e42aa86af0d6209fc69788d700fa2314450884d1162231c0e4883280fb2aec0b58d5900fa24f44098c93164505ae54088110faa1c5403e81f510d901f6490807d109605ac43142b785160a3415b436d85c6203a15bc1d3005e18ec54b80890ab6007c01c868706da00342ee83a70bbe1f9c13f81a300320adc4988674856f0adc2854931818229ec498891714212a5e017863b0ab6007c01c89098d0e00341f285dc8c770a3431d828b003e17f40e9828d003e00bc5228909007129161b68c7c8c770a2c31d4a118d66028a498c0c114f60514052467589de291231dc02f003e14c6006840d1b4231f401c440d8d0a0fa42ee41d38dc200ba063cbe1110500be017840d0a620a2c00f8559018e17f454b40c7805e031c2068285023e14c4145827f022604742ac801f0c760a34006843b176e34540e983a30b7e)) (q (ReplayFast.packedGroup 6 0x109c56381c7114e227c59c882e838f2afc4278a4f04d2190c0e383f910c5109e47288b9167220ea208c6d700720fc60d18c8085ef03240d0801708221b8413f8007051603243718b13051a0bda0d0c6e10192001c37184e703422c74557855d0032245c02342f78ca6008c0c482f7148a1b7c34283f1007110460038a450dc21b8c3028cc9033e0a340068411081a14d429e44118a620dbc1f8c0c512810dfe13f8375851a336a009c31d0025068637080c9000e171437184e7028e2c7435b84c71576006428781a102361b7c32e817b16760dae44f88ad10c221241b3c593148d05ee4e1852f0faa05ec3f8898107720dfa0d0c333008d03260038287019219ec1448285001a10ec3f58ca11836347a064c28701920b6c16c82d303420a2454b800c8343032400381a106ce156c6b989390d0e2ed21b3c04305661ac42f041a185a60b6c35984268193001c14380c9002e06842fe827d051200341e48b2f06ea0d9a0d0c0070342092e1cd824b09822edc48986af06b335cc693424b926e1ada0d0c00701920a1400b81a10496156c2ae86af0dae123401c424b800e0a1c3718cbf0d5e194c0fb827904fa0cc40fe8b128193001c2738c31019107f61048d6c82f7270c65486970d3205ec6a886430082214a0fbc1a519910686144827d19b5032600386e309ce051c58e86b71576194c07284c70996143c02982851146213c43382c90321001e00386e10dc603242718cc101d607f4125827d03420aec16d86b1198607dc1d58359122a2e1c21c850f0672156c28680af07e20dac44588a9154a21221f8c86f10da17a4281436b863a1afc40588170ede1c044d48387112a04bc416435987e2115a0fbc00703420b6c0fb41a18dc2001c06480eb03fa09f414384e30dc61adc0d0855d0dae0ccc1ac84270782200a1acc35907821044006806b01590d6652a84c683fb001c0648cc109c61b8c0fe82db05a60dac1d58285098a13242878d0f06b234f45fb88110bd21c5456e41fd8ca6001c06484e30dc61adc072828503fa0dae00381f78512032427181f719b507f655d84e30d6e179c660865301ca131c2878361102628cc70c88110e2a051c1b541a1850a0012064c0c9000e07f4144828703421b5c55c800c8343001c12581ed14e1032600381fd0496068435980c90dae263452a8ac8832330e41dc8897040e211a064c00705a60b6409e86b30576064412582a70dc21b8c064842d075630041cd8c1b181a143432e850f015e140c227888b114e2c9c4548daf1925140e6fd8bf710d9113e1058613063a1afc408880b0faa1c543b7829318c238446bc8db9067a07ac0a780d90c5e1d44319873f16d631340b8442d800e109e1448cda834307f400382870342156c36b83ef084e306c40144278ffe200a1cccd4315d6222a1b5c9611c21068600381fd049606440d086b7050e0dac13e8b13004632bc401437186e21b7a1b5cc01098230320d0c61106ea00120c8c0070496139c16d86b70c2200142ad855d0db61b5c4c68039159206840c88ca084970dac3ec41fd800e09f4003824b050e109c1cc86e10dc6113c0fe86af0d660dd41448ab1165d07f64518867063a07f418e8a9b0d6e2bb421682cb0592209a227c24b084e0e64002844f136e2c4a227c00703da092a1b3cb13030207a411485c283fb0aec16c842d098a13242878d3d1026205c5198701167a18dc09e836711ce22ec24a81fc86cf0d9c427442d898e132c287805306ad109e14280068733001c27382db0d6e2bb426384cb00d60a14002855b09fe0fbc5838bca84971b8c37088a3000e2aec329824b09ce051c16d86b710ce179c07284c70996143c03583b9102628cc1cc8005175a19746548ccd11a20e8653188b28733156c27f83ef050e258a125c007050a001c37186e1114607dc433824b05b20dd455d8399083a235448688130fd22b4446b43998a0a143429a805108590dd62ad855d0db600e40d082b905122b0a125cabb06b2243440888130b9a28cc429884b10ae298c42c41f784fa001a09cc31d0271010e1d18c00800f07dc07580070fc2010c46a41fd827a293c42b40438dc2010c43386e31146361c0fe423989ce33a20fbc6e3114608e400386e304da138c1768abb0732051c2d78359049607dc437424b9a1e092c1d043599ab21b72125c24b10b20d64438424b93f2197c081884306ea0c7412543a191061df432f888687330a34271827f11aa2aec66d83ab11a6235c1bacc4d127a204c717886684b71f5434542398dc6228c00382390dc6096c136c28b04da155401c855b0d023462199c14501da3272136c0350e61096e0a384e71576219c18e826d11e622ec44288ed0bea0af412d426d828e219c43e82bd063a194c55d84e70f4e0ba435b80e5098e132c28780530027004c1dc425b8f2a092e5048af88473001c370823904fe23444598835092a155409784d90fb2234c433836f0c8a071401c850f122908e646a8abb0dc2010c43381fd91a222cc18e85ef092a235c32f8a6c83ef215c10386b8808709fc003c6e3114622440038043000a139c35b82e90dc6051c5ea88d5063a21f43de884e81f70c746698afb135204b40a7803f01f506ce5758aa718ad01762fb8bf6800f010c00286e3000e138c35b82bb03ee01740d988a9196222ac44585910c8a17a44308d431486) (ReplayFast.packedGroup 6 0x228c469889116ca12da1b5c00711810626003801f0d0e01f42ae855b0bfa0dac58581891ae60adc2dd89b708562dcc706409b8c0a026a1b5c5ff1a4e0d861f2874286b322cc49088d2866700cc01b8da119e50be617c850c838b04bc0e24311859630e2181c02500462a8432d843b1ba10be623c83a714e50ad630d894f1ac5049e0938aee8567181c11d429f87ca0ea214eca8110e109b6188850684a709cc3f242498032028a094c129179d08ce3f78696838f030c53941b398fe294c2dd842b125d03ee2d980e481932aec4c087091ac629844a88d4e81371a1c11d4079913e21e44ec884a80d70df444a40438fee00e2020c3c91265001e02084e3000e180c3708ce710360aec37184f100d6010c309867b0bba177c1f283e705660574006804b0506013c26584c9080e143c6508a55041633cc19c8997022202940a088a316e223440d9880b102e2a143b7870105f20c7454c80fb1059010e03580070082206c30186e30192010c34282f519460ad436f40438192010400384e319ce180c55d806b0dc2206c371809b078229cc02884e30c06206c6738abb013613142648ca10a1e0f04539804314a6194c15d807918b6057c143815902ba043414085e10662101c11880a504ba228c4688d3d102e1c0417c8be5063a0e340978dcf10590326020800709c6339c3018abb00d61b8440d86e30ab6157436b809b07820324006815d0bbd032627186031036339c55d809b098a0ccc14480c8834320244b986428193180c40d80391a4e177c141804f080e068c5de82ea81370aec27184c70996143c2998053093a106c5ee8cc301362dc2035c04109c6001c30186e1051609b40358a45019200d434289c081930c0c03ccd41098e14cc006849d07ca104a035c00705160104301855b0aba00e414689088087323c21f8a73004a3152020c0070dc60324020867b04da01ac2ad855d008600e46b9825316162b92035c67b19e60bd449483eb077617746918255153d010e020826d000e19ec2ad855d14aa05ac2668db700962eea020c0c9000e1b8c02080430bfa01ac03c83c903120bd45398d730c7601442f080331a362fca0c4c55b0aba18ea03cc9b70b7e328414e8159099a012c147406b800e17f4145827f051a00341e489b70b762cbc6508239099a10ac03c4043834201ac02080c9000e1ac40c48043180200240058b8505c20a3a0d0c06b0736010400386b103122914600840d035d0626020806b0d62001c2ad855d06b101ae0c480410192001c37181c7098e132c3298ca10342051c174806b06620a3c0af8159046209e401b803302d506860e384cb0312010406480070dc6068417a829f19b62ecc0048a728343071c263850f03120d4402080c9000e1b8c2ad855d034218141708cdb0dae002401c83eb0346178a0d0cabb138608ca0c4c00705160d4402080c90dc6062452281c7098e2aec28781a1028e0ba40d686b104920dac454424992fe05ea0d0c1c70dc6010406481a104910bde009886a849704b41c3424984fe0baa0e3c6b30081062602080c90d66131c26580530312051c280850f157615742ad80410576001c35886db00721f9c18383090d8a204438a829510cd062626586e303120686170837483130a7c1754041800e01040c485fd18620f242608cf900a200340ae87e31ae617820c4c0410496001a020c007038e01042fe89b70b763284266865708aa36da020c1c7000e1b8406486e30342005c0c482f50082181458e84d104922aec08b865d05ee143c266850717660a840f4825d11a60d84216c5f511650d8634c8a6f0fe2343453042f786c2204c40a881714661f2438082f7114e22a444f84118bea27a217bc8d105ee125434b857d0bea04bc41d42f790f220c4628888c822f1b7c08b8a730a1a06461d385dc808306240d081c70dc60bdc35b84c709962aec287805311461b8c1b08813102e28cc380800713861b8c06482f50dc22afc468819105f20a0c2088041084f00cc36f811714e6143400583a7153d10460b5803918b600343438c7d074e2fd217bc9c30312071c37086e305ee14146bb841d0dbe197455d8411114e22a444f88ad092a343430a441191a6235c4a887e91ac90bde0e380070312092401986e301921b8428788a30d5e0bda1bfc9c306c2204c51987e913e632a44a8885485ef2aec4e1836111a2204c5198bf30bbe010632e869713e60102124c6e3000e032412482f58d0a3772124c03918fa1abc6d041898dc6001c2ad855d0822071c37080c9138606242638abb0a1e08ce451836111a2204c40b8a330e02213c13489e710f230d44464189800e06842ad855d082205ac2a181c70dc206242ec8283159e24e400680070466134437186af056e142c2878ca10416228c1b088d1102a1f242bb8575025204b45774189800e156c2ae816b0a8603240c4828f001200e41f580070d0e032437186af0662194c2f1824f049208c465084cd00a6228c55d8abf11a6284c5b48d431c5e217a0e3c0070516071c2fe8c3104fe26dc273828d165e328458986d719de0bd42ae81a30071071e0d082f706fe001c2ad855d08221b8413f828d000e0a2c0c484d10aba150c06486e312721a1c00686af056e177c3f389eb031a071c5dc84cc838f194c55d89c30a1e328411883090d8a204440988150faa1d1c51987c90af6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b064fd88b28d73344450e88d48d1b27ec3d58a5c8cff16d45cf46758c8a29d2339c12f09b215f2320ca7d118d18fe02789248c2b197c56646078a22128c4bc460183260e7a0cec347057a067227fc4c709fe0ea22ffc51f1199174e64a8af08b9b2c2c64585e08b970b6454d445d884619cc30d440595aa03d422e83a5080a00a22e1c3c9099a2b542e045b184d217bc24a8011025e15f43e287c70e8e1e6451989f507fe172c52f457b81f60d422b0c6bb12062d222aec4df0e21140e28188148ab7008c29f455584fe224229ec00b161914d646c80070a5d0fb65bb83ed1b7914c628b88ce8a5f33d4460452b90fe0d1c45245038f92140641a88d113fe228a262c517114112de18686c089670f0c27743df83260f7c33485d2895b30e46f18af8893b22042a3887e891b29946de86ce88e72c5c5df4457857a004a084c8f50be222240c98d3f057e1aec72888110ed2042444488f51a7e064c157444f82aa2c32225cbc7116e135c41c419d863a067221fc9f310322992213cc7f087d10560f381e504e6062a1b1c99918160d8c4ae4413880600e2206c561000e1592203c4ed1315100e0d1827103cd0fae10b8cf100510226004808886ff1f4c51581650c7e26042c98a5113be112c192878b0e1612a4295437180ee0b8c2738c9f01590dae25188e2867b17f43f18caa85eb057c555862b08aa18c20dbc31d04d22d041c240dd863a0d1c51a80dd102e1c543b48701052606dc543427990ea30cc42e422182ba1f8c2ef867f0c422edc01c41a98dae1b64090416b800e18c40af8ae1172a00dc0198cac81ff088460b40fd81fe03f41564117919a396c47840078dc2001a064c68306e1026e3008616809f192454e40439b5e217a003c007009e05ac00f80430cf6026c5858117067a03220a6c895095a217a08bc007003e0f9c0a640c98136001c00f85fd008619ec2ef816b17e6001c00f80430cf6026c585807d009e33cc49480c907d61b8c2fe85df06721bcc0cf800d05062f6208acd431121026e003807d02d6013c00f804319e619ec37181151232026c30185df0a0e08ac2368b790c55045619e8439151e362c33a409b800e013c00f80430cf601f4679892902d603241f583bb0bba18145f94043800e007c02185fd02d6045c08a828903521a1404d4115800e007c0278043022e05ac064809b822a026a119c30d186a246c360409b8bfa27044ad809a822f010c0278117029b001c00f85fd081a1f8c064895f0512389208bc16b00720456003801f008617f40d9804f0a0a14341158b73017a053401440c9800e01f400f86e305e9010e08a8007003e013c6248473019204c402140c9900a33641f284148087013c00384731892045c08a8abb00861b8c01a807d003e032453981fd815e228c4488ce110f9032632e860307ca0ea4209841d09da03243c088a311a2224470288130fd20dac628883f12a220ea0d5c59318c9045608b86d900861b8c01a800700fa007c0b5804f189206ac08a850f0a0e2edc0fe817b874e0faa08ac007009e312432e8abb00861b8c01a807d003e05ac13c876d022a07f4539850d0a0e1074217854101de048404184ef157608cc2f089a5034a05ea119cabb0c0a0dfa0fec653018602f413e8287066200341d48bd7005207f430288fe822b010c371865d000e2aec13c876d003e013c2ed82f904fa045415c82d902f506ae08b865d1576010c371800700fa013c201850f1bf2141c5db80af083a08cc0d5876c8807001c55d81170cba010c07c801f0b8a09e44688afd11a622cc2fa805883572aec67081aa84f3231c13782791161045e021804f0dbe0dcc01a8007003e109c08b43878c06270213cc5f51ca1010e003801f02d6013c624804300fa354c1c341fd84f207f21c3c007003e05ac02789bf0dbd08ce46588c704de22c42fa823312a10dd61158203182d0dae44389511105056e0ad81ac867b337467943038ae21a720f7c30b067a07bc3f68b14856704bc4184255833e1f8a0d5cae917f50626462890b11c905ae0278033000e007c343807d18fa09540c4803702d60ccc4cd83ba82d700dc003801f0d0e013c63e8255006601f40c48a7302d6180c6d0416b806600dc0b58d808343223c44a8897146222320c4c0090bca02961d38c5a809f156c2ae804f0071026e2fe8d26809f013c04d8007003e1a0c2aa855d0ab606ac5da85df0bfa180c1f582890876280c1818dd50406383204dc04f000e007c02886e30aaa22444518d2910fa213c1868c2e810b2eac3c040518c0a24c2027c6e3000e150c03e804f00a2156c2ae801f010a026c1b68d0904fa029445188d311ae21f441a8d5d06760b1448d8ca6814b2254445882d025e1902042c8d70136230444885e7010a1a1c0d0409b8136270a028c2b3009f001c00f86870ab617f458581890bbe06ac0d181a7165e35cc203840312120f34618804f00a2012c1758de9014a03bc2a042b391ae001c00f855b0aba01f41b5837504fa0e1c1b682b31122234445188d3109e21f441a833b083e387c3c042b3800e007c34382b2870f026c46888a311a622cc4278635124209a41bec4b313cd0dd634383750c06224404281a1891a228c0d0833b10ce234c427830b0eb90686441885d03422112042c08511461bcc1be833b17b10df63798881173a21721bac09b10ce) (ReplayFast.packedGroup 6 0x18142ee83e5022e2aec0d0819b0dca04520cdc1a11576194c00f8605029a0644003824d001607d40218c81005e17741f28117034631b410481d1002e2e040f381e904ba1b941f68b67121a066c48d8b1e83cf2e040b081e70dca2d9a0f3c90d063a066c50c41d1800e00bc17281cd03a20cc411883d903fa1422021c007003e0534005824d03ea0de401781a11576181432e82191b2e068c4f583e5002e045c0f381e305760b940b0848d103e207438a89811c2a358c48680428433007c3028191000e00bc636868f006a1fdc10c83db154614220fac01f0c0a001c01781f5133200d4019868e849b001c0a6801f03421814017824d07ca13bc15b81aa849b17840d281ab835622441898866829b007c55d81a10c0a001c017800d04aa067c4a985df0d1e093412b85ff050e06ac0a682e51a59053645188c11b5e05322ffc007003e181412a819f0bbe1a3c12680171259095e00f8605001a067c2ef865d000e00bc372828711b204561f683790d9e20744c081148343007c302800717be0b8414185ff0342065c12b84ef08120f9431e800c8343007c30287430322007c14187430bfe2f7c62481a08bff0b8400f8bdf0c0a16042748585002e18f400685050323001c217819083572aec1bc864111ee23ac47885350bfe06aa320c87d11ae224409886610e05112645988d311a2392c46b43598faa0d6409a426f915e23ac42d8b09117d04d64588641118e17d4137411786f223dc29a813511e2045c224442791ae2a4c42742b785b22c72137c8cd04de21ec6b381dc83230adc0c88426856f11f43478e0f00660ada41ec0bf001918d600388d886fb17ec134863506fa190a063c6a10d56031c43c478f8ace06fc2e28dad107a22343c7889292171ab43338d5e92131ab42e28861108621cc5c183470c01240e35682a718be0d1c1cf831d077e064c611851710a115862fd83b70ac123fe16486ab01b91586322856091f7182c4dc42dd920e0b7451a46dd978e275425c86dd1075225e28b81b691171e045e448478b1a210241ec8cd11921aa46bd48039142229c4ea882e88e30c7451a88110f5a1c5461f8470832b06544a48860900320f446f88e719be21ba3ffc42316a501c603888c28feb237c25188c88fdf20cc25188368fdb36cc466447387da2244468883510ce228c43e847313591f96404899317810dae1b588cc8493092427746dd8dba20ca3f0c66103b91bfe37f832e837b04bc16281bc8c7f0a0431f41278aee049c2ba409b85c2060c04d81e904521f8233fc67f0ec11f860c18a6a82fb002c0be478f8a8e1f02159c2b3113d1a362fd8b5c8ce70b8c2758c308cb3120c206463f84fe0a0c1bd8c86862b182c18a8a9b0b7e103c00b45eb90321b320dec1bd065d176e2638a530a1111fe23f811d0071042624a81088123010459740678122024c01e806681531f8c2f08b0d1ae602a22ebc78f0d7512ce27486e688f31e0c4088c75183218fa1d7c6ed075e249222ac74f1145101e315863108aa10f21f5c4790c610a6e18e829a81eb01cc07a84c8877722e410a88ba875b27ec43186f3140220a21d3c8bb0d1a23b21bbc7f50ae90cbe24a8672865b151c638406d89be09c42648b9100d90c9e63d82dd933a2d7a02bc4a309ae2d7c25c83b300be015c1d6429f8a261e3c53a42718a6e320a0f2c5bd0b7606144c3413f80ee14e4264407b8cf61dec1dd406980d21814140813f00f6076622a8c850fc901ee034828105ba181435b86e50cb201ec22f8283001a068614f84ee80f701a414086e50cb20b741bb86050d6e0a0c006807b0046196c2598a2e827f181437180510cb200bc141800d0f6a10ec5db846119960dda038c547118901a632c8633080e01c43b080690612085c56a832708aa181437286e304fa0de47068af7027e19742ee83dd11b21af4408880b0f3225c40d081d7958a21f209fc90715ee251a034c13f00d20cb409f82a103ae04fc16e81d90bae176c0f2809d12e9076664081d7074e002c0d1827f15c1075e0eb86050bb9075e32c840700e21d842f5862107521d0a09fc13f026e0b7464b81d7006e19f45ed41d780a200e209fc2dd00e20fac22a82a50ec2325c10186590c660cbc13881d90396075c2ef87e30146197433d827d007237d41bc813f11b2241c57b85e593661b320e7c5dd039e1792197c2dd0722367c19c827f04fa38345ca86310cba19ec1bc86e511b2241c3994071804a008c197807119f6196a3ecc5df0fc61a3a3dac039056e260a32cc2dd05020a0c302800d0f6a1f641e4845f0cb20fac03a82a10fc11f6630287b5145e194a3dac7b505420a0403b807500de0b7400687e10fb200a413981e9002e0f9414f87e58c4217723f0c45f078200a400b89ba8fb324c4013845517b60ea414f85db002e07923dacc9b06ef0b7464b83770cb51eae05e850a8f4f001c46747a5956e20d4433884f146a246c51e479b9b6e340428547958012336a3bec15503591dee5bc86308edb001c3b6862b0c522e540138c848edb001c3278651190a2e54318475d8a0a2edc2c085648ea3328468f42458d9a091436847318c0a037a38fc4950a2639421fec5fb0dfa1e6c4fa8a8907f91626444887717d20fb45f1848c854718243fe83cf17ba106c2c482a3099d1c4642c82d9110d1b761db88308d8b131c264845f11f1)) (q (ReplayFast.packedGroup 6 0x215a0d3c8d9120e2bdc29780c11ba630443f640c1982a241c4d940bf8be22142034c6510182069c05e8069017e00ea034c0bd034e030400386510ec217f405f82830432074403482df18620a04006827d08763454250875d09de00645608565022603cc05141d1800e069c37340bf83a21d0a05ec1f1017a194406081d1100a32840d380070ec217f45e1821904420a3c05f8abd03fa159205ec633000e03040d381f503e217f411380bd03aa08c46fc888f10be20b435d84d500c220443d6823b097d08c631980c1034e07d40f88227047a08c4408423d9866169c432423183ea20d4118886684770a1c59842318f5a001c0d380bd037e1a8c0f88633018207d411388c10a3e27520eac23b03aa21d413c81bf10221eb4118423b913a2334420885b10e60b340308c3883ab1aac0df8d7b03aa37e442f85a709aa0184408818b8f5a1c5425f8b1b052d02f60d3800703e207d40c580bd09dd08c635186ab18e502f600381a703e2030431981f51a2a201405e818d0461062e0c58b1c8463236409883790d7620443b4886710fa224441a834d05820aaa05ec00703e2194406085fd043218cc02880391a2a20141bc8761017a0cf432e8621176e143428785430bca2362113c89510d620e44628c33062601844088c390e2a0aec16682c118ce30c4429888102c2302c28e840909dd07d60f881a7044607d44684223800e082612c86e683eb07d40d380c10c66082210cc4390cfa1dec3f14209800e23646b481311122219c6c8884f116617ec24a8e510d921eca0fac1f103ea219a0fec761017a1eac283862116aa2c2a0fac00711b2069c46888c10a3e18cc0608007034e30ac04586f30dce35a41c088b30c9e19445f388150f92202c4b8800701821d84067849513f615f42a1854d0a9622442508737161a0d3c0d2837883e3007c0d380c10ca21d843198ca103a2235400388d911221aa43338bc303e220744108981146630cc0358c0310c507c636689110a86141c05f8bcb10f9079e46687ed10f60c5c46441d59052037c41641d188760f243a841a78ca20f640608761034e02fc283828300961b942c1833101ed069e32883d9034e0034606843b18da01b400f85fd0fce07220d3c1d10502069a0e8c65107b2193c47c855d003e17f411041a78ca20f643b0850b1bda08f43108039050e069c00f84e103a215720d3c00b034e0cf20e8c053018218cc3728867026a12b2060c07d0ec203043288ca1039f33f428541cb807219f44e041678fd601ea031c2c309a61ab428b84a3063a28d416e81ab1022018c02d87ad0d4e0ecc2cd8166821f006408741c78a260cb20d5c9a30525068e08f8da0834314441db85f90fad03ee3c687910e9a1c4c375802103e21524255851480df007c35b85e7000e15ec3fe80fb098e143c03788f711ea22fc4758637092a3874728406f803e1adc003857b0ffa2a6c03781a1050a34e20d0c01f01f6131c28785e70342239c4748e230445068600f80fb098e235c6dd850f0342179c59086371ca106862f381a10fbe1fcc1d041a19b76121a037c01f0d6e03ec2638ca10996001c0d08a9b0bce18d403781851b7609f413f85c1050234fc0028633001a150c27f8dfd07ba207c41087df1466365434b8ca90d122c820d0c01f0af6066e0708610832b328426384c919f20f2c47c419180ea27420c5c2e50dcd03860038d4b014b00bc00386050086029427184df002e0384170863d0ca61b9c201818b03d20a0c0bf8ca1000e00340c88195099a0e8c2828763039d06566508077098600a43fb849f08c5062e0038273071e32843ec81cb054a1d0c0c8879a81c300bc02180a509c6005c302819505ca066c0d28605005e02942718043002e0654172819b033e0e040da8007034207a40b0818b041623640038abb09c6038421688d281c3138c459837911ae234c3308a2b0fa224f43e98971129a204c3f886cf155a358c35d8dff0c7208fc07086ee834300bc052860509c6010c00b819505ca066c0cf818d04ba09cc00388d910ce068443e82c11735068600383791576137c27184af03422dfc47488b711ca17d41bf8d4c8343328400383791576138c43e800703420aac1a6889111a6235c459828d0bea29dc00685430b4506863b58a33116612544f3869b0bea24fa0cdc53d0829065601780a509be053208bc60505b2045a09ac195105621741658876822b21841a38872814b2c741728007014a1b9a061c1150a1a0dec66d40a5814a00bc5ef80430aba0d442968bb31b82142a052c02f163a0b943028007014a0fc409a80390bbe17740cf83e5001a030c0a6852d0ab2176a0a6c0070dcd04d61f385e303aa106424c86e6814b181411d802f163a0b945ef8043000e1b9c2ae83510a5a2ecc1cd8c6d0a11010e27382e9163900be00f804305d2203c0528043003e1814003802f138e1b9a017c04305d2007c01784eb163900be003802f0269029600f804304b21b9400f8605000e00bc09a81a5029a1f8c2b280a4826b04d45f540a58c0a069414485e1014a2c3209ac449026a223a0a6c033006a1a3c55d899911ae04c435d881106b2224208bc51d139a089c0c5404380862aec0d08007005e219c460883500c2228c188889080871b9402181a1000e00bc14481aa822b002401a81c68087001c017814d0016007c021824d03ea) (ReplayFast.packedGroup 6 0x1a43718af7070203442688633119e144c53a880b102a25c43e4857511b2341c00d806300d21d840678633182a1b34349811481a3341c00d8063002e182c03880690ec218cc55785b901a20b94371814b15ee0a2c46c8dd3103a26043db40d191a201a40388761155e0f2400d80631266381c43e8ab7116620d44518891067606f2060c8d91a0e219c050c87d11460d1c0b540638c16124a00dc06300360a140388d92803701a403180710c6634fc00d80dd01d6034431980690142006c37280c081bb028437280dc81a323d443988e310b622244668517057e1aec068893a81bb018c09e801b01420e0469f806900e218cc0df80dd020e1b4440f881d10421da44c08a33021621ac47388811622214a085ca7511be2f3445a410780d22bda026c7c90aee234200dc01b020e0284031807100d21b9431989070a5e2bdc46c887d0d7631c440886670f5a2004464401b8216041c19c80a100c634fc03880690ca21d84327813b009a05643728907037e006c3c7889482b30b9c195839104ea091c357830711f22e82026c0a105ce1d8409d810b0032041c19c806900c601c4328864f0dca14ec4838af70a5e35a40ac832b009a0e4453d8275048e0f4a0accd3f0fda36b46088dd2821702840318d3f00e21824084c4a71a69041e07580a100c634fc03480710ec2033c319813d0dca041c6d687b71026202c51989711ba6127408586cb03ea0d343af825f1129041e3b080a10dca0e04031807100d2033c31982ed027a34fc06e810710d22e0c431886b0a8e17ac4f44107827a041c42981091095041e09e8d3f022a236c4738881116e199c1a9835502b214640c38925120a041c3fc83de830f09941918a2882b30d4c35d8e5118e2204c248856d14661d7c4924115821222ec45a88790cce071a084cba3092a1aec728880b102a199c337866d0d9625c43e488850af229e459c873681bb21cc42d88bf15ce042447540a180d2018c03886510ec218cc050813d01ba05641f68115030e22bc486828b102628cc036826e830f018c3198071014204f40ac81151c66089c45141599a7e05640c38b6d115621844248877057e18020c3c1591a7e061c42e8845110a199c5b5418793f205ac484886e82d7243440589711975056669f827a81bb04f40ac816b1a7e061c06e887f10ba211443d8c5f112d03760c389f903a22e0c333885703aa03720e8c18713f21ccc0ea89031211061e5b688a5098a1cca0accd3f022a09cc0e88e330a56199c11388a1109221dc44f84c518f6064c728881107ea386a050c06300e201a43b08633014205641d5818704e7045469f81d104e638ca08ac11510b909ce333852b044e2284424887704ae131463d85f106a6064c15f8c7118ca3944408859d0b3615b43d687690dda12f401e82ae844f199c1a3857f1089074669f88f510e6238c42d8889115e0dac46685170be204e41a28b6b0686319402d86691689061e03880631a7e1d8405080690c6607440b5c86711c6216c44488af119a145c4fc81b682b301c43048b2f02b216fa050c3cf0ffa138c17589bd0dcd018e03880690c661b840b58907044e02840c380630d6e0aec3718d8d0731095e45284a3114109564358839114e018417b41a794ea26744014187830e018e113816b0dc201c403486e30c12228c46888cf11aa21f443388c1109e018c4594187814205ac370807100d218cc35b82bb0dc6061c2df83ab1146241c46881a7049b0ee453a8868834f219c18e88170e02204c51988110f5a2354460884f1bce33dc2b981a6847b23542f8884e830f1944145818681d321145848878814303a437184ed0141089e03486e10c661b8c1138c43027a2344467884f1166228c53a823b84d208d632a89e681431b840388069014108c64f489f3113d089e370807100d21b8c050416b81d603a637186e100e201a431988d111aa219c4278ab71166228c24a81a70caa0ee2050c8d10f4a228a038c0710dc20282036c53900d9028613f827d00e219443b0822705c22d640c183151536296430580a1012e027415282390b7e03a46cc816b03531a0c34081a90071013607b804d0145089e13f827d043201c2110c33b196d0866371821790fa2354448884f0e3a228a0fec8cf1182274c53a407980f222320f8c235198d01c613f807083cf21f41a388a283a3235433386cf103a20844c08a3303a22b344528c7b114107464268c7b10a1069e2f88a4e80e301a43b0864f0c6601c403b88d9034e0b7c10b827d054a34fc2dc84cd0a1e14e457b89b31ba5069e038876104fa1b9c46c80770a72137c0d384cf0b661adc15d88d507da34fc4d7881f0cce1b3a038c0690c6609f403886e7034e079c29481d0834f0b840c1831509d62a6a038c64f042e0b7c13e80690c66069c2f386090c1616d433f82a500a61b9448386bb102a1ec4038836b11d623345e384ba80e3241c35d88111a7e01c442b8853109a212c0fa87c080e321f43ef87ad1a7e241c35d880b12e2374c038844b09761a940f841a785be34fc35b86e509a2069a0fac8530a8e21420f8c7f50cce27f20e8c13d1a420fb41eb88c103a2145c0f88cfe83cf0aec16f82d307da0f5c69f81d103aa079c28b88510be207c20f3cd3f077e079a0f8c85111262294333843e83ab33fc46441d18d761ccc40b8b6d0e02199c44c8885186a))) (q (q (ReplayFast.packedGroup 6 0x91c6b480e91182292452583ab145e234a1dcc371069209440038b6f0a6a08d646b88b311a22adc45184950c6e289c409881514661f2412f832f109e010c41a41898cba019c1a48371046a0a6c6b48b6f0a6a0944003890701d223a445388b7118a214c31b8a27149209a42fd881110260eac0c487471466097c2df85df07f205844da40e9914622cc46b8907109e09a42fd863701d108d645988d100ce0eb41dc823510690ee61b888a2846b19741a4829b046a213a1d9c63714e908d626c84950692019c32e8011059e08d2049c2cf002217ec09784d9092a1cac3ce87c901262d34197805313c108d62fd85dd0bbe0f740c68234875b0b6c12341558b7e0554597437d85ce091a1b8cb6f06cf1b8c46c423b8c6e08ca11ac3ff12d627d20d0ca351c5e2b62092c2cb0cba0c740978cd3071a0ce434a86df0a8615e2033c06716de18d2033c8d700ce1b8c33088d880cf019c46b8661189d019e1a485fd157618141d685e700ce23bc45e885911c222b4474823b0ce9019e1a485fd157618141d685e700ce049442988e5114e25ec4354125909e04940b482070a2623741be886882d3144c4524125824a22a444f836710c10496134820701d308d45134067869217f455d83ad0c0a00642f386630cca03a442988b711ca229c2c9806710720644483818900b9019e30288530bfa239446d82910bce049428b851b0a32019c198855480cf004416785931022204c3ea8729146628ac2d48067149d049600882cf04d2164c02e8a51076a0edc4088813102e1f543948a330e0228ac527812b00cf05a41fb86f7124a1c8c482812500cd03a600c80e910a2212c42a88490a26164c5f08675109a20540c887c9065e209a074cabb0522006407489070a261494291851f0322229445a88dd106e125412f82cf025e004426c87f30fe21ca44c084dd1602019a074c0190b8a03a445488a5113e164c0d08675092a2284408881503221e643e4882f16720f8c2a4896881d309a41b883b3059e1bfc45a88b90cea204440988170faa28cc3808a2b149e107c095816915de09f41a280e8876720ec41b88310cea125432a825e86e309a400c81911596204c519827d01d209fc16185d31121064617184e706e20642075c4d901d50eb646b860312cd0e8631b8b34873f125461e422785b206943738403044e1f621ccc66112a10e3e26583c90e85078e0f182a4870301940008a3884ab0f3c30484e30836105c23a825486ff147c4bc434b8326061a0f1c5c30e850756363834a82c706040f140c99a7e058c6dd837b019e03240ea826906fe145c695887b077e232c1a38a3b0c6e13cc64c437f90fe23846ff87db16510dee1bd8877108a2214443836917fa18521bdc37b1c660d1c71d8e230a4d0dee6dd8af30e66207c31b8769115a23cc42c836b85862f421acc0f1060d0896112830686972184437885d13f224221a4c96711ad0cf63358a4086631914607432d99ca38ba18bc5170e910b1e4c28829058e217218ac3a3165d0c4658c80a885ef0b3433b40578a2e015a16ec07d10ca31ec43442b59122234c433864501be30cc408884f0faa17dc675429b8c0a2662103c8b91096227c1038862852f301435f428f8aa20d2c368428d863a2d82144c2db101d0a0e03082dc84f701a440280ff0b7909e6302804b138e0a1c13e8017022d09d62698d3284e71974399426f88ce0e2c507838d068e241418f8679124a111c5634267868a04941c5426589ce309212fc5fb149d089e4028c0d0876065c1134257859e004437e83fd163626aa12ac45b134109361798b24848f139c35b4207840e2432113cbb7081907f633783490d9d07963b081e483eb14bc0fe41d18d8e11ca0e2c613056906f600587b4833b1aac0ce41b79a8a374a0d3cd450da9061e355839e82071644081416b859206da0b3c67b02cd056600588fa82770b2c14d41158b321172085ca211265033633d862880973364402400d80960032004c0090199032e00480ca810f002404341079192223c2d6840a81d70b3c2d840cf90a2145c42640c9898a2292060c82f104e2c5441640a1806e00cc20680c8802701a43b080cf0c6601c400d80630026016c30580a10dca271c06040a19a4203ac27486e50b96219c05088d881d7230472780d1919e20d4193806110cd016e3198761019e01a4038801b00c61b84009c8c100b6241c29780130d76204440987ad1466034452c88a31ad2233c46a88d1116615242a285ef076603765e789e681a314bc68484bb1a4a250a009c9070d76016c483801311a2255c40a87c913f6140c035cc431165004e46888150f92241c4fd88b314b2228c00983ac80b7241c3718af70d76202c4b886b911b1004e09a82550c1606d402d80131895016e4528257034d004e12688111026205c3d68a330e022c0c3f7882b08e21ab4009816118ca016c2df86e90756276c13384b90ae6171a031c01b0472006c038863300c61b9426f85cb0dc20302031c01b00c601a431980d10b96134403586e315ee348446888cf0a2629d4405881512e21f242ba84951176287445f406b803603442e584d1050a018c305807100d218cc1438289001a0f242df816101d621ac4538839112a01ac165899f12c9034600d806300e201a431980d109a2037446880eb90ce2adc4598835114612540e240dd91a2) (ReplayFast.packedGroup 6 0xb43ad8313119e0a8c0f684cc817300b405c88d30d8e00b42fe80e906fa005c01683130eb626043638c330c6617f42de816105260a6407486bf0a4a0bb44b7850f089a12bc3b88a8109b615a437b874d0e460e0416682c102622b641b4822710b104c62fe8cb907922c3443e81a504f6214205cc981186618cc3ad831311ca17f42de8cb906fa05841e4883905260b044028880805b1d6c4c0831305220bb4016801f0172035c460813116a223945408c3311d218cc65c8b2502c20bcc14c8d9902a2250a098c9811b95035e37280b98056228a016c02b130200b445286e500cb241c50f402d918226041898b608057260451a8771068226a406b890d089a2bec5d486c70eb60c4c0c2803f0e1e1c2c38387410eaa1c84396802d121e0b7414982c90596019418b84b5017200ac0a9878b109e04c41bc88d3106a13ac2e542dd829e05c451a80d7068238bc58a80d90efe00ac3378971017213d4369402d9302243451a844d0ee20d044d480d717520c4c3ad8afb030a1c2c390870f0e8200fc31986c7095e0194165896502c2053c16e8809005a234c2208d2085bb19140b84185852a0a64164814f0e1e243c0c242a380a60a640b08b2484df0f0461284ca84b734dc5a3850a84ab033c5924201976e103428241f98b7626dc32b41d58992132c20283d4830b1d040b841558a5a0802067c177030200a441e8abc817f079c367405d8c8a1aec405897110221eb436686d1048a19b408289050f42017422183b10851017602e84bd007e1efa042c0850c06006c6a54085803609546a5401b91b2021400d80cf017e1b9457b890717da04263ba881c817f042405f40cf817e042400f40bf803602fc067807d11222304433884f106a235c18982cd00c2335a067c8c1003602fc04286e51a12235c31b80d08037021400d80cf003e01f405e825911222c940b087050d462304433884f106a0b34372837f11a1033e067801b8c12042400d85bd027716ec0c2863e8213182412a40cf810a032412c80cf0dca342414288911182219c427883505ee233a067c0850c120de408440c98c12006c0ea4085810a032430480cf03f201f4433852f1182228c4678835063a2d84408871502aa2c6c09d41f991b22244451834110ce213c19688d6819f033c30481f900fa09ea0fcc0c911b207e444888a30682230443388cf109e145c0b541f9850a033a0aac7ad00c214c425e40cf8192021417585290dcd0326042860911b2033c3d180c916de055403e889107da0de4532881d104a260438088a3061a2a041c2826910b1055630480cf06f223640648b6f1182079c367881d1302233c28b81f88193182406782550191033e25989a4819309fc69f80850f46006c30485bb02aa007c00a88d9112203241f680cf0c56197424084771c161064274890682ab007c56b89c48193224400f88d903d609f43d183ed0192033e424887711562db41a540c99a7e0c340648857019e199c70540c99a7e09a45d78b990b11021617780bf0c12096c10480850932065c63f83e70cfa1212042c25b188602fc30480c9146e05541bc88d904de22441f680df114636bc421885d04d20214403426f80fa0a2c56b8b3f0359032612d8609188609bc1f2880f05761974499837911b222444518daf019109be2e6815d0bc1096e05f86090036007c0eac5bd0b761f2c1e683c303a9088e111867484ab09f46c187428447096c40841f580ea0e3a0eac62b0c5e11f421e40c9868228b406f882510861c0459640bf83aa12bc11188d900be310c06480bf06d221fc43b807d11220de43a740c9895e0964372801f120e236c57a8254817f236435581d5095e088c02f8c4314b202fc1b683610c6e032403e845511210326452834910cd02fe00f80c9017e237a0eac1f504de1b9446c805f188613b416e82a30ffa0ba40ea8361910e22b471d887110b21aac3c441d58ffa0ba427686e5188621f446c805f03aa228c1a4c6ab068e38bc4d886ce83ab0a8c46c8ce703a90b7602f8c4310f6232c45086ab0c6e0d1c3a786cf112220744c0890d05de0b72137c0e9118907d646c805f1886159c07481f510f6230c4658637038d09566218d451b0e3022111c8d905de145c1118c431a8a13b42d7815106f5088e46c8c4309da09642d7821190ce21f442788ff114507d6111801e824b08f424340e981d2054437340fb81f60842087c2e1153503a63fe86e705ca005412a409381261e1a033c36d021d017e5b78c4f16de236400388d101d20d2437188a300be21f4144804b04fa1e9202fc0e90692019c32e805f06c2177202fc8a300be213c1618269054e2dbc46c88d70c6e03a41a4865d10ce25ec2e988d3112231e412f8bf280bf2dbc07483490de6228c46888d9000e233c28988d70c6e171441a812f058a0494658853511822b2c6848a491022205440b81f507561f543e4870100be28bc2be850111a61a54349854904dd04964688007119e144c43381a1102a205c3e487010249097e01b8033081a2912128c4e319cd08d645988c10313292c46940e986e2019c1a482510312001c1dc88d7119e22cc468887d156e228c31b8495046a219c0748017106a0cbc3e187c7130228cc33a825f11a6026c42742359166228c55b88d7063a0af40d5823502c235a44608a4914962dec46940e9956e234445988d705c6)) (q (ReplayFast.packedGroup 6 0x164400088670c8a17a4487831d1022204c4058ba70faa1f7c519876f189a1a2c232816511a2152438b87930952071401886ad0d4d00c6018875511aa150c43e81990ba219744b380d9010107161ca83e10e3e172438c416f850a2242000c29100022e92040cbad0dbe224419c82f08003053446788d10a8a152457b86450202235445185e90b4a0da44098a3305ee1c5c39f8727102e1c0440887df0ed2088c2c881b50a86071432e86df0672000418f82130d3e15c41c440018d5a05bc63b80010562020415541c58d5a173c6098c768137060c04d41a199622302080c1010a86053457b81f710fa060446b805f119e228c0e28183034107160808543029a2bdc0fb887d0302235c02f88cf1146026c0d0cabb038a155204dc60512ea026c2df8099081e01ea080c543029a2bdc0fb887d0302235c02f86050b8a06d445188670c6e0c740d0881110261c543b487e9057a310460383810416254430d861f0202167c2d0820f055e05c401e86f48417058446b814d00be233c451842309e6109436185930b42234c2df85bd0856117c014820b02e21cec375803d092d0e060a68af70302228c46788670342204438a854303ee21f415e8c071882205c38088130fd20c7446b863700be1814350861b144623442118421084a083c0a78549123a23040ac8835025e2a0c5e7838c83ef181416c8cbf034a0adc02581f7002e025c14d86d90571071618688d30b26338427c81c486ff1b1c57b854316e908ae236822b16f202521bdc43319890dde64884b68207040c4274231846227a44254371892a22ea1b4c8d31a9619d43d340fb8cbe2b4430e864701f61a621b0c92308190d3e322826916c5045e143811683b70a1c0ed415985d2091a04ecb0510320d3a03dc60b02b20b840c1810f0296005c04e807b054a1d0c39c85bf045e0f1c03886568297060c30582e1013609f40a5435d875224ca01bc037006610320ccc7170e8a06621a5c44f0b79096e31b825a847721f4451884f11ae2adc11d432f865e219a0fac4e703e90cde3708d4a865f2d2c427411983260462196c0270ab50cae0348b24865319ec570431b8cfa18c218ac037006618ea17cc8d3084e228a12dc49506ee27a210fc03717e61f8a102c8351146269c45941db822e330400b419f93de27ac0fb40c191220d045e080c082c7058c42440c584720b943fe8017013203120b1c5fb113d05562fd88b2826f17ec4274119983e27dc5434113879e118422c81db172d031613e8b58818708a40b1409f833e14f204cc18317be0b8451784c303c5025632e862b00bd002e003800b02aa1b9a005c93300160464062827f062a027c14282f9012a04dc06180070d5e03846468d4a812b0d74062809f0a0e14cc1e98abd043e0c5401a850d14a60ca4142812107221c6c04c80950995027e18a835d04fe24cc00580c502260c6c5db825b085e1334263820506560f4c011821f184a027c1c8431b862a0a14089835d018a00cc08c8ca10a660ca41e9821f07220c6c1728bf28637044c0038033063627943ec431b800e352a18ac35d1266031421d8bb7191232840fd83d2859b2aec35d4225859a228a102c00b006632841028bb7099a29fc21780f106560cda08cc0c500660a2c08c8ca1157a2edc02084cd126610bc21d8029040a03c453f411980820a2c062831504fe26dc30581190b8208bc1124315800e23640628339023e0d7428389b70a1e17f41c98da7101a202c13f87b885ef19ac44d42ed8eee26044838a270d761afc27e84fb0c96192406a839d08d21e7a074c0e90035092e18d824a85d736a446a42dd80ba23b2168c84f03260b0c48542cd833a219a163c857042a2152151c50f0421017628b84a30c8a175c35d880b12e21cd44f6805d09f905a63a184e500ea05a203dc2e3186217f4339809b145e185c0c1827f013a366422f8c9703561b9c03d86568533145c11a42558bba368c0bd8aa083e7224438680af1039072e0d886ba830b0834116862a83030614302867b0bbe067c0288180835716fc1d1895e830b181400386e10cf61b8c14d81850086241c174880f1ad2072c546827f0bba3214066863311a2228c43e88cf1182219c53a82bd063a20440d587ad02c22dec67b41d98cea22e20e5cd690d8e14d400389070469061600388cf0cf60a6c43e86e311461b844688835058a1b84302867b0dc60144289818503b214042a18cf306720cbc45981cb06de32dc44841d98a261f0c3e689810e0228d4628855510cd068e33a88d2830b04bc16286050bba134426c8bdf1166219c1f2831d052e24cc19d8890830319ec2ef85dd000e2b840ec8c850c56009c5bc41778c1a060c16841698782132a0a9c31517090546650820080db16ec2de83d102ee06040368028826330a40d640658006236406b89810dc2019206bc00700062362057c0030c6a02bc46740b9832e068a057c00311b21b8455a8981143d00b61728a9a8007035c001402b85220b1c42282c1104d000e4c08dcb13020c4c35f802b0006229c0a681688007234405c898106261b1c35f850f186618cc016875b05da25bc0bc81311a8a000c30588cf054613341e883c9015e09542de85631ac207ca057c02d13020c4c35f850f12de04c4467875b186618cc15184cd0ee20da453380af19f104c6189898112de1afc2878c330c66) (ReplayFast.packedGroup 6 0x1443e88d3158a05263228e648257036c46888cf024e1a4446c854703ae2242093c81d1302068a06dc6e714b2183c46888d900de1344002837902ee219c43e85d5106a147c160818b06ae1f1440f80db0646047612281268193001c064405983020162019c0690066366465c410b89de0ada080c0ed029103a6370837881b3236430585fd1a42037a05cc07d005e021415a40518cba1772017c07d003e00bc40281a50c0a09e402880d9037a1b9c08e80b905a9033e271899080df1b9401680e880b3001c33d85df0bba0f9c1f28407049e056a022c633197100ee01b86de806701a412640058a8602540028059019e2bdc01d807d0bfa06cc022886700de006c0808cb90b7e07e421584610a121d0c61d827d00661df43ec4101807617f4140850513920e8c13e85cc80df00ec2fe81b300fa185c517842b0e860f1c2a08e0c808b00140678af700fa224402c803b0bfa02540d988d911ae016c2a180af103a2d0c43e82d700de06941b1804480df033c46c800515ee01f444880af0fe2016404a88d70c6e213c00d81011165016602d805906cd00160378543019e2bdc46c8059000a09fc3a183c90bb226dc4978750800b17f413f800480b3025402c40cf8dc6016a037c05b00de1b8c57b406f80b601bc172809501c2182c3fe8239002e094c650805f000e2364433854316262af41e483d108a200a40f98287107901be00388d9012a033c448806f00b2024614585fd012101be4278007019e2244142887d00b6025408588d911ae150c46a8671032604ac469828b12660f24597806f05ce1ad43ca406f800e23642a1809511ae213c067889102162354338828510fa064c09588d312660f242cc87fd00de22cc27385f30b9e1f744c08a1504d904ae2cc8d0d0bda1d5a02cc05911a5042e1428378819f213c46c8867012a235c02d80af037e1fc4690837911a20b5c40d83a11165025602d85430dc62bdc46c8095025601a4195810b01fe0bcc448880508661d0c1bc80cf037d025602d86e315ee01f4448803b11b2052c43380af103a053c05e85fd0b7a16ec1798d990036012c028887d02ae0254488414f80b6150c37188d915ee01f4448814b10ce02bc40e803b11a6036415a8dcb0c0a202c3b7880510fa24440a7865d0456177a0a7c05b0dc62bdc46c807d11220c4c1a6837e8297150c02d86e315ee1d0c01d807d01b225f460680690bfa311c2dd412b91a604ac44886c715ee150c322814b0e8609f421d8c0d10fa0de42878533069a09cc550414b91a6016c3638af70256052c322889110ce02bc1898c33103a202c3b782b505ca010c302881b03b621f41a6891106fe1974299825482571b1c57b854300fa19340fd812b0297085446a412b926610ec18d81c9035d016610a88d50c8a1b1c57b854311ae02944278059112209fc43386430fa224f44a688130732162c35d4059842a23543638af7014a235c02f854300b206fc686881d04fa1c3202cc21511aa1b1c57b80a5109e17dc02f88d70c8a016c2a1837911a20b5c2a68d0d00b21fc44608b35103622ca080cb3511a103661ba8c0c80b7053455b805b10221fcc3c188a30002213c0a68af704d2233c2a18a3510ce23442a485450cea234c1d986bb0d7e235c3258649064209f40408707124a21f446a823d0e260b0c19e8303141d02062fe867b19e60ccc5858a37151a321431487eb0c6232f45ca8bad0359016e02d88a30002213c0a68af704d2234455b80d90cba19ec11e808110ce0c741648a351026205c51987010d3a15c41c640818256053457b800100b6036433d823d0c262bf432e88cf11a215142a48ab7010216943ef87471146213c134829102020c7c13e838310fa064c3bc8343038605cc39e8904820309a408087cf106a0bbc459868d0caa1afa095c05b029a2bdc06c80010c262bf455b8769109e228c0b5836b174a219a06cc14d156e2bdc000884f1146150c36f833902d6219c06c814d15ee228c000884f156e016c2a186df067205ac43388d101021eb41348101083e0e141c48835058615bc0fa887d11820a045d68cf70eda0eac58580711a9104063c089810d7d036618685548103053457b88a30002213c134854311a625ec32285f710ce020435d8813102e28cc3808a69149e197436f833911a215c41c5827d1c5902060a68ab680b70534000884f119e228c02f88d70c6e016c4698a690b261fc44c08709183a1aea02dc14d156e235c31b88a30002213c134814d00be233c5138813102e28cc380869b1bfe23442a4857102aa016c43382ef106a0b3c595812b063e09f45778a0f10f9016e13482c90ad50006080814d0002234c3058af711462adc04080d900b6185c2dd8867075628d440887ad0e2a310443e85cb03da134467b88c081b302040a688cf11a215142a481010002234c46a88a300be235c31b8a751022204c38a8a330fd2298c56888b308421bcc41a814b10ce060c06c414b825e0b2c2b58b8f179d0366305810f0502052c20785be8103053457b800111a6182c08081610062235c31b814d15ee040400088d30c16058401888d700be233c46885450a922adc46a88a30d7606d4409881714661fa43808ad10c3a053c5318421041e22cc0b886f30e761d0441a87130e1e04bc130823f06420e22018c05b0b79000608088d5036a05344678af71146)))) (q (q (q (ReplayFast.packedGroup 6 0x5140234097819a10dc49940838a3e2a5413f803e806f18142fe805f059a19542f385fd018d0076010801d016a1b5c14d8285012e007414480b500421b8c00282db000e233c468851f010600dc13e8e08806f00642578d69006e128c408880b102a1eb439a87c9097613ec2bb8053083a048c056816708fe0922041c0210dc60014468851f1c0a020c40a40b5803a025c00282db0042001c46784a311a2147c2578cbf016a19ec342803904fa0a1407c8cd505121b8c69e8e07112206946b488111016022c50687150e6a227c42588bd10c604b427d831903de1ffa05ac021016e0d945d6801d197e234428f81f7016a20543e480b8818f2aec11840b98042234400e80050a3e27ec1b9836506720e1c44f884b02d609f443140b78dbe008205ac0071c0a020454a409784fa234428f80210dc602d440a87c9095e00843718d09000a234428f8500803b0084468851f000a007426880970dc6140c01086e311a2147c13e80b5850a382204bc01d09da22cc0028021000e233c468809700d5022e0108007119e2344035c51f094a2d82025c6e3114500760028021000e233c468851f0dc6025c5b088150f9227ec00e806b01161354280401d91a6234428f80050042001c467809716c2128c405873509fa20443ea804b0d420a144488515016a12c428f8645016e09ac00e85ab05761d4a05bc645189a235204bc0210dc60a1413e8e068097012c0108007119e2d8440a87c911a2001428f89fb10221eb404b886716fa01ae0358834812f008400388cf11a2147c0028b61102a1f244fd82d30ff622ca025c2eb0042001c46784a3131e2d8201fc1b114e900ae28f88a904ea227a010c021007e352c0158285009500ae4688021000a00ac01f8d4b095e007c29788d91a22147c3668b83012e2d440b74097895e007c40888150f5a1f244fd86671176310c40040838f921b02025c81d130212bc01f801f0a5e2364688802b11a2147c4488e09037e00b430584d1182100fe01f88d111b2180c2fe84af0042147c015804b056a01f4297804f9ad208d201fc6e7004212bc46c802b00960b5c35b84d1007e006c12c80b90282034201fc021095e2344015800500960b5c35b84d1007e06fc0b7404b85b22c740d286050dce013c15c804b0fc6042c04180970825013e30281a50fc63342022c0ff100900fe257851f0d4608d445989fb0f8a1f0c3d6898109721aec1d58044805709f4010c379000a12bc015804f11a20084467803300fa224401f88d88067007c03e8032807f147c0848ad28043013c01588d1095e147c251803f004217f46b48c108043234428f88d9007e20744c086bb0a8e128c3bb84fb088a1afc10e84fd01aa208c3e4804f0b4a02dc1cb80210f2227ec1de40b79a7e00fc40f87df0f5a207446888d90a8e128c278804f005612bc28f84b909a2134c5e38ce910f222ec425813d0cce0bb44b6403f91a223642a384a3009e00ac28f80c7007e35ac25c83ab11b234fc366865d0c3206dc00985bb0b8218ac305827f0f9500fe468802b009e031c25185a5095e147c1bc803f0c6632e41d58d69097100fe46c8547048a1b3436884a30a3e29d414f880b08d61cd427e81050e2624143c6872f10fa2b1401f84bd09760e5c22184d3077900fe01f80d3016d031e46c85470946147c3d489770f5a1cd43e188110d761afc06386ab13f621e2063c21d09fa035427d84450da21b34122810508d6249a027c02b024e233c0278d3f11a223642a384a30a3e036c40f88230f5a1f24063811c81b7236446885470d9a147c2a38667074d031e52e80db1175013e4688127119e0464015804e80bb21e452e8882809f052446c8547018e04ac366824500ba147c35f86bb043a19b433a804f110621b453c8a8b124d017646c8547095e031c28f81490946204440a87ad0f9227ec45c886300ba1b7442582e7163a1344548414991b2151c28f80c702561b440a588150f9227ec0a48878829719d446c85470da2220c0a4c34d0aa904ae28f881d104626043e489fb03b1049e257807d112204ac0a4802b11a2147c093827510f1049e09388d8829304ac0a488d0825700ac468851f117204ac41187c9000a27ea095c8d9110612bc03e8891024f00145624119805622cc46988d10a3e00ac09588cf024e20443d684d313e2234446c84af005604ac467807d07da046402d86d08257046446c851f0a8e390c0958a5d0f5a204433a412b90f2307c44f41198a3e20744c081270232233a093c4af00fa2a5208cc51f11b2208c3e48547023204764fd88b88233147c40f87ad14ba22ca06dc5910d4d00ae09388d101b62364257801f119e151c69f851f003602142c38c690056022c16382bf05ba199c0c9811917fe1e5c36681870c961924192882306a60d5457f8aef038100ae2a384a31a7e147c423802b09aa01844ea8607064e0d5c3d4897704360c944b887c30239049e095860301b62364257800506f2053c04282b500fa052c1f383e5024e1b34145865d0bbe101c0ff81ac824f12bc46888d90256036c04282b500fa049c467414b85163232095c0db095e006a06dc14b06f2234446c84af025601f4467854701b6183c09386cd0cba17741f28932829f234428f80e28297236406d81788257224409588d9095e019440e800503ad04ae06d84af11b22344095807d1122) (ReplayFast.packedGroup 6 0x1c4471d883f0df62bca019c6e111b200cc02586a901be05ba025c6e111b2215c0238891050a00ca023c0af111500de020835080671b8446c802b1a7e137c14882a311b2037c4488b91126500be0ce8053099100ae00d88c0803b31fc0bd401b803a1b94019802f005612bc00e86e1006e13ac171801b003e01f458e889107da228c469887d109e0c34161834e80370074275802b05c61adc2f386e106f2006c25788d9119e14bc28b8d4b1146234c43e88b3163a0d1c32283b7109e31ec3998c6f17ee0b0c408866f0cda15442cb859500b21da438b86f1097a00f601e82ac806f00bc00d84af1c9e00dc467852f053100de00e86e106f200bc25788d900fa0fb401b80e105f100de43e88a3095e01f4448801d0dc20fb400f802f003600dc32e8bab0f0230d4427860519020dec12a4037803a1b841bc88d902821d3a017c01b006600bc2fe802b095e01ec0be85cd0356058400e86730f461b8446c85671c9e0de4451887d116620d442783471356095c0aa826900221d2c3d7876b0f0a20843ce818f04ce098c05f89ad03fa11bc02b8552806709f4015402f895e00ac00d807b003a1b8446c88a311aa0b4443e402b8056007437088d9095e00bc019807d056900ce015801b005e007401988b90c8a1b941034033919e145c01780370056006c25780331c9a135c4148561104d00ce4678517094600ac0c4402f803600dc00b80330056007437088d9095e00bc08b88cf0b1a0eec634851700c2135c5af87ad102228d43728d02806f00cc015801d0dc223642758037056e05e201bc01d0dca00ac01d4033803a1b94433802b095e007437088d9006613ac025807d119e011c01b404b803a00ac433803309d61b84025804785d22c746a54033803a1b8425788d9026a011c00f807d11220fb40328767103a013c35582ab122200cc06f404f910620ac32280610959011e02788ce806719740c68c80805700cc01588cf008e00743728b37009d011e4678517003a1b8446c86e5042100ce433801d0dc200cc06c816e8067007437289c70056219c467801b1146145c251828d10221eb441a80610976135c459402b803a1b94257801b006601f400e86e111b2011c4488e0700561e041974047895e007c2fe801b0066007402381b300ba0adc2c285810a090176074801c808f12bc03e801d0dca381c448801b00661b8446c805f0056207451688a2805712bc4c080650539006e257801d0dc2236427480470ff6006c0378b5700560174467801f00fa22441bc806b017e2074032886680d719745b78cef017a0734592405d803a13a4370804700de12bc015801b16ae1bcc02740598f521eb44b88479131207f41478904809f219c41a851700c2228c09c887c808f12bc00e86e109d200ac43384af003a1b84274802b008e013c7038891009616bc41a806100b20b2c0a08c3880b3007437088d91a0622a415b8645026a2be2027c6e50039012e15a88d8808f007437284af003a1b84274802b00fa233c28b80470396204438a88670b5e228c00e86e1063a352c41a82b7186e21f2023c01d0dc212bc274802b0077219c469884f12f6228a01bc517042100ae4c580848043017c50d82cc803b23440108007119e001402388910a3e12bc01d801d1a12228c2808a0b062d007601b803b003a00ac02384ed0b5e085a01bc03b11a2008400388cf003a00ac01b8047095e35a4025807b042d012e251851f095e08d2023c27f006f00ac00e8021000e233c25188d1006e341c1b482eb131d00de433801d0056235401b8d07000a008400388cf0946234428f803b114628d418e881100d61a9c45985990de6032446b403790ce20d40108007119e234428f8b7d0f5a204451a804a805700843718059005612bc6848021000e233c25188d10a3e00dc3018234806f0164027802b095e3424002801d0042234428f80470cf600dc03c85de80b3013c00e8021000e17f402c867b01021b6c01b4059804217f4371802b095e34240028007119e128c468851f00b20eac25c89770f86140202cc4af1a12147c0e985030d75013e01584af1a12008400388cf009e1b8c04d88a310ce0a0c41a404f8042060401584af1a120014468851f0dc6011e28182cc80771b8c010402b804200ac37186f300560084301801d00b2001c01d8c8d07ca24cc05a403b80420074015860300b2001c14580b4806f00ec5f985de80572344023801d0042001c46784a30a3e1b8c02785fd0c0a1ac435780370056006433d8cf30106150c408880b102a1eb439a87c900ba13ec4fd841d10960334622823318a6224448b828b04be02ac23f8a9e809f0084023801d009e060433d8cf30bba177c0cb803b0261013e01086e311a2001c46780970116013a04bc047016e007401084af0076025c5858a370efa06aa05bc0210d0e1b8c00e8007095e025c188827f016b08ec448409791a2008400388cf009f128c28f804e808f007401086e30db2011c1b686030de6016402f807918f206e2023c0210dc6001c46784a311a2147c023804f0117026c00280210dc6228c4598867063a022a027c4af009d011e02380210db2177c00e807982ba33b2023c0210db61b8c00e8007119e234428f85fd0c0a1ac4357802b0032046c01b80831022205c3d6870100ba011c448830d186a01e452e8854808f291401c809718a6)) (q (ReplayFast.packedGroup 6 0xac3028251013e18140158043004a010465c81f908c20032014c0fd068a0a5a012c01b118224cc01a809b060a009431783a500522f145d84029806a0c14012862f074a10c402e827f005214fc0324029806a0c14012862f074a137c2658053006d009601a8305004a197404d828510fa18cc0148bc508c200fc3728038807f143c43e80390dc223641bc81e70e6500e628780950a7e31c431a402984fe00d401484cd098e039c1324029806a0bf413f828b004a026c1e283c1079208b401c8029045200fc2648053184a021c1be86e513ca043402680ca810f09fc142887d010e1b8406a40878dce001c46788d10a2602f201fc27f006a0bf404d84df09ce050c01f404d8cb2369201fc0170d661abc1c880c8807300943108633006a0c1432e809b050a1d6405580bb09be24ac46c837915ee1b344108a3311a2234c20888b2806b009404d893304fe00d43118307045e2b5401c83c50792196a01cc4cd098e03c4132403592660a2c01a8039009a132c26684df09ce00fa026c3c501a600a201fc4e309a2017404a82850e3609fc012865d0136143c260853f065a24d42188dd506ba12041f7867b11b20de401f81230d9a013441140738992132c1e2853e80730a2c499805d006a014c01b803880bb02d448f403984fe219c142887d156e00e437180b88073233c46c8af7050a0de4468827f004a197404d8ab70f2e1b34184881d060e26040fd86750052234c1e28934806f09fc142887d0dc21b9406a403581360094499827f0cba0a1443e803501e203cc03980ed060e017438d81ff0c4e00dc1e483a30986021c37088d906f2022401c81210a86271437286cd026a207c3b480ad031a1784302803a815b2a1c4514089890611dc2c74037813600941ae8aaf0902137c27183ef007219ec05b4035813600944998035074a189c5e284cc806b008c012893304fe18bc6ea82fb006a138c2738017006e0334495868107de2c1c1d4820d098203dc09980d8806f0a1404d8025006a139c38d84df09a218bc05a88cf05f6375432e88d906f2157c57b803701ee048c36680df104500de26080ef06ba04844ac403581360094499862f016a37540118aaf099200dc1d583c10a1e14dc0778035010f06a401fc55f024200e433e8d4a806b09fc46780250cba0a140448087006a02b437180cd01b6204401f85e702b2270a06dc1b100f500fe3ea88d1007e204c51988d30f7619146268370815b036c35b80ad003218144e240db91b20b9c174821081a724cc1d28c5c8157008c5e286c4804b02ac499827f051607fc0fd80d3004a18a44808935086206140148aaf09c6139c00b80d98d661abc13b80c983d200ea012c93301b60e8c05581ff01b200e4069830504fe026c14580b503f60a1406484cd098e137c27184e707de1c6c6128101024200942af818101d2196a064c93301b60e8c05581ff01b200e4182827f01360a2c05a81fb050a14dc23080c90052138c27380ef07de1c6c090855f0302080c074c6af02a5037e3e4899511a1036e055862512662c1c55483a881b302ac31289330136306c56f835d0dbe0fa40098d4a81ab089446c40d381560c14499827f013602d40ff82850dc61b942af80d109ce1c6c06984c3184a00940768121007210dc314835d07d2004c55040d3850a026c05581fb016a24cc37280d109ce1c6c371855f060a07fc06984cd01aa18a4218843700522d6c01c40d58136034c2668285015607ec05a89330dca0344273871b0dc6157c18281ff0c4a11841ae802901de048401c83e90026080a069cc1b1265034660d80c9898e2acc23084530c51031e3718d4a816f157c09040b583fe07ec0058ca100720c1449140ab940a02d4055809b04fe24cc31883a5098e139c6128bb306b102d6055805301360a1443e850f178a02dc29f827f0dca02f2055c0b5015602de23084530c5902ae04d80b5178a02aa05ac4c9099a138c0208ae4815724cc60d84cd0996137c29f409b860224cc17f80b704fe026c4678339050a0324318862f0cba02ac31980350222047c1b788d906f2031c05f881d13021ccc28784c707820f1424d80b500f5032649980b704fe026c4678339050a21f41d28437128a031c26384cb0a1e014c05e40c7850a0de446c84d109be139c04a86d110461f2446885130a0102f643380b98272228a05bc93306be23641ad809b119e0a1443e843705fe18c4317831b0cba18cc00981c70dca355a05ac4df0b1d02ae4958b328137026c1ad8b8908723284286894b1841026e0058007050a2ccc0e78ca1140624ca04bc60b0c0a066a045c04303b502162298ab28107260453a4081903a260453a88d080fb23444e188d914ea204440987d514661c7c6548d7f10c6190c425407b94ea1af4435831d114d01e64278155086901ae45388e510d623a42a7885280cb131c13284cc80c719ec691815f07d60bd2030c48b0cd21a5a006c02507a21334612800c80bb2e2c49940598082155a02bcad1022a109407d404f887630345718200809700142bb403791fa24ca019c8a3066e0c7437088d90056137c01981b50472172c54d8d3f009e2dbc025803706922212027c60b00c601b201bc6e111b20c740158033036a08e426f85cb153634fc025859916de18dc717874f1026202c44887e912e200dc56881a7119e13dc2798c648097) (ReplayFast.packedGroup 6 0x1adc2f386f30012002c08340198056004c17180030322091c2738075028e00640ef82a50e8603d4039402980060002009c27d0025007e26c88b28027009c683801f0026005c5ac887d0012000c0058891000a2aec46a88a3001a31ac46c401f80061b9c01388d5000e233c01085130026228c459884f01d620d2009c01b04fa068401380128013009c004801f006e000c48380030036002c44888a10e9220543e48021106604bc684804a801309f401380091962004e00582168013002446c8037004e000c690801317490026013800b00120b8416982168013009c00180090052002c35b80310c2205fc0ba82a1099613241cd8203190d00c6003800b00e216dc1798085098d00a600388cf006e009c26886af005201c409d402980060014010851300162a5440a87c9005100260108007119e144c0058037004e000c00484d10d5e001401885031529002600380370006002c019810100ee09f43a1871b001206a4068403383c600ca01bc00300160b8c0158191048e139c03a81f502d200640ef8033854a0cd40ea402f825a04a2013c0210006002c448801b004e22cc46088a3000a0094186883509b208143e187cd13021c041988b2b11a60264427402786da006c01080030016224446088a3106a206c15d82d30dce21f40038221119d009613e804300cd008e35480251791008600188d0802b000c46880070f4a000e01584df00161b840108023002a172c11c887d07da04d400140158042008c26f800b0dc200540458b1d008621f41f682bb0007002c70386e111b222444518867106a08940018ccf011a2892011c4df0dc22f7c0878d4a80430084427800b1122228c37088d9008e219a010c00b1122228c18686e111b20d0401084df03ea008c4d2884f106a17f413482cf1a4223541c280258cce380a011c84f09be002c44886e111b221f4355813f0042228c18689d90f7a1dfc46a89710bfa28b40f2805e8043228c010800b11221b8446c8341061a213c1a788d28043228c427800b0dc22364161887d04fa0ad200ac6e1006631a2009c2a7114620d4162800b1122228c18688d1012a090458b8a16801b1b8c00682a7002a213c003800b0042004c30580310b760bcc56b847b03e1008637088d1114622cc2f7800b1122001c46782eb11a62adc1b4864517ee204c670871f076a28cc05980b10cd2037200ac8b30dc2234446b80070016224402f85ef092a1b8c4518ab70c6e0dda006c1b5054e0864005c023000a0084005800d050a009402f86e311b22fb440f87df0249002e01580230d220a4400a800d050a341c012802709ce138c00b88a305ca1b8c46c80370016038404b8253051632846ad8ca1099a01645894027802a0034451802d018d008e37280219146005600d88c1002a1694006833711a2009446b80150046169401380e10bd200bc467805f095e003452b82851a0e0da455b80831022204c405871f00422fdc3f887d50fd208dc39a86f91826015a017c015004a32d2013c025002a169455d802500be008c00a8285020621f2011c00d11a9005600688d50056005446c86e1000e233c0068025050a017c46988d711a218dc04187dd0fe2049453188b30c16138c5e187fd079e044c5594015850a21f41a3800d1a0e005440e8981005609fc4338a35063a143c37d8b9b005d005600682851a0e0094579400d850a00ac006827f002a18cc01182510bfa32e41e4834b01520c540d64023802a009455d4015802a00ac13f800d0121005601f827f001a00ac0128285000a010427186030092001c0ca88d906f2082414580270046038c00a830f04de143c6a34049807e0014012828500921b8c46c8379156e038a024c27f004a017c00681b88083009402f803f001a270c0248007119e01044594049801a00fc00280250ca609fc02f828511b20de407186cd0a1e2084519804d009201f4467404984fe003401582850016012402a84cd04da01665d9836080ab0e6c072821f04010126273804906f9013603589c30461010638f88d0807f0094015805f04fe003401f82510dca01e201fc02500be09fc00686e5037100d60b1889f115a20bc26c825a801b00ac0128043001a2f7c04c8cb109a2137c55d80a5000a00d446c86e311a2233c041851300731f0c0144035804a00ac0068099014a233c5ef84df000a017c55d828510fa1aac04086cc801b18140158043004a0a1400686e505ca1b8c40d88d906f2005c01a81b304a600dc02c8150806f0094002805f0d9a20744c088d7156e289a01ac00d050a1b8c1bc88d9004a1b94002805f0d9a20744c080a5156e0b32014c5750aee1254159400d8056010c14281350c0a009443e800d0dc2137c46c837900be02fc40f8769005209440368017085609c4061818d015900a6142800d0dc22364012802b00be0de405f881d13020b3428784df10fa13240298224801b05340068867004a00ac021828510fa233c55d807b10221c5409a88170e0200d401b88150f921da402d88d1156e234c451883515b60c746208a83048600a40b68aee806f0aa443388d1114620d40978cd2806b0094142887d119e2aec03d88150f92204c3f488110e2a016c09a805f10ce00d435088d711a6228c41a861b12aa0c746208a8300aa083c0b289ce806b1da415788d11576233c28988a3106a14040478456801b))) (q (q (ReplayFast.packedGroup 5 0x213a006c00500162244562881d015e219a004c009001a003c0028867000e2364005889101ae20740db8d4b00160cac0348044801f002400680071a42003c46c800b112221ac00280d7103a1862007c00d000e23640058891001e2fb443380d71039003e2b38004801b00041b3800f09a2003446785130a8e000c0058891092a1ecc433400f9a221b1c000800b1a9600b46c7400d99660002004c6e50001000e01588b300062364000800b0012094440d82e505be0ad2004c00309c600040378d4a80071b8c000c8a30046004c43e800111b2000c174801b1182010c067800c80070084005889100260054185887d067620d400c8a988003004c43e801500162244185833b0046008435580010ee61e0c40f82f11782305451681eb106a1cc432e805f00a20ba4407801d0c61000601180030002004c43e8015057a00240058769150e06344488b0f00fe009c1858715052605940b6816106761aac14a803d00a61e64010802300062b140e888250df60ba4380833f0496275c1c2824303762bbc091825d0de61c9405380a303c222cc1d784d1001e179c200402791a6004c43e800b112200a45628027103d00a60148022804f004c43e8015057a00240058769150e063438a889106160cec0118003158a074441280270e022e32013c60b05d207840b082928047228c004886700162244009887d0616008c4ec884e8047002c4488019815e1e02009c0130055005600488668027002443380030dce005400981590bce08e400c8cc10042000c0058891000e233c0028513114602bc3e187f111a616443228bf71166279c03083b5092a00bc2bc4013802a330401380150046004a013c021003e000c0058891000e233c0028513015e00e2011ccc10086005c0114019802a330400c801711aa008e16c8605033d006602188d4802b005427388a30032001c46780210a2600240058e0711220b6c3a488170e02219c427803b04d20b241c683570246014c5d040198032228c004800b112223641a08c15104a1c044338b15109d005600c80090016224446a88671146213c011801511b1006600480210016006446c8027006217f41d68867106a22cc451884f01260302018c00b1122006446c800910ce228c42788d30a422f22013c01911b20024010800b11220a241288867106a228c42787e511a50066004801904a200ea00cc009003217f401d401f803e20d200cc007119e00240108003075a0014289801900be1e9401a4019800e002c050867b00c6177400e83288027348400188d900120014433800b1122228c0578764801b003446a4009802600640b4801b004e004c171801909da) (ReplayFast.packedGroup 3 0x9f4004400f8c8a000c2fa84950012001c46c800b11221f845d2400591aa000437280050006003c00086e5002e1aa400980110be6002c44888d10cce125426c8014802f0d9c00040158d9a027440f882110461e6451987c909121d7c2474013906a003c0da85c50056002400183f300020df40fa8610801f000437185c500560024000884f018a352a006c0010dca0012004c02b001e002400080130dc6022c37288d9001a21f2009c00f0002002c15a8366801f000437288d1001200042fe800307e61b941be86e311b2003443e82d71862134400280170016224443380af092a1fc43d9850f156e09ec11388d70742)) (q (ReplayFast.packedGroup 2 0x2b14410882314661f242ba850f0026017c00a80c50bfa0a0464683dd026e0fea00ac0010dca001c00183f311b2038455d8d7e8027002400580010dca0a040278742801f000c24a8001001200ac372800711b2002c44885a50bea19140078011050221f43a181dd009e10ec32e85331541003e00788d68023) (q (ReplayFast.packedGroup 1 0x1f2400388cf000a009400183f311a2007c1cf400780021b94468800904fa003c0018495001200ac0058005004a0fcc00f8001000e2364006889110fa) (ReplayFast.packedGroup 0 0x8367002221f4355800100560024372800d001622441a686d11046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1835613 : (runProg 6 (evenMask 217) (s1835613,get4 s1835613 0) p1835613).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1340 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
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
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  intro h43 h58 h60 h61 h105 h107 h113 h120 h122 h123 h125 h126 h128
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u89 := (R (R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u123 123) u125 125)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have u56 := (R (R (R Z4128 u43 43) u107 107) u120 120)
  have u124 := (R (R (R Z4129 u43 43) u60 60) u107 107)
  have u62 := (R (R (R Z4130 u43 43) u107 107) u126 126)
  have u25 := (R u89 Z1216 89)
  have good : Claims4 f s1835613 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3839,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1048,Z1825,Z2677⟩,⟨⟨(R (R Z496 u3 3) u43 43),Z4069,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,(R u121 (R u89 Z1251 89) 121),(R u71 Z2003 71),Z2846⟩,⟨(R u7 Z695 7),(R u89 Z1466 89),Z2306,Z3339⟩,⟨Z884,Z1587,(R u128 Z2467 128),Z3615⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3884,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u70 Z1089 70),Z1860,Z2729⟩,⟨⟨Z571,Z4091,Z571,Z571⟩,(R u89 Z1303 89),(R (R Z2063 u72 72) u120 120),(R u57 Z2920 57)⟩,⟨Z735,(R u62 Z1497 62),Z2342,Z3415⟩,⟨Z929,(R u1 Z1659 1),(R u57 Z2506 57),Z3663⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4031,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1126 7),(R u6 Z1909 6),(R u62 Z2761 62)⟩,⟨⟨Z616,(R (R Z4113 u43 43) u107 107),Z616,Z616⟩,Z1378,Z2154,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨(R Z786 u72 72),Z1538,(R Z2381 u126 126),Z3495⟩,⟨Z966,Z1721,(R (R Z2592 u113 113) u122 122),Z3758⟩⟩,⟨⟨⟨Z437,Z4050,Z437,Z437⟩,(R u56 Z1172 56),(R u70 Z1951 70),(R u56 Z2808 56)⟩,⟨⟨(R u6 Z653 6),Z4135,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u124 Z1416 124),Z2262,(R u128 (R u124 Z3296 124) 128)⟩,⟨Z845,Z1565,(R Z2430 u107 107),Z3569⟩,⟨Z999,(R (R Z1768 u3 3) u43 43),(R (R Z2644 u113 113) u123 123),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1056 u69 69),Z1834,(R u124 Z2687 124)⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z4076,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,(R u121 (R u89 Z1258 89) 121),Z2016,(R Z2853 u120 120)⟩,⟨(R u7 Z703 7),Z1481,(R Z2326 u125 125),Z3373⟩,⟨(R Z895 u66 66),(R Z1611 u64 64),(R u128 Z2475 128),Z3619⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4016,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1099 70),(R Z1875 u5 5),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z577,Z4095,Z577,Z577⟩,Z1340,(R u57 Z2081 57),(R u57 Z3010 57)⟩,⟨Z749,Z1509,(R u62 Z2348 62),Z3434⟩,⟨Z939,(R (R Z1687 u105 105) u113 113),(R Z2562 u58 58),Z3707⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4035,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1142 71),(R u6 Z1920 6),(R u62 (R u56 Z2767 56) 62)⟩,⟨⟨(R Z627 u69 69),Z4117,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1386,(R (R Z2166 u105 105) u122 122),Z3228⟩,⟨(R Z791 u72 72),Z1543,Z2386,Z3512⟩,⟨Z977,Z1727,Z2611,Z3762⟩⟩,⟨⟨⟨Z450,Z4054,Z450,Z450⟩,(R u56 Z1181 56),(R u7 Z1971 7),(R u56 Z2812 56)⟩,⟨⟨(R u70 Z667 70),Z4142,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u124 Z1421 124),(R u124 Z2266 124),Z3317⟩,⟨Z858,Z1570,Z2436,Z3575⟩,⟨Z1003,Z1784,(R u56 Z2648 56),Z3806⟩⟩⟩,⟨⟨⟨⟨Z161,Z3876,Z161,Z161⟩,(R u6 Z1067 6),Z1841,(R Z2696 u120 120)⟩,⟨⟨Z552,(R (R Z4080 u43 43) u107 107),Z552,Z552⟩,Z1269,(R u56 Z2023 56),(R Z2857 u120 120)⟩,⟨(R u71 Z720 71),Z1487,Z2330,Z3380⟩,⟨Z902,Z1634,(R u57 Z2490 57),Z3641⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4020,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1105,Z1884,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z590,Z4102,Z590,Z590⟩,(R Z1348 u25 25),Z2119,(R u128 (R u124 Z3096 124) 128)⟩,⟨(R Z760 u8 8),(R Z1529 u126 126),Z2359,Z3445⟩,⟨(R Z948 u67 67),Z1701,(R Z2567 u58 58),Z3713⟩⟩,⟨⟨⟨(R u89 (R u65 Z411 65) 89),Z4039,(R u89 (R u65 Z411 65) 89),(R u89 (R u65 Z411 65) 89)⟩,(R u71 Z1150 71),(R u70 Z1938 70),Z2786⟩,⟨⟨(R u6 Z635 6),(R (R Z4124 u43 43) u107 107),(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1400 u60 60),Z2223,(R (R Z3234 u61 61) u64 64)⟩,⟨(R u1 Z802 1),Z1550,Z2398,Z3521⟩,⟨Z982,Z1736,Z2617,Z3775⟩⟩,⟨⟨⟨Z459,Z4058,Z459,Z459⟩,Z1194,(R u7 Z1978 7),Z2817⟩,⟨⟨(R u70 Z676 70),Z4152,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1450 u25 25) u61 61),Z2276,Z3321⟩,⟨(R Z868 u2 2),Z1578,Z2444,Z3591⟩,⟨(R Z1025 u5 5),(R (R Z1798 u67 67) u107 107),(R u56 Z2654 56),Z3827⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3880,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u6 Z1074 6),Z1850,Z2713⟩,⟨⟨Z563,Z4084,Z563,Z563⟩,(R (R Z1294 u25 25) u58 58),Z2042,(R (R u56 Z2881 56) u64 64)⟩,⟨(R u71 Z727 71),Z1492,(R u62 Z2337 62),Z3386⟩,⟨(R Z919 u3 3),(R u1 Z1649 1),(R u57 Z2499 57),Z3654⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4024,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u7 Z1118 7),Z1892,(R u56 Z2756 56)⟩,⟨⟨(R Z602 u5 5),Z4106,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1373 u123 123),(R Z2138 u58 58),(R u62 Z3178 62)⟩,⟨Z772,Z1534,Z2368,Z3472⟩,⟨Z953,Z1710,Z2586,Z3735⟩⟩,⟨⟨⟨Z428,Z4043,Z428,Z428⟩,(R u71 Z1156 71),(R u70 Z1946 70),(R Z2804 u126 126)⟩,⟨⟨(R u6 Z644 6),(R (R Z4131 u43 43) u107 107),(R u6 Z644 6),(R u6 Z644 6)⟩,(R u124 Z1410 124),Z2241,(R u128 Z3246 128)⟩,⟨(R u89 (R u65 Z826 65) 89),Z1558,Z2412,Z3563⟩,⟨Z990,(R Z1744 u66 66),Z2627,Z3783⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4065,(R Z468 u66 66),(R Z468 u66 66)⟩,(R (R Z1214 u72 72) u120 120),(R u71 Z1997 71),Z2832⟩,⟨Z686,Z1457,Z2291,Z3328⟩,⟨Z876,Z1583,(R Z2459 u64 64),Z3610⟩,⟨Z1037,Z1812,Z2663,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3854,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1051 u69 69),Z1827,(R u124 Z2681 124)⟩,⟨⟨Z506,Z4070,Z506,Z506⟩,(R u121 (R u89 Z1252 89) 121),(R u71 Z2004 71),Z2847⟩,⟨(R u7 Z697 7),Z1468,Z2317,Z3341⟩,⟨Z886,Z1588,(R u128 Z2471 128),Z3616⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3885,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1091 70),Z1866,Z2730⟩,⟨⟨Z574,(R (R Z4092 u43 43) u107 107),Z574,Z574⟩,Z1309,(R u57 Z2070 57),(R u57 Z2921 57)⟩,⟨Z739,(R u62 Z1499 62),(R u62 Z2343 62),Z3417⟩,⟨Z931,(R u65 Z1670 65),Z2511,Z3665⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4032,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1127 7),(R u6 Z1912 6),(R u62 Z2762 62)⟩,⟨⟨Z619,Z4114,Z619,Z619⟩,Z1380,Z2158,(R u62 (R (R Z3183 u58 58) u61 61) 62)⟩,⟨(R Z787 u72 72),Z1539,Z2382,Z3498⟩,⟨Z973,Z1722,(R Z2593 u122 122),Z3759⟩⟩,⟨⟨⟨Z440,Z4051,Z440,Z440⟩,Z1174,Z1952,(R u56 Z2809 56)⟩,⟨⟨Z656,Z4139,Z656,Z656⟩,(R u124 Z1417 124),(R u124 Z2263 124),(R u128 (R u124 Z3297 124) 128)⟩,⟨Z847,Z1566,(R Z2431 u107 107),Z3570⟩,⟨Z1000,(R (R Z1772 u3 3) u43 43),(R Z2645 u123 123),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3873,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1057,Z1837,(R u124 Z2688 124)⟩,⟨⟨Z527,Z4077,Z527,Z527⟩,(R u121 (R u89 Z1260 89) 121),(R u56 Z2017 56),(R Z2854 u120 120)⟩,⟨(R u7 Z706 7),Z1482,(R (R Z2327 u105 105) u125 125),Z3375⟩,⟨(R Z896 u66 66),(R Z1612 u64 64),Z2476,Z3620⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4017,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1100 70),Z1879,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z578,Z4096,Z578,Z578⟩,(R Z1344 u25 25),(R u57 Z2083 57),(R u57 Z3012 57)⟩,⟨Z751,Z1510,Z2351,Z3437⟩,⟨Z942,Z1693,(R Z2563 u58 58),Z3708⟩⟩,⟨⟨⟨(R u89 (R u65 Z402 65) 89),Z4036,(R u89 (R u65 Z402 65) 89),(R u89 (R u65 Z402 65) 89)⟩,(R u71 Z1144 71),(R u6 Z1923 6),(R u62 (R u56 Z2768 56) 62)⟩,⟨⟨(R Z628 u69 69),Z4118,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1387,(R (R Z2167 u105 105) u122 122),Z3231⟩,⟨Z792,Z1544,Z2390,Z3514⟩,⟨Z978,Z1730,Z2613,Z3763⟩⟩,⟨⟨⟨Z451,Z4055,Z451,Z451⟩,(R Z1184 u8 8),(R u7 Z1974 7),(R u56 Z2813 56)⟩,⟨⟨(R u70 Z668 70),Z4146,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1422,(R u124 Z2268 124),Z3318⟩,⟨Z860,Z1573,Z2437,Z3577⟩,⟨Z1004,(R (R Z1794 u67 67) u107 107),Z2650,Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3877,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u6 Z1069 6),Z1846,Z2700⟩,⟨⟨Z553,Z4081,Z553,Z553⟩,(R (R Z1291 u25 25) u58 58),(R u56 Z2025 56),(R u56 Z2865 56)⟩,⟨(R u71 Z721 71),(R u62 Z1488 62),(R u62 Z2332 62),Z3382⟩,⟨Z907,Z1640,(R u57 Z2493 57),Z3645⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4021,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1110,Z1886,Z2753⟩,⟨⟨Z596,(R (R Z4103 u43 43) u107 107),Z596,Z596⟩,(R u89 Z1350 89),Z2121,(R u128 (R u124 Z3097 124) 128)⟩,⟨Z768,(R Z1530 u126 126),Z2360,Z3446⟩,⟨(R Z950 u67 67),Z1704,Z2579,Z3725⟩⟩,⟨⟨⟨Z421,Z4040,Z421,Z421⟩,(R u71 Z1152 71),(R u70 Z1940 70),(R (R Z2800 u120 120) u126 126)⟩,⟨⟨(R u6 Z638 6),(R (R Z4125 u43 43) u107 107),(R u6 Z638 6),(R u6 Z638 6)⟩,(R u124 Z1405 124),Z2234,(R (R Z3235 u61 61) u64 64)⟩,⟨(R u1 Z811 1),Z1552,(R Z2404 u43 43),Z3522⟩,⟨Z983,(R Z1741 u66 66),Z2619,Z3776⟩⟩,⟨⟨⟨Z460,Z4062,Z460,Z460⟩,Z1200,(R u71 Z1988 71),Z2818⟩,⟨⟨(R u70 Z677 70),Z4153,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1451 u25 25) u61 61),Z2278,Z3323⟩,⟨(R Z870 u2 2),Z1579,Z2453,Z3593⟩,⟨(R Z1027 u5 5),Z1799,Z2657,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3881,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1076 6),Z1851,(R Z2721 u61 61)⟩,⟨⟨Z567,Z4085,Z567,Z567⟩,(R Z1295 u58 58),(R (R Z2060 u72 72) u120 120),(R (R u56 Z2883 56) u64 64)⟩,⟨(R u71 Z729 71),Z1493,(R u62 Z2339 62),Z3388⟩,⟨(R Z921 u3 3),(R u1 Z1650 1),(R u57 Z2502 57),Z3656⟩⟩,⟨⟨⟨Z368,Z4025,Z368,Z368⟩,(R u7 Z1120 7),Z1895,(R u62 Z2758 62)⟩,⟨⟨Z609,Z4107,Z609,Z609⟩,Z1375,(R Z2140 u58 58),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩,⟨Z777,Z1535,(R Z2376 u126 126),Z3488⟩,⟨Z956,(R Z1715 u2 2),(R (R Z2588 u113 113) u122 122),Z3746⟩⟩,⟨⟨⟨Z431,Z4047,Z431,Z431⟩,Z1158,(R u70 Z1947 70),(R (R Z2805 u120 120) u126 126)⟩,⟨⟨(R u6 Z647 6),Z4132,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u124 Z1411 124),(R (R Z2247 u43 43) u60 60),(R u128 Z3247 128)⟩,⟨(R u65 Z830 65),Z1562,Z2422,Z3564⟩,⟨Z991,(R Z1745 u66 66),Z2639,Z3784⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4066,(R Z469 u66 66),(R Z469 u66 66)⟩,(R (R Z1215 u72 72) u120 120),(R u71 Z1999 71),Z2843⟩,⟨(R u7 Z688 7),(R u89 Z1459 89),(R Z2297 u61 61),Z3333⟩,⟨Z878,Z1584,(R Z2460 u64 64),Z3611⟩,⟨Z1039,Z1820,(R u56 Z2666 56),Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3861,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R Z1053 u69 69),Z1828,(R u124 Z2682 124)⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z4071,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,(R u121 (R u89 Z1255 89) 121),Z2005,Z2849⟩,⟨(R u7 Z700 7),(R u89 Z1471 89),(R (R Z2323 u105 105) u125 125),Z3353⟩,⟨Z889,(R Z1609 u64 64),(R u128 Z2473 128),Z3617⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3886,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1093 70),Z1869,Z2736⟩,⟨⟨Z575,Z4093,Z575,Z575⟩,(R Z1321 u122 122),(R u57 Z2072 57),(R u57 Z2926 57)⟩,⟨Z745,(R u62 Z1500 62),(R u62 Z2345 62),Z3424⟩,⟨Z933,(R u65 Z1673 65),Z2541,Z3689⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4033,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1130 7),(R u6 Z1915 6),(R u62 (R u56 Z2764 56) 62)⟩,⟨⟨Z622,Z4115,Z622,Z622⟩,Z1381,Z2161,(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨(R Z789 u72 72),Z1540,Z2384,Z3501⟩,⟨Z974,Z1724,Z2594,Z3760⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4052,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u56 Z1176 56),(R u7 Z1967 7),(R u56 Z2810 56)⟩,⟨⟨(R u70 Z661 70),Z4140,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u124 Z1419 124),Z2264,(R u128 (R u124 Z3309 124) 128)⟩,⟨Z854,Z1567,(R Z2433 u107 107),Z3572⟩,⟨Z1001,Z1775,(R (R Z2646 u113 113) u123 123),Z3803⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3874,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u6 Z1060 6),Z1839,Z2689⟩,⟨⟨Z528,Z4078,Z528,Z528⟩,(R u121 (R u89 Z1261 89) 121),(R u56 Z2019 56),(R Z2855 u120 120)⟩,⟨(R u71 Z714 71),(R u62 Z1485 62),(R (R Z2328 u105 105) u125 125),Z3376⟩,⟨Z898,(R Z1613 u64 64),(R u128 Z2477 128),Z3632⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4018,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1102 70),Z1880,(R Z2750 u125 125)⟩,⟨⟨Z579,Z4097,Z579,Z579⟩,(R Z1345 u25 25),(R Z2086 u43 43),(R u57 Z3014 57)⟩,⟨Z755,Z1518,Z2356,Z3441⟩,⟨(R Z945 u67 67),Z1695,(R Z2565 u58 58),Z3710⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4037,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1146 71),(R u6 Z1925 6),(R u62 Z2771 62)⟩,⟨⟨(R Z631 u69 69),Z4122,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1389,(R (R Z2168 u105 105) u122 122),(R (R Z3232 u61 61) u64 64)⟩,⟨(R u1 Z795 1),Z1547,Z2392,Z3517⟩,⟨Z979,Z1731,Z2615,Z3764⟩⟩,⟨⟨⟨Z454,Z4056,Z454,Z454⟩,Z1190,(R u7 Z1976 7),(R u56 Z2814 56)⟩,⟨⟨(R u70 Z670 70),Z4147,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1428,(R u124 Z2269 124),Z3319⟩,⟨Z863,Z1575,Z2440,Z3581⟩,⟨Z1009,(R (R Z1796 u67 67) u107 107),Z2651,Z3825⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3878,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u6 Z1071 6),Z1848,Z2707⟩,⟨⟨Z556,Z4082,Z556,Z556⟩,(R (R Z1292 u25 25) u58 58),(R u56 Z2028 56),(R u56 Z2869 56)⟩,⟨(R u71 Z723 71),(R u62 Z1490 62),Z2333,Z3384⟩,⟨Z913,(R u1 Z1644 1),(R u57 Z2496 57),Z3651⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R Z4022 u43 43) u107 107),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1113 7),Z1889,(R u56 Z2754 56)⟩,⟨⟨Z599,Z4104,Z599,Z599⟩,Z1353,Z2124,(R u124 Z3098 124)⟩,⟨Z769,(R Z1531 u126 126),Z2362,Z3456⟩,⟨Z951,Z1705,Z2580,Z3729⟩⟩,⟨⟨⟨Z424,Z4041,Z424,Z424⟩,(R u71 Z1153 71),(R u70 Z1941 70),(R (R Z2801 u120 120) u126 126)⟩,⟨⟨(R u6 Z641 6),(R (R Z4126 u43 43) u107 107),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1406,Z2236,(R Z3236 u64 64)⟩,⟨(R u65 Z821 65),Z1553,Z2410,Z3524⟩,⟨Z985,(R Z1742 u66 66),Z2620,Z3778⟩⟩,⟨⟨⟨Z463,Z4063,Z463,Z463⟩,(R (R Z1212 u72 72) u120 120),(R u71 Z1991 71),Z2820⟩,⟨⟨(R u70 Z679 70),Z4157,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1453 u25 25) u61 61),Z2280,Z3325⟩,⟨Z873,Z1581,(R Z2456 u64 64),Z3595⟩,⟨Z1032,Z1800,(R u56 Z2659 56),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3882,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1077 6),Z1852,(R Z2722 u61 61)⟩,⟨⟨Z568,Z4089,Z568,Z568⟩,(R u89 Z1297 89),(R (R Z2061 u72 72) u120 120),(R (R u56 Z2884 56) u64 64)⟩,⟨(R u71 Z730 71),(R u62 Z1494 62),Z2340,Z3390⟩,⟨(R Z924 u3 3),(R u1 Z1653 1),(R u57 Z2503 57),Z3658⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4026,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1122 7),(R Z1900 u69 69),Z2759⟩,⟨⟨Z610,Z4108,Z610,Z610⟩,Z1376,(R Z2142 u58 58),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩,⟨Z778,Z1536,(R Z2378 u126 126),Z3489⟩,⟨Z962,(R Z1716 u2 2),(R (R Z2589 u113 113) u122 122),Z3756⟩⟩,⟨⟨⟨Z433,Z4048,Z433,Z433⟩,Z1163,(R u70 Z1949 70),Z2806⟩,⟨⟨(R u6 Z648 6),Z4133,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1412,Z2260,Z3257⟩,⟨(R u89 (R u65 Z832 65) 89),Z1563,Z2424,Z3566⟩,⟨Z992,Z1746,(R (R Z2641 u113 113) u123 123),Z3786⟩⟩,⟨⟨⟨(R Z472 u66 66),(R (R Z4067 u43 43) u107 107),(R Z472 u66 66),(R Z472 u66 66)⟩,(R u121 (R u89 Z1246 89) 121),(R u71 Z2000 71),Z2844⟩,⟨(R u7 Z691 7),(R u89 Z1460 89),(R Z2299 u61 61),Z3335⟩,⟨Z880,Z1585,(R Z2461 u64 64),Z3613⟩,⟨Z1043,Z1823,(R u124 Z2675 124),Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1055 u69 69),Z1829,Z2683⟩,⟨⟨(R (R Z524 u67 67) u107 107),Z4072,(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,(R u121 (R u89 Z1257 89) 121),Z2011,Z2850⟩,⟨(R u7 Z701 7),(R Z1478 u125 125),(R (R Z2325 u105 105) u125 125),Z3372⟩,⟨(R Z892 u66 66),(R Z1610 u64 64),Z2474,Z3618⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4015,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1095 70),(R Z1874 u5 5),Z2742⟩,⟨⟨Z576,Z4094,Z576,Z576⟩,Z1322,(R u57 Z2074 57),(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u61 61)⟩,⟨Z746,Z1508,(R u62 Z2346 62),Z3425⟩,⟨Z937,(R u65 Z1679 65),Z2560,Z3706⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4034,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1139 71),(R u6 Z1918 6),(R u56 Z2765 56)⟩,⟨⟨Z625,Z4116,Z625,Z625⟩,Z1383,(R (R Z2164 u105 105) u122 122),Z3211⟩,⟨(R Z790 u72 72),Z1541,Z2385,Z3510⟩,⟨Z976,Z1725,Z2595,Z3761⟩⟩,⟨⟨⟨(R Z446 u2 2),(R (R Z4053 u43 43) u107 107),(R Z446 u2 2),(R Z446 u2 2)⟩,(R u56 Z1178 56),(R u7 Z1968 7),(R u56 Z2811 56)⟩,⟨⟨(R u70 Z664 70),Z4141,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u124 Z1420 124),(R u124 Z2265 124),(R u128 (R (R Z3314 u120 120) u126 126) 128)⟩,⟨Z856,Z1569,Z2435,Z3574⟩,⟨Z1002,Z1778,Z2647,Z3805⟩⟩⟩,⟨⟨⟨⟨Z141,Z3875,Z141,Z141⟩,(R u6 Z1063 6),Z1840,(R u124 Z2693 124)⟩,⟨⟨Z531,Z4079,Z531,Z531⟩,(R u89 Z1263 89),Z2022,(R Z2856 u120 120)⟩,⟨(R u71 Z717 71),Z1486,Z2329,Z3378⟩,⟨Z900,(R u128 Z1628 128),Z2483,Z3633⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4019,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1103 70),Z1883,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z580,Z4101,Z580,Z580⟩,(R Z1346 u25 25),Z2117,(R u128 (R u124 Z3095 124) 128)⟩,⟨Z758,Z1519,Z2357,Z3443⟩,⟨(R Z947 u67 67),Z1699,(R Z2566 u58 58),Z3712⟩⟩,⟨⟨⟨(R u89 (R u65 Z408 65) 89),(R (R Z4038 u43 43) u107 107),(R u89 (R u65 Z408 65) 89),(R u89 (R u65 Z408 65) 89)⟩,(R u71 Z1148 71),(R u70 Z1935 70),Z2785⟩,⟨⟨Z633,(R (R Z4123 u43 43) u107 107),Z633,Z633⟩,Z1392,(R Z2169 u122 122),(R (R Z3233 u61 61) u64 64)⟩,⟨(R u1 Z798 1),Z1549,Z2396,Z3519⟩,⟨Z981,Z1733,Z2616,Z3769⟩⟩,⟨⟨⟨Z457,Z4057,Z457,Z457⟩,Z1191,(R u7 Z1977 7),(R u56 Z2815 56)⟩,⟨⟨(R u70 Z674 70),Z4148,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1430,(R Z2271 u107 107),Z3320⟩,⟨(R Z866 u2 2),Z1576,Z2442,Z3589⟩,⟨Z1019,(R (R Z1797 u67 67) u107 107),(R u56 Z2653 56),Z3826⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3879,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u6 Z1073 6),Z1849,Z2712⟩,⟨⟨Z562,Z4083,Z562,Z562⟩,(R (R Z1293 u25 25) u58 58),(R Z2033 u8 8),(R (R u56 Z2880 56) u64 64)⟩,⟨(R u71 Z726 71),(R u62 Z1491 62),(R u62 Z2335 62),Z3385⟩,⟨Z916,(R u1 Z1647 1),(R u57 Z2497 57),Z3653⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4023,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1116 7),Z1890,(R u62 (R u56 Z2755 56) 62)⟩,⟨⟨(R Z601 u5 5),Z4105,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u89 Z1359 89),Z2126,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨Z771,(R Z1533 u126 126),Z2366,Z3469⟩,⟨Z952,Z1707,Z2583,Z3733⟩⟩,⟨⟨⟨Z425,Z4042,Z425,Z425⟩,(R u71 Z1155 71),(R u70 Z1944 70),(R (R Z2803 u120 120) u126 126)⟩,⟨⟨(R u6 Z642 6),(R (R Z4127 u43 43) u107 107),(R u6 Z642 6),(R u6 Z642 6)⟩,(R u124 Z1408 124),Z2238,(R u128 Z3245 128)⟩,⟨(R u65 Z824 65),Z1555,Z2411,Z3546⟩,⟨Z989,(R Z1743 u66 66),Z2626,Z3780⟩⟩,⟨⟨⟨Z466,Z4064,Z466,Z466⟩,(R (R Z1213 u72 72) u120 120),(R u71 Z1994 71),Z2823⟩,⟨⟨Z682,Z4161,Z682,Z682⟩,(R u89 Z1455 89),Z2287,Z3327⟩,⟨Z875,Z1582,(R Z2458 u64 64),Z3596⟩,⟨Z1034,Z1810,(R u56 Z2660 56),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3883,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1086 70),Z1858,(R Z2724 u61 61)⟩,⟨⟨Z569,Z4090,Z569,Z569⟩,(R u89 Z1298 89),(R (R Z2062 u72 72) u120 120),(R (R u56 Z2885 56) u64 64)⟩,⟨(R u71 Z732 71),(R u62 Z1496 62),(R u62 Z2341 62),Z3412⟩,⟨Z928,(R u1 Z1655 1),(R u57 Z2505 57),Z3661⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4027,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1124 7),(R Z1901 u69 69),Z2760⟩,⟨⟨Z613,Z4112,Z613,Z613⟩,Z1377,(R Z2143 u58 58),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64)⟩,⟨Z784,Z1537,(R Z2379 u126 126),Z3491⟩,⟨Z965,Z1720,(R (R Z2591 u113 113) u122 122),Z3757⟩⟩,⟨⟨⟨Z434,Z4049,Z434,Z434⟩,(R u56 Z1170 56),(R u70 Z1950 70),(R u56 Z2807 56)⟩,⟨⟨(R u6 Z651 6),Z4134,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u124 Z1414 124),(R u124 Z2261 124),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u89 (R u65 Z835 65) 89),Z1564,(R Z2429 u107 107),Z3568⟩,⟨Z993,Z1752,(R (R Z2642 u113 113) u123 123),Z3787⟩⟩,⟨⟨⟨Z474,Z4068,Z474,Z474⟩,(R u121 (R u89 Z1249 89) 121),(R u71 Z2002 71),Z2845⟩,⟨(R u7 Z694 7),(R u89 Z1465 89),Z2304,Z3337⟩,⟨Z882,Z1586,(R u128 Z2464 128),Z3614⟩,⟨Z1045,Z1824,Z2676,Z3837⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1835613 ok1835613)
