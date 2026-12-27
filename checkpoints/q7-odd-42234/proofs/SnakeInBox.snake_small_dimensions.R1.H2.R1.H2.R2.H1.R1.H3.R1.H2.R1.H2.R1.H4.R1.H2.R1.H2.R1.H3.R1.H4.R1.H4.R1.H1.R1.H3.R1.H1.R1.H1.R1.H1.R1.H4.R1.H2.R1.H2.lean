import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3539301) (lf 155653) (lf 155653)) (node (lf 88859811120685952352403462) (lf 126459138850916) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1630279) (lf 7047274597)) (node (node (lf 1695879) (lf 14227767301) (lf 1695879) (lf 1695879)) (lf 16040468655) (lf 100949364644900102929465414) (lf 132507057856689)) (node (node (lf 118208171532435) (lf 12886089792) (lf 118208171532435) (lf 118208171532435)) (lf 31339772813337) (lf 123709622493337) (lf 3260687)) (node (node (lf 10805829787) (lf 12214829110) (lf 10805829787) (lf 10805829787)) (lf 35738356244511) (lf 6510223393) (lf 3506487))) (node (node (node (lf 172037) (lf 3342703) (lf 172037) (lf 172037)) (lf 3825508361) (lf 1035941177349128326) (lf 61030211084363)) (node (node (lf 1812111379) (lf 16643981317) (lf 1812111379) (lf 1812111379)) (lf 1080969475564880016) (lf 1080978823360118928) (lf 16712007896)) (node (node (lf 101715094462613) (lf 1187946) (lf 101715094462613) (lf 101715094462613)) (lf 8120639513) (lf 50033349713947) (lf 3473689)) (node (node (lf 87045020344130017658339344) (lf 12885639232) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 4362575921) (lf 7181475939) (lf 3195205))) (node (node (node (lf 79791760533807327459983364) (lf 3187075) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11678351531) (lf 12175328513094859710530) (lf 59930565189677)) (node (node (lf 83417800140907063963435012) (lf 12886007872) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11363464596172608782356) (lf 121510599237781) (lf 8389599297)) (node (node (lf 10404224882845128286226) (lf 125354526933016) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 33539064487963) (lf 68725987057749) (lf 3522851)) (node (node (lf 2885984291) (lf 16643981384) (lf 2885984291) (lf 2885984291)) (lf 869299194036617376) (lf 13134550210374361710628) (lf 3178833))) (node (node (node (lf 1679517) (lf 139269) (lf 1679517) (lf 1679517)) (lf 15906218149) (lf 14027432133) (lf 1648378493358686254)) (node (node (lf 30238247673875) (lf 1106026) (lf 30238247673875) (lf 30238247673875)) (lf 11437260579666835947558) (lf 12617996332616565440534) (lf 3416479)) (node (node (lf 10805813397) (lf 12080463924) (lf 10805813397) (lf 10805813397)) (lf 68723570860085) (lf 53332690001951) (lf 3457325)) (node (node (lf 55528894341157) (lf 16107880534) (lf 55528894341157) (lf 55528894341157)) (lf 46734412128323) (lf 13208364209916567371814) (lf 3391835)))) (node (node (node (node (lf 1204357) (lf 3457383) (lf 1204357) (lf 1204357)) (node (lf 127005875364007) (lf 15301836900) (lf 127005875364007) (lf 127005875364007)) (lf 56630151028807) (lf 66527500738633)) (node (node (lf 927837191354318982) (lf 737285) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040452263) (lf 14966972615) (lf 8892402629997261095088)) (node (node (lf 7895918115861830975622) (lf 14228267092) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 66524816023607) (lf 1008925627905638552) (lf 3391763)) (node (node (lf 12819095707) (lf 14362001466) (lf 12819095707) (lf 12819095707)) (lf 11732417495893667069982) (lf 123710025212065) (lf 3440955))) (node (node (node (lf 1220741) (lf 3424627) (lf 1220741) (lf 1220741)) (lf 10920940896786177097736) (lf 57729259987013) (lf 59930564976683)) (node (node (lf 3422740499) (lf 139271) (lf 3422740499) (lf 3422740499)) (lf 3557187603) (lf 5704933395) (lf 136904768684216)) (node (node (lf 119309428007063) (lf 16644186232) (lf 119309428007063) (lf 119309428007063)) (lf 106115288719513) (lf 12765561280206010400794) (lf 3195163)) (node (node (lf 123705863954589) (lf 12885770304) (lf 123705863954589) (lf 123705863954589)) (lf 106115691421881) (lf 6913024067) (lf 3260743))) (node (node (node (lf 630801) (lf 3416479) (lf 630801) (lf 630801)) (lf 7315267629) (lf 13826089154) (lf 68726792429613)) (node (node (lf 99516071190675) (lf 14228185172) (lf 99516071190675) (lf 99516071190675)) (lf 101716973625493) (lf 120960776315028) (lf 211114286383168)) (node (node (lf 10470252690) (lf 136349643374616) (lf 10470252690) (lf 10470252690)) (lf 11584834534455804051498) (lf 68725718556749) (lf 3260711)) (node (node (lf 87650737709102135901454371) (lf 123159530176596) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 5033730115) (lf 130307766132901) (lf 3391829))) (node (node (node (lf 385041) (lf 10200743941) (lf 385041) (lf 385041)) (lf 3288719399) (lf 15906480325) (lf 16175194319)) (node (node (lf 47832447000599) (lf 16644104312) (lf 47832447000599) (lf 47832447000599)) (lf 105015777091751) (lf 122609976533143) (lf 3547567)) (node (node (lf 14832345237) (lf 12214288438) (lf 14832345237) (lf 14832345237)) (lf 68723839311925) (lf 15101321431) (lf 3211569)) (node (node (lf 125906229502117) (lf 15301640282) (lf 125906229502117) (lf 125906229502117)) (lf 55530505183301) (lf 131407277777095) (lf 3318163)))) (node (node (node (node (lf 1335431) (lf 3391851) (lf 1335431) (lf 1335431)) (node (lf 1035927981531652230) (lf 15436054630) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 98530627489893313900199942) (lf 132506789404901)) (node (node (lf 401425) (lf 15301640197) (lf 401425) (lf 401425)) (lf 4362477615) (lf 1712209) (lf 811091)) (node (node (lf 13745439023113) (lf 1187930) (lf 13745439023113) (lf 13745439023113)) (lf 4362543157) (lf 52233044189259) (lf 3277077)) (node (node (lf 14966841503) (lf 15435874362) (lf 14966841503) (lf 14966841503)) (lf 12953575599) (lf 123709890961617) (lf 3244351))) (node (node (node (lf 188423) (lf 3252619) (lf 188423) (lf 188423)) (lf 58826892337187) (lf 12101532526851584983048) (lf 13355938164705535475786)) (node (node (lf 1220629) (lf 10201653272) (lf 1220629) (lf 1220629)) (lf 3959840803) (lf 6107586627) (lf 68726792364093)) (node (node (lf 7969714099905612644488) (lf 100065759117336) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136902151184565) (lf 53332555817037) (lf 3408159)) (node (node (lf 106113677893785) (lf 14227767368) (lf 106113677893785) (lf 106113677893785)) (lf 106115691389089) (lf 106993846205060452603936802) (lf 3457353))) (node (node (node (lf 9887797121271134814212) (lf 3539325) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 90673421238059478307651620) (lf 5436448837) (lf 131957302001868)) (node (node (lf 99516339658901) (lf 1106010) (lf 99516339658901) (lf 99516339658901)) (lf 103366241058964) (lf 1761367) (lf 3219847)) (node (node (lf 6241361947) (lf 105565196386356) (lf 6241361947) (lf 6241361947)) (lf 11584834533905444192282) (lf 123160135106764) (lf 3457321)) (node (node (lf 1351717) (lf 16107864148) (lf 1351717) (lf 1351717)) (lf 6644392003) (lf 127558718357668) (lf 3539285))) (node (node (node (lf 647199) (lf 12214255621) (lf 647199) (lf 647199)) (lf 4228243499) (lf 5436465223) (lf 1080995317645164718)) (node (node (lf 84022336846697872777953286) (lf 10201735192) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 104465954168998) (lf 122060220711062) (lf 3195149)) (node (node (lf 4228128799) (lf 117659958689846) (lf 4228128799) (lf 4228128799)) (lf 106115557138605) (lf 14967038159) (lf 3424565)) (node (node (lf 3691307043) (lf 16643981402) (lf 3691307043) (lf 3691307043)) (lf 97926681115943859833552900) (lf 130857454854342) (lf 3490145)))) (node (node (node (node (lf 1597603) (lf 3178861) (lf 1597603) (lf 1597603)) (node (lf 7046750245) (lf 16644964472) (lf 7046750245) (lf 7046750245)) (lf 127007486173379) (lf 131957033582820)) (node (node (lf 1450129) (lf 868357) (lf 1450129) (lf 1450129)) (lf 132504104607919) (lf 132505178595533) (lf 2039929)) (node (node (lf 10330428896601853558792) (lf 15302008932) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 8120639541) (lf 51133398212635) (lf 3277079)) (node (node (lf 53328528793625) (lf 1015866) (lf 53328528793625) (lf 53328528793625)) (lf 864796144030826654) (lf 1013431976714698912) (lf 3547567))) (node (node (node (lf 1237127) (lf 3449251) (lf 1237127) (lf 1237127)) (lf 58827831861283) (lf 58829979623499) (lf 13355938164155175485482)) (node (node (lf 29139004497941) (lf 12214919222) (lf 29139004497941) (lf 29139004497941)) (lf 33538661834773) (lf 1531274456545771540) (lf 1827007)) (node (node (lf 1269787) (lf 116558433779736) (lf 1269787) (lf 1269787)) (lf 1116998273120780468) (lf 68725718605909) (lf 3211553)) (node (node (lf 7084274890716363292816) (lf 15301640264) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115288670369) (lf 57731139018789) (lf 3244363))) (node (node (node (lf 1286277) (lf 57349) (lf 1286277) (lf 1286277)) (lf 11879686309) (lf 100344827939109294114947140) (lf 1957999)) (node (node (lf 6641530511650192507012) (lf 15301927012) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 31339772698647) (lf 12617996332616565440534) (lf 3285391)) (node (node (lf 85837127663781805736280084) (lf 12080332852) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738222026781) (lf 1826911) (lf 3195179)) (node (node (lf 55528894275619) (lf 123159664394326) (lf 55528894275619) (lf 55528894275619)) (lf 111063963566275) (lf 57731273482311) (lf 3473751))) (node (node (node (lf 1433745) (lf 12885426181) (lf 1433745) (lf 1433745)) (lf 7449600047) (lf 7449731147) (lf 132507192074449)) (node (node (lf 100615985504407) (lf 12215001142) (lf 100615985504407) (lf 100615985504407)) (lf 104465886920854) (lf 136904298930391) (lf 3326221)) (node (node (lf 4228112407) (lf 126456051843126) (lf 4228112407) (lf 4228112407)) (lf 105565801250972) (lf 6510338129) (lf 3359031)) (node (node (lf 6912663591) (lf 15033253984) (lf 6912663591) (lf 6912663591)) (lf 954875284410613892) (lf 130857387475110) (lf 3391845))))) (node (node (node (node (node (lf 286725) (lf 3359079) (lf 286725) (lf 286725)) (node (lf 100617059360931) (lf 15301689444) (lf 100617059360931) (lf 100617059360931)) (lf 47833655337027) (lf 66527500755017)) (node (node (lf 1433759) (lf 14228168788) (lf 1433759) (lf 1433759)) (lf 11745452199) (lf 14027448519) (lf 132507057660081)) (node (node (lf 118209782145171) (lf 589841) (lf 118209782145171) (lf 118209782145171)) (lf 66524279136309) (lf 136903762026649) (lf 3293455)) (node (node (lf 10805829783) (lf 12885426234) (lf 10805829783) (lf 10805829783)) (lf 34638576148527) (lf 12986944728738600452128) (lf 3522871))) (node (node (node (lf 303109) (lf 3482023) (lf 303109) (lf 303109)) (lf 10920724719606016802824) (lf 1035945575395639430) (lf 61030211084331)) (node (node (lf 3422724115) (lf 16644087928) (lf 3422724115) (lf 3422724115)) (lf 3691421747) (lf 5839167571) (lf 16712007864)) (node (node (lf 119307280507029) (lf 1966097) (lf 119307280507029) (lf 119307280507029)) (lf 106115288719541) (lf 12765570287955625001034) (lf 3490073)) (node (node (lf 87046200935750735069642768) (lf 123158187999296) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 4362575905) (lf 6778806339) (lf 3342661))) (node (node (node (lf 79174032212100) (lf 3219847) (lf 79174032212100) (lf 79174032212100)) (lf 11544125602) (lf 113813212455107) (lf 68726792478797)) (node (node (lf 83418980732527781374738436) (lf 589831) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11363446580124630417428) (lf 119311307415701) (lf 8389402689)) (node (node (lf 10404368998033204142098) (lf 126454038577176) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 33539064422427) (lf 53332555767837) (lf 3178789)) (node (node (lf 6644080675) (lf 1015880) (lf 6644080675) (lf 6644080675)) (lf 869298094524989600) (lf 13134568224772871192612) (lf 3211601))) (node (node (node (lf 1679533) (lf 1187845) (lf 1679533) (lf 1679533)) (lf 15906349229) (lf 14832771277) (lf 16175194343)) (node (node (lf 47830433718291) (lf 1966087) (lf 47830433718291) (lf 47830433718291)) (lf 11437260579666835947542) (lf 122610110881991) (lf 3449251)) (node (node (lf 12684894365) (lf 16107601972) (lf 12684894365) (lf 12684894365)) (lf 68723570860077) (lf 52232909938767) (lf 3440943)) (node (node (lf 88255274414894044026257412) (lf 136353804124246) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 55530505150531) (lf 13208337187768711561254) (lf 3440987)))) (node (node (node (node (lf 1335429) (lf 3506535) (lf 1335429) (lf 1335429)) (node (lf 819750800901554310) (lf 15435907174) (lf 819750800901554310) (lf 819750800901554310)) (lf 56630687899719) (lf 8121032805)) (node (node (lf 1187857) (lf 1089626) (lf 1187857) (lf 1187857)) (lf 16040583343) (lf 16040714439) (lf 1085498367919390896)) (node (node (lf 7896026202252887867526) (lf 14362001425) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 3825655833) (lf 9150593986187843240088) (lf 3490067)) (node (node (lf 14966579355) (lf 737338) (lf 14966579355) (lf 14966579355)) (lf 106115691372719) (lf 123710025179345) (lf 3522875))) (node (node (node (lf 1351813) (lf 3473779) (lf 1351813) (lf 1351813)) (lf 10920940896786848202760) (lf 40136939708425) (lf 61030076801067)) (node (node (lf 82814444134824463330082835) (lf 1187847) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3959873587) (lf 6107619411) (lf 8389501021)) (node (node (lf 119307817394325) (lf 1015825) (lf 119307817394325) (lf 119307817394325)) (lf 136902151184567) (lf 12765570287405265141786) (lf 3244315)) (node (node (lf 106113677910169) (lf 16107700288) (lf 106113677910169) (lf 106113677910169)) (lf 106115691421873) (lf 6913024035) (lf 3342663))) (node (node (node (lf 237573) (lf 3441021) (lf 237573) (lf 237573)) (lf 4094009381) (lf 1679437) (lf 13429720636300764741676)) (node (node (lf 117108257235091) (lf 14362001415) (lf 117108257235091) (lf 117108257235091)) (lf 103366442524836) (lf 118761551593620) (lf 3162371)) (node (node (lf 1286173) (lf 10201563160) (lf 1286173) (lf 1286173)) (lf 11584834534455804051482) (lf 68725718556701) (lf 3375401)) (node (node (lf 11208532131) (lf 125358553464916) (lf 11208532131) (lf 11208532131)) (lf 5570601027) (lf 128108474179749) (lf 3424597))) (node (node (node (lf 647185) (lf 10201636888) (lf 647185) (lf 647185)) (lf 4228259887) (lf 15906611405) (lf 16175194287)) (node (node (lf 30238650327059) (lf 1015815) (lf 30238650327059) (lf 30238650327059)) (lf 105015777091735) (lf 122060287959238) (lf 3383707)) (node (node (lf 14832607389) (lf 105565330604086) (lf 14832607389) (lf 14832607389)) (lf 68723570810925) (lf 123710025162911) (lf 3260721)) (node (node (lf 810742502000967812) (lf 15435874394) (lf 810742502000967812) (lf 810742502000967812)) (lf 55531042054213) (lf 131407277777063) (lf 3375457)))) (node (node (node (node (lf 1597575) (lf 3441003) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 1966186) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 98531217785703672605851654) (lf 136904835916005)) (node (node (lf 663569) (lf 15301910628) (lf 663569) (lf 663569)) (lf 4362477613) (lf 53331750412361) (lf 811059)) (node (node (lf 31338296188951) (lf 15033171985) (lf 31338296188951) (lf 31338296188951)) (lf 35737953542169) (lf 52233044189211) (lf 3162391)) (node (node (lf 8191210140627843104918) (lf 868410) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12953575583) (lf 123709890896033) (lf 3309887))) (node (node (node (lf 319495) (lf 3375481) (lf 319495) (lf 319495)) (lf 58827831877675) (lf 12101532530700077023240) (lf 13355938164705535475754)) (node (node (lf 29138736029715) (lf 12080021511) (lf 29138736029715) (lf 29138736029715)) (lf 3959840787) (lf 6107586579) (lf 1711436585126035516)) (node (node (lf 7969822186296669536392) (lf 10201022488) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614280857) (lf 68725987057755) (lf 3440927)) (node (node (lf 123705863938201) (lf 14362001480) (lf 123705863938201) (lf 123705863938201)) (lf 106115691323553) (lf 1876069) (lf 3490121))) (node (node (node (lf 1286289) (lf 3383707) (lf 1286289) (lf 1286289)) (lf 11879686315) (lf 6241787981) (lf 131957302001836)) (node (node (lf 117108525703317) (lf 15033171975) (lf 117108525703317) (lf 117108525703317)) (lf 846777897163456660) (lf 47834326425623) (lf 3227907)) (node (node (lf 2214830101) (lf 12080185396) (lf 2214830101) (lf 2214830101)) (lf 1548349) (lf 123160135106716) (lf 3506473)) (node (node (lf 3020202019) (lf 136353669906516) (lf 3020202019) (lf 3020202019)) (lf 97322144410151951708749891) (lf 129757741613220) (lf 3359063))) (node (node (node (lf 647215) (lf 12214902838) (lf 647215) (lf 647215)) (lf 7449468971) (lf 6376005711) (lf 132507192107241)) (node (node (lf 84023517546408279781031942) (lf 12080021521) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 104465954168982) (lf 123709622509781) (lf 3244301)) (node (node (lf 6375612447) (lf 12214550582) (lf 6375612447) (lf 6375612447)) (lf 106115557138589) (lf 14967038111) (lf 3473717)) (node (node (lf 6912532515) (lf 1015898) (lf 6912532515) (lf 6912532515)) (lf 125907840311491) (lf 130857454854310) (lf 3514795)))) (node (node (node (node (lf 873787397950718084) (lf 3244397) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3825606695) (lf 1966204) (lf 3825606695) (lf 3825606695)) (lf 127008023044291) (lf 136355080093924)) (node (node (lf 1712273) (lf 1089642) (lf 1712273) (lf 1712273)) (lf 132504104607917) (lf 132506252353743) (lf 8121032761)) (node (node (lf 10330428900450345598984) (lf 15435874321) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 66524279119897) (lf 52232909905995) (lf 3375385)) (node (node (lf 35736342732825) (lf 12885491776) (lf 35736342732825) (lf 35736342732825)) (lf 1581121) (lf 1013431976446263456) (lf 3391811))) (node (node (node (lf 1368199) (lf 3473785) (lf 1368199) (lf 1368199)) (lf 10994520702001000833058) (lf 58829979639883) (lf 1941613)) (node (node (lf 46731190542357) (lf 475143) (lf 46731190542357) (lf 46731190542357)) (lf 33538661720085) (lf 1531270608053633044) (lf 16040845503)) (node (node (lf 50031738724379) (lf 117657945423896) (lf 50031738724379) (lf 50031738724379)) (lf 1116994424628740248) (lf 51133398294557) (lf 3277089)) (node (node (lf 8264866511433774596240) (lf 15435874376) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 869299194305118384) (lf 59930162274341) (lf 3342667))) (node (node (node (lf 1417349) (lf 1105925) (lf 1417349) (lf 1417349)) (lf 12685025453) (lf 13758980293) (lf 61030076833871)) (node (node (lf 7822122132367603810436) (lf 15435874311) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 34638307680279) (lf 1540282755446358038) (lf 3293443)) (node (node (lf 10805813403) (lf 123157382692916) (lf 10805813403) (lf 10805813403)) (lf 68723839311931) (lf 53332690034775) (lf 3244331)) (node (node (lf 3557138469) (lf 125358687682646) (lf 3557138469) (lf 3557138469)) (lf 1613893) (lf 57731273252903) (lf 3490135))) (node (node (node (lf 1695889) (lf 12885991488) (lf 1695889) (lf 1695889)) (lf 91277957943850287122169894) (lf 6375989319) (lf 132507192074417)) (node (node (lf 118208171548823) (lf 475153) (lf 118208171548823) (lf 118208171548823)) (lf 1515577) (lf 123709622509721) (lf 3162383)) (node (node (lf 6375596055) (lf 12214681654) (lf 6375596055) (lf 6375596055)) (lf 103915929829532) (lf 6510338081) (lf 3408183)) (node (node (lf 30239724199971) (lf 16107962464) (lf 30239724199971) (lf 30239724199971)) (lf 1026932878448541828) (lf 1908841) (lf 3424613))))) (node (node (node (node (node (lf 548869) (lf 3408231) (lf 548869) (lf 548869)) (node (lf 127005338427555) (lf 16107995236) (lf 127005338427555) (lf 127005338427555)) (lf 56629748359235) (lf 8121032807)) (node (node (lf 1695903) (lf 14362001413) (lf 1695903) (lf 1695903)) (lf 12819226795) (lf 14966989007) (lf 1085498367919587536)) (node (node (lf 118209782210711) (lf 1187912) (lf 118209782210711) (lf 118209782210711)) (lf 4362543159) (lf 136904298930329) (lf 3326223)) (node (node (lf 12819112095) (lf 589882) (lf 12819112095) (lf 12819112095)) (lf 34638576148511) (lf 123710025212121) (lf 3359035))) (node (node (node (lf 565253) (lf 3359091) (lf 565253) (lf 565253)) (lf 10920940896786848202788) (lf 1035945575865442438) (lf 59930565173323)) (node (node (lf 5570207763) (lf 1015813) (lf 5570207763) (lf 5570207763)) (lf 3959857203) (lf 6107603027) (lf 16711876792)) (node (node (lf 101715631349911) (lf 1966225) (lf 101715631349911) (lf 101715631349911)) (lf 101717107974297) (lf 12765570287955625000986) (lf 3522841)) (node (node (lf 87046201075363972919820304) (lf 125357211287616) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 4362477601) (lf 6778806307) (lf 3162439))) (node (node (node (lf 237585) (lf 3375485) (lf 237585) (lf 237585)) (lf 3020251173) (lf 13826097355) (lf 68726792478765)) (node (node (lf 83418980840616371454885892) (lf 1105992) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 11363464596172608667668) (lf 121510330671253) (lf 8120967233)) (node (node (lf 87421711769747) (lf 10201415704) (lf 87421711769747) (lf 87421711769747)) (lf 34638576115755) (lf 68725987057741) (lf 3162407)) (node (node (lf 2886000675) (lf 117661971955796) (lf 2886000675) (lf 2886000675)) (lf 1597507) (lf 13134568226422339960868) (lf 3342673))) (node (node (node (lf 918828892453732484) (lf 1089553) (lf 918828892453732484) (lf 918828892453732484)) (lf 8707709976289488486564) (lf 15906513101) (lf 132507192058063)) (node (node (lf 30238650343447) (lf 1966215) (lf 30238650343447) (lf 30238650343447)) (lf 11437233557518980268054) (lf 122610110881943) (lf 3482023)) (node (node (lf 14832378013) (lf 136351522422836) (lf 14832378013) (lf 14832378013)) (lf 68723570860061) (lf 52232909938719) (lf 3522863)) (node (node (lf 99517413499043) (lf 14362312790) (lf 99517413499043) (lf 99517413499043)) (lf 55531042021443) (lf 13208364209916567142438) (lf 3490139)))) (node (node (node (node (lf 1597573) (lf 3539303) (lf 1597573) (lf 1597573)) (node (lf 1035923583015338118) (lf 16108011622) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 56630687883331) (lf 7047258185)) (node (node (lf 139273) (lf 15033171973) (lf 139273) (lf 139273)) (lf 8781505959783715651750) (lf 16040845519) (lf 1085498367650955440)) (node (node (lf 7896026205551422750854) (lf 14362484822) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 8120639543) (lf 1117012018962530456) (lf 3178773)) (node (node (lf 12819095703) (lf 15033172026) (lf 12819095703) (lf 12819095703)) (lf 106115691372703) (lf 123710025179297) (lf 3277117))) (node (node (node (lf 1613957) (lf 3506547) (lf 1613957) (lf 1613957)) (lf 10920940896786848186376) (lf 12101532530700077023300) (lf 61030076604459)) (node (node (lf 10134659219) (lf 1187975) (lf 10134659219) (lf 10134659219)) (lf 3691405347) (lf 5839151171) (lf 8389500989)) (node (node (lf 119309428072601) (lf 1187964) (lf 119309428072601) (lf 119309428072601)) (lf 136901614297241) (lf 1810525) (lf 3277083)) (node (node (lf 123705863954585) (lf 136352327729216) (lf 123705863954585) (lf 123705863954585)) (lf 106115691421857) (lf 7181459523) (lf 3375433))) (node (node (node (lf 368645) (lf 3473789) (lf 368645) (lf 368645)) (lf 7315234853) (lf 5167996997) (lf 132507057823949)) (node (node (lf 99516339626131) (lf 14362402902) (lf 99516339626131) (lf 99516339626131)) (lf 103366442524820) (lf 120960574849172) (lf 3187075)) (node (node (lf 2214830107) (lf 100067638165556) (lf 2214830107) (lf 2214830107)) (lf 11584834534455803985946) (lf 123709890928845) (lf 3408169)) (node (node (lf 11476983971) (lf 126458065109076) (lf 11476983971) (lf 11476983971)) (lf 6644342851) (lf 129757943210180) (lf 3473749))) (node (node (node (lf 253959) (lf 12080021509) (lf 253959) (lf 253959)) (lf 7449485359) (lf 8707854109071898132676) (lf 16040911055)) (node (node (lf 47832446984211) (lf 1106044) (lf 47832446984211) (lf 47832446984211)) (lf 101717107859607) (lf 122060287959190) (lf 3178761)) (node (node (lf 1302559) (lf 12214403126) (lf 1302559) (lf 1302559)) (lf 68723570810909) (lf 15101321423) (lf 3375413)) (node (node (lf 1026915284114751620) (lf 868442) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 55531042086981) (lf 128108608413863) (lf 3408225)))) (node (node (node (node (lf 1335443) (lf 3457387) (lf 1335443) (lf 1335443)) (node (lf 3825524773) (lf 16643981418) (lf 3825524773) (lf 3825524773)) (lf 98531217821735768159698950) (lf 136905372803303)) (node (node (lf 1187977) (lf 15435874309) (lf 1187977) (lf 1187977)) (lf 11215908654132681342992) (lf 12396576851988690042896) (lf 679987)) (node (node (lf 84626873552489231146975240) (lf 15033573472) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 66524816023605) (lf 51133398278219) (lf 3211543)) (node (node (lf 1318945) (lf 1966138) (lf 1318945) (lf 1318945)) (lf 12819292335) (lf 1013431976714764496) (lf 3350935))) (node (node (node (lf 581639) (lf 3408249) (lf 581639) (lf 581639)) (lf 58827026554915) (lf 12101532530700077006856) (lf 13355938164705535279146)) (node (node (lf 46730922074131) (lf 12080701492) (lf 46730922074131) (lf 46730922074131)) (lf 1482805) (lf 1744981) (lf 1958111)) (node (node (lf 7969822190145161576584) (lf 105563317338136) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136902151184537) (lf 53332555816989) (lf 3522847)) (node (node (lf 123708011454621) (lf 737352) (lf 123708011454621) (lf 123708011454621)) (lf 106115557171377) (lf 59930162520133) (lf 3539273))) (node (node (node (lf 1417361) (lf 3211649) (lf 1417361) (lf 1417361)) (lf 12684992683) (lf 6241755205) (lf 131957301805228)) (node (node (lf 117110136316053) (lf 15033491552) (lf 117110136316053) (lf 117110136316053)) (lf 1499191) (lf 52232641372183) (lf 3252619)) (node (node (lf 4093878293) (lf 116560312827956) (lf 4093878293) (lf 4093878293)) (lf 35738222026805) (lf 123160135041180) (lf 3522857)) (node (node (lf 3557072931) (lf 14228095060) (lf 3557072931) (lf 3557072931)) (lf 13356277955) (lf 1062977070777794724) (lf 3408215))) (node (node (node (lf 9961593105864873607174) (lf 475141) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228243495) (lf 5302214727) (lf 132507192107217)) (node (node (lf 100615582834835) (lf 12080783412) (lf 100615582834835) (lf 100615582834835)) (lf 101167352037526) (lf 136903762043093) (lf 3260685)) (node (node (lf 2080595991) (lf 123157516910646) (lf 2080595991) (lf 2080595991)) (lf 105565801316524) (lf 1008928926440472734) (lf 3506485)) (node (node (lf 3691372583) (lf 125359358771296) (lf 3691372583) (lf 3691372583)) (lf 125908377182403) (lf 1071984270166769830) (lf 3342691)))) (node (node (node (node (lf 1089541) (lf 3285391) (lf 1089541) (lf 1089541)) (node (lf 7046832167) (lf 16644014200) (lf 7046832167) (lf 7046832167)) (lf 127008023109831) (lf 136355549880550)) (node (node (lf 1204243) (lf 1966085) (lf 1204243) (lf 1204243)) (lf 864788446912544912) (lf 132506252353741) (lf 206716307046456)) (node (node (lf 10330428900450345582600) (lf 15436226662) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 4362543129) (lf 52232909905947) (lf 3408153)) (node (node (lf 53328528777241) (lf 116561118134336) (lf 53328528777241) (lf 53328528777241)) (lf 35738356162593) (lf 1013430876934635680) (lf 3490115))) (node (node (node (lf 1630343) (lf 3506553) (lf 1630343) (lf 1630343)) (lf 10994736874783114616866) (lf 58829979607107) (lf 68726792478821)) (node (node (lf 46732801155093) (lf 1105978) (lf 46732801155093) (lf 46732801155093)) (lf 93089501971846011145191444) (lf 1531274456545656852) (lf 15973728446)) (node (node (lf 50031738740763) (lf 10201284632) (lf 50031738740763) (lf 50031738740763)) (lf 1116998273120780440) (lf 68725718605901) (lf 3359011)) (node (node (lf 8265006124671624773776) (lf 868424) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 869299194305118368) (lf 13134568226422340206660) (lf 3490125))) (node (node (node (lf 1679493) (lf 1089543) (lf 1679493) (lf 1679493)) (lf 15906250925) (lf 14832738507) (lf 61030076833839)) (node (node (lf 7822230220957683957892) (lf 15436144742) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 30239992635415) (lf 1540278906820018198) (lf 3326211)) (node (node (lf 12684861595) (lf 125356405981236) (lf 12684861595) (lf 12684861595)) (lf 33539064504365) (lf 53332690034767) (lf 3260715)) (node (node (lf 6778363941) (lf 126458199326806) (lf 6778363941) (lf 6778363941)) (lf 46734143692867) (lf 61029808136231) (lf 3539287))) (node (node (node (lf 1302663) (lf 589829) (lf 1302663) (lf 1302663)) (lf 11879702695) (lf 7449731143) (lf 132507191877809)) (node (node (lf 118209782161559) (lf 1187898) (lf 118209782161559) (lf 118209782161559)) (lf 35737953558581) (lf 136903762043033) (lf 3211535)) (node (node (lf 6375858207) (lf 16107618358) (lf 6375858207) (lf 6375858207)) (lf 1564735) (lf 53332555735073) (lf 3424567)) (node (node (lf 56628540137507) (lf 136354475212896) (lf 56628540137507) (lf 56628540137507)) (lf 1026937276495052932) (lf 66527500755045) (lf 3457381))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3424615) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127005875298467) (lf 136354743648356) (lf 127005875298467) (lf 127005875298467)) (lf 47834058006599) (lf 7047274569)) (node (node (lf 1695919) (lf 14362386518) (lf 1695919) (lf 1695919)) (lf 12819226791) (lf 16040730831) (lf 1085498367919587504)) (node (node (lf 6715326495144419672198) (lf 14227767313) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 35737953558553) (lf 1117015867454570708) (lf 3358995)) (node (node (lf 14966595743) (lf 14227767354) (lf 14966595743) (lf 14966595743)) (lf 11732417495893935505438) (lf 123710025212113) (lf 3391803))) (node (node (node (lf 1122437) (lf 3391859) (lf 1122437) (lf 1122437)) (lf 10920940892388130586632) (lf 44535120453701) (lf 59930565173291)) (node (node (lf 1812127763) (lf 1089660) (lf 1812127763) (lf 1812127763)) (lf 3557187619) (lf 5704933443) (lf 136904768684216)) (node (node (lf 119307817394327) (lf 16643981329) (lf 119307817394327) (lf 119307817394327)) (lf 136901614297269) (lf 12765570287955624935450) (lf 3162395)) (node (node (lf 106113677910173) (lf 126456722931776) (lf 106113677910173) (lf 106113677910173)) (lf 96716463925156082222497824) (lf 7181492323) (lf 3227975))) (node (node (node (lf 368657) (lf 3391869) (lf 368657) (lf 368657)) (lf 3288703013) (lf 13691871426) (lf 68726792429645)) (node (node (lf 86321931657363) (lf 14227767303) (lf 86321931657363) (lf 86321931657363)) (lf 103916265447573) (lf 120960776315076) (lf 211114555015232)) (node (node (lf 10604478619) (lf 16107372568) (lf 10604478619) (lf 10604478619)) (lf 32439015923739) (lf 68725987057693) (lf 3227943)) (node (node (lf 3422871587) (lf 14227816532) (lf 3422871587) (lf 3422871587)) (lf 4765294659) (lf 130307766132933) (lf 3375445))) (node (node (node (lf 253969) (lf 1187973) (lf 253969) (lf 253969)) (lf 1433647) (lf 14832738501) (lf 132507192058031)) (node (node (lf 47830836387863) (lf 16643981319) (lf 47830836387863) (lf 47830836387863)) (lf 11437260579666835849238) (lf 119311441649815) (lf 3514795)) (node (node (lf 12684861589) (lf 12080611380) (lf 12684861589) (lf 12684861589)) (lf 35738221977645) (lf 123710025162959) (lf 3178801)) (node (node (lf 125906229436579) (lf 15033172058) (lf 125906229436579) (lf 125906229436579)) (lf 46734412161093) (lf 13208364209366475784230) (lf 3539291)))) (node (node (node (node (lf 1204359) (lf 3359083) (lf 1204359) (lf 1204359)) (node (lf 1035927981061849222) (lf 136354877866086) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 56630687948871) (lf 8121032777)) (node (node (lf 270353) (lf 15033475168) (lf 270353) (lf 270353)) (lf 1450033) (lf 8781650092566125297862) (lf 1085497268139327664)) (node (node (lf 1253401) (lf 737297) (lf 1253401) (lf 1253401)) (lf 66524279136281) (lf 1117015867454570648) (lf 3227925)) (node (node (lf 14966579351) (lf 15301640250) (lf 14966579351) (lf 14966579351)) (lf 12953575607) (lf 123710025113761) (lf 3162431))) (node (node (node (lf 73735) (lf 3539315) (lf 73735) (lf 73735)) (lf 1400875) (lf 12101424440460528091144) (lf 58830516477995)) (node (node (lf 84672462880915) (lf 10200743943) (lf 84672462880915) (lf 84672462880915)) (lf 3691405331) (lf 5839151123) (lf 8389369917)) (node (node (lf 6789122479188201341064) (lf 98966247473176) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115288703129) (lf 53332555817045) (lf 3522845)) (node (node (lf 123708011454623) (lf 12885917760) (lf 123708011454623) (lf 123708011454623)) (lf 106115691389105) (lf 7181459491) (lf 3408201))) (node (node (node (lf 630829) (lf 3506557) (lf 630829) (lf 630829)) (lf 7315365933) (lf 7315497035) (lf 132507057823917)) (node (node (lf 117110136283283) (lf 737287) (lf 117110136283283) (lf 117110136283283)) (lf 101167217803412) (lf 990910679573102740) (lf 3195139)) (node (node (lf 1946378261) (lf 12080070708) (lf 1946378261) (lf 1946378261)) (lf 11584825526706189451290) (lf 123709890928797) (lf 3424553)) (node (node (lf 93469629776035) (lf 14227947604) (lf 93469629776035) (lf 93469629776035)) (lf 5570650179) (lf 129757943210148) (lf 3490133))) (node (node (node (lf 385031) (lf 12080685108) (lf 385031) (lf 385031)) (lf 3154468903) (lf 1695823) (lf 16040911023)) (node (node (lf 47832447049751) (lf 10200743953) (lf 47832447049751) (lf 47832447049751)) (lf 105015642742935) (lf 118761685827734) (lf 3178765)) (node (node (lf 2214846487) (lf 116560447045686) (lf 2214846487) (lf 2214846487)) (lf 95509714830349899919622172) (lf 15101321375) (lf 3391797)) (node (node (lf 1368103) (lf 1966170) (lf 1368103) (lf 1368103)) (lf 97926681079912863791333380) (lf 131407143297191) (lf 3440993)))) (node (node (node (node (lf 1597587) (lf 3506539) (lf 1597587) (lf 1597587)) (node (lf 2617548809) (lf 1015914) (lf 2617548809) (lf 2617548809)) (lf 118211393151171) (lf 136905372803301)) (node (node (lf 1319057) (lf 15436128358) (lf 1319057) (lf 1319057)) (lf 132503030849709) (lf 12396644407632502292496) (lf 203416228479026)) (node (node (lf 10330428900450345598996) (lf 15301640209) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 3825639449) (lf 51133398278171) (lf 3227927)) (node (node (lf 35736342749209) (lf 16643981370) (lf 35736342749209) (lf 35736342749209)) (lf 12819292319) (lf 1013431976714764448) (lf 3440961))) (node (node (node (lf 1122439) (lf 3424633) (lf 1122439) (lf 1122439)) (lf 58827831894059) (lf 1663051) (lf 13355929156955920744490)) (node (node (lf 46732801122323) (lf 12214255623) (lf 46732801122323) (lf 46732801122323)) (lf 31339638579221) (lf 1531274456545771588) (lf 1958079)) (node (node (lf 7969822190145161560200) (lf 10201137176) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 864792845495992472) (lf 51133398294605) (lf 3178785)) (node (node (lf 123708011454617) (lf 15033172040) (lf 123708011454617) (lf 123708011454617)) (lf 106115557171361) (lf 59930162520101) (lf 3162443))) (node (node (node (lf 1679505) (lf 3277185) (lf 1679505) (lf 1679505)) (lf 15906218155) (lf 7315497029) (lf 130307430383788)) (node (node (lf 117110136348821) (lf 15301640199) (lf 117110136348821) (lf 117110136348821)) (lf 34638441930775) (lf 1540282755446358086) (lf 3260675)) (node (node (lf 6241361941) (lf 117659824472116) (lf 6241361941) (lf 6241361941)) (lf 35738222026797) (lf 121510263619740) (lf 3162411)) (node (node (lf 6778298403) (lf 14362034262) (lf 6778298403) (lf 6778298403)) (lf 13624713411) (lf 1892455) (lf 3424599))) (node (node (node (lf 1302673) (lf 1089594) (lf 1302673) (lf 1302673)) (lf 7449468967) (lf 6375989323) (lf 132507192107185)) (node (node (lf 118207768879251) (lf 12214255633) (lf 118207768879251) (lf 118207768879251)) (lf 855785096552431766) (lf 119311441764505) (lf 3293453)) (node (node (lf 6375596059) (lf 125356540198966) (lf 6375596059) (lf 6375596059)) (lf 105565801316508) (lf 1843297) (lf 3522869)) (node (node (lf 6912598055) (lf 126458870415456) (lf 6912598055) (lf 6912598055)) (lf 125908377247941) (lf 127558852591782) (lf 3375461)))) (node (node (node (node (lf 73733) (lf 3309935) (lf 73733) (lf 73733)) (lf 3825524745) (lf 963883583311200390) (lf 61030211084387)) (node (node (lf 1543675923) (lf 1966213) (lf 1543675923) (lf 1543675923)) (lf 1080961229026328720) (lf 1008921229322190992) (lf 136904835801273)) (node (node (lf 88520954929301) (lf 868369) (lf 88520954929301) (lf 88520954929301)) (lf 8120705081) (lf 52232909840411) (lf 3424537)) (node (node (lf 53330676293657) (lf 117660629778496) (lf 53330676293657) (lf 53330676293657)) (lf 35738221944865) (lf 6913040483) (lf 3178821))) (node (node (node (lf 4899151881) (lf 3539321) (lf 4899151881) (lf 4899151881)) (lf 96218878664867) (lf 12175256455500821782594) (lf 59930565189709)) (node (node (lf 46732801187861) (lf 12885426183) (lf 46732801187861) (lf 46732801187861)) (lf 11363464596172608782372) (lf 121510599237829) (lf 8389599329)) (node (node (lf 50031738707987) (lf 123155503644696) (lf 50031738707987) (lf 50031738707987)) (lf 1116998273120764056) (lf 68725718605853) (lf 3457315)) (node (node (lf 1335331) (lf 1966152) (lf 1335331) (lf 1335331)) (lf 869299194305052832) (lf 13134568226422340206628) (lf 3490127))) (node (node (node (lf 1417373) (lf 1106053) (lf 1417373) (lf 1417373)) (lf 12684992677) (lf 15906480331) (lf 1648378493627121710)) (node (node (lf 1237015) (lf 868359) (lf 1237015) (lf 1237015)) (lf 34638307581975) (lf 1540282755446259734) (lf 3350935)) (node (node (lf 14832345243) (lf 126455917625396) (lf 14832345243) (lf 14832345243)) (lf 33539064504349) (lf 53332690034719) (lf 3391789)) (node (node (lf 6778429477) (lf 14362165334) (lf 6778429477) (lf 6778429477)) (lf 55530236715075) (lf 13208364209916567371846) (lf 3359067))) (node (node (node (lf 1433735) (lf 1089608) (lf 1433735) (lf 1433735)) (lf 12819243183) (lf 7449862223) (lf 132507057856721)) (node (node (lf 100615985488019) (lf 12885426193) (lf 100615985488019) (lf 100615985488019)) (lf 3825655861) (lf 136904298930389) (lf 3244303)) (node (node (lf 86441664369572614550798358) (lf 136351656640566) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35738356244535) (lf 6510321697) (lf 3473719)) (node (node (lf 56628540203047) (lf 15033401440) (lf 56628540203047) (lf 56628540203047)) (lf 1026937276964839556) (lf 57731273498697) (lf 3506533))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12ec200888109ea13ba567c02300420a8c16182e1145e1db2566c6e110092b1627c8ac4959700140898ac095930c8c1794ac195122b02563c4f3158b15a42764ac38c0a2b06011801f157f10541144abd90c6216c55e85710ae6022255ec86310b613c420e85ef01120e4c35e4abb8d8222923bbc6e90eed2ae64468ab78d7e2292556c6e70f9d2aae37087af086210042774aa189762a7e3fe88230f992a763e78a978fe61dd254ac8490f912a36523877294ff13e43504749953e10c23a3ca7710651c5e52b869c843b10242ef42018b3e1702039c7b1104620ea002c11301be087400285fb00e603a44388a89114207bc10088748dab126c2cc4201950e21b453f82a50eda1bac3c286fd10f20d541008348874713fc350420186fa0be2001c8610006216403a82010dfe20c43a34073800a17ec10e81ef022605d406f804b10c2000442c8a8911420e8c43880f3150e1c5438b871910da1b4436a86d90e521bfc3a48141054a2ad43b686eb0f0a01cc03a827506920d5443c86fd86561a8a039c00310b201cc15e8200874707bc2fd81f91556225211dca970d45001610e81ef022605d406f80230042007c00280e910e208ec4508a8710da1bf4116874d0dc21dbc17a832b10f20e8c1624a7f950e2ad443647a7854a0b0a37ec1ef10e22a541348a8710da012c430800110b21e9c03a86fd0da21ca40a082a514fa2a841a487a98dd61e123d3c87508de1e9c43c839f073a2a1c43682a51542214c53f47a790c6216c19582f7071a0e2c044423b8226008c00f87a704d20014074811302ea218442c823b15391d161c782f8847708ec1d28a9304d205d4026804b10c200043e98aa302862a34393423b84d21d12002c21d03de044c0ba80df0096008c00f800110b208ec43880f30e261c5438c86cd0da21b6439487490f52050400288a1150e21b455a876f0dc21d34556822c956b0a94559c02300420b0a558c32b0d492ab60f78a8710da0a9453e8aa10dd629fc54ac37d073a0bdc195887894fb0a3c0ca8a7c94ff0a3c0ca8785069229f61a9839f10f20cac1e140058046007c00281f714fa1e9e1168415952a1d42002c0250046007c002800310b20804039826910fa1054116843104de1d4a11dc21d022605d416e82df03f207d453f823b114221f4026804b10c2009400f80050002216455680750df61bf437f86cd0da21b543b387290f4e050420a84310f5a1bac3c28349073e0a52556c75d0f5a1ebc37586e10f0a1dbc556834910e92ab61478195004600841a9839f10f20f0c54bc331058621b21a3c6130d4108ee0ba811303ea07e453f887d0476218442c8a9c84df1b9c3d9423b82262a5a10ec1ef04de087455681f904760af6303887c847721c40ba823b06860d1c08980df05792abe20784d708fe177a556c21d02ea09bc11d8343068e07bc08980df112a2abc4388aad057b008c010801f045a1d343a886e10dca1dbc41d82bc955f22540f7811301d229fc556c5fb15572274554c6630be52a6643c8a8b86621a8a544c60f10f929fe43080250046007c0028859045a1d4c37387b310fa1d742188075082a1bfc3acc8310f4d08760ba826f04760d0c1a381ef0226037c026804b10c2000c0008859043a2a2c0a18a7f10e22a6444284ab15122a8437587d3104a2a8c03a86fd0da21d6411e8aa78b4e1a5a552c87d081610c2551c4ab0ac6103c26b4aa1804600843b68833057b0af44368a870d3a2282544c26f0e8b000c42c820115121d1254fc4010bed2a66137800110b213440798a890e2529fe0258175000209bc5458143043a044c430885901d207e453f88a115322a7603a8a890df52a6e25284ba95330874089887d152f1d743d88a958dca20ec34e4a938dd62a46419869c951f198c3464a7f910a225411d8343068e0134430885910fa29fc03a86fb0d9a1d9c542829494ff013443080230042000c3ae87af0dc21dbc15e886d14fe2a1411e8757151b1b343b382948ebb009400f875c94ff10ec0258861004a007c5428879066229fc3b586d90e760694249855d086a1eb437587df0afe1a9429184f5094a2202545c26f0e4e2a263668a7c950f0c9c17a4a85833e223444e8a8389f22a0630a86a094ff0134430829494fb1d9c0268861074a0a523aec43108e210d211dc04d0096000c000814104761cb440e875c94f70a941b082be94f30a8c17f81f90586178c3b68a7790a6200a53ac3eb0b8129ce2cf85be94e314143524a6f819e1322536c3f709860b441b98a6b86e20192534c4a50d2d299e27a84ec8f6f1edc420879e94cb17442e784690c9e0192531c5d10b9e11a41fc4a5b8916296a530c66f0916022252fc5a10c7a18c252ec853101d296e145808894b3200c429874a94af1fe452ac8491069294e17085e114a31dfc527c823101129360fe81ff145728ac0034a4b816212e2524c1d10ba5291e37287fc948b03a41714a4387d612da520c1f905c128ee51d87d2947f1b843b782c0947b1b843e484b894771bac3e34a398bf61a82518c00703c228c251bc6fd0de3014436886f0946b1b2c0034a33800e28c602886cb10821bba517c8530ef128b61f589b6945701d436788430df928a637e8074944f1b8c4254a25904a214c4194a2381fa13ba18ac31512d5288618f896a86130c0c1848950943f286450285fd1419) (ReplayFast.packedGroup 6 0x40738003028621e443a875d023a1d4c436832b10ea0a9435185fb0046008400f82c30eda1dbc37586e10f0a1d3457b81ef05ee08b41be8a7d06951d4e11d80e910e2037c0738003028621e419586a30bf6007c0118a8703de08a43a986e70f66044a3aec02300421c7439086e10dca1dbc3a882d70f4d050e01180210eba067c44684ff1102050c4368aed0f9e1b9c3ba8a388ebb008400f811d0e421b943a882d710da216c16c439f8956156c292400390e2000c3ae8add10da008c010801f0d4217ec1cf822d0e9a1b843b78a39858a216e1b488a4873f17ec0118021073e0b1444e87730c2a185c372889511221ff4100400390e2000c3aecab110f1000e00f8021023a1c8437287b10ea2009401186a10bf621f43ae8431045208b4148840b000508ee44280df04761b4417d86a3063a21e4087889d0c2a216c18588708477221411d8a3895571d3415ec023003e17ec15e8228847713e444684f5110221f45898879004a008400f8aab161e160425e87c90f9e1b8437387af0eea10d42fd86a304760cac1988871054621b2555c0250042007c5884a3980460084555887915fe2ac44368871054628e416f82c30ede1b843a68b0894732ac44388a3915f92aae06f8885161a220443e86a10bf62c14012801f15561f22589c0250042007c0cf8b11823a1c7437087c9097a2c3e2a088a4961b008400f8b0d0dca1c8408e819f158e2232586c6a10bf613bc2008025003e1ec4218887c95d70f54210475585460b0a3a7c64d00c91ba6374875482eb20e43a74005954229d2000c00501be0004074887102ea2bac4504201804a008c1004af583de0be2575c321157621e4010801f023a1c74370876f15aa21b455acab510e92b8e513877082eb00040748871000a037c0ba831d10f20e3c56986d0954b289c3e548598b3e177a394c40b0e2b167c2f146d1862e21b2111caed1101044e0898025003e2a920bac0230042007c08e87210dca1d4416b886d05b20d4c0ba887906560e3c1dd82f7051e07bc11142d78046007c543832703de2bd20bac87506b622920a1ca8703de2baa079cb010e990006002817501be012c000885905ae0b5407987150da21ca40a0814306422b8a578c48b0d192b8e010801f023a1c74370876f156a21b455d887915ab0e3c56447a78f4e21b216cc0230042007c08e82c515121c720a1c8a1009605d4000885905ae0b5407987150da21ca40a18141110a001406f82d905f60c7456a887885b70a1c04442d9804a008400f811d0e3a1b843b787c9156a21b456e84f909ea2234440852f09790b5e442800501be008400f887115c621e416c82d705be0b6c57888a1023a2c2e38e86e10f922b82578c8790046008400f811d0e3a1c8437086e50ede1d44578823a96131a84011801f15e12bfe19886a4951321243b742d9800a008400f8aff05b20b7408e871d0e461b84373876f107a2c2454488a096130af411dc023004208ea583c6030d392a26544869c960b2a6c4444aff800a0c2c57f4b038f5e2c0642487f895ff008400f811d0e361bac3bc82e1055621d257ec023003e1a9435083310bf621b4151822905c22bee517874a95f320f4579c7f30e452b8e5718884906f1b8c41b472790821c9a571c0df114a1b043618ae311412ae627c84ec94731a8415ec1f90227225430a889c800b05d406f8113000a0af40748a3910f221c4579838f15712bde011801f15eb2bc43514acf88860f6255cc87910e22ae456788a095e721e4438804b10c200042bb81a50e6e1cec36686d90e4e1e3c3b58141071e21c4452804d809a21e44388023003e0e241358ac910da29ec3b786e10e9a088a026c879009a2184011801f159221b444c836114f60a943b6876f0dd61b843c2874d0692088c11b82949473067c44682bd01d221c400281130046008455d88a1114a2bac4368a3906d20b1251cc023003e1dbc3ba86e10dce1d343e78aed110213fc51c4af18bf608a2577ca4f0bc52bb6012802115c92bae01280230042007c19386a50d4613fc2fd8881094612ec3e486e10e9a08a2574c83b149e1782573c3f700c92b9625184ba95a70c9c1794ac18dca1d42542c6970eda214c41242bd950a0df444280df15822b9443c82bd10e22b3e19582f2857b21e4002811305b60af444a80230042007c4448ad310da0b0c3b787750dc21b9c3a687cf04522a6c5674ad395a60cc4352874d09ea1b8444087c915350af643c80230042007c4448ae710da0b0c3b786e10e9a0af41144ae78046007c19886a5057a13d411488810eaa2a6c37487d095cb221406f819f15c72b144464ac1800a044c56088a095c3222454d8881158e2ae256dc835159721244234a85910a2b2c45080050226037c5428adb10e1216e195885b003a2a1c5648287041a00540e582cb059e0dcc06d8adf89ea1a9251cca3904512b7619386a495b72b14446819f10f22b661958ad5871e0bca54dc02500422a6a568c4f90d492b3e2fd8881153313d43504a85959e21b4568889515320b843498695150a21e41988ad515af17ec3514ad5804a008c010801f04521d3437087c90ff212ec2e08881112213d430986a69533008c00f87790dd61d2c54c4ad38046007c54cc229150a17ec54c4ad1857a00940118021003e08a43a5874d0dd61b843bc88030f920b8434986950bc6)) (q (ReplayFast.packedGroup 6 0x1294488474988ee2482365c3530162085c49085a10b66026c04c805700aa24b432b863d04322454365884b0dc61fec59385be8d9718f435985331221086627f89051212128c1f58aa10b85085e3d88217043110fe55286b2843307440ef88f500aa014c1bc82ca842f1ec448086cb125210fc37087af0ef60bec34f81df11ea0c9c19988f911e223f41bf82ab05c60b8407481ef0432085c0fc890d123a2d1c3a489048f631b2c49487b10662077c47a47b18d9624a456b86cb12521a8c36589290b66026404b805700aa0f0432b87b10c2a2492547c0e9144f0aac17147b1887e1b8440289210b42026c04c891d124a1a2c32c85e1071e07e447c47238d661bbe51387fa8dcf0c9c16546cb887e1b8441a86cb12021b9c48e85fd0ddd1b9e37386ef863e1a72373c5fb151e2492366c32307851b2e04c80970c161a7417d830d164510fe49085a10ff2211c0ef88f5087e24a43058b3f16aa1b2c1a982c7125a18f42de8b4d0d651b2e59f81df11ea074436588f101aa0b42365c1df11ea0744168843f12522d443058b5505f61a7441e86e70e4620ec37287b103be23d40eb81dd0ff224842d088ab10c6022c0588b5b01d2038c47c832312022d6408e819b120a2d7400386cb0d9a1bbc028863f16bf0fa42de4b5d87be100c2184b5b85f604645acc03f12092d560ef88f503a20b2c423892106a62d54496863d0d652d5e074837f05c52d5621f89290a5a1aee2d9809b0132025c02b8055125a195c35f86c1122a2404492859907821aec3454b5387d6241259fc9210ff210fc494892d1212168459f4b51887e24a43fc89210b422d44484892d167f18f459f4b51921a24a42798b4f922a1afc4964b4d8a5a0f6c2664b4b8d7e245259fcb2f120916ee2d0863f07da16f221fc7f91242168421f89050c1a16ea594c6150d4522b63bc88530e3516ee2de84778c7a24b221fc905168e24342dd81df11ea075c0ee8847104e20440e889210b4222ac431809b01320fac1f483df121213fc281891511e200fc49288ad05f61a7c19383310d1a23e4480865901d2067c08d871b0dd61de43e98b290d2a0abc31884db000e11dc2ad843f0db92ca617281f9151e2472456c4ff122a243459489210b4222b2594c8ab10c6022c25780070d961b343778051125a026404b85470d661b0c59448ad89fe24542818077115a0b3c0678109125a1a5c361890115aa2cfa5a4c2ab0d2d2d1e27a890507d624225a2c4dd08560462367c8430d9d28de51b80748dbf03a426e443f887e1b7c3dd4b4381d20b925a0c2a305c52cfe47c8b3d855623f259dc0b905812b9605e8ae49673037c2784a8f813602645474b378dde0142593c5fb164d2cd60ef8a749667128c598c0bd09712cbe30483eb0b792cb655085bc946b1b3451a4b2b8816135a594c35307862402592cb2510792c9e3478924963717ec04c8b1a964b2ab425c4b2391f22c861c783c0963f1acc1b088fc963b02f41604b1b957a249258cc3eb162f16f458aca9f096d2c4e11982390a4a148c09d813f087a10e45194377951a16fa1bac37700be0dd2588c1cb05da0b3a587c46508c21732586c667040a17ca3e4c41d0f912c2e23586569613119c1fc4b0588362bf42f884f10cce1994082808895fb006420d85f10bee199c1054af793ea13e44ed4ae18cce1a32561c66312392af602a80570136195c3474a7d94fa281255bc317156b00fc08e4aab85460a944b44a7d8c1a26fa407c6010c1a26ea28dc6b3108a1bac40788250c62146c34b4a598cc617c252aca550d3928e62b3859490b7208c3d847c98cca17c23d9c4010bf11e9e44c863d11211e16373883c8edf07bc2f9476b8f9e170c37387fe8ebb0ccc352411386661a8a026c8a1009a000443482bd02261d4e17d86a48227140c27e88810226221215ec2fb0d4508ee27e86a6809b013445042238dd6200c2f1404d800221a411d886d0ea6221415e86a30d4a013411142bd80460084196887105460b0c3b787750dc21b9c3a687cf057a1a84111c50304451d4e000886909fa1a94000886909fa08ec436802300420cb443882a305861dbc370874d057a1a823a8c8390fad1b662f18a5904511b4651d84d6885f214c3e9423b885e0004434833301be1a8c352850311022bb43e487cd0dc21b94555823b10e101363e686e50ffa0132217c885000221a416cc33309fa1a92100ca770fed013644e85fb0c2a185c025c04d1129000600088a10642012a026c2011121012e21780e90002228407380df0da222944388879071e2b244368ab7009621843a882d9034a1cdc39d86cd0db21e3c3b5887110f20e3c17c887503de01323a8c36110e91c4e20585de885f221400088a101be10bc18d8ae10f9e1b9c3ba8ab4885f10bc43886d110f2037c56a886c8e0b1c4c42087368da3000455d88a0885f037c00088a1114a2aec43c830f110a008400f8b0b023a065435f888d0ad210bc34e85fb113a1c1436888948e0b198c35e8391157a17ca217cac7110215a40128021003e20d441d86e10dca1f243d884bd10fa14b427885990802124421746d1861e07e456142d780ea1b7c382423b8ea20b5a000c0010da2037c11d80e910e2000418e875310f1044e2fd8aed0f921b843d781128ea70e3c569414386c20d2a001c80310a61eb2000c01f0042037c11d80e910e2) (q (ReplayFast.packedGroup 6 0x1042209c03508250fbe01283ee87e300941f84041803e010224bc093092d12560498494818300840604bb981362ee2575c03d15d52c260168b08883f00f420f4423807a108a212c03d0849108601e842087fb00b41fe4043806e010a24fc09b093d128604d84a081b300a406c40db8052036a06ec02901b90a7e04c829e853b026414e42a181320a820dcc097037106ee04b81ba94b700f452d41078072041a084c0390211042e01c810a842300ec108420b8076082a086c03902190fe601683f8837b025c0de420f8076083a109c03b0425083601d820c87f700b41fd43ff805a0ffa0f6c02b03d907ae01581ea82b7025c0ad4be1836e1672553c5990b2a06dc28648279092209c5534bdf8d0e121c3474bdd860229125edc6bf1391205641188148ee320e43b84811909220425ecc4830be12f5e25589c48df71bec03a474f88161d3a5eac56d0d792dde2058b7697a709e413b82e097a31a5417246f780a21fa437b4bcf8956135a5e6c6910b792f2e29989c697931a1c232868c978f0a8c074830105ca2d6c26f48438b3e272a367c6cf000d1f0e05882c08f431f0c42187a08faf12ac41c87d709b52f1620085f0830307f42d585e082b706040ad81ba8e9f1d3c2ef4bc38956271a3a7c69109b9135626a82e48ca7193c3a746518ca2018c32947a590821e925e0c20705f12efe0c6819114cd2ef616782cb02ce036a5ddc38d01f20bca531ca63005a17425dcc465093d2c662cf8b18976f0c145dac2ab17670dfc1704b17894a2c5a5d8c849094a2ebe4138696975b109c2158583074a08aa529c5a714a52c0e581843085b700ec16d4bab805200b42654ba9894a290a5d3c1df07d62e525d2c4f5099129a61f58a690b7a291c4154ba388c61a2a5cec1df173a2daa5d0c18d09e12d662cf85a114152d265a48b590f612e7e07982288df7210437d4b9d951a0afa100c5df040216f25cdc69716b2135a5ccc029005a133238cc07501e21c0440e8718972f0a9415f4b95896e2a7c2e04b9390961aca5c8c03f08612e3e55284b68f9720e43e54b8d8dde16fa3fdc8390ff51c7e41c871e97170b4447a47838f321e0a59cc40116712e2600b841b020e13c25c0c40b169b135c2ef8a93949e1f62401ca9310052c6e2fd8b628ef31de435d809b012e014c02b859b0aa92b0e30985f2952f185c347477980a6015c5a68779121a13cc2ab47cf8f9e2a5c1604779969a014c02b8779125213fc2ab477980a6015c3bc8556951f16842df42df85be179237fc6ff00e91de65a686bb01360264280890511e224b45c086c1124a24043bc88098bf62b0a3bcc69d107620cc411885310121de454786bd0cb2198c4238b1a951f0df41c788f9151e23f25c3c0e9170b102c26e4b838c221732561c68d0c062b0a5c0cb4d00a6015c49685570d8214044808b2311e12df63318b6f871e1af25a6c05300ae155259ec4ab0ab61ec258fc6590d151fc63f987f08f0b025c04a83330a062dfa375c4ab0f611b9604c8097071e0cac1e046e186f60efa35dc92d16de24342ac852d0132025c02a80530d7624a43608901124a24443728b1f0dd61b8447c838f077e0c8c1bd46e189561b843c24b1f90660bec34e860f12091e164128b3d0d2d1b8617d809b0132211c34686e10bf61e12423c663123a1f4e2d389208dc30bec04d80990d1a1a2c2fd863b0d3a1ec441a88f10dc20cbc4238b1f11e91b9604c80970d720f0235dcb6f169a01ec03b86bb09fe15d235dc6a10bf62dbc4868559122212ac5c088f915ba23d449286150c2e247448289190816167c26b87d30fb21bac37287f710121aec5be4b81895617ec49286150c2e2474482891903f2102c2cf85e3100a202437086e5104e1f6434b84e1054603a447a875d11e12dfe06a813696fb026c04c86a10bf618543458617123a18ec5b5891896f71ba41164b79865a04d25bbc5a70bbd2dd615182be96e7100435d4b7181622db25b7c05300ae15a42aa4b6d87b6132a5b5c1df14e52da630a868c96cf02f41614b658b3e2d8e0fc85e0959b07e434b85e1159a209a3bec8390ef9201e41c880696c3077c15f8a8d14e92c9605e8b250d392d6e3ed87f30f012d663ea8849104d2d5619388f496a3128c20583eb09ae28ec25b4b4d80ae014c2ab4b238132025c17d830f16451b463688b26968f185c4924b3f86421fe252ac42f10651fe6307869c8f6303a426d47858fb61e1434e447788ee0b023b5c4a3096d1aee32c85de88ef10bc3b642199242085c23b88f1016224b42d0863d043224242818501169624a210cc21912521afc48a84fb121a241425187b08433086435d8915121a24142a083eb0ed62c9a23bc0b1042e24842d085b308ee1d243fc89290432295448a4b27894612e235dc219122a13d45a389090b86150435d4b1b8e26247252ac92d0132025c3618901124a0f0c34f8abc8ff324b42d989210b42026404b86c1163624042df83c30ff20bec52a4a25906a1a723feca570b7d1b8e34b8a250d391b2e10385f88d772a7c25e421989f208644864477924211dc365892906a602c410b89210b421aec47a831b058a1dcc37287fd0b7e182448246bb86a624842d082c70c1616fc3fd86e310961aec496852d0d651ec659783eb15411b2e058821712421684365890d09ea2d1c48487490b861ff437287cd0976) (ReplayFast.packedGroup 6 0x124c2038432994319244154c9f91ea003c00980110fb52f2e2a08bca8f7711043dd80511152001a64ec5fb0ba1326e0bc8171023532662cf86010b81325e28186a4992b00443f24c93813e12bc26d4c918c2e1bf2647c0b109913236010801f00020462645c8bf118e2fe44574c8981fa04ca643c77515e60462642cb971832320e0ea8a32814f12bc05384da99030fd42634c7f950a210263ec4830d0931ee25480b7097131e6527873498ef167c5b04c7588fa135a630c6fb18c228a2639c5a112c131c605d811c98c32cdc1f086ce8afb1dd45798aad0ee6216c52380bd007e0fac6308ab70afa10d2637cc050836298a636c3f90ba531ae3e78b2698d31cf43fb85be98cf13f45ff4c65840e10746244c63811a02441164c6187d6183425b869114e9317e13682770449129e1e6879887c3129c1f084b698bb0f6c2e94c5b87d6171262cc617113d315e30a889e98ab16844ef4c53866a0cac49844bd87d612f2628c887187621aa627c6170d45313625184da98970a941af80bf05813126009800f0075311e01f822a983f17442e681cb183d311601f8434988718442e74bef8a6e2fba620c31918330a9460c4c3f8f9612da61ec4a7095228d261dc4fd17e9290e252852f148530e625986d2868718dc1a18526986f246c46d8a3696e3077c5b84c358c1e26e25b8cb01151217045b882c2986702c42654c3189ee30be07e84ec985b16b4615c4b10f3130a60fb81f31455309e248868a984b13dc2634c2383a2173a610c5d10b9a307e13081ea983b2c3c24f4c1b81fa0bca60cc35d0f4b076c15f479f8f4a1e7a60bc4b3096204f45154c158f121f8c58983489827082c608c0190396298a607c0bd0a5e12e2606c40b137d302e19a86a89813185c4f04c078916107a602c6130be1300e26b8bc58c222f121abc483093d09460ee8357052608cc1284c018a062ffe19686a497fb037c1794bfb827e28ca5fcc50317e92fde4fa89db0ab627a2488c9110026003c00887948f470fbc00387a297eb0cd43524bf38eca29745898632829b05bc053814d0281094632082508f570cb435147058b3e16943d540f182de04ec09f81a10e0a03c25f8c1a10dba1cea3d5c03508ea104c00387aa97df0fb425b4bed92b2156c4ab4beb9392271c2ad89c497d312ac26d4be7861a0c644a6482d86aa20b25f2c2ab05c12ebe4fe853313e12e762b88573002523b606b83730599137e07484de91d30c34190893091cb25ec31e897691c30c8401f822c91bb061c0dd48d98ca601941fb85d2840b08142fc48d580ba01642aa8b9891a300f401c84ee919b27e429989ec8433086448c48c996b218f42de48c58b4216f2460ca130c7a281245ec02b00520b3a45cc18f021122d65ad82e48087025402141c9855616840f881d704720b940e4877e91630c741828930914f27d429989e8912f24f407489729117132c0b484c690cf040c179485f8f2a14cc3f44831802a20c2429c03d007617e2269c7990bc6134c1724849925e0cb44a6484183be29ea41cc977065a2502418c0cf105f0b3c166825f03d920b6152831103be0afa415c1dd14e520a63008b9c8037227c00d4825910e2092411c8831045207643d881c8feb21cc3fa47f3914e1fca3f4c88f0fd11f9645187e48fc3226c3f047df90fe1f7a3edc86f0fb51efe43587be8f7b225c3de479d91261e723cdc8770f351e5644587948113219c0444037804e00da021c02700850106046802f0081022642f80888027004c044401180220222007c00f0111006e472801a904b233400d48239192006a40ec8c100351fd645c801a8fe723b400d47e991aa006a3f2c8e900351f86470801a8fbf231400d47db916a006a3dfc8b100351ef646e801a8f3b236400d479b917a006a3cac8d1003501fe03f801a80fb01f400d403d807a006a01dc03b003500de01b801a8103020400d40398072006a028c79500a1001e3ca800680eb1fa403a46db8fd21b6a37ac81d0de91b7640e86dc8daf207436b46d390621b4a387c8310e1d1e3e420878e8eaf21043ab473f90721cfa3ccc849175d0f4e42483d28e5f212439740ab909202aa3c5c8490fc11e1e42487868e7b214c39e470990a61c2237cc8530df11d9642987de84f71e6413d470b8f321c2a0bfc79902fd05663cc81588ec71e643c547258f321c92240c7f3090111663f984588e671fcc39947018fe61c023b0c7f30fc91d7e3f987da84a3208c12841c99046072234bc82f0d2d1d0641686968e7f20a434b473d904a1a5a39ac82b0d2d16c63fa85b089031efc24044598f7a11621e9c79b07a51cce3ce83d284f71d9413d47318ec609ea128c76104a11cbe3af825083931cfc0e4470b8e820722384c73d039105fe39a817e8e0f1cc40bf47038e6605fa0acc72f02b102ae38480aa8e031c2c05546f98e0e02aa03ac70300e91bd6380807480a31be402846f38de6014236ec6f500a1001e36e80068db71b6c00346d78dae001a369c6d3000d2f8e2d08a6894db00b45364b618c1a2d82100c59f04012c662ff8b18960b004c5824afd80262bf2526c03314992c9618d8b249713004c5c44abd81322af25ddc32917752dae3008b6a94c300f4530429581220a520d0c08f0341069604781a48347023c0d140c38042030a062c0210189078e01181e281e300c40784411806a)))) (q (q (ReplayFast.packedGroup 6 0x102c5e340278a0a009a66dc1df0c1a336a64ec20b0bf11e36016802b1939050605081408b731d0434b8799155a1ddc41a84bb058616e434e436f86de1b743c64c57906a2eae305869c973313d45d545858b3e2e6a013c335004d042e006800b001213e428288870f7e21fc1f58d1080bb132c41140278052009c67e401d803a1ae402e4089859e0ea4168405d90e6003400580090216007402e87e51a9e156402d8029005621dc12187950556161443782cf05a20cbc1da87bf173215b42b4856f0112221c14684ab01d21ec40f788b498a31e0c1724b998012002c0068b990fe51616439800d0016002400e805d0fca1fcc2c28b998d7e223a2c2c05b00b20ad41bd88770012002c00687f306c221cc155801d00ba1f946a785590ada15a42b78089110e04a4441847710d606dc1df8299003504a60168029099a16145d5405d8012002c00687f30ab204a43ed887705460d8417f805d0ad2142c44387bf08ee0526697882280bb0024006800b0f2a04a43ed87f306c2235444181ab10d60cd469886a2803b042c439800d001600243f9800b001200340a487db003a223c02e83030602228c285886a80bb007444786bd07220e4c044887706fa002c004800d02921f6c02c805d088e1e545cc886b036e355c006800b0012166424d801a97330a8c5cc81ab11052e660168029099a2eac27988870b2212ac074848f05c62196200885f9a5a1e020d5c4a5035521761d885968a170cd4538401d8016002400681490fb60bfc5cc85770d7a21dc1be800b001200340a487db05461afc451889b0f2a235444184a506c2219442e800d001600740048d05017a21ac62883350ab61a8c60a8c570ea221fc59587bc876f03bc26d4149805200ac16782d107521af2085cd451a8e0e4c4398059001a002c00486b50fe621dc0a487950556354444788d510be220c08584d10d7e228c62881290fb60c040d5c0bd1a0904a6014802b1a91042e004800b001a1fcc441888f10e600a401388870ab604a40d58193021604dc19a86bf0fc906ae014800d0016002401581ab0f7e28ec43782cf076e0b42094c8870012002c006888310e600a4015812903561efc2858a3b1a9504a602d80590012064c0858129117a354e1bd83bc9aa3016400481490d6a351c1c9808510e601740d781931aa2042c6a98d578aae35562808baa9aa716642cb8129094219f41e04d5190ee0aac004800d00161e5444d87f30d6a0164016805d0056354444185570b32165c27c87e510fe128433186750f7a174c2d38603112618f45344d45801a002c0048795095612946a288249aa313cc5d54d479a8e0034004800b0cd6006a6a2c8231a8a2eaa6a7c2fb0606353645e886e9a9721bc6a4c331059d351e044800b001a0024334801a9a8b13cc46a4d4385020a7a5ccc00d0016002429685411732208a6a0c60b1a8116d654a87990b6a12da6a0c31903be168438b85be9a7f220c29c87949a7b19ac33480889a7713e457f4d398be234de2fb8667041534d62cf81f917ca1dec3bf8b011582216c52785bd045610d42f0863b163f0a3c2488b1e8afb077c2be82c299b70fac53a82c30d22336a644c029004e3222699c6a11a63006c63bc61718ee224a697c4ff175534b63af86de88ef128c05e84770f6134ae09b8133030606f2694c5a7173531de006800b001218543de8c7710fd349e1f683e51465349639e88449477128c3d88a3b1661348e27984c8951f07845474d2183f216a417280ed0da5347e1998d1d81aa0b3268dc06100be195a68cc4dd15272a4c2f14d178816181c01f85e30007000c219439d83f203a42058607007e1b7c3ec87dd15821c943c1822b02360e741734d15881a103c5154d138f061a5a607c4a5181d344625180bd0f9e12ea687c4ab0e7d28fe1718a3f0ef534363fd87710b7e342e34982be9a13061c0dc4a3199ae16f23f4c9150022003c3f441d983b228c2683c32705e105f601a86f102f934161b08539153b0b0454e84b882fb11ec0be8a2884eb0b8c13a82e49a0712b420184dc9a0302cc15482c095cf1324265816b15cd29ae4768a6a99ff0044009803899fb06dc09b4cfb87f2175267cc1d114f528e624d8a3899ef13bc67ac48915d533ce27f8ab099e30f6c2634cef87ee2e0a676c093011a10d44814ceb985a3212674c49d0b39339e2528524990f02b406c404d85361a2a00fc021003e01345598c8710d1339608d87250fb9338e12d829e99c32ab43a04cdf836e165a58ec313163933761ea83fa99b72a7425d4cd989fe1a9266bca470e693356017803311ae077c1144cd3817a2ada668c0970136333e3bc8598999b318c0ef8916999306dc19483bc8d77332404b809b0d761672665c4a5054a02dc09f87009993025c04d859a8ddb00d401884dc80831bb40204269845a08a413482948b6314ac291813f027614dc5194007800e16c2663c319062226b2662c26d04ee08aa661c22b0452091c14a4cc183f22f9265fc5ab03e6178265ec3d708b60fea65dc52d099132e625284b6996b100c65a426b84d608aa65bcacb0ef532d625684d699672bac2654cb1885e1eb2657c4a309ad2de607e84fd16f132b618b8b3b18321bc2654c535195132ae50a85a1140d32a609d85248f6707bc3d94ca7841217e2101c20305e12cee152835f1675329652785e49947) (ReplayFast.packedGroup 6 0x2c415c83531715211e47a86bb120a33042058b470bf6141449484a30136025c04a8659108e2d342ef8559100a202c5278599152a1d7c41d852d09ba1a7425c80df05f602c40974b47998223d435d850512522414251809b0132025c34686590cc6211c48e840b0c062d342ac8cce91eb12d466084d10d76143466088f1125a026c04b87790b3224142ac84a31a7a2d5447c87b10faa2a5425b8b3307d623d448c8b471acf24746b2cb6912492d1e5a386a305f60cc41ce890096ab128c4928b69123a2d4459589190faa185c54a86a316662d525b4c09b0132198c5b44d638c261a8a162c0bd058931d623f8c749ac3079c1684aa5954a1e926a9c1d10451353616780ad0fb5352631e85be9a7b01e403b807b0a72244267fc4a31701334631e892099930bfc4144cc1921a15a46684c778c0a14e45924c658f321dec5224c5f826e04d4056810c989303542644c3986460b325dec35b12d10dde30681df06ee20b257ac2f515ea0bca5d9c01701b52e6616782cb0b9e17440b3846904c601925bec4f5098d2d7e235816b00c92cb62588c3895cf19942b3848e94d712943714a659a16170246cc4f309d523563238b5e834f23441de81a700c9234614d83ba917b23e4008800f00261fd2451c9af13322ecc4c0489f804a008c2e245b78b6e342a3dfc8f10022004c00787be8b0b0a8c2c2489b91260b8417181f901d2250a449c9dd19822622447c4a507d62cb2004c00914d5221e0048cfe91070024573487f8012319243dc009189121de00488d880ff002403f407d801201f201cc0090071020600480808077002401d48538012234201ec00900791f9600488528ca7002432947db80122ef23c6c00914c90196004806488f705841df424982ca06ea0ecc1ed05a105261f683e503b100ae2cf8027003a00a4015410b89ba11ec26d401d94e620ac00e402b985228a411282490de100a60fb8c5f0bc1009e0ee801d83ae28ca006c4a3001702f418b8aa08013002c004800d0fe6009c43d86c111461b0c447887f029200340058009003a1fcc013887b0d82228c01483270fb60cb43df82fb110e00ac449805b8946016605e8aa080530024005800d004e21ec45e87db0622002c004800d0fe6009c43d86c1114622f43ed86c3111e21dc152836919b2220c44f802b112631dc08586a8804f1e34447801d071e0024005800d0fe600ac44980290fb6009c3f2805905f6182c0ef869d106a2a2453d879a80b31e34447801d071e221c268805b00b20024179837b077a33240c18108804f221c268801d0656009c37e82f11a9a0bca3c6c01d071e0024005800d0fe6221c26885770d7e228c44f832b05e20bcc37e88d50c2a35343c68882910f007402d8059001a002c00488251136223c3f986bf0d86228c40e832b071e22f44438b7d0376354a44dc00d0016002444d801a96fb00741c6810505e5226e005800d0012226c40e801d0ad20e3c5be8d491a7a1af25bec00b001a002444d881d003a15a45be489b803a00ac449800d001600243f986c111462e6427c888315ba21fc3ed889b06d216841888d5516c1357e33a8598954318341f58aa119b535762058c4d8956156c26b438181ce31320bfc13d070205fa626c5651899356e300840b07d62e42644c03f191105660cd80bb02b135661aa82a51051352600e800b010604146a44d57820a0be26aac2a50f3535461b680b90589353e13e83c09a9b007402d800b001204241778083030608341e08615053d336e0ef8cdb0d2629d26a3c1830781168e1ef85a30b8134fe24d8684991310142184c598956156c26d478d8f7a1e3443f4887803a13f4644478d8056224c2ff859f003a0bcc17880df01fa07bc44384a308163462340c3eb057715043b5412989461372016c0bd0f4900ae006800b001231643f287f3113e1b0440e8d470f1a00a43ed801d071e1afc447802d00561a742e985d1106a20ec41e863b0d0219cc5658ac115e61af443f82bb025234fc3594d4b8372166a57ac28704190aee1a9801d001a002c0048cc9077e1efc0ca803f023a046c15d80df15ea08a26a4c20d05f100a600e802900560c8c1674d4785f60c646a64d458c221742697cb5b09b912a615784a90f3111c6238849690df0f74519405d81d2313200ec05d10de00a401582d1003a016c02c8378968b0aac3cd486b8a5a16523d2c4a50a7212e21b3c3670f491f3e27b84ca80bb007402e888f10f6003400580090d861fca02ec00d001600243f9801d10f60da43e7805d10d614145a28d2f1105320e0ed8c828f9f0074006800b00121f3c3f24d33906610bc41d885b08162cac2168559092216525a2c05d1aaa21aa439c18302190176006800b001201743f2801d0f9f21ec08bc6c10fe5017600e887b0012002c00687f300ba1b0c447405d90e634cc44380e90546007443d82fd001a002c00487f306d2017427f888310fe02f42518d1105821db43ba842f15e62d1202ec01d10f60024005800d0fe60da44398d33110e0a8c17e802d0052045c296805d08ef02f43e78b32822f007443d836910e634cc44380e905460bf40168029099e220c05e8477058215643ba8af3022e06542cb4d3389f20ad4087801d1a630cdc3524d2f90e60a8c17e800d00160024699457d817a15f2696c119115a0b9262cc02d005631642e84cfd83f2)) (q (ReplayFast.packedGroup 6 0x1f6c06d805f03d936be12c829e9b5b120c20f4dab8a0235642644da983ce0b3a6d3c66d0cde2c8a5cecb9d09e1369613e829e9b4703441664da18a7214a26cfc37306e201926cec4f509d534262ce8d090b29366e1ca8d9984120bc26cbc1ad072e03e40c94d95866233626c9c351069a0ac415983651b230d8c5194a85905a167c5424c078be6301c2fb461d840e18726c7c439146d363618f899e9b17102c5cd4d898c1618145004d878c1628220d3c9fd0a5e27c2029c053034d2d7e0298b5e9733014c5cc488780a6221a441c053110521fe029887e90ef014c43b401180a60042007c053001d004e0298012973b014c5ce465380a6194a582c053160929b60298a6c94c3014c530478d80a61e3252dc05314b5019602980648beb014c43d800f0026004401e85f49b0b167c2fe85bc9b07058c68e400981aa00226a4c5a11a9136061898d009aff09841684c9580a6004c64a4d7d891212343654d7b94ee28bc69e869305c935e64ba81f913ed118e2cb859b08c61282004c0531a3a0b3c004825f1aef05ac1bc4d7584c609841694d73865e0b326b8ca190d7e27ea6b7c6c1135535b62768d6b815a041a5cfcb9f193135a620484930865359e144820a9acb0fec2664d5980a615342a780649a7b07e430385e29a2b040c17c4d058106021c677c41f19b7005c0844ae7883a126c5734cd182c206e2667c6110be5330630483eb085932861cb8395193d2ec61558bb082ef06dc2cd41418a52148c0bb8140852f0a5c3454c6f8b421b8a61bc589077d30a615586e297bb040403e4bcd90961f2c3b54bcb894216525d6c4f909d52e2e10485f296eb2c0454a85bd0d5612da100c3eb081617fc1004b6989462c625aac94f055625325a9c1df131d2d3e0c6839896971b0c4a84b2380a6003c4434b1b93ee2af636189a6952f2f2c4e4853913cd2a3e07d84ec925b2a14416492980a60044009800f0fe52496144887a92430414276491d8d8625aa43dc05310f5009e18b8026921b129448649198c2631ba2a9c641151d15462a880610aa516c625285b0885310a45d6457d8c1a336a013c60d0af9008e01180268293008c0a4439d860a0e7248ac0351a2924361528d04921300cc61441ab854a06aa482c895186d24061888d5886cf0c441b3482b8c9a33ba382c60110550f461e8870491c3183c47048fd8c0232823dec0530022003c00987bc91f3014c008800f002620723f2c053001e004c00887e485b7014c16d487b802221ea478c7250fa122ae15582e490c70c8c3bcc38f05e11d2615588268d0302c4166409b864e1a8a04cc01503ce1f6a02bc36900ab0bf45ba405380a6015402b89190136026454b892485732a543b5408b8226142203dc0fd064a0bd2029c63b00a501de3ed8d4d002a2bd2029c92d00ee014c02b89190e9224a449280798c2e2a2a03bc2b90ef22452029c2b9122a01dc3bc82fb00a501de47e807b00f201dc64f868112120ae448a854106c21acc42587cb0ee2022c252891081170a941b082c1016e312c15c89150a8222ac0458863096e24142a483dd19091f4e05e830105811a0615c891516aa1a046b3860712091d2615c8b4a8d030ae448a8b550d021d246b3475595e604723a4c92500ae246448284f5121a102c3a488f10136026403c807700f6185c3aa890119221a8c34688f905f60cc432c81f901d2327c2f282a30f0b3144406475585721b0c48a468180ae1a0448c474980ae24642818681924a025630b86a080af1d2402a805711e20ae448a807900ee01ec4968785193e24945b4891d120a2dac3ff8aad012a140c27e89090d02243204ac0550f0a24b402b88f1057224543aa8095066a1de636189008eab1d2403d807900ee1e1464f892500aa2da448e8b6b10021ddc0ef877900ae23c460084c90d4a23e405882fb0ea91e16496874900aa015c47882b9122a1e143ae890909fa1504486890509462c646b3409781fa2b5202ac92905722d3a029c099012e0154029837b07851b9654a8b011645086600a80dc842f0dfc51340578572245410b891d043224b435f89290fee29dc2cf85b30136026402a80570d8624944808abd0dca23e458d86590fa508663bc8905125a248431e85b316a6085c48e859f0bfe16f41ed821896a724244928217123a167c4968cd1157a17ec5a985bc957b16cc55e4b558d7e24a25a3c01503961f6a591cbcd096d085e10b890495f70a8c1724217842e249210cc4c70432133210bcb6912522bec19087170132026c331868b0c762da44948afb164616fc2de8b2f07b6085c4844b238b42248210bc779042e131a57dc6091aca24a247ac2e515f608a2423c2a317b9202600b80d88dc3167c2f046bb839607b215cc77905722424496809b012e01e403b807b0d7613fc28084f3125223c448689050d8224044928b2310121a74419842f0b3224442ac84ab0132025c02a80530f62136c47c80df071e2b5437048098136026440445498a920f9c25b4095812e02540298137026a02b406e42b9924a026c04c805500ae2d1c15c891d0cc618443e9c6570d150ae65a38b5511ea1aec48285051252330449688470fa60ae25aacd3d12590ae604c809b0d1618ec20585fb09462c6448c85c912420ae43ea8805106a2cac2f1869d0ab207e418f86bd11f20e3c48042b9952a2b2c41384b90d66) (q (ReplayFast.packedGroup 6 0x3c6e48d8efd12053c6600880130f391c1632087049e2b3c544dc4f178bc60b7439e4f159402272c75a89da9e270214043866907321af2788c9a5176e25da787c1b50b310a0e07b80388293167c53981490b79084e14181cd04253c361818b409bd305840b182cc818702940614c3d987a37a451a47478e8e37da785cb01165d3c26152873c9e0f02c45934f058f060b9a781c77b05c1337e2808cde8fd3004c3f440db802a036a780c989054a255a77fc98d054a256a77ec093011a242c20584329df70bc44bf43c3836e0f0a77cc32305e13bde0eb822c9deb00d401985e29de70fb432385bc9de3077c6a44eef907a1fe207ac0f500711d3e186897c85bf102c16f874e9dd30b5c3e28ee89493292453d417382f605ca776c361054a0d22690c5ab1a413bae18c8321125d09ae0fb826a82e705cc08d4ee9886210cc22884969dcf0c344b44ee5817a0c5c08c47478e8e2dda771c9c308162792770c42507b13b7e334868a9dbb19a435e449989321a2a6d1c32f1b4532560078c949db7128c5c24ed989f605da287c4c7099a03542874ed78df61d9c14a470983aa0a9c0f987089dab191451b4ed3866220ba768c5a114092e2627584fb17113b3e75c89ca9d9b26b41b489649d97060c2314e71977639c2764c1f91c493b1e0fc896e9ce739cc4cc4ec58b4e178a70cca031c322e52761c985137625b45db899a9d8319ac14b4ebf92ce270c4ea8a0913fe009c4a5405b937a277c4b089cf00b6251275ec299077d3aee186896e968725bc5a189389ccf399c4c74eb983be255275bc0e915f53ad62518b2a94430c345104eb3890a12343454a3b92c627844e88e0d12fa28ec4a34e698cd639a2758c2ff007e03a447a4eaf891212342fc4ead854625f2755c9a50c7a26a2096c12b025a36a2754ca01134e20b44af4ea7934e0dfc4bc4ea59c66286a706c9d11c1a286a5dbc1f9176d3a467258e91129d3a8e07c8b229d43306c03b4e9f8a02312274ec48908413a6e0398c44876b0b3c1da82d09d33163c1df4e9781a636aa74ac9dd0f62250a749c9e1128e25f460686de84e30d3c1a5827104793a461b489829d1f2acc4364e8d881634f2745c98912e2267c1bf88929d1325b459589789d0f1afc4944e858816169c741c2ab173511ee4e689c5165626c20b3c16708f53a064d5837f12f939fe155897e9cfb02b401c4e7b86060c6c4984ae593ca27544b38ae5129539e60f281cf04aa0b42124c3bf07760cbc1244e7786c20d3a73ac9e514222cac4e14e7386fe26025aacaab16a939c659182f290e7199c7344831826e20c443981329cdf25dc4bd88e5118939b619e82cc9cd7077c4b34e6985321a2a733c37f134939965a5895a9cc70cc41664e618c2e0fea72fc28504fe099272ec9770606257262acc5513b5396672c89ff143a1b144d74e599cb226b472dc6c313f9396635f86c113452c2625f8b089caf275425189e49cab14145ff4e4f82d2393a729c98901d224ca728c3b10b35393e0b582d09adf28646b78a1a9c9b0c941674189831202bc03e4e4b86c20d6c4a84e4988ce0fea723c4a3172939161558a309c87166c1d886a488b7188c1a443d788b60f5c1fc4893912625c2720cd9f05a1033606680ae991b32344344e3f854a0d541a54e3d810e0e625a9cb53129d38ee191882e9c730c5c4204e378b42264a71ac3d5083d38ce4d586c313f50c56230849e86130c244bf82fd13590c2618483149c630184031837887fb0f541fe4e2f934a0da44ae4cfd92c628344df897d128e33f44f04e2d89c6107a145c27f05161a2a715c8c1143538a61cb83950021050e15281429c4f0b2c168832519a10376099813502c20372712c5a70bc1388e4e884a313c138864e785a71399387e6cf8323059538764c484a3130d382e70589ca9c3717044648e1983be258270bc3af0d1538561978d1c9c270a743454e118bca26f420589de981b30345064e0f96b2280c2d38a009c1b15044fd4e0b8a8227d2704cd711435381e23083f89c0b29341704e03942214e44f54a598c2a2962700c06100c60dea227c44f190937fe02181369bfb077c18882289bf70e0c1c28a289bf318cc40888049bef0c6c5834df583ee19742f04df387160f026f8c3bb077e0ca40dd4def8ed612dc25289d69b4701946cf8da29bdb0d943594deb95d613aa6f4c2b30e79374e1ed8dd29bcf0404278479389ee31221c4c0750f260e226f2c0d50f9d2fee09d8bfa9bc70a1c1054de18ae615c443d4ddf8d8226026e5c6bd1b960be46de887e9a2b15cc2b886b90d6a34543f24ddd93f614cc4f74d1584120be468a84e90409376e17785f89bb303f427d84ec9baf291c2e040d98996222c06c4dd5899a048c2634dd38a5a131a6e8cdc91a2a0e5435b8db70bf12e7600984171739373e05e8983121a26ba6e6c41b0079372e0828da69a2b372417c8d151b4e370c01c4dc9872e355a6e3c3dd0b61371602181309b87106c2fc4c27851e18ec613843298e3066c6384dc196460bd26dfc68d0d0a097414e4dbd8ae604142f784f09b77194c3444db98cc61af26dbc41b083a003c01e4db582c606e2412c013001e00444124db389e210743f24bd58d822842443c20910f619b45ea487f841221fc27844438886123c23083d888e319ac3348886886b10c423884349b6301941fb84c68fb7) (ReplayFast.packedGroup 6 0x97413183be9e07209c78148038c0a200c5b150598c86191437947e18026003c00887e0a0af189c1a44c4b86aa312c7d1476f8ede0b8282ac5a11349414e302869ca0a33d444f1504f933e26a452285a11a2541363af84dca097193c3444fe78c2217c27c7cf8f13ed3f760078fdc8cab17347f38654a08326a42d39040a04b03e48124129806a00c409488caa093264c1bf897a9ccf399c4bb4a2d93820fac5034561939228b44fa43b78ac20eda823c6131ff141160188718a0870eec1e08d9f04c6058c1bd504193063c244a8503f8c12280281ecf8113a940ee5a48948a07316845a447b38efa1d4417087b3195d40de1938d9aa03f407c4c650359c6a3082410c821141940ce4fb89c9136e3ad44ec503193ea1afc5044ccd999a23ca817c2db19ba17e2816cc99141135fe5af8d7e9d6f27944a5896713020c6c75b502b83ce174a7f1cfe3143540a650b85a114111ca64e189e50e522822813c40b13113e962d48fa4a04b0c941794bd597aa269a410c603137d197e410865ea04717f430189b89d0f3a1c3f4502185323eaa80fc975176a268a80eca15140e18f450e41bd837a05840b284c8a037032c2655019a0221a541ce50178d8627d44c6837712b540564d38935133e266c808896a9e573cac5085013a022102c34886dea023102c0fc830b01d21e1469e45f58c2a17d2807ca63184207ac03183f88fb71f6c41745f58cc617d2806cde90379402e33684190be13f1e7e386a2a0132c3400850078faa135a802c63b1885400e244848d0be14006140827d0be53ffe2c586a0908f25744ed8977108e2502711c96313a2388c5028947001626fa7fec41d1759316e6a48c5a94b73fe416d8a5b0be500ee01d803d0bed3f7600980111fb9316e62d89bc9ff7257415189769ff317dc49285f09fef17cc24585f69feb0ccc5384ff38906166a7f7c5a70c65203e4078fef13713fc64ed89b914023a344bb405b80b6280a7f7c607140100364f289d51412270c4b3800d12953fb64ce89a7133e266c10089a49fd700646104fbf866a06dc7df4fe98c321a823e9c2a30fa53f9e2e882610b993e1e4f28f8714213f961958fcf1f96370643d8dc09fc726541b089629f970a641c58fca974711ac5d14fe19132237c48f8a369fbf224446b8917146d195623586549fbb00f401c84f09fb70c045b34fcf81fa0cb47e78c1a9f1f26347c789a29f2326647c889ae9fa72844504859f1fa53f66347868505020a7275fc9d512963afc4b38a0913863f5e34a800a9fab18f44b04fd38bfe29d25a0c2fd16813f467c98a0c9f9f0b6c17a4fcd807200ec17a4fcb87820eec0b181ba99c333845984fc98d423f1e19a85088da3128c3684fc580be07a43c64fc38c0e26f27e0c035006200cc68c4fb98b3e3ee27dfc50518bd3ef63bd82e4916b03a445a4fbb900a34f27dcc2ab1b15292e1a98a4a9f6f25044bb8fb58f622d6c5ab4fb38e1a03027d8c63b0d0d3cae79589e49f5f269458e89409f5b2d6c4234fab8d1a2ee65dc86868fbf003c00980110fbd3ea65448b1c829331ec0a44fa7927e1b0c49a4fa5895a10345cd4fa3966e28d405b83110581150e05f854309713e8605f84b8803b180400e42df8c060b7a7b9c0151ee536862528da09c0b0b8c07780ed1c0900ae300802a9a6b17fc69a401d913e0072758c5ff1d61134e30284d2973f18045cf4ed781223b5a5c4c41b171135ee0fc8d7a9913181c6444df58b4e37d2384c5ab0e1139de1528e769b2f15bc6cb4f9f8bfa1a727cec5691bb10c1e1cd830686130ad41844e2d891238b25afc26316bd3e6e32e81ff1c493a5674a89789f3327144ce893916ae25ba7cbc12315e93e5652885e49f27181c4df4f91976e26027c7cbb712e92e660f38b989f1b119c2e64f8b8ef607e457d4f89866a1a8a7c3c9c313020e744a54f7f8a0a3dfa183cf7d060e24ba7c2c5a714253e0e0f38a629f032724361899c9eff0ccc3534c0b8a0a302a5abc2ab060e2d5a7bec2fd060224d27bdc2ab1a262eda52fc9cb14be273a7bcc25f00c93dde3008d4894971a5452582cc9eeb167c1f58f709ee7040c57a4f7199c212da7b7c2ff062e24c27b6cc790e253dae1b086b29ed32b2c3594f6781060e347b2c20d1a0d000e00185de9ec739f44174f6184b2096c1684e4587d6391278cc00f1e31344618b8d1090630354199850310613c1636f80e906163c143ee4f5f8ebe1d02758c96f1d8e255475c8eb1127100161f582cd059602c40e880048ddf1bbc4624f5d80ee07446a44f5b854a0d545b044978f82125a7acc4211eaf06347aac017020d23461b888d09e5726644e189af1e5626027a9c25904be0efa7a8c9e50d7e27627a7c9810d7e25d27a6c9991e971afc4c64f4993ee1afc5084f4785fe25927a2c2ab0f093d0e074830b05c928fe07680b7147d3d061c8839319293cfe0f485d29e7b265450689ab176e25f279dca0b13522edc4bd4f3993be29144a24e3d810a38f279bc95d0b3e257a79ace5f073119c604280830ce13cce12b82409e630e441c989289e473c8c5074f2f8cd63cb61c886bc9e57102c794cbb714a234f2793c9871d8e2f944b74f2591260c344b84b43939a3b1c5a14cc985560d846644f23976e25fa790c2ab0f31134e4198a2f1076293c41a830d03f20aac2694f1f8cb21af278ec3191081))))) (q (q (q (ReplayFast.packedGroup 6 0x208c48884a51aaa1e7641387e0822f00dc64a80130022003c08b479b9e1218245484795802600440078b448e032e1452a8df68beb0a94255813f01c602cc68087010ee90e761528a8485ef2bcc3af811b09b606542ac8462806f00440078013006e006a066c38f05ed00de01b87de807b4064348839c806f004c008800f0fe600f455088f9006e3c6430b86a109fe370201bc5f50f7a16cc2cf85f50f7a003c0088013007a214c412840b122212ac3cd8aa111f222f401b90191a7a1efc40288310f32355464f403d802600440078823007a1e7406686150f7a244425289290a722c6431e87e0819b004c008800f0f2a004c008800f007a1e74306882307d62a843cd88bd094a03343f4909f0a5e196425b87c714ee17d45b287bc819b0044009800f0fe60044009800f1046129401e879d0c1a2a8447c879b117a0c141f58539096e1f343e88a470eee033464f81df06d22992066c7cd10b61f1c53b80130022003c01e879d0c1a208c1f58aa10f3622f46dd8f7f0f7a1efc0fc86e1188a19642488dbe807b0044009800f154223e43cd88bd007a033430b87bd16b6327c49487e10b4e3efc7bf87bf203229fc4124fbf91f2370636187e89b170f74369905896b70044009800f0fe60044009800f104600f40668911094a1ef430b8b5b0b4e1f825adcaa111f20da43cd88bd05461a5c3bb8b1d0d861a843df85050fd12a863cd88bd0022004c00785f512221ef45508a8b193e0a8c5ad88251532208c49484a50a721f7c7ba900f1e312d6e3ef8aa11516327c3cd88bd0bea1ef44968f890f7d2a860098011001e00dc3cd88bd0bea1ef40fc89110bf6185c3ef879d0b3e2a84412840b09561c5468c880b01d21d7c3df8d5d1f7e1fa2550c5f50f7a004c008800f0c2e1e742cf87df0f3622f448888531252208c252853907d62d147b8492d83f20bfc15180e920262d6c57d479b80260044007879b06563f323cdcb2310f62a1c64f80110026003c47c8aa110a620946c584ff0d422a0430b87bd0f3a167c0098011001e3554488879b095624b26c5c00f0022004c5508853104a2c8c43d8a87193e1fa42fa8d550fc224443de87df0b4e12ac2ad8d8a90a713d44294aa18022004c0078823164621ec5438c9f1b821efc05e88f906260044009800f104624442528b2310f62a1c64f87df15423c6430b900e9b830cb46e050b981a606cc09850b7895a16b43cc4a6f831e29bc08450b582d6155a859c46108ce1662451c8a313320aac4c050b1934226bc4d489a512d6168431e860f055629a284fcfab213e36fa857c0fb01ee402401c4bb9957240043338bb8a15b13a40c78ff8a01b0ccc5bc8c1b030a4032855cc051acf359c2fb50a98d2a0c6c16050a78b2a166c852c1650371428e21d865b0c61295e305869d14ae3522312c6251b4142862ad89729233301420d86131232072c807509f893e018c14e509d80be155284dcb3d1281426611b834885730ae43ea5097839602b282fc6150136417a3edc9d913ca14cc4eb40ad905e02b43ed50699ec6005c45c505f9b761854545906916520bec1998a9919ca417c4d18975127e279c4ec84ab21321f743c19096a1331b7c2008a58a12f2d5c4c6505f8a6626d44b9893d1342275c01f819f01d2417a672c94b13fe26bc4c089f3138627940cf8b3d007e03a46724d3980320f5469c50699b7641e23e2c7c5086939164e48561096d36ee30a809b20d200646dd4c5593b625c44d98c550c1a39126ddc6150cc617cc6dd820a996318346588430977b25ac5de8980a0d3185453f8a8b14b22bf620f8dad010e2bf2377c60d07d61bba2f7c5ef20d22712472c8e5130142565f28e5305cd424e4f489f30c7a27b244bc89713ad42463d284bb208f270c1f58a089bcf12747ec403b80762f0e3318fe68077185401d81e7161a00645458a63153236b420f8afd8cca36fa2f7d069178504062668b5f059900ee01d86151516026c3508101083217bc27f8c1d1572198c6df45ef8c2a2aa401d86150136040408986a115fa142410585ef1b770a1c55c8fff0d7934de4d78539133900ee30a803b013604046d6841f1572082c7fb4ab9a0022b82080cd371fcd03367f38665208d00ee30a803b0f924244066800f124a400453f8faa819b18543e48fc51516020c080829d1bce2ae40668c1d1b75424630a803b0be617dc3338db702022ae40668653212103360a280cc957315ac55c50918c2a1f247e28a8b183a3f62847c8f10239379e08085ef0416379c0c88ad2a11b15a42ca508b99ee2bac0428d6aa11342246b54cf789ea33dc5335089810a063c5758d9ca10f132c06c80ad002e3a765338e9d09dd406e281901aa10b106c1fd508383de2bea840c42f1ab941fe0f48064a0fb072c603507b880a102451541a7834e274a83cca9713e627fc29789d4a0ef16bc3cc50758a0626fc4e883eb0a5e37ba839c3f9083e130c6915071831e15d2837c9d3034e41a425c4acf959e004a836c3ad059941ae2b884eaa0cf41a483384b8a0d3129425189d6a0cf2a5c29789f2a0cb15d435e5063890e12342cd506181460554519505f82361c6c5178b571315417619888ec9b07035c19985031b0604da140cbdf010e0a0460e868497bf2f7c60e868ea0b70c4c1b4853908ed05c620081ef0bcd05be0b8816f05c528b651689d284bb) (ReplayFast.packedGroup 6 0x429609d834a9f0700647c142818502419e12c829ca0ab1004794427b83ee0a4413d504f853a1a22826c8250bed3fde2b68ff6a01f3084855900f083238d2820c1ef0bed40662468574a027185c04d4ff78ade003a578c41f1b5a2bc27f5c489031e003a7edd04d0e813f3608d811d013e03122fbcff70bee301c71a8fea9f8f184c7e383469f7f06140c182f887c71b3c1f186f09f7b29445b14fb786c220a27d7c2ab1a262f927bfc4ab094a279454c89d4858b0da41624f6d81a605ac2644f678a060ccc06a81329ecb0aac7ba4f19937e2ea45024e878b4e27e20a4cb01152a0522725c573001d370658c8af6981f303c4b14db585463f6a6d8c7510f9617bc819906708f50de672682cd105e07941bc4d91864e2bd4041818d1ec930ae27e869f09ea026430980771ece07a40dd838f1a0e36941e041bb9bd206ea437c4a50f4a12dc2a480bb016a21ba2d4c5a9185535561c98391022d352e1d68db49a5f106c275856709de42b42754cd79ab236c264fc5cf0b9a07a41fb8064992b035c2a784c8984f09840f64be1a0063fe244fc89f11212e865f08e08887f1e9429c843e96e71684509407f83222e8203ec07d00fd020639b81a480ff020403f800e96db14e46f74b67817a077c17f82a316ce2a342be423b866a08ea5b2c2ff16c12d6e30a8f88968b14145404aa193a614e44f84a918cce19940074a858b422512532c991134e25e45ab8942925324ec4d989c50016276a429c691006a00c4270481d93120aac4b847e9864a306a3efd08d158e15a42a781051a951c0606b806488e315a435e40f789e615a42758b730d79036606c87e912a225ac15187df0d3223fc45f8879134226bc6b78e59130626a472580f7133e12ac238856f0ada1ad438089a70feb209c41a90528e03254438089a50b42335c12747018c223f9c804903488e3268443c88bf11fe25ac3ef87e912a203644d786991ade39644c189a91c9603dc4cf84ab05463c4c38086bd06fa11c44d387f50b4226943088ccf1fce07bc5f2877b1c6a2a2467c85d08feb260c4d782a31e121e643b6877b17ca07bc6678841134911c64b587e912a20a8c06c86991ade39644d48879117e23fc3ef89a1135e260c72580f7133e1c0435e837d08e212ac2d3882720823c0c34b877b0faa1db40f787631e1a29ec16081430692027c07781d1016204e411781cf015e20741e28aa314991c064d084ab0cb2198c4d385a71336180c7b644718d3235bc4d08879117e23fc4b587df0fd2254406c89af1cb2260c4d48e4b01ee267c25582a301be11c433189a7104e1f545c2899a88e3037c4d08879117e23fc4b587df0fd2254406c89af0d3235bc72c89831352392c07b899f09560a8c35e837d169e3c34143877b104e1e644d385a1199e269207bc2a309f615a427680df01ee03ec23886bd06fa3c343bd8acb15121e1c6168a7b02860d2409f813b038209143698bfb20b214f435940d98fd225443ef8699126a26844d78d6f1cb2260c4d4899b035626743808569158e13cc78984eb002e198c42986110bda26940ef87f4802f1084575801701b1214e33185f30d7a0a1c5a74701926a266c4c186991ade26843f4895112d60a8c3ef899f10a603a42558701134a269c30886630be617c40f784011a5e0b92488c00f0ace429a47ccde9037122f6852859490a726844cf84ab055626a42d0885316920df43cc85590d7a20d43318f9f134d21ee276859b0306003a429c99f0956413a412c1cb04151fd6307803f199e17e44d284010b421a7441a883b16022b0442d85bf184e23823f4c7f5126a266c3ef896b0d3226bc6b78e59130626a419e803f0c1e1a7441e88250fd22bcc4d3899d0cc6214c0e882cf0162046406f80e9158e267a429c69d10762b0452b8229134a07bc66747e9906a25ac4c182ab1352268425a84a50fd241543cc47f58d3235bc3fa8e58904b20cc5178835055626842d3882709a607e4252899f05ca1fcc4ce482381be3ef23fac7df1336183c34e860f135e26a44c189a1106a2c043fa89a5216218f44ce88c501aa14045b647f5906628bc4b58983055626a43ef87e901aa36ac7e28611134e169c26981f9133e0b943f9c0df158d1fa64198a2f12d6260c15589a9135e20d46168acb152a1f7c47f88bf10f2267469b84a50f4a12dc2a48799104e0f6c2d789a70cc618442f985cd03de18ec32982e50d66052c04f8d908fbf0c344b540099892379423380088f7f00c40198afb116d09c609f82708f7b15a415a84f91ffa2eb435086a508c617a419b83b10d791e762558f6c8f2b0e5c007436f86aa20b41b74745934220b44f4436f9f5e272a00dc9db134a3edc4c7401388d2131a008c4a51729003e008800f0026006c08b87bd0cc61f92127c60b1de1055616182bf02aa093c1b742df807e3ba2066c037192a2c8c009801110f6003c18f80cd11f101064198a2f03f20c3441d8a4f0c0a178434982e505c205e42d485e5197e10bc56082df01d203b448a8a35008209aa08bc11711f21d1445e879512222c8c007887b0022004c01b8c95022e23e406687bf1d0e2b1c41284ab0f391d1643d8b230e89033617d830d019a1fd23dfc037192a0044009800f104624442528605022e23e4591869d106a1efc64f8ad5117a1e543cec037192a181434e879d10691efe0088013001e)) (q (ReplayFast.packedGroup 6 0x3cf628084c91902032a78cc59f15253ab684784b899cb008478c4c4b854a312a06ec4e901b931b64588ce4947b02ec51e4c2b9a7630aa1b7c39b06dd2cc62688b30947f0084830442b8c1a10aa162c2a3147d051618982c4819f169c851407d819e01f2083c14500f9040e081807c818f031c03e40cb819601f2064c0c900f9027604e807c802b00540834109802a0422086c0150219187603d861d0ad215cc2b88de103760b6c13e82f309ca2b741e08e588c3b18745ce82f3020a249435e4b9d872e0b6a30ec08700f6026430e82ef1b96083243fcd371341187603d8085013221fc57a407b8fd203f403d838f072e0e545ce8de109da21fc27e820d03ce36a45cc861d059603443298e3118d93a264138a129c0727cc4ff855b13c93486050894698df2684635c4a5133930364ff89af033e252a5e9cf87135d2cc674a8e8909b62cac0748936916322c449a830b12d529c64c68975134624fc7da89d88fdf079c0e747b99c06273239bc54116611c6638c83711b491c6617883bb04fa36bc16546a98ab627ba0d0c60b18dd053e34e8041861a20ec4198041149e28bc2178d7b1a7a03bc34886931a4231d45e986fe8143043c3548c0d0e3213f428289e114e227ec5068f93073627444df89ef0a5e102c62687d5152a1dac1f383dd0ea21fbc3ec8a4f0f16156c36884a51246238c44e8ce72156053c0508a350e6e06843dc813d1329068603884930342160a538c7190a0a3a923dcc78b094a339c29190ab01421b4c48487b90dfe179432e84408e3329c43ae896317fe3ab216ec693081612943ea88051d6a2a8c26e87130bc6159405482dd04ee1c62538cc0d13a226fc80689e10d5228344f78a1b0a72248c471889d1ee63fd42858a7112c626ac17d836918d602fc7d1877b1e7a2ffc4be4f3d85aa3cf27d1c369094a2a5454487990b5215241b385ab1f4540368068c3b12fa3a9460689d10d5227bc25289bf141a3fd42b4896309d60a8c2008fbb142540361968ad11ee72fd475240dd81fa0cb40218f73201a0372606cc0d13dd43c650689bf0efa1d4457d8d5d01be33dc4f04f6781be2bea606cbf91d4a3d9c5fc8c0112fa2dfc4b182a30a0626fc3548a0d1426169c6068aeb20ea2784877c56909d541d620584ab1f7530364d5897d137e28342b689951e52100460684eb13c13eee2d388271f75406e2cb859d0ada12827b3ca1b0a0630cc5bf8963180225f417f86a905462fe44d5836905821db45178f3c96ff3004418c0d50666010c6c18b7f05b220c41fb8d1d1ef20b3a5bfcf670666140c5bf818320363794086500f81aa3932353c3350a061a9a51bc13d146d3c662928523029e0f245194e0d895627ba6e6ca130956168456b46a98d52286a56bc2a303be31a2433c6130f563732354c86713c227bc255900f12fa1aa44d58e331b9a1414502875d1426258c2d0836905461cf43b681df00a91aa6807897d10ce27bc4f084ab066a2fe42858d6313a228147068ad70eba1aa44b185fb054626fc78c83eb0f9a1f4417f81df1ee2291c3bb8d0b0d5a171256bcbf913a2219c28589fb13de0cd46b18a0520ea26fc3e683eb148e284c7158ad71189403e4f7832d1802358c4e88a05142638ac2d0900f0a1627ec58b89bea01f39547194dcd868e184c28181131823403c60885f690cf286c4338613140a17ec274897d09fa1d744b18a1305fe077c77888010eee29ec4ca486789fa1a82274c32d09fa30bc5118dcd10ce13a26e6c4fd1446107461781911f9d13a66e684e9178143b60c88a5a962f14bc1f5860d162d34ae06a8d2aa1d710046ce4307860e24c44a6831312d542864ba90a112e12d964ad89f5136e2d944ba50e9883617c2092c12508c5439e00589f4a1cb261c49989850016263a871c94b13aa43744e150e1810a06bc2b58462a0c7274445ec9ef128e258c0d58994890f436c8318487117931c686d818508c528f6638853b147a1c7286fd0df126a0c4449750df862e0c744a850dd92ce002c50450db88c62f2c0dc50d98842120c04290a6a1af24f449b8a6912813d6e4e68f5b1375373e4ce893512a2373c4d04f7d9c5210743654307860e3df44a84d8f8876363a86ac2a50e812a4e2058a931655434e497901112ad3dd67ba895291730bcc17888b9002a08327adc95f1402269c4c883111eb543461bf8faea19f27ac25289cca19b27a425289caa19724e4252893ca193337424750c78d2a1a4425589b5127a25cc80889eaa18b25c42558972a187383c3cc442b8efe293c560877b1602167c0fc8d3d03be37f42158c98a1831d7c59550bf9372254c4c2899b073a26ea5b3cb6712e5006e4ed801b095627a285ec7d5167942ee255903896cf27a44da8959127a2d9c4e349299252255a02cc94f130e263c02c89849a1b1dc40ef8b971a1a3f2e3068984815f02bc03e4c7398e62572613c9571202267a07fc393077d00e607f803897bf0a2413e868685032f7c14085ce9797118c0308165179529be0418fca84c311ac13086530cad16261c782f10b123fdc35e8db90cd2249410681af03960f0470f80770cfa15342cc4589871e2b5414c8f2f1be6080c1dd85690b1e16340b185891cd229bc3298c271a9942c614c839107812ff65fe8c58a15b0fd42e94da59b4a0bc26f9c2991be542ae2d58799038e178a6b3cd670be1) (q (ReplayFast.packedGroup 6 0x85636682fb1c56087c472830d203a20c4594880f13aa0b6410a472987160e34007421f91a21b3417d821f1776366c5ec800e84431aec169421f8d9a234404b8e2b05f61b344688a09213240746c3821513aa403c68e83710d761de210aca11138627942058a09208e08843948215043e2c0c7e94221900a202c580826f1932088421848d18d9a0bec71588d1141226bc18f830506224074472896721332ca450889c31802423e4ea82d91fea2794701907916a1234636688d1134a0c7c188901d1faa3fd436189f491a31b3431e89a9063e0c4480e8fd50c7a23444d44eaf85b23fd44ef909913f123463618ff513f11b364688e1d063a3aac75788e511a2387418b8fd50642407417d8e2b0dfa2ac459485fb1c1e0e3c6838ad303de037c02986bb215601dc31e84f51416277c84789bc80a7018c1b880530d9942ae4688e1d0642407471583171d5e239437e89b905f62ca45008fd5071e2b4c06f8d0703de383c55885fb0d7601dc27a908f13b5428e2558d189fab3f544ae48d19d5e23944a5831d135e0e3c46846cd9652018c1b8829b1c3e1b340f281bb15ea33cc05648d192960c744d78e2b062e259c17d88d11d5e23944a58321203a0c5c4b38ad301be341c0f78e2b0136270c56e85fb05f62ca450890290d76353427a89e5211f102c68c8eb38956424a757ceaf0616252a757c30b1c3b251431e89409afb367c1de83bb036a0a6c0324bfd9fee1af25ecce2b0cc638746dc85591412285c320863f133240a4452892b11d6424c31d808517b215b42b884851d663abc30a89ff13ca013435d901d09563f2c4728d7d17fa0ac41528967076a2b5406f8e7d18b20f1466d87d517f6403c3c590790a492ff625581a10e820bec3af8bfc9f970aac18681a09c3b38ac4cc8a09142e198c849863b06fa0e3c1c983911e6223941558e1d17b3198c5ec86849c3b17ec30a901d061a068434e84ab10662794517857105c635ee06f8db296a7198c3088c43199e2f7c41247918b0e38d4263417789e6107427540ff835e03fa0a2c1771cd23fda08ac99500b343ec02c8505022a18547c490aa80b31e4408a8b531b7613e44a78e1d21ca04545a98dbb129e35ec4998791130e13e44c48b330f96212c3e88777133201644c18e91028a1acc0e8900480b32d4c27c8989022a36ec30a879100b2261a5a9c1150c2a1e444c385092146260c545894f0cc6262c25290e51233246456147918f22260c08a89990d8626544c688758c2a0e8a3c8c995022a1e4430990fd1266423c4a78c9115022ca454c89690bee13fc17d89891ca607bc4c68afb0f021d7c59e898a8f23423c4a78999073643f4499811510ea22ec4c789950c2a1a8c37e8a99130a3f2c5a982fb12d22d544c4803f1ca623d40f881f51326168431e8ef115ae1fdc3ff84ad095e28bc57986d3148a1e4464d8386a1fb140c87e508f822a423c88083312155440608a8b29132943fe19382f1150e063466d50f9864e081c1788a87031a04226bdc1151af6261c87c84ff1502265287ec99521f72a0408a50f9931a2664299898aa1eb072c0f54b7b96f62002847cdbb1329410625d88f10231016637e894f126602f425184d1096a25a45aa80e9129e0c044c2811500b200fc8208d2c9af7266429c898a822b43e44c58987022a264447d88bb130a423c4c190f51af6263472a8607132624cc4cc8995007e14e430b8a7f013626244a78b330f8e2a5453b90f79bea409a06ec4fd01b943d68478983214643d428290f7022943d608a90f509f243da87ad08f130625a44998985132200f44c4508f932204544ca8c9121f2262c4c389990a721294847893300f243d42d38992a1f3045438a90f91922265287cc115215613fc87bc095132942ae4c190a39af6263238ac99512d204544c886170d422a6438a89850a0626244a7892d12651c5608a8617132225a454c8989130a20c4499803d1516260a08ac991131e18044c590ab022a13fc27a898d131226146bd84ab0ab6260c78c81ef03f225a41958778822b04544b48ab115ba260c5a98d7b132a263456e894f215630044998ab113061a9417d8991131e18044c5887511f622ec4cc89851d2200fc38a81f703e6354481389890ad2421c3ef84eb09362baa6a8c6010b3e2c0446a85a31aa1409e20584ab0f5e1f5426e8aa301ce3ba26a8cb01151223f46a88d0114651c564998985007e263c4a789910c0242ac6fe8b9f0e960f6c53b9087204e1c526bdc6c31331045685586a505f6263c4c881f9022a26344cc89850d86260c5fc8aff1266253c5a9803f125a2e7c4c4882987b6421a08ac99505aa42ac35282fb131e26444cc811517f220c44a78b551d22428c4144115a15626144c881f905aa1a9417d898f0c0224cc01f811515fe253c5aa8b5321ee1fcc47a4115930a00fc4c881f905aa260c01e89890ad22b1c2758f1301be10045758d7b09961d2c38d80b104560e9408a50f7931224cc4968984a1eb253c879cb5519c142ae4c7898b130e266429c8985094a264458c90a38c7a264a84cc55b16a1423e19a8c4f132941b60db832907811e863ff8aad0ed512561f787a1092941861c7839309e6166c72881771ada41b2372c83507d61b92806c2a9016e0b0a6d3cda70d793e8e09f8f9385561b4c36786ff1bf642627c3cd0505f13dce01c8107015d) (ReplayFast.packedGroup 6 0xd2c1a8817b0d6218a4293421f8c7a245c44888d70c8a0aac41a88330f0e30b45178be503ea07c410f8bfb0ccf0d941a545b78722230414c8667153603342fd8b3511ca18ec6dc8e69212615647e984710b1e127464c83bf09560d4c6cf869d1faa2d5441a883b10661e645448787158210bc42985b71a16070c74782c1199a32d426b84db1406263c04f8f97880e03bc7c94cff932618f44c74c7d8c8e190c5014b35966a0e3c755863b11823e5c1ca8397001e33fc30a8c7d14b12cd67cb88c10c7640fc811861514b21a1434384891ffe400459a50239536408c64c901d207e156484984ab1f2e0334307869d106610bc26b8401194e3fdc7e9503f9f2e1af2811cf972046345435e5023a04610743cac3950f29408e7cb903f1bb6408a840c5670ad6003a81fcf97207e11c424c503f978e3e5c3658a9b118240fc06f80fd0206387487485f90bf6185406681ef05da0bbc80e803f0d3a20ec41e8ac115e608ac08d828f032a0f0281fcf97204713c46538e4b0ae213c27cbc6631181395e3608eaa9c171b0c24c4cff8d8240725fad023207d2d862bb86651fa64072332c66516062d8484946658d863aac3328bf91c391996849810f019a0a9434c88c10cca2a6c00f803f0c2a383c2fd86c31d560ad45fa8c9909ea421c55883db19ee239406f8cff10822a3470d4cff9406235c48b8a010c8607e447a8afb1a5a1dec05c80b3185a320a5b0c8c10cca18547078a9b019a0d841528b610356028c70e46658d863aac06682b50aee3e2470e86652126312c64c8a9919fd3786500863d141533fe0d58b02989712647ea8a9b17eb0a945fa863d1082282c840876c97eb12ac5018a011aba209c3ea4bc78d863aaa332c8c10932424c7ea863b0c2a198c34286870be217cc13e8401090607bc00786651932156c5e388e5166b1bf484f46658cc6378483b909e85770c9c59442b791820adc30a8664856f383c0518e1d05762c0c84990cd166a3f5405e82b71ff62f6639e87c70f490ade15d82b6966b0aec86690931606028c70e8a011c1e280c32289171122235c69d8c991536102c56882b711c92b4629c80e90dbe3f6c3ea82ad0da32a5443742bb89fe33cc47280a31c3a28046ca8fd5153624b44ed8569175a421c8458cdd0a9a2e9215bc0a306562c0c70e88c1056e2b447ea8e570229071e5008e0f219a424c0878b031406190c32289171122235c4608fd30d82269415d8d89038e2c9447282b71fa9071e187869d106a2a543cc84a90f4a12dc15582ad01761e8c36e843d038d0aee58190cd021e23043018b251faa0adc472830f166a289215bc3230b11071e396814081471a64051832d17e9028e50088e503f240740518a01021e245c44888d714060adc54481c705f60cd41968839066626947178fd51ff6015c160882703aa02c484990cd09562cb44ed9059099613240a5846719ba43bc2aa41c7a03a325c86681c713b642ac64b80a301fa010c57a8b790266058416c8218856f407415b901d17ea42aa15bc77b1402230419a832d1e2201620e3ca9b1402383c20581c7100a203c2f141c79c1e071c5818c97065a0ccc7cb41c7952a2a6c500840b0146383c3cc90930f4a02c4021880f1a32037c099875d065a3fea051ca011c1e280c3218645122e235c28284fd0a0612647058c9916062a6c5fb84a30816424c15b8bd90da21f543ec80a3152a1e2c52782bb0a46339431081c70bcd2fd64078c971606424c29c90cd1402383c0668a03215e07bc0f98bf50a0a13f45fb82b719322a6c3ea8cff0f1618842914bf5822a325c8668a011c1e2c0c50186430c8a245c44888d717ea1d744d28fd505ea0a947848a9b01be03f4413876d19321f546818c4aa15f325c8668a011c1e1a9428284fd17ee32645498a9aa157407464b90cd1402383c47281f90d4a141427e8bf719322a6c4078a929f2f3fec3cc4d3f952234fc7cb46658cca302c1d18e1d160623046dd8fd500b2395e0668c9906c20a9435584768ccb230431d8665083a3e5c72b9077872636e2332c63b1182395c33284f09caf159c2b58f968ccb230431d8665031e159c7cb4665918218ec72b86651a7d395e460863b1cae3e5e548800f05321a1a72bc8c1031a36e259acb03152a280c32289171122235c84990cd0a7221bc468c2ad20ed1b3620d841d215d12667cb89f48443087c50186491fc1087e322863d1fbd08566cf83ab093103363668215166a407418688e511a2087c17d8bbb1c560e3c56a82f104420dc435d8e571be60334334909997fa3f4e81886bf1f2f18f44fc4e5795aa047c7264221877a0eec08f829b044132664ef863d13b52cd610f821511a21b3417d8e2b165230ec54d8e0f166a23944188b03212614e47fa8b2917b20aac02c4bd98bde3dc43a083eb0ebe0ada59acb2915622cd456a812316220e3c6834b359f2e3b4a10fc21505f638ac7ea8319203a2ca410a86cd11a23f5418c901d05f6325c5818a9b1876203c84985ef0a72142c10f4b03939e18f44e54a9b937a18f44dc421f9c1e087c3e387cd085e291c59a82b797ee3c5210fc7a5096e31ec54d8549017e0fac1ee8a0311ae245c4ed8bf70c8a1bcc36985af140207cc549421591a21b3417d9029141208544b38e6b063240744e18c970c1a27548238a750ffe291c5568c3b13aa395c25d82b70e69)))) (q (q (ReplayFast.packedGroup 6 0x23dc2bb887512f225cc4b6871512e2431c36c879916022b2c2de88d507be22dc47b8059177a0acc359853f00391b6601f86d88e2b13fc3508875158e15a47898d9d08423d545df818308e219e42cd46d9900a43da368c96b12ee25b42ff897910ea1ac636189748d5730044bb897b0b42043c2bd896d192e0cd4199896b10920ddc08a457b8af62a6a332c4ab0aca039c26d4133819203d409945b78ad624822bdc071203a126601b8e5687ff178c13b85de81470c9468e40718146326401b8eab0b6e01c41ff88e5006e3aac0518c9900a6383c46080591e521b0c20090ef093111ce011822887ff028c64c80710cca11cc1ff8c2f19ea288a1ffc0370cca028c64c847300e223042bd84990d620ffc2b486aa8d63018424e84671a111aae6ce83d521b119960518c99006e3aac2dbc4f91c1511ce0518c9908e630bc19680fd1446010c09a8489030e3f3a239cadd1faa424c0518c99006e3aac0388e1d210e0c4c581846d817a243408a422189ea0cb419390868147424c05188e500a6102c01b8eab00e2383c255857b093234f401e88051c3a1e641518ff51fa9028e01b8eab1c16028c7ea832700a6102c26880371d5601c47078c7d1fea2b7470e80cd101e13fc01f8b030bde01dc84981d1147a11b42b18565044207dc36c446d8a7201c470780531f821e9c5a88eb51526280c48b87d503e6191436840a380a601c470780cd101e11b401981f703e6028c70e803f08e6245c2bd90930956409c3cc82a5022915ee01b8bc688e700fc01b8eab06d2014c20580711c1e1e9c460863b0c7a077c48f8d510e9a1ebc402822d08662c7c38940a380e213440518c0100e2203c7078b030bde2e9c29c909288db01c440782b500a6102c70785e3100a2c0423684731c3a30040518b0307d6386a239c071101e0334029840b1c1e178c40686e919aa0ad4666880b04de2bcc01b8eab007e345c0b9822b08e60a4436182de88db01c440780531c1e3acc549444995fe421a1fec4f515fd071e2b88e4a80a701c46f0403780e2383c4608037203a3f4c84980531faa03346c483fd05360a647fb81c71c3a0ee45818a6b054a33fa1dccd5919bd071e54d8037203a3f4c46083fd05323fdc14d828f00e2362406680531faa1aac01f869d106a20ec3c58ac111c208ac0ef81ef1402071c0fc8d5911ca0e3c5fe867d05e20ee42cc43fd806e40747e9863b118201c41fe814d001e3fdc6c480cd00a63f548498e0f19fe0a945358b03079e326421bc4f309d62a3c00b43fd8cd6186c343421589e6005c275414d89363b7a029c037203a3f4c460863b00a623941c7832315aa35f42c482f100c6127483686bb028a048c1da4053806e40747e9814d00a601c45008a031b1203348498e0f042a32641e7c4ab0dc508560fc82150f323c0c402837d16c6196423842158ad20854866414d806e40740388d89019a424c7e98e0f0c7a282c0fc8053029a1e6425284ab160632642b48215958e13cc06f84eb05ca1004577877e829b01c46c480cd1449014e1558cfe806f00dc0a6805309fe33cc4728071056e18f450581f9019a38746ca8a9b1faa00fc49681df193220a45cf4053829a00dc03888c10c76424c066821506562ac453784f51932014c625811480a72ac427a8ad9071e1bf419580531a0e417445c820d00ca1af400c8b110cd219e422484c1098611b210ac14d1c3a126401b909300e2383c47282151faa2bfc27a8c990956156c5a48714842b00dc03886650e2905365fc80378d5601c47078b032126129401b80a3153618f41f58a0b0bfe3abc70c4037960601c484984a51c1e38742db85fb153605347ea8037056e34ec31e83eb1932282c5ba87af1ab500de70e814d1faa23042db8a9b16061aac0388499042a00dc3e84215829a3f545818a9b2126129435587a709722ea40588a0311ae245c7698645037e21ba01bc7830e4a2bfc284803f019a17ec3e387cd0eca216c01b85590af215ec2198b39023500de2a88331019a17ec84984a51c1e18ec291843700b20f3c1be838f07220e4c35b88e5006e0aac10a8a41000a28021e7caff0a120cc41e781bb21620f0401b867b0ae21af21e7c3310ae61af433c867b07760f046cf818308da0ff4278414d953600fc58180cd2126129435587a718fa02f41e7800b03561e9475684991406245c3e387d10af6067432287650e4a339c59b81190e4e05322dbc5b709322a2c7ea8b61022916de58180712126129470787a7056e18f432488df123e282c1e78fd5013634ec4728c991536102c56843cf856e2c0c84984a500162a6a10fc503150105ee19b8b2880e32304038901d02f6126402c88c100e2407430a86651faa2a2c5e3417b918201c480e861521262cd443a8dbb14fe2c0c7ea8b551932016429c8361168a2ca470e82fb08ed01c672b807111821afc24c80eb8ade41da038c63b118201c469f8fd280e301c446085b70cc64262038c37d0bf603342db869d106628bc41a8787166a239467f82ab043e01c45f281f5140619241be8c7d0726424c007846f1fc20d9485240719406192444c8cff06fa239463e90930d3a04f403882ab106a20cc3c3878b145e0d2c1a88be505c61ac41b281c501d605ec2938525079e1eea10fc8e519fe0aac1be8c7d0726424c007846f0d3a20d4419821f0f0e1e2c517813d05c6) (ReplayFast.packedGroup 6 0x271c7108955054a1e721c0c02d07020e541cb800f1fee0e3c08a84f909fe17bc2828577168a126c3348dbf0bf6185c34f8e0f11f2299451189cd139e26c448388c7138e272c36c885312422c047ae4a2394ca288c5ba4a6594ca250a5bac57b1c1e26d44dd89b9133626f429c890112420d6c03b86b303a22e32511c57b1c1e288c1f585bd0ffe2ab41378def1ab61ee2511ca0113d2245c46b88911406288c36c48f993aa270c4a58a0921ba001447c8e31216a16625a2c1150bde274450d8b45152a2bb450689bf13de251c47189231446284a5a2cfd10f5e3c6c577cfd1141a27bc4a388e3137e1b645094a65927a24dc49c89411296251429c85ff14d10e06016837d09f213fc2f7850515de0e043bd87af0faa201453281150556226c458830b168a01e46904a65966225bc4b68973126223dc4388979081615942b184dd01c6181c01f843107ba24242f185a712f50e0627c811509fe17bc282838112de25b4498897912f625cc45b887111ee288c4c043818f0e13e408a802d06fa13fc2f78505055629944dd89cd12861e6450590b70b5e03a44f5891b112a236c1558577007e0c2c522878115e61d7c08d81190702042c0a980b51f261b3c39c8a1106b60692532c115005a0df427c84ff0bde141415587990b4e29944a287dd01d21e0c18582e295df13e408a84ff0bde141457789b9140225dc4a0840b05561b7c5b6d0c30fa92bbe27c8115005a0df427f85ef0a0a2dd42cf8aef152a2e9c5de896f12e626041f58b6c977b13e427f8505005a0df408a8b7515de17bc15590c2974f3c844b64aef8bde1dec3ea8a6515de24dc4b682ab06162912577c40b0bfe137444b8ba712de2bbc4c04ba788162e7e1558fba96eb04542f789bb139a25e43dc83eb0556383c7b84b6192be27ac4e681ab12852d167b7892f061625325a1c53914d225740d589409673304c2fb4b1f936a254c4d881ab126d2c0e5c58bfc923f27b44e78945123e258257bc3630d652bbe29c8a68953706bc1de83c106e20a7a532c9bd128a2e1c4bd486f8a7221ba038cf831acd00b608a807109f213fc2f78505005a29945068a1b10cb251c4e88115153e358c3098a9b05f61a4c45e809b06623e0c4be8e811ace21945224a9f93de14e44df8a13140a29f45344a9b928e274408a8d630c260bec45e809b1f0625f46b382ab01d210047ed4a6987d618f46f78a9f1189299650985a700e226fc491889d11c614144a389ef09fe274427c85ef14ca288c50d4a65937e175c3ea88051656156435e86591fa21c4a511c539152a2b2c41382b110de027e1b186450d6500b608a80710a0a13fc04f802d142e282c4f689bd139e251429c87a70c2e1a8c17d81ab12c201e404d89a9007a25ea3d3ca030af62da2016c09f022a141427f802d13d6288c4af8a65055625e404d83270f4d299604f84f909fe1414038811513d6288c4af87b9139a26ec50885ef14d2269c1ad8a9b0c2e026c5328ea70ef62b2c3c3879920ae1aca54dca0100a60fac5e686b294d313fc4e689eb1376284454580790bf6383c500805314d1288e4a189cd1422247e18b81aa813f198c5fe86bd0c2a162c55c402d822a01c427c84ff0bde14142bb85a7005a0b5448f82fb064e0cac6e78921054a3c241aa876d0f5a0b04568809f0c0e288c4e1409f8bae3c6c04f8a9b13852b4649e80bd138d2a6e04f8a239362416c49b409f8b4e1cd45278df50e821d7c55786ed0f32102c59586d91fb6159404f9044924322cc43688f312b2259c4aa892f12a614e474886070db22a5456588270d660ac4322886e923f175c038857709f213fc282802d022a17bc35185fb0c2e214c4708d0715a6425c03b48e1a1c625644aa895312ba23062bd853916d1214e2d38fc10bae0ad41528f0921c61e643fb87ad1de23c6c4f4894110531b644dc47a780ee341c5698617212d00b62d385d7022a17bc01687a703f20aac3a087350ebe293c59885590d7a196435185fb1c491e9e4c0896d126223dc45b897312de181c29c86d9152a37bc1f586a30c2e25da016c5a70bae04542f782fb0f4e0cc45aa873d0e821cd434b87c70ebe293c3c18b311686156435e865909aa26044a68c53005a25ca26ac1f909aa179a3d3c5a70bae2f4c3d3896b055640523d3c5a706b61eec4b6893111ee21c445b897312de181c01f86d90a7228f454a8acb104e37bc35982b30562362a038c4f909fe17bc28285771366275c4e2893b13be01c44ee85a70f4e14e436889e10c2e1a8c17d81150356255c03c809b133e25c43ddc1f921a11e9e27c89e480e313e44f2811509f213fc4e289d7136615dc29c87a700e22bdc1f58def0f96212c35989e106c236ec4ab47a7822a141427c893b09fe27144eb8d6305f606ac4ab8dbb13c11b460388dc08d5701643558cf30dfa2ac427a86b18c2a0cac537838f15b20bc445c820d0d7a042433d8d4680b31aac2bd897712f61ac4368887512f2365402c8cd88da31b4430a8b2915160bec4b6894d0c1a3bc4393c8010eee210408a46d192f218044bc897512da1b443ea89731aba25c427a83fd0d4a016602c8b55129a0bec7db46d192ea25e44b685a1116e21c447b8b010f1635242de8b6b0e0a23540eb83df129a0ff44b890a100b225cc8638bfb0a661492358c97712f61aac2bd896b0da21ac42d08931116e)) (q (ReplayFast.packedGroup 6 0x14c00586a505f61a8456e8ff515fe04540168121024a36ec11e85590346268449a899f217626a215bc9e5095627ca0d1c00b00a62b7457f8ff5005a1a8435282fb024204946dd823d0ab204544f08e0d1f6a3482092c115055627ac4ee89a7128612ac5ab90c30ef5048608a82ab0bf6175c2cf90151e560d6c1bf859f0bae0aac0fc889b0f761dec3bf90c716021e1c56089d71366242c465893b11aa0d2c25884b3007e04ec239407189563192029c05b022a00b4090895f137601c44d38a1100a6383c1bb407180b604840d1897912be002c35085fb005a142c30c8071142211c42bd8e0f13ba431c56b412180161a9417d86a10bf6068c092805b022a00b42cf81210a1618640388471056e0bf44b6897312e226044bd88e50d562f8c75842fd85fa279401b8cc885fb167c86387350e7a293c3b68e8d1082270a15bc94d21a6254a090c02d0b3e002c0d18115024225344a989511e52100420590ef12ad08f635e8e3d18e10486016800b0d4a0bec35081a3024a016c08a8619066e048411e856909d6100415b899b13523eec4b542b7a1861dec7c8857b1201048608a82fd00161a9417d84a509560adc2b48471158a13ac789837d02422bac2658f2712de267421589b085fb26d44b989a108562eda15bc9b31d16267c2158970847b167c7958c7f0229068e092805b005a002c2bb86a10d4a2ac472a81a3072a1af42ac8569022a2ac41c085fb1c1e0b5411e82b705f90e064ee89df13ca18f461342b789560ada17ec9b51342424c1bb42b79562383c08a82b71422269c4dd857b06ed0ade5588741218242fa11ec95f12c222cc47989591092255c4a984ab0f321b620d1cff717fa0e5c00790a709361862092cb550d2a016c016800b0aee0b5408a82a512be258445988f312b2259c35086a51562395431e8e910bf621244b190bf024a0e542388c2711c21b645808acb1192374c359412592c2259c31e8ff717fa0e5c1758ca109da126c61385950b3623842a781b880b7002c5408a130016016c5588a81005a38ac4d585a1022a258c1bb89be80b7002c02d8a8112f9016e16a805b0346002c54089e100162a043528ac50ad23ff409287bc8347002c0d1405b8016016c0d1ca8112c5016e016800b0d422a042fd8e2b1b9a27ba016c00b13d2245c46b8891005a257402d823d1406068c17e86bd022a15642b48a09054a0d844ed82b70d4a142c55884ab05f625044bb80e90bea0e0454089b9007e2d2417b85ad0b5e213c3ba86d30d66306459d853d0de50e0650090c31f150bf602d800b156225dc0168ffb0d4217ec32c81a313d2257435a811514120adc1b082fd150219bc2318367835e003a17eca031402383c5b188051596204441386b30a2a18c20d1c1a3047b016c03883911fee0e4c0078115071e0df4016895d0016282471583610d4a142c728885d090614b427586b3196e211a038c3910726003c7fb800b0936390a02dc00b00b601c41ca83971fee003c72a8a050936429a038c0710347021c5fe8669140901c6016895d00b604541528a0305aa27a446b8917001615dc0388bfd0d7a15a44ed86a10d4a12ac2fd8839034608245008e0f0f3220a20d1c0710d7a15a44ed89a5005a257402d8115054a27a450482d500161a9441c905b139639543508bfd01060be466d81091cfa1324265854d1cc22812038c659005a257402d8115054a27a400586a10bf628143358663001e280470789b90b6e1e744ed405b9cce04540168a05141238bc4ae89a512ee0bf47fd89e91122235c48b800b0aee34c4540810f14023c443bd877d15962a243c385a90f2e015c1b38eed1c7e07045fd813b027a04fc29e86cf0da61acc39c875b0c86068c11e8291074d00b6502802d06fa002c35282fb15ba25dc7fa894115fe26945408a01137207e401e89db0e2a045486682ab1e06280a016c00b0d4217ec56e897715fe00b435e8659022a28145408a011c1e3ef4788402d80162b747fa8aff0ab215a400d400b8702002c6dd802d09f213fc4e88a9f143500b61c0800b1b7600b427f84f91ac6184c193833100e238f452d90ed0a2638d40c286550b31002e1c08115005a141427f84f900160e3c1ca8397001e19b486f8dcf00b6358c1748ac280b717bc871805b166a2c7c3688929139627a40d5895c92531684306837712aa2d0c4ac46d1927a24e44a0860d1685002e3688381022a00b41be84f909fe17bc2828a230cc6185459485f305f607bc005893112822a147d7400b8da213e427f85ef125225bc4b6894d001625da494c02d0da22d5408a837d09f213fc2f785050d3224a45b34a238da213e427f85051c4524a6185892901d2016c5228c650ef61e0463985a10b5a2a54544801f1396245c46b8b33167636d4665853719051b461c0802d09f213fc2828d63066e184c1c88b388a272c3c250438189f20e042898505127613fc4e289d7136600b41be85ef13ca25c408a89dd11962214485803f0c0e0c2c0fc88931f5e1dec3bf85ab152a2b044378229048e08aa289c4f907022774282893b09fe27144eb89b3022a00b41be85ef0aee0e3c4cf89df0a26026c4f2853918121b42289c8cb110a242c4ab8f01017a0d5458e876d0eea1ea43b28aad1c7e0d2425c84bb0a26146411982391b8d248649b899b12a623e61528355062611da429c9cd1362) (q (ReplayFast.packedGroup 6 0x241c2798a8906c20a9422b84750162348c2658d5905362b1c2b4814d1e5e13ac591907715d511d618c82c088af13cc32786531ab206d42b4859684e31154483806b00d2019c0248045008e2a245658361054a1e6413886b30d821afc29688ff1226248c18c8a7b058207440588d2308ae194c7f081b50b4e246c30886630be217441ea841f1b5a400c2cc44578b9e310c2fd869d00e63c6a138c63b054a1e642d988a900d601a4033804910c20114023878715120d84491831914f607440e18c43120a16a4413864b10321d5c1388a3488ab2b2c1b082a508ae1acc48784a50b6a245c22a8917094a1e6449188a900d601a4033804910c201140238a950c2224142d488270b5631ec32586d310351156565845706c21acc31d85cd07b6115222bc539121d115654a84b7094a243a1e5c3cb094d104e22b84550d650fbe11c870887a3018c02f8556879b0f342918caf089a0f4423a83ef0f3e104a3cbc4c5097e0bda2d2c5a50eeb0ac439e472d8dba1bcc39686d3079205023adcd991d460bca39cc947135625f45ab89e08e2b27b429c89ce8def2d1c05646d18ca6327a339c0d505ed009e7eb80268ce3067c18e811a889313d45408448801b13d46ce84ef031e003232accbb0d65194631d86b28c7b1b4c11e462d81ce038c515461f939206ac49f42b9857232ba2facfc90d45144e1a18a1b0a261bf41c045138686284c28985f51436258c690897d060227bc6908115153206ac4e845f5943627bc00589fb0a6634844f08ea50ab612ac08a8fe30dfa25f459e8b490faa187c7b445138686286c54583808a171294413448786fa34844f789fb13c225f47d68b3c82ff039c0bf43439426286c24386131da226fc25084870c2638ac69086130bf60d0a245c0df15a90d0e01f8659022a002c2eb8a0513de27ec58b89d10686122c11b82790a16258c7788eed0f521fda285c00b13f6043c08a8aff066213d44f0855b09562d244be838f15aa43e483486bc868714cc249855d087611f421987af15961e2c40883430d65122e00589fb162e27442998923113a238c08a8661103e01d424587f7108a352446a86b303ba0d9437b448b822a04f400589fb0abe14cc3d487650a4a149c255862d13c239dc2454505934214cc4d744ff8666140c6c18d2a890f121c00580a10cb21284558832b071e1af4179818f09ca15d404388b8890f25f424384a180163a92243c5fb022a0aac1cd8a0d13de284c2d3865b0cba26fc69088e3143600fc0fc830b2022278424386430c8a188c25084f513a212947d7873d070a1d2c76b822a8943045400589fb13de2834509865b0142248c44e88e315fe258c45e89d1210e43c43c48eed1cee37ec09d86f0891713d457f8962890f26fc08a82ab142628342d38d212022278418581f9007e0e6c00589fb143627bc299865b0cba028449188e3090e12944e884f515fe258c7f190870d6643c4425448785563ebc39f873d070a212c3a586fb0d6608ac3b38363052911ce1b087d288831edc2204463871e369a1fdc38f065206dc83683bd04b636921c0c2a11add0bf6190803f157d0bde16781e911060b3215bc55b13410a860058e32847b158c2b286fe84032ee484f41cd8d82259a090c9ef181e3482029cd0d172500366b58f5507f6132a005c00d00a6002c04a80a080b70a8c83a40538016003404a805b0346014c5588aff068e04820d1c56909d63fcc231405b80a6002c0068ab115fe1a941a38095076206bc02d86bd024213ac276848b05f904864f08d21137e28344be892d12c5016e005800d00a62ac457f8347012a15642b48cfc80a700340058347012a014c2b4805b047a19c4243405b8ad2003400580950b6e2eb486d8483214d014e005800d068e0254506800d001602544d5800d001602544f0800d001602544df81150816014c02d800d00160d1c04a85771e5204844b18add12f9048615289ef0956209c4918aee80b7003400580951425014e005800d068e0254016cf8514190036005802d00a619640d1800d15fe3fd456e86a10d4a17ec02d8dbb0cde19b408a82a11fee38ac32881cd04022dcc09042018bde21944f04121979604940318121094221aa0e6c05300b600347fa800b15fe19b46dd81150d4a0bec56e81a313860adc4d789e51302252c01f80e916ae0bdc3c04121824225f2092c0651ab2165423084c682430bec15581210d660d6c4d0899f126a12ac074899b007e0bdc3a0412185f6212c42687fb0efa20542df85bd03a20f6c26582c704ca08bc31989a920923ce202dc00d00161a9417d86a10bf62b747fa8aff0346014c32c802d0c3219ac33c8ff71c1e165429681151e5615ec02d80590242049202dcfed06b61acc42587fb0efa16f476183eb1f3100360d180530cb200b400586b50d4204542fd805b1c1e11cc33586690ce619e433d800f0b2a166c0d681af0a5a34c41ba83811f7e08340e681cb04ca35640068f5b10a615ec100892088e7016c0058fe8874f26bc4c08a110b3e3ef45db41a38016014c53f81a30ad20e9c337866d158a3b2c00743a78016014c53f8fe9034715a433586690cf221ea029c00b00a62bfc7fa8add034615a435e8bad047a3c4c2768dbb1eb10bf67aa84208347014c00586a10bf62b7401681a313020bf44b7837780b225f217ec96d12e614e4534897a8347) (ReplayFast.packedGroup 6 0xa5c35e837d1dda050c117813904221aa426442118a5a35643598f351cbe15ec0c685d307ea08440e780ae852f17bc7fb86a90992161c14b8d588d531a442809015218e195636089e288ab192c7fb8e690b0e162c2c784c908aa42c2325c6bd1aaa053424d829b076635642cc45b592f2225446d830314f60b040e885cf0bf626ec34e8833085e16d42ac86bd06fa050c4f585650ac63e8a2dac4d719263e5c26d4117800e045c25fca150d8226a208bc0071512045c50a8f1d14050f5e0758d3e822f001c5448361022e07445cb83191429045e05c811707260e440078ff7029a126c334829b076616642cd8d590ba60d0e58483d707aa123a08bc0b9022e3cbc35e86690fc207862e985cf035e42cc33d867901fe16642cd84bf2169045e62180b90ad23fdc3358e690532161c2c5858f07821a1c17d85fb0ba602e400383db142a27b44ef8a0b137a12ac699869c8173045c4fc85b515120d841528007022e27f418c82c1016229ec0ea8c191ae207844fa8343111a234c14f82710f161e1c5658c2d0c961acc32181c317f61e641a58e77094a12ac259837d0c5227248288c830a4e02e42ac8c43127e1af427b87cf0cd237aa325c88d11a609c43c382a50a7a14fc3798c430382209c4fb45b5822e2a2400389fd063229ec0ea8c1903c227d444688d3053e35c4138878b0f0e2b2c1b082a50c76194c35988cd029614f461686f317f607041a58e77104e1e641be8f490c5e36e42ac852a86870d8418ac1d106322e5a08bc0070d7e285408b834305f62b2c1b08007053e14cc35986bf1cb235c415a86430c8a0c547a085b507820eec0b1825f06f516d617d82b5053607ac17f81cb1df50c560f08007140e0a7c6b882a508de19a42a3837d0d7a15c424489e31fce0c522a3c0071142239c13887871dda050c11b813b146d045e1a18acb06c2001c14f85330d6618ec0f086bf140e22844738e591ae209c43c382a5142a190c08b846f0a8e0df47768143046e04ec09e8ed48a8f19a435e8571188615164f183158242283a08bc5d31886283c18a8e6905fe0c5c08b897f177625221a1c0070d7e28545658361000e0a7c29986b3151229ec12686bf1142239c138878b0f0e190c1a184b1096607545fd86cf1cee18a429382370abe1574514444f86520e3c79786bd0cd239c21a1ca8914f607441b082a51596001c14f85330d6618ec0f086bf140e35c46218827141d070e3c38c2d0c4e070a0e0c517165a070473b41e1800e078414fc9f10d7e279a0f0c5b315960d840f08533005907860038a8915962c041b089fd053e1acc1a181e1172e1a6c2a988cc86872b2c1b0829f0d6614f429f888d11a609c440882a50de623342d087990a2a2cb4180c2390c6d0a7e2d9857a83872fec1a7416586c200b2003c00715960d84016800b1bba001c00588a702162a240b286ab17f20b547b7884082cb002c15283611512042c29681c30fb6233414f80b105820bec5948164853f0a941b08a89021614b40e1829f099a0c0430a8a591c6a120c0438dbe8603002c15283611512042c29681c30fb6001c70787990956279c150c6c313410a7e00582a506c22a24085852d03861f6c466866302c9070e27a8ba508aa1a920b2c00715120a9415a87451d52048625588268217001c5658361001641e4016c57b0d65001e5448acb06c2001c01686b30c760d0c4f7402d800e22240908973119e0d840b2800b13ce09c454482a520f2151c2a284f50a061f6c49e83011a02321485b89ec800f05940058121005a41e429984f50a06234c446897513b224fc4db8007125a27da003c4ab054a1e64544830114f6070c0e883611a0203a40b284f50b6609c43c385d70c2617441fa8c0703de2bec3c0875f021619946818f93000d00b65448acb06c21acc31d802d1ac6184c14f402d95120d8456586b30c760d0c01682a08687185c14f86a285432b2c1b086b30c7605940908a89054a0a847b78a7b03a2173c30b8799094a12ac4e884f513c10a8628184fd0bde1e6214fc2fb184629ea090c00b02ca09c43c58a8915962a541b082a5056a0a7c648832b13f6348444e88e313de358c0908533141a0c5c4e886b31676340427a89e109561aa42918fa5089d0a7e005827115122b2c1b082a51c66185c35187ab05f62acc14f88d31346279c4fc893f1b022cec140863b0d6614f4675429f95120a94559816504e22b2c1b082b50d8622fc28289a91b9e24d4359864309ea2cec680899f216e32120b2c16500162ac435086171c65059635081650c2e0a820b2c2b50d4a1a8417d83350c2e418c5448361054a1a9417d82c101622b2c32a863b00160d1c3508617141a2a241b082a50d4a0bec16080b114f607442fd85d307ee13242aa816502d6017c14f8cf7068625f406f81f9141a2bec3bf8a4f1c4a284a243ca4103f23e5214fc00b090e0efc14f8d43010e020c83244a7934232444b944759c7224e222ac2fb0f8509c6138892708aa23fc22bc00b0d86244a22ac455120e09c44938a8915960d84152892308ae29ec0ef8917192223dc0e8806b00d2019c0248045008e243c0058913120614cc35981df0c76245c30b8c4315323f8448290751215115e5fc831711dd09c65448049008a01a4035804700ce09c478e8fde84e3243c35f8913124609c436088fe84e309c4255890b08aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18ec35981670f72001c55086c110fe02e408b85ef0ad214b43c38a8908e20df40a88d550286126c28b859912e6271c0db87d32195059e05c81170bde15a45658361014a18ec359800715421b0443f8f2f0cc611546dc87e502a2117a08bcacb06c2029431d86b30a5a02e4152811704221b043cc81670ad211c4090815110fe097479783930f721f9422fcae71712078622f844682cf0a9405282110f321b0405c8acb06c218ec35981170a5a0ad40b3887f04ba1ee422a87150b42078466786111fce194c1b7856d1fee402414c8209184234e4578436f8d7a3c3c24d8a5a84bb169c38a41e1939614e44f44167854a029410887990d82001c05c8acb06c218ec35981170a5a2a240f0836f02ce3cbc35e8393071e0e620b3c2b51fee0e4411782990d1a11941df825d1c0201940b384cd0b8e430a28ac59f13b511960da86531c1d08be7fb839108ca1a0c2c5858f045d0dbe4d385a7097d08be12e806502ce13220f0c2a5014a084436080b915960d8431d86b3022e14b4544845506de15b47fb8515045e151455c858b03c115167fb8299056a184468d854517ce0b0405884cd099211a42c6825d00c915164438ca720da3e1a117c0b9054a029410886c1000e2b2c1b0863b0d66045c06c84bf045e2c0a28ad0ed0722184478e89a486df02e415280a515960d8431d86b3022e084436084550a5a2a2435e815101b23cbc1cc41518f0e0df40a18151000e0e3c3848879097e14f41b74399801e126c2ca8501073239ec78782c10ca602c42668cbd08d2432222ac08301d62ff41cb80d884230a9400380b915960d8431d86b3022e14b4138878711ce22844f88aa10a7a14fc09084550422020c5fe837d1dda050c50a8239046604fc6168a3288ab151450a4211800e27c405c87870422021c2378bfd06fa285477682330a8d084605c800f04222ae452d85f10d7a10de2c587908423001c58085fb0c22281c7788a1483c3048433f87911ff104862b4847109e62b1c84684eb098e063424d867f14b62baa08bc52d0cc619a433586751fee003c2cc81a90ca6430a052c0b9000e0a9415a81170242198c0528a0f0a8a209c4f886690cd6003c7fb8663094a10dc4e940a58d820484334866b001e198c08b80b9054a078405282110eae036418ac4f30b6d084605c866b1fee19a40078211060713ec5474211817219ac7fb86690cc619644088a8915960d8415a821521960c6c8548a7b15a202f40e881390af6297c28a86b283c30484331811701722a241b082a5104e430c5ea8315027319ac7fb866903c2003a052c6c10242198c08b80070f7a084405c86690cd6003c0d78ff702da09c45448acb06c20a9409c90c5060633e40524139817219ac7fb8659089e04e41528c2d096612ac22a41398d52275a052c5ef0cb20c0c16080b1014a04e4280867909561aa64da893d0c061d1a33cc8cb110a17bc3488501127626cc3018df71076293c2ef81811f3641ea22ac885017219a4335800f0d2205b47fb865904e2113c49d89b30c0637dc41d8a4f0bbe178420489088273166c26486790a5a173c0164121822e02e40038a8906c20a9409c86a902421af45fe84710f3e15143db88270bde11543dec7090956267a3dbc361054a0ad45ea8e690532161c2c5906d06320b046478b608a8b15144f8479f87361b042a28708824302e400382710f0e2a54152837d071e0e541cb86b91dda050c0078237047208cc237849b0e1204f409f81211f3a429c27987570d82239c45089c10a8e274c60b85488eaf269c6378826824330b43a286c117aa04844cf474591ce2284515470993e21b044d046a98272045c05c8309045e1a142f98b0309362e72117c0b915122b2c5808361056a17ec308857b045e1acc44f852d0a7214f429f836f0d7a2ff42b68d99194e082471a82fb05f229ec6828dd51d9d0dbe138878706fa0e3c1ca83971dda050c0078237046604f423786f10a8e28a41a1c6c1117d0c262b4847105df0e541cb8f7d1b660bbc6e8413981722b2c1b081390ad211c41a1836f0c2215ec11786b30a5a14e435483090d160a2c2cc83b307310c2605c84710d5215a40038a8906c20a9415a849b093a1f948178f2f061229ec16080b1099a3b3a354c0b9000e2a2415a80eb031a0c245638ecf14f50dbe05c856908e2001c54482a5056a1a1434387c921d2400400780eb031a0c2456384ed1c0e13ec2e6836f1b9d0d0e08b8787017204e4238837d1dda08cc11c81430ad2001c1388361054a16d4360834301b21a14797839309363f722dac8110f0e239c45089f112fe283c616813d027e2fec7c98643019d0d0e05c813908e215a40038a89056a1b0406c8f2f07263f740a6849b0766166c30d8be70b3213cc1a18a488273045c00382710f0e2a241b082a50272209c3cc85ad0b5e1aa48618a0f0b6a2772354c117000e0a9409c87990b5a168405c827115122b2c1b082b50d5218442bd8a0713d2235c4488e5d0d6614f429f82c1190a14b429c80b10166272c264850112810a5e36089a4827302e409c82970d531a1434385f30be2126c800841f0032082a14bc0071512184411784ab13c63c744ed422f800e2a244f88f1d13d104e62f780b915120d84152813908aa08464ee84ab13d504e62f780b9000e1e1c5448acb06c20a9415a8375061229ec16081d10162) (ReplayFast.packedGroup 6 0x37f418b88bf047622ba1c3c09711663bd415e88d7100a2c0440682271196175c1c388b7064e01dc56f81d1118e29d44614387844e232c04b82d9115e1e0c01980310616119215ec80d0f061ba411388cb012e175c019802f00620af445983870452074403b88b708cb0b94155811480ef0b641938adf00ed0e1e11388cb012e0b6445782fb063a0c2c35186a5117e22dc30b8c2a857b20343c1880b15e60af44638387116e0bfc3df4387812e089c465802f0062319c77288ae857b025c11388cb057a2a6204bc8e7044e232c23288af02ce0e6c46f85a7012e133c1c388b68a8f00cc018854585ca0aac45d438780de00cc017806d0062181477a880d0dd21e0c1158229048e0a543b3878f05cf0b9c17282ab070d133e194838f1835025e11388cb061a0c6445b809711651196473846502cf059c475446591c60c844678227119600cc01888df0b4e11942b488bb099e0df41c78d55116e126c1738faf11d61dec2528151118e418445944cf844e232c45d88df0b4e00cc018803508e2196447585e7100a20340a88783116606f445588b688cb0dbc46944618ae23b7222ac321061a115222fc7850bc5115e0588119115d115645787e9116d089e11384158c0e230a1ccc8b3151622fa1a1c55b06850dbe35f88ea844f233c25582268687002c46942bd8c2e238a138c4d10251097646b859f0bf600cc01788c31bfa335418b81df14ea322a113c033006200d468c82238b4e237a052c69d14aa1bb2049ca1b0123258c7b788bc811f2fb44ad408d8ba20f54531406b8936003a034c54d19d1019e06f8f0c80930544023c8351f3d0116495806700d2011c03580450092024c482808f124e181404688f306321a7404688f3124620d405288fa811b023c49386bf12261b0447f892300ce01a4023806b008a012404989050c0a024404681bd11ee0c340fc8415045506f61918589089e3fdc0db8df2811f023c49540f38a0630c45bc81870379023e491845711fe019c034804700d601140248093120a023c07988f31206181c1118ced1e360f6c61d844911de241c05e890f156e23c43d2422381e623cc13887ae81e7115c47f807900ce01a4023806b008a012404989051fbe167c300822311ee07e422b88ff120603cc69d83fd1226241c487857b162d088e22b88ff071e019c034804700d601140248093120a32447ef859f0dfa240c2fd83311a0e2b4c0f780f30fd20ff437b40f392163bf420582230f59024e49580470092019c034806b008a024c7ef825d124e182c07981d11fc202440468d4910021ba4631822705f60c3418f81ef11ee1de447f425d808e0124033806900d601140498fdf01e6074412e8343008e01ac0248069008a019c7f08c6306de1d3212ec25d05790dbe5808d491255024e491836f124e00ec049892a86df248c1b789030c1e03cc0e8841518c50dbe30880f306320c3418f832111e623dc47f88ef03d22eec6d18a91161e193434241eb9ea607aa079c04700d60124034804500ce3f841b788f30732249c49580f308aa245a079c31903be182c12780f318c511561cc892708aa183c48144558732249c1b788f3063224ac49186110122023433185f311f607bc0a8874d04550e66495836f012723cc22b88ff1246024c17d8b288127248c30a808d011e024c1cc8913121e198c29986fd11f623dc5948151066a1c743ea87ed0b0623bc59e85590236242c83b8f2f1af50e6630a808d011e302c43a88ef120e02f408e871d04e309c447d436f86de249c49186151b762a2c49589130d8623fa1b7c04700d60124034804500ce3f841cc80b112560dbc7ef857b0c161684487845508be23ba22ac32108aa2be434e445f81620354483888f12051156046808f064204721b7c92b0732115435f88ff1246244c33186110f1a03ac2f885d11c9e035c1b783d51c0e2ae47fb43999256115447f839911de0c84023806b009201a402280671fc21afc4878923122603ac54888fb059e390404483b5064611c45e488f71216184415584ab03423f7a1ccc39911fe1156360892a87330cbc16743438c1a240a12ec615124508be329864f1d2d084674d8b3e8387153c3c641c19382281c4e98a2d14ea170c2fd8fb08347010c0974151800e02946b780a5000e286408bc0a514260c640528361159627bc44e827115120a9453d82c1022e1acc29e853f02a231043794151814a27bc29c89d10a5a227447180b1054a30b405c80070f0e07043cc85af0da602cc4a381b70a022e8480d8461099d045e0528361113a238c4f78a8914f60a9461680b904e2190c08b8799095612cc25289e113a213cc0d181b7128e2cec6414143a1623fda08bc5af0c8a070a052c0b9000e2b2c1b080a50c761acc296811702a2050c38484ab024219543de4121824213cc33a908c82cf0d0c473414382a2045c5658361014a18ec359852d0172001c15282b5028615a47fb866b07220a64117868d04220bec0b389f10956278a108c3bb1c02410a0b3c5fb0d2218ec5448b01058202c426683db0b8e16f44ed83cf13d1050e0a8811715960d84052863b0d6614b405c80070f0e2a241528f2f02ce1af41be8393071e050c28b839913e1059e797816682a3045c5658361014a18ec359852d0172001c2f78aa10ad21b0443f8f2f02a2059e33483671abd05465658361014a)) (q (ReplayFast.packedGroup 6 0x94481685bb00520f9469386d317f614ec11e852486871b0403642e7935a28744cb835b05cd0bd61d38a0885cf281c50e8a15203a283c3918f76857b021c334849b053a1654585868a852b08946b7427181b226b212ecd590e023592111c2251ade02940f28d590396079c00c82230cc617e420f8dad010a021c2b6829d0b323a7c3458d1b0371088e11281e703960744407825d04e2088c5ea8abb0d82270c4c0814f13c9088e4f88a0713c6283c255859f044509c611281d103ce072c052825d101e07946ac857705aa383c13882bd142a278c4e08295141d0af6052822503a2079c0e5825d17aa1b044e18a1713ca011400381e71c1e0b5440781e51ab215dc0e881bf04e20a5455d86c10d3a27cc5048999106a20ec41984ab079e2c045608a4f085e0acc2d180290c7a39d214ac007008a102c4f88a07143a40744cb84ab1eee1fdc4008b0114ee2974217873d0dd21b6401480cf165613741598565208909c618e831f1d3e252212ec80f135a21e44d089a7134a26bc4cf899b0956053c4b589a900da295c3fb82fb085e0bd406f8b84829f0114003840b061a053a112c00b0149048e4f98a0913aa12948238b948193356469140a5839639640528ea50246032458d41239d4a2844064c6151551029600380451cb2079c0e881bf0bae0454052823b0556048c4d789f3114a28247c88a1701920dfc30081f9060a1dec3bf83a70f0e2b04128865d0cb608941d0834b069204fc09d813d0c4628a41f185c48247001c0228e59022a029411d82ab0bae079c70781d1037e15ec03787f7148e29dc517884d1f1e3c4436188791342141439e86b30c0207e42558c6f165a0d4c1b283630bc6267c68f86f30802112c00640a5808a001c72c81150bae072c0f381d1037e2a1c1938add0246042427a9079207a02947d3806f04ba1ffc1ad8363155a21e44d0886f13350296052903c8247175c281812320f240f4166835304ba02960529047205909762bd872300dd04265438d07072e042211dc97512d61b0c4c0422792e625dc4ba8b1712d9088e4cb89ad1ef625fa064c0c91cb104a673f899681931fdc51781cb01923e44543832705e230041cb8adf021103260f380a58ffe2ab483c903d13e628245d489c280df01b436189f513f23ddc4fb406d934e26947bb89a8806b378c2fc4033823e0b32018c0c9059900be4e3855b1391001e00388e71186183c017869d000e239c01a8129117e029411188b311c60bec190830d115e22dc06a900f1aea23b432986bb10c500be00388e7118600d409488bf014a088c459860f11c623ac41a8b01005e0bec190830d115e22dc80788ed03a2194c46b8d4911bd00be41e8af3106628bc41d8ac1000e239c46181290c1e01bc019802f00da00c4114822b03a2091c14a87670f1e089c17388b6844f029411188b3025222fc01780310646403c22b82ce82cf07a43cb85d2812f0e44007403591c6059c46b800711ce04a445f8031006a089c4698097119e22ec46f88cb095616847e58fdb116e0a940de88b282ef159c0bb4097814a04a445f809711b603ac2b481771e5e003a0b3c09711b6184409488bf07ae08ea094c39b000e059a052c00711ce00cc01880a5116e0c3446187f9106628bc2a240a5918602944658223116609744638129119e129400388e7012e236c019802f0c1e1fe455f883503a22a5447184b717520f6c6a288d684bb001c4738455063e0e3c45f4223800e239c18c88eb1176054441a87f9118504a611188ce814b231c00388e7014a22dc1868128844714e4475412989a204a43ee87830a8d0296463800711ce233c2528223014a17ec11388d302ce025c46d838f1606198c4714223918e088c11dc8d3044f001c1b788e684470bec268800711ce04a43ea809711b6088c45f838f1b360bcc47588bb1fee118c08b8db9153622ca111c007063e239a013c1bd07f5001e4618223004e232c04b88db005e00c401a88e310ea23ac4698b29119e087c17d84ab068622bc26c87d50fba1c9408d819f117e0cc445980071175088e01388cb005e00d4463822311ae0fac65882708447088c4578027012e219c46d422384460bec04b82bd11b5088e01388cb118e025c46d822311ae089c251802f006202f408c871b085e1bb2111c0271196231c251802f00620fac82080bd1166231c1f580271196025c46d802f006a183421887af152a1dac82f88e2804f025c46d802f006200d411188d7118608ec4578027117e183412e88c707d610c43da87250ce2234c54188e284bb025c46d84f51502238a013c23b115e025c46d88c30446235c12e84f909ea234c463802711660cc415ecb2911c50976461822311ae183411d88af15fe22cc18b8cd50e9a2c0412e88b706562b7c46380bd0af9097611188c311ae183411d88af062e33543a58a2f006600c457d423b812e236c461822311ae00cc017803109d20b6445b88b305460bfc30681df11e9088e11d8223065622fc04b88db068e13e446986c311d5088e45b823b05f6025c46d8613044622cc15187bf0f022bcc350823b05f6025c46d8613006600bc01884f909ea13f446988c7115e34b408d80bd033e0e6211dc0971ac6236a111c0970446236a113c8b3044700ec4714097882a088c04b8227119600cc0178ef5100a203458086e9057a235c1c3825d19aa) (q (ReplayFast.packedGroup 6 0x1f7c4eb8e470b3e27ac30a85f4854327cc005835713d20a844f584a7136a12f449e8bf905b2271c83c89d7006e2da225ec4a7151626d415089eb0016043c25e89d70d62431c36b8972897b129c4da835713d227cc3ef800b07fa271c83c89ed21260fac46287ff148e2ab442684bd0d6602c41a98e6290870a4c36c42a193e6002c4f3861515160a823efc35713d218344da465f96fa1f7c5d240f3808603cc06e435786ae129e4d0800b13ce1b0c4f943578736129c1ab88430cbe25621abc00b0c26358c37e834713de36e45a9866314b20ebc32683570d190d1e3098a8b068e1ad46028ac31c5a0f5460f4843936a27ac30381f913e60bfc00589ed0b4e262c05c877b100a2f9471285e306fa1964289840b0d7a185c4eb81c70ae2408232fc07913dd129e25389ee857b0af432f4839810e020c2ba48299c4a384240dd07d0b9d20661858a408103046408d82d702a602023f4c23704661a0a3f2c93d0ab624fa3f0c6c313351106668818503060bca142c3c9089a110414247dfa11233da3e9c4891ad913be03e8d9119b500362338cdd0019076627a800d09de018c71880151ad607623e1cbb702291efe4da855b136d1ef611c834e8f73021c334904e8f6f018c84e47a382de1c0a3cfc7571f991e5e03e84c88f2327a484d89768d9f0d8c36747858f0a26da3c7c9b30c0e27723c2c60713ed0bb617680ae8ef3017c82582590f191d5e387828a85ef035419284f705ed1d1e4ff89e51c0639d4626866317891d1683f8e1e8e5b13cc3ef4723870e08f238ac0d71c811c4e0f788628e03035c79f806489871f245488b8b001d0fc611b82390c590cf64f284f313fd0a1622683f084c704a439e41918c8a190c138418993fa278c2ad89f0828f14ac29384e90a6a0a2a083cbe71e8e25fa081c41d0836040c03e84c303ce0a142e885d3010617b479987ee8207107420d81910312296c309810702060a0c27382f709960cf41fb85cb1c81041e20d8191031202bc08384cd02be051a083c191083a106c1fb810704c506265ee8188832310740f38285011206340c88bbf09da13cc72c44c380fa130c142818d032213b2142c00f05b60a143f7426380ca07a420d82cf05a239041318c9f0c2617b473c8dd10d720cf427b815d850613b2083c0af02ba041c16885cb14b51bfe419842f1076293c78b84dc8df71ec469046f5870e0b9a379c95709562562378c8431399145628a89dc8ddb255c4a986d7125d1b7e114822b0dbb091c2c446db86f209c236bc6070dad1b6616b82708daf102c0fc80e906161b7c68c87dd0d263142369c9e51386252c4968966816702cc1c34045808a1d122dac0450b691b3e0228bf0800f001c022872c847b001c022823c8c5b001c022862c8d77001c02286d88d53001c0228f928d0701140038d8e85bb001c02282dc8cff001c0228ce48083001c02280408293001c022814887c7011400383e28cf301140038c828ceb001c022907a8cab001c022886e8c7b001c0228a3e8b8f001c0228d2682ab01140aa42df800e011416f45c5808a41622e1c0451c0916c602290448b47001c3d1458b800e30f22c4c0071dad15f602280071dd10e2602280070711151e02280071b25151602280071bf51416003804517f513e6003804517e513a60038b2c8047001c022802280570114003802a803b0114003801c89b3001c02285b08933011448a417d808a05f2232c0451959118e02280071909115e003804518c1115600386da882b001c36b43a7800e1b3a1d0c045000e30521ccc007008a305a1c3c0070da50de60038a348687001c0228a2885cf001c02286fe85af011400386fa857b001c02282d6856f001c02286f480eb001c0228074852b011436e4051808a0142145c0450de509fe02286f084e3011459b4225808a24220f2c007008a2c4a0e0c0451499058e4d182b7133d05863038712814b182c61a40299a9228244ea9029208e1702008c1e503ce00640528225005235bc0088b0b01b6058433181630c363f620b1c5690b22108427541618396029401482251ade079400c81e700222c2c06d83791aee3564296856903a211c41388295044612442c8849d09da13ac0328b4f031a1004210816904fe296c16685fb05f60af450e8997203a07041ad872281b7021c334849b1c25004601480a5044a15a46b781e50396079c0e880db0516124424e849b00ca0de400885970366058c0b08e6c802313cc27d8011101e0b9c5ea88b10d3a20d44198b01145e0d0c7c843799b9238a4007836f8cd611c2008c4fb09e635bc33185f30bf211c42fd84011efa09c44588295057a27c45038a1d13a62a845168010857b1a74360883b141227544e1885b19810a5681486c119550a2e7ec861b0cc611c4111c68b05160a7206dc2251ade0294014856903ca072c0f381210cae346c24e8e31211a166427d81b901b63724736412b86420c7c49a4029852a088c11280a503ca072c0f380190052198c2fc841f1b5a021c2b6829d1e261a2c68d8b0b057a1664286812b064a0de2014c2230bde08940f381d1037e00a4173ca1d15420b9a014ce0f1b122f5401486c1093212fc1a189a5133a21fc3fb87ff148e295c39e8aad109a0bec52586b28053011400389af13e6229450489d513ca266450b831f03422eac159883510762c043c58ac1149e) (ReplayFast.packedGroup 6 0x1eac4fa895b12ea0a8c5b285a113f103763b780dd022a3e3c085877a850327ec140876f10cd0a064fd84b50ede142404a405180a20a0401d89fa850301444d184b5152e27ec30b9013022a3e3c1ad877b159619441404051934612d419989f705422a5c4db89f50d3e12942ff84b50ac2223416c893f1c8a00fc18e8b190f9a28f4323864910b601443e2469f93b200bc5a84333896a27ec594876f15020ccc2844671805e40ca333c9391282167c86b444985c622b408c43a38c260e8c608442b94ba1cf43188633056210f421c82330db510a64ea907917510bd6006844885d7100469e4123a1fe3d8a089c1cb041901fe00589ff0542270c50d807f1c0627942558115022617ec30b8615141240a45088e751e321f743af81ef03f21c9486a898112ce2b744318a87135e037c091894b0a06423a089c115142e002c03f89e5054212ac7018a1b0226026c4b382a5044228447718d2884431bf4005866314b22e2c84f81d988322bf2089ca1b0d460bec3508115142e002c4e1807f13ca0a842558e03114a260415581d9066a044c28189af12ce41e44ea835506fe41d41d08a110cc61eca0ecc07f13ca260450d86a305f6002c4ff82a1129631b459e80e9151607643ee89670cc617cc3c1908283b32a2c03f8a110d461bf419a86d31301048e01f867080ff286c03f866b038e19a400786590cce1dbc00586b7022a048c2fd861705ea319c0828a6715a63afa091c1151436199c3b78a11142e169c4d789c30542002c091407f9436199c3b78a11135e270c150800b142e04542d3807f02472a647bf86a10d4641e44ea84fd1296303417d803f1d5a02f44b383270f76260203fca1b0cce1dbc5088a170b4e002c2fd861703b21ae403f8f1318ce088483c8ebf0246074403b422195be0bac53341d99436185c2fd86670ede284450b85a7022a26bc4e1800b0d7a071c110898120aa0762110ca0918ce080c4b38ebf1cd620b456f82210ee60f6c6eb420398ce0c9c5698adf040602b20ecc5730ab2286c30b8a090cce1dbc5088a170b4e04544d789c3001627fc4c08f9106fe0c140fc8f290efe1e042158ac10fe2259c16c894b03b200fc83c84291a6901fe50d86171412199c3b78a11142e169c08a89af13861ae43ca89811f223ca4215840112ce13ac278807f05b21a7c3dfc0151eaa3d8a3b7c00b0c2a198c3e482008d57198c54086bd09c62962333ca1b0cce284430a8a810f9229643318f3109c61af2333ca1b1876175c33384f508920254558800d0cbd199e50b85a7143630ec4a5800b054241e44ea84a50cce324403c90f312cd199e15089d5094a002c83c89c30c0e285c2d385d71876045450481231d7e074403b8f651301176667183bc8b87251c4fd89e112fa258c59e80b90fa9146e00c8419193913563268f8c86af0d6c08a432b816e02fc36d416385ae0642037c55b054100be2ac83570656058c1c086c313ce27644fc811509560d6c26a8b1b0b4e146c2fd8617136e010c5fb857b1182405c01784ff1f4e1aec5808acb218601bc46488d50d660acc1ef853f0045146e361855913f2135458d89e7022a1a8c17d851b12b605443bd8f8f0f563e9c4db87850d75146e36189f90b4e279c255809b0f7608ea26ac9e7095604541c086630c2a2ca435e8a5905f617cc20081ef05d208ec80f877b0f0205443af895b09ba044c0748fa686570d5c2ac82a1022a0cac4ef89d913c21f6c25389dd0b4e135435e86590b86185c33d89b317ee326458b89c50d560aac664851b17da0d4c19883ba8b87277c4ee85a7022a2a2c37e895712e20544402878f16c513561ab832b13c21564253811506fa0e3c26a8a8b0d46255c17d81510ef6224a26ac32b0ab20d5c4f084a713ba0e3c4b881f9103a0df44ef85a7054227642ae855f110a045430b89b317ee326458b89c517f224ec185803f10323c0c69a877b0efe12c4259851d07d22c043c38ac1149e199c01544a7894e36e2195c4d50ab20cac6dc83570542156c4fd432b86ae1354150855b022a27dc3df82a10ab627e42d384ab0816170c850832b0dfa0bc417985fb03de037c68c45c388160a842558b9e89ab0d5c08a838f21420aac150855b09aa27dc3df89f920ea0a8226ac3570542156c4fd84a787220e4c007861514b22ca480583af15e10d5e2ac81891ae2414472c86bf13ce12ac1ab87e5089e3d3c25386631b723d341be82ab13f226dc186860f1f961a744fa88330c2228bc3b744a78ab2113c7a7830d0ab2176c7a4844f1e9e279c2b185650956223434e883b149e170c25384d513f21bfc15782ad1f3612622e1c37d0bb2170a2edc6051e91170e41a88330b5228bc2e144d58ab2113c7a78db90d7a129c7a486590f321dec402830d09a90d5e25586bf06ae3d3c1c78b6f1b72129c32c8f4913f2176c4ad8eff06361fd22edc86303de18141908ae90d390d5e1ab85d985563d321abc0e9061e3cbc1ab84a706fa0e4c522800f0f021e0c334875f107e137434e84010bf617642f889f6894f36e47438f4886af03a41878c650f323f6c1be877b106a36e4172869d0bb63d22188c70913e50a864f782a112b2129c4d0831105420d5c4ac44a785422564253893d062e0d5e4f987df06ae27a44c589ed097b21045468ef0894f30ec1ab89e9136a2fe44e383eb001641e4150895903be)))) (q (q (ReplayFast.packedGroup 6 0x22a00ec02b005a00cc01782a100a2203c02d8e0f0af6089c08a857b094a150462a82ab17363e9439e874108161fdc3e3875f0ec226e47798b27192632a400e405b8066203c01580510a8228044dd8a69141500ae00f82d9022a00cc01682a1094a01442a084b50056203c707857b044e0aac02d873f0e7a199c861884b0f8e1d2c3bd88050d861acc25c8363055607e4185881916c6178c1728383070a11f408885890455016e5008b17137500ae00f803300a201e455e8617003e01e416c8115006600b415084a500a2150402e82ab005607442e883db096e3dc43e385a700b500ae45884a5012200ac3f0409185561d343a5882700b728bc79d402b8c0e07e4114803f1f4d007e019802d0542129402885410056016c00f894d12be024404a86170d4613f45aa895305f624bc4b085a7104e3dc43a683db03f200fc3038d530ba102464b1801f812e00b40158c3b1ede014425a8091054212942a086991556007c08a83610356243458f891f126202fc05b85a71e123eec7b888450eda10142098462812f016c015802d00a212d4056809509fa0c1c06e40918066014455e802b006600b41508c3b012e250a02ec02d123a014202dc05b006600b47078aab0542129402885410e7e212c0b2811480b700cc01682a1094a01442a0895f12ba2d547ba402b80b600b401982a1094a01442a0802b12e2276c4ab851505461cf43e38ba9136500ae02d802d006600bc15084a500a2150402e802b012235745a887d51ff6209c3d34091894a15044bc8a0105460fac5ac8f70805726ec15084a5137225b443e82ff005501764af895d16a2254a02dc05d00a2016c05086171f121b0c4cf405b80ba016c01980a10c2e3e2458d405b8122014402e802d0542080436180a10c2e3e244d4805b1239080602880a10c2e3e243f0409180ba01445a58335040501760168033005e0a8425280510a820244100894d12be21b44ab805d01d21f543ee8a950f161e0c25c84b70a4602d41e4844d046216cc36b830b03f2168c15682e484630a840288541005e1294048802d040225344ab805d0faa1e2c2918a95096e113425c80bb016a2c04436803312be3cdc4ae879916920ab447e80068403024401682a1012f3dbc23640938f22276a048c93b0066250c016802f00a2150404885a71289024615084a51262250c434892f1ede00ac0fc82a31f4a1e6434b873f0e7a2e6c7b887d50fc61f1c20583b70a4631ec2a1844d0b4619e44a2870b046a08c4341402b85463e942cf858503be1e6439a86970e7a3dc4207874d0faa201452387770f8e0fb41db900d0a8600aa019c097012600cc25a8091005e00b415084a514762ca417d811516aa247c1008941125e168463f4201894a06ac4a68957037731cc5a44097812200cc25a80970a122bfa04bc09300660244017802d0542129402886c304763e9c4cf89a9134a16845a481148127184c0498a8b00760e02049c091096a3f1c01984b5012200bc0168337165228ea048c0910c26024a048c02d0066080414084b501222a2c19880970cda19bc2f481c7001e0e4c2788d4d030636bc1e0409786622bfc04b82ef038e15cc1c885f90376353a177c3310d7a13c41c987be812f107420d8e2d0d7a0e4c04b42818cc61aac1c983910d7229646db80151b65024601680908127080425a8033005a2a2c48c8663012508063b78ea4806700cc25a80a10cc6185435585f50d7a400c41c909e806700b405086630c2a2d6c71e8200805b00cc196802d16520282019c02d006603ce68a80f305de1af2079c66d0cde003c6de8dc880ef10746ed84f0805b01dc0168033896a1424079402d81e60cb4019802d06a60d5c4cd838f077a049c56c402d806621f403b89b31376043c01782a1094a01442a084b5050226e408a859f06d21f54657840d005a212c4228db10e7e1d942d28c93054a32a42c58fb2806701dc01780510a8212d4199803305023c543ea8369959600b2019c33306a60cb408a836106b60a044d2895d071e2b5401983bc866701dc01782a1094a01442a085b317521f1c3e587651096149408a802d0682383c39e4281865a080e62780a081e72ac456e8051096a2ffc199407780a2319c03b8ab115ba0da2056c281135501de0798077015a186437e40ad9c6601de633805100ee15c42b984e50d723f94569836880ef319c079805100ee3cbc1ca820306d101de0798c6700a212d4189866916de0da4193807702262a1c00880ac86d312d4199d0df01b90c4e3ca800f0217355c082820d09e2006421040f3821630ec079410b8502042c4a389ab0dfa2ac46158963062e22f2140c6c300a1042e02884b52026185c64886a318ce0bec06ec6c31b9d014602880dd066a042c62789fa8217042c4db89f506260a044fd4313896a27dc54b869e850301445ad80dc8217037461d805081bb27ec02880dd12b60cc425a893f136e223403c8b2913ea158440789f705422a5c2cf803f094a39145ca8b190f8e1f340eb864710b610d464481150b161f0206ec05113f624fc05e82a1094a1e9406e87d119221ddc4ba84730229037649f90e7136d01464d1805112b6037449f831308da0a8206ec05113f6256c4d184b501ba042c30b82810f5627dc33889750fba1e0c3e1410b896a01444ad89fb01ba2a5c4d18369136e27d434f89f70c2a) (ReplayFast.packedGroup 6 0x29dc3d48765046225e43318969130204ec29f83650a52149421e843b0ab21af41be834b0a8e0acc15882370de90a568628971047625cc21c887114ba1d944b489810a7a190c29185290c6a18c42b1813f047208dc2d686f4850b43144b8896d12e601644bf823b14ee29743d4823112f2198c4b48981046619141b186330c6a1a4c2d0834f12ee147c601411792e60304280893109e625c43328116847720cc498896d00b22cfc4bf42358d8225aa08bc0c100b225fc4b6896910e20a5439d8501126215dc4c086c112d606940d388e900b225fc43882950e2212d434e8835107a045c579803f1f9908c63018b76834f25b402c860f12fd030602c8f4f12fd01664c0805906ee0302086c2f50cbd01664b68981001625d44b985330b66030425a805912f204344988871007e181c4be86170d462a6417d8971218a42842058d5d0faa1f643c5885b0a46328c5c882850c0e00fc2058d5d0fb2216c2198ca30fba1c9452785a715260ffc0f9843d0c5a160408d405992fa260400e896f00b2198c4c0801d12de21d430a803b1502301466784f5183e34e471684a7047504be1ef85bc821b03045fc800b047503064b7801d130100c64f88e5913fa22841be8f41071e11bc4cb8129143a28545d7810d00620d4c0608a07203a1acc422884f0f521d941a58349027604f409f8233046e08e416b83430d060e6413883e30a4615e422c40c1821a382450a8031046a39641d48353143a2ebc4fe86b7071e04a44bf89971e8211bc1be89f10736030450781a7025e27044a4822783f2181c40c830b007e1dec3bf87871582293c1a58349045637d409e82330b11069e45089d3094a1a5c3a0873f0ec62ab4113412f89ee19cc8358f6d06f6120c329804c821b285470486b71cb20e3c4bf839307223d041be86910b4e32ac507851b0c22333c7f387c903de100424189e315e21a14021882504163c141d983af0ca60234086894901a604ba018ca15143a1ae435b89f11cb2265c1c7812912fe0e4c1c88f4106fa27f40188a0f13820304503901d0c1a2c5c4e981a71c2a2524185807113c610746d985f9002a082a0d3c965020e12f2060ce090d6e39647a08a1d175e28541c7812912fe265c237839106fa27c428d8611199e3f9c5a986530f92209431d80c115e203b406b83b48063285450e8e59132e0e3c094897f06fa175c0d386ad0c8a00c44a488190ef61e1c1a58349047216d2018ca1d034e1ab472c837d1e82265c1c7897f02522ebc50a89f113fa2284018896502a21f54402823113a627046ae89e309ee0bac8354231894a3c241184031834e407450a86b90d6e39647a0832f1c2a0b2c06081e903ce368c01884170885069e72c838f12fe28745d78a1513e2265c0948f4108de0df407681a7055a0cbc70a82cd13a602c45ec42ad929207e41858fae849719d469e41a793e22ebc07689fd094a274c70a8949034e20643bd878710220d440fdc5210c6d069e25984b1114208cc11b823909d201141cc855f01ca06643838acb0f161acc293836508720a2a076c8a112ca0d84359884b108a1cfc3d484b109660d2c776813d04721aa2060c9f113c612ac72c838f0312265c094897f1e8211bc1be89fd1142274c0d387990d2e1d0439f8b9b1ee21f543b083a1078e136c1db80b71952079407680c10e1a1c4416b8379052a07ec125870a818339641c7897f13c627c425581890252265c3cc87d509b603b44fe87410ec232a4556906f06fa22840d3873f07422d241cd82ad0182215c1b086c6855b069c4e989f113c612ac0c489fd11421e643a0873f16921f5455687610742136c83780b7195203b414a835d018108d64f889e3095639641c781890252265c1a989f106fa228450e8baf0e7e0e82118c6970e7e1f1c3b18227894a0d2c1a483a1027604f409f8233046e08e42ae84568407142c4e9420195421aca0b2cd9b2016003a09ac321188d048614c867717f902e60058a0f07220e4c1c781351322003c4bc81b7036a0ecc334849b0556250c76f868d061e194c2fd8e0f02ca02e486786e28173002c50789eb024202e20b2c135036a0e441c9800f09360ecc76f8a11001619a434685fb071e25e450781b712860c3c1d883ad13220984165895f02a2289209ac991071e25e415583910726003c24d866913d63fdc1be800b141e16642cd8165026a35642a7850109e60134329894313ba383c187807082cb0e441c9800f07562d7c76f413587220e4c007849b1fee166433483d114220e3c4bc89910016283c1868135022211ac4af85571c9e05a41668657075e172434641358016283c1c78979061a27341c88393001e126c334899113d61a2c3428e17075617ec34e8a11106a044454a895f0d021e92088c151106a03763fc89ba81730f3c4ee40b7887214dc29140ad8646127424d87291af9028654a86911c4212dc25c83cb07ce0cac2d785ab1415025e00e899d012e13d44cf800b1336269c4d182a11aba1f5405c8114812f26ac04a86a5134a0bec0ef872700d90076005801c81171b5c500405d92c202f44a2405b80c6379a028c1ad01f204d2019c00f0936159c76c402d87d61834462402b8c2629fc37e83a2803b0074016897d0066283415084a51fa207e408a82ab0a26284c2d38c791c49007e09d80c1082a1c4200ec01f096a00ac00e80950c2e)) (q (ReplayFast.packedGroup 6 0xbd408481cb0dce0d4c1b487d50d862c6c4cd8d5d133d01be0a385310a4d00ee31987e90c61006e00d803d0076083c4cf403b8ede128200dc01b00fe0074175401b96fe0224268803b00360c9c15d90f9105e02c403e83c521fe07bc6908a0514fa00f44d5819f012222744df803f023a1c8438d8ac110b610bc114822b194631640eb82910c59006e01d803d00de134400d8059011212ac08a820f135240e449a403b811212ac01e806f0076026c02c86fb09a204543ee87830e71026e309809a807b002c4fd803d0ede025a01ec00b00fe00f4086810f13b200bc044822109560c9c5384221801600f4086810f13460cdc14781238c2a088201ec12315be002c01e8b2913f500f600589d9021a268c4fb82ff136e00f402c828f202627ea17fc00b13b227dc08a82ff021a268c18e810f13ea18042cf839d12b601fc01787bb00b204240f78a93136d0bd641784ef15e9048e00582f482132a1c084812285ff002c04484ab094a276456f89c885eb272416bc01d00fd0436005893f00fe04344fb801d1392140c54089fa821b002c49f807f0bae002c00e89c90a060454600875d02190a3e005820f048727644fb89b712b6102c04484ab0016045403f802f02a2401a107c6c300fd05e61998950812f01fc18880970c2e2a6204bc07f003a002c7c0807f09a2002c58d8adf00da0164193857b1c1e399404b86c3202e26da048c31d1a4101b6005806d0ab202440fc8115055613d45338d9d15321d4c06f84010bf60b940bc877f0a2632920bcc1f9022a0aac04a87531c1e203c22f4091805e2792036c07f00160b5408a806d13b2024449f8bf9106204367c7895b02a21dea048c4f50016045416a810f0cbe14b40488bb706b627ec3bd809506d1024600589b7007e0c2c08784f50f0a27e416a89a3041e144c04a810c80db07e40bc8243021e0c2c361806d0c0e0242121c4f505aa1b0c1218fe90656025c49a883112a1090e04a8d2080db13d40fc8089022a043c18586c30332024401f806d13522bfc4b0908702a233dc3bd8f66812313d408a82ab13362bfc843895319ee0544411406d85fe0b5432f84f503f2022408a820f0a26196c04a82d705ce0bd43b38879134a330c3a68091160213a40eb806c841f002c16a865f0f6e13d40fc81150556389440686e90f0608ac1728a41051e037c1be8a67060e33dc0e38019210e083c1218aff051a19ac4d542ff822a0aac133865d0706071c875848682f302240fc811505aa277c4d9878f0b4e05e44ab883112760c2c361803f133e278403c857b06a2066417f82370cba37e46fa4199855606640728385027a0b943be870285ff0b5c173876705fd0d460678d6904de205a17fc99f110a07e408a82ab13c2330c03c874d13b62c044138d4903ae13a20bcc5a703f2045415582d502a20bfc3a6877b100a2bec5208bb51d1634f47cd817917f2102416b893b0ece00fc6614333812e01fa196c60715250cae61d810c862300740058f80861f00747c0430789ea3a7210fc0e9055905ee10f817a85df00bc37589d885d727446dd8f80802711ac00942ad89563d7c26d42a180fe00744e8429f822a265a14ac43d08721b6a044c08905420a7c4f94277874e1512139ca6f038d09b628083250ce5022604482a10621069e194875a834b0eb42cc408993e602244ac898b02a220d40d281a705421a744f841c99756182c0ef87fc81130a844f889f3034e27bc0de826d13d6198c4f681c9072202241d783ab059607444128ccf14ae27a2044c26d13d60a844f889f313de03ac0e489b50d720df40de897313160aac11d866313da069c0d2868b0d1a0ab431d8611106a20cc4f48b01145e16846a48b2f05c607444e3808920c2035444b41c993de0a844f889f3037a25cc13689eb13160aac075823b13da198c0d388891b722ff4238855905322b8413b89d7112e069430889b5127a27a434e8fcb039220cc25684af145e10bc1d382e309be101c2a2426d93de0a844f889f3037a25cc0d3826d0cb227b42d3880284db27bc15089f113e606f44b981a704e60a541368783107e414a156c2a113e227cc0d381a50d390a564f781bd03f225ca142c6ff0d3909ce4f782a113e227cc0de8973034e1af45fe84710ab2069413b869d106628bc21781f904e509de19781b7216109ce4eb8973127a225c5e887b084db0df45f2898a8477126c24e800f1b3e3cbc1c882991d31069615089f10c1e26d20b7c16f0349078e0db850100d2367c70a41a783c6069c15089f10e1227bc0de830d12e5069e0d3895883c70a8414f41a785420c644f841178b560e1a03ac97312f601644bf887112da03042bb850109e624c44b890c512fa045c11d8a5d0f5210bc3328981034e1cf4039827704da09e413981e312ee2394304863712d210f421c85470a320d04359884b02ea04d2039c42f18ea01d440f86610c06102c03941e38cb2099c32e8ff717fa25e441586111fce2d547e28d5900ca035c26683f51c6a36b47878e3c834f260402c897f12e2431463a865912da21c434985a10b5e16b42d3862b12ee25e43088ccf0be207bc4b4840109ba038c316837904f21d0c1a48eed06c6069c0f182fc80e72cfc03982de822f03042808117085e08ea08bc0c112fa13cc86289710a0224c44b6897b12e601644bf88710cca0a1414a81170476) (q (ReplayFast.packedGroup 6 0x183c09a439386422ad2108c60f04210dee000862c85fb183c17e4025804a0f8a1bbc0250b8d069e39481a686d3140485c43658cc6333a181c56b06050d5e818814686a32f540bc43479e9a0a7a19fcf4902f10cee7a881ca86733b9c14f42839b0e0882100c3d51c0d036606c828e830b06146a5402b850600aa005c00b040100c6005803081db002c07642038016080a083c00b020d0626005818884c7002c1314129801604a2022c00b00890cde00584be866b002c6554333801628b2198c00b20390cae0058f22864f002c7a0431180163b32187c00b1add0c1e005850e85ff002c55342f580163962177c00b1c110bae0058cc685b3002c28342d780160cfa15dc00b13f90a8600588a0851f002c4d6428580162852140c00b0671090e005833a844f002c4bf422180162872107c00b1381072e00589e28377002c286419f8016274a0c1c00b12c905ee005894882f3002c50741478016281a08ac00b0c3502a60058a1e814f2fa425580a9014e1d043b08524821b01f43cb8e49099504260058e5a812f002c4fe86c3143902561f283630c79024e20582848117002c4bf89e32076265a03fc98f128225dc155881880f3002c4f189c113a62da4503406d801602244f184ab031228745d7852280b302242ac81c717d22792029c00b143100de3eb884a8057031c057402980162ff4704401d88e21184335800e803712dc25c80bb0b8d003600588a1132e285409f813b0529002e006800b00b2003401b801d011200ac08a8d2113c2284c85d8a04801b0034014801b0c262a2a005c00d001600a45bf8037003a006c19890f91c7601f456a838f206e336c0c18146805300a400e8a0c806f006c00683fd001500ae005801b001a0cc456f801b001a002c6ca802f00fd00a6014801d021201fc0158607003600340058d9509a200bc04484ab0dae2cac02c87d910c6293c0f78513105100ae00e8d208053007400d800d00160cc456f89e0803b022400d800d06622ca4005810916fe2a2c03c83fd1b2a1ac402c80290956007404589408053006c005800d16fe0ff46ca8a8b0d6201641988b29012d007603f81150036002c0068b7f07fa365454586b100b20aac1988b29005e01e400e8b6d1d29007603f801b001604240068b7f07fa365454586b100b200bc1988b29022a3ee4036400b803600341988109001600a4150807915162ca403f82d90bf6007401785ef139627144e68f1903de218c763402985ae006c006833113a22ca40448939021200fc005807f152e273454585fb00f2272c37889c9073604544e7803706a200a402c8ec705560c2c015865d00a61d343bd822904563c9c047c247070a1622029c01b006e0224084811516022b2c86185a91eee235435984b306ca008a015c1150556006c1cd8b6314a620341c183850dd21b7a014c01b001a01e41988ad50dee218a006c00d00a60a82006c029001a1854029801b16522a0437e833505021422014c00d003600ac029807f003a006c0068615181604244aa811513963ae423a860d0ee6291c01489ce80a7003400d8bf9021a023c08a809510ea185459486fd00fe0bec02c802f0af605e402c8089022a05443ea805305de24fa029c11502a21f541b080890a66014c0494095811e29f408a8d2112c6281418b809500fd05e64ab86f3037624ba0a3c5d90781043603f808f001a13d454081150d4a29f417d8a05012b258c25e8a12811f003400d802b0c261a9c54c8d6305f61bf402c8b550bee07bc0478095001a006c01586130d4e2a646b182fb0dfa01642fb81ef0112045484a837d068e01fc6dc85c2812b04543bd815100fd023e4ab808f0de624bc45a87b0801b022416b81470aee00344aa8095021a15642ae81791396006c08a807f20f20d8401b8c3b0d662b8c23a4179803638844e78115054a2734084839b187624e430389d1192201fc02c8ec702a20d8411388050bc20df478f410d85ae051c2bb800d12aa273408a810d139601fc83c83610af61acc42587fb16d5043616b81470aee00344aa8095139a01fc4aa80890212006c1cd811502a21d343d788051876247c49c8607007e0c5c4e88d69192201647638f9b033208ac11481db0b11025608a82a5139a04242f789c517d62cac3ea8827139d003600d8bf9001a051c2bb8089022a01fc04a810d00b205e44af89dd1286054485e4179801a051c2bb801b17f201fc04a810d00b20224084811500da12ac6ae87d502a21bb2086c10d003502560a38089141a042408a89e11aba026c4b1400d89ea134400d8bf91562421c02c865f001a01b404a8a0c828f0b5c00d814709a2002c4e489f709ea01b45588058828f002c12141238faa2caa084c109136200744e141098212006c4d984f5156201644df8a8100da26ea084c109001626da084c01b17f2134400d81090aee26fc086c6b10df9042600d8bf900b20454155893701d20c2c0448c590faa1f743c182e503f226ec03f801b022a05444df89530c2a2a2a04dc1510fa9025e03689dc8123102c2558b9a807b1414037401b894201fc00e800b1f0200f430a8a99024600f400d817a807b006c01e820f02f1006e005807f061e006c005804309fd006e00d803d0016045403f84a1012e024402c82ab0d862c6c4d485a72029024600d84a1012e01fc01e80890a660c4400583272026) (ReplayFast.packedGroup 6 0xa8c0e881b7184a1f3c6ac80b11ea60b0c1be876d145e29021dcc10f0772072c265888b0e02321c56343b997060ee410744398c760cc412d8b83041e089c04c84f30a02072c0bd83b988720ee2235c5a708163f6a21cc4ab0111096e19880990c76096c107850102f613cc0e5822701120f5c25583b98dae05e212dc33107ee026431d825b0836053407f83b9001e172c21ac66b0d0d106e14d82991ab201947fb81b50b2d0ee60a680ff064e003c09c83bf0d7a163c734425b850a026419880890252083c113863b07ae05e412d856920ea072a12dc3f704420f5c0bc8d9f03060a7c0a887d5041e096c0bd83b909d6072c2558b8687af18441eb43b982f22bac334864a84b705141dc849b04be0c9c09c86bc8133026402941638a5e12946704099806211ac142825b02f2169c04480990c76058c204809183120242204c4610626071c2b986b51cd20a64079849f00c2380420d4091841e02440e5416384421ab40bc82bb044e11d4110808905420a7c107860702c6196c21d821d09261024240880a82c7181c0fc85330c8619142d38163100a178423986230fce1d8c1a78349027609fc2a241638c8619142d38827086a10e409d813d0cba058a23ac0310b4e022415d82a10ab2157c2ae86bd0cb20a7c1078607159a2d8c25884b30a3a20143c387bd0d510c4e7978415062511ce2d3860703f237d42f0821d0c42149c236c13b07eb04f40b1402b9bca0fd427b8de51892119c2aa8e4f02be079c015446b85760884361828e88bf022429784a50ab2071c67385231952099c09e868284b7117c0a3863b04b6014c3088c4306ca198c7f3846b09063072235c77921e9096e22f81470c760ad401480530c22310c1b2866303ce378c105825b2002307434443738c2234e42e6430783f23d0a17bc3f50b99059e18e828e81330bd434a869305760a14150809902ce067c14f8129054a060c11086450c86150404484cf039606240ec87d5091631620b3c0990d2a1a4c22f81470c760a7c09482a50652060c47682f7193e072c0c4820f00a617ec30881790e262a4a04cc1290132118c0c14099860e014c22f81470c760ad4191855102ce23b404c430780a6117c0a3846303060c1c1b8837301330c8c014886314de083408988770131118e152829e860f014c22f8147064630e416581e714de2b5473e83071bd20e3c1de43078e8a0fcc5d98c81060e04142738ace88bf16cc1984459847207f43854443862e05ea21cc78b102210d42908517007910d63c58787069e18a411c806e88371ca46f843af89d20a2a139c2eb030500f631c8523047212c401e41d98f16076421e852283b31e2c3cc8ce705621412079c4cf16de0c8c0de8272805303cc0ec83af086a021c336841b0052096e336825b1fcd106e3368087011215ec5049029050603345fe8a17114a26644f286410c7e1a744e189ff095620d441983cf0ab6106a21ac1cd03b20ebc04484351c5615ec5049029050603343318a1713322794320863f13860f3c34e82b3056220d441d878b10b610e400782091b32329c17c832519dd10e604484ab114a020c812894b007e2d741bc827117fa27fc2ad8ca8886b07340ec84390cde003c31d8435075e110c77c830e8887409431d81ef0bd6110c2e744518c1e26fa21cc1cd0c76076421a8439194e00a2221c1d1137e0bf44a344398872003c1048d9905f20c9468244398c7610d40418028886b198c7f386111c6a17321d7c63b0662014c3318fe70c2217341ea841f04b712246dc41d9871e1e5435b825b06620764029425b8f2a1ae41cb86b7071e073412d83af0aee0bd20eccfe70c2207621d7c63b086a1b044d583af134510d650d89ff075f126c1d7425b8c760224715857b141226bc0668bab106a2a5436289ff01b6126c3458f6104b609640588e27032e16642cd84c113a9106e3c5842f0b4a0acc6548cb5052a00f203bc7950cda345403b43af8c223f143dc41cd821625440e68182843b169c32d821c8217042c4ad841b030505c61c78f2f16de003c32c81051aae05c4278410b92c60ebc1c784350886020c2b780eb021610e2226c019041910e61d7838f0886020c5fe865903062eec77580eb12be10e44b089570d3a20ec4a98a4f0461110e21c83af071e10d44a78961030621b4044801d001e255c1338f2f0cd60a64255855920da24bc775869d106a20cc217866509b6135c0718401194e257c41382b1093110e60c1860f12a50ebe0c18953020e183c4b1894d087220d441d8833149e28bc5aa808912c2110c1be844d12ae12ac3cc882718e6257c308866301d636e45f08bfd161a2ae461083af040111364b0856908e236e432c8ec912bd110e04482e105c629040f780df12be0d946398799094a12ac4aa8ac712ad10e634e8182886f07e47a28ec4886b0e3c0c180870cd22ff44ad841b8d7e259a20ac66916dd0c1618f8305044d10160e58227053e0cd42558fae87fb0c8c38c4041881601021f8cf9d0e59065e252909082ff065c0bf40218032106c6b340078042001a1f1c6070d750f2e00c881a8793020c54d43c7894a28f21dbcafd08450ece0438bb8800300041f8417f8aca05fa1d7c485086d002627b8008875b0f5483943ab9d6e08821d4cf2503950e8e6ef82268743071c6d9439d9a2a372a1cac451092902de25280b6826b))))) (q (q (q (ReplayFast.packedGroup 6 0x169c15081cb00061564107840b011215b47fb84ab053e1e541338607018a188432d81230bc607bc17c80df09c21f543c585230a5614fc1fa41238396049c40540c5841e181c5c081ca8007026402b863b00b600e4064833104420a14091829f03960224255828f06b605e42d3800303060a941758f090d2e1db43b182bf03a2173c2fd820f0f3a196431186bd06fa3bb2001c089039605e41478577050a000c0cf820f014605ec0af80c501b7021424d80db025a16620afc31d007e181c20584ab0b4e05845c0880b101a201c2b2856304de1ba416f823704d60a440fb8730825b017c0dc412382460a7a093c75f179d048e0e5828502f2169c147857706ea048c0cf8e9f041e05ec205860702ce00fc04484ab024e1af432c8161169a202c40685650ac609bc374857d046e09ac13d41278f2a061436a412386ea000e0e584a3096a0a140bc85a7041e102c30381230922126c06281610006202c01f826f0ebe05ec21684dd064a0f6c06f902b15e9048e2cc859503760c94096812715e9032602d83310192048c30880630c76026402b80f90072057c0428b83075a0f542db841e82bf2f0c19841238c76026402b805b06620324331861101f2020c14e868681f32a445c5800f0936419c34440c9a00a0cc201cc0990072126c043805b00ae18ec7fb866906622ff434586850c22088c03183d104b20fc48568423088e123a01cc0990c7600e42c380c91ab23b047fb40c9813200e42b4803900ae02640648ff70cc60cc41048cce819300e4296808902f2072c14285a7033e128c2ac82a104420a7c322864303b2048c107403980b6015c31d80c903260cc43ca86bd0cc619ac00783d10482057c233845d0ba6109408983d905f20bc401c80f90655057e06481930662026402b805b07a235dc14287950d7a198c0bc85a70cd6003c14f8221033e072c251852d051e0a8403284450296057c0b481911b2e05ec47c81831ac23dcc1e2836f0f8e1dac1ed8ee086df1dd42c541938662015c04c819302d6003a195c7ef05ad0bfe2c8868a8327026431d80570192020c08282ff0326155c23387950772174a0d4c1130ba5064e0d4815f072e064a17fc057020a032404c82ff0352057c03b819285ff184426a85568193015c04c863b0112153c6ac8331019230c427988d90b6e096c144c6110985096e2108aeb215a132c0f4880882d71e541b740c9841e088414281cb018a032413681830f2a0a7c35e81510cc620140bc860716ed03260e5820f044205ec2bb8795053e1af433181790b4e102c01f83e302c2181c0a8880b030609bc0f48c5d0861031632c80ad8f2a1af202dc057013218ec12d805b033e02b46ac8331053605ac83680c90656153c2a6874509e613b446c85b7190e0314659416b871e015a056c099015a06bc02d819f04b618ec19880c5065613cc27585951902126c21040c984b60dca056c05b033e096c04c8057050a16642cb849b09e60a2202dc25b0132015c0b5805b044203242cc80ad0936060c39483bd05f60ca40bd829f03560222064c63b0132016c198825b00ae06bc14f80c5071e12d41c58183015a032417f438b836e05ec0ca822102a21c74669820e80b7026431d833107ae0cc40b5825b0132015c31d820f07f20a140bc85a70a5a072c1c6838b16de196433d8161100a2a541c7906d077605ec191805a871b126c2c98729077e19f45b7438b82f2072c20584a3050a169c296868f0d0a0a6432c8161100a202c54a875f0ed613741ed80df0baa044c20a872905f105ae12d809900ae18ec195838b06620fe4198863b02d50e2e02b832b096a096c04c863b06620e2c21a84c3071a06bc082859915922f04582849d03d633ea21ac3310656096c04c80570c760fe61c786bd003a3cbc09c83b98226355a1c5c3310656096c02b8611062503260c18323015a3a8477c80c902250cae12d832b06e7105402b416b82d6184462184d51ef10cae142809900ae096c144c1cb0e5215dc044844f037a36e4110829f02f6060c0bc832b041d096e198809900ae15dc142822104b618440bc820f0512020c1c5829920da05ec04481bd003a0a7c0c181cb065705441f142899fee026212dc63b0132096c2b7800f053210d212dc49b091a1a12064c29905121a2a062c6111a7d018601f830b0455016e599818280af015c0cf822701320a14150863b053e04a402d80530662088404483d7094a05e42d387410ec201840cf8089094a2b34303820e80c3196c32e862108da368202dc33100a60a7c02b819f050a016c113828f02f2169c7bd84a50111016e02b809900c218ec5c1861100b5018631d837280b7016c1fc4057844e026414282a10c7612d4107833100c20a3c029822100ae0ad412d861118860bdc64f8fc503ce0c1403e814b013a03246d585c5039605ec38780e9053e04a401f80c506fe112212dc129050a0184110828f041e0a7c1ad822706fe05e4182832b0c0e07e43bd8a530f0e116a02bc2850c76089c198806100a60884147818306220a8c044829f06fe05443bd825b00ae0744621832a84b70a7c150876d0f520d2c1a4813b0c4e08e42e284e904c501860298331013210e412d806100c6335a12dc4390c760cc412d809917060a140bc85a7041e089c1dc817b03c6174c2e68183020e07442fd84730396102c6198a7888e7) (ReplayFast.packedGroup 6 0x13cc30881af0ad6165c2768d59038606347a941c985be00fc0fb8cc50bc906c60cf8221035605ea0aac9910c0626120a4ca170b4e3c2441990528187010c4e1882b0c221f246678fe7183a10043bc806521ea17441ed8b91129613dc0d880d30d9a04c2035c4f30ad20fc446c8c310906005a023c047050a051c0c18221053e0ee425e404980d62442023c1490186072419f8047039201247cf82f50b3e073450b85fd1602154c544839b1cd62dac31f8154809307240e68049068d079615289988393030c0e681c903ca088c0fa423f8f2a126c1f84223839a011c0a882098d82260a0fac1e500ce030c0e681c9135e285c452859f0bfa0734044857703ea1a5425584b113ca0cf42b484eb133210045b8882d06aa2404402876d0c7e190442c87a907de1414311834e83eb167c0e681df1f3d079606181cd03ca15ec0e4804716022daa0f2c0c3039a07247358047142e0e6c0e4859f0bfa2c045448b6b0aa618fc7cf8155942e2294044883303be1a5415f815506be0fbc1d741c99416284412788010eee3c744c840c381860526504831b12b9030e0a48347039a030c35f820913f1030e0e6814905ea0d1c152839b00ce12d44529029142e39ac14189c3175607240d08835107618fc3208a8901862b04232803f03e905260a481cd03ca0b82104c841151a093a0f2cb0102a2093c4c94149a05207340338283143602244cc82a5029226bc41689c30eda2a241e78a2f106a279459f8ac71296037c07e8217074505263318089079e27940bb8f3108e1045e252811680cf019c4e88067140a019c7158089094a07344ca8a13054a168439e8845143614e47b5406780ce0bd4104810705aa0524110819f00ce0aec2a0818305420e6c04484a500060a1419a829f06c21acc42588450f961ea43b2873702f6133c0c4806d03ca13e429284791dda04f413c8388841305240cf806704420aec2a08183028e000c14f83610d66212c3b88840829302f40a489d500ce2f6a0a4c06706ae019c0e68089094a052410482c318ad08260d08a1682930a941a340678292051c0338179033e083c1108089094a14e40018b18817f0db42a580bf15390526033814912aa1bc410489d50af607244e54209863225520a4c067011207342528e0f0292282429c857b04121cfc42586b306c2263a104c1cd054a263a0a4c0671b1208242bd8067039a022429c823f06321a7441a8a950446052211fc1cd0112282c18c823e8413019c50885fd017a019c7078089094a073434e81df90663c244cc40bd86320732033c0670442060c0cf80890a721294001829f06660d845c786b280cf02f404481cd0cc60c640ef89b11396275410489870c120a940a883cf0ef627147ce856909f611c44b784ed06fa019a0efc1cd0632022425281df141240a44cc879b1385077e0e6831903be0c6e4c7815105c320d4052869c83bf073418c81de8587054471b879883bf15ec052869d106a2c040ef8c5a817b02240e682c30442067c0bd8003053e14e405e8361154a1aca161c1cd0586272c4ea838b041215ec0e442c38112073425282c30af63bac17089411a822512170c539094a06ac592860b131d0b0e50490291296266418d80bd054a16e2134c4a51851030e0ef85a116022a2414885c1172e0b0c1f4835f0eae030a0fac76904d100f621983e908fa00f20c0c4b109660aac1fc82e105c607d40f880e503010fe61c283830a8a162477b83a687eb14d4298857f0f3d0f9e34e87f5107620cc25984b1149e28bc1f783a7043a151452043e19b12383c37143d182f202462d38090873312ac3fa415d8c1e26da037c4b109660e9c1cc829502ba01ba1e3c4a50fe90ee6306820e81a30cbc0d880d1026d0e36394875a871724e418d895486eb27742558e9481570aac252813f01c202d40554373906a0cae228869c860b12945eb416194fa28140b08a12846f12ac0d04141894a2a5425c84b718f61e2c0a083e1000d05062528a950f1631ec25c8387052a1cac0a0405586fe0a8c2528a890f0e1e2c61688d10f3201541a48387048a18bc11b823d09b10bc67448a0c822f16a408b879882bb15740ae42e796f616fa15ec9f912ea27dc3a4898c854f284c4be85a11e410a7623f82bc8523168432081dd0b7d09be57688848423129401f83c704f6084425b8c8908a609ba13dc3e707ba09be1b78270837308742d384a5081606e475a8ec50aca08920abc7050bfa16ec25285a104d6170425d84b702ae16840118295081a1cca135c3e506ee0e1c282853b047a339a11fc1df094a168434e81a1106a0a9c1548b01152a154c2e083770447129429d8fa08413273c2d089ca83ff141415986f8837712945f741b987ba10f42018732825f2fd40974193880e158c5e7418589563f2a0c0c4e905cd059e1828a21051d058638b88c480d306dc280806882bb157c1a1412d810a1f4a093c003008a04b411c8127100904b615082e7008a08943ac8cbf0bce181c208412790223fba091c19f1632083a064c16d007503160018285041e051c0cf83330f4200b204cc45d088d016e0c085e10bbe07fc33a405789f642040ae84fb1a5d000e0018052807301f464a87ef047e335a001c057013218ec02d80390192000c2b48dd901b61e5400e810509e21e54210816b089a0be2001c09900ae0324110828502f2)) (q (ReplayFast.packedGroup 6 0x6ac49a408d80ba005c7ce80738d82036202ec01705e9008629989c8802f07340238073002e008411081cb044e118c02e80b306ca0f5c14f81ef0c9e054487a877b011a0b94074817a8167118c04dc179050a022483a820e80bb072c11080890312026c3318fe7053e100402e409b81120a1423183d08043005c03981cd0112011c010809b13ca260425580b31422198c1b28fe703de2d4c200864f21ea02344a580bf90be0eaa059c08903ca285c2d389c30143180c1e7409b8042005c0398047013618441b283d701d6194c32781b521ea023412190b11fee003c24d8b390a9e3c3a046c6631fce1844117808c8137005c03981cd0136022418280b3112a282c4e689790a720a8c05f89bb0ff2183c41a8a6b02a2028432281408167022418280410c0a1a7441a883b106620f44138a4f085e0aa4151887112e202764b781b912d9026e0108577002e01cc0e680890082026c04e889513ba25e44dd8943054603a459f860f007e0f3c419883d0b5e16b4517842f15e609d41ba8119016608f204ec5a70c0a1a7441a883b10662b0442d8a4f085e02742558aaf104e2cc41518565126225b4063c40b03910276302869d107a2bcc6468833145e20ec5278835136625c449d821d05463e6c0fc87f5103200fc61682fd0966326c0ea86f481370084023801700e607345aa809b0222264204dc501045e0514034841b029a06dc02080890b4e18146aa83bf06a63db40328f5304aa04e435e8bfd0b0e0a342648f3d03de02c40df82c10ee61db45278a2f0e7a178c41484ab096612c423e888512e2262413b83a88083282c44c89df12f626f47e180410d39017604d8bce8043005c044804700422794255874713861d7c7774021839a05c434e86bf02b9005e03981cd0112011c555801700ba08841428003053e067c1b085390186031c010405d802e0734044809d018e01744ea8a171422270c25285a703be2c1a063c04701d607d202ec089039a005c04e85691e5e00cc02e80731556031c0a888350d3a181406e40c79322169c4c3815514d501764c989cf00ba243204ec01700e607345558089008e008404e89d5142e0f1c50840218c220d9401083b3026102760e68017013a01cc5558089018e1afc1e389c8818f1afc4fb409d8d7e27e200bc073039a2aac0448047002e027415d8221050a000c14f853306c2030c30887c907660c9c0e38db88187088435988450f52213440a829f044e0a840bc85a7019e098c07684b3096215141d3823903f60d3a02dc4610d7a003c32c816d00b5027600b809d008e270c50b80731302266445281cd15560224307869d1076216c0638a110cc6030a063c60f07cd005e0238569035e13cc79784eb0066005c3348461147202e42a786530c9500ce1818032813b011c0d886110f920ecc0e39077001d01ce1cd81cd01120b540398163060a027411082a10396118c1428003053e067c0a883610a721f543f684770d6605ec4258845089e050c3e5873f0eca156415d876b0b4e14945f48bcf18f60f3421380f10b0502760b18073071e073404480470292198c30883651b723f9c5819003040e15642ba907118422eec0c3818b05e60f6c1ea834703d60bb404e878d0162052c063890d17b50526044807302c60c140e68169142205244cc416981120c140d3814302d20a940d981ab139a1fd44e741b392861fd44a241699322261c63b89328287113c19481b70285058e039838f039a0224267839d036603ec1a38169054a28444ea8a17129627fc2d3816283670e3c1ce8569062505a61a386bf0c3d01ce1cd81cd0112011c0b481c300e6088415081790396118c1428003053e12ac2d383610e7a21143b686b30a6614f415d86c903662154232817a80e7011c0e68169038601cc4cc82a5011227942558a110fea285a0e1c047071e198c30883651b723f9c8018207206901ce02381cd02d202240d88577036601cc34e860512862cfc4dd4073906a20ec4198151149e10bc4c88985132624cc4c48155046219942558df500e506ce1c7850100d2106c83641b1839a069e0b885db0d3905c641a81511e9505a61c7808908c20e740d681690c76194c0a581a704420a8415d817908c60a1414f85330b4e05441b088050d6605c4425884d108a071c3b8873f102a1d941338a7b019e07540ed806e834f0e3c1ce81ad02d2194c0a5863b08c2133c04481a7114a27fc50889991296285c4e18df70b4e20d441d883303be2a243c58811149e033c0b881c704ce0fbc620806e835b0c5400e41a7871e133c1ce86bf067e0d1c49f89b702a220d46fb4169871e0e7420441418a722b2c468814106d61aca063c305114a259c4cc89e513aa285c4a58ae5054a34443e3873d06ba1d942d685af052a1362042c1b7065237cc0638085034d031e3088a91001e17cc7f3849b040e106434280f50ca6031c0d140f9808603e40d6816881f320ac3088a910a02317c0d986530f1a019412c868681971844280822f05ee310c1e580f501f2032c0d68dc482d3020c3088043209a1404308878d0386063c1b44131904a298a07dc18303620a7a02bc56b0106184427d81ad01f6015c0218131043205a42cb41c38c22070c2cb41f5835e18443e4800f1ff2402455c8201184106be30887c9105606bc548800f0512296c2f9829917be08bc1219042835f) (q (ReplayFast.packedGroup 6 0x403c54a842f01620c143d2847a8037009400d82970bfa0d4200dc02506a200942bd808d012a022434e883510662c0454a8acb0096082436089a5126a267469b8af700350256512808d004a0bd4707857b0112025405f8b010196082415586c118d61e6204acacb152a2c042bd80891f3a0c143cc820905621b044d2899d1a6e361477987a5012a1aca069cdf502ad023634e8835106610bc41d8a4f10b62b04408808d004a0bd42bb8e0f0af6022402483370d8224d44cf899b019e031e33280c6811b1a7401282f5014620d4580804b01a21b0404640d1802e028c28085691bca13ac7898aea81870aac11a40a3802e035480780a304be36aa05ec969131226142558092809315a42798ac709d603dc86c818d082e3d540b58048804b362400b80251c1e022405e8991139a0cfc25281bd185225e205ec69d0af6009405e80171c1e20cc41d8a4f106a2c040258089037a02fc5398a2f0186032c15583e1094a12cc4e78f2713623e6c0eb83850495032e4b78b2f12d9030e4c98987005a261204ec017085e06f40448033060a010439e881d01860aac159809c818725a404989848067005c19781b7216200ca05fc98f12ee2ec44e540bd804a383c2bd80890d3a20d44198b011596012c1ab86bf068e361453989c907ca0fb40ee8539094a0dbc6f68270804b005c0128a0b14022644044833f037a25e4155801d046e277200ec4f3003900966c480250d39007600b8c95037a078c2b48ac7024a0dc414d80ff047600746b680151ca220ba059c017065e002203fc017071e218c56a80f3020a11844924025802e362435f8e0f0af6022441a883b10662c045658811149e28bc21780b303c606f405e80bf00fe36141ed80c3075212ac2d2873d05560acc498897b010a37d406788fd0a5a19941a18ded0049030e00b81bd03c615a427980f709d6132c0968d54817f005c0de81e31b122c0402588110736383c044837d01ee3fc405f804100ee29cc15580cf07c204bc2a284b303ae0e9a05fc089126225ec4b88df5019e19941c440bd802e06f40f1896912662d8c0fc86590bc6100405e837d1aaa4254279906a817b022423886bd1312156437540b3906a2c040258833145e20ec527881101120d5c4c689f914e6033c0eb81d1012e35e44ba82bd17ca12cc2588276812f005c191838f10c6403c0f78a6f1c4a19645b780f31171021603a8cf11cdd01de4b689b300aa24da039c293049a08b2035c26f110101a6368801680cf005c1918b9901a2194c3a285cd07e604ca02ec6050c1e26ea01cc01709e6325466b80630e8a0dc40f48653053642b413282131c8200e43809081098a28e41b3859680af005c19784f70ce5015615580e90d3a20d441d88330f32293c517842f095e12b452288ab04ea0e140fe81c10932177c26f865b0539006e25285390f4a169405a801a80a30ad400bc051002e0c3a028c01700a6042c18c80171436005c4ca810b02a20dca023c56909e605dc27590e1001e29847964017802e011c02a8272808f005c0238eeb0886060a023c017020e011c02b82fb010a06dc0338df30a0201a4021813700a2034c548800f00ca126c14d804d0b3a2d7c1e1405785ea005c083804705f60154110818305760c5c0bd8089071e113c299828500060a7c1b086b30eb6212c80187fb0bf61844778814680ab02f400b4047802e07341758047039a005c08381430632110a023c2f5002e041c0e6808906320c5c110846302f20aec1428003053e05ec29985a706c2133c35981cb1a1e212a00bc1cd008e005c02a8221051e01ac1b281ef00ae025c14f81510ef62ed4078822680af011c03586110cc6015400b80890f92015c17a847101f6296c0c68ac680af011c03586110f92198c7f386cd00ba2b1c238805714b501ae02a8221002e0c440018285039a118c150808902f2169c03581cb09561cf439f88450eda204c00586b3057e0b0406782f50a5a14f429f80b1041e102c264850108d62e6c0bd80e70a2218c431b865d048a1b62035c055050a088400b831100060734231808900e60bd42b4806b01863c4c29c80ed033d01ae044801700aa01cc17a806b01f501ce02a8221002e0c441478003050a0734231808900ba3e7414f8227018605441bf85390ef62d043f9819e80ab005c044804700ba01dc05986630c220d947f381ef080201cc4f284ab00aa252c07c80bf130101560e6801700ba01dc0598073135e26641aa8a1713ca2294023836503de022406580f113aa260473988a3058a01543bd40f98cc62c0c16b83b7072e0592039c04700e603c63318fe70c22037658183b720161e52065c04701960a0407c40b380ee073404480b313ca285c0f283991421024e30180928167073400b807701121b041a88337133e260c4cd85a7054a0282046c9a7133e25ac4cd8605029d01de02e8017039a011c04689af03ca26641aa80b30cc618441b287c908e207bc16d807706060634451894b158e1dec7d489d4816707340468a17011228442d380b313aa12940ef8b07138502ce0468a1100ba266450b8569002e2b1c279806b09d6270c06f89810802180c21b408d80ba005c0e68089008e0234331861106ca1f2423882db031a0c0c56380b2811b01742b48017039a022404680dd1e2602cc076c569042903760e6808900d602ce360899d1306) (ReplayFast.packedGroup 6 0x37b204ec6631b722ff42c68ebc8133029426484c701620f6c462809793720e4c4a0409586ae27e44ba818513b1024e4c98d49131d008629c802081030acc0d040779f8a005a025c0170cc60c8c56a8b6f1b36063c7f58be0800f001c0258a1a80ab04ec29d835902b1012e003838100ee0154003804b10421a7441a8833107a10bc5798c8d002e0224506899513a2251c4df84a501022784749848b1db5020600b89d10112284c03a897d06461874431404b800e012c1fd8055011228344ca89d112fa26fc2528b0705560bc441a4077800e0e0400380a900aa01dc00380a900aa02245028a0d132a27444be859f04d101de00b808906460e3c1fe8e2b07760d4c4e885390d3a2b6c3594055800e01541c040739d3e005a02ac0170096001c5068605009e26fc4a3869d106620f45178af300aa0c8c1c78ad507fa037c5908195007e046a02ac04f141a26544be8947055607e418388ab0fe62782027c0170a02035419781b71bfd012e00382ee8083005c19780d5059e07a44768da3193e0fdc080402590c62b5400b80d5162238ea003c089000e28444cc8a170b4e01044d7804b0aee1814012894b1386013c02a8f911e561dfc527804880ab252c4e1803f142218142bb89af142e022402d89e51dc6057c32c865d0cb601543d6857d02fe1f743324055811227942558a111dc6252c4e18605142e169c53b842f0bc639d45c281ef03e6156406f837b05f20f143ca84230936123c04c81e101b5013e01f86050b4e22944ea8b3f094a20d441d8833152a2044560885b149e084410e804f04660a4c0398fef026a18dc2ee843d08660dbc24b4025800e012c0208a11142e169c4cc808900aa01dc4c08f2b055603440124077802e270c30288a5011209b47ce89d513ca009434e82b3107620cc41e8a4f085e06e202ac0071422012c02089af142e169c4cc808900aa26047bd84a50956275406889e480ab28243028a17114a02240518f9d13aa27947cf8025106a20ec41e82b105662c0454a878b149e034a025c2f50083005c0038a11142e169c4cc8089008206f44c082ab0096252c02a89c32022009401c89e480ab005c30281bd13020aac025894b142e169c452808900aa279400e80248097005c50b808903c60092020c39b000e284450b899913fe270c02080771296012c0408980811f35a46fa86dc811b157c0cc408183f200fc301869d05fa20ec4198ac110b6293c51781351ad237d40478be480972844301804a80ef270c3018a170b4e02240358981055607e4012805713ca12ac2ad8a9280d7005c50b85a70112218c56a84cf03de037c4f28ee3214501064ff8603142e169c4cc88a50112282434e8835107620cc41f8a95149e28bc2178429043a35744f2807f016626044a582ab104e30b425980410a8a0e9c0eb845880830aac5f282e301ca0702012c3c713a9006e00b832310c629bc1068113012e2d1a003c01b000e18141a8401b8082006c00382f50aee02241a8869d106610bc41d8a4f10b61b044d4899f133624d46fa840b1546199416f401b802e0104003801b004a15a403584f309d6016c64a8f130ca6096c66b406b800e0104044820906a21a7441e8af3191a20d45658a9510660cdc36085a7133a34dc4cd8935094a12e404a84b680b708fc0d64041800e01ac02d804106a2043c04485a7017a1a7441d8833149e28bc2178e8b1d8612ac2058aa3165602840498b8507fe159415985b080b701ac012800701a208241a880890d3a20cc5178f3b00b6169c25280c30e7901ae00b8025000e006c044826d1f3a08241a8869d106a2a540358833085e20ec527883d060a016c3608337133e266c41382b30371016e360899c8057005c192802b00f5009617a800780ba005c00d839b0112001c44a8991141600944a1805b0aee06f44bc82ab13762cfc01f8835106620f4517842f15e601d44e6803913ba226c1ba80e90cca0e0c2b1808080eb2b2c54a8539094a234404f865480b7001c19f4025802e0cbc19f81b7017242c41e08d7d1fee2ff409090b30cf61732003c0170736022401280750aee06f400380410d3a169c41d8833107a02f4560885b149e28bc2178af3191a01dc10e805b011a01547cd83a9070a07e401f86de811b031c4b8405b9262134c49d4007802e01d40de80250036022401c85691e5e1a7441a883b106620f454a8acb1582293c5178af3191a001c046809d055602ac2d38827094a12cc4d88f2706fa016a055c2ab152a26f44e781f90a72129425c80ab0a92045c17e81350176091c145409d92de25ec4b68539094a12dc25c85a7012b0f7405d836f012a09ea046c939094a0232003c78b152a25a44c98933130a261c2d381f90a72129425b84b90952152417e813511a202ec1238006812b064457b408d92620aac0d94075804a012c1cd869d107620cc41e8ac1149e28bc57986bf068e03044fc8d79136e24fc1558f9b007e290417e8135043a326c36e404b802e0c8c1c7886300fe29bc0f788b90d3a2dbc41d8659149e20a2012c017004a06f40f1803300821a742d38835107620cc41e8a95149e01ac04e4025802e0cbc00d8089004a012c339805700ea010434e85a7106a02f4155879909560cea025c0890d3a20d435f89c9094a0af2012c017065e022443184cf089e156441c869d041a044c41a88331b52)))) (q (q (ReplayFast.packedGroup 6 0x346415982dd056207dc1c3823d003d004e00080130043005c01382ef002e009c01e802b0112010401080a710c6010c227864d0ab220e408985d307b61afc19d833f139226dc20582b88083005c01e800105f6035404b8da900820c340604041802e015c06a8ad510c6029c02080f507ee024c22e83d90bda08340438424807b005c0448001007a28240288ad5004e009406f80fd13fe279462c87d5152a10a44e1403d802e0004027803d004e3aec05480890a72129405280cd061a25dc4bd83eb162a231201ec00100260bbc00b8ad501fa218c1c7804f0112000417d844f019a156441c803d040e38ec058811f0d7e0ef44e48353087d00f600b8089060a218c010800105f6044c1a38e1f05960cfc35f83570676112c1a9803d1391013e02780250002004e35f8012804b009400b40098012005a05cc31f133902ae18f89aa81530c344b640a7802e1d1402f8da2814313cc66b409d8642251a04cc31f134d021618f89ae81070c844a54051861a260200fc051152a1e2c3cc8b2719ce0acc158801e80b31f1c54a82dd0e79011e2d3840b01be03d476d8d191fb60f143ea81f703e60acc39181d8807b167c359843f109621143fd87510eca169447e8d85014e19fa009c30d12e9001e190893e8003004c50d8089002600f44f284ab000e266433189c300b226bc17a800106ca18447f381ef080200a445187810ebe2f3c2ac8f130d7a107c00c8de28053198c58183b7072e0ba40b2400180a2005c50b8089095622942eb8a09205218241e7869d05660aac1588835106620f44c08b010f0e20442178af3005216fc59785bd032607440ee89d507d20f7c8078505004611544a583590336207c01f8047023600041a640599386183c02c808186ca019c103807480b3285c504869d1f9620cc4c0842f00b100f60098a1b002e001c00989990cc6270c01e89af05ea00bc238808106ca18447f3828721d2040c0984081805e26041558089141240a4304869d106a20cc3cc8a2f094a085c3f989d4807b014400980071386285c0448999114a0e6c03f8035130201d430789ff0556282481481a10d3a129441a883b106620f44ea8b010f162044560885b145e2bcc0598291129600fc1fa818108761574249803d188901d600b861100ce2d4c7c181e70ca6193438a4059802e0c8c1c78ad51b72366c06f8058808f0d14319827918ea1982009c0070026011c1c082f50d8218443318fe701b200bc06e404d80a218ec0148b52808f001c0408047010a26545098089113a274429c8083009a0d4c359884b106e0caa026c01713a222740448451009a1a744be8835152a01d43d28947016235ca041c05101121294014808312fa191415584510d3a20d43c588d1185a1e64282862480eb26fc509807513a1011e0408013000e114404280970d3a20f45798833085e28bc41a8acb011215dc1cd8099132a011c026809f137e251c4f0897d007e1bac07486650556158c13a811b056e1cec0b7404d809a005a04cc0510026021404b80070102114434e883d15e63234419842f145e02244ca8047005226fc5098947010627844be8645007e1bac07484ab0556046408d84dd144e09d40a9817c812f005c19785010ce5024e00b84cd0992172c536408581020bba041c6431425020600b8007002618440408f8300cd020600b80070026184403b882b1b3e019406b8d6100cf005c308836500960202021c0170646010c3088067071a1f2416c40818416020c1d9823b1571004e0098089014a15ec19b86c1130621e44cd89a50b421a7452b883503ba075c5808acb118a23541ef809f0516008c2748080805f198c18440138af6004c01789bf140a27441f58160805f005c00980890af6001c052802f037a021434e883510662c0454a8acb145e10bc44f8035060a024c29c81970d6602c41a982d1059a07441978c5b012e26e44a0807512ed024e4e789cb1f9625ba01ac01701d606f4331856908e200cc79783a1001e005420e8034810b02242bd8985130e263c34e85390dc900be2bd869d0d7e0d5c41a89c913f226dc2d08f0a8027005c0448007002629f401780470d3a20d44ca8a0513c212ac153804d86460e3c43183c9110d00be1778013802e15ec0038663014a028434e883510662b2c217802f03c606f4075823b0126004c3598353010a35642a7829b009a09846bf82cb0982026435c8e50813330dc6dc409792f60aac0544085802e03ac11d81bd03c6029434e883d15e620cc2178a2f106a2c042bd8085055602a404c809d0d7216640ca83b1059a0b2c05881d11a92025a009c01701d608ec0de81e3014a15ec34e88351602227c41e8af3106610bc5178787011214b43578085055602a46168013013202741be839117ca0d2c1a4800f027e04f40e2846f0d5102662ce81950131004e00b80eb0476004c35c81a48027005c6cf80eb0476198c6dc8bfd10e6004c234858d099a0b1c85840a9811225144ef8f390dd602561be85591b71024e052869d107a2bcc41a8b01011215ec4c289891326263c0498969126612ac2d088c51ca600fc0d088d507be046c08c82af02a6008a017c0170d7e022419d8347005e02542458be881431afc05280890af601fc00e80c106ae0d1c44689f9136e168434e8a5703ae3f2c41a81dd096612c45808acb06f22354138809f8a7e) (q (ReplayFast.packedGroup 6 0xd6c25585a70006209c35982b3056214b401b83db099a010c32985d3002e02fc00f8af500fa12742208cdb0ade166201bc001081612ac21887ad0f6a10bc0bf8b2b008a14441e940338002006c0e5800f028e00cc0008089033e0a3c0bc828500060a7c06080c30c0214e425585a706b61acc425884d108a1fec403873f04a21d942d288c50b7637d4159826a80670304000801d02f6022400d81cb002615dc007828f02f20a14001829f06b600cc3598acb07c6083a019c00101820a7c009801d02f6051c044801b039612ac2bb8003050a05e429f853d0c02083c1f18b01104e352446282b307be008a00ec0010182022400d81cb0956004c007828f02f20a142d380030146098c14f884506b61acc2968072803700040608013001e0a3c0bc82850b4e000c044829f06b6006c0cf800b094a14e4425884d108a21443e5871f02ea20543b282631f3a05ec107843f19720c7401f860700aa152405a83dd003a04f40b98524803b030c06785a70076089432e88430455006e00e80130ad2003c05084f30036016c02f864f09d63c4c12d401d818200040bc80030112051c00e819f094a14e4063401d8002004c14f800f051e05e414285a7158e037c00d820f00b617fc11388b10092294410b401b8026003c068401385ea003e000800f013204a4000800f0132089c009809b0395004e000800f0132089c00d839b02f20a142d38089007200cc14f8129033e083c0bd8203094a0074185803f0e3a1dec39f8385027a05cc07287a2801f000400d85b30736000c1428089001e004c01b80010182030c113819f039612ac0c482bb0a6605e42d3829f0252098c7428b491d063dc439f82ad1f4a21143f5840f072a1f8c077809f0d66160c05b86ce806f00040078089039612ac0c48179050a169c052820f03de0cb2009c001001e009c00d828502f2004c094808900020242009c0470025009e41c8f2e801f000406080c301120aec2998179050a169c001807f053e04a4013819f094a098c39f8031108a1f8c4098461013e1acc1b1845f1e5e1af400786590191009e0008179003601fc11381f9053e022415d839b050a000c02b817b041e0c2c046802715961e2c40880010182030c0bc80cf044e07e414f830b011a14cc2d3801d013e1acc01d83630cba1a0c180806e804f00fc303830b03f21d343d7880500c2023c114401d8002030c01f81790c0e089c18581f902520a7c2d38263004e3ebc5668fbb0e9603841c1865b0cea018411481d30b11006e060800102f2000c044801d0036067c29c8078804f0004113829f0252344c455401b8002006c04c8227011200740e584ab02f202a40bd86d7041d006e000801d028e05e414285a70036067c30080010182030c0c481cb00060a14044829f001a011c027802701be00da00dc001003a051c0bc82850b4e180400d800d8182000404482bb0a66072c255800302521cfc63487e303ba075c1cf800d00d9006e0008179028e180400e818903960a14044804f004a006c06f880b0ebe2fa200ec0c10002030c0a3839b02f20a142d38003011201fc14f801d033e129429c82630f8e211404f86b306c602cc2bb86c9037609fc42a40b38182030c000829f011200740cf8539000605e414285a700fe129413188450d660d8c094873f0fc6089c0a382bb0062117c35e86010cb22b3200ec01d000202cc0bd807f0252089c14f84d1028e05e414285a70006022415d820f0bfe04540fc830b011a00c406984b30962035432c86e114a6033440240d588c23eac35e8299038d034e00080c1018605e411381f9028e17fc094829f0b4e28c41318c69159a3ebc1f4884503ba196c2a2809f04fd03361c18811019e049a065c3530055031e00081228187000415040c180020882034c04300d1028627980970141005e8158016817f1c0400b40bd8f26005a05cc0f3002d02ae08680168153078c00b40a79ac2005a052c863002d00460088016813b097400b4099837a005a03ec07d002d025e64a801681273d8400b40859afe005a041c249002d0016002801680f73d8c00b4075876a005a035ce41002d01766cf801680b3379400b4051905e005a027cad5002d011e19180168087035c00b404181aa005a01ec2c7002d00ae168801680430b3c00b401f8592005a003c32f002d000600080070256001c00080ab00021a6c00b8001000e008417d801f144200ac6c68089010a02e429c84a5021e0824360833705ea21e44cd80f10132102c2d380590f4a15240588da9059a393457a835303a2037c02384dd1a32191411987d504361cba015c07b002d007e0008007010a288404482fb019a008405c801f1f3a363405282090d820cdc43c89a51336168437780278a72129404f86b306a60d8c01582b30562009c1bb8c3f0fc500ae00b8c690e7a07443e38f0705a5009e1b182b305620d0414a8da0804300040038a2101460bd200fc00705e9004e00b886311da1d14329882b07ee06a2003c0170002004c4748007037a0272003c0010026020c35f80068027005c000803d0026014401389c30c1e0bbc00b802b17762b54227806b107240645088feb1fcd004e00080210e9e004c0db80010082008475d80a9011214e42528339007a043c17d803300ea0174186887112e225ec4bc85a7081601643d284b701620f740d180df08d6) (ReplayFast.packedGroup 5 0xc3318089000e0aec00685330022212c359803106a636e40e3857305320814041801709c61322008c0010182001c0bd83350012083c01f814707720aec113830b00060a143fd871f002216fc46288d501620f7c08c811d01c206740114013800200241138335001e198c044800702f6004c14788b100360a7c094837f00e2072c2798ac708e23d5c055401b818200040098109051d004e0008009044e0cd4044800702f6003c094830b0026006601a81cb095601c404a808a80270004060800702f60024113800f061604a419a80030cc602240a382bb0a6600341dc820f007e004c6e181ef1bc6082c13e8db9002e00444008a470dd2213411486b303a2032a00bc04311ba0f0401e83be80270304000800701120cd4004800f0252003415d8533000601f40558011148e2134359803106a636e401584e503da3d4c0ad80ae8023000419a800f028e0ee400182850cc616fc46281d107b601ac03a8ba309990036000822702f6072c0c4821e8013003c3318007001200340098019040e1b2c6d6841f010e00440e7824104ae094c345401380020304044800d039612ac14f800700120a3c1ad833500060a140bd8147063a083c01f860d00260f1400b80b10036038c00e801f0d66212c3fd871f11aa04740cd8022803f030429f853d00450076060831d1a920b9c3ff83a50ea9005e009800700120bd40078663002e356404980850d16161c24d80ac80370304061860d007e0c7408c871d0e421c6c5808acb04a216fc46a809f03ae07fc011401780a213341ea85f9194e0ba45fe4013800e002417a800f0cc601f40558013013a3594049808505fd004e0318e3103da00aa006c0070012003c01782f48013003c3318b6f0172013c0528047031e081c66d807a800f000406080c3066a000c0448007051e051c007829f06b60024051820f044e04a41bf81670c1a00340e58405095607c4634873f146207743c4884b08260f7c282834a801b14042b480bd00b213ac2a6908480130bd4003c0010082051c00780a9000e00943318009066a009c00685fb0be62094010400f800205e404482850006003c00d81cb0026005c0bd829f0182030c000819f0a7212ac14785a706b6002c21f884b109a211442880bb016a1f2c3a8873f102a10ac0bf8aa30562197422b8045046610f431b4017800203040878013033e022400d81cb0956003c1478179050a169c001829f06b6083c303800b10962b2c16e873e802700040098227041e022400d81cb095605e400e86d702f5004e00080c1002600cc14280a302f602240bc820f0036072c007828f0aee0a7c0af83e31596197432d803f0c0e))) (q (ReplayFast.packedGroup 3 0xa3c004833319721f2c425800b06b60a7a002c0c10002001c0cf80890a7212940a3800f008e0024107800d10961acc1a9804b066a17ec002400d8f9603040008007033e022429c8333197100260008330800f000400780070c2220ac03b806900ca0024147800d014235640e580890956198c1b28fe7053e00a41138dab012e13340bd8fb5075a1564789400d85ea0026007800710561844034805d014e019a003c001001e001c0bd80890cc60cd4004822700260c2c006828f05ea0a7c094837f00e2072c5638471031a0052006c001000e05ec0048227001e0c2c19a80890252006406080010012003c0948013066a) (q (ReplayFast.packedGroup 2 0xc7f38009000a0d94308802f0051002617a8005801e0204001c0c10002001c0cf8089094a0014004828f00060cd414f812906b63494005400981820004003819f011214e400480c5039500260078035000200240448147000e067c15d820f14861f34523802d050900160608001000e067c0448539000a) (ReplayFast.packedGroup 1 0x30002014a001c0c10002003c0038003000a0a3c026836503de0a7c1ad800b10961df4004822702ce2ed2004c00f0cc6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458786 : (runProg 6 (evenMask 217) (s2458786,get4 s2458786 0) p2458786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1602 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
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
  intro h20 h44 h56 h58 h59 h64 h84 h100 h122 h125 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u126 := (R u127 (R u125 (R u121 Z3132 121) 125) 127)
  have u117 := (R u127 (R u125 (R u121 Z3142 121) 125) 127)
  have u109 := (R u127 (R u125 (R u121 Z3143 121) 125) 127)
  have u93 := (R u127 (R u125 (R u121 Z3144 121) 125) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3783,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z924,Z4147,Z924,Z924⟩,Z1746,(R u20 Z2651 20)⟩,⟨⟨(R u71 Z310 71),Z3917,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1146 71),Z1979,Z2898⟩,⟨⟨Z513,Z3990,Z513,Z513⟩,Z1378,Z2262,Z3386⟩,⟨⟨(R u71 Z714 71),(R Z4075 u126 126),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1537,(R u64 Z2455 64),Z3578⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3825,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u20 Z965 20),(R Z1795 u100 100),Z2703⟩,⟨⟨(R u1 Z373 1),Z3933,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1214 u84 84),(R Z2060 u100 100),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z556,(R Z4006 u117 117),Z556,Z556⟩,(R u20 Z1395 20),Z2294,Z3436⟩,⟨⟨Z760,(R Z4093 u109 109),Z760,Z760⟩,(R u64 Z1602 64),(R u57 Z2493 57),Z3633⟩⟩,⟨⟨⟨Z163,Z3866,Z163,Z163⟩,(R (R (R Z1054 u69 69) u93 93) u117 117),(R Z1875 u5 5),Z2760⟩,⟨⟨Z442,Z3954,Z442,Z442⟩,(R Z1292 u58 58),Z2156,(R u64 Z3277 64)⟩,⟨⟨(R Z601 u5 5),Z4025,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1434,Z2341,Z3486⟩,⟨⟨(R u1 Z798 1),(R Z4110 u100 100),(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1638 u128 128),(R Z2565 u58 58),Z3689⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3899,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1102 70),(R u70 Z1944 70),(R (R Z2831 u56 56) u63 63)⟩,⟨⟨Z477,(R Z3970 u117 117),Z477,Z477⟩,(R Z1344 u59 59),(R Z2196 u59 59),Z3331⟩,⟨⟨(R u70 Z670 70),(R Z4058 u117 117),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1488,Z2389,Z3531⟩,⟨⟨Z863,(R Z4128 u56 56),Z863,Z863⟩,Z1698,(R Z2616 u59 59),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3789,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z942,(R Z4151 u126 126),Z942,Z942⟩,Z1752,Z2661⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3921 u109 109),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1155 71),(R u71 Z2002 71),Z2908⟩,⟨⟨Z522,Z3994,Z522,Z522⟩,Z1382,(R Z2271 u100 100),Z3403⟩,⟨⟨(R u71 Z726 71),(R Z4080 u93 93),(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1559 u63 63),Z2465,Z3593⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3837,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u20 Z975 20),Z1802,Z2710⟩,⟨⟨(R u1 Z382 1),Z3939,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u57 Z1226 57),(R u57 Z2074 57),(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z563,Z4010,Z563,Z563⟩,Z1407,(R Z2301 u61 61),Z3443⟩,⟨⟨Z769,(R Z4097 u117 117),Z769,Z769⟩,Z1614,(R u57 Z2502 57),Z3647⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3875,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1073 6),(R (R (R Z1904 u69 69) u109 109) u117 117),Z2771⟩,⟨⟨Z450,Z3958,Z450,Z450⟩,Z1309,(R (R Z2166 u105 105) u122 122),(R u64 (R (R Z3289 u56 56) u63 63) 64)⟩,⟨⟨(R (R (R Z631 u69 69) u93 93) u109 109),Z4029,(R (R (R Z631 u69 69) u93 93) u109 109),(R (R (R Z631 u69 69) u93 93) u109 109)⟩,(R Z1450 u61 61),Z2346,Z3503⟩,⟨⟨Z814,Z4115,Z814,Z814⟩,(R u1 Z1647 1),Z2580,Z3708⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3903,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1116 7),(R u70 Z1950 70),(R u127 Z2840 127)⟩,⟨⟨Z484,Z3974,Z484,Z484⟩,Z1353,Z2214,Z3339⟩,⟨⟨(R u70 Z677 70),(R Z4063 u93 93),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1494,(R u127 Z2414 127),Z3546⟩,⟨⟨Z889,(R Z4133 u109 109),Z889,Z889⟩,Z1705,Z2626,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3803,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z949 u84 84),(R Z4156 u126 126),(R Z949 u84 84),(R Z949 u84 84)⟩,Z1768,Z2674⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3925,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u20 Z1168 20),Z2011,(R u57 Z2926 57)⟩,⟨⟨Z529,(R Z3998 u109 109),Z529,Z529⟩,(R u20 Z1386 20),Z2278,Z3417⟩,⟨⟨(R u71 Z732 71),(R Z4084 u93 93),(R u71 Z732 71),(R u71 Z732 71)⟩,(R u127 Z1569 127),Z2472,Z3609⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3854,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1011,(R Z1823 u44 44),(R Z2721 u61 61)⟩,⟨⟨Z421,Z3944,Z421,Z421⟩,(R u57 Z1234 57),(R u57 Z2081 57),Z3178⟩,⟨⟨Z575,Z4017,Z575,Z575⟩,Z1414,Z2331,Z3462⟩,⟨⟨Z777,(R Z4102 u100 100),Z777,Z777⟩,Z1619,Z2511,Z3656⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3879,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1079,(R u6 Z1918 6),(R (R Z2800 u117 117) u126 126)⟩,⟨⟨Z459,(R Z3962 u109 109),Z459,Z459⟩,(R (R Z1320 u89 89) u122 122),Z2170,Z3320⟩,⟨⟨(R u6 Z642 6),Z4050,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1454 u61 61),(R (R Z2376 u109 109) u126 126),Z3512⟩,⟨⟨Z845,(R Z4119 u56 56),Z845,Z845⟩,(R u1 Z1659 1),(R (R Z2591 u113 113) u122 122),Z3715⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3909,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1124 7),(R u7 Z1965 7),(R Z2855 u117 117)⟩,⟨⟨Z495,Z3980,Z495,Z495⟩,(R (R Z1370 u89 89) u123 123),(R (R Z2222 u105 105) u123 123),Z3373⟩,⟨⟨(R u7 Z694 7),Z4067,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1518,(R u127 Z2425 127),Z3566⟩,⟨⟨(R u20 Z900 20),(R Z4137 u109 109),(R u20 Z900 20),(R u20 Z900 20)⟩,Z1718,(R (R Z2641 u113 113) u123 123),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3810,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z955 20),(R Z4162 u56 56),(R u20 Z955 20),(R u20 Z955 20)⟩,Z1784,(R (R Z2696 u84 84) u100 100)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3929 u117 117),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1198,Z2040,Z3052⟩,⟨⟨(R Z551 u44 44),Z4002,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u20 Z1390 20),Z2285,Z3427⟩,⟨⟨Z746,(R (R Z4088 u93 93) u126 126),Z746,Z746⟩,(R Z1581 u93 93),(R Z2485 u128 128),Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3861,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1022,Z1860,(R Z2726 u61 61)⟩,⟨⟨Z433,Z3950,Z433,Z433⟩,Z1275,(R (R Z2140 u44 44) u58 58),(R u127 (R u125 Z3253 125) 127)⟩,⟨⟨Z580,Z4021,Z580,Z580⟩,(R Z1423 u84 84),Z2335,Z3470⟩,⟨⟨Z786,(R Z4106 u100 100),Z786,Z786⟩,Z1630,Z2557,Z3665⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3895,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1095 70),Z1926,Z2806⟩,⟨⟨Z468,Z3966,Z468,Z468⟩,Z1330,(R Z2192 u44 44),Z3324⟩,⟨⟨Z656,(R Z4054 u109 109),Z656,Z656⟩,Z1484,Z2382,Z3519⟩,⟨⟨Z854,Z4124,Z854,Z854⟩,(R (R Z1687 u105 105) u113 113),Z2597,Z3721⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3913,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1130 7),(R u7 Z1974 7),Z2891⟩,⟨⟨Z506,Z3986,Z506,Z506⟩,(R (R Z1374 u89 89) u123 123),Z2255,Z3380⟩,⟨⟨(R u7 Z703 7),Z4071,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1531 u93 93) u126 126),(R u64 Z2443 64),Z3572⟩,⟨⟨(R u20 Z907 20),(R Z4142 u117 117),(R u20 Z907 20),(R u20 Z907 20)⟩,(R Z1741 u100 100),(R (R Z2646 u113 113) u123 123),Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3784,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z935,(R Z4148 u117 117),Z935,Z935⟩,Z1748,Z2655⟩,⟨⟨(R u71 Z311 71),Z3918,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1148 71),(R u71 Z1991 71),Z2901⟩,⟨⟨Z516,(R Z3991 u100 100),Z516,Z516⟩,Z1379,Z2265,Z3388⟩,⟨⟨(R u71 Z717 71),(R Z4077 u93 93),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1545,(R Z2457 u44 44),Z3579⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3830,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u20 Z972 20),(R Z1796 u100 100),Z2704⟩,⟨⟨(R u1 Z376 1),Z3934,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 Z1220 57),(R u57 Z2067 57),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨Z557,(R Z4007 u56 56),Z557,Z557⟩,Z1402,(R Z2297 u61 61),Z3437⟩,⟨⟨Z761,Z4094,Z761,Z761⟩,(R u64 Z1603 64),(R u57 Z2496 57),Z3641⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3868,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,(R (R (R Z1055 u69 69) u93 93) u117 117),Z1879,Z2761⟩,⟨⟨Z443,(R Z3955 u100 100),Z443,Z443⟩,(R Z1293 u58 58),Z2158,(R u64 Z3280 64)⟩,⟨⟨(R Z602 u5 5),Z4026,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1436,Z2342,Z3488⟩,⟨⟨(R u1 Z802 1),(R (R Z4111 u100 100) u126 126),(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1639 u128 128),(R Z2566 u58 58),Z3690⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3900,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1103 70),(R u70 Z1946 70),(R u127 Z2837 127)⟩,⟨⟨Z478,(R Z3971 u56 56),Z478,Z478⟩,(R Z1345 u59 59),Z2201,Z3333⟩,⟨⟨(R u70 Z673 70),(R Z4059 u56 56),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1490,Z2393,Z3539⟩,⟨⟨Z870,Z4129,Z870,Z870⟩,Z1699,(R Z2618 u59 59),Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3791,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z945 u84 84),(R Z4153 u117 117),(R Z945 u84 84),(R Z945 u84 84)⟩,Z1754,(R u20 Z2662 20)⟩,⟨⟨Z315,(R Z3922 u109 109),Z315,Z315⟩,(R u71 Z1156 71),(R u71 Z2003 71),(R Z2909 u128 128)⟩,⟨⟨Z524,Z3995,Z524,Z524⟩,(R u20 Z1383 20),Z2272,Z3408⟩,⟨⟨(R u71 Z727 71),(R (R Z4081 u93 93) u109 109),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1565,Z2466,Z3596⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3839,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u20 Z976 20),Z1803,Z2713⟩,⟨⟨Z391,Z3940,Z391,Z391⟩,(R u57 Z1229 57),(R u57 Z2076 57),(R u64 Z3172 64)⟩,⟨⟨Z566,(R Z4011 u126 126),Z566,Z566⟩,Z1408,(R Z2302 u61 61),Z3445⟩,⟨⟨Z771,(R Z4098 u56 56),Z771,Z771⟩,Z1615,(R u57 Z2503 57),Z3651⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3876,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u6 Z1074 6),Z1905,(R Z2776 u56 56)⟩,⟨⟨Z451,Z3959,Z451,Z451⟩,(R (R Z1317 u89 89) u122 122),(R (R Z2167 u105 105) u122 122),Z3317⟩,⟨⟨Z633,(R Z4030 u126 126),Z633,Z633⟩,(R Z1451 u61 61),Z2348,Z3508⟩,⟨⟨(R u65 Z821 65),Z4116,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u1 Z1649 1),Z2583,Z3710⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3904,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1118 7),(R u70 Z1951 70),(R u127 Z2841 127)⟩,⟨⟨Z486,(R Z3975 u126 126),Z486,Z486⟩,Z1354,(R (R Z2217 u105 105) u123 123),Z3341⟩,⟨⟨(R u70 Z679 70),Z4064,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1499,Z2415,Z3548⟩,⟨⟨(R Z892 u84 84),(R Z4134 u109 109),(R Z892 u84 84),(R Z892 u84 84)⟩,Z1707,Z2627,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3805,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z950,(R (R Z4158 u56 56) u117 117),Z950,Z950⟩,Z1769,Z2675⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3926,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u20 Z1174 20),Z2016,(R u57 Z2927 57)⟩,⟨⟨Z533,Z3999,Z533,Z533⟩,Z1387,Z2280,Z3422⟩,⟨⟨Z735,(R (R Z4085 u93 93) u117 117),Z735,Z735⟩,(R u127 Z1570 127),Z2476,Z3611⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3858,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1013,(R Z1824 u44 44),(R Z2722 u61 61)⟩,⟨⟨Z424,Z3947,Z424,Z424⟩,(R u57 Z1235 57),(R u57 Z2083 57),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z577,(R Z4018 u93 93),Z577,Z577⟩,Z1417,Z2332,Z3463⟩,⟨⟨Z778,(R Z4103 u100 100),Z778,Z778⟩,Z1621,Z2541,Z3658⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3881,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1086 70),(R u6 Z1920 6),(R (R Z2801 u117 117) u126 126)⟩,⟨⟨Z460,Z3963,Z460,Z460⟩,(R Z1321 u122 122),Z2185,Z3321⟩,⟨⟨(R u6 Z644 6),(R Z4051 u100 100),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1481,(R (R Z2378 u109 109) u126 126),Z3514⟩,⟨⟨(R u20 Z846 20),Z4120,(R u20 Z846 20),(R u20 Z846 20)⟩,Z1661,(R (R Z2592 u113 113) u122 122),Z3716⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3910,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1126 7),(R u7 Z1967 7),Z2886⟩,⟨⟨Z500,Z3983,Z500,Z500⟩,(R (R Z1371 u89 89) u123 123),Z2250,Z3375⟩,⟨⟨(R u7 Z695 7),(R Z4068 u109 109),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1519,(R u127 Z2427 127),Z3568⟩,⟨⟨(R u20 Z902 20),(R (R Z4138 u109 109) u126 126),(R u20 Z902 20),(R u20 Z902 20)⟩,Z1725,(R (R Z2642 u113 113) u123 123),Z3763⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3813,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u20 Z956 20),(R (R Z4163 u56 56) u126 126),(R u20 Z956 20),(R u20 Z956 20)⟩,Z1786,(R (R Z2697 u84 84) u100 100)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3930 u117 117),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1204,Z2045,(R u64 Z3070 64)⟩,⟨⟨(R Z552 u44 44),Z4003,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1391,Z2287,Z3432⟩,⟨⟨Z751,(R Z4090 u100 100),Z751,Z751⟩,Z1587,(R Z2486 u128 128),Z3623⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3862,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1025 u5 5),Z1866,Z2753⟩,⟨⟨Z434,(R Z3951 u93 93),Z434,Z434⟩,Z1286,(R (R Z2141 u44 44) u58 58),(R u127 Z3257 127)⟩,⟨⟨Z590,Z4022,Z590,Z590⟩,(R Z1425 u84 84),Z2336,Z3472⟩,⟨⟨Z787,(R Z4107 u100 100),Z787,Z787⟩,(R Z1635 u128 128),Z2560,Z3670⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3896,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1097 70),(R u70 Z1938 70),Z2818⟩,⟨⟨Z469,Z3967,Z469,Z469⟩,Z1334,(R (R Z2193 u44 44) u59 59),Z3325⟩,⟨⟨(R u70 Z661 70),Z4055,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1485,Z2383,Z3521⟩,⟨⟨(R u20 Z856 20),Z4125,(R u20 Z856 20),(R u20 Z856 20)⟩,Z1693,Z2604,Z3722⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3914,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1132,(R u7 Z1976 7),Z2892⟩,⟨⟨Z507,(R Z3987 u93 93),Z507,Z507⟩,Z1375,Z2256,Z3382⟩,⟨⟨(R u7 Z704 7),(R Z4072 u117 117),(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1532 u93 93) u126 126),(R u64 Z2445 64),Z3574⟩,⟨⟨Z909,(R Z4143 u56 56),Z909,Z909⟩,(R Z1742 u100 100),Z2647,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3786,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z937,(R Z4149 u56 56),Z937,Z937⟩,Z1749,(R u20 Z2656 20)⟩,⟨⟨(R u71 Z312 71),Z3919,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1150 71),(R u71 Z1993 71),(R Z2906 u128 128)⟩,⟨⟨Z519,(R Z3992 u100 100),Z519,Z519⟩,(R u20 Z1380 20),Z2268,Z3390⟩,⟨⟨(R u71 Z720 71),(R (R Z4078 u93 93) u100 100),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1546,Z2462,Z3589⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3833,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u20 Z973 20),(R Z1797 u100 100),Z2706⟩,⟨⟨(R u1 Z377 1),(R Z3935 u126 126),(R u1 Z377 1),(R u1 Z377 1)⟩,(R u57 Z1223 57),(R u57 Z2070 57),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨Z559,(R Z4008 u56 56),Z559,Z559⟩,Z1404,(R Z2299 u61 61),Z3439⟩,⟨⟨Z763,Z4095,Z763,Z763⟩,(R u64 Z1607 64),(R u57 Z2497 57),Z3642⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3873,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1063 6),(R (R (R Z1902 u69 69) u109 109) u117 117),Z2762⟩,⟨⟨Z446,(R Z3956 u100 100),Z446,Z446⟩,(R Z1295 u58 58),Z2161,(R u64 Z3283 64)⟩,⟨⟨Z607,(R Z4027 u117 117),Z607,Z607⟩,Z1439,Z2343,Z3498⟩,⟨⟨(R u1 Z804 1),Z4113,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1640,(R Z2567 u58 58),Z3696⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3901,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1105,(R u70 Z1947 70),Z2838⟩,⟨⟨Z480,(R Z3972 u56 56),Z480,Z480⟩,(R Z1346 u59 59),Z2203,Z3335⟩,⟨⟨(R u70 Z674 70),Z4060,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1491,Z2395,Z3543⟩,⟨⟨Z876,(R Z4130 u126 126),Z876,Z876⟩,Z1701,(R Z2619 u59 59),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3792,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z947 u84 84),(R Z4154 u56 56),(R Z947 u84 84),(R Z947 u84 84)⟩,Z1760,(R u20 Z2663 20)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3923,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1158,(R u71 Z2004 71),(R Z2910 u128 128)⟩,⟨⟨Z526,Z3996,Z526,Z526⟩,(R u20 Z1384 20),(R Z2273 u100 100),Z3412⟩,⟨⟨(R u71 Z729 71),(R Z4082 u93 93),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1566,Z2468,Z3602⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3840,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u20 Z977 20),(R Z1820 u44 44),Z2716⟩,⟨⟨(R u65 Z396 65),Z3942,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1231 57),(R u57 Z2078 57),(R u64 Z3173 64)⟩,⟨⟨Z572,(R Z4012 u126 126),Z572,Z572⟩,Z1411,Z2329,Z3446⟩,⟨⟨Z772,Z4099,Z772,Z772⟩,Z1616,(R u57 Z2505 57),Z3652⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3877,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u6 Z1076 6),(R u6 Z1912 6),Z2791⟩,⟨⟨Z453,Z3960,Z453,Z453⟩,(R (R Z1318 u89 89) u122 122),(R (R Z2168 u105 105) u122 122),Z3318⟩,⟨⟨(R u6 Z635 6),Z4048,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1452 u61 61),Z2366,Z3509⟩,⟨⟨(R u65 Z830 65),Z4117,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u1 Z1650 1),(R (R Z2588 u113 113) u122 122),Z3712⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3907,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u7 Z1120 7),Z1952,(R u127 Z2849 127)⟩,⟨⟨Z490,(R Z3976 u126 126),Z490,Z490⟩,Z1356,(R (R Z2219 u105 105) u123 123),Z3351⟩,⟨⟨Z686,(R Z4065 u100 100),Z686,Z686⟩,Z1500,(R u127 Z2416 127),Z3563⟩,⟨⟨(R Z894 u84 84),(R (R Z4135 u109 109) u117 117),(R Z894 u84 84),(R Z894 u84 84)⟩,Z1710,Z2630,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3806,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z953 20),(R Z4159 u117 117),(R u20 Z953 20),(R u20 Z953 20)⟩,Z1772,Z2678⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3927,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1187 u56 56),(R Z2034 u56 56),(R u57 Z2928 57)⟩,⟨⟨Z548,Z4000,Z548,Z548⟩,Z1388,Z2281,Z3424⟩,⟨⟨Z739,(R (R Z4086 u56 56) u93 93),Z739,Z739⟩,(R u127 Z1578 127),(R Z2482 u128 128),Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3859,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1017,(R Z1825 u44 44),(R Z2724 u61 61)⟩,⟨⟨Z425,Z3948,Z425,Z425⟩,Z1269,Z2117,(R u127 (R u125 Z3251 125) 127)⟩,⟨⟨Z578,Z4019,Z578,Z578⟩,Z1420,Z2333,Z3467⟩,⟨⟨Z781,(R (R Z4104 u100 100) u109 109),Z781,Z781⟩,Z1624,Z2547,Z3660⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3888,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1091 70),(R u6 Z1923 6),(R (R Z2803 u117 117) u126 126)⟩,⟨⟨Z463,Z3964,Z463,Z463⟩,Z1322,Z2188,Z3322⟩,⟨⟨(R u6 Z650 6),Z4052,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1482,(R (R Z2379 u109 109) u126 126),Z3515⟩,⟨⟨(R u20 Z847 20),(R Z4121 u126 126),(R u20 Z847 20),(R u20 Z847 20)⟩,(R u65 Z1670 65),(R Z2593 u122 122),Z3718⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3911 u93 93),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1127 7),(R u7 Z1971 7),Z2888⟩,⟨⟨Z503,Z3984,Z503,Z503⟩,(R (R Z1372 u89 89) u123 123),Z2252,Z3376⟩,⟨⟨(R u7 Z697 7),Z4069,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1529 u93 93) u126 126),(R Z2430 u109 109),Z3569⟩,⟨⟨(R u20 Z903 20),Z4140,(R u20 Z903 20),(R u20 Z903 20)⟩,Z1727,(R Z2643 u113 113),Z3774⟩⟩⟩,⟨⟨⟨⟨Z35,Z3823,Z35,Z35⟩,⟨(R u20 Z958 20),(R Z4165 u126 126),(R u20 Z958 20),(R u20 Z958 20)⟩,Z1789,(R (R Z2698 u84 84) u100 100)⟩,⟨⟨Z368,(R Z3931 u56 56),Z368,Z368⟩,(R Z1210 u84 84),Z2051,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨(R Z553 u44 44),Z4004,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u20 Z1392 20),Z2289,Z3433⟩,⟨⟨Z752,Z4091,Z752,Z752⟩,Z1595,(R Z2487 u128 128),Z3629⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3863,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1027 u5 5),Z1869,Z2758⟩,⟨⟨Z437,(R Z3952 u93 93),Z437,Z437⟩,Z1290,(R (R Z2143 u44 44) u58 58),(R (R u127 (R Z3262 u123 123) 127) u128 128)⟩,⟨⟨Z596,(R Z4023 u109 109),Z596,Z596⟩,(R Z1426 u84 84),Z2337,Z3477⟩,⟨⟨Z789,(R (R Z4108 u100 100) u117 117),Z789,Z789⟩,(R Z1636 u128 128),(R Z2562 u58 58),Z3677⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3897,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u70 Z1099 70),(R u70 Z1940 70),Z2819⟩,⟨⟨Z472,Z3968,Z472,Z472⟩,Z1336,(R (R Z2194 u44 44) u59 59),Z3327⟩,⟨⟨(R u70 Z667 70),Z4056,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1486,Z2384,Z3522⟩,⟨⟨(R u20 Z858 20),Z4126,(R u20 Z858 20),(R u20 Z858 20)⟩,Z1695,Z2613,Z3724⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z3915 u100 100),(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1142 71),(R u7 Z1977 7),Z2895⟩,⟨⟨Z510,(R Z3988 u93 93),Z510,Z510⟩,Z1376,Z2259,Z3384⟩,⟨⟨(R u7 Z706 7),(R Z4073 u56 56),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1534,Z2450,Z3575⟩,⟨⟨Z913,Z4144,Z913,Z913⟩,(R Z1743 u100 100),Z2649,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3787,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z939,Z4150,Z939,Z939⟩,Z1751,(R u20 Z2657 20)⟩,⟨⟨(R u71 Z313 71),Z3920,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1153 71),(R u71 Z1994 71),(R Z2907 u128 128)⟩,⟨⟨Z521,Z3993,Z521,Z521⟩,Z1381,(R Z2270 u100 100),Z3401⟩,⟨⟨(R u71 Z721 71),(R Z4079 u93 93),(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1558 u63 63),Z2463,Z3591⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3835,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u20 Z974 20),Z1800,Z2707⟩,⟨⟨(R u1 Z379 1),(R Z3936 u126 126),(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1225 57),(R u57 Z2072 57),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z560,Z4009,Z560,Z560⟩,Z1405,(R Z2300 u61 61),Z3441⟩,⟨⟨Z768,Z4096,Z768,Z768⟩,Z1608,(R u57 Z2499 57),Z3645⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3874,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1069 6),(R (R (R Z1903 u69 69) u109 109) u117 117),Z2770⟩,⟨⟨Z448,Z3957,Z448,Z448⟩,Z1307,(R (R Z2164 u105 105) u122 122),(R u64 (R (R Z3286 u56 56) u63 63) 64)⟩,⟨⟨(R (R (R Z630 u69 69) u93 93) u109 109),(R Z4028 u56 56),(R (R (R Z630 u69 69) u93 93) u109 109),(R (R (R Z630 u69 69) u93 93) u109 109)⟩,Z1445,Z2345,Z3501⟩,⟨⟨(R u1 Z806 1),(R Z4114 u109 109),(R u1 Z806 1),(R u1 Z806 1)⟩,(R u1 Z1644 1),Z2579,Z3707⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3902,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1110,(R u70 Z1949 70),Z2839⟩,⟨⟨Z481,Z3973,Z481,Z481⟩,(R Z1347 u59 59),Z2205,Z3337⟩,⟨⟨(R u70 Z676 70),(R Z4061 u126 126),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1492,Z2413,Z3545⟩,⟨⟨Z880,(R Z4132 u109 109),Z880,Z880⟩,Z1704,(R Z2620 u59 59),Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3801,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z948 u84 84),Z4155,(R Z948 u84 84),(R Z948 u84 84)⟩,Z1763,(R u20 Z2667 20)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3924,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1163,Z2005,(R Z2911 u128 128)⟩,⟨⟨Z527,(R Z3997 u109 109),Z527,Z527⟩,Z1385,(R Z2274 u100 100),Z3415⟩,⟨⟨(R u71 Z730 71),(R Z4083 u93 93),(R u71 Z730 71),(R u71 Z730 71)⟩,(R u127 Z1567 127),Z2470,Z3606⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3841,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1004,(R Z1821 u44 44),Z2719⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3943,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u57 Z1232 57),(R u57 Z2080 57),(R u64 Z3174 64)⟩,⟨⟨Z574,Z4016,Z574,Z574⟩,Z1413,Z2330,Z3458⟩,⟨⟨Z775,(R Z4100 u126 126),Z775,Z775⟩,Z1618,(R u57 Z2506 57),Z3653⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3878,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1077 6),(R u6 Z1915 6),Z2792⟩,⟨⟨Z457,(R Z3961 u109 109),Z457,Z457⟩,(R (R Z1319 u89 89) u122 122),(R Z2169 u122 122),Z3319⟩,⟨⟨(R u6 Z638 6),(R Z4049 u93 93),(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1453 u61 61),Z2368,Z3510⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4118 u117 117),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u1 Z1658 1),(R (R Z2589 u113 113) u122 122),Z3713⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3908,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u7 Z1122 7),Z1958,(R u127 Z2850 127)⟩,⟨⟨Z493,Z3979,Z493,Z493⟩,Z1365,(R (R Z2220 u105 105) u123 123),Z3372⟩,⟨⟨(R u7 Z691 7),Z4066,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1505,(R u127 Z2418 127),Z3564⟩,⟨⟨Z898,(R (R Z4136 u56 56) u109 109),Z898,Z898⟩,Z1716,Z2639,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3808,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z954 20),(R (R Z4160 u117 117) u126 126),(R u20 Z954 20),(R u20 Z954 20)⟩,Z1783,Z2684⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3928,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1193,(R Z2035 u56 56),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R Z550 u44 44),Z4001,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u20 Z1389 20),Z2283,Z3425⟩,⟨⟨Z745,(R Z4087 u93 93),Z745,Z745⟩,(R u127 Z1579 127),(R Z2484 u128 128),Z3616⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3860,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1019,Z1852,(R Z2725 u61 61)⟩,⟨⟨Z431,Z3949,Z431,Z431⟩,Z1272,(R (R Z2138 u44 44) u58 58),(R u127 (R u125 Z3252 125) 127)⟩,⟨⟨Z579,(R Z4020 u100 100),Z579,Z579⟩,(R Z1422 u84 84),Z2334,Z3469⟩,⟨⟨Z784,(R Z4105 u100 100),Z784,Z784⟩,Z1625,Z2548,Z3661⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3890,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1093 70),(R u6 Z1924 6),(R (R Z2804 u117 117) u126 126)⟩,⟨⟨Z466,Z3965,Z466,Z466⟩,Z1328,(R (R Z2191 u44 44) u59 59),Z3323⟩,⟨⟨(R u6 Z651 6),Z4053,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1483,(R (R Z2380 u109 109) u126 126),Z3517⟩,⟨⟨(R u20 Z849 20),(R Z4123 u109 109),(R u20 Z849 20),(R u20 Z849 20)⟩,(R u65 Z1673 65),Z2594,Z3719⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z3912 u93 93),(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1129 7),(R u7 Z1973 7),Z2889⟩,⟨⟨Z504,Z3985,Z504,Z504⟩,(R Z1373 u123 123),Z2253,Z3378⟩,⟨⟨(R u7 Z701 7),Z4070,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1530 u93 93) u126 126),Z2435,Z3570⟩,⟨⟨(R u20 Z905 20),Z4141,(R u20 Z905 20),(R u20 Z905 20)⟩,Z1736,(R (R Z2644 u113 113) u123 123),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3824,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u20 Z959 20),(R Z1794 u100 100),Z2701⟩,⟨⟨(R u1 Z370 1),(R Z3932 u56 56),(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1212 u84 84),(R Z2059 u100 100),Z3098⟩,⟨⟨Z554,(R Z4005 u117 117),Z554,Z554⟩,(R u20 Z1393 20),Z2291,Z3434⟩,⟨⟨Z758,Z4092,Z758,Z758⟩,Z1601,(R u57 Z2490 57),Z3632⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3864,(R u20 Z161 20),(R u20 Z161 20)⟩,Z1031,(R Z1874 u5 5),Z2759⟩,⟨⟨Z440,Z3953,Z440,Z440⟩,(R Z1291 u58 58),Z2154,(R u64 Z3276 64)⟩,⟨⟨Z599,Z4024,Z599,Z599⟩,(R Z1427 u84 84),Z2339,Z3483⟩,⟨⟨Z792,(R (R Z4109 u56 56) u100 100),Z792,Z792⟩,(R Z1637 u128 128),(R Z2563 u58 58),Z3686⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3898,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1100 70),(R u70 Z1941 70),(R (R Z2830 u56 56) u63 63)⟩,⟨⟨Z474,(R Z3969 u117 117),Z474,Z474⟩,Z1339,(R (R Z2195 u44 44) u59 59),Z3328⟩,⟨⟨(R u70 Z668 70),Z4057,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1487,Z2386,Z3528⟩,⟨⟨(R u20 Z860 20),(R Z4127 u117 117),(R u20 Z860 20),(R u20 Z860 20)⟩,Z1696,(R Z2615 u59 59),Z3733⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z3916 u100 100),(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1144 71),(R u7 Z1978 7),Z2897⟩,⟨⟨Z512,Z3989,Z512,Z512⟩,(R u20 Z1377 20),Z2261,Z3385⟩,⟨⟨Z709,Z4074,Z709,Z709⟩,Z1535,(R u64 Z2451 64),Z3577⟩,⟨⟨Z916,(R Z4145 u126 126),Z916,Z916⟩,(R Z1745 u100 100),Z2650,Z3782⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
