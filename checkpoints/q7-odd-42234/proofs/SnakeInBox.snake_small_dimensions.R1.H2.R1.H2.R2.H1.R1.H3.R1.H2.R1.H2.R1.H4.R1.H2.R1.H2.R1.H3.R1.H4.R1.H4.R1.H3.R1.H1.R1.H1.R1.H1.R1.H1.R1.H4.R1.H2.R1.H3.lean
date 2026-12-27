import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2460513 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 62129722712109) (lf 286725) (lf 286725)) (node (lf 3615787041520735256611) (lf 10201653272) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 68723839311901) (lf 51132995625029)) (node (node (lf 9961593105864873607174) (lf 141303419347177) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118005452542083208) (lf 116558433779736) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197728441) (lf 423388948615282762)) (node (node (lf 5838659603) (lf 141303956119745) (lf 5838659603) (lf 5838659603)) (node (lf 35737416622121) (lf 117661971955796) (lf 35737416622121) (lf 35737416622121)) (lf 1646665) (lf 6510338127)) (node (node (lf 4093911069) (lf 3162439) (lf 4093911069) (lf 4093911069)) (lf 8120639541) (lf 14027432139) (lf 486445941139456068))) (node (node (node (lf 873787397950718084) (lf 139104396091627) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 95119098552483) (lf 14630838362) (lf 95119098552483) (lf 95119098552483)) (lf 139101174472877) (lf 118761551593620)) (node (node (lf 1187977) (lf 811059) (lf 1187977) (lf 1187977)) (node (lf 102816082649251) (lf 123156577386536) (lf 102816082649251) (lf 102816082649251)) (lf 6644342851) (lf 53332555817045)) (node (node (lf 252215324504653832) (lf 3326217) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 132503030833321) (lf 14630551642) (lf 132503030833321) (lf 132503030833321)) (lf 128107132035269) (lf 1004422578034032798)) (node (node (lf 8117414157133615939732) (lf 3318163) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524279021593) (lf 6375989319) (lf 7047258185))) (node (node (node (lf 1368199) (lf 925807) (lf 1368199) (lf 1368199)) (node (lf 3154436131) (lf 11275477032) (lf 3154436131) (lf 3154436131)) (lf 532543) (lf 14430036119)) (node (node (lf 84672462880915) (lf 16711884985) (lf 84672462880915) (lf 84672462880915)) (node (lf 7315365933) (lf 136351522422836) (lf 7315365933) (lf 7315365933)) (lf 55531042054213) (lf 105180088500219139439820828)) (node (node (lf 7969714099905612644488) (lf 3211543) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3959840787) (lf 138554169589866) (lf 3959840787) (lf 3959840787)) (lf 58829979623499) (lf 123710025113761)) (node (node (lf 14966841503) (lf 11275378728) (lf 14966841503) (lf 14966841503)) (lf 1531963) (lf 62127843434569) (lf 62129453998121))) (node (node (node (lf 9887797121271134814212) (lf 131407344681134) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 3837174995301750308872) (lf 15033573472) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 35738221944865) (lf 119311307448473)) (node (node (lf 117110136283283) (lf 139104127525053) (lf 117110136283283) (lf 117110136283283)) (node (lf 3154468903) (lf 119859653066816) (lf 3154468903) (lf 3154468903)) (lf 47833655337027) (lf 139103322218653)) (node (node (lf 120407060603027) (lf 3244331) (lf 120407060603027) (lf 120407060603027)) (lf 103366442524836) (lf 981897982156300482) (lf 7181475939)) (node (node (lf 123708011454617) (lf 15033475168) (lf 123708011454617) (lf 123708011454617)) (lf 103366643761306) (lf 132506252353737) (lf 59930564976683)))) (node (node (node (node (lf 548883) (lf 68726792478797) (lf 548883) (lf 548883)) (node (lf 93469629776035) (lf 12080701492) (lf 93469629776035) (lf 93469629776035)) (lf 106115557187765) (lf 50583239802948)) (node (node (lf 1302663) (lf 132507057660081) (lf 1302663) (lf 1302663)) (node (lf 58827831877675) (lf 10201366552) (lf 58827831877675) (lf 58827831877675)) (lf 106115288670369) (lf 423388398255423514)) (node (node (lf 118207768879251) (lf 1157561459784024256) (lf 118207768879251) (lf 118207768879251)) (node (lf 62125695672361) (lf 128657088397396) (lf 62125695672361) (lf 62125695672361)) (lf 57729796874309) (lf 6376087583)) (node (node (lf 6241624093) (lf 3195211) (lf 6241624093) (lf 6241624093)) (lf 3825541145) (lf 14027432133) (lf 486445941139210276))) (node (node (node (lf 303109) (lf 139104127639725) (lf 303109) (lf 303109)) (node (lf 6641602578041397330052) (lf 1106020) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 7084401006900703232156) (lf 52232641470535)) (node (node (lf 1204243) (lf 2031830) (lf 1204243) (lf 1204243)) (node (lf 837765199746654370) (lf 136350717116456) (lf 837765199746654370) (lf 837765199746654370)) (lf 6644392003) (lf 51133398294605)) (node (node (lf 84122774184073) (lf 3260685) (lf 84122774184073) (lf 84122774184073)) (node (lf 8855234388183685070992) (lf 138553095848026) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 128107668971721) (lf 53332622934096)) (node (node (lf 2080595991) (lf 3285391) (lf 2080595991) (lf 2080595991)) (lf 136902151184565) (lf 14027448523) (lf 7584161833))) (node (node (node (lf 79791760533807327459983364) (lf 7584210991) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 92370185240710) (lf 12483436602) (lf 92370185240710) (lf 92370185240710)) (lf 4228341807) (lf 136903762043093)) (node (node (lf 46732801122323) (lf 136904835801273) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906218155) (lf 116560715481146) (lf 15906218155) (lf 15906218155)) (lf 97926681115943859833552900) (lf 123709890977997)) (node (node (lf 7969822190145161560200) (lf 3195163) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 29140480991253) (lf 12175256455500821782594) (lf 123709890961569)) (node (node (lf 53330676293663) (lf 12483338298) (lf 53330676293663) (lf 53330676293663)) (lf 279256166205636650) (lf 62128917192777) (lf 132506789159081))) (node (node (node (lf 1286277) (lf 508967238281003056) (lf 1286277) (lf 1286277)) (node (lf 101716168335497) (lf 15704662122) (lf 101716168335497) (lf 101716168335497)) (lf 292768064398032928) (lf 136904298930329)) (node (node (lf 117110136348821) (lf 1153060608667254972) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702699) (lf 131954281152576) (lf 11879702699) (lf 11879702699)) (lf 5839069255) (lf 8265136760400524181660)) (node (node (lf 120409073901723) (lf 3211569) (lf 120409073901723) (lf 120409073901723)) (lf 846777897163456660) (lf 1679437) (lf 811075)) (node (node (lf 8265006124671624741008) (lf 15704563818) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 35738222026797) (lf 8855446076609906933904) (lf 131407546245323)))) (node (node (node (node (lf 1335429) (lf 62129722662957) (lf 1335429) (lf 1335429)) (node (lf 55528894275619) (lf 12886007872) (lf 55528894275619) (lf 55528894275619)) (lf 103916399665325) (lf 50583239688212)) (node (node (lf 1695903) (lf 141303419117745) (lf 1695903) (lf 1695903)) (node (lf 10994520702001000833058) (lf 138548666662936) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9445602264933595545760) (lf 122610245001371)) (node (node (lf 963857191877664902) (lf 3219847) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 91882494582086001678942224) (lf 119861129461846) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 360328107062231048) (lf 123710025195727)) (node (node (lf 12684861595) (lf 3342667) (lf 12684861595) (lf 12684861595)) (lf 35737953542169) (lf 15906480325) (lf 60480119652390))) (node (node (node (lf 1351813) (lf 1135039063399415980) (lf 1351813) (lf 1351813)) (node (lf 810742502202318980) (lf 16107233392) (lf 810742502202318980) (lf 810742502202318980)) (lf 9298010295745849426076) (lf 51682885648406)) (node (node (lf 5570207763) (lf 991288) (lf 5570207763) (lf 5570207763)) (node (lf 3288703019) (lf 109963242962996) (lf 3288703019) (lf 3288703019)) (lf 13624729795) (lf 68725718605853)) (node (node (lf 101715094462601) (lf 3211535) (lf 101715094462601) (lf 101715094462601)) (node (lf 434227) (lf 136354475212896) (lf 434227) (lf 434227)) (lf 8560262142083443769540) (lf 53332488618016)) (node (node (lf 10805829783) (lf 1105925) (lf 10805829783) (lf 10805829783)) (lf 106115288604825) (lf 14966972619) (lf 66528037642341))) (node (node (node (lf 7379382255801213173892) (lf 7449960495) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26940786663461) (lf 13422960712) (lf 26940786663461) (lf 26940786663461)) (lf 106115691405487) (lf 123709622509721)) (node (node (lf 46732801187861) (lf 8389492828) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992677) (lf 12483067962) (lf 12684992677) (lf 12684992677)) (lf 117111747322053) (lf 139103053766869)) (node (node (lf 50031738724379) (lf 3277089) (lf 50031738724379) (lf 50031738724379)) (lf 33538661720085) (lf 129206509478091) (lf 141302345375905)) (node (node (lf 87045020344130017658339344) (lf 13422862408) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 279255615845777434) (lf 123709085573325) (lf 131957033337000))) (node (node (node (lf 918828892453732484) (lf 141303419363565) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104984289445) (lf 16644186232) (lf 128104984289445) (lf 128104984289445)) (lf 141300197744829) (lf 9150593986187843141784)) (node (node (lf 7822230220957885309060) (lf 141304224751857) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11745452199) (lf 117661166649416) (lf 11745452199) (lf 11745452199)) (lf 113812943986883) (lf 9298167940976408625308)) (node (node (lf 981886983952629915) (lf 3211577) (lf 981886983952629915) (lf 981886983952629915)) (lf 34088618967062) (lf 7315497035) (lf 57731139264581)) (node (node (lf 2885984291) (lf 16644087928) (lf 2885984291) (lf 2885984291)) (lf 33539064504349) (lf 5704933395) (lf 130857723322570)))) (node (node (node (node (lf 1597575) (lf 68726792429613) (lf 1597575) (lf 1597575)) (node (lf 55528894341157) (lf 14228185172) (lf 55528894341157) (lf 55528894341157)) (lf 139100906021021) (lf 121510330671253)) (node (node (lf 139273) (lf 9445818464107209818288) (lf 139273) (lf 139273)) (node (lf 129204361732267) (lf 109962437656616) (lf 129204361732267) (lf 129204361732267)) (lf 1597507) (lf 999920078253801626)) (node (node (lf 31337759301653) (lf 3326211) (lf 31337759301653) (lf 31337759301653)) (node (lf 106114751783081) (lf 131955757547606) (lf 106114751783081) (lf 106114751783081)) (lf 128106595147973) (lf 122610245099727)) (node (node (lf 14832378013) (lf 3342673) (lf 14832378013) (lf 14832378013)) (lf 66524279119897) (lf 5436465227) (lf 60479716769830))) (node (node (node (lf 319495) (lf 1957999) (lf 319495) (lf 319495)) (node (lf 3154452519) (lf 16912539772) (lf 3154452519) (lf 3154452519)) (lf 35738356244511) (lf 14967054551)) (node (node (lf 5570256915) (lf 17249018073) (lf 5570256915) (lf 5570256915)) (node (lf 4094042157) (lf 123157382692916) (lf 4094042157) (lf 4094042157)) (lf 55530236715075) (lf 68725987057741)) (node (node (lf 119307280490633) (lf 3178773) (lf 119307280490633) (lf 119307280490633)) (node (lf 483379) (lf 16643981412) (lf 483379) (lf 483379)) (lf 8560262142083443769480) (lf 123710025212065)) (node (node (lf 12819095707) (lf 1187973) (lf 12819095707) (lf 12819095707)) (lf 864792845361676440) (lf 16040845519) (lf 66527500738601))) (node (node (node (lf 630801) (lf 132507192090799) (lf 630801) (lf 630801)) (node (lf 3837174995301750325284) (lf 14362484822) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 105565935485086) (lf 123709622493385)) (node (node (lf 99516071190675) (lf 68726725247036) (lf 99516071190675) (lf 99516071190675)) (node (lf 1433647) (lf 138550948364346) (lf 1433647) (lf 1433647)) (lf 954875284410613892) (lf 123709890928845)) (node (node (lf 10404368998033204142098) (lf 3309861) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 270245118056103956) (lf 120410416439491) (lf 9445746397716005126304)) (node (node (lf 123708011454623) (lf 14362386518) (lf 123708011454623) (lf 123708011454623)) (lf 105015911211163) (lf 132506252353743) (lf 61030211084363))) (node (node (node (lf 253959) (lf 132507192074449) (lf 253959) (lf 253959)) (node (lf 128104984289417) (lf 98966247473176) (lf 128104984289417) (lf 128104984289417)) (lf 106115691323553) (lf 51133398278219)) (node (node (lf 2080579607) (lf 141304224686273) (lf 2080579607) (lf 2080579607)) (node (lf 16040452263) (lf 128656283091016) (lf 16040452263) (lf 16040452263)) (lf 927851487757353094) (lf 53332690034719)) (node (node (lf 1946378261) (lf 3178821) (lf 1946378261) (lf 1946378261)) (lf 1515577) (lf 6241755205) (lf 59930430971973)) (node (node (lf 3422871587) (lf 1187847) (lf 3422871587) (lf 3422871587)) (lf 35738221977645) (lf 6107586627) (lf 130857655943338))))) (node (node (node (node (node (lf 155655) (lf 68726792478821) (lf 155655) (lf 155655)) (node (lf 11208532131) (lf 11274616839) (lf 11208532131) (lf 11208532131)) (lf 68723570810925) (lf 51132995624981)) (node (node (lf 1302673) (lf 132507057856721) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034123400) (lf 117657945423896) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115557105825) (lf 423388948615282714)) (node (node (lf 5838725143) (lf 141303419248833) (lf 5838725143) (lf 5838725143)) (node (lf 62125695688745) (lf 119860995244116) (lf 62125695688745) (lf 62125695688745)) (lf 44535120453701) (lf 6510338079)) (node (node (lf 6241394717) (lf 3211591) (lf 6241394717) (lf 6241394717)) (lf 4362543145) (lf 13758980293) (lf 486445941139456036))) (node (node (node (lf 1089541) (lf 132507057873101) (lf 1089541) (lf 1089541)) (node (lf 99517145063587) (lf 15033171975) (lf 99517145063587) (lf 99517145063587)) (lf 139101174472861) (lf 120960574849172)) (node (node (lf 1319057) (lf 679987) (lf 1319057) (lf 1319057)) (node (lf 129204361715875) (lf 11275108392) (lf 129204361715875) (lf 129204361715875)) (lf 5033746499) (lf 53332555817037)) (node (node (lf 252219172996694024) (lf 3178765) (lf 252219172996694024) (lf 252219172996694024)) (node (lf 132504104607917) (lf 128657491050586) (lf 132504104607917) (lf 132504104607917)) (lf 114912455598217) (lf 1843297)) (node (node (lf 1302559) (lf 3178861) (lf 1302559) (lf 1302559)) (lf 94300641436780481642561560) (lf 7449731143) (lf 7047258153))) (node (node (node (lf 1630343) (lf 7584211023) (lf 1630343) (lf 1630343)) (node (lf 319523) (lf 12080021521) (lf 319523) (lf 319523)) (lf 4362592303) (lf 999917878962077846)) (node (node (lf 1220629) (lf 141303956185305) (lf 1220629) (lf 1220629)) (node (lf 11879686315) (lf 138550545711156) (lf 11879686315) (lf 11879686315)) (lf 55531042086981) (lf 105181121531399715726917660)) (node (node (lf 7969822190145161576596) (lf 3227927) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1482805) (lf 136355548954736) (lf 1482805) (lf 1482805)) (lf 58829174300739) (lf 141302345490593)) (node (node (lf 8191210140627843104918) (lf 12080021509) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064422427) (lf 62128917192783) (lf 66527500509225))) (node (node (node (lf 1286289) (lf 1974385) (lf 1286289) (lf 1286289)) (node (lf 97318121824421) (lf 819217) (lf 97318121824421) (lf 97318121824421)) (lf 292768064666533936) (lf 136903762026649)) (node (node (lf 99516339658901) (lf 140754468831452) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228243499) (lf 123158187999296) (lf 4228243499) (lf 4228243499)) (lf 4899528771) (lf 139103053717709)) (node (node (lf 120409073885339) (lf 3260715) (lf 120409073885339) (lf 120409073885339)) (lf 103366442524820) (lf 1053955576194228418) (lf 6778806339)) (node (node (lf 7084274890716363292816) (lf 819205) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 104466155389082) (lf 8265082710607389065360) (lf 495455339820105802)))) (node (node (node (node (lf 548899) (lf 68726792478765) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 12482723847) (lf 1351717) (lf 1351717)) (lf 106115557187757) (lf 50583239802900)) (node (node (lf 1433735) (lf 141303419314385) (lf 1433735) (lf 1433735)) (node (lf 58827026554915) (lf 128653061865496) (lf 58827026554915) (lf 58827026554915)) (lf 141300197630113) (lf 122610379350219)) (node (node (lf 118208171548823) (lf 3162371) (lf 118208171548823) (lf 118208171548823)) (node (lf 62126769446957) (lf 131955623329876) (lf 62126769446957) (lf 62126769446957)) (lf 44535120437257) (lf 6376054863)) (node (node (lf 3394471143134332141588) (lf 3244363) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 8120639529) (lf 14832771277) (lf 7047012391))) (node (node (node (lf 565253) (lf 139104396091597) (lf 565253) (lf 565253)) (node (lf 774711505958748292) (lf 15704342535) (lf 774711505958748292) (lf 774711505958748292)) (lf 9298023808194401697964) (lf 52232641470487)) (node (node (lf 1543675923) (lf 2039929) (lf 1543675923) (lf 1543675923)) (node (lf 1053937981860438178) (lf 138549740404776) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 3615931174303144902723) (lf 68725718605909)) (node (node (lf 101715094462613) (lf 3293453) (lf 101715094462613) (lf 101715094462613)) (node (lf 8855301943827497320592) (lf 15033204832) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 119311039013001) (lf 53332622934048)) (node (node (lf 4228112411) (lf 3252619) (lf 4228112411) (lf 4228112411)) (lf 101716973658265) (lf 14966989007) (lf 8121032777))) (node (node (node (lf 79791760605864921497911300) (lf 909419) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 95668787273862) (lf 12885426193) (lf 95668787273862) (lf 95668787273862)) (lf 4228341791) (lf 119311441764505)) (node (node (lf 29139004497941) (lf 1153058409375531192) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686309) (lf 117660227125306) (lf 11879686309) (lf 11879686309)) (lf 112713432342723) (lf 139103322218715)) (node (node (lf 1269787) (lf 3244315) (lf 1269787) (lf 1269787)) (lf 33538930286629) (lf 12175328513094859710530) (lf 141302345474257)) (node (node (lf 53328528777241) (lf 12885426181) (lf 53328528777241) (lf 53328528777241)) (lf 279256166205636634) (lf 101553310987325458780586000) (lf 136904835670185))) (node (node (node (lf 1417373) (lf 508967238012370992) (lf 1417373) (lf 1417373)) (node (lf 128105521160359) (lf 16107044881) (lf 128105521160359) (lf 128105521160359)) (lf 292766964886405152) (lf 136903761928345)) (node (node (lf 6641530511650192507012) (lf 139104060407996) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879702695) (lf 136352327729216) (lf 11879702695) (lf 11879702695)) (lf 5839052867) (lf 9298167940976811344028)) (node (node (lf 120409073868947) (lf 3244337) (lf 120409073868947) (lf 120409073868947)) (lf 3825524759) (lf 5436448843) (lf 811043)) (node (node (lf 8265006124671490523280) (lf 16107044869) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 35738222026781) (lf 5839167571) (lf 131407546245291)))) (node (node (node (node (lf 1597573) (lf 68727060930637) (lf 1597573) (lf 1597573)) (node (lf 29140078370853) (lf 13422362631) (lf 29140078370853) (lf 29140078370853)) (lf 103916399665309) (lf 121510599237829)) (node (node (lf 1695919) (lf 9445818464107210014928) (lf 1695919) (lf 1695919)) (node (lf 10994736874783114616866) (lf 98967321215016) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9445602264933595480224) (lf 122060556427466)) (node (node (lf 963857191810515078) (lf 3227907) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 97318524526761) (lf 123159664394326) (lf 97318524526761) (lf 97318524526761)) (lf 468414498119122952) (lf 123710025195679)) (node (node (lf 14832345243) (lf 3178833) (lf 14832345243) (lf 14832345243)) (lf 66524816023605) (lf 15906611405) (lf 495453140192641062))) (node (node (node (lf 1613957) (lf 1080994218401956012) (lf 1613957) (lf 1613957)) (node (lf 1368103) (lf 16643981319) (lf 1368103) (lf 1368103)) (lf 9298023808193998979228) (lf 47834259308566)) (node (node (lf 1812127763) (lf 8121024568) (lf 1812127763) (lf 1812127763)) (node (lf 3020251173) (lf 116560312827956) (lf 3020251173) (lf 3020251173)) (lf 111063963566275) (lf 53332555767885)) (node (node (lf 101715631349909) (lf 3244303) (lf 101715631349909) (lf 101715631349909)) (node (lf 3959857203) (lf 138553498501216) (lf 3959857203) (lf 3959857203)) (lf 7969930299079227113608) (lf 123710025212121)) (node (node (lf 12819112095) (lf 1089543) (lf 12819112095) (lf 12819112095)) (lf 136902151184553) (lf 16040714443) (lf 62129454227529))) (node (node (node (lf 7379454313395251101828) (lf 909391) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 31338833174565) (lf 14227767313) (lf 31338833174565) (lf 31338833174565)) (lf 106115691405471) (lf 136903762043081)) (node (node (lf 83417800140907063963435012) (lf 8389492796) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15906218149) (lf 128655343566906) (lf 15906218149) (lf 15906218149)) (lf 7822338331541218279556) (lf 121510733455517)) (node (node (lf 50031738740763) (lf 3178789) (lf 50031738740763) (lf 50031738740763)) (lf 270246767524986916) (lf 120410282221763) (lf 9445746397716005191888)) (node (node (lf 123705863954589) (lf 14227767301) (lf 123705863954589) (lf 123705863954589)) (lf 105016045559979) (lf 132505178595533) (lf 136355079848104))) (node (node (node (lf 253969) (lf 132507192107217) (lf 253969) (lf 253969)) (node (lf 128105521160357) (lf 16912449553) (lf 128105521160357) (lf 128105521160357)) (lf 106115691389105) (lf 9150593986187708924056)) (node (node (lf 1237015) (lf 141304224751841) (lf 1237015) (lf 1237015)) (node (lf 12819226795) (lf 119860189937736) (lf 12819226795) (lf 12819226795)) (lf 118210990497987) (lf 1826911)) (node (node (lf 981886983818403986) (lf 3309881) (lf 981886983818403986) (lf 981886983818403986)) (lf 30789681332246) (lf 5436448837) (lf 57731139264549)) (node (node (lf 3422855203) (lf 16912449541) (lf 3422855203) (lf 3422855203)) (lf 68723570860085) (lf 6107619411) (lf 130857723322538)))) (node (node (node (node (lf 1335443) (lf 110016382146554406048989228) (lf 1335443) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 14362001415) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115557138605) (lf 120960776315076)) (node (node (lf 270353) (lf 9445818464106941382832) (lf 270353) (lf 270353)) (node (lf 102815948431523) (lf 116559507521576) (lf 102815948431523) (lf 102815948431523)) (lf 4765294659) (lf 120960977551514)) (node (node (lf 31338296188951) (lf 3350935) (lf 31338296188951) (lf 31338296188951)) (node (lf 132503030849705) (lf 136353804124246) (lf 132503030849705) (lf 132503030849705)) (lf 110514274869385) (lf 122610245099679)) (node (node (lf 12684861589) (lf 3277139) (lf 12684861589) (lf 12684861589)) (lf 35737953443865) (lf 5436465223) (lf 1908841))) (node (node (node (lf 581639) (lf 7584211051) (lf 581639) (lf 581639)) (node (lf 3154452519) (lf 10200743953) (lf 3154452519) (lf 3154452519)) (lf 4362592315) (lf 14564384919)) (node (node (lf 10134659219) (lf 17249018041) (lf 10134659219) (lf 10134659219)) (node (lf 7315267629) (lf 12080414772) (lf 7315267629) (lf 7315267629)) (lf 46734412128323) (lf 68725987057693)) (node (node (lf 119309428007061) (lf 3195157) (lf 119309428007061) (lf 119309428007061)) (node (lf 417827) (lf 16912449636) (lf 417827) (lf 417827)) (lf 8560262142083443753096) (lf 123710025179345)) (node (node (lf 14966579355) (lf 10200743941) (lf 14966579355) (lf 14966579355)) (lf 1116998273120764072) (lf 8781650092566125297862) (lf 57731139051561))) (node (node (node (lf 368645) (lf 131957436268750) (lf 368645) (lf 368645)) (node (lf 3837138962656239321096) (lf 14630469649) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 105015844126878) (lf 136904298930389)) (node (node (lf 117108257235091) (lf 141304224653533) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719403) (lf 109964048269376) (lf 3288719403) (lf 3288719403)) (lf 954875284611965060) (lf 139103322218709)) (node (node (lf 102815008792731) (lf 3326245) (lf 102815008792731) (lf 102815008792731)) (lf 270246767524872212) (lf 129206509461699) (lf 9445746397715736690848)) (node (node (lf 106113677893785) (lf 14630469637) (lf 106113677893785) (lf 106113677893785)) (lf 104466222637226) (lf 123709085556937) (lf 61030211084331))) (node (node (node (lf 385055) (lf 132507192074417) (lf 385055) (lf 385055)) (node (lf 6789194545579406164104) (lf 102264782405656) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197744817) (lf 51133398278171)) (node (node (lf 47830836387863) (lf 141304224555201) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040583343) (lf 131954818023496) (lf 16040583343) (lf 16040583343)) (lf 963880284776317062) (lf 53332690001999)) (node (node (lf 4093878299) (lf 3227973) (lf 4093878299) (lf 4093878299)) (lf 4362543157) (lf 7315497029) (lf 59930430971941)) (node (node (lf 6644097059) (lf 1105937) (lf 6644097059) (lf 6644097059)) (lf 35738221977629) (lf 6107586579) (lf 1941613))))) (node (node (node (node (node (lf 286727) (lf 59930565189709) (lf 286727) (lf 286727)) (node (lf 11476967587) (lf 11275395112) (lf 11476967587) (lf 11476967587)) (lf 68723570810909) (lf 46734814781461)) (node (node (lf 1433745) (lf 132507057856689) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034107016) (lf 119856968712216) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197728433) (lf 423388948615217178)) (node (node (lf 84023517438318590189256710) (lf 1157563659344150720) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 62126769446959) (lf 123159530176596) (lf 62126769446959) (lf 62126769446959)) (lf 57729259987013) (lf 6376087639)) (node (node (lf 4093878293) (lf 3342663) (lf 4093878293) (lf 4093878293)) (lf 4362543129) (lf 14832738507) (lf 468429893160960036))) (node (node (node (lf 73733) (lf 132507057873069) (lf 73733) (lf 73733)) (node (lf 99517413499043) (lf 15033491552) (lf 99517413499043) (lf 99517413499043)) (lf 139100905971885) (lf 990910679573102740)) (node (node (lf 1450129) (lf 6577340466) (lf 1450129) (lf 1450129)) (node (lf 129205167055019) (lf 128654135607336) (lf 129205167055019) (lf 129205167055019)) (lf 5570617411) (lf 68725987057755)) (node (node (lf 252219172996677640) (lf 3195149) (lf 252219172996677640) (lf 252219172996677640)) (node (lf 132504104607913) (lf 131956025983066) (lf 132504104607913) (lf 132504104607913)) (lf 128107668906181) (lf 53332689952801)) (node (node (lf 2214846491) (lf 3309933) (lf 2214846491) (lf 2214846491)) (lf 106115288703145) (lf 7449862223) (lf 8121098345))) (node (node (node (lf 40134926082057) (lf 7584210991) (lf 40134926082057) (lf 40134926082057)) (node (lf 385063) (lf 12080783412) (lf 385063) (lf 385063)) (lf 4362592287) (lf 123709622509781)) (node (node (lf 29138736029715) (lf 141303956185273) (lf 29138736029715) (lf 29138736029715)) (node (lf 11611234469) (lf 105565599039546) (lf 11611234469) (lf 11611234469)) (lf 97926090784102505085681668) (lf 105181121517887267174711324)) (node (node (lf 7969822186296669536392) (lf 3277079) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 33538661834789) (lf 138554572243056) (lf 33538661834789) (lf 33538661834789)) (lf 58829979639883) (lf 123709890961617)) (node (node (lf 1318945) (lf 12080685108) (lf 1318945) (lf 1318945)) (lf 32439015923739) (lf 53331750395977) (lf 136905372803273))) (node (node (node (lf 1417361) (lf 62129454063665) (lf 1417361) (lf 1417361)) (node (lf 128104447402149) (lf 1187940) (lf 128104447402149) (lf 128104447402149)) (lf 292768064666533920) (lf 136904298930377)) (node (node (lf 117108525703317) (lf 140754468831420) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449468971) (lf 12885721152) (lf 7449468971) (lf 7449468971)) (lf 47834058006599) (lf 139103053717661)) (node (node (lf 102815008776339) (lf 3309867) (lf 102815008776339) (lf 102815008776339)) (lf 101167217803412) (lf 1053962173398221003) (lf 6778806307)) (node (node (lf 8264866511433774596240) (lf 1089636) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1548349) (lf 8855378520966094717072) (lf 495455339820105770)))) (node (node (node (node (lf 9518817198302440767492) (lf 68727060930661) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29139809902627) (lf 12483354682) (lf 29139809902627) (lf 29139809902627)) (lf 106115557187741) (lf 46734747664404)) (node (node (lf 1695879) (lf 141303419314353) (lf 1695879) (lf 1695879)) (node (lf 58827831894059) (lf 131951596797976) (lf 58827831894059) (lf 58827831894059)) (lf 7121298999747529801888) (lf 122610379350171)) (node (node (lf 711652314142883974) (lf 3187075) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 62126769446953) (lf 136353669906516) (lf 62126769446953) (lf 62126769446953)) (lf 57729796874249) (lf 6376054815)) (node (node (lf 10805813403) (lf 3260747) (lf 10805813403) (lf 10805813403)) (lf 8120639513) (lf 15906513101) (lf 6644359207))) (node (node (node (lf 1122437) (lf 139104396091565) (lf 1122437) (lf 1122437)) (node (lf 810740302977712260) (lf 15704580202) (lf 810740302977712260) (lf 810740302977712260)) (lf 9298023808194401697948) (lf 47834326425623)) (node (node (lf 1812111379) (lf 991336) (lf 1812111379) (lf 1812111379)) (node (lf 1053944578930204834) (lf 102266661453876) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 13356277955) (lf 51133398294557)) (node (node (lf 119307280507029) (lf 3326221) (lf 119307280507029) (lf 119307280507029)) (node (lf 8855301943827497287824) (lf 128657893703776) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 128107132035209) (lf 436900847076114464)) (node (node (lf 6375596059) (lf 3187075) (lf 6375596059) (lf 6375596059)) (lf 136901614280873) (lf 16040730831) (lf 8121032745))) (node (node (node (lf 110512261243017) (lf 7449960527) (lf 110512261243017) (lf 110512261243017)) (node (lf 95668720124038) (lf 12886089792) (lf 95668720124038) (lf 95668720124038)) (lf 516143) (lf 123709622509769)) (node (node (lf 46731190542357) (lf 2072701) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685025453) (lf 119859250413626) (lf 12685025453) (lf 12685025453)) (lf 117111478853827) (lf 123709890977949)) (node (node (lf 32437673631771) (lf 3277083) (lf 32437673631771) (lf 32437673631771)) (lf 33538930286613) (lf 12175328519692063703115) (lf 123709890896033)) (node (node (lf 53330676293661) (lf 12885991488) (lf 53330676293661) (lf 53330676293661)) (lf 279256166205571098) (lf 101553901283135817486237712) (lf 136355549880520))) (node (node (node (lf 1679517) (lf 508966138500743216) (lf 1679517) (lf 1679517)) (node (lf 128104447402121) (lf 16107315312) (lf 128104447402121) (lf 128104447402121)) (lf 106115691421881) (lf 8265118743802991411352)) (node (node (lf 7822122132367603810436) (lf 1153060608667254972) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819243183) (lf 138551351017536) (lf 12819243183) (lf 12819243183)) (lf 5839118407) (lf 9298167940976811278492)) (node (node (lf 837756402579759250) (lf 3260721) (lf 837756402579759250) (lf 837756402579759250)) (lf 3422871575) (lf 5167996997) (lf 7181459523)) (node (node (lf 1335331) (lf 16107217008) (lf 1335331) (lf 1335331)) (lf 68723839311931) (lf 6107603027) (lf 130307900137643)))) (node (node (node (node (lf 1204359) (lf 68727060930605) (lf 1204359) (lf 1204359)) (node (lf 55528357437477) (lf 13422878792) (lf 55528357437477) (lf 55528357437477)) (lf 139100906021045) (lf 121510599237781)) (node (node (lf 927837191354318982) (lf 9445818464107210014896) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 10994736881380318609451) (lf 102265856147496) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 9445602264933327044768) (lf 999920078253801626)) (node (node (lf 1253401) (lf 3260675) (lf 1253401) (lf 1253401)) (node (lf 106114751783085) (lf 14362116182) (lf 106114751783085) (lf 106114751783085)) (lf 468418346611163144) (lf 123710025162959)) (node (node (lf 10805813397) (lf 3211601) (lf 10805813397) (lf 10805813397)) (lf 31339638497305) (lf 8707854109071898132676) (lf 57181181886502))) (node (node (node (lf 73735) (lf 1135037413930401964) (lf 73735) (lf 73735)) (node (lf 2751782947) (lf 16644104312) (lf 2751782947) (lf 2751782947)) (lf 1564735) (lf 51682885550102)) (node (node (lf 3422740499) (lf 8121024568) (lf 3422740499) (lf 3422740499)) (node (lf 7315234859) (lf 117659824472116) (lf 7315234859) (lf 7315234859)) (lf 1613893) (lf 68725987057749)) (node (node (lf 119307817394325) (lf 3260687) (lf 119307817394325) (lf 119307817394325)) (node (lf 3557187619) (lf 15704342628) (lf 3557187619) (lf 3557187619)) (lf 8560226109437932765320) (lf 123710025212113)) (node (node (lf 14966595743) (lf 1187845) (lf 14966595743) (lf 14966595743)) (lf 136902151184537) (lf 14966972615) (lf 62129454227497))) (node (node (node (lf 237585) (lf 909359) (lf 237585) (lf 237585)) (node (lf 31339370061861) (lf 14228267092) (lf 31339370061861) (lf 31339370061861)) (lf 105565935583406) (lf 119311441666201)) (node (node (lf 83418980732527781374738436) (lf 8389361724) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15906349229) (lf 131953878499386) (lf 15906349229) (lf 15906349229)) (lf 918844288368394372) (lf 139103053766861)) (node (node (lf 50031738707987) (lf 3195173) (lf 50031738707987) (lf 50031738707987)) (lf 270246767524986900) (lf 129206375243971) (lf 8302034753247350751392)) (node (node (lf 106113677910169) (lf 14228168788) (lf 106113677910169) (lf 106113677910169)) (lf 105016045559963) (lf 123709085573321) (lf 1117024664621220008))) (node (node (node (lf 385041) (lf 132507192107185) (lf 385041) (lf 385041)) (node (lf 101716705222793) (lf 16912621692) (lf 101716705222793) (lf 101716705222793)) (lf 106115691389089) (lf 1794139)) (node (node (lf 1677910035) (lf 141304224751809) (lf 1677910035) (lf 1677910035)) (node (lf 16040452267) (lf 123158724870216) (lf 16040452267) (lf 16040452267)) (lf 118211393167559) (lf 53332690034775)) (node (node (lf 1286173) (lf 3277117) (lf 1286173) (lf 1286173)) (lf 34088618868758) (lf 6241787981) (lf 59930162520133)) (node (node (lf 6644080675) (lf 16912523388) (lf 6644080675) (lf 6644080675)) (lf 68723570860077) (lf 5839151171) (lf 1071986469458493610)))) (node (node (node (node (lf 1597587) (lf 110016824881924623630434348) (lf 1597587) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 14362402902) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115557138589) (lf 990910679573102740)) (node (node (lf 401425) (lf 9445818463007429755056) (lf 401425) (lf 401425)) (node (lf 129204227498147) (lf 117659019165736) (lf 129204227498147) (lf 129204227498147)) (lf 5033730115) (lf 122060489179290)) (node (node (lf 31338296188949) (lf 3211529) (lf 31338296188949) (lf 31338296188949)) (node (lf 132504104607919) (lf 138552827412566) (lf 132504104607919) (lf 132504104607919)) (lf 114912455614601) (lf 1008928926708908190)) (node (node (lf 14832345237) (lf 3277149) (lf 14832345237) (lf 14832345237)) (lf 66524816023593) (lf 6376005711) (lf 7584161893))) (node (node (node (lf 1122439) (lf 7584211051) (lf 1122439) (lf 1122439)) (node (lf 335911) (lf 10201735192) (lf 335911) (lf 335911)) (lf 4362592303) (lf 14967038151)) (node (node (lf 10403094675) (lf 16712016089) (lf 10403094675) (lf 10403094675)) (node (lf 4094009381) (lf 128654940913716) (lf 4094009381) (lf 4094009381)) (lf 55531042021443) (lf 68725718556749)) (node (node (lf 101715631349897) (lf 3227925) (lf 101715631349897) (lf 101715631349897)) (node (lf 417811) (lf 131957099724906) (lf 417811) (lf 417811)) (lf 1663051) (lf 141302345490649)) (node (node (lf 12819095703) (lf 10201636888) (lf 12819095703) (lf 12819095703)) (lf 1116998273120764056) (lf 1712209) (lf 66528037642313))) (node (node (node (lf 368669) (lf 131957436268718) (lf 368669) (lf 368669)) (node (lf 3837174991453258285064) (lf 14630920282) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 1581121) (lf 123709622493337)) (node (node (lf 99516339626131) (lf 141304224653501) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719399) (lf 116561118134336) (lf 3288719399) (lf 3288719399)) (lf 1630279) (lf 123709890928797)) (node (node (lf 120407194837147) (lf 3162411) (lf 120407194837147) (lf 120407194837147)) (lf 103916265447573) (lf 129207314800843) (lf 9445746396616225063072)) (node (node (lf 123705863938201) (lf 14630821978) (lf 123705863938201) (lf 123705863938201)) (lf 104466222637210) (lf 132505178579145) (lf 59930565173323))) (node (node (node (lf 647199) (lf 141303419363537) (lf 647199) (lf 647199)) (node (lf 8560118009301034123428) (lf 105563317338136) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197744801) (lf 51133398212635)) (node (node (lf 5838675991) (lf 141303956250849) (lf 5838675991) (lf 5838675991)) (node (lf 8781505959783715651750) (lf 136352864600136) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 963883583378350214) (lf 6510338135)) (node (node (lf 6241361947) (lf 3293509) (lf 6241361947) (lf 6241361947)) (lf 3825639465) (lf 7315628109) (lf 57731139018789)) (node (node (lf 3422904355) (lf 1187975) (lf 3422904355) (lf 3422904355)) (lf 68723839311925) (lf 102157552558725185994768402) (lf 62129722712165))))) (node (node (node (node (node (lf 286739) (lf 59930565189677) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 12080021511) (lf 11476983971) (lf 11476983971)) (lf 95507501207548606221221916) (lf 51132995510293)) (node (node (lf 1695889) (lf 141303419347153) (lf 1695889) (lf 1695889)) (node (lf 1400875) (lf 123155503644696) (lf 1400875) (lf 1400875)) (lf 141300197728417) (lf 414381199000682522)) (node (node (lf 87421443301523) (lf 1157563658807279808) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737416605737) (lf 14227898452) (lf 35737416605737) (lf 35737416605737)) (lf 57729796874311) (lf 6376087631)) (node (node (lf 6241361941) (lf 3162443) (lf 6241361941) (lf 6241361941)) (lf 8120705081) (lf 15906480331) (lf 486444291670442020))) (node (node (node (lf 172037) (lf 139104127639757) (lf 172037) (lf 172037)) (node (lf 99517413531813) (lf 819207) (lf 99517413531813) (lf 99517413531813)) (lf 139100905971869) (lf 1761367)) (node (node (lf 1712273) (lf 2040023) (lf 1712273) (lf 1712273)) (node (lf 129205167022243) (lf 131952670539816) (lf 129205167022243) (lf 129205167022243)) (lf 6644359235) (lf 53332555816989)) (node (node (lf 88520954929301) (lf 3244301) (lf 88520954929301) (lf 88520954929301)) (node (lf 7084346957107568115856) (lf 136354072559706) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 128106595131529) (lf 53332555735073)) (node (node (lf 2214846487) (lf 3342701) (lf 2214846487) (lf 2214846487)) (lf 106115288703129) (lf 4058707078566841499718) (lf 7584161865))) (node (node (node (lf 79790579942186610048679940) (lf 7584211023) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 96218610196643) (lf 12482723857) (lf 96218610196643) (lf 96218610196643)) (lf 516155) (lf 119311441764553)) (node (node (lf 46730922074131) (lf 141303956054201) (lf 46730922074131) (lf 46730922074131)) (node (lf 12684992683) (lf 109963645616186) (lf 12684992683) (lf 12684992683)) (lf 97926681079912863791333380) (lf 123709890978005)) (node (node (lf 7969822190145161576584) (lf 3162395) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 33538661834773) (lf 138555109113976) (lf 33538661834773) (lf 33538661834773)) (lf 58829979607107) (lf 141302345474265)) (node (node (lf 53328528793625) (lf 12482723845) (lf 53328528793625) (lf 53328528793625)) (lf 2287666513556575436826) (lf 62128917192781) (lf 136905372803241))) (node (node (node (lf 1679505) (lf 508967238281003088) (lf 1679505) (lf 1679505)) (node (lf 128104984289447) (lf 15704342545) (lf 128104984289447) (lf 128104984289447)) (lf 292768064666468384) (lf 123709622395033)) (node (node (lf 117110136316053) (lf 140754468700348) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228243495) (lf 128655746220096) (lf 4228243495) (lf 4228243495)) (lf 5302198343) (lf 9298167940976811344076)) (node (node (lf 120407194820755) (lf 3178801) (lf 120407194820755) (lf 120407194820755)) (lf 103366241058964) (lf 1053962173398212802) (lf 876643)) (node (node (lf 8265006124671624773776) (lf 15704342533) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 35738222026805) (lf 8855446076609906966672) (lf 495454789460115498)))) (node (node (node (node (lf 1204357) (lf 62129722662989) (lf 1204357) (lf 1204357)) (node (lf 55528088969251) (lf 12885426183) (lf 55528088969251) (lf 55528088969251)) (lf 139101174472891) (lf 414377900465750036)) (node (node (lf 1433759) (lf 132506789224625) (lf 1433759) (lf 1433759)) (node (lf 58827831861283) (lf 136349643374616) (lf 58827831861283) (lf 58827831861283)) (lf 9445602264933595545776) (lf 121510733373595)) (node (node (lf 963853893275631750) (lf 3195139) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 91880723694654925561987088) (lf 138552693194836) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 468418346611163204) (lf 123710025195735)) (node (node (lf 10537361557) (lf 3293515) (lf 10537361557) (lf 10537361557)) (lf 35737953542185) (lf 14832738501) (lf 60480119652422))) (node (node (node (lf 1220741) (lf 1135039063399416012) (lf 1220741) (lf 1220741)) (node (lf 810742502000967812) (lf 16107044871) (lf 810742502000967812) (lf 810742502000967812)) (lf 9298023808194401632412) (lf 51682885648454)) (node (node (lf 3422724115) (lf 8121024568) (lf 3422724115) (lf 3422724115)) (node (lf 1417261) (lf 105565196386356) (lf 1417261) (lf 1417261)) (lf 13624713411) (lf 68725718605901)) (node (node (lf 119307817394327) (lf 3162383) (lf 119307817394327) (lf 119307817394327)) (node (lf 8855301943827363070096) (lf 131956428636256) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 128107668906121) (lf 53332622835744)) (node (node (lf 10805829787) (lf 3219847) (lf 10805829787) (lf 10805829787)) (lf 136901614280857) (lf 13893198023) (lf 7047028777))) (node (node (node (lf 6198790635083801870468) (lf 7449960527) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1384489) (lf 13422362641) (lf 1384489) (lf 1384489)) (lf 516127) (lf 136904298930391)) (node (node (lf 46732801155093) (lf 68726792364093) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906250925) (lf 123157785346106) (lf 15906250925) (lf 15906250925)) (lf 117111747289283) (lf 121510733455565)) (node (node (lf 50029859676187) (lf 3211553) (lf 50029859676187) (lf 50029859676187)) (lf 31339638464533) (lf 120410416455883) (lf 123709622460577)) (node (node (lf 53330676293657) (lf 13422362629) (lf 53330676293657) (lf 53330676293657)) (lf 270248416591036442) (lf 114912858317001) (lf 136355549880488))) (node (node (node (lf 1679533) (lf 132507192107241) (lf 1679533) (lf 1679533)) (node (lf 97318121808009) (lf 16643981329) (lf 97318121808009) (lf 97318121808009)) (lf 106115691421857) (lf 9150593986187843240088)) (node (node (lf 7822230220957683957892) (lf 7449862207) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040468655) (lf 116561655005256) (lf 16040468655) (lf 16040468655)) (lf 98530627489893313900199942) (lf 9298154428528259072156)) (node (node (lf 981871590655615122) (lf 3309873) (lf 981871590655615122) (lf 981871590655615122)) (lf 34088618967078) (lf 6241755211) (lf 7181459491)) (node (node (lf 2617548835) (lf 16643981317) (lf 2617548835) (lf 2617548835)) (lf 33539064504365) (lf 5704933443) (lf 131407411765419)))) (node (node (node (node (lf 1335431) (lf 68726792429645) (lf 1335431) (lf 1335431)) (node (lf 55528894308389) (lf 14227767303) (lf 55528894308389) (lf 55528894308389)) (lf 139100906021037) (lf 119311307415701)) (node (node (lf 1187857) (lf 8892402629997261095088) (lf 1187857) (lf 1187857)) (node (lf 102816082665643) (lf 105564391079976) (lf 102816082665643) (lf 102816082665643)) (lf 9445602263833815416992) (lf 122060556427418)) (node (node (lf 18143619768341) (lf 3293443) (lf 18143619768341) (lf 18143619768341)) (node (lf 132503030849709) (lf 128657222615126) (lf 132503030849709) (lf 132503030849709)) (lf 468418346611146760) (lf 123710025162911)) (node (node (lf 12684894365) (lf 3244369) (lf 12684894365) (lf 12684894365)) (lf 66524279119913) (lf 1695823) (lf 60480119423014))) (node (node (node (lf 188423) (lf 1135039063399170220) (lf 188423) (lf 188423)) (node (lf 2751782947) (lf 16912449543) (lf 2751782947) (lf 2751782947)) (lf 4362592315) (lf 423386199232135190)) (node (node (lf 3422773267) (lf 17249018089) (lf 3422773267) (lf 3422773267)) (node (lf 3288703013) (lf 119858847760436) (lf 3288703013) (lf 3288703013)) (lf 46734143692867) (lf 53332555767837)) (node (node (lf 101715094446217) (lf 3326223) (lf 101715094446217) (lf 101715094446217)) (node (lf 3557187603) (lf 16107044964) (lf 3557187603) (lf 3557187603)) (lf 8560262138234951729288) (lf 141302345490653)) (node (node (lf 10671579287) (lf 1089553) (lf 10671579287) (lf 10671579287)) (lf 136901614182553) (lf 16040714439) (lf 66527500738633))) (node (node (node (lf 368657) (lf 132507192090831) (lf 368657) (lf 368657)) (node (lf 57727649128485) (lf 14362001425) (lf 57727649128485) (lf 57727649128485)) (lf 105565935583390) (lf 136903762043033)) (node (node (lf 86321931657363) (lf 68726725247036) (lf 86321931657363) (lf 86321931657363)) (node (lf 8707709976289488486564) (lf 136351925076026) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 954873085387358340) (lf 139103053766813)) (node (node (lf 10404224882845128286226) (lf 3227941) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 252230719546621972) (lf 129207314784459) (lf 9445746397716005191840)) (node (node (lf 123705863954585) (lf 14362001413) (lf 123705863954585) (lf 123705863954585)) (lf 103916399583387) (lf 132505178595529) (lf 1925227))) (node (node (node (lf 647185) (lf 141303419363561) (lf 647185) (lf 647185)) (node (lf 128105521225897) (lf 92369177608216) (lf 128105521225897) (lf 128105521225897)) (lf 141300197744825) (lf 52233044189259)) (node (node (lf 47830433718291) (lf 141304224686305) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819226791) (lf 13422592072) (lf 12819226791) (lf 12819226791)) (lf 118211393151171) (lf 6510338139)) (node (node (lf 2214830107) (lf 3350935) (lf 2214830107) (lf 2214830107)) (lf 34088216215574) (lf 7315529805) (lf 59930162520101)) (node (node (lf 2886000675) (lf 139271) (lf 2886000675) (lf 2886000675)) (lf 68723570860061) (lf 5839151123) (lf 129758144315562)))) (node (node (node (node (lf 1597603) (lf 110016824868412175078228012) (lf 1597603) (lf 1597603)) (node (lf 88255274414894044026257412) (lf 14630469639) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 139101174472885) (lf 120960776315028)) (node (node (lf 663569) (lf 811091) (lf 663569) (lf 663569)) (node (lf 129205167038635) (lf 119858042454056) (lf 129205167038635) (lf 129205167038635)) (lf 5570601027) (lf 1810525)) (node (node (lf 252219172996694036) (lf 3227913) (lf 252219172996694036) (lf 252219172996694036)) (node (lf 106114751766697) (lf 123159932829786) (lf 106114751766697) (lf 106114751766697)) (lf 119311039013061) (lf 1008928926440472734)) (node (node (lf 14832607389) (lf 3342685) (lf 14832607389) (lf 14832607389)) (lf 66524816023577) (lf 5302214727) (lf 8121032805))) (node (node (node (lf 1237127) (lf 62129856929839) (lf 1237127) (lf 1237127)) (node (lf 3154436131) (lf 11274616849) (lf 3154436131) (lf 3154436131)) (lf 4362592287) (lf 122609976533143)) (node (node (lf 10403111059) (lf 16712016057) (lf 10403111059) (lf 10403111059)) (node (lf 7315234853) (lf 131953475846196) (lf 7315234853) (lf 7315234853)) (lf 55530505183301) (lf 68725718556701)) (node (node (lf 6789122479188201341064) (lf 3277077) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959840803) (lf 136355146301546) (lf 3959840803) (lf 3959840803)) (lf 43435877294147) (lf 123710025179297)) (node (node (lf 14966579351) (lf 11274616837) (lf 14966579351) (lf 14966579351)) (lf 1116998273120665752) (lf 53331750412361) (lf 66528037642281))) (node (node (node (lf 630829) (lf 131957436039342) (lf 630829) (lf 630829)) (node (lf 3837174995301750325256) (lf 15033171985) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 35738222010401) (lf 136903762026697)) (node (node (lf 117108525670547) (lf 141304224522429) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228259887) (lf 117660629778496) (lf 4228259887) (lf 4228259887)) (lf 43435608825923) (lf 139103322218701)) (node (node (lf 102814874558611) (lf 3195179) (lf 102814874558611) (lf 102814874558611)) (lf 103915996881045) (lf 129207314768067) (lf 827491)) (node (node (lf 123708011454621) (lf 15033171973) (lf 123708011454621) (lf 123708011454621)) (lf 855787295844155546) (lf 132506252353741) (lf 59930565173291))) (node (node (node (lf 647215) (lf 141303419363505) (lf 647215) (lf 647215)) (node (lf 8560081976655523119240) (lf 109961363914776) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115557171361) (lf 50033349713947)) (node (node (lf 47830836371475) (lf 141303956250817) (lf 47830836371475) (lf 47830836371475)) (node (lf 1450033) (lf 138551887888456) (lf 1450033) (lf 1450033)) (lf 963883583311200390) (lf 53332690001951)) (node (node (lf 2214830101) (lf 3342661) (lf 2214830101) (lf 2214830101)) (lf 3825639449) (lf 3984911095072614334532) (lf 59930162274341)) (node (node (lf 6644129827) (lf 10200743943) (lf 6644129827) (lf 6644129827)) (lf 68723839311917) (lf 1744981) (lf 68727060930667))))))
set_option maxRecDepth 524288 in
private def p2460513 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x83c10a8a690ec227e44da8097194a29646538a510cbe19943358a5514c228f426184bd0bd6031c30586b700c2248c486890b1957003419e88a4818f27e44da8097018e03345bb4ca991e2238a653c77d1482130452a8663147a011432d8a61097212fc6528a590efe085c522820f042a082c5348761194e32a4655836114ea32be20a8a49195b0ce44524ca9875232a40e78a4c9957234c1f28360994f198c51e865b14c229644fc89b5012e17dc006890b121a248c03081cb147a29641c48ca699530de4653c0fd02453296329864914a2130452a4ca388820dba650c3791161327e3b087fd0f621e02487c9af121d32760e6893192620202649c0fd0c65322e07e83728efb29a43b0877d14da1ff441d879d04161e0464984b50f3a322c52884c114aa196c5308c998b92219a645c0a7014a0284043808513fa194c3e5827f191614d23c9c33106e11df6105877d0f2632644638c9299371f9c3f285710a91326605280a1050a230c6494793814e02943be87930ff622743e38c92992f0de44594c9581960d523bec20b014a02843cd879f0f421df41428a7114a20eb432f86530cd6291452a8a59147a32360678bfc8f27082c53487610f0212d46468a51098229543c98c93915a29c2648c8b314e1323e1f384648f27029c05280a10c921f1c52c889b04fe13a441c82330f25323605380a50142021c04289fd0f9209fc29a828506f222cc53886531917093400f84fe9913248c0304c87842e2f12642c6530cd6296451e8c838bd63206067860a96ff24345bf4c7f89d218ba63ec89d14d931ee1fe88d498f3033c1aa4c7789821e0263ac289051e1a0c340815102aa151c2a08b76930f26b44c3442d895e160c26c442b885a01ac2154bf391f231cc5f1882b17e531ce47388e50dca30825f1c42317c531c60ef86e10ead31be2c980710dc220d2269c58f09a531b6595864f162931ae2c784d898bb31746358a990f6a2bda635c7c10f662a8a634c0a3014e2964530864f0eb5319e3ce8b1498bb317459b4c6593a21eec4f24c6398be20b44158b8d00e2318621188e698bf238c47284211719317657d87bb154d316e3d087a3153131660d881bd09252e3636b8b8c98af16cc2d4889a98ab0ec40f0814698a7199c3ad4c51883e0d8a627c7150ea5303e0cc8593181d31361c988b098970be41414c31913a0bbc4494c2d848e0a0260bc6f50e552fd64f3880313c52fc647388e506c606745b84bc993de2fc45e48c4706f230c44dd88a71196312c4eb4bc997e20de44f78c31137603cc4d88029004e2f2445b88b906620df41bd89bf1396240447a88ff13be27cc4f5835907ca0fcc4e38c2d139e01340a3847d09160f6c1428283040a0bc41264bc993de30c44dd89c3114e22e45e489d697e327bc5fa8bf113852f261d78bc897eb2fd461889bb075e312c5e4cbc9182d312e3318c16979326d401180e717920d8c624c2d106c9311e3cd8bdd13c53116416842511c930e621384251871310e274878e98831b444754c3f873222c261ec3ed079530ee1d28c0297d70e945f54c39905601c261bc02b004e30aa61ac40906c130ce1d28325091930c661889ef126f0e34458491b8102246c49b4c3181fa2fd2617c3f3079530b601580250b921e9c28b4c2b8d6a1842614c41511d5309e0b583e2984b103c4734bdd805600a45ee4c2390562272610c82b181d307e4208c1d8ebe1e3a60dc4e918331d7c3ca4c1797fe274a60ac2f70129304e26e878e9823183c4e94c0f905a01c2606c84b0f31302e36c8c0989a2186a4a3c9ad128d301e0e08458929326bc4a44c05883e239a601c3250929300620a83dc97ff00ac0138bfd8bd618325fdc3ed11a92fe638c855d0d392fde267861a97eb229c4eb4bf38dc6238a5ecc02b004e2f625f8c029004e0cc41ab4bef8f5a22ca5f6c79f11652fae192849697d31b1c34b4be787662f96192828297c710840384be18d4a23525efc4e70f1d2f763af878497b723dc4714bd98bda18325ebc41f092d2f5620f88e497a725344b1c9a912c52f4619983f306a52f3e3b48bcd8bea22925e5c33106fa0d5a5e4c61f0c420d8c0cf8bc78b1e01c25e2c4c10f092f0e3af87829783038430f4bbf883601c25dec5ed11492e962c28ba497770cc41aa8465022e0dc25dcc2db05212ede4c389ad12f12ed615387f897671d843fe87e497631d8440187e2975f200c5b54bad8ec21f9a5d5c587059201c25d4c5870d352e9e3498ba58b0e238a5d1c10302022e86121824516cf2d9c0064b9f8186182a5cec0c306ad2e6e1ee81c10d2d2e660b58696972f03f41b84b95898218225c9c23d06dd2e462c987f0971f0e1c4574b75801a08645ba4b8d8daa01c25c5c41916e12e263f987f905aa161c0384b8785ee08225c2c55700e124c6498892580c224464888924970720ec3c84b81921a03245bfc90b00192df62af87f696f70e4c4574b7981a22dde0068b7580c2242c4d6892296e70b241ed4b719052209c0384b6f88120f725b6c80d16d70ff44694b698ab212ca5b3c081121e26bc4984b65926202025b1c4af0fe12d863d888ae96bf03843104b5d84460d925adc0e70c412d665ab8b5515d12d5e1c388b096ab1e944564b5381ce0d925a8c7a516152d3e1bc8361169b0e041c38aae96972d2459c879d16852d263cf87a5166d) (q (ReplayFast.packedGroup 6 0x35e62f98d778ebe229268fca5d0dee347c1f284411aee232c67f88411a0a29426bbc37908ca118c0e7830d147a0edc5204d1f94ca23943fd80a701421e744208d7109ba219c43485c9061a294452087cb0a7133d66608d7719221b6c5308a5d0dee23d452688f114da237c283869f0be61a0c0a58cf519fe29446b480a70146028429985390c321f2c520830d08d223140a48d1e9aef324436d8a6114ba1bdc47a8a4d11e229b4283869f1aee35e467f8a509af30de405380a3014214cc29c86190f960524520839b147935de5328d7589ba35c63ce8c1e9923141c39980a70146018c033869f0dda1d6c6488d7114e13246532850700c6019c3768733014e028c3ad8c9119a229b46b9c7b11159334648188fd149a0e1c5384c918e66029c28380a300c6019c376875b192233446b98a7099a3299447e8cd09ae73454648c733014e141c051806300ce1bb43ad869f192235c653a8d6f94ca23f45368d6d901a234267ac435087633d26b5c83d10cd35a626e862e9acf23cc3ad4d658f4e310a6b1c4e91ac317242874d5f916e2392663c5610fed31a61cb88b48a0f1ccc28387230e8e331c52c8c690c9a19445388a51147a0e346aecd5914c9356e1c688b29ab31edc4594cc7998e29c42838669147a29746abc5f31aab1c1465f4d53814a028c1d48bd69a47348c2314d5187ca23926a7c7610f053536450836e9a8f0dc45d1836e926724cc0404d4581fa13a43194cf78f5622b2663c50700c6019c4588cc70dde19741c68a3c998f1d1c1c08cf71489141e52e80a30142018c0338a610dd21bb46638d451a8e04fc1bc866314e2192c52c866114a21a7c2f986f50c5e22d428387289a8f29846a38a710cbe19245288a591a9717cc37a8c7e9a8f28f43098a610d3e1bdc6a3864714a230fc52280a5014633fc3958a6d039e293447c841f092e2fac1bc8ce3148135266878a6c9a8f298437b88ab14b219c42f980a7014218bc26e8c7d0a69351604189fd01e6351431d81109a8b1bdc3258a591a8717cc3184d41969a22ca69fc7ff11a1330e00e816b198534f62998a509a770fcc46a4d3596ae29c2399cd350e66021c041871f0d8e1c8269cc79b115d34b605380a51a5934d669a8cfc9a6f217c3f84d358e6634ce4588d31814602841bc8381071a291451e864b01ce0522697c0a5014633ac24b4d2d913a34ae3fd88d09a5320ec693c7670f1d349619883529a470f943fd88e499bb137466e4d1d81863472690c0e106cd0eee1dd80e7077d347e0e78a3c9a3b12d43104d17842e2f0a399cd170e65346e10b878499e333c45384d19814e029444d88db112d345e6788cfc9a2b1e7c5324d1384a221a2688c7fb0f01343e3de88ac9a1b0ebc1d48a3d1a172934684c1cf0e55341e06783569a0b1e6c3e58a651482340e3af8d01847a1e4267fc5c90e5133f64538a7099f7085c1a94cf99042218267bc0a501460de41c38bd714991cce04380830e661c7a67ac3dd149133be5ab8a4c99d30e044584ce78bd631fa399c73314aa29646748a7119ce1a7c6778cf3926e28f2678ccaf14c933be05180a1028233b60618ccc99d329540508ce7014633a40a38a3d14b217ac3798cbe99d70f9446a4ce994b22954379869f06f233a45228ceb147a0edc1da8a41149a0cc411e8ca299d733a46418a4499d317ac1d78cbf1479339e52a86f301e62964672c5eb0c61338e3e188b299c30c344344cdf8bd6182266ec8390f1d336e3b087fd0f0533666578a7099af1edc4564cd58d6a2342669ccbb14b133463ce8a6c999f1bf43944ccd8bd6182a665c1c70e5d331e0338063198d332636588e6998f18543744cc594e229341cf88b09987158c34e4cc1914e296265fc0fd0c6132f6425878e997717ac35a860a9973029405180850106116c24a4cb786720dc2658c5c910d932be3cf88ac995710d42238493081e292263ec79b11592d4e42587908efb1ee445640c781ce0d9a04bc0c714e21df452087b9192e025a4fcc4bf0f01235e2fa8b7e812f025c0638a710efa235c52049b59006236246bc7b90416085c5228b5311ad248e07e890d886e0dc2337c39d1165025e0638a7118fa1df452087b9042e29141078215041629a452a8ca5012e29843378cb10982294433388d7874228f2337c77d1482031c65b40978ec229542f5862704161c8c33780970c12182c3bf80c306ca0d9c65783e511ae29d204bc7610bd627e44da80970d6a1adc53a8061124624344858caf196212f46554caf827632bc1b34c7d818e29c43be8a410f72296464b8c7c996f29c43dc8c9698fb1df452080c714e21ee410b8a45041e08541058a6913f226d404b8c7d147a1954325865114a2295453084c1194a0d9406186110c1a32d635b8cb38bde17c45bb4c7d8efa29040638c7d14e132963b0880509861e0263ec7b907430e8445a40c78efa290410b8a45041e08541058a690ec2329463e8cb314b2194c32b864914a228f452a87bb0f021fec40188050ffa29d45368ca90d3e184430485ef018d32ce6588a550cbe29443dd8a690ec21e043fd88030ffa29d45368ca90c2a0d92658c5eb0c1a030c1b24c7d94d21d8446388c918fa1e043dd8a510cbe194c52a8a590bd632c263ec0a7014a1fec3fe8c7c996329a43b0860d01860d9c1f28cad1492105453a8ca79006234a652c77d1482) (ReplayFast.packedGroup 6 0x2fc447288e7186a36b42c9822700e138e641088e49c6f076c24b4e35995e2c32719c5b90b56226a718c8950b5a2272716ccbf150138ae2ae85ba9c4f2a046ebc37f172d25f6420879d1b661d7c4068bc3183e0914433878111a60af42e4897c96a32d446eb4d5b809a05225a8cd5b14aa27547168b5107ca103c206840b161e01c43cd8e2b16160c942ee889d10462c1c6538b089baf2bbc6ad87a1160d2d467168e27064a356c3cd8a5516a22c341d98df3119619946eb4e279c5a389a717c7ed0d3538b67168b0d1ab61e7c5834e2d91fe2c2c6ad8e2b8f3a2c1a714c18d0921389e24783b319422c32712c84b1611388e14b82fc9c43064c1ee4e1f83760f7270ec5df0eb1303e4728c0f11cd386e411882500e138665b888e49c2f0a7c1ed492f925e020270ac5510fe1384e16482aa9a4f13a46934e118d76383e20288d48197032c20283549c13061c1aa4e058d262c0a495c061134224aa700c7050be618ba6dfc89f0f01356e6ad8dbe9b9f1ffc4694db78d4a2c0a6adcd5b14aa27541d988a71c0238147048b0b064a123c1f28409081a102c5598071064a382c41c833116020ecc57784e90f2e36dc119836b1b9d38363a7889c9c1722542c6889a9c13229c58083b31c02210470288cb1ab62bbc2748e09160a19a454080fd1b6d382664c8df7160d381e0da84949c0b229c5808d5b15de1f1c5838b0b1c0713a460f4e019ab62bbc47f88f512022c2c5878b050b923804433880d160d380647f8841161537fe19880fd06fe0dca6fec75f160d25f624d897c921f243c006497d90d2219c187857312de13144d0897c9ab7356c1d98c97161924461878061122225a24bdc9ab12f50b7e16f82dd06dd37e61f283da9b9b030c1aa4dc7914632fa6adcdf91502356c6fc8b071b8e286452a89d50f96232c3328dcd05fe0c945858df71bf721044344dd79bae12426e6c48f092a1024206840b1b8a07941f1808f1bde373413e4df99b8e37cc6df4df78ff620345878df5881e23926f9c7cb0cd6232a6f8c0bd031e03ba6f7c205045d37b6026813e9bd716f426e853890db081c1ed47278e4e21b26f4c04d0cd6051a6f3c6a511a1379634f872a9bc703f45404de1846609f26efc7fb11a537761f288d29bb70b141ed4dc79b8e2c2c47f8dbe9b8f2c1c280824f1b7e210422e8a5313a623d4587880d1b8e25ec4d58bc31b66234c434896b048a0af41874dd984861dac3c84d5b9ab62c326ebcdc507b9375615383da9ba70e044574dd1881212426e7c353041609f26e6c2070499372e3c188690f22082c17f823304f537264538b009b7b13746de4dc790821d7c3c08c1f10ce15cc24d84c49b8b06bc0c681e49b8707640b481c29b8330fc5404db79b6e1e3a6dfc8ad161936f62de85329b77156c2594db98be62c0a6dbc89f0c6536d648185e1113520c61f183db03222e22417c82f00de20c24c0c9ad130136ce3af88410f2136c63da8ce09b5f0ce422383ca9b5b01b403588329b571b444738da98d2e1a4c16a8191174a01c222bc69f0da21cac37a8ab688ab115c04784549b4f22843c74da595422cbc567830d0876118a6d1c6e50dc601c26d0c6df0dc201c26cfc6fb0e5e166c3174d9d80da01bc2144d9b86ca0d840cd80ec9b331d9c4524d9795a60fb45734d958b1a178a6c9c75f18ed30560208c149b2300bc01986209b1717b45ca4d8791c622740cf8d83859a10a26b7c6490c3d34f60c8869a925f26b44974d1b895e158a686c02f0336308261cc9e518722aea685c02f0066188a67cc33306a532166428bd70a0e342c36886cb14c21a7c52a85eb0dfa18bc69e84b50c1132165eb8d0b0a0e1b4452a869f0d96298467c8d0d148a321468d8a509a1b2f5c68585070da229543658a610dfa1a7c2f580a30142182c318872b1a1a030c08b80f3027e28f2696c117199933e62838d0b0da229544788bd70d96298467c86fd0f8a339c5284d0b9b0629b42838d6f0d8e298453a8bd70d3e361c3318a3d1a5a232446186fd1a5e342a696ca750dfa34b447f8d0a9b0f360c536869f17ae35bc53a862714ca361c3af8d8f14a213a46c5878e9b1f1f146604d8d900623426c3c79b0f42361a6c5c839014e02946c58d2b112d362e41c80a7014a34ac45b88989b131e6c3d38d879982294269ec0a7014213742748d3c9b0b1e743c04d838d3e35f66be8a749b0313a411e87969aff20345324d6f94ea2f5c39980a70146018c033869f14aa1bc46b7875b0cca29442f58b9514c935be34f8d6e9afb35b45324d1b94da1bf467f4bd794b22f5c67e4bcb842e2f2a677c75f0f46346a5ebca5917ae22c46778733014e028c03180671a620e343788a3d0ca21d6a699c76710963402677cb5514da34cc4818cee9a67018c0338d330de12f5e5aa8a6d116202940518379070e0e045268a4511f22f5a6b3c75f101a31da68fc8390fe534661d8848c9923073c39845078e66029c051806300ce141c64886e90dde1d6c6b38cf591f633bc5384cf1842e0d5a660c0a7014227f404385390a76133427f4c9199e2324436d8a6119ea2994283869f1a3e29b4534875f198233e605380a5010a021c68c8cf9113933063cd87c50f1e29442748cc094d3029c0528839113220844258a689a3f29745328d1f1afa2932655c0a5014632aa6becd53148a229c52c8d7b8662))) (q (q (ReplayFast.packedGroup 6 0x74475ec91912a13aee00689849d730ccc6bb4eb7963e2a7c588837d0bd6085c52d8a1f13b63ad619988a506ae33e43b1876501a203241f78b7f19123ace35984c30c1125264a48b64873b22c41c9ceb3073a0e4c5494eb3952e0e5c5574eb191623abe1c5838115253ab61cb88b09d570f9c5104ea99d4e2c7c3828b129d4f1bdc37e8b109d4b0ce41b74ea396621a945934ea18b5616d429c4e9f854e20c274ec5c70b8624c274dc51f0a4a225a74cc0e9083a0d8a74bc0fd0c693a561c6838b14ed3a4e30c84af0d353a460da81e49d1f0bd417c82089d1b0a9c70d87f29d17386c3f84e89812616c43fc8a1905513a1e3dc88b49d0b16d42d884b29d0706fc0884e818b5617a273fc1cf0e592d4e3b38b529cfb20ec3f14e7b837605b273cc08701061c7a73bc75f10061e0273ac7610f01397e72f8b3d10062cda739c5b910be39c6047871e9cdf00c401783649cdb0234044871e9cd721dc44087f09cd313342994e67837e044a732c83b1659398e3da87bf1671014e05080529cc30e0c1c28a769cbf1ffc4068b349cbb039430f4e5981fa2a12506ca0d1cb2234272dc621033a186a518c7330d9e28c272cc8d307e62ae43528ab69caf0ca41678e5585861fca729c4af099e37ba516c01b1459394669d88d1101a2aea727c06d02d938f631683729bdf1fc450c8836845308141144a398f7e22ba51ac21717a128c634586d3143201c2516c0e114530d941b182d1045528962af85570d16135430d4a0d941a2342510c333071e33ea50ec55f096528663f882c90ff108a61628228942b0ce421b83831725283656786a51599282610a8bc2804327b40104a0593b22832500c9d5141127f64e68a0493eb27d450049fb93c227f24f4c9f113f526c64f489b0935f27444d749ad938a26b24d5c9bd135526a64f289a8934327044d0499b9392266a4c7c9dd131d26364dc898c931326dc4c4403d805a00f24bbc02312ed28460188dee812b0ba471e4053805a014a027c02d009d014601680508093026402440478132011a025c0990095012601a8048808f00d4023404b806a012a00cc0190129005e00b8094802b005404a402194620082506ca1d0041282650c8020940b28440104a01947200824feca25004127ee51a8020936328b401049af942a00824d6ca09004126ae5008020935328a401049a1940a00824cdca0d0041263e5108020931b27f4010498993f60082045c08b0041022604480208087010c01040418082008201ec03d004125de4d88020811b0234010403f807e0082030c97700c100364bb800c92b725dc4ad492192ee248248bc9a1122d25b64d0898e810326a404049199352246248ac9a91229257e4d4898c92bb26a44b649139356244a4abc9ab12ad250e4d58942927b26ac49e491f9356247a4aac9af131124ee4d7895e926b26bc4aa492d935e24ea494c9ad12b917f64cd85fc810324d40404061925a0182493c92700c124664948060801b24640064917922e003248ac9150019244e489800c9c9b164c0384e4b8bd632fa724c76117792eee1bf8bba9b271e846c94ba3806e2e8a5d0c0391741391e4588b30981f028c6074d678f4e359a722c3991165318e47c8c62921700a44854d8f8cbe363a606c767181937ce1db8df29b671e746d94de9876e37a268bc7a31a2d31c647d8c70820b00dc0824311813a0c420e8c09b03a1035601380d4861f0274187421f8052087a10dc02904350876014821c89df00ec27744c78056131a262c02b0989132601584c88b97027c2e54049804a0122023c025008d173604f85cc8097009402540d3804e034a6f7c2c51bdd390e47a8df49c830ea461a4e3d814a38f26a9c8f51aa536560538d9489a700cc2694c6b806631aa2f4c0a70bd113fe02184fe89f7010c27d44fd808613f227cc04309f1135e01984d680a700f402945e3814e178a2f3c0a70bcd179605385e481d700bc07540ed805e03b2077c02f01dd0ca60528328864f0294193432d814a0cb2197c0a5065d078e05181e283d3028c0f4404f807a013a0f5c0a303d5014601e805097730ac45dc41e581460792086c03f0219044601f8110821f00fc087424b8082092a089c03f022503c601780f0865702941954231806208c20f3c0a303cd09260208248849b010412644d98066136226ac03309a9136e01984da845f00c4117422b806208aa116c031045908a601882289b8b028c6e24df1805e37c268dc5831a3510b6019842c9c7f088c11382aa92171d7c3b4876b001a087448589ad12a538f6161832a9c77073c1c884649bef23e46fb4e35809a051a4bec97d1c6a2c1a702c55d0d25307e2ae87f696a3173c299497d96a2286452a845108a602544ea83b312fa0c9447f87c718ae38c446587fb1c6637dc5878c1f160a19a4332805105060a14101824c9bef103c6078496983f234434f86a51c092fc62078cc892fb25f4582890116a22c2c4538b010766286452a845108a602542cb843514a6274c50b8bf115660cc45e78d4706fe2a046f98aef0f4e13a460f8b0697e30ecc61a8b0704161e743af8df70f0525f65858bf112fa2c3a5f8cb0b1c762d4421a88a716021bf41d98a5513aa103c5f888e715661a7c1988cff15de37cc713497d88ba093c52989d312f938ee22e824f14a6274c47a8b0f12fb25f45834bf1881e) (ReplayFast.packedGroup 6 0x3abc5544f8186fa095a302c83d167d095e7b182571f0622c47c086049d6b13043dd8609113e2f12302cb3914de28cc53889f113de0ccc75a860506ad3e0610b88b116713d6625088a48c0b227c30287870ff6317a474cf8111d112ee2f784bb0c11095e7b18f830cea3d641f78f4506663c6421d83e712ba118c1e583c919f20d54180825703e2032445681591466252c4a6891312c63da41494f8391622aa27c0c3e507963dfe0a586969ec73be47b14bd382b22f4c1494f7d914e2c627bdc84115d13de62f5862f00763b227bbc6d718c13dd645389d89ee7229c58a4f71914e2b7a7b7cee31d7e1caa7b6c86910ce0c0c74e4f6b84a23a927b4c5ef1ecf1db44524f65914e2a724a4c29d0fe514fe54b837b07ce10ec50189bf147e19d467c895d129214fa4aec3e7039211924a4c219154514fe7a2833308760f9c4a4846307960f2467c835500fe02b40f88159129625344ab891312ba246410e84bd06221acc29f880f0b8e15fa7b1c3331546229c3af8a9d1ec317ac4524f4586660fc4770c0d106a92526199843b07ce0f2c1e4835508c602b40ac82db129132ae1728cab1e8a3b827afc1b509253d7600c801500813d4e02285169e8b3d147a98b0c9eb7203c2e388669ea73ab454d4f458da2342c7a28f53072e0e3c5388aeb13ba318c59c8b43042e398c66d4f539ea63d127acc8b115d53d5e10b87889ea71b4447383e5116233e47a6c21716713d1636888e711c6342c1e08a41155236a445883931a7b108c5f18ba50b221a6c69e862299570b946558f049e3f229c58e4177866610ec0bb4cab99563c7c54d4da991ce36a44714f1f960e275452a82171d562b746318b0b0f6a336c5848edb9d8e1b5436b8eda99570ccc1e08d15114e32aa6d5c5b11a3532ae36888e711c60b541f283c100c639e421486971956052c1e54d158da2239c47182d51a1636ac68a819b00e22e9434d8d3d817a39ea68ac2d50da2342c30f86230cbe164426a8071095e34f2172c2e51a2a229c78b4d159a2a3c7c4994eb5842e3ad268acd1505ca3d147a98f4c9eab1adc359892487df0ccc1f74f539d5a3d127a8c3571e9f227c30287849e9b0ccc4538b0d13de28cc59385ed0d421bdc4528c810d061a040a8815502a62ce42548eab0ec21d94487800d129e26440e8872d0ad616642a54f4b8bde17c45bf4f498d663c927a3c7bb17893d164538eb69e871ee43374f418bf6244a743c3971d0d3cfe40e8061134d3cf63fe8f3b8b9235aa79cc2171a3b1e1468e83569e6f1db479ac5f911493cce11b8b669e630f9c1aa4f2f8b7a2262796c64b0c35345678f8f071e2e34547934f2b8d463c9268ac8ad11621eb468a87a5072627045f98aa69e533abc4574f279df22aa2792c5c50e513c8e5548efd16853c86186846287df0fbc10983529e3f229c1724f1d967a172457c4f1b930e322278cc02700520d5a764c5eb1d92229278bca9315823c561c588b09e2722b45984f11915a2c9a787c5eb1b313c3648a89449e17339c5794f09819e1a843054f0795863c1677c8aaa9e0731fc57f4f01942a2aba77fc23d06720e0c1b74efd861a0e3c2314efb876a232a77cc333088e3bde1be8b9282ef0f9c1aa83cb1c7611940bb80ad034a056406a8ef5927a252a779c44706e13bc61bd83549ddf2afc776c7bf11593bae07286249d6f3ac455442e587823adc1728b3b15462aec58a8b21066617cc4528eeb15ca10ec1c783e719f2118c128836e9dd727945328edd1dd31d9c59a42e587820b9475b4ee1968e3ab45554a5d8896112449849dd93e229c476e8b3e92672a847568b3085cb17fc75482e513b22c7454e89d714b2295c50d8b11156a2c4c755821706662b7c76e8b170ec222942fd85f9088e0df41b7837119f20d5c11a83f107de244c5bf892712721a8c06a81170e550b962ff82e513b6287c4ee8a9f14ba2adc5948eab042e0ccc5708edd16461d8445285f50bee111c1be836f06e233e41ab823501fa0fc4393c0d5122a24fa172c5f305ca3b8222bc69f11ce238c1f287fb10422afc3da830d0e4e119a172c5f31dce2a4c5618cad1486281c52289c3138a17cc45087630eca1d8455e8edd155e10ec31782e50d3e115c6d186810e521a0c0e682af0ad6168e0aa8b7685cb290c50389c311ce238c1f287fb10420f2c1e48abf02a605546d889130b460b944994ee78be63ae2772c93d124d3b8e04f809b0e5d3b8659989e114c22a8455c8eab06662b8c76e8b2d1dbf1d844524edd9d8e1b943718edb96e22f8c4724ed99d9e1a0a76bcb2b162a1bd45904ed594ba006400a8017131d3b263178ec90e513b4e263800d12fd3b26253860b0c12032428185731d913b4619988a49d6f3aa475b8acf1592271c5058ad1155a2b3456586a10bda18246668683097a03440648ecf8c621d7c0d488a502ae0cd4766c91312953b2e0d380b302ee055a75bcea91d6e2acc5498ab91576270c5038a43156e2ad435085ed0c121a0c34084c3097a05440aa862f0b3e1d7c452833f1226262c49387a30a96201c5044eb786663adc5838b031af22c02763c8e311ce108c5b84eb786663aa475b89e3144e2cac58a8b210d4217cc4528609199a1a0425080c90ada3b1c764c4c712f21dac5bf4ec78c5e3b1628187289d6f0ccc75b8ec38bda35da760cba5096616442c788e29d7f)) (q (ReplayFast.packedGroup 6 0x219c43582bb061d095e19983f11c1108e619983f11929045e12b893315262ae408b8ab70d4a3f2c78b41179266095c08b8ab31486281c4e18ab9152619d44a88fcb0d721aec7c98339088e253c4928c89128e24a4424838906e23a9407c80f51f7208d411c83cb07a22dfc5b288cf05261db442785430fc5212619c8447129e29e433188a710922ad24a7c3f511a60ad41e4484994f2111c19c86bb0d72290c4e18c89128e253c11e8377020621224a7c33906f20ed41b88aaf1f7230f2424c6b91386290c35d8c891252251c4928995129e111c19c8a0711961e6c11e836f06ee2d4c1c18fb903a20f2c1e8872f119e3f5403f8f6d109217327eacb6505263f4e4298dd89edb1e6c55d84e910aa3072424c8491ed93f46225844916c93f3e2df84e50a293f2e46a88d117f60fd41fb8f931f96229c55a8fcd888e0ce41c48b969f97290c4e188a7156a0ce4223823d06ee040c395872903a215dc75e4a0990322822779c3391de53ef621d8fbc92a324cc78b41179526045c1c48fcb1582045c55c86b51486270c549838311aa23441fa83f712a13f2e75781169f9316042f14fbd87da391e0e78464822f2ae454988b11582111c35a8a43140e270c46a88d107ea0fdc7238fbd0e561ca42bb8c8906720dc47528117046a3d2c3054fc7948a005400c801713593ef64588ac11f262ae2723c6b511aa0fdc1fa8bfb11a2290c4e18951914e2ad437e85eb19be18c4395857b123225440d381d0926724cc12b8fbd06fa391a6dbc6b51b6d391e49982571c8e3ef65508fbb153d391e49982571f7a111c7238fc7160a0ccc1f98cf907de0d5410680c3141b2c7c52f89df14460ccc1f983c1141a34ec2be869f0d62249c6b78b130be622941e581550ed2244a7e3cb1f1f8b1aac69d4fc3914e3aa27dec93304ae111c7dd88b1164e3ef47dd85ff02453f060cc81489f7f22c45934fbd9f760b945814fbb8d4a34ea4fbc54b132201844fb800c9f7306a405981589d271d7c3d18784926724cc33a82571d262a84223837d14be277c7dac33307e634ec469857d07de3ece7cf817d07953e7e360891913393a4e49986750666095c1f984471f3e2a6c51f89bf1f6634ec70888d307960f2434f86b902960a1c15a8927127a255c7da8aa91d263ec61bf8a769d27198c30f861b114e3a4c06180db0d2e1a6c4d08fb106b13ed61cc8fb511593ede00b89a09f6b0ad47db80d506b207c47da4fb7800e02b41ac8fb58ef608727d9c9bf147e0ccc1f98e1119f20d5469d83cb07920acc0f880ad0d72249c495891912ae25944a6821d02b2329c03d82929f3f0df47cf4fb18b62082c38f8209011e092a7d6c01713d13e7e33a8e111f3e048e708833307e634ec46986b907de3eb478c8cf906aa0f2c1e4820d015a3b8c49289271256048a7d6c3330dfa3c647d88e111f593ec64538a569f3f19d419983f31a76234c35c83ef1f3e3ecc7d841239f32265449e896502453ece7d68ce913dd3ec678c8cf906aa0f2c1e489251912246410680ad1f322654494893f024701ec03e81a9034a035414987ff0e5e048c02285cc9f5f0df47088a5313a619d419983f306e234ec1e581a90d723e627d6c70306660fcc69d86b91f320f2a772cee501a93c9635c8f249f57030c1ac4fa98186187a7d3c94f16ca07447d2c5bf0e5d3e8e324866315053e863ef82929f3f22c45374f9d841a2dda7cdc5f7016618c27ccc33307de0d5448c80ad1f2f25340ac4f2f800e002c2fe49338666095c1f9844705ca277c52f89331e5e01ec4538b130bd63e5a797caa10cea3cba7cbc8a51a76234c1e486bd0d7e1f7c0ff82b5125625941494f2f93be297c1be833307e63d141f78d3b07961af47978f8f928e32227c5c0d106b13dae4538a1a9e5f0ccc7a283550192056269ec5f10192182a61cc70b0c5d115e40c881716ed0b9635a8d3a84af0f041728257152627145228ac308ae2acc3688d1511ce238c5608d23155e19bc3dc87bf18722afa691c6d111c6239c69e8da888af2b0c55c8a931f1e2b042238abb08ae1e8c6918d8787062aba691ca45138a317c6318edb0ff62afc55e883d1f16095443444579f2217ac3d18f931ed62abc5218a0713860f0469188391b0e083c10a8f2f157e0c34424883d08c611a455e83eb0392115c74e87289e5f29144e28f9711ca238c34f8b8d0e520b347974f979486281c52289c3138a1fec4108c21157a05d43b08ca50f02229464484bd1f11361e6c38f949a4717ac3178aaf1486281c4e183c11a462afc6c3820f042a3e5c47288e307ca1a7c23284630e52337c0e481cd0602166c26189309f2f290c5038a45138627143fd882118422af40ba8761194a1f8c6448781114a12747c4c34116fd348e1868d231b61361e6c388e30ff620847c44d87948a271434f86d70e523ad461085bd156223943e28d869ed729144e28c5f18c63b6c7c587fb157e2af441e8f6b10d13e564208abe9f271bf47c8c8a715693e3e549877d15753e364aa8b649f1729144e28abb18be3b6c3fd8f899a9e2af2782c6fd19c9095e172825716662a847828ae31d562caa7c3c84b16593c1653089e11656085c6318c5f1db62cbc3fd8b2d0f6a353a12bc2571e093e167aa8c811f0717bc2f8890e995708f475242579956095c1724f8187ce38ea7b1c1590795095e7b182571f02) (ReplayFast.packedGroup 6 0x3fbe0f882b305253fb6272862e9fd71ec455141f583ea08727f4c7a91d6f21043e0418b82a2062a07bc11701ee3be475b8aaa9ecb07843ab4eb786663adc54b83e71eca19a432d8a7715363f9e1c88c789ecb3adc54b837b1eca3adc54b83e708760ccc1e583c914060d5467c80c3015a0acc12a8a9b0bd6242c4524eb786660f047b288f3138229040c18aa51b3217ac2f98a9b1a2a2a7a66dc5eb15352e1616a84289267146425684d48f871b1c30f425f8f6a097a1f7c7570eba16ac2f2425f842e336a07bc0f71d6d060e76386e11fcd03de07b87c301ee097c5c283ef03051f0604f809d10d50fbe4998afd0f822ce410b8cdb12660df457e8b39042e1f045378a3313de27745868a3907de2f127c5c1950eb9348e3b788a48e671ccc7c54ce3805e00cc4ea86db0c491cce05180a70e661d725c2cb4315f60e5c67143ef8ec61d941f742558db6187a07bc25504be0ccc08b83c101ee1bcc5c2893313e229c45a38d23163619346388b391cc6085c7f38cdb167d348e53889f10de61c1459386cb1a462ce458682171fd6199c7f44feb842e1d5c0f08fe9951e0e546834fe79d8e38642108da09f17028c053875a9ea71b6c4734ebd807600dc31940f784be2e140c18333022e03dc4998a8f03c2199c75e8b1b1ea62c347ef8b270bda3e2a7efc6cb0e1e1d5a75ec93307820ccc75e8b0d0bd63e2e7c588a49f4f172c7c9c06113313e2e5378a3313de2ce473182170ec61d9451c837d07dd2e0619983f11f150fbe19983ef1e8a0d5c5c08c889473130c4078f5681ef0ccc08b83c1072a28e41f7823901ee2c6c7a98b0d019e3d341ab4f918bda36627a9c6db141a277459c8e63096a3c8e3b08eef8ffa1e0207bca6f146627bc1ca8ebd161a033c64185eb19ca0d5c30688a501ee0834250857916ed3af653889f113ba348c59385f31d7a229251cc3951471361e0ec84928f873c843e18d8708763bba3e1cb4315d22bec3e1866e84bf045c12f825584aa3c861cb838f15d509565c28f2114720952790c43b12662baa777c3e71e413ab67558b209b0f28e45754b859d5a2d0a12fc8fb0305095657583e71e45060e5a389331689045e08b81231572097c6c381831f2623fc55783ed15722a4c5fd88d30d6a1a943fd8ab3156e09545588e9d170a3bbc7c88f1789d21e3c44f862e9ddf1eec55d4b8594f21a7c331861f01ca036c30d8a45138a20e44258abd16c626b43f987f1053a2e1274ec39b1f79095647f8aaf17f61ad455986b90d3e0fb446983030876290c4e1865f1576186c40c84b5124a09543d1875f1d261e44128825308c5095621d8a43140e214c42a8e9316ca0724232825508cd060e6c3812315723e4c0c144c9894e0c0c64486b910262342181c6bb043f0fdc46a4183822e097c466890708ba048c55f8d8715722a4c10f87c10b92129c7ca886b10ce270c5218813101a132418185c9140e060c67f872f124a233c7d381a51b5d13262e487c1008a3d4c67f851509361aec35a84c912f6249a253c3f504b72054469421f9486281c4e1844710821ea47ef8339046e08f468987970f223a941bb84a70712229c55a8103020213b448b890f12b224745b2821f00920c0c12d4d2d9a5a3392689cdb3101a344c5e14d8782463c5a12fc123022e2b0c77788f511e22afc5498aaf1572361c549830d04be1f042e4884110d5097e21d8a93061a11a40e4846307d20fac7f28a43140e270c42087a910d6171c74e8925123a012411d825e9fcb0e6c7f1c1cf08d13bbe0918ac115862a4c08b8fe3072623e47774fe3824622c456042378ed608dc3c84fb58c363ebe2578fa18b061352723c43b1c8d247e48f89269f33171c2bd88669d6317b43044da589c23f825cec1cd030e1caa506c6470c3526fe1058b9c8a7f192c30f41778da2187a091c1171d62048c4ef8a5f154205dc599853f11fe2b8c21d89bf160a0e3c1f983331e8a34ec1e584650d561af40d28f98937f17fc1c7843b07e6297c4ef833306aa2f441f78fb50186083433a8a0c8a7f048c08b8eb102ee2ccc59783f311a6203459541ff83fe3e820bbcaa1078223d44788ae307ce0e3c6d241238a7e048c0bb82e5153505de091853f1d62045c2238fbb137e2a9c47f8a970bfe05da7d5c5830d3526fe7dd8a9f137e28fc1f983331a76384446983cb0792253c34f86b90ff61ffc406814b050e249c48c892b154a255c4a689650fe61a5c34d85b31f56056400380ad043a0d627d5c1a300f61c7c1498d6f03e23eaa091c53f0246111c1728fbb1f5e2c0a091c53f1d6217fc2238fbb02452f7e4298bde9fc317d43174fdf861220544344fdd86aa34ec7edc0c31e4f1a7c30f412386fa048a29fceb1022e3be45558f27153623d4199853f153e17b4452875f15453f660a28147032a079a793c5ff1df2045c7588aab11ea2a5c50189bf1c123f6454f833307ce10ec1e5815502a20f241bd8ca319f20d5417081f705663c9a7ecc5ff0cea05de1bd81769faf17ac3174fd58b9221044334fcb88763bf61f38efc9e4f035449c892916fe3cdc149495192a21a4a758ceb11e4d32563538c949edb2cfc75ec761167107463958729034e07442e38ebc9c1310ec7c041838b9233fc0c1872e992b05443414513808a144a4a8c1bb0d3515d639785750e5524ce1cb8a389093063c05e80ea8a87)))) (q (q (ReplayFast.packedGroup 6 0x255c10e4c8f914e415a4d9c023139a003c0098011136628141bd88a7116722cc4f44c6585f611624f2c3fd08820cc41bd835306de09444e849b3823e008c4e68441002600440078033137a189c33489b3076e26844f0c33106f62e4a4e8c3fd08c510fe198837b087e040c1b8421384263e724e4c3fb1dc1047e0098011001e047a4dcc37b086e323a4dbc3dd133526ce017802d001e05140a481b18362044a08fcce913d100ce0098011001e00cc61f89e88067008c4e684410046273400780110026047c4fa83fd006638ec4f0411f802600440079077006627840098011001e047c50089c9131e0b9e2f986f5197d047e07e8023139a073c1bd80cf023d00ce1988023139a0dec0198ce3019e0d540198ce3019e008c4e6907505cd00ce1988023139a0dec0098011001e27d41fe80330cb626ca019c00f0022004c4fa88a713b200cc01789b70d3e320c83549b7804627341fe833106f600cc0178625136731e44ea42e78026004400783e507fa27d447988e68047004c008800f006226e483d89f11c8226b401189f5081e23d4473869f05ce338c7ab89b313550b9e4dc800f0022004c01189f5081e41ec4f888f511ce00c472089ad006600bc173908d1356188434f80130022003c4ea89b3990641da173c9e105ce3dd222bc0cf19e10b9e20788f511ce1a7c008800f002600c472089ad05ce26f4331866b13aa424c4e842e78dfa004c008800f01fa320c50089c91a86263a011c011001e004c4dc907b13e2115c5008d0b0022003c00980311c8226b44f28d910cc626ac1bf89e10c92276437e865f13a20cc434f8d6d1342319402286fd01fa26dc4d98023024241441b982e71f9e18c427080b11e6535b60098011001e0ecc82f8cff00412796019802f0cb6188222bc45713c927b611e8dfe93831bf476444578022003c0098031137241ec4f88e41135a27b44de83b52132274422b89c120be00846b686b513c23d5e3348ffc88af130419889b71366008c1be82170f762f146788f570eca1d8c06880c908ad42661da80130022003c3359095212f344c010509591fe1f1446549ed8022003c0098031137241ec4f88e41135a344c4f6909513820ecc82fc7c720bd42560678bcaa0f726e4017803119d227142048366a0cf23e44725065902e3d5c2bc88d084b7100c12d5051889e03e41b84ca1a0ce27824e4c033005e41924dccca11372004c008800f13d227d4008800f002641ec67489ac937326e44e483391eea17cc82849b9801e00440098ca113ea23d44dc898f1a2a27544e483391eea17ac82850938bd6424637e8c7ea11f111c19c8b96a11b00bc016800f076a229c0a4814503aa044a845c23d1341414682888a4a0ef229c50250518ebe27927fec3b51ff9338e0098011001e280432d8ce29943272483b905119422712844c6bd11a141460098011001e42248289057916227a2828d089088e0ce40098011001e4144327866913b22e5c4d550519202422419c80130022003c82883b31df22682828c3f3119641440098011001e415c0104ffd805e00b47fe5089805e00b41bc837f070226f44f890878cd23ff283bc9c90026004400789e1194226b48338d3a994300bc0098011001e00c483b8365194227a2842c2e1125d420e24e854892eb040c3184407923225d4203508182d21a5a459c8b30f3e279283bc02f006241da83fc9e920f341e4458507d881e0f6a83dc02f0062107c1b3507986f20e0473789c4a0ef0ea41b2495d88120f6a21cc43912b941d60098011001e1a7c365898f0bda182a839c4690302118a838c2111f0537960e28de49fdb1c2c7f6506f8dea33fa836c7ed07bd41ae3108a00a0d30a943f9506780260044007869f0d6a342c50050658da2188a3bac8d1114a1dd4304506386ae1dfc308505f805a00c482f5061838206ec1ef505f864a0a1282ecf4b12a6086a82dc7630eca2dfa82cc75911861d52828d05113c9415e68989e4a0ab13a46945053829205140d881e6a0a3004c008800f0f8e33ec4d0504f8986413625e8b76a09720344f250498b621a6a823c1b503cd39361b1836111ca239c07182d31c994116322861e9a9f08646a75043875e41060738362a07f01b40358834a07b13a481dc7af0f2940e63e2853aa06f13ac2768b66a06b10942138070978f23944718425084e2f1a819c4170832368c038859111c540c668a86d111ce238c20b84190b2201c2784c5ed1e1140be0b1869aa05b178429c502b895a13fa814c5e10eb91bee37d8e96a04f0b241f0502587ba0f8c1638432a0470f7416383e2a04306bc3aa501f85c207dc148501d87ba0f841798e12a0371e0c80cc8a106a528963e186c710921a5c512869aa02f06d40f150158ada1312809ca61002e00544fd4b7584222dd2808c4031032234a807c765066a2292689c8410f3a1d7c4068bc30f022f746d98d1311a2234c3e08869057a07bc2bc82dd03122494495896912b20c3c5b5821aa01b229c537500b8c8a186a804c3a71869401e0db810c85cf0dc4173837289c317d42708632a00b031419b8354977f3a645df5003809a14da5c1c767170540062688a0c9fff005c00c803e9ffb07840a44ffb805e00cc3124c4f8bb2313a7fcc70516293fde2ef875c9feb17b43414ff3864622627f8c8f711cd03de07b8ef9154e0fcc469880d1545) (q (ReplayFast.packedGroup 6 0x343c536882114ca025c26087b70f11442e8819109916229c2881c7330cb629543278a590bd6199405380a322061d643798a5118fe2962883d10311c5441629e8692a1d7029c05190eb0ea9440e3658506a1d71c3c875510186ca02ec6cd41c7838e1caa87fc16b07c143f640187829f273e4c2e650fb932a173287cc80d0f0143de35a8d3ea17f1ecc85f50f58f4e3262879c16b0d3543c62f988a4a1df028c050808321d143b631390eb9162028c050808306f20e3451e90e9828e052405d8112a1cf039c30f50e58f0a22841ab50e38a7240ac29d50e194ea437e6898a6ca1bb0c9444a50db88462dc286cc41507b5435e3fe87e29c7b228c71e4fa196c63e8286acd3315a5134e0ce84d3003a03b2869c2a70fed43361b2836103364332868c361219f10442098070a19b0b540384b878fd20b4c5c38830a1970a941ed82fb0fe543261f086910fed431e46888d510260fdc64450c587ba0f8c0cf82c700e1430e1d683af009d4306336804f0a6942fe3fe8c76a17b1c6c0b38696a177164c0cf80709e8317e47a050b9a16a1b846d08c21216f105c47250b591ce238c20c8c20a1672dc421388e6a16340643c250af8bc219643a949f9902e27e2792cf250e521cac2df8181126142b62f089030eb942ae011833b122542a603089a71035429e07080e902dd4126824869692bf152c4af894ca14b28f400b8019002a26aa851c3311aed4286198837b06dd427e2e386b3199d42760e686b70e55426e0cd80eaa13332ac565508d8a4a134a7f0c30b12612f1e24d8fe0801f003c5e35031801e40c2819c00f20652efe0078bbea06b003c81a4fff801e3ffa70cc00f1c313b760078edc9b53003c6d44edb801e3b6a62fc00f18bd3d760078f5c9d8f003c7634e8d801e3a3274fc00f1d3d022e007808a9cdb003c7364e8b801e3a2a518c00f146102260078088807f003c01f408d801e0232020c00f0081010e0078042981f003c6074df7801e37da6d1c00f1b4536860078da09063003c4184e1b801e386a6cdc00f1b3531ce0078c7298df003c6374c21801e30825f9c00f17e52f8e0078be298c7003c6314b8d801e2e325d5c00f175501c600780709713003c5c44b71801e2dc25c5c00f1715422e06781cf13e227540928f8520ff2474025507b8b22135283cc66101d541de3308140a0eb160c2b04e6f832205b25edc6db17b5393672688f51cde417e82f8020a0d70e2c45a505f96aa27a230ac19d0dd2186430a85329ddb0b141544e4d801e39bc20f808b1dda39341d28329059e2392726ceed083e3014007898d06c20d8c165819d1b4639340764eed883e239c007841f1dda263482f8e191cde23942c9883305a60d82776ce6f1dda008282fce6f0042107c82b84971ddb0ea41d289e91dda268282bc41f0332239a737c41f11f239bc41688e49cdf23e420f88e7001e39bc1d2898d11f2107c4728c21033a08ac1b3504b833207927cec19302dd39be20f8e6f064a0c8c11583609cdf003c47c841f181e125a1cfc00f131a2dc42138f9d13d220840108e6f13fa0e7c5b089a8873f0de41cf836301c626aa7fec38716c13fee0ce8fcf86c60d9c1d6822a9f3b003c020898d16e2109c410802110521fec045803d1cde27f419584411f3a0d8c1b0819d0456239c14188f30f361f2c4fd8fd5135d3e762138021075e0eb44d589a104560c341b3819d11ce23cc7f289fa9cdf109c73789e9075223d44738f75833a0d8a737cd731351060e00781829b23130c25e8b749943078c3ac418391f6060a10ac215041e2dda4f8c211066a0d5a3ddc0cf0f7527663329094938b1f1c465487390e61d623ddc7bb138927561fc821906b527363d184e90982144a398c5f30e61271610b8cf111422f12459c23305011cc638286308b3b17cc37a863080d31ad466f40338bd618ca018c693005f16e43f8402d83f207bc1a94023867a17c445240138e6216742e6401181562dda007c0130022003c83f8023005a2714017803111820d92011c00f0022004c01689c500660ce44cd8d9113ea00bc018802306ce32846754023801e0044009802d138a00cc19c899b1b2227d4017803106ce0f9401180212096234a011c02d138a00bc018836707ca003c008801300660ce44cd8d9113ea235401689c5005e00c41b28023139a11040078011002600cc19c899b1b2227d4459869f1ff62754355898f20f227c41d683af11fa26844d5823d00d21c3c4de89d880d3004c00780110672266c01180690eae42040f14d91805e00c4647c41506cd26f607e8374936f0aac6fc40338066008c22089cc806700cc459c02d138a0de473740338026004400788b300660dba4d9c6ab11a9047e2f686ab0c1500ce01689c5005e004c008800f00620d941d6908a805b008c4e684411b220cc44d98033137a008c4e6811f191e11041bd8069005e00b41b880f3027e07144db81e6991f323c0d98033137a00b401781bd1ee9323e01189b3191e00cc4de8069005e00b400781e702263dd60a0813f023f230408f4f578b9221aa6c8c9b3006626f41988023139a0dec034802f005a0dc40798d9102813cce1fc83531dc30adc2314d91838a079c0d989b7835e008c4e6837b00260044007846513720f944db4d6d8c961882647c00f0022004c01189cd06f6323a6a1c63f0a65342e48f804699c7) (ReplayFast.packedGroup 6 0x24361bd890c9f372b545688f9b1529445e56882171529445603586f0a2272b544068ad0a21b02fc0b64fbd870a3ef26b0c7b309823582884c7a10f3a2bea6b3cabf1566359c5584fff80c600547ff51078ebe441a6c2c75f1b09441e3c787a321df1e745534db79b6e2c143558b1e8a3b042407781488a37146c28e8594a1db17bc1088b78a1d7437c34e8693032643862c586f0a1bf16a42c085e6a1af10b434e86930326163c37850bf838a37a20f4c1e703d206540268144a15717ac85150678cca1f2c298503780c6005c00c801513e9405627f90078a6e14e42c484d89ffb01341424fe1809a0a0a767c2f91a5f018c6974ebd9d7a3b3a7cdc80d1a2d048e1a181229a9f0e14883485d900e353a42dc063031e01c2375c85b01262172373c6e700da1baa767cf9b1d9d3b662f98ed883a33b8c0e84fa5914242aa7aec7b31931085601482149b2300a46c84eed807640da07bc34301ed28e63b090d68f6b1ed451c4e898b723a2265ec767197928263d18a089cf31d8485f4dd78c8a09526dfc49d202907fe15a81fe926f16bc49b4d8f840a3bb26c4c0bf200d35760318017002a00644fe4d5381b6030260ac063182934be00b8f5c9a4b2c3c7828b1c9a0b111c7524cd981fa3c12660c37b1a4932e622089e08a1f13a42874c9d8392327265bc41f20cd321637b86a50e51304e68d869294db1e9c82a4a65803603aa530c0cf06fe0d52031c06314c9296607383ab06c929561f988d294a311048504a4d8dfa29262748e96948b23fc77d4a41840a08aa51ecc130a651d9615387f28df7198430f4457886e32da052c3ab0cc2039c6ad40a389da1bea043cdbf0c110216198837281071d940f7878280c7018c66c4065874e4102031ca4114a2115c52a806314c2229c52c86fd09d201943318e971479019e1988dd680cb29040328a4d08ae295453688a714b2018c04380830e3e1d7c64280a501460214033861b09aa12bc3498ed50be6428c4528a4506720ea45248409092d29d600e80ea94db019452688f511fe4382520c45714aa29045368841114e197c6828cc09483229c6c7445780ca29340428083010e290453a8d531f8e32e41bc83b3076a115a65cc065149a290453a88f5014a028c24b840f197129060328a4d00c629840428083010e344c35a8a6d11fe34bc1bc83a907660ed47e38457948228f419884569a6340e4815853885730ae41884cfd8e023e92669c75f0f2129a611882088143200c3b08ca70f060f94105836080cb0284520806514e118f64088c888a0f2084475406580ca02845208383108229b453488f12211029e41e8db080cb29d486f806301422904032845d014e02945eb8897113222dc482406594ea0284520838300ca019c41b88352212028452087fb16d629140318a6117ae020c04280871bce3b5422e8459014e02940338c850a0e226c3cd87c514a21d7c63b8a550c7a135445e861a8a0f020c042808700c629843fd8de71daa141c46983e507da37545244bd7907229c63af898d8f463402283c63d1176141a31ecc8500c6157c34988a71cf1141e0318a61131a28b45148a55114e030c66940a1814a0284042850714da2d5c53887c70c7a29141d6828317ae093231ec4410c792f5e05280a1050a080c14149bf850a0a0c101822e926f12c427c47339042238a31ecc85014a02841bd8331214218f4399823314aa296413f89bf1add1cce05280a106f60cc48508b97046628f41db82828c7b0294050837b06624284119827f0506082c1db8d071479141e0318a61014e029405088411ffa29c44538a590dfa1e7478b8d711b66294426e82330f9614e44608282812f093413d4063812e29d4399806314e223f45368d1314c9018e0518507014e018c52a893714a219643aa8083010e43ac3908d3100c6295449b8a510cb2141c05180a70eaa021c04190eb0e4218f40318a55126e294432c80a7014234e429c49378146141c053806314aa24dc538865b0eaa1bcc39988fd14da2f5c67e8a591b123c5a67eccfd126f2d5c49b4cd186620d525ebc73317ae33445eb873311fa35745384d498be6325e3828c7e97af210453649378e6629344808a71120635223dfc01b02d91cce0318a550e66196c32c87be8a0f018c52a86c70a0d018e0318937014e028c0428083010e17ac2f68a5917ae3b54328870f0ea9018e49b80630cd2199c3dfca7114a222b43db8a6480c7018c5268937012e29d405180a1010a020c04387331202240c5388a6d21da2f5c8758ed50d56182c06181490762325c3df8a409aff100469ac6bf11a9018e69a8937012e29d42ff866900c60ebc45390ee80c7021404180871f8e018c1db89e51481018e05180a100c605240a380bb01dd33ce1828fe0998b1a04468853d0ff61fc23bac775098d24de51e8cc5126e29c2662d10d198a1ccc2f580a701463214332875914a21bcc63f4cc5a21a28f404b8a750bfe02140418063010e33143558ed519e629c448088fd149a29b422c910f148a35fc1f283ed14920f740b580ed222322ec1b14d7f9afe234a887c3850662441a6bec0fb0e1a18c2662ca3d1afa29b447e8903198935f604b8d7ca21b29646798cfc99eb0fb44694097812e23cc67a510b84162f0a883c441172d440e2af8692812f1ccc88387fb220629c4885838d147a199c32e8a5114aa))) (q (q (ReplayFast.packedGroup 6 0x2d047778b3a9dd31d7c7745257a1a61a6c1ec924f041608c4614925124ab2d1459d8aab24a708f46d952519cbe1e24926524f8126492a926cb351a662a8a925c24b041118163028b42a1ef22b45a34605967e2c3487b8b3084cf41241ec83d50c0a153c0b1826700e1492658d86fd1661491e18f82d68c0b48f482483d511d6058c1ec84b521a61f34268807124661e6c72f86052485099e13387ce8c0b397c3cd860504161e24922c8ad1671181616b82ff115a18144345243967a39d459b523d885a48f2920c8eb11c6103c484523f8dfa2caa91ec69324771c6445452398d6a2caa91bc36106ce0eac0765235915a2c6a919cb45168e2d0464f8b3aa4632c1c5848b0b193e2c32917d1bd11d5099e11082d704ce0822916cac1157e2aec5a68b60a457058c0cd83e0a4532e841b75227a12e26a2912c0710aae3a2a911c7f31046386c8b0d0cf22c148860de81b707c5487e17b8458a43b06dc05f8112a43701b40378430a2a7240c8a95219874a0da27fbc9031fed485e2c4858f0eb943b65e28d3d0c2243b43045215a092346c34d5213a0921a6c68d86229f433a2c70d8fa0a423337c30485ed1621483e26585350b0212ca906c07123b6478a905c58f23b5314e2f08c52a413192c87352078c96480c073861f0b1e368c81a9205844e0da2685c1cd039e342a2d1c1510b45480e0738d6ca40310b429a51ff863209ea8fec55f0fe147ee1768898a393238c8e48ff0a3f3226c44982cf064d47de4ab8926a3eb157c8bf51f3832e078a8f8c019002a005c5024f7f97f60f2c34f8f7e86570a0c14082cb065547be1658328a3db19748c4861ea3d713d4321516b8e2645aa8f4c8590636225a8f3c79f1ba538862c988f51c42124c0cc8b7300e138862c982cf1c4201c28f2c3b3091e124418f819900e1478e0718362a3c31054614836301c630828efc6ab0d0d4776446888105ad476e20e841b00e1476634b869302c6155c038401188821da40084d47914a1da46a351d7882e385a8eac38d070e29f280bc75d202e1d4a8e9cc73239200b647288e30dc640d2008c3fd06f60cc41b7837118f62dac7998355005a061c2be801096ef0f441e6833f06820fdc1fa8b76a3a3107c1b088e5180a0b4c2c98832a39f23d476e51cd84460d828e5c8e711c647264159034a38f1fec64c51c5809e14ca151c2a3002d470e4458756a3830f840dc816ea37f10342058070a37b10648ddc41700e146e62a0893087770d841dd8366a17323dc85c51b789d21c145794ee1857a3b8211ac383067608d465151b582de01c40dc841723670a6c1ed51b190ae216400a51af81b61bea86dc79f0f5a2a8a031c06321b52e1e0318b86a177018c85d50c380c6430a862c0632189433603190cca1a3018c86850c180c6430285cc063217142d603190b48307018c0c1400f80c6003a818c063206140ce0319032a06b018c81a4e1980c6386276ec0631db936a60318da89a2b018c68a4edb80c63b6a62fc06318bd3b1e0318ec69d1b018c7464e9f80c63a7a745c0631d15005e0318016802b018c00a401980c600626fbc0631bed368e0318da29b43018c6d0483180c620c270dc0631c3534360318d0c98e7018c6394c6f80c631ba610c06318412fce0318bf297c7018c5f14c6380c6318a5c6c06317192eae0318baa809f018c027405180c60142038c06300e12e260318b8896e3018c5b84b8b80c62e2a8d6c2c1080d3e761f083db03723e728d5c5ef0be22e828d4c8210fe9469e03186d30d9e01c25dfc0e7177d43f63b090fca34b0b4411751a3872240128d0c063206a23948cfc2d306cd3eb603180191f5946762208ae8a3371d5c3ad858b0bc9433e03190ce977f018c8208365177e46661689197833e10ba8cac2d505a60da28c9c0e3074e0d8a8c8c6b51b19463e0318b710fe521ce43888729f6f018c00c8fb6a31b064c8864e1f8382387a8c5c61f0c46196426a518980c61b6436e8070a30f3e9449351858d9e1a6a8c1c6fd197d46065a588aca2ff1fdc3f882f5055145f60318017002a00644cd492d925a25028bdc2f3055145e603186d50dae40d470c50b380c642cc471517780c623d476d51738766271455f88a7156a45cc55887cb119623d456191759a262aea8b9c9c5157e13a442087a70f1e45c63af8abaa07708f481d49c5876623fc4e2516f8b5e12c42b0516d803e156c155516b80c6155c03886cd22d3057434b510d836e44328b3c757110e1d528b1c1c122c5459635588d0a2c706e434b516182c60f828afc29f0fe5457664f8abca2b7212c55e51598f923f828abc3ed1365455611e82430435454e0f0875aa2a3407c4948c88a29f1f2444e514d8466334a8a5c5250fa545260de80c0a28f1fec2de88929f271ad437e8ce70bd6337c666862f11a2235466784c3030a13b440c8f929a6334c48a2c06304ea013a8a1c3b71ab53f262d48fc8a283111c19c8376a27f045c556513d9a262afa89dc89505860c9a89cc0630e82077c70d8898a26f02dc0ab51358ff6364a899c2870fc944c62da8c14a25f0b441ed512d89d244ae4258c1ca253018c2af855702c605ac0388b870115449e4258a70a24b13a460e512380c61f142f08665212a1d4c1da83b3009e40e429c9121895a31aa88fc4e9223b1e8460e511b8f8a1994298511986722ab237ac6f50e51) (ReplayFast.packedGroup 6 0x89c964515d84161e6c3e392b2a07b08f481e4c13920a22643e64bc180324bea3eac4b520911e2668d84af011911c63c488eb11c611c422a4789993e458c075845525de116c17b82ed18264c043c4865b25ed1e2691884b50f36490c3ea8525099a022c5e087888fab1e6c25a92312466490c3ea92f50f124c0c30b92f08f1348cc9728789259e0d2c560915d15754c0e873861f00a20384074827b0116089c2678070a603458c22d80930e3e229c8b1845b05da0bdc25a879b0f9a149c3e792f504f64bfe1059256a5eb0de49725117a22e2ab2977cc9f22c6116c17d8c1325de0bb497a512d96722cfc57e912d16354bf65618b1d00ce2a4297dd037135239dc4d852ef993e458c22d809305f60bb4977916325ed4be64258f16a5ef187c94c9214a5eb4bd490a92990f854bd639d873d11314bce5688ae515462cac74e8a889827024c60952f1874a0d8c1f292cea5df12d43cd92d31132230c82452eb90962d02973cad115ae2d8456a52d987560d8a969c5210b12178a64fd2d3085a327c34d83d511d54a0611682d6993f4a0421692a301d612d43cd8c9f25d64b9c96c80190e224b4296cc4b50f364b6426b52ed802a0082975c0eb25a64a0464f842d25464b1c25a879b0f8a1f1c26b84db003201bc34987190b7208ac45b8899064e3904974d27f24d9327e21692a3096a1e6c64f84b50f364b9c96f8019002a3eb426b92e50f920e2c7db4c9f8d264b7c00c80151f5a26c44d48c9f00414b9e2168692a5034b4c21680eb05f6114417982ed0d361a4c0b583d502c6022c4759280a54b2d341bd8aeaa5034b1c25a879b2502132c03882d704164a9496c8eeea54b1f1495252818f364b9c9748eef0f361f44964928124dd3bbe77788ad1ed94ba638792d0a5cf1e6c44c88b720914b964579278a5a74b4c21692a308b54b8e1998f60a5bf1c444568b0d16722cfc5a3919116614b4e969845525be317a970c46f0eb94b7e23888eaa5bb23e444c4eef915a2ce459f8eef16854b6e0c8910ca5a7023c216869b1c9e12d43cd92d325ae4b663e592b6a5af12d495a5299817a4a6296ac3391e1d18163028b46a5a7023c72784b50f361f1463e9278817f02fc6c4929902914b4677492591cbe496a967ce5f11a54b366898b429c9f135c26d801d1c9d4b1e290858909b5452e2c4889884e701b4037842e821b146425684d681d703ac8b18017255a0434075827322c6005c90a83d511d6058c22882ed05e60bec25a914b258e4b26774879b25921f1c92c8e5f0f02234c965cae507fa2aea964d26d24fa4932963c01f116e4b0c93b87d109a201c4962c22505ad4b0e3e288990b1213528a5c10d04e648541ea88eb01d6458c00b8451096a1e6c93c92bb2586410487383ab22954b0e3cd84b5258349e495fcb4d116104360759163002e4ab408652b9861a2b92086c08f04e6006c08685250c3e4a6490a410d81d6346c00f810d09a948c672f923116751e2672f878911a62b441f98abaa5530bdc534c2a1041109ce95480eb003e12d43cd84d9085a135c036806f21a6149429386930382005c60a82a104e61f2c3e292b7185229a295bcee9249a1e0472f923196821ff45a242738382005c22882a1182a1bcc869801b0f364adc61480ef041208c413987c92572044c0a2923125762c6c95ece4b151d4aee8ea88aea5731c3c34d890907aa23b295bd0d3256b1e6c82452b39dd21e1492652b196122c1c5858a9b107a29c2957c1171e522b5a956c2fb05e61fca955cef915814aa600f84d9085a0436036810ca54f240c44c52a58f36495a086c10d254707040dc8694821b006c08652a1a53a4a7e08b8ad8a53b045c94dcad11a262b5294cc18f02d903ae04880eb252f024c22d5291a5222afa94ac5250c3d4a4e1998c2ea5232ad455e8a6d15614a3e0a28147032a03ba946c7670f214a2e58585eb16314a263b38b08a50f08f4550528597c623aa941cacb0bd62b2292dc78111a248e691c8b06821b05b434d40eb81d6007c25a879b021a1f1426a858321a61a4c38c925b2503082c774878524f5496e3e3809324b549fe93d927d9dd248ea93dcb35162a2bdc91ec4e9197948ee3c28e77157a085c5525049915a49e2086d23b01d648f482483d9003e1e6c349854f0b5e157426a85250f9212d408688a8a4f32cfc59c926b9cee2d1a086cee90126024400d86430c3e043412580e70412082c79487851671495e7748266a4a3212c59f524590962cd291ec0eb003e48f43e284d687270e4c45a42678f0a4912075c26724ae41241ea88eb02c60f6400d84b50f3649ac38c85b121a649e429285270f96134430f807101d6082c112925124d949e63cd9275a4ea498a93bc3ad2399498e57f9263168949d67748e5f225744ac3c09273966a49c658a8a6d15ed49be1d68360a2572cf459b8b1924ba44aa935c26724ae41241ea88eb02c60f6400f801b096a1e6c349853d0a9e157426a8071114e149429387cb0c3e03ac105822524da49ac934526d96762aac6778ac2a4d73ba472f87891cfa2cd2934cb3d154e2cdc4258d02a4cf2c7437e8b32a47f48fc58a526596321bf459740eb8126024416b832d08e611e472090e901d5498e58e926194da2d0292fcb53167949762748afaa4b71a6c1ec924aa4af099c00f84b50f36136421684d700de1f2c92b5259968a)) (q (ReplayFast.packedGroup 6 0x1b1c63552818d264c640488d1aa4f3223417e4d97886e2b9260fd33511aa36346cb473795f62c649458d451519099e420884b167903ae1339351253a1cdc075869f26b21b442668c1f246223444539262983f099c39b935101d64d648d386190d8e4a74940801f0f8e49e422c840b183e08b4977c3a906c5307e0759359234e099c39b9351253a4a0425784ad0d8e49e422c88a70da21b4c00f801d25de307a93cc8b724f14d661339351253a1cdc075858f096a136c3e287cb0f364d6434f8d5f21ed4d7e38885ba9abf105c6af5359971a4ada9a8d35101d6163c39b92ff04ce13649a791a6a6a303ac2c7873725fe099c34f84b509b2135430c86d10f964d4486788bf06c54d4691888d124d94bfe3e284d4a5cb0bcc17682d6983f1a741ec83d505ae223c9a8473784ce307c39b929d895e1fdc9568b6307b21a740e0929c8e6f1cdc777c4b50f363bba921c8ad16722cfc3b092e48e6f307c257826701d61cdc8d3935b183e1cdc26680eb234e12bc00f801d04ce12d43cd92810fa60c849ac88a9234e102c22886d124861a741ec92ff05ad4d761c08abaa6b303ac39b86c70da24a04482927908b131365728c4d15751cde60f84af04ce03ac39b8b8d26b24d6e14f87f6a6b303ac9abc58f09b61f249a9c79b115a412659c8b3f224e2aa239bc267183e12bc25a879b0e6e1a741ec8b7d20914d468ee82d723f621ec96fc5bb00311cde60f92c701d6163c26d85270a4a12d40e08737255a2d8c42b80188e6f07043cd92df0e6e006260fc26701d6163c34f879b26a21b448d38c1f26aa4d3c9a953558f921352994c459250307049944c1f983e1f3a93cc09325a647ea60fc0eb26a21b448d38619211a099c2c784b50f3624cc9aa845108a6102c1918c1f26ae22a260fcf29053e307c9404f299e5249e29abd1a7081611c403282c507c21a346c4cd890c854d56075858f09aa148449993510da21b1c846890523f622a422c81bd0382190a9a9c8ad167e2d0c69f8b46a6a331ac075534fa55a0a7c3f987f7269b157442f534b811a217a9a4c1bd1ffd1ffe3ff883b19c127b608b8a95155a2b2c4f68a7aa68f1a2c3f885b910bd4236309908ca68b045c8be53438c8622a29a0cad71a762b0298bc01d0abe4c5a99fc6cd00e14cf658785eb16394cee5868cdf16354c760ce931ca52f024494b5337959603f453d447588ea11dc3ad53238412022a98fcac901ee2aca98ec19f06cd4c6e58d8ac100ce2a3a94ec5b90031099e13380eb26464a7413380eb26364c7c30c84cd2676469c98e8091011e4cdc42f8948983f0a7460f8016a6771f144544f4395a22b1456b8f4315294cde0de9336a6730fcc1f68aaea1f31d7c87c533783720304044533595a24cce5fd8ae4a66322bc56b8cab15514a7613380eb253a4c8e0e0868b2622116a94ec26701d6163c499929d0a4a190c0de931ca53b163c26d8faf0da6184c995426781d6099c363929d03824c8c45380eb04ce1b4496b51fb85f647ea997d1db06c54a7694e932908b54c6e2c78faf2636135294ec0eb0126346c98d929ca65b23fc7f9529d81d6099c36380931a36023c2c789330da6184c99686d10c3210d425a84d50a4e4ad43e287cb117e1a740b6910d145a051494e92fca65b4cac3218d1b037a4a5a995c643221a1a72994c0910372346c34e52e596722d1c87c8b4284cf03ac2c784b5085a31ac00e909725ca1b2c34e81c104ce229c991d2970e3d099e0e0826708b54b7619192dc84cf2e343cd8ee905da0bcc22a8be305ae082c13352e581d6163c26d85270a4a31ac963869f096a1e6c99181c12652006497292dea6531a7c3cd873725cb1f1487bcee9264a496239bc79b21ee0bb417d809303821a7c972871f0e6e2264992d23111a14b9634f879b0e1e1bc40ce819911a249e49728e5f06f21f240a48e94a64703ac98fc42d18d64c6e00e93178d3a425e0c981b902d93e2e7c5861e9f57160c3fb4471a19e0d9a075d31f1f564c948b1931f26364c5c985847101d61e6c99184cd135227d498687c5212d4c8e7d79322a64f2a9c57489e5157d4c6e8b1931f08e203ac8818b9923b21a4c14f8faf0fe6022c046879b26424c6a992d31f08e210b4991c7f707b21a6a990c7c510bd4c7e8b18471263b4ab422d4e059c0a005298dc8ad1f594c6634986971f5e4a6494a5317a55a11c2970c90125c14c5656b8ac106660d52966cb39259a2d1a989c38d15114c4617d87f09f5723ac1ea841708323eac038530f802a4c3645689e8a61700542d890f2a6132e643c4c7890d2534868ed8d208a272be45528b170a262a2a983cb411a662aaa96ad30725aa2ad2983c33101ee4c1656992831b314b565568abd25aa2aca981c7672079435686a8a94a60322b489652ab95ae4aac5544f079e0e2b62302c8ad0c09426684c8a9ca5f7476c1b352f795ae2b0419983caa5e33e04548451389d2144a8aed28315962b1c6a28a7a993f2c245808aef14da2c2a5e0cadf15b629b457447d586660f9c1e5447181d612d43cd8c9f22c611c490a816b07aa058c47587890d26457422892430faa4bbc3888bc0a5df12d43cd871f1cda16e42d584cd099e01c445b8ff324e94b26113926ea4871c645e0515d993e11c4075921502d60f54475816307b2458c25a845905da022c26684cf00e20b5c95a915d0fa2) (ReplayFast.packedGroup 6 0x3e6e15685190cb61f0c94e8f9b25673ebc9bd4f9b855a146432d929d0a421f2c9598f9b12021d740f093e29f370ab43e592b31e033c1c7808f9aa567146426882ad0cb61f0c07580e900e24acc1d491db1202123c1658360a5670ab428c865b0f8603a494e90e70a421ffe45b90168a330ab426b87c50f964acc95092b3055a135c3e587c5085a31ac3ff851927ce4b529f1d1191e0e4fcc7cd47ffa5660ab426b87cb0f8a10b463593e70f361ffa959c2ad09ae1f2c3e284d918d61e6c25a842d25660ea49f1937b06c54f8e1f293e72462234c98352b380de09cc9f1820b045608143fb92b2a7eb22dc47153f381ee2a4c53c93f1847a0e24223836ea7df22fc1b253ed9a022a4a3ffd3071e021ffa9f5d37b242a346c9f4c09125311ffe54a8ad5158a1ffc5694f0181ee3c0454953e7a72e00c469b53e5914e4b529f1d37b06cd3e6e7cd8aaca7c32a8c9efca1515c94dd69ba8b1ca7bb0d9c1b083af01d94f6e50a8a9aa7b32fec57553d791aa4ce45568c7b1589358e58e8b451666358c57f53d5a6724e8c55653d3829636ba9e8c33307914f3e5698b41165a2b9c5528e9d15154f364478494a797197487353c98e1e1a4a9e3c3e501860d9a28cc5210a32149438787550c86077c8868696a78b2b5407b8abea7872b4c07b8abca7832b6456786b515914efe0b08696a77b1c4c34b9383035e21dc43c87588063157401853bb85324ee618a82d685470a8c991402f8aba00ba9dbc2cd08614b6e38792daa76b36bc56b52db8d2e4b6c32153b39ce61a4a9d8c55d0e221a4a991c7f31d9e4c8c42f53af879206ac0ac53ad80a20ef413d53ab962e32fc54542bb90d60aec43353a9879e0f2c1718292a74f057403853a595964dd469d53a387fa2b129d0cf19138538a60c88e28a1332b2c56f843721314e7e5808c7f15dd4e567718a5ea6f32d5c56e537596261ad458052b9891e124c1d88dc4a04347dc10d49fda5722a8a156d39526c227f4156809112a2346c2ab8faf11d62f8c292852111c6242438990210d2d4c560808eec855b4e549b089fd0f360ab49bc937511d6238c98c83e50e7a1c443e180c326f6066c2ab8faf00e240d429382cd05a20b1c3e7918f1d9e09ec1bc88af26294dd6156939526c21364216806d00de1a6c9ba816ca57b4aec58d92bd16194de6156939526c227f43e6937909a2238c9428908817702ec01f5379a6c24de29b5c43715b90ab69ca936126d649e4156539d877e28a2156d39526c24dac4fe80eb0f361f34292937109b210b4036806f0d3605b400d82ad11521bac774871926a2238c4758909090a4e6e17e823304ce1e429cccb07211b423458753978fe20bd43fb539593fa4e4e3cd9380a44f005481b8017244d4e3e14c938f01154e4652a8ac0a71f091c104538d957e4e2e1c08354a7132c745878ac3191a2a429c0c8ad25994dfe1108208a6e71a4c2ae861f26324dcc9bec08f10bd479e59d91e715854dde14c87f2a6db203452a5343844e0d82957cd1315d14a06952922ca4f31c3c454508d9a262c2a835d281242a4dbc30f4e958b66346a62cc7130e22005a4fed27913fa4d849bb92790fa614944fe93610e66318c4758877270213440bb9035033610a4163918e97df110456249fda4f203ac3cd89fd17de163c8468c6b234e4a74499935506464abc8ed8e9520d621dc2498c59036a4d0a835d2af1292022469082c50fe53a562c791db18d6469c191929d24f203ac74a88770926123c1d3904a9d2b163c63591a70c321fcc16292fa97df27f493c879b17de25442ab842d1f5e4d542928e9510f61fbc8be92af20d6187a8bec1d9215941ae07480e123b601c496280889d2b49e45f789511f5e14942ab9355085a1e6c9c186970c3e1c4c95780e901c24db25f7d27926ee2fba743c3f3079d2fbe93c879b17de21648d88857002e268483589e897df49e43e985210a4a27f49c084d10fe6187c9bd855d1caa4df414c82c3002a45f495389a113d2045c8738e9517dd395615187f293fb49e43cd89fd0b1e31ac30c91a7253a13549aa85211d0e023c72a93890d1e1fbc9bf938b011203045148107077d4e2e112924aa7134e1404481670d3a4e1e0df80c0a70b0a743fb4e55920a3952743c9051caa215c7434e559caa22624fed27913fa4dde9aa87c900da01bc2c1937726d14e0e0ae816726db4db403849fd8fa6146429289fd12a210b430f93830e3622a29c1c697031e44349a15381885a1fc29bfc11707262b5a4fed2790fa614949bc861f26f61574268879b13fa3a1e42c91b11f6e3eb43378d5c93fb1fcc4fe82a326fa0a64743537d80e20aa406f808a93fb03a40708071129227f44d0866f13d14dee349936f0d354de626c842d00da01bc34993778d3639ec9bac01b22fd3a1e00a8fb71f5a3f1c74389a8a6e71a5c98c885b017a4db64a480889e073c0c58e51198662446293cd2d726c24dac9b6852526e21364037842d0d3601b473d801b055a1f240758249115206ec38c935111c621dc93c5371a42a05dc9b7c1bb25314db696b936126d63ebc26a84d70d3601b473d80bd02ee18e4454526b95fe310c58e4a2da4d62cfa0d8c149145a06c40a2536b8d264a042164d979b2e2b429b4cfaf09aa4d9e2c78692a6cb2b6421d8aeca6c7085c56153618da231aa9acc31d11314d4600a816ca53b))))) (q (q (q (ReplayFast.packedGroup 6 0x1f1c00f865b099e1d740388249111e21e47114605854612bc30286929a83470c3aa4605854612bc00e8d410c0a1a6c4a88e6f11d5322e6458a80a5eb1ad45fd4d4185464bd42658d410f994c2659f8b3916861ff498451bb91d6133c8dd4d41854612bc3028c2900621bcc24c879b1dd24bd42b484cb099e4e1c20790b91a8227bc5198a6f167e2ce457e8b0d15822bac5988bc510ba427410889270046244a9c3c8eb0c094bd615184af0d36058c97a8604a64746fc1ed530d87fa33ea984cb3f1cea2ce2940c40b052e4ee293cc44115d5099614b826505ad49661c3838b152d493e00c832714590e4e1748392a47728b416183daa2970a5c1ed4a2d8b5616e444c4605854612bc01892d687270a5c17a914b00e100c64a88031272e0062151c393055a0a8c51686050d261a5c98493f71a360f5c168809326d21f2c925460587264fd430251b395f22c5c70bc2671885181651682a307ca12d43cd86051a733ba49679258975f2c5c7258a8a8c0b0a8c156810d072628b43028dab0d360f5c0b189510f8e4bfc0378589086608c492788ff27fd18166d58605175d28b61518393055a043407588eb145a4c248d993f6945b36ac34d816312a212d43cd8a2d175e0f6c14d82a100e2005c38c8711246249d477487cb09a24964468923b24712ebe6d590f3256528b66d58951096a1e6c3e287c70c0a0f6c15080170e324ba2302c7c721e61e6c4d88d3313410a8e1c982ad0c0a28b45cc86930d2e47640b483d705a2160c97f855d0546160c97f855d0116217c3f94a2d87264fd430282ad111a03ac156810d0b061a442168faf237e149430f89ad83364092302c2ad01d6181470b91d88c0b181407582ad145a4f9a302c0eb055a37541c982ad0f8a3ebc87989a90f8e268425a810d19de26b21c9c605055a0434075879b07262ebc07582ad0c0a0e4c69c879b24f243cc986527981d60ab451683929a73434c3488276975f22342c1888d0d2209dc1f1829f054a01c40cd93fd270e4c2a516c69107b9223634d83d70fed0e4e30282ad01d61a4c34b91d90b06157414f839326aa0f6c14f816917320b449914393821a181415691d9053e1a5c0b486930aba03ac3cd83db1732102c16883931d3e3a3c00b4393872627a2302c6051a720ab4075879b175e36ac34d895125ae28b43e484d711d640cc1eb8877111a48cc00b8719260148ce12382fc945b4b5c156810d0f3623ac25a83e5081e0e4c5608aa91672085c79090b08cdf19bc1c98a2c975f18141568d39021a03ac3cd936927ee1f2414d83db082e102c1c98ac1167e2d1c5758baf167118163cd80eb055a043469c87cd250236ac4a8869b02c6181493c92408c0b12d491992cf07ca0f6c14d82a100e2005c2688604a5031e6c9fb829b07b6105c20592cd250222ba9fec9e91ba626b29fbc6930d2e160c0b18070a6c711045734d39855a4c246d590f313d204344d683811a714bd67488070a5870df4645512b907a21a2748c41711d5376e14d82088c0b1c443024dd195f24244596426584ca0bf25b0d363155509de15383e2821b0ab4075810d04ee163c30c91a70fff433c6ed847084ef09dc45e810d0c3e03843ff82ad04ee30a40758b6126d2229c7368277096a0ab40868c290ffe439c075861f16c24da47d790d3225603a474884d500de254438f80930b721f1c45b88bf25863744193512b9dd21e6c91888a7225549ce9398b3696c303840748b608fff043413b865b0f86038407480eb27960ab46148b611f5e13549b4895100de162438887ff25661f1c47e822b1c82405a3ffc01705420f6c20487fe96c313443e293fc84ef0ab4614810d096a09dc29286171f5e43cc5b052d1881201925b0c79b0fa64fdc5b0822326192d863cd92f506c926ae572880315cd0e865b08ae484ef043430f80e104ee27a465789a884ef0ab4086879b01d630a4873861f01d203841d092d10b061a4c8c28dc509a201443e989510b12500411189ab21a61c642dc940518660d8413b8c12a80b1e6c20492bb2259500e14d930ca8031e6c3e684d125a34c3486791b300e10e8608682ad185203ac30f80e121ce50041d08faf0fa601449b489510e224b444d5c223002e0a84123831b07b60d7413d43a18c3e500407080e921ce1e6c26887c9219e01c41ed829b13d226ac1d089a0a803038407487cd09a24ff6867807107b60a6c959410d98d604329cdc36702760d82968c9e919ee26ba086c2ad01d610b48798c29096a1e6c26c84d7258e043403793fd0f8a1f2c9cd92b321a64b429cdd0f318524fcc95990d31dd21bac9af922705420f6c204832f273519be59c8aa30cde2b929ffc01714d23a3c1758898a7fb1e6c25a82ad085a30a487993f725694fee54e9127162d4fe654d912716114fde869930ca7e705a4389869494d329a400b45198fe24e5c42f42ad855a14649b093f49f37045c9e193c515a22a5412f8aac8a330ab428c93f31f3539c60498e70a7e71f147d793f325fd3e6e15685191f363ebc26a93f38b1e22f49f1d37b0c3d4ace045808d0112489a7cdc2ad0f963e6c95082ad0a324acc30c93cfa34e4dce45f93ef05a20d8a959c5250a32187c95993eaa5ab4c1c9e78e7724994ace28c84d1055a149430f80e900e203847cd9373114e39b473989489f370ab428c865b0f864a747cd87c52565) (q (ReplayFast.packedGroup 6 0x3ac1c9810d0546163c26d84d90f9634e4216869d0d961b5c00e826502da024428c8eee84cb0a8c0758c1f1abe2e32075c10d085a0a8c2c78393183e1b5c075893309b61494995869f096a1e6c99d40eb821a10b4151858f09b20e4c60f869d171a4b1c49980eb082e4d6c0b48b7b0f9e1bac2dd8019062609925bdc10d085a0a8c2c784d90726307c34e8169171a105c963893301d62dec4724e6b95522ce46778ac096f721dc5bd4c1fa1ee0434151858f09b639ac3e58d3909b2007429292c7085a0e4c34f879b21ae1a74366816d012206bc28c875b1202307c98350f7821a0a8c2c78e6b1a7210b41c9869f096a1e6c86b86cd00e24d6c87b52b5844e48da735c2a30b1e043426c839321ae1b34216869d003a136c29292c7096a4b4c0b68091035e1d6c95a8e6b0a314b4e151858f021a10b41c990d70d9a01c49ad92d6a5832bac1fe8ac0a53f22f445b919aa51b40d49cd5275953a2c5c11e928ca4b74f6456b4b7b96f60f6a921c2c3091d3ca686793dc96c708f454d487b915a2bf2302c5d926bd0ab61138364821b04341c982a3114e181436886d3096a1e6c43d82ad003a12bc266869d02da024428c927490f70a8c30286d10d3e03ac25a879b24b643da302c10d07260a8c2c788a725fe00743e287c700a63ebc36386d1234e1864369861301d612d43cd869d0c0a21ec886816d0122023c0d792d310c2050499692d490f71ffc9744605821a1f147d783930d3a0a8c2c787c725fe1b1c36891a70c321a7c0758b6316fa4e5c9ad885710f60b1c1628019035e4fbc1b393d7253d043615186d101d612d43cd810d0f9a1334156925b2485043615186c70da2469c30c86d30c260e4c2c780eb096a1e6c3028933021a12bc266869d26564d6c3e981691e524b041138470a577200c5724f29864246fc95c83db111621dc5bdc29725bd0436151858f0da2469c07584b50f360ab40869355218a1a3c9ad8f288cdf010c01f86428c0b0a8c36886c7234e186434f879b27ee19bc26687d3260212bc5b18b7d26b620e416382c50c0a0da41bc83ab16f64aec924466fa7ee0a8c368858f01d612d43cd82ad021a4d54337925ba34e0a7c92d53f785461b1c8d3839301d61e6c9fb84af099a1a743e9930106462df473582c725714fde15191a70b1e03ac3cd82ad237e0f741ed816b2805496e8d387f70d1e408a714c323237e0b5a69cc7c509b50e4e1c988a71a710f7e8df83de9a7338a41c982a30d1a163c0758d39171a1b2c3688e7109b61f2c9a390231ddf3e6c45b800e98bf23d462f4d399c520e4c151858f1a7239c477784db0f964d1c92d53ef892623142464eef9a720a8c8d38eef099a38a434f879b1ce64fbc77492632366363493d4eef85461a340758eeea7df0a8c3458b630fea0a7c1564d399c520a8c345869f096a1e6c94e8d39272e43da777d023055938a61c988a705460e4c2c787c509b61b448d386190f8e1bcc25a879b1dde4dcc7144eef85460e4c2c787c509b61b1c8d386190f8e4bfc379879b16c62df441c829f058a4fbc77753f5958e2a6450a8adaa7732ccc91dcacf17f62b8a777c117158e3c5c5654393872648ec77753578d1a431291dc393054648ec9ab4d0f822e4f149558d0f158d48ee15186d125ae0e4e1c982a30d161e6c9cb923b27721a7c25a933b915a4cea9dcc2a30d1600bc28c839305461a2c9cb802f00321b445be91a7058a0b0c163829f2476133430c81b516c620e4379869f01d61e6c73584930c0a0da41bc8b7b915e2bf478b8b1a8c0b4f5c5a38ac316f62bb21c9c2a30d1a163c07590c505590a8e15184af0c0a4fd41c98692a56f2b6458e8b0f23870ce47b04e238cc6439a4dbc65b1a810e4e4db8393054612bc0188e230c0941ae0768a289c4741ac95b84af096a388c3e591c29c47023c71152f987520d8295bc4b50f3634e483592b724771c6438d8018a0d722f48354d398e221c4c00c4bc197822b9a4dbd2f9054612bc4a883930062181407593b9095e254400f84b50f36006438c93f724761f2c26d8d3900de26da9fbc4b50f36133493a53b98126229c38f52b7a56e496e25a879b260e48c4774925aa7132c2c58c8e4b15194e1e20483a91cdd4be615184af006218143878393096a1e6c91d92b78f9649d2927cee90f0249ea91dc4b523871e6c95b4e7b859a0f6a737c3db05d2123a727caf9154a2af458487bb151532a618e849287270a8c25783930c0a1f1400e8ca90c0a22f415184af00620e4c8354e29a4fe393a654c4db00da39ec34d4bfd9c5239ea1c9c605195218143e28bfd09b601bc15184af12a20e4c73788a70f8e1c7c04988b7249d39be30287c5054612bc0188bfd0f8e007c26d806f045612d43cd8e41114e4ba25fec2a3095e1a6c0b184cf00e218144a88031072603ac25a88a70f8e1f143cd871f25d2433c45b923a8727181447e88e3054618141c98bfc9c9f2d0457f92f916392ff625787130f8a2ff4711ce4f0d352ff632d93e2911f2c1c7b08b1487270a8c38987110032181447e84af0d36058c1c980eb272e1c3c3e387c5003e12d43cd888f1c46136c037822b1cde078c8e183af1452030c92693f917fa4fea8e1c43307b539be0f08e4124fe4e22711c4b5099e01c414b932303c64f2c974488f895e1a6c0b187130e22006447e888f258e22f43ae488f91fa) (ReplayFast.packedGroup 6 0x38ac63e88cf0ff62aa459c87d3104a386c411835b252a278668b8ac086b72d1c3fd8b0d13c22ce455481630f364b5496b870f1cd650645608217168e28249608f2106b539ae867941693c3335459848cf98fa41244678c6318fa2aa4575948318fa233c3e980eb28e239ac5608aa915d649e44f04e6ba06a51b44728b8d10ee0a7c4a48b7d2909233e63e8b390f362d1c4678e2b8cea24ca5bcc6f3167e212c8824933967e212c53789ef1e360a8a467c7d318fa233c5548b39158224cc2ff8b470ebe29bc4f785010f362de45988e6b14123844832806112fe131424f943897af3a7c8fe89e896f303ac88a493398fa233c5a380eb167229bc4f787d310c62c344998b791662045c56b945917ae38ac7c98b1a9c5751ec4f48ccb82d64cec5fc83e30e360a9400a4b79919e1f4c63e8933161a2d1c59c875f15521e6c5bc8b1b0bd62824a228ac116721d7c5378a3313de403c4528e6b066e34d48264b7992061784387864d286638ac3ad885903b24b7a499cc7d155224cc59c435b961a2d1c3af8a6f146627bc58d85eb288a1d7c858900f114a0d6c25e833716f12f5e8698dd50aae46fa499cac1042e2d1c9608cc115d5233e63e8b4701d62ce43af8aa914de28cc4f787d30a02218c3cd8fad284e44545478b31119e2b5c4998e9d15d62f5c58d8a0904760c0c7f2944900c224944cc8cca9fcb214c276878e99972d942e68cca97af51548ed864728f6283431091a701c20c8ca3e89e89267445437992490c8e51ec5068621234e0384337829d044a252410488590495233ea2a875f219e519c21a89331412233ca2c8aea919f44545989427151e17fc53789ef0a020e6c0e78fe508ca0bfc2008bd716361cac2ba88cf00c250dc3c04bd78c8e51ec5068621234e038414f92c513d124cea2a911517ae24ca7d6cc7d168e2ce43af8aa90fa61e6c5868fad26b2520456b94870ebe1404431948910a63402a44cb3114121d7ca2286b514de27bc181806113322cc42e68728a90f31f459c8aa9168e2c343e9875f1f5a4d645988a0929022b5c3cd944514de28cc4f787010e0608ec5b2830312495206204945928ce2dbc1ed8557290e05a415292d30031516696993fd88a2114c96f4e2b90ae175c27a8e2aa6b3178448193fd0e261c4496f885926b14ff62f094630f36516441c8d009f5b2c345548aeb2902520c5548b4715d628243af850110c61e6c7d68b31288a1ad45378a3313de08ec6bf8061124a26649fe885314e14ff65b285cd03921cb27d6c5e128c6519c7d6871127f9521687f89e8a9032d1c07586f3290a155c2ee859528c61a7c924947b0d3a5204a43d0d302d627a2a42cb47161a1d7c5378a3313de1e6ca428b31288a282411d945ea90b1bcc7d69483942a2b5aa40cbfb15ad3eb686794811732440c34989e90aba0a9c83483e102d23eb2a40d2d5053e2df487f83e113d21a3c869547fa34e4762a3ec29d258951ee2af933ea833058ca0c5295a34e4d540749294a8f34d540385477a37e5192a2ac8230aae177426886cf0b294ffe04d809d08d124ce37990cf27fe440c5cc91d9141a25244999454a7ff469c14f93ff0fe9141e8de8506a8eb045c5684fb7802a3edaa39c59b0f1d51c641085570bba1b542ca546f8bba1652a36d03511d551ae1818a5ca8d3216418e84512272124aa33d0cf28cb0f741ed816328ad518e41180eb28a5518640c83ff11a5517e380870316ca249435d945d8802235211dc23b10aa334aa2dc57d0f0151662f08903260220947f9530180e2077c9805457853e01c2a2ac29f12922df450254539046155c3648594a8a300ec01c8794a89f2e348ec544d8d9623dc399544b8aae165269ac4051a69512635c881711a1445632c91149a231e6c25a8d1101d5511e1628a40a88b130c40b8780a3931b2c47b91c89e37363487e8e77194e2ec42bc82bd0312167c78d90828c53168431484a509dd510e48181e118a5510620788eca87f03441fd835aa87b06bc0c681e2a87717843268752a8730cc44525437978e25fc26254358d8e42baa19c9030bc219343878ff325aa1d4a882cd8d220a2ec2a18c4f3008550be4258ae6a85b0384311542b8e261a5aa14c6bf0d7a3222a13c66116b550963b4878ea8470e04558542187022aca9aac0e926a94f461f993d0a83f1b1c9e5541d8ad201c2a0dc38b152950668df94178d3650563f683e0a827102c5b954118b0e164c349529197822dac948540fa34e1a5aa06d40715fd502e11e8374a813158c879540795de1ad457a530ba6162e62a02c331156240f454954038bd63512a00c3e305fa05a400b53ff8d1e0f829fed2ad03824b7a9fbc55f09661fc42db8518a7df434c15382090aba1fcc17c885ea7b31a7c4685355a34e188a99fc4f309654cf634b869302c6154c03851058d3e441299dc16b1732408c1ee869d234e4b540cf85850de14cae8d390798c4641e430d5301a5aa14a297fc40b10da376a294c7590a521d5a974d33d1e054b7e00a8faca5af4b548ec506990b241a296ac6c9267d454e3289152a5a7157442b87f09953114465451158d8e186a87bc6390c353bbe20188d49abf186c31180e70ce134e616891a6983f156400c4b7b80de4452499c6fd13f514961ee83e105e60aaa1c9c2d108650a8e65e8b3e84cb0ea4514410d803205a434e40eb983e))) (q (q (ReplayFast.packedGroup 6 0x18d41fa83031abe21544928ac116ca06a494945fd89d21a7c8d382af1e2e18d446a872b10aa069c792400b98fa0f6456b854d16621e6c1ad87c915fa2d1c59c875f17be29bc51989ef030217fc3eb86750c4e266c5bb8d1113f20fd4181892b123225940058ac10c4650b4074937b19ba155c0388e1b13d20a74790400b929a0ccc94993d1114a02e40ac85fd00f6002c1494b7793f22de24cdcad70f361a7c8d386cf0da62fec412832115d603ac66e9341044e34844cd43d998fa1534598879b06b61f2457e85a5168e2ce43af8bdf14de28cc4f781811a2227e45bb902f07b22c6c6af8f1718fe369456088550bee384480889271912244c49781ed034627a49858e7117310f663cd818118fa2ce43af8d1116ee0f6466589e91cd62f5a1ecc35b030231f45a3879b16721d7c6888b77205e0f6442b885925be070484043d986b6060463e8b470f362ce43af8d1116ee40bc2a687c91c0a27a40b590bd21e62fe498785570bc64ff418d83d915d6304c56087fb16d540be34f91a711aa209419083e5277d2f5e74f8bd713d2209470d855f234e40ba2a6c35b0f9231f457e81810a9a2c6c274879b0b4a2ce43af8bdf14de27bc8d8cc191b4a46b65d186349d1b33dc57b454d8d8e4f247d7854c9cd709dc4378169286538161538bb51d1a1fcc2ae806b0ff651fc5e1871b041630545344b778abe33740b186d30d351536363900a8a2b027c04c8a5709d214521ecc8cf234e519c7d6807107b24d5473580ea83031f5c2d2835b0f921e6c33a8c7d13de28cc5378b3915fa2d1c586875f17be0604560836989821d7c5e29445202234d41088c89124e261c7a5854d114a0cdc48984e3095506065a38b0d03022c343af8ad70f361f2457e84c1178a1e0410587fb19ce2c6c1b48b310d6a2fec46a861115d60f94061921886d31c3c7028b7683032d1c46783c106861e6c3e48afd0ebe130453789ef178a51143c0820b19ce2c6c8d88b310d6a2354395861107ca060406191ad06d2073c1d58a8ea3631c3c96b4c2f869218325bcc3f528d519ce19283a51206476c247462b8bbe518a2d2cc7d16722d1c5bc8c7d168e2ce43af86f306b616943398ac10c562b5c61791a7281e440c349855700e205740b089e928661fec52a4c2f8de60abc41293bd16621c045608ad7066629bc51989ef0de64d0434f86b90d2e51ac0a58c2e8c572b0437987c928fe209419080eb229a4efc1f2840b05a20cc45759279254a1e4c452862b06aa428458d80c3046635b49d646738b4a1bcc1ad87c90ce6469c881869326d2155ca3c467398fa0d6c37985a50ce62b5c5a38b390f360abc41293bd1662512418187030e0229bc51989ef191224bc8b4c8551c5709146694673919e51fa2d2cc7d168e2ce41ad87c915fa1e6c5868e2b0b4a2b048088ad707e613043af88d50d7a1e145378d3513de3224199875f146608447a588a48b4b31f47158ad7161a2d1c1ad87c915fa2ce45378a3313de1bcc127879b0cea0d0c2d28b3128a631f433a879b06b6093c4f78a3314de2ce43e48afd168e2c347158ad70686169459886f30ce62dde8fa8b768b4b1d7ca2286b51b262064260875f178a16943044b7781d64b548b4467398fa38ac5868b470de60d6c3e4806b044e2ddc598924916f61ad434b8693221a24dc321867319d64e6a5bbc35b16721d7c3798e048b4b41742f781ef03e2334c47785a516ee06b47cb4e05844e0c8403582af06862b5c3e48afd161a130453789ef049e1e6ca0b91031c0a2bac8d88cf51afe27a440b892b03da25649e3c21b0f0938ae63e8b0d168e0d6c3e48afd167229bc51989ef0de61e6c7158ac128fa2cc49e394539102220c41294531c354f1e9e392d6a8fb1d7ca2286b50ebe4044876c4c121d94f1e8a68ac106b60c849df840b15d64f1c63d54718c2218240688cb2a78f453434f86b517322cc44f48949286621dc43c81690eb206cc8114e2b98fa2c341ad87c915fa2ce489a835b0f9231f457e8b39161a13045a3875f0de61e6c7158b310d6a2f1430888d504164f1a467c825119d4efe14f90ff266227a28b4c9e100e245a49df89e8a82f1a7c6758bfb282e2baaa2cc41126850fd640c83f511a551567d78622a8a74b543ac818d0d2d3e5e45185f120ba07bc0f88cd311de21541e883c9010205ec7cb5437a02232228b4d16928674b4ca198016a3eb007c8fa543390b23952a0cc90317d5505e1d2890317d64d641b4941701d933762af84b319ba3a2a9dec06f0d8e2fa488193bd2532462a4cdc22719d64cc4045899aa663088414e82d69c0b089c190806b00de0e9448191db26624d649dd83691c0a03b28d8c6972762059c00a91b126ed505e0ec874d23624a9a9acc3b103c2125a9a9c55f14314cc648181d917d5266e4cd8089011a00f40208bfb04f60e946ae52c5832e1d628fec55721a545862ab819d00e1452699d9149002945362af92d320d20432832cf7500e141360b1869ca0933eb42ab87f69f5b45840384f2192924dfc41c914c9c57233c96b49e18bbe514a467c41106420a7c11382d686b70d6c467882126a50d6e63e8b390f3619d45a3893318fa0d6c56b8b47119e221444087fb16721f4c3cd88251c362784598811719aa4a5458649e195ae33d45758aa903be278420e849709260de421a933086b731f45a38b390f36) (ReplayFast.packedGroup 6 0x2e2c77044a58ebe2b0451989ef15ae10ec19988a51b6635c425292f7079202e40fb82e1122e25947f78cc09dc346f436a88e29b9721043cd86cb0cce372c3fd88dd16e20774809875c9b971b2c3af80eb22f244548de8b0d15ae0ccc4528d710bd6137496d8b1a873f002c63e8f5f073e242451e8b710dae239a51ec8e51ebd0e7e0058b4310821f343e7804d0f36199c1cf87fb06250e7e7af86cb11d50c4e43385bd0f361d7c4208d1114790a8e5b888ea84d720a404a8313231e1fdc2d9885e82c33d7c00587cf0f36058420f83a5073d058663e8dcb151e002c5a183430f9e093c3cd867502c22cfc3fe8aeb10821d7c93c83850f021e0c1518dd90fc6219c2b98ee10b36086c841896d12b105866e5800b0ebe3d7c3e687cf0f3644b448486cb239201b4035946d252a1fec688878302c2082c1354dcb80163d7c3e7879b0756372c20f839f873e23ac1b087fb2215372e00587cd0f9e01341d58c7d168621043af8f5f0f36484c59f87fd1b9548661058782a42744b448491dd239138be0b18e2f1f590e7e1d2841f26862e32135c79b257a1bcc881806d28da109c1b0836704d603740c7839f0d2a1fb410451ff8a9e154c27f51c98d962dc407591c911d5477633383ab01c607746ad51c98d9642cc81a88dd22f3176ca25515191d64b640718b70a273030c8d0512da2f242ca0b0c64d0e1e1b2c34b93c928f6155c81a946d10522dc442d816106ce088c33750f7844e01c2722ce6b01ce509c72291a6a1db4d0c03850bda05e2c2a838cd13165d40be9018e6b24160192809c5bd10cd3f4612391fe8d8701844cf86c29f2f284413d4f89854e08227b1c195032e0d8a7afc79b00164e027a8c6c90bb61d4a7a4cb191a262c7279fc40f08a24ae41ee4f219a1a238a78dc0b101a939ae33090e69c8b46540754e058f3639126afc82323f9354e115820520912206473888111d5348647b8cc899bb0a7c1f045078a0e1e12665c6cb11c632d644192c51841304e0b1869b0b62304a64dc1c11ebd304e9fe83dc97af0bcc1ee45bb8a9e16ec2ca4b79863a216489c49a385a643322ddc86f0b75266e42c87f2930f1b44639873311c63084686819124251cfe39f81e1238923a60c8869691170064809481da37e1144249468b9ea222921adc01b01d902061d2822704f5002e3cd835b0f92002c0408ee918fa2bf459f884b0d161b4440e8c431636222c87b863926e1222e36890b5110203ac87b481d80161a2c368808118fa0d6c3e4879b0d2e1a4c6d4814b1f5e220447583e5276a1b4434b86230c3630a4424864b22591a2e0408c7d167e212c1ad87c915fa2ce45378a3313de3ba4005824f0f3619d458684c10d1620745a98bdf194a2f1473a82a3188607bc3fd880709c62c6c3878b31111623a456b488b94de28cc4f783c118522b04a3886b7191224a44c38350903b1e6c1ad87c90016020463e868b15fa2ce458684c1167e29bc51989ef1dd2093c40e8ad711162cc46528bc51cea0a8c5a981ef100e138c474c507043641744a98f891149222e57e8b0d09822cfc5378a3313de23dc8e48ac106662f5c73a82a30ff6139c7e888e8903b1e6c1ad87c90016020463e868b15fa2ce458684c1167e212c5378a3313de3ba41e0881d16622d4c6528bc51cea07bc3fd880718522b0434994710a7a1adc8a887e6903b42e4005468b961a2cfc57e8b3914de28cc4f7824f0d3e2e3415784c11dd2495c652860916a643b40f7905c8a0f0ccc10890ed196a22921a8d01f1935020600588cd06b61f24431879b0fae2084075808118fa2ce457e875f0a0e0d4456b868b11162b0440e8b0d17e623ac5758d9d11c6188c21d87d510ee23dc0cd814b166201c466e8e09129227a454780bb1aa520762608bc5103a1e02445c82101d651b4859888b2895207615f8a3313de0ccc10888a51e9617ac4d18b1b103a1c3c7a48b308d171b443458b0c8a0f0d6c3e48c7d15fa2ce4040800b10421e6c4cd8b0d0a0e2b5c34586970d26052c2ab946d0e662b0447c8aeb16ef10ec3ea468b898229bc4f787d7119a218c34f8b8d0d960abc59880870c223d24395817f1e7d141e5bb944e86a3208407583510a0e01b4037944b10f248921a8cb8d0d164d6a040c00b18fa0204a269248810331f459c800b0de620841ad808122061a5c34985570aba1ccc43b938328664b7c4f4816126ee01c2040c7c915fa1bcc4cd8b0d098229bc51989ef049e1e6c33a869f171a1b2c1578b310e021c0c5bb8ad70102111c3af87850c22182466980b1114617bc7cb81ef122a0d44068894d1ec502063798b8d0d962cc438187010daa1d7c5378a33104220e44778855129202045b2894d16ee2b5c3e48afd13362c342608a3313de1e6c5bc8ac106662f5e45290710f092de65bb8ad70cea40d4622822718c64774575828705320ce41e883c902960fac5fc869d02b24b7c2af80a901112dde1908821229a105c9df499b904203ac36886970d2623ac88188e30c46155c43b885b2706105c94c4933959e0ccc55c462995e21bf457a45a5930a18a22a6c6d10c35002e3cd8675001631f459c8933168d060658b89d714ae06021ecc9cf149e2be40c0c84b1e3632f2005c5a506b61f243cd818118fa27bc5198a6f16722bf45a3875f17be153459883d915ae002c58d84e90bfa2ddc68889f91e2e)) (q (ReplayFast.packedGroup 6 0x4efe58a8b19147220ec58c4559812200742ac816d0d394ef616893b5832201c25e9c8e908510696231846505b606945e953ad8af2516a9c1cae907ce2afa9bbc5b70b6612cc046516ba5aa45ac3495371a74a2ad273ec7671cf94d562ae8deea6a313b499ac4eb174510be5c482c7085d4cbe0d981bd028d444e99a88d111aa444c40683ed15d14cae1d2932ea6334a2c6564b918aae2e42987c31f091906360d7818d26a14c260d79298a58b0de41b1528595922d8c7524c8b96c6322a85bcb8d105a42da8c3ce1b25a545e635a88d4a21b0e5c51a507f89d6461a836c515149d418e0818eec9fbf005c00c89a89f0b3b8457b4f5f8bee2e82770cb0719ce2c5275dcacb158e4a0c63f4c7d9602449457746078c0e1e12609c1df0eb12fe61d8849496eb4ce44694a3da6321a5c94c86228063157c01849e980d64d523e7c0e325b11bee084803e8a5f039437d439f908a334c16e886883a307446724313819236420b0c6d111ce238c20a90350b22161c054d37b0c45002e0058c7d1671002e7af800b0f9e093c3cd8161073e31f45a18ac1151e21040548b3f062628f4297845d1dc22c3498484b50c46212451c853d0d3514be3cd800b0f9e1f342808f5f18fa2d0c0b08ac1073e2a3c054852f062628f46d68b3f049e242457589e9161a239c16a930900e210a425a858721e64caa4f4cb31039e0e443fe8a6f146627bc067912b061627a40928f5520fd28f659f87fd146627bc127869f0da22e3451e8bf893ab3aec277431381520e7c0b08f5f00161f3436592c50625149e3658da886270e7c63e8a8f161a3d7c365800b01522d0c59f88410a4e0c4a297c00b18fa2d0c0548b3f073e2a3c0b08ac11ebe1f343e7824f0f3603ac4ea8b7508ba304c7708b0d11d6186c47184810a5e372a770cb310ffa29bc51989ef16a644ac16e885d01060c3c7c289689827117459f8a3313de093c34f86d1171a2fe658682af0ffa2d4c89582dd061e259c0418f4b19012dd663e879b00161f347af839f1686058456080a901d6275459f87fd151e242457588e3147b29bc519869f0da22c344f4c391010e2f0c6408d3d1b22228c4e449d58d962cfc4208527151e445458686cb06272c6c7258b3f10821bcc18986928a4f4f24189c53d147102a663e800b168621043af839f151e05845608a6f146627bc7af87cd0f36149c59880a90ff62dc441481750dae275403189e9161a28f456b831316363b442fb85f517863d6c5ba43139082191c1898a0c947b1b5c60991d893d305d43fd875f14de28cc4f48ad71da217c411cc75f047127a60b191d90de627a47258b1a93d32fe434d93fd20d927563eb8ac11686242457586c3261e2b5a361cb710dae12965c588e68153149c7af800b01d6129405486d10c464904942855726f508e65e18d910f0102a605484a51ebe002c7ef92b917c502a61cf8c7d151e2c3425280eb00161d7c0b08ac11ebe1f343e786d5171a1b0c8868be3063e2b5c9988c7106661a7c5378a330f3651ec4f480a906fe1a2c04382391b21129629387d7001631f45a181611ebe24245758a3d07ca3b8425246c3873e31f45478b0d01d6002c0b08ac11ebe1f3c34f86c3221a275456b4c71a5c62c6a4eac333019e0dfc83146c38a4e1f5c0058c7d168605847af890915d628f448b83e50949149e63e800b168621040b08ac1073e3d7c3e691790ff62dc44148c710d86196488a83138a4e0c4a361cb1b16e205d43fd8723151e29bc4f788cd0f3619d458686c303062baa361c75f0f02130c1c880cf190627543614c718fae2b04387864d289e31c456b8aeb261f0f9c25251799ebe1b2c63e800b168605843e680eb22f21f5c475818307ca46f42528aeaa5b7187c95e861aa58b19643e19115257b212490a52b98aae4f9a94ad0df0bce16b43f85257853e43fa8e4cc3f1519245e36a91bd11c90e7e00587cd0f9e1e6c026839f076231f45a189171b962cfa809cb8d11b60c7c2474dcb8ffa2d4c895823305fe442c13d4d4385e2081c126491798fa002c3af8161158229bc51987cf0f9a3d7c1cf891716621e6c6a18b1b20261fec5b881751b96198458691c90f01484e5d18db2a3932f0c6c881011e09372e1cf8c7d02c22b043af8d4320261fec00587cf0f9a2d0c4208dcaa0272c6c00587cf0f9a3d7c48b804d01d6404c3308b0d0bd63b4456b9241221b103c5c6831f27ee4efa809cb1b2026186c58685eb24823b4456b501396364924598869f0da22c342f5862f09ba14cc2de8cce9a87002c3e787cd1ebe0e7c48b83b1009a19546a1800b0f9a195463e87cf1ebe0e7c48b83b1009a0584075901328f619545a183b1009a1b4436a8b8d17c60c7c99889e9021205146f88bf90bce35d66ba85329a87209c5b886d703b605240a380e5031e350a809c8eb081e2f8c21185570d364dec88681449a872fe42f3869b0d2e10b46a14fdf91d63d7a48bc3b1009a1b2c47d81e10cce14a47ef871321d10e7e0b0800b0f9a1e6c1cf8c7d146629bc5a18ac115d62cfc3fe89171662404c3308655161a492458d93090bd6366419b8bc3213a3642809c00b18fa2d0c1cf8b3f0ffa099c3e687cf1b9701341894917801631f45a1839f167e1ff413387cd0f9e013433383138f360c4a1cfc1611ebe002c3e687d718fa2d0c5608aeb073e0f946e58909094a) (ReplayFast.packedGroup 6 0x13fc8e28e57059e0b5424b4e579202395c18a92ad092947160f0874d2389395e48087d12642395c91387f303b20b1c24b41678d3a37bc0b39243059e0b5424782fb08b5490e28c87f7252e0b1c9215195853a082412582eb05f20bdc5c4848e87b3512c93a42ad801652c43e5930106d21e6c15688a71dd219d493d926304ce0f646218f48855b002c1d687cb06d20ab47d7936901d61a4c26788370c324652156c00b0f96229c1d6836913d2156415692b3044649dc45e861b0d9e469c8ed90cd271e4e149a6842e855b50b407082ad234d156650e855909f952ce9f08ad0a9634c041b4879b2962493492a8d1324d152c61b487d1001652c407584d1106e0b4c45f90cca9630da4a3c800b0fa2197ca5794270c36188402786cf234e038445f94b106c24334163929527ee1fdc299855d09fd52c6169822527ee4acaa57c6c727b7196c30d52eda7b62b228d9c01725d937468d98b17113e3742a56c111018152ae5828b0129371bf478b53cf96324a2c57d9091165d4c0600588a726022c7459d8369168a002c3cd8841224a2bfc3e5949aa603002c3cd9301279e529c3e5927aa94f1e6c92653cf86d24a6c9808ee929454c069e794a7160e2c542f58ad114c60da459b8a2713c6002c3cd884126021f2c57b84e91fda111c19c93df9a8e18cc1b58796a10b21045688a63144e278c5728d9707da33d45fd8da7102a204c35f8c890f2e42141e4530186d22b4400587d115464c049ef54a98aae1b2434954a786d24a6c3af94a39a264c62980c66512020ea47a8930123b60d8411282c505a60b2c5be87f30fee123c24b92b305f615740ec8014a79f0da4005879b279e2cec5878d630f96528a6b1caff0982358aa51d3cf29372cec1b4879b1556523e3af8b45290f21046804fdf802a3f7a9e7c369222f074494d508da11a2bdc59b8b2b247248fc67f508d9e9242346898afb24ca339a0e8c1d1222e526a0e8c45d222e278c59b8b07165648e491f8b150bd6234446a881507ee32fc0e851179e92423468989eb14d63e4c597436980161f1c3e2836915fe2cec555875f114e40f458e4fcd89d22cec3af903b155526de81e8ac68c0f2c4c54e8adf1d3a2a0a0d8c0e7075e198c0d8436980160da445389b70f8e445c5688aa3162a045c3038fcd1511445e00587c506d2229c4db87c7222e2a645638af1022e181c7e68a7ea4d703f41c48374a22f1d7c00587c7222e2b2c274903b1529445e0058369136e1f1c08b8607294613a48588a77291e2a82858c75f2079181e0738663279e439a1b4c00b290e229c1b48ad1160e2c542f587c515ee13a43e38aa319262a249e693de86d3002c3e2926b290e229c3e3879b06d2181ca538a9515922b1c5628aad222e13041c783fd2161529e3e38c8d26721d7c510949f8bd6526688c88a494432a7456f8a211569323654d8ab31d562b72303c00b0ebe1f1445387c70f36181c5658a95158e08f427487948c0f002c3e3926b290e1f1445383690f364fd43038a9d142a2b7a303c75f11fa13a4a4c8c431072181c6468c9314ed3236a458a1514f9181e1d78669293e10bc36681dd0ead0da63af800b0f8a229c31587d70f3619d430389c7148e2b2c564928314162b1c2748c39139a0da455649cd8752476ca4e46078ebe002c3e288a70c561f1c3cd94a5139a2a645778ab106660fcc10b8d3b0c0e0d624e6c7c722324f34a51875f0f8e1e6c96184c1294e27346468a92a5872a6c5b18ab325862a029e6c8fd0f8a1f1c02983b503c219a40a3875b21d206f49e654a794f2321c53b54a591fa014c1d491db2942529453f8a991f9a2bc2a52d49f29472a74a458a82a9430784334814721d206f4248549f89d21d7ca4e903b153552761b0820b1789526e91c9332a92b0fb4a4b9495293317ac9ed540795b6501c5fd5497a9260fb48489495a2f22c02a49cadd21262b7aa43c00b0f8a521ca3c81a729232b2c5648ac721262b3a0d3c7c510c6069c4e78a4f15ea2bbc7c98af0834f1f1c3af81a72919523e37e8e96a91b2a8481e8b12834f1e6c6568c4713f2336c0d3903d26e9069e18183f5034d336e66d8a9c834f5234381872b034e08f48a0548d8ebe514411d903b09d2139c52b8930a90f002c3e28af728f23b8691f8ee0a8f3229c005526b80163ba43e2879b28f24bac453926aa8f31e6c00587c50f8e51e4a43924d1dd219d445383d9291a2b4c4f38a2b14ce2c5c59686fd17be17f408b8e23162e1bf42748aa514ce28ac4f38a8b0a2612fc5048303191218d411d80fb125d523633a879b00161f143e3924d1dd2229c1ec880310965234a478cf518862b7aa47c84b0f36002c3e39479249a3ba4453948d022e0ea4050548d98862b2aa45c447071232aaa44cb0115de3894a2d5485961e2b745648b09290a2c1aa43c00b0f8e1f143cd88a7261152164018cf4a4fb130493e548396122c1c54d8ab31006345aa3cc00b0f8e1f143cd88a7136e4c26a3c8af1163a2c5c5808b15098239da4dbc6c717d2196c4db93090c3d52062238ac8a8f33ba4a3c8c4328fb2a646998af8a8f3514c425946b89d240ec552546390962c5aa2dcee91885514e4258af8a89f2b64a26caab142a2bb2a25cc4327e94f6e9ed8adca8670df4560518d8d26463434e431381a20c4aa0bcf6116354ff65748a15154d4f2659681cf1515)))) (q (q (ReplayFast.packedGroup 6 0x3f34a5d94bd938e291c5658ac915b22b447c98acea9774ee4a5a94931be652e69998b1d24ce52de7258a90a6674ccc5fd948d15bd524ea5a9493256f2cec3af92b6a927501c97a9492a96b2c3c5fd8adca963271c523949515953f369dc8fcd0cd6181c4e38a4715962b24a4acad91d3b3e4c56846079d3a181c59d8b1d25e71d7c8e146078c0e2fec979948d9396292c7c94e9d961e2a6c5408e9d15b93f36a48948d163a3f3457f548da80e5254a49418d8d3e06341d483b3076a229c9c74cfb96562a848938b2c831b04440c68325111f0994a4686f084cb164c67d418d8222229c0c68ee90d3e099488c944b2612316c4474265822206347ba86f10b2616142c5869d11262274177886101224a640b6801b04c90636088818d064a0ecca3c948d833e066424b54799c361bc467dc58b11390636453818c94830fcc67d418d8222290434f818d28960ed49c75317a62e2c72a25c8cb0cd64e3e8bf811725062ab46408a7aa62f4464906cb3b23eb1d7c7b0517f822e2b220c6ca410222014c0c683b513d906365bd88cb0cda45fc3789187244a161442c869d231a06346f8813ea2ff076c0cf819d0922125c09f9297063a4d22520c11116f60ea445388cb21ae2904335804f1eea386c378918723ea177427f85349eeb10747ba4a41914e0ea45bd869f00a619b4906806d104616148c3917f272e1fdc34e918d0036063452093dd027e0f940618529262e4e3aa08cc5b15ee4f0e3d78aa2a71f2cac57a875f29194c5e6669179163944fe9338f028a5323545874111801604442948d150da2230c30f86970c36063c0758b7127d53e065658b1315be3e045414dd195662aec6c98ab0996b4ff456a469995761ff455e45fd95762a4c6d88aae8ab31b545c6903505a623921ecc2671ba21d9c1ec4529801604442fe855911e61b2c66488e3196a0b545d38d9d085220cc0c881970d321d642ae85290bc92e9e66486cb174e2f8a2acc00b114e1562770c3e71775348624b929703663052665d253278915662fe800b0f3615643e587c7223228f42838ee0947b2c2c59b875f262d15662fe81110016332c3e28d210ab244fc8bb8a3ca6fb2b945688abb165638245444edb90c6317c47a8edb0ff6099c7ae45078ebe210463e938f27be4f0c9be8811101e13042e4850f1596275c52b8a1b0a0d4f7e55a909315614f0e9e18c7ca71f4e3c57a53c38ebe4df47ae938fa24a2c4a9becac725c62bc22acc8630ab22b4289fc863227e045c9e1825f15294c5e7b08b189a4317f4088800b19961f1456a8b37157e2a9c68b8eab0ff6317c5744ccb8222002c3e888f1262e332c69053178bfa045ca4845fd8222002c3cd9351262e17f43e594790c53093c1a1906d0c514c5e005811106d22b5459b875f28f24c5a9a8c8f30d9633244719411206918a6314927aa0db4df41a1912d11e618a4770cee115ed18a642081ef1596449456341ef90821d7c836945118fa1e3c3c88bdd03de18a4578935119c907be2608bc50f020afc0f7833920ba22929bec36915aa2cdc3af931786d24c62293c8f30a4d17f6005811106d217f498b934d114e28f29a6c36911ea4c861d491d0a62f3ba456a88a726314c065688a9515a62b1418687fd225517f6005811106d251e48bb85fd147b28f488acad124a62a5266dcb2b24a62a8251ec79b147a28545518cdb1ef71d7c6564be98706328a51ecae5152e3dec68145fd95aa2cdc3af931886d323c46228b8d23950ab621a80668223002c4538369055a002c2fe87cb02224a8436391150a4241645f481af14793fb610881a48bfb0da42fe8f01968a2cec57f8b1d0e6f13a46b845fd855a44641b4929b0222002c3cd87370bfa2bdc58a9195088e3fb444f8c428bfb344c55f85fd07e6395e9e986968e6f1b1ca578a3d1f5e25422fecb1913d628bc5358afb24ca17f459741118016229c0058e570f960da43cd8f010e6e1b24088511d9e92344c57d925d2239044626d81109e0f1d7c9714737855a0da4005879b114e3c0470191190f36421439b8f06a10b4a6c6898b0715ee2c548ca85eb088e3fb62748a63144e278c7f693de8e6f1e6c58c8b0b166e2bec26087370a1e07842de90589e0f3c1c6898b0715ee2c542f584e918fe3fb438690849e0f4a6c9458b371d722afa72bc2ad06d24f147838d87253504461b4800b0f361a7c08892311cae1f2c45388d11c05425e5858b371b262bea72bc2ad06d24f940054d879a26156607b8aba82231a7c156836900161e6c72b87cb114e361c1d98e57212e1e6c1b482ad0d3e002c3e588a71b0e1b342ac8110a4870bdc1264d879b0e4f5c8e2c841168946564208b36812f284414c8095012d361e9eb919482cf02449be41118d9a002c3e588a725aa0da4480831f02ce1574347929f03b20784913811101e203049598221271d059e36686c925aa1a740b3924305aa361a8cacb3b15fe449458e509780161f2c1b4879b114e3c02701cb4516762bfc7018b1c9acf359c55d508d8b2620da780d08d1676358c5874e57801622fc72b4d87a12e361c0b64b6196762d845e14e5786d21f44156800b25424b5478089011cae08b450882d305960b443f99385091e16cc17d93209caf1b3496a800b06d2240445391951cae4c5c9fb82cf05aa123a72bc00b12021b2496a83690fa2199495981670aba) (q (ReplayFast.packedGroup 6 0x1b2ca5288a7059a38c427f889510b20b449b080f11be619ac12588cb0a6e04c409b87f704121a3c060803c81e323c4399882111ca2e341638b7d26c20da488c86cb294a229c1668e3109fe0b4436b80f12306111c3fb868f022e22745be852b06f2230429b8269041200f406080f306e114ae465852b050923a60c688f129161b2c66488e311d23082a45c18d06d223c408894932916529445394a39dd24464a518ac91ec22b2aa52c6d50dae2e3461088e5059a525aa51cdf3022d524e4539492a92f227471885e2a92706341b491190222460c1b488f12916045ca06cc63281a314aa45c8f11b51503677486d7171a308419088e5112a38c41f282d110c20be413e8379281a2ad4a44cab92897336453c540d914a0d542f580cf1505460e5678acb2506460a7c0cf811569501e5728adf1b8a2b6a6f1cde316014f7e5648b0115022d8c07e91409c5b38b458048d78bee235a8c1d18314f54ef63c68376a77321043d394aaa71f2b6458e8ac315220dfc847536b847a021299ccd451561450e3359142a4eb2c6454e87a924e94cce5599317a902019c54053098cd24832979c23d070635366a68d009eff0fb47bf52b78cd20ebc465529d937627fc51d8011114948361db88caa10b45fc1c28a789b1f03641b14d87a72e363c3fb4c6da7824f5a499cc5318da361c499933915c63f9c55c4d878d6a4f5a636ca8725ea29f2629cb0515ba2acc7048a809443248c543418d914e063495b427391fa19944658c531a6106364538273031a04445108c6d15a2361c57b8b370f4e2b4419c90849b0f2cdc480866511960ea41d98d869df724043348efa944328846368b150bd62b4457283ed04e62cdc53189e30cea365c67a8bfb1026205435f8919125625344b29117867236bc45283c91f7207fc122914098db09cc636929a8e971d2c88b853aa2bb1a4c34b842d243a19940268de90ea214ea491c339070a248a63ccd13251531b63af8273294529062168531096216bc27f4a2184e64e62327c4dd0b7a14c2139c18d11fa09cc1bc864f1442448c1d483b3076a229c88c8a4115a22aec54483f318f1290688c8a41155a2a5453d87bb158d29068fa8ab514822a72510c8a7031a09cc1bc8a2115a24a0c5628c6d075e0edc5569119261a2a52636cacb022229ec6a28ac70cca34c2510c27314422b9421b833918da0edc50a8aa298db0de458a8b9715112886139864f22ba2b7c1f68c6d075e0edc5104c6d86722b7c1f68c6d15054576979864e98a723f42f08c530ea604f481c91178a7212b494e4d3191fa17843ad875303324b540f18091011e34c4646c89d113620944304c6da62e3f9c1d68ab48c9f193c1d483b3076a44649618dc88c9f229c5649071160e2b241d783b7191909ce0c688fd0222232c332864f0cd209cc8ae47bb872a1eea139cc6d04e538361928283050a080c8d2822f092e0b4c7064c6d8222063447e88cb0cd21994391911718da2c1a88bc111031a23f446586690cca01443a7864f18b64c249069117262e47d488c94a929494c5ea458a9c8e9f0c9414182850406093417c82f711361d3c24a520d80a22a045809481067203f41bb823317ca2d8a139c18d022223f446586690c9e1994391907104e631b66368a89228f500c57b4273831a044447e88cb0c9e19a483888fd119619a43278665228e09cc34b869f17f62b7c56d85eb1729451e3af88fd119619a432786652232451c8e18ab4a28f451c8bfc37b06fe29f28a3d33918f2445e53f8dc5150541c656e8a8126d62c0419c8385172d3ece4a78fb29f9b1e9c57b4e57960e2ec45844c3d966641c45954431a5c62c720c6c8a7256e445c0c68c3d159e2ccc2188ae307da395a61ec8a7187909ce9b2836306ca09cc9de4f0785a201c261ed2b70862063461e93c10d2e052c3784c3d8862218c7e69333138e291c74e8aca8de31ad456e936b067230f2218c18d0de210c41bc83b3076a3c1c5998b2b159e2ae451a8aa09e0f229c8bf93170d6a4e3a218c18d0de2229c2188b2b160a2b3c55c8f07162537163af84c10f42449428787811072451a218c8a7022223fc465818d0de21a5c3499119029610c49ba93b90cd637149ef920d161d4f7e35a940d15654ee6a0392b6886323fc46593b9289619ac1928dc518ae125c24a8191037210c460a82d104f94ee695b93b927be34eca4853b9a7722acaa06d3c106661ad41f9917f064a125421a83caa80f503491c86b50f4245fca4483250aae15742f1889d0fd2226a9dccb0f1a762b22378c8ff02220ea445388cb0d2e1a4ca0386f123b6155c2c385812771501e336936506c6476c2ab85870bba4ee62a78893113a0bbc4305365817a063c07646f186c604d494c81b9092106360c688ff0d3e4ee445386f0a32f228c5cf8362a31b3bb431746f190c6063447f869f0de23f34a5894b91f991bc6431818d11fe4d9434f8fcd29621bc41d783b7022d1bc60c688ff16f61a7c08890d70de2045ca49804d207214dc2eb889109fe0a1400f822e8de32dec8cb811106c60d840ce86f10b2616142c5918d0d3a4a64048808f035e363c0a387f710c2225c1378326a6cb1a7c7e694b10d3e52fa978d497280d3f36a5a8ac88c0f2bb49b292f0831b1a7c4318111031a3f3445394bd29764ee408b83af0c0d52fea5a94930cd652e27e6c8cb114e) (ReplayFast.packedGroup 6 0x6400b89ae921b0d0c56e8b0b08762434629474b802e2802393c37b19820d541088726886346d463686f3068610c456c88f117a629ec3a58eba97a72b2456588f10686320c34f873322324c123a5c7c501e2528a218d1b524ea31b41a18e71022e1f1c5e9843111e237cc22380f10e96501c47188e707ce30840c8869b0b6221846ca889b05fe0dec2314bd386660d0c303811711e21f1c078940d11ce0f9445285eb17a5181e3038b32a4eb31b45878b0124ea23c41a18b07022e1f1c6f98aef01e2389488f52758686314a11ccd3d047148a62c685e698db23341a18c6d066648a47b09265919a4dd45fd8adea4530ccc33a8add14a62c0458289d317f633d421d869f0afa1aec45285f72526253c0a58c890d36251c2d8815903461c7a913c7c71129481e35e8c89124e2dfc4ab80c906aa0d641c7821ca3eb25347dc51218a72448429d51b5810e46d48efc75f167146d60438c71961a31c456b4c238bba308a8d0c0d10d6e182a8c9c1d5092946367599183124a3d54068860aa307204410c8bc2a22f111c88b516d87fa3f9a863c4a7218d029e3fe80a6a0eb006c83a4d0b8136342a470c8e11c85452620e9192a27320a49ad51298756481a892c5ed23bd448e4318266988b23dc6228da12395422e1b88103020248a2792c3912115156604d85589dc73b8c792511b8f664492706c9031c1938be7178070a17705ac8a440118072004279fc3191e7d42164509404a10701ac96b5075a36a05ca61cc4ed18711d2e36594a48e8f1d1c3a5473f8e821cfa1cfc79d073d41b69e68efaa02726e4809505d80524172737c4511cdd02fe0db80be9c4300649134d0b804a342a470c8e11c41415e3f691289ffb23fc8914b8780de46825bcc2a7170d07be3b581ee8e871d0c5bc4fcd88a24e1a11dc7a3047538a60378e288fff01bc3ff4f9b8c324faa37ac6a10de914be369852e81030c7c0404e87905a4b726e5c3331d0d367e2f0911a9a4311f482b4ccb88ba4212659c34325492e9e049916c947b15b484144d38c32134a510c4af20e926e616a90ba8e4b0ec47fe446b81360274235455983921c948c645278dfe09060e4872a83df21141208790831b210c5b24131815a4ea2088cc3f150d021e0c68527114e021a04bcaf515b62ac47048a7e810f04c40c68087012e04448bb93cf292221041a181ef0f4e18a48368d0327c107be4208af714e244240f74111822214ae2839139160e48fc135cce715ed044651e8abe812f021c098818d0222025c896826b075e29045c688df11b60d8c1b080d9058a08945be87f301164d2a135c18d010e14048bb8131115609ac8c183d9908241c41ec89d714ae286c56f8b1318ce2c545e983391bb23d6c3af83e907d632cc45243d987b2372c53e43d9944217ac42086fd1e0a3b8c3178bc909da248c942426b965e2b544f58a2f16164a2c58c8ae9151a499459b875f039e2294759862f067e0d043978d9f09d6243c87d4097831a021c098811104d6025ca3a811719962a52135c18d010e45dc135937c84d30ccc13492e315bd09ae88c9183088e314c8fa8f80812f0edc335804d1be645dc52086d50dae2e3446f88db04d64cc494a80970a7610b43fb4087914e04440c681310ab223d4479852b13722e9c04383d9148319ac34990df14812e9e56a8b3d0ece4c624dcd119260a15640c688f30a5604c45d3490da2322b745598d21277224344dc8aef01e642fa6e5c92301fa3c1457148b3a5162c645469265197d14ae453818d0ab223cc2958ee9010e23d40988111230622cc037946d20e20b4c16793191b962b9454489231629372e8e193fb1b660eb46f048b3831a156447a8ee911e622cc1f2907123862f4e56f8b1315060e1472348b38262063404388eb0d2616be2c38832810f06342ac88f50262044434f8b8d11be2f4c04388a7075e16bc9a192748b5f0ebc2d788b306c60d84061822727c233349fd43d987b21e747e643d98c520f62459cb07193e4ac46d98227009a22ca2d7cb0b25162cf48cb8d98893b16bc29c408797a615640c68131114e237c5c6869f11e623d44558087259249d2043c2671b963e6c223928d13ae295c50d8c67162e2b7c5418b1519a635c43fe8a3906720e14121837101f203d412280870b3e12745b3528da51a2884571528d8bd61bf47828ccf1dc618bc5e485c3197e4a16544879d266a334a7cdcb0516022b7454086fd1a11372e5978ae9151a4994684450798ce141c58a4a3d95aa0ccc51e4269887609a25e9c18d0ab223cc0988bd30a5536a63d48d329a432b74559837b25092f4e4538ba715922b4456590ab15592e9e7cd83b71dd244644529319174e01349808c9e974f3ba498c8ba70bd6319c58b8dcb16292e9e5848b070f3a372a295c18d0ab223cc47a852a8ab306342ac86cb26a2332447182d5174e2f4a2acc18d1b52063436a8131022234849b083af0ab24a344655361a2323ba47cd8df3114e28f464f88a5260317ac58a9139a212141a690c18d171a1b5434f81311a42156481a926f114e44e293acad115aa1e749805139a562099c93a85eb2272182a690c131031a044429593e5171a317c16782d30daa2f8c1d990131a4209f2295cee9114e14aa474c7fd1eb914ae88c918318a6111c134cf611f0104c60c6811111d203c641088f111ca1ccc5c682c716fa))) (q (q (ReplayFast.packedGroup 6 0x285454e462987b219d42f5862911421d7c5728b3b14c6278c1f68bfb19ea10ec35e86bf129e32244a38929222d27569578ae48c53470c1eccadd16022c1c1ec83690d9623cc4718b0b0ff621046b88db109d22a6c5778df320e10f6604387130e221d2c56e8b0f290a4e6467a88fd10b21fec28392ec83a345c455a91c31565065e0cb91df032e2b5c58d91c3161906d6142828105d609320d3c7fd10760e7c7c6847e832f0f640cb81a713aa1d7c59d819707b2069c0da875f15a227540e841b5832e0f640d3875f113e021c3798b151656424457b91932125069e31486f1034e06d493a4e278f522aaa0dac1a70de206d4638cf49162906d60d386f123864e620d3c6f1034e2b2c5648acf15b2291c4e388631d39069e04381b50e3e16e42d58c7111fe1bc47138b13163a2c540d388930ff63352713d1c318e106d663888ff0de20ea404381c1036a12441f291c3163a4dd446a4d9da3262a42638c6f1010e1bcc638939f232638b2638c087160e2c3ca4083391602069c2958a9b16c61e8c1bb862d0f291bc68bb934c8c532ad4a4f8ab287b30f643af8ad107b21d7c44f8087032e18a458a8b371656424457b8ed127c118a68b883690de21d7c59d8ae525ea2caa1ecc19707b22ab45658ac9159e291c4e39283010e1bcc3148ad510823c1465f8ebb0c5e29ec27684eb18a62e8c54a87a90f2118a65658ac9159e291c4e3886306d252521ecc19718e236740438e27236a2ad456f8b19142a2a7463383d918a618a28dad1c318e13b4662983d89c4f367404386f31c4e3b4462981d124a9424e65f8a88a053229467591969b3b021c6ce8369293e2ad26cec6f31c4e3b446298d9d28993b466ce8b1d1666424c57f4e279b3a52dc58e4d9da3864992638c087032e2acc3788369160e2c2c6d993b915de0f646298b628de32c1c56e8b0f07da2c044e98b0514a619d4a3088d3296a0c0c2be892b191225944a38add07da10ec50b89d3160a1bc419c91171f720f2446b81f7228130c6079863088ff28e46528548832f03c48ef8c7101e346d4078847f032e1d7c56841978e221c4c3798197186235963af889f1c4e2c52618c9010cca4a3407b85e587661f2c465426983c219a487441978e221bcc1a182690d9623cc66488e307ca0b546ce8429032e359447988a10ebe2c1c61885e50eba19a4814875f113e389e63f8af69acb1ccc7744c3191e631e407b8df30c0d09a633a86f30e4609a43af8c311ac9365e6738af89acb09ac58a4c318cea1c8c1348c310ed61da43af88a106862cec6cb8ae514c6289c4f18b371ca20fcc69a894f240d30c633288fd0f8a232c1bc875f11422cec5728a6313c600460088ca297fb1f1c906447f88fe4a0ca1c4b9799ce2b1a23fd1b501e21c441998c310d9623cc47188e705aa2e5c8bb8c6317c616bc2c8858d1aca11fc7b08af116322c5473c8b1688ff1c44332875d25c211fc46587cb0e7e1a6c27f801d17f935965808d650cca327a6b2c75d290207847134b9791e61b2c47188e705aa0f941a18d9d0852065c0cd8b971aca3b442f2875d0cd24b8c814c33320522b7a768cd6506663b442f58adf01ee450c814cfe715053f2e1dc88ca9acb2b745808b0b10823f2c54d90291aca2bba814d14320e12e5e47986cb11ce0d0c47182d50852065c0ba83e50ff60ccc4108b9718f23d845788b1509821e849274c798cca40a25cbc33315ba2c044e98a17160e10ec452837b172e31b62fa85f70e4d30c619991b501e21c443898343186231b463c8f6116394a3670387c51f654a16672922781fa29fa63cc3430e261c446188c6d244e31e49718b1498f30ccc63c88a4a44f0fcc1a18c3118da0ccc7038f61066629845414fb38cca17844e28e0d809e438a703cefb03c20ed433491931c1931b63a58b0f273231b47038efb03c20ed43348e0d8f8e014c8744e0780a24f7c3e38d95876638344e24c6d863a1f143328db5138a2164a414c3186661c8c33a826925c6295c4eb8a1b15be2c745fd843b07ce1af435f88a50be217bc301894f07920d6449381f1122524ce47e87c50bc230c2303cae51fce2a22283c31b244d09a61998add14a6274c58783e717f610ec67a857d1f6503c68da826911421bcc3af80f113aa141c5058acb138e2b2456793c11d91141e3af85068a5723fc1d983251c661c7c0e08e068a0f2cec91c8d3a81e3227c37980f10a0e2b2a078c34301e2045c3af860718a614ac59b460786864df2078c75f113e0d0c3038ee928ea1f1c07846078686045c3038c5316764bc45954607868624cc30349d5a2ee3ba2486c89b1b2a2252134d1b5068609a44868c6d1596275c50d8b0116262c644208ed10be217bc9b88b1d18be2c5463387fb1db636cc6b888670106166c4ea4c6d921a31b493a917706624c1293ad29b15b131b6971890d06862c2c9dc8aef263e314c98b490d98c61bcc4868acb15924f046418a7b23263aea486c34318da24328c9c3b50cd64252636c3b511fe045c19287c71c661c7c0e09192921b0d0c631890d25c64e9458e490da6662c023a5c01500321d2a134d1b50de609a456592830a0f2b1452389c7087f0cc4220837b087e0dbc1b8862f08630914121931484d346d4218890d0686045c1348c5325c6141c58c4c538cd601343e58ea10e3e06fc0da8de884d30d0c1344bd3802a) (ReplayFast.packedGroup 6 0x430206ec02f046e037421fd231187a4e6421f8cd524a910fe9cc8c3d1dd214941d685eb120e40a421f4525a73230f448386b5087f46b46f9843e86bb17ac31787830f3a497206ec8ab032e08dc20a802f01ba05ac87f8525203a0b148ef88e481bb22ac0cb8237082a00bc06e92b106ba058c9ee822b05a630a4472869f117633b45144cdb99b62cba294cb3715461ea4926435d8a4a0f84037806b288e3ca206ec8ab032e10549378227171a468c2928c290b22161c0b486931d0a39b2017c8ab032e08dc01780dd021b0a9c906922310ae005c0b483e11abe433a06ec237005e0da44558197241a14a4086816b217638bc0488d691d06037483288bb06ba22fc92b83dd064e51e48b15065a41a42ec048816b1ad23a0c06e80c321a201bc2ab922521e620e434f8ccd160e29c454d488d967629c455545299156065c11b802f241a0da41d688cf021a05ac85d80911ad24194741926f21a2030c1f288230aae223434f8ccd0a5142ee0b58459002a4c2c1ee89b925a541960b580911ad23a0c1af90ff1c3e4192741c16b01823a0c85d4d6981b2041c060410d9156065c11b802f241a0da44318b970abe481c6b4809112a217ac086869f161e33ac70f520d90b20a949114d698abe08dc01788ab032e481c0488951021a1bcc70f90cf0b1e35a450e5207803211648c3806d28cd2e5e045808d01122e5a86bc3ad0f960caa1aec16b219e0d742ab80c11d061a72717d44704560b4487f4d53882a38bc92b91d70116022422c402f9156065c11b802f054e354c9f7820921ae092c17b82f91061435e455819724de104420989b921ae2e226a9c8ab032e08dc0178b91054e088c1128d531f5a42342c38bb521af39cc8ec4b91854e006c20a90d924ee0f840b18b7127ba4d3c6a9402f9156065c11b912d240e00bc1b08367075e4d941f083dd053e0a9422c90d7012202248b1885f01ba2e44038402fa19e10442ab90d7256605ac8e1869d005e1462903c8ab032e481c115944705a60b449a783daa40f22ac0cb83ad044e435c959816b23864124832802f0e3e146470f8557219d470e41b908d175141960b591d926761a741e9855720c9435e2af90d7106e42342c8910312a23a16742871ea1af157c9f393f7272e4d1c86b512d882a44b48e191df91760d828e1d1c304560b4c9a791d6a387089c717cb8d1852209c71751ad968a498457f51a3a19e01c40b18524a31b4eac6d48a76a27b31ec58e4f578f4e3d5a890c3351da53c9665f8a909ac3408c1554c87870608f44508ca298db13aca1247b582c60f8a008c33106f60044a1c443f9a4a03f454841e9811e07a2135ca9b071e2d8c1988ca2846f09ac11b8ab515662ae455d8abf0bd61bf431784eb09da270c5218c86846f44f46368ae5247e2c542f58a6313c610fa07fc79d0dfa17ac31784eb09da460c3da918d23423c1411d8237124e2d9407f891298db31b456f826b15d244f457186fd0bd618bc27584ed1ac1072e35b81cb0e55358652589cb190f484c7824c6da27a09ac63691ad13ae295c50d8b1316321d7c3ce88411e4a3d743fd880f1022321c26085c90f3a1d7c5e28d610a2e084427194710d3e1adc7aa88eb191224741f28b7f2346011a792c26b235a44f47928c6c94831f2c026866b22422902792cb1910821e7450d8a5713ae460c7928a9d071e085c18687b5046e3a4c13084bd287e2494644891d16fe012419b8d069e4b2c646d9823315e2093c3e58f25009a0edc6298281050629041658b8c9e4b2c4c50d8a5713ae3c9454151ada15644f61358b01160e2c2c3ce875f15ba294c4e98d711fca13ac88bc33108820dec8454305860a21a248bc91711c531b61358c6d216f2aec89e8ac298db09ac61e8c6d163a2c3c4f98a7316762d1493385eb0c5e13b427592131a4931b661e939918da1ad463d8ae49f1b157c0864c6d9a26445c7a4426b9156065c13588f1216e42d2135c86323be3e348e191ad160e1d7c56e83fd160a285c4e9826b06621104a1c8bbb0d7631b28efca4313862ad45598ab915763e4c5614f8d96761d7c7c651c3a6ea46d663d8adea35b42ac572923918f5445ea4690718d6a31ea2acc5590e550c4e1898352a09b15748269186a0cf2c045838e2515de1e84a2d4f8d963a2c3c74ec3311ec12e5e81b80150e96006400b888b23e226a44bb89891f2509ae56e8c7b161d060604387130e221bc437981811c420b6437883a918e24e642f5826b1aca32b2135c5eb120219942f288cb0f3632b43af876b14c6278c5519195047a3a743cb8103262906060438711172e021c3888ed10de20ea448087130cea09ac58e8b1523e22bc43d08181063a21643a1849723b618ac705426b810e1c4476886f323861d7c1354b979da22c1c5778b010de613a43d0875f13a6294c6568bdf0bea46b460c43d987b22ab45cb8ac497d308f45f44b97810e2b2456587110de62b445cb83690d9623cc4718ad511ce1fec42090351b62447c2c8858d1ae22a5456384dd20cd2e5e5658ad925362e5c768c7c50c513a7644f86370f1a4502314c8fd0cca178446590c321c50f660e883d90c520da436588f311c642cc3fd8ee904ce470c50d8adf162a2c6458b879d1b620ce46cc912b17863764185905c8c53021c38887130c522b7c58e8b1523e233d47a487fb100623f458b88590a0e)) (q (ReplayFast.packedGroup 6 0x4ec48ec8e83002e2de486582d127dd3a162af910325aa26e49ad4e6da33a11047364e83a566157c88186c909b637bc50e937709f939b66898ae4940b26c44d7802114da2812732c02f122e05a434b869f0d924b548628f01264a395e9a7829f13720f8271fc169285538be6648169267609dc0444cc9811e02447c6491791e61b2c6648917184a10648de858d174a1d643a993f30cd2078a714caab291e2cea712c06d00d620da6cec9e71456299c4984d6993c6289c53189309ac7013439282831422080c8d283da9a0f0dfc6834d5f849a0a0a1b4c8f506d100be453802e94832cec3af8a409a5b058c5ebcbd707c1342e5618aed19722aaa67dc89d11260bbc1934c5f95ee514c5388a9897bb2c3c59d8aff098249b25cbc80315792e4611781b494831e845e249fb866245b216ec79d0f822f747ad875f0b923d5c67f84c1178a0aec28b872f05ba1adc1288d0b1221273629c85370b12179a4e0ca9514e22b424a1c3711de62fba459cb3715ee1e9c45948e184ce441a459ccbd16691e4e20586c30a52099c3c98a7121dd223e3fe8db08f2714a41338ee90f26008c22093ff24d21ff42fe8db10f0639d419889c9140636423c9ca7115491b0e1bd838315251a6634c8abe88670dec3c9440b952e34cc573423785aa10ca0cbc59109b503763618916805f0374580802f1156065c58a823711fe318c58e888f156a390420483a91f9a0d8c2058b171382200c1f08d9326ca464c578440b9c8204342058e2f140a511c115882516f9223e06e8b13005e08dc6318b1d162a2c044479191162d223e06e802f046e2c543af8b011156065c198840b153a085c3d1837d0d1508de06e8b15162600bc455819716323d2463388f522ee317c2078c251db62c5c36a8b8d15e20b3c6998a9d076647946f9849708a6412a07fd44707b5037606e802f075222ac0cb840906c6390407f823712fa2c1c54d94470ebe0f849b29193116508de06e802f075222ac0cb840906c603fc47f8fcd1c822384595875f046e270459683e110964d9488f919315e908de59588ab032e00bc06e8e4101fe043411b888f0456316c57a806f1399238606e802f075222ac0cb840906c6030c07f88ff1f9a3904631894313820f849b2919311c1270671f944692870ea420483630186318c44788e199762cec2958afe911f0ea420483631c82464c9b283e10816511a295c75f0f425272205cc6311fe0c943e383b30a56223c82691d90d2e01bc0358825081605a4834889d092e34bc2f1915903c9037607f802f1156065c06e897d15662c1c54d837d066223848c98c8a91c31d7c459d03d15dd03762f580dd087f2ae48518b2a846f318c47f83250f8e0ecc295888f1732440c4fd91d9054e08844128e2881bb03fc0178c6301ba08dc37e8ce710c610fc8c990ab291110fe52789cf1f2508de35a89e3144e2aec19889c081ff00bc07f86f1273230f41d488ab032e10241b180c3197600bc07f86f127322cec9338b45238a1e746b194b7046e340c555436991c2309207fc369087e48c461e939919aa03fa21fc369005e22ac0cb88f518be103c6128f77171a0b3c21f8b2b165e399467d911b0766404c57a849708a637cc0f2443f805e22ac0cb8369087e25f4958443f805e22ac0cb88f5184a317c5c682cf06d223d4612869f12860ed41d986fd0bd610fc696918d1165250e47a8c250d3e103c24b81c5087f1bf43954369805e45dc61e939901fe0da459b8a6b13d63e4a1b4c6fd0d6a344c4f18a2715760cc476440ffa73230f45618b3b13e6499c5398a37168a47146738aff1c962a4407f8aab046f314c8758a4081bb17ac933913f197e3672017c02f16262c0406e8b17046e2c748c88b14846f00bc06e8b170ece22ac0cb823706d2105458c8b1518ce1ff49fd921924dd03760178adf1602286c52b89d7046e22ac0cb80dd26ea2c7458a8f490ebe043421f8a9d0f4628241c1823d288a328c6bf88a3111b1494493443f962a2c043eb8b131436295c4eb83c1075a233c21f8cd48a4b22942928608887f1d7c40b8819004623546bf83e5124e32247e783611252030c105843f0c1e2294292c4bd1f4910fe4a18441114617bc489824306ee328c1008385052a01ec08240dd86d244b41b48b90805f00bc29280dd27f22c1a06ec525046e03741b48863005e19d44468cfb087e0ebc5cb86b511a2200c4f38a671f252236975888c972f48fc7258a888a4b08dc06e8369005e3ba429289d314a62c1456e8b071c4a2c2458788031b1a1ae435d911f11a6518472b83e5124e49bc4bd820b145336fc3c34525846e03741b4802f0bd60eb44318ee91156065c33a843f13be288c52f8ae316562cb4599884b1006366419e833b11a2234c6bf94610fc61a7c35e83e5124e14f48799277122612645cb443f8bd63ba42928a29087e17ac4f99267146e2d049758c391b323acc31787e309d6152466dcfa5131528a629285eb1dd210fc2f58aed13e6499c5398a371682366440388050c5e427483f45258bd63ba45958b3b087f1ad4814435d867a244a06ec02f046e10fc06e88ab032e08dc20a835d00361b5c5c6822527b90d7606e82371156065c20a927719b61bf401792b10a52007c00d8ee918521fec6d693dd041608941028fad0b5e43642c8858d2546116404984ff06ba1e0c3cd85310cd6) (ReplayFast.packedGroup 6 0x453422c832724ae02220e9c02f04da26bc26b88fd03a6328443c8459036622f43ad4ca183a600bc136831b135e135c22c8169036641fc82c8ca125aa0b3416183e0a0ff0c6c136802f217226bc26b8bdd03a611643cd88831c7e4b548af850ea0cb49346e2c4c124fd350658a8e9d157532863cd802f11fa22643fd89e1193f317c8338d932499074e017826d21720c6c4d784d70f36074c41c89fb17ba327c42b850f98be419c93e924c83a700bc13690b9063626bc26b879b03a63594287474ba6c6110495d450f805e32842de85d91fbe47c45e9874b0982143a650c02f135e23f444c89e1207e08dc5b983da9783328433487528a0f3edc00c850696e7384c5d5801f002e181627d860493c3420c70d41d384da00bc85c89af2676135c0b481d3005e05a433481d71a821b2486249af8de61c4438988b289af0c6c136802f217223f44d78b7308b202440b48bc110c2332408684d722c602244f092d5219e495a5e0d1f90bbe433c1f0913b059241925b9c02f04da23f44d792b7063642e499d8d6516e627ec5e085d91c62215c650903f25aa03b43ff4b739c1622548679467106a40fc16993dc935f0c6c136802f217223f46e28fcb135e116404881690d2e1a7496a874523f2323443087ef059a0f824d7d33b1aca26bc41c89fb193e17647188b73194141265878b3b15fe2b0c55587bb1521409658e8b3b223e2bfa7c6d0a51f6e3f7c5e9874b0f763f1a6e2c31b00a609b401790b911fa19a45ee8dc508b202440b481d7037a1a5c0a0869f0d921b3496a80ef198633ac92b4dc59b8a35966b283269b8b4cec4d7883913f6327c2ec8e310ea62dce96a89b916e5327e7db8a711fbd27ee0488e2f10c126be8fc8e0b112a17646cd816902c63edc00c80171fbe386c3d185079a6626c218dc26d005e23f43e3930900a226bc37987110e2622cc18d8507075a232c141873b05f2226a283c26d005e42e447e87c7261226bc37987110e2622cc0288c9f086a319428387fb13f62b745878b6b156527ee97e89fb0bd63e348128adb1b8a2b92812c5eb1c964a7453c4c9fa17223f464f4e7b85a608ba64fc31b0f8e327c2838e0b1cf640941f182a5207d26be017826d11fa1f1c9848051217226bc047831b20920eb41418285243e091c113933b01164b5499e504984da26bc18d808f005e23f43e3930900a242e48248c65243e141c705827f05a6419696a91d91069412613689af005e23f43e3930900a242e418d87c7193e141c7058d9b1cf7058c03882372295366e8628696993f023c04982f51d9e0f8c1ed827f02c60e4a4d7c02f04da23f43e39309217239ec1d688cb2092116499d8d9b044e088c96a933d135228044d78c9f0a55412604881690d2e4b543a28321191939ee017826d11fa1f1c98490b91cf611645bc85d919421b3496a83211c620b24809c23707b539ee136802f012239ec43081690f8e42e447e8e3f0d9a4b541908895059208dc1f04e7b805e09b473d843502d2024447e87c72612014485c869722d61a7c190829f191a0f843a282d1119609fc1bc823325fa404c56e8c7b1565404e4fd85eb1e020cc41b749fb95be2ad44fd8a829f1b0cc4780d33914f139ee0b488fd0f8e4c2485c8e65a676074e08781c303a640926fcc2ed1135359e576844125f935961618e7a99431d64a1e869685432e641508297267a022a64fd0cf0826177c6504bc1a3e22f4c3a5940321492de66ae91f1214a28168878fc691671d2c8f88ce717a51ce658e8aff16824c0c555426d805e22ac13680f107b207440c086f124e907460e88aac84db00bc5bc87110e2609b448088b30e721b2436592d51c420c5618a881c916700bc5bc87110e2609b448086f3184a38849cc84511e0231c42f588b312db32fc76d48b392023bec1da81e10cd243a43e88279092909a61da82688d23065424b468d92020ed4a50426d805e2de4389871104da1a7c34686cb1c423c0446a83e517ad09b60178b790e2213f438986f3078219d46b28ee904ce09b471093992462498c63882d92522399446885eb07ca1af44528bd7067632fc6cb8bc102c605ac3488edb0fc61f941ff93dd075e0a44105896512da22cc959822318ba028429448b39dd212642598549096a167c3c388b284db2de43798d650dd600bc38884fd0e2623cc47388e3083210548de858721e6399c0778c9f0cd23b0434d83d507ae09b450292b084db0edc465814504f209b4a00803c940b1bac50280171ace31743c94d67876e48cc46582790289327e9398c9f175e4e2473c928515e135960178b790e261c443798f771c424e641528f0118e235942f58cbf1db60ebc6b390cf1f5a434416990c89acf01bc2ab90490ff21fec6328df91cc935969cc8c710bd6359c1988d6511493dde47980dc9b2f365c5844e6591a64ba25bcc02f122e2de49188f0127b200bc48b93991e022de47328f771202078433487569eef31c476d8267223a451a7a4c05105093a0e1da81e10cd2050a5bcce65005e245c741869702d22de2741cf010d3e1b2496a91bf1d0634ac9a74e83a5aa495c6ea8e8294c30cc45304edb951a344c5444e65805e245c7328f011db648c4774826711a21a7c349853d0fc62cf46898b349db72de436492d5053e3b6c6328459269e395c82b8dee9db7519486289b90d1e1fda5bccb990d26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23cc36588e711c646f41ea8ba8845b00bc07780dd021e09dc7bb822d27310a86a1c8abe821f03bc087802e84ef199402683b7265e116404981d284db48c4133826d11a64b2c95783fd0bfa2afa136cb3b1586092668b8aaa81bb00bc07780dd021f09b46388d671db639b40339175157d0376087808f012603bc01780dd2732074c116cc710bd649549938d1315ca278c53180111575074e33287cb009a4c241db90e30ea243a206ec10f012600bc077866511e61b2c47388e301ba37cc20b91bd0dd616bc19785db0b220f5c17e8249003e13fc298879b0f264ac2087c02f01de043c136866503a61bac1168e210e22175499d8237256609dc1ee83db287a0a6c96a875484ef0f948f987550d3e23546b342378baa13c460f935e845b09b411b41d3805e03bc087826d04523884388855d267608b49598dd504ee074c869422d805e1c448818e850d925192087c0ef005e0a849cc831b0496495463885eb021e3ba49188267264e229419885fc821f0cb41148e210e224cec1168dd5054e043c104422d8e224acc11691031d0a1a7c96a829f1a560b5a18dc02f0f96013498483b70e8e0cac8ae8c5904990a86479891701ba37cc3888713002e00547ef8fb70f46141a136c66511e61b2c4738419237a176c80b42378e2605a473242298e2638ba087c2290f6a0e4a07fc331172503be01788ab01de03c404383d903a21bcc0c08eba81df00bc13680ef021e390420483a906c608dc028936507c2511c3e380fe846f3bec34687c700a5043e077826d005e42e447e810f086a114c228823100a62f7426b8f8d046e143c18d885713c213ec150431ba8220c6c8ad884b162e019c54542a18bb21c4444d832308f24b543ac410f84da00bc85c80ef021e023c70382312092143c150883910b2504418d42a184da03bc087802f0462023c70390b90a1e412418e88fd0a261e6c46482a10b0e123c1bc829710960c6a2c3d1bf1372161c34986f30b760c6ea3e8ee924fa0c6a2ddc84b175d0f5e1eb869a85430c7495385df0541144e18e88fd1c16226c150d1bf103a1d043a682a107b5143e55983310a1d0c6e6218b14821f09b401790b9021e03bc118805309ae08dc4fd8f8d10ae2f7441c8ee9062e316c63e8ee9062e316c39a4317962a2bdc81e8aa2852f393c59a410f84da00bc85c80ef0462014c14b831b09ae08dc99d810f1b863e3427d903f16e60c5c991450fa5862c0218bc06f0d920c5a27dc5d911fa4cb407592d5267a1d6427d81df0b7601c226bd06d0e2609a218dc62b28ed0a5e0178231217223f477d823726760a5c0878dc31f1a176444d889306464b5441a8317a67a153c3024297846e38bc7c685d913c2224a11bc7110e263e32118c8fd0f8e3654984805081ff23f41d9874f138903be136802f217223f418d80ff01de08dc42c82f505f60f6c86785df0d922f0437982310f360c5a118c8fd256e08c211bc02f04da23f418d80ef01fe42e411b82ed05e60a5c3cd920d09ae177c44190cf1f5a4b941058ee9249a317c5e2906689af09b401790b901fe03bc18d88fd046e0bcc1768297241a1e6c8fd87fb193d0a5e7058895219e3eb487f806b175508de017826b219e177c14b86f3046e1e6c4648317a5d2493462f906709824fec73b8d96846f00bc13590cf0bbe23f495b823684d70f741ed816302d6511c9ee4237805e23f444d889305d2143c118c73918be419c1188c5b278508c692684c11cee144a077c0ff063609b401790b901de21647748bdd18be135c83340ef81fe0c6c136802f217208dc18b82ed05ee0bcc5ee80ef0f3608c413587f30e6b419462f426b95ba09ac55942318f36024c27e87fb11a60f9496590ff0462317c93e9066846318ac26d823081df00bc85c8bdd00a623f444d88950e821cec3fd8fcb01de377487f4317846e03fc18d805304da00bc85c88fd10da1d042ef87350e760c5c0498fcb106203bc00e940881df399c0a08df101de066c5eb4831854a20c2436c0ff063609b401790b911fa21b418bc79b062e2326152850f0fe521b644d889305d2143c3a2d03f2025143e3da8e1a846f03fc18d826d005e42e447e82370f361d141798bdd10da220c3f9850e90db47ec4f0850e8e8b08dc3cd80ff012613f418d826d005e42e499d8297258e232418bc50f17b90a5e47e8bc125aa0a5c18b889913720f6a11bc0ff0636014c136802f217223f45ee823705da22544f08c5f20ce3ba426bcd4118b63712118c08f01262874412808b046229a211bc02f09ae177c04790b911fa4cec08982370d9a1d343a280ef02823f2a11bc2a10d2e058c0388317112a0bf411b886d0491232674f8a1d0115135e47e889b062e4b545e041d382c608da07fc31b04da00bc85c88fd135e135c0e988c910f2328422c933b17821b2436690cf01fe3ca2650c86f01d621e404889fb09fa21840d9810d0c56287482c90cf0112495c96a48c9805e09b418d81d3135e135c3cd88c90bbe17646508459002a006400b91f117a6519c91e89b09943433c0b48e3f07c21b3496a9447053e330c9ee48c9a17223f465088c908b24cec6b28bc111321b2436692d517570b4c79448c991fa02445d581b320b21d6c36486cd25aa19a44648cc31e5208948354bab82d235941ee902307c6226420992d517564fca650c10d0c56278486794671132) (q (ReplayFast.packedGroup 6 0x43f4108885d0ec2363465393ad068a101445289271e823e7a733c5ad0b721d6a732c32705d20bb41ed4e63883e23d44724e5791e623944718e4f8dbe40d271ac8a3067a0cec31986ff1dd938ae1b190d101d20b4c0384e0d8252190a4adc5cb0436256c4cc4e0799862c326fcc385151d377e00c91b29bab05649d44dc59012202c49349b18032005400b89b09b87204c844435192c2262c1a84d9b96ae2ba25fcc1d517f1365e98e93dc9b2b3bd40694313862618226b3c15903e20f3a253c4a72852431a6b0c8451c5535063928d3184060932696c381157d34660ac83ce99b732bc5954801858a0aaa3dcc79906de13ac7d247ab861620044344033807600dc0198a1a8dd71bac5a187b9166d1bae7318feb15511a3634687ab16851a36375868d15f9330e57e84c116711ec61888fe28dd71ec43754cb196ae2b124bac8ad0f3e2d5c57246ff8dfe25d21f4d0df24010f1e1f4846305620f1a650ccaf16291d1e6578b0689cb17242728cb10e8e1cba4c0c98109dd1e963d288ac8e77239c39d88e2993f2c04585905515dd31f65828af518bf339c5894c5b960a33345894c5986f22fb2613c355152504ce2498133091d307e825849297e3013483b4bdd995e30fc5444bc18cc2400a3dcc7b9154d2ede9d3940e82db01c4418816c975f26e48cf4bab983a2cea5d4c4ff0a612e166598b4d15812de61c0838d14f12dce5a08e7d16892d86126827c94d30ec471a4a11968a2afc1f98ad493f733a455f49ad935a0f722bccdbf176e28f22b9c5790ae61ca24f0c06d09a241e24d7c6610c39245e240848721d1232657f8b1d18362cea441cac715a2447c565486d846e51fa41ec8d7114920c636888291d21207607492fa8feb228c1e547bd9f5e13543fa858905d2225a3dac65d1ec91e963d287ab8f562bea3d9c321044e0a123c9c05104fd1d46029813e8e9f1e7c3d58af680cb476c0324747839233ca3a2ccaf1d191d0658b946b15f11cfe24893b709291cee6d68b848e7340cc4734735a37e0f72378d1d511611bae3de8af68d1b1ecc59c462b81c217f2314c1d51a31181e59f8b3910062d1a302c1cd08c917f62388411058a0f822ddc59521d116be81589cc8b2b079c0ca81990c3d161e3af903a8a27036c310450f95b22bb45998a911c122b0a283cfaf0ff113ee1d6945889b740c42a641618da2058447390312136188a26bd03d09d2227c649431b86362aea23fcf6303cd11e62c585e688eb2e9487943d98b1e136a1ebd44707c10f566b083e2865f2aec58a806715110cb62608af1190629fa18dcb070302181a11bc29f104a1fca114c29b07c1074e41e8a3883a323d4612418186622aea087c7cb076e3f82078c8fd0f8e4c22077d2af259503764538087805e22ac07780dd01e2021c1ec81d10e221bc4768818124e9037601780ef01ba043c8c987c51f661c447fe410f805e037448080ef0cca17940878e4108120ea47e691ef092e0d8ca2381e126ca0f82087c02f01ba24045f880ef0cca17940e9845308a2388438885d50ea611d434f92d511961e6c08787fb269e48c20e9c02f01ba240407786650bca0da40e9882f04521c443898e21046e09cc07588bf1cde46fc36485950eba47fc39f4273920219942f28efb1c1908de2ed8741237e0c54696807084530374017890101de19941b481d3105e1bac99d8f51237e366c1ed816902c6284403892ff25024acc11b8e2083a703740178369273208a40e986f30e2238841528c2702260f8c6f88e8304db31c4725826b9db62a420e9c02f01de037433289011ea251da087c8d116c1037601780ef0cca037447e87c50bc2232c0e9810f0c524adc3888d3083a709ac38981b30eb5043e087802f01de199406e87c511fa232c85c85e104e61c4438990e303a61f146f9827516f2226c44e82f50e89043e01780ef01ba1f1447e85e1021e09cc389826b98ca37e422c410f805e03bc33280dd0f8a23f446590b90bc208a4139871121c6043c0e9cfcb027a31e43649356821f1f146f9827516f2216444d40dd805e0374087826b03a60c6c136852904ce344c5388aa6863723cc365841511cd074e0178f7703a60c6c867883700d6495c5d5431b8d92155c9f98c6508b20bcc3fc426b821e0374017826b07ca10548679255259e1b2492a8ddf0aae43cc8fe8031256509de3b387e484db2d145558da91681069e59d8b4515da2aac0538b40821f037401780ef0cca19d43e583ad119623cc9cc810f04ee09b40d38ee918e23b6c2f59029197e4b3c34f86f307ca1a5c17ed36506c5069e58e8a73146e2cec5a28a910bd61e7407e8b41187232f467284eb0e1a069a136c1d304da0bec17682f705e609f43fc82270aae20da136c4590e2605a48408e5722d5074e956934f08b24b5438991d8821f037401780ef0cca1f2c1d688cb11e64e6408781d30f9619941d688cb11e620bc91892cf11a20f9434f926f07ba49dc113816b2566468c26585db045b154c2ca41d3805e19943e583ad119623cc9cc810f28ce08a436485572762146434d81d30ff64d946ee8362821f19943e583ad119623cc33a8b1d13e628dc59d8b450bd647143af879d021e2d0465e84eb09da229466d847e821f1f2c33283ad119623cc58e85eb28ce08a403786c923b24ec437981d31e490376077802f01ba043c13b822d04da) (ReplayFast.packedGroup 6 0x34f42458b7e9f5b21043d3949a9f1b16445f14f77837e051a7b2c58f0dd93d4632d87c29deb3bd45484f2995c62a1c4918ace9deb3bd45764f2596262c743528b109deb499c6e3cdc71a9d3b460e78ebb8dee1caa72cc8f1216a10544728c21263a37b60c983d69b731c147eb4c6587c20f6c0dc8c649b6f10d41ed8bee98ab31547428b0097df111c5f74d5f9d4a4cdc1ba4d4196422ca44018b2299b739645884ca188822b8262ace851b7130b65418b131a122b7a60bcaed0d562b725a8ca552746234a2eac7110baa1d4a48bd1bd07b9189631e8625157635c455f463d95aa35c456846258c7a44643128ae51ae22ba23b6cab915c6190622084328c7b2a246b88a8c8c4b0e4479845138cc6144a2e7c80f0c79139e47388291b41126e27184e716cd0ade24d84ee84a32f0c4348083056e094481045ab960e2c843508b2a8b3b36dc5948b330d422c3a2b2c71523d5153e47288e3082e368229ad05b0eda206a245d00f066a348c40d43e987fa0d52140d04121ce00b64dc802c84e3410c07388df206a1344312422f85060a0418f822e825f15543f8412d8102195433588a8807f02043358667007e030c097879b0f92002c456812c82672c3c58e8b290d42305a096cc2d16862c9c5a38b39020f20346f3403f8102195433086670cd600fc26e810719422c6a083c107161a2d1c65d8b30820f1d1c66d80418dfa3f5a01fc081007e04b40208093020d00fe01f83b101c6076c6f6412d811e0204083c6550cc2199c3358107014a0c9432040a5876201346a082828083020432a86610cce19ac1d8804d0082036400a863b06320294083c7c9001604b2052c2831d9e19042ee88970b2214d2020c04d0762041c040866b014a04cc00580411c4200fc02683b1027e0c64741835f0e4904ce04086550cc2199c3358133009a0ec408380810caa1984333866b025a01061d8804d0f66010403840a5809a0ec408380810caa1984333866b026a18ec052812d0f920102052c6670caa1c7c330866b009a002c02083e92566132c349858b0a6901061d8804d064a17748ac853509960102040c03f076201340a28c551d7629a406180e701b2075404080a504e2041c245854f0b3a00bc00585648b3b16742b2d0e30a6e27342c487b300e1153e01f804d0762051406c80a514d2075413881070916020407380c31d76315402184b10a9e15942cec7cb0265159601f8a69009a0ec40a280d918aa3aec0738081014a09c40ea81070916010c258854f038a438c0da85bd044e01c42ee8ea90e5e30f22a7c02f00161a4c87090e28917190c279866e84e3029401f91eb014a01341d8803f028a039c75d8c5504e200bc005848b063e01c42e7854f26ce14ea245c03f009a31541d8814501ce00bc00580d91d760a0c39282030082089c278920f00e109c6049803f14d207541d8804d04e21f2c6f98917091649dc6af4271810200fc02683b1028a036407380c318aa04cc09683b1009a0c942eb82830e4a14e410184f1008104b66168b4b025904ce3cd87c9185a04b64568e8d16190296040804d014a3a842da85ab0f361f243e58533096a22b45a18b4721f22ce2084cb210177344c59240a5807e29a40ea804d0762051406c8c550e3e041ca18804d076200fc53481d5020e315475d80a50175041e1118fd1002d02ee02683b1007e051406c80e7200e1f243e5905e814b1c7c00f88a70e3a002c0da920f21ed0206040803f009a0ec40a280d901ce3aec05d8e4d14d207542788019063213cc0528c15021e22a2052c03f14d201341d8814501b2039c75d80bb1c9a07542788019063213cc20f813311ea22a2040c04d076200fc0a280d901ce3aec05d8e4d083e315404092b500e1020626585370a661f242e792290b1623aa01fc3b1009a04b405287cb0016041c81781091d76167420f80bb007e13cc6288361024e089c1388071091a132c04085650a650206083810b021202943e5800b025a3aec0b783b1009a2d4418c82f704f602041118071007e132c2aa933e96a33ffc22d84f508120f8414f82a700e200fc2658b509d770ec40718e9f83b6356a2b2d2c7096616042d485649d232d0c5c18b3e8b3b02943e587c92725041e096810701ce1884735858f2655041e05287cb00161f243cd812d01e60ec4026810721d2078461688ad164e167458d4107814a1f2c3e4812d0762041c0ea8d5b01c606f43cd9381083e123413892369d1b3a14746860a9d0b17b42f58b10985b2cc45978d73165502ee111841f246d0296096804d185a024408581d5014a02ec00f9014817704b41d88c2d03aa356c07180c3014a042c026809121c606dc0de80bb1d0a06d429b822706be12c40388c330bb6162c2c683dd1b0e23ac774939918e217ac6668cad278130b6097812d0762013407380d901c6049c61680bb1d0a14dc2798112985b007c1118c2d002e044c27a90069d0b02ec26591db00e20c7c742412d825a19ac1d88c510c821f240974e8d9b6e1a845944e859abe3a0e049808f06320a0c60a848c8c77476c9028070825f0ec40268363025e0a0c24284831be63a0c6ad412f8c760ec41b2826304460d8c995804d03c207542438df3025e0514741c655115119068c092cc825f0134097824d01260be470589cd0c8213fc00e81128c770ec40269143027e356c31d88a89cdb))) (q (q (ReplayFast.packedGroup 6 0x197c1b08e2b00a20814a23882705560bc414149a18f1203b4614841521b20f840dc88bb06c638ac8538591131f22e42a64989a2121e42448c61b0c3e164442d47bb81da30a43c4841500de22ec71540ed8f12153c20a888b1f3a03b46d182c523bd03b66cb8205058a03b40ce911081db03b47e74789882a239c3dd878911171b4406e47bb882a2394473859300361eb470c8071203a02f45c347ad80d63fea3c4c41511ca239c2c98f9d0592368c0388d97033a08147e7454f882a0ebc820836106c6037407180d909ce0b14038854f11ca164c473454f882a0ebc1b180e32082037406c84e706c2081416288f50a9e023c1558b71002a01c404888f10aaa34da2a7c16f17ae11641ee4015811a022c044801489cf1054273453981d2187a273d1c121b1097ea238360831f2bc465f8a7e82db202c20188d2802f005c2a7410f802a4b7c3d6801511624b7a021c5e10f9214e201ec3250f9236d200cc01517ca4b7a00bcb8b09cd005600c8017002a26a4021888b112227d447987891f8e097c0878021007a34bc0b6884114e226841d690d717a61eec140818e912323344484977870621043d488b3847a3532448c10f1c411e2645391f104be3574021888b0032005c00a803d1ffe1e24479903711220cc47f18d4f018642941db86690289224612f88911ab91e2612f8d5d0f1222467db838f0662097c6ae844117263eda3c4c343114e47c400b80150032043c01e8fff02da1e248528df3076e2f4c9478d491c42136c4c7478984be357422088a700ce47c22c3c0fd26d5097e45380431116240400b80150032043c010803d04d2063c5e984b71f6e26a471081831c9a26c412f8fc6831f229c8f88017002a006408787bb1a92263c0b092b282db229c8f8801700320054021888b0cb628042f5866517a6037464b8ed48087005c00a8019021e008442088a70e46005400b8019021e05b45e991f10dfa010c01e85870f3627343358789031d161e0b68bd30e46161c3c4c8a723e2043c00b8019002a010c01e889f0bd617cc500898f0cbe27344d48e211a2215322c3c8a723e231b437e8017002a00644c48977187218c42c38ba30f21161e3af8fde831f32fc852416d914e47c400b80150032043c7d68020821f229c00b8019002a010c01e88b317a63f8444587c50b0e35748f8871f1122197c29b845909a2043c4c78595031e05b43c4418f8032005c00a803d1ffe186483b8be7214905b600a86970c3e063c061929902da519c7f59036821f006400b8015112222cc5e987c5007a010c32f8fe1111614e42de91f1021e0b9c6428ccf214a27d434f81b111e242d49a24891a3e2005c00c8015008600f44598bd31fc2222c50088910cd633648524891802e006400a8a01008600f44598bd31fc2222c3e285390b7a037437a8ed4821f22cc5e987c5002e006400a8043007a34bc5028c8723e2306c852866b1be6043c4488538990f22cc5e9801700320054021803d1fc23ffc32980dd0e3a190a60dc017003200545028a01008600f44598bd31fc233644454a05802e006400a8043007a22cc5e98fe111161f142c38d5d0cbe229c29c91f10b7a1bf47e890a5039e1cba459c5870032005c00a803d0f76229c50290a50cc6306c4d080f11165306e45391f109d2161c6ae8c872075281645391f1140a135c7db4a058f8e1eec2c38d5d17ce222c47e865b11960eb45024be78dfa371a459c3b70b751eee06e8ed5114e35248f846578d5618222c3cd2f0032005c00a803d0cde3edc2c387c517a626a46ef879b047a306a2c3c6570b0e2f4a32bcd2f0032005c00a803d0cde195c7e388a723e20ea447f88cb00863f848c9865f1116429406e8c551d4e32fa2c3cd2f0032005c00a803d0cde229c8f885871f6d19be3e38be68caf400c06e8ed50cde195c8f887051165195e3378bd3002e006400a900314023edc1a1803d1ffe26a43dd90a5076a195c947466fa006037476a8017003200545008043007a3f848c9888b0e3a42943508c8323e2194c33750039f6e005c00c8015008600f445391f10b0e2f4c3e2865f0a6e12d467789a88b0f13a42c38fde9fc319947f04ffd8db61cca7f5cfc71fc70dec19883e89fc31f148164fb3a42e186a7b3c5e10a65377e45391f097cb22c43d68b571ab91eb6456879b06f2006400b8015007a34bc5aa87ad1bbe2f944d04f079df6240442483a911953c0e035829f231d38e647c8e389bcb17d47b34d0b9666342c45392671bca3c0a685c8a71a15379644f8b1d15da3ecc33186fd1a162bfc274903b0c6a2aac07983b71e0e187c6f281429e0f17d453989f301ce2b0c88b8853223e2cea685cfb30cc61c8c7838d0b1be6241c7e8c7cb1f97198c0268df3076e16ec048808f21c622448ac8d319a620a12783c0e70c423c1c1d780e7099a13444fa904306ca433c111944e9e0f0ebc07391af0a26410c1b2858f033e3c1a7d9c7231deb3bd458e4ea1833e1bba4d3d20b0c4121364538efb03c241b41348091253d1dd687180911d421d4c3ad819903c515ee2db85388a6b151442687e2896f240433285e489170e94a2c40098bda26cc4688609058206142bd8c891232018449f897f134e12dc00480d3068e122c29a88a4801300240578774896f17b4304857b098212dc40d848b01a602bc05688a50fba4492245c6090af6) (ReplayFast.packedGroup 6 0x3fd434087c1016e167c48989611316152c3fe912b176631d45dc43138f3a3c8c6c2880f0a9507ee0fc879d0ebe1aa43568251209e07ec3c242518f3a460c408825083f707e4198902083d32bec57f8d1315ed00ce45380dd0dce0c4c478843f012a1a7c7548c5503d207ec0198add160a342454040339d520f047db856b1d960f046418bff1a7a468466f80330c5e3fd45468a7d178e15cc7628ebd094244846cc41fb94f22ae46848aae83d3037462a86e706263aa447880950d3e07a455f8ab9156a18c467f872b01e642fc55841e983f6037462a86e7062623c421f869f078207a42b587d718aa3aa451544a987c20f6c0dc845888f311e487141e9876e2b74585837b06623d8c65186410f960134335823301e6051c0f4832a83f70edc06e8c550dce0c4c75488db11e2025434f81fb160a2c0c5858b090d0233fc29e8aef21a644e43e5804d1721128684e8cdf1a7a2f1c7fa8681213e149a0fdc3c101ba1a7c21f8c550ad63aa40fd89db14b62b845888cdf0c5e2f1c394859b222d07ee08a833101ba3154754843f0d3e12844eb8a1b15be0dec32088a51fea1a0465180b30352041425481fb1e19128619883c101ba1a7c21f8c550ad63aa45ff8cdf1a7a46842508a0f0d0215b43988ae50206130426344a18782037434f843f18aa15ac75491a11a7a337c19888a51fea1a04250856d0a4f149c39481570b32257a2b5cea91446277c58f8ae316261904198837b194643c4081810103f627247fa868102ae12a4766431381ba1b9c04a869f0ca6229c189856b1f8637cc63e456b862610fc32988a70ad61a7c06e86e7012a2f6462a8e2d156a3b2e6408a829c5b0374373809528960374373809519961a7c1e0833119063c6454289ff06623ac484e86411d9212f40808ed897b32b7c5578c8314f915ae18980dd0d3e1b9c04a843f0ca6229c62a83c11be615ac56f8adb1a922b822b5c56b15e6339c588456b9fea1a049ca909d0e521cac2b58f9d08820cc41bd864117b23ccc7c78eca8627037432988a718aa38b46f9939e847308e41898ccc9aa313049084a2b866236644f38a2b162e0cc48558ec886271fec6a883129f8f36b447244c7914a3fd42508157129625ec489900f098d3f0e55c8b1319062a1a7dbcab719022a127b1caef16062c148378b009e6b37cc4538a811602315465f4c918b923242329c0dd1f8510fe06e86e7012a1a7c4be83b3081e390c47a85930dd2066424b82ff064a10fc55b8b1f164a21047ab8af3114e37cc5888c83150910fe06e86e7012a25f42f6843f01ba3f0c4be8f3501ba1a7c373809511ea390c2c9840f07661ba40cc8497064a17b47848cbf157e45cc55a865319fe2ac279ac97d0bda037437380951e6a29e419888a50ebe2a2279ac97d01ba1b9c47a8df3114e3aa404a8f351ec63e765588ce715693d8e2f694389e6b1d7c7c24ee58da6037276ac3dd2826064c03840df81be0222683c3311a0d2e668818b99011103be1fe80ee9d1b315463e8e8d273d3ab67b181e49d4f0a9c1f04c139206304a734c7691e69393626685309c57496c5a34b5f89aa2d7c0444e2181d21b7430f4deb85a608aa6efc6f715e936f659586f71641365e22983da85e745ec1798d5d88a600626a9c08b116235cc1c68a8c81174c4c45840898112022a046c3a51d32476c876408b811a022c00c47cf80da40d43e74d31a37e114c24942838f8e198c0288d310505353658686ab164d34de3828b289a5f315475490a30bcd336646a8b46990f0b0c1944c1b913e00ec01b863698070ce456540438cce01340214be581ce2f4e32e82549747469c7354b878422001c4f88353030a3b923eec6a5113e23443ee86808153469c0544a05806e00e40424a018762300a4fac5ed192d27361d489011195268695b93cb01ce4dcc8c448e195f62a346f98aa6918f239c3708e18918b2b847568a9e8f13229c62a462b914a1d7ca5945e7a1262c5200ac0150c5603a4463806f2086179c3c4836126860b4c02788e5116e438a3c4c62b01d2231c03785e7218622fc87140158c5603a446380e1208602543c4801524ee013c11283610752231430c88e111762392470c7fb105214a44708dbd1341231647388eb118a1fec414852911c237ac4d0c26713824ff43ce8866918f368c03888c311d51e2631580e920861334278861b1b461e241b0934305a6013c47288b70a6d1e2626683ad218614dc734879b118a16f44728e190ff649a489188668c57410c04a836306ce05dc30f86212186368c37284cd170e089446280150b5e0db604881712959025620a878911e623d44788095003600744d0836d01c2229c1b18fcf21862314463806f0c4218ac26a81650b5e26c6049845886db1e244d488f111ea23cc2a788a706da2c445898ea916021a8461649a9812a007400d878911ea03744458b9921e650b46a98daa9343025400d8415180202f43ff8fce8a732a2c59180ed8be632fa04ac78911e223cc2a7841501da30a43fd80950a720d8406e820b114e0db458c8b150f3a2f0a1b6cea918aa26841b687ba934332fc54347bb9606378c398436d99b22a245428a8d1b661d7c878836d0e6114e645d8788812b1eec0768c29134202543c48c2911e214e441988c38b22186a29cc53916e10bc60748b70812b1e2447888f5012a153c20a88c71186)) (q (ReplayFast.packedGroup 6 0x1f1ca5942978332003c3e382390772229c75490b90e0a0a5a1dcca9f15c232e455b436d8752107c34888e485e70664179878886d32c842f68b06864f2d4c58b42f397e604fc0cc800f0f8a1f1c17588a705df2b7c54e8a1515950bae44f85f315e640f454f426584722aec0c0800f0f8e2a8c1be823d06de10d4223836915a108e6453800f0f8a1f1c11c813f27ea08e409f800f0f8e52cc11c813f001e1f1c132800f0f8e0664274875f20762a7c6bd8a928473003c0cc87c518aa4e7c47882eb216a1a7c00787c5033231543e3879b05de284c57b8ab115e22a645278adb06620df44e4823885df003c3e28f8511e20bac85a869f03323542175cbef001e1f147c2800f0f8e066462a90a315262ab477f8aae852f2c54132cacb156a2b7c7558a9c83d72bdc5588ac715323aac56d419991e2261c06e418f98e61b6c7908254827f23c42638c7282272fbc7c040c18d423ac2017c091011e2182007c0c1001e23c401788e71a1a472c85a88210ff6229c089861f0cbe188ca0884b5249d044e88c8ee9114e044a060c00f11e200bc4738d0d239642d441688212232229c77480c10227021c09f40c18c3e197c31188c10cc6014483d801f172100ce0608088805f003c610819d105a368c5c6882118de26e4453802f006631543e08196805f003c410882d18de2e344538ea91b4631540178889184206740cc819313721fec478811306c6430c1d488c1064e024c871818e82273ba47548c550226229209fcc551149044e88c8e6517ae0f741f0847308a60a1c15588cb0036044c3a8866b04ca2c5c5458e4b161100be0078c21033a20b46d18b8d104231bc4dc882b0ff6229c7548c55005e04fc3d687eb06c61f040c7801f009e230426c9038827f003c4168da3171a2084610819313721fec0f5402f801e20b46d18b8d114e31544108c6f1d523ba4610819d0332064c4dc882b0ff623c4017813f0bc6063c14b803329310a5e4538c551dd20a5c24b82ea852f229c62a8ee9052e0ed4175c413218a526214bc37907720a5c249929707c20a1c132c84b04ed063e04a87eb0f824f7c2f38d93031d04fe007882d1b462e344538c55104231bc7748c21033a064c4dc87fb0bae04fc0f587ad0fd60d8c00f804f118213fc29b41eb914e31540cb83e1050e3ba44528331157a456c3f241979dd2526209fc0330f825262017c8a718aa31bc0ce8199032626e434f84b5032e31ac28f85d70a46007400f88cb0f5a04fc0178bfd1a5e2f6209fc49305e60f843048bec805f0ee40a08113037a4314315400f91e2238c472819f114e00bc007858f00e22f8c8de82c705a20b3488c889d112a38c409f89870c261b6c30c8a2105d6232ca4b87f706f2148c430827f011e0ee40f3907701e6250a09fc58f07b2021c2f086e8805f23c447188e5033e00bc0378ba504ca1b7c36a86e30b16224c17787931cc6025467d83ad119604fc23f81eb012204d4430826f9b0e0d9209fc8a7012a23c447186d50dc6315409f8c031aee2c5209fc3ad012a238c37186d518aa1b7c7548ba511ca067c34f863118fe18bc07984dd1d8204fc0618ccd1e6a2bba09fc2ef06ca361c111826f10c2022409f836c8f2723c44538c550f26390c1928c5915762a8c77c8ad098b344646bb47518ea219b23c9c19f19f600cc214402f914e23c447188e5033e0f94038903517c646f416382d1059a227444a8e31005e1b6c36585e118aa0bac3c9862a984f3fe4590462ba23218aa3c9c0f10f250bae175824d10c2007c663402f91e244645f788a7292e00bc374865f119618841bc80c3184e3f441aa8a79155e353c55a4c27a2322e4c613402f91e2261c0174bed95924a246564bd994f22adc6aa8ab485d70be41758894969b07844818496906b164c1698e1b10692c165528803154528ae2c989b91da9286e0f086670eb927b61c48b929363107c4c6c8fb11d9257e2cc8fa6910b16cc5104873884e3f1a354c8f5083e3b1c3548e1890e342cc46389b91cad21be0718fc090871bdc67f4691883e3084442869106c519de64881cf0cee1cba3f5c3af23c50bb6248849705da0ca23e0c3ad06c51aa61d48f7488db215c42c801888ab1e74421947310cd10765468d571631104e04889b08373208c70d88210ff620e442c87eb10ae21c443a87e9003206e40d9841308da2cec22a841d15862cec0d984971a2e2aac35483b3168d1aa662c8b3a88ab1d7c1f0845517d62634555446d9042386c3f4885910ae0064411841303721fac20e81b310ea21c43fd8453092e11b435487fb0f82295455d47c186f21fec5f687c107664e423e0c8390ff621bc3d187c090df1fec52a8a928f831d7c68b93ec8d530de45688aad17da2b5c1d98d17152911b63fd88d1036607040dc869f03424a8c43980e90b3910761f08454882706cc0e0887510e221bc3fd89b9254621cc1f287c112be104c35491bf08da232c20e88a70cc6197c14189ec8d531aa420ec59d11a9104e209841d08a9257e5948b3b0ebe257c452833906622b642098ac292bf17cc78f47c187ca1f048ed88d323ce2d1a3e0c3e508aa104c4698b4716762d345f646a991a6342a329c7f30b661fda2b6c1c1003115ae2c786208a4f03940cf861e898f46f447886e3216912865b88faf27cd10fe3af84bd098600ac2f68db3108235c4452945103f2) (ReplayFast.packedGroup 6 0x229c8788b188d531aa48e8462f881230d47e691ef092d020615083b50cd62afc0408aa7047a2cdc3af87a324be1aa45a288b3253610248a486750c5e511c6c7879291670ce465690f10bda42f458c479388120f846cb816e8c5f40241b28ad501ce32b42f68b0a898f054c49842a18f262c94263804d0c5e2cdc3af82a111662afc4538b1921e20ce446888d525361fec72f83e5219649dc478c24d21ad22ce150862f111331ec5744793898e37cc31788cd15d219ac06e8793120d0a862638df30c5e2334574866b120e0a8459280dd0f27507c3e18abf01863f8a150c62f0d3e2cdc3af866b0d562c2c4538b190be6439c15044c7a33a18bc4668aa7047a2ba41c18a6b13d62cdc3d18a7110aa1eb455f83af11121e4c592885b098d22264f58a6b15d218bc553919d166e23343d68abf14e221543d1823d070619ac4658907114e2c6442d8b25283e037242dc75f21e20cec19e837520c630623d6c38306624c323c9ce4501b918be7be8b450a9e2afc317862725162ba45358a2f13d630e48ce833106f6351a2a7c6270cd6153c3c98b3715aa1d7c13893188f27153c6f98cb48ea31a4420b8b8b1b46238a348c8e70dca3862317cae906f60cc459b875f0cd643c459281770c26030c1f283548c2f109c1b146138cc604a4368817701ca0a8a2f4c3fd06a5179e453910f163117364bc897f125224bc5bf806117721be42fd8c948b53469c30d861f242a134442d455981ce414a07dc8a728c6037441c812b0a4649142ac8fd128a61e8407d4559914e518c06e88390256148c4258a8b17ce2b9a23fc12b0f8e037432d88fd119603741db83ad08fd148e3e383b3138a23fc192865f0506024c48640fba8a604a492292eb02561f1c77480dd1096214c42a8a6713ce148c8ad80fb1516198c5228ae726c60cc41bd8bcd2115148e42588390256037428f8a8b0f8e2f9c573808d11fe0c94705451f875a198c07390e725b234e41b240fb89d21bf4708901113f218d407d8d9c825704ac3cd87cb025208b4263c8a718e108b67748267188607a2095c0dd02560edc1d6822d08ff3d44a5786c7257908b6094812b075a42dc1db83b32462229c77a8b6b060d04ae06e812b025208b423a88a7246211fc32f88cb120e4f642634475825230f49188ee908e9131e30d861f09a24854266885b017a2124044831f009a0886110828488ff04a46388c3d04ce07a47d6911f166d08b609480dd025611fc93b84c71196198c32f822c898f11fc09480dd0256131c483422d80a220bc0da8227234e147ca16862313d202240388553045a3a042f4933d27d21a5228fc61706c5131e93b88b906c6023407086cf17ee0222095c47f01ba196c7a894af0d8e232c7cd9215017a04ac9a192772346133c044412b81ba52bc0948901096a48c485b812b01df03bc469449d9f5e346c2d4804d093911fe09480dd08fe52bc25a84c702572d0459d812b1689131e09492311bb911fe1f281292462234c0948c3d24623ba406e8475967604a42ff8675168a1e749758b411e4611545b988670b9215e2239c37f150d0f662208aae8773125c24781b3209504a609480dc83cf0eb45ae416183360b441af8428825304a468a81611f3622e40bb41618252263c68a412982c2263c36881d102522b9c0078ae9096a04ac5724129914e26a409486d103ce198c30d8177166a036c25a800f167a2c5c774879d0e6e1e0457c87fb13c248ba0f3c16111e604a459689a9001e079c9e486490cbe2c5c78e83958dfa1cba094c16113520e54453866302ee036c094800f166e1d844d48abf02c223cc3688b1904ce447c57d89e1237a23ac3fd8d170fc62a9c29e8c530d250e5645c81e78da24b6a094c1611172058447986d103a226a4007861b02ee12d490a816302d221240f38129072a229c6f4812b24e10e56294812b8ffa3612094c17713521b4430d9215109204a4095816111e605a40e8816303ce229c87441619116037426d88e70cc646f423a816085ef0bdc125436d955e2a4c7ca844111650c1e4ea8aec85e72af45578abf014e2aea177c8151bf509965de8a848473056c1f141eb999645fc55741998a8a46e209fc1171529003e0f582f3001e1f1c3e2805304ca229c0d88239027e06641778705077107ae0f5800f0f8a1f1c4538bf3160e2bbc54d90b11601099613288f123a60bce0f5800f0f8a1f1c5838aef15361d7c81e8dc884cb07ac00787c704ca04fc54d8a8115662d8c1ca833106e6229c6f1426584ca1d7c88c82f31149099600787c50f8e2a8c57b8a89114e135c58a41eb85e607ac18382652172060c0cb426584ca0c1c0f5800f0f8a0db488c83311c8644d4558436d85e635dc132c307033236f41324307801e07ac478836c852f1b7c5f141eb8332003c3e2829715b62bcc1838a7f03d62bd46ef86a11a1107ae00787c70f8a0a5c0f54307801e1f1414b87c7060e07ae85c8c4503d50c1e08a800f0f8a066414b8af315ee2b6c52787c71532273c179879b10c62bd46ef86a107b2396455888a7042e2bc43048c39213a130c18385cd0de90c1e1c78995133224944908307009209821eccadb15ea2bdc3af8a99139e2b1c4538af1114a1ca411d8341067e156214bc2f303320a5c1ec88a7188a2c448488b1e87b30a5c1ec8199114e31147548c5f0d42362a1ecc095001e)))) (q (q (ReplayFast.packedGroup 6 0x29ec72f87fb0d3e48e4331861b0c3e439c07580c31516153c7f18ae495930c8c8c44aad8676348a2c5c58b0bc523265568b2a84a7094c58288c90716181a556c8031659291e58b8803162923265648253155a291c9189193114e014c5208263158e03746a086ab11922b2e33485129193037462a860909822322564c253160a0df45454ac79612200c5834a4195f2200c57b48c99dae3e12129caab04a60df4561425395562ab452392310716181c8c9826328222c3c4538aff1192094c5204aad955a2aac1c18aec955b2c14556838315c92ab6582880307062b9a545cb971575291e5238b05071229ee54588031511291e5558389152129160428f4294171ca439585771939279647b8ffc938f2ab40428dd315ad27060f08903140126de0428ad7070e2b140428ad707020e34a0d8aad025a29ea446c6a120dd220e35088428a9f198c522402d8d2200b485940cd8cb627148c980530a2502164538acb0a9e03344418acf0cb623f404287c7138a03c44658ac514f60eb48878aac810b153c4418acf11fa033432d88a7001e2b6454a823d111a1f1404288cb158a2fbc4f28379155a0ebc6af488d95a2229c565875f136d021647e87c511960de411e9193139a4cdc0428aac9107229c568854f019a223456389c1152a08f43d18acb138e291c11d8a0b23262b144418235020604047768c18941708f456589c7148e29ec99b83891c6a0dca4e0c7c50cbe1c8c56589c514262b145f38a7a911b229c56586fd15a21d7c4e38a470f4213a45ef91b0910708f45628bef07060dd22a7cad525362b642a78acd1082033468a88f3159e038456289c116be229c53d8be71595153e56a88410a9e2b3c44188a715964cdc398488396c6270231ec8f30db6196c30d88e71f1a238a2a7d29b15b22b544208ad10f3a03342a788f51dba2b4c3fe8c99158e197c2f290d48a9f1bdc562854f14f6229c6e38aca8a9f2b5494d8ad9108218f44e041cb8dee1a842f6879d087e1822066c0dd159a153c5688ac914f6072c2f6875f138e291c5058b3d019a003c4418ad9158a1aac4688d7f28c2205c44640cd94f62b242f68ad10ebe271c5238a0b15aa1e744209253114a008c6d98dd903f6182c30480cd00be413a59ec5ed18b1220e45383a9159627644fa8ac683972b3c3af89c714161bdc35085ed0a4a008c4a58ff50396071c0ab454f914e2b2c5688ac901ba2b344fa8ac70cd6220c2f6875f28722ab41d78b3d15b2003c31e91150a9d2cf656889c7148e4a6c50887c5159e23f44654883959a17b44418ac713ea2cf2441cad10ebe0ed48c9929b15b223d435494988c7b003c56a884115a218f46d984dd0466229c5b183b71106013433587cb0a6e16bc049832a96c703c456a884116c62b6447988a71be6220a5b1c8cd01e249d25afc0dd16ba198c5af8613155a2b645628fe301863c9c9eb46138cc621341db81290c261b442a6817727c62dc40b0842901d60b34142804d1f5d2d7e33180e1138a49d25aec51f01b91e36450878d06e509461088251201d2d460cd8b70967b229c565410f864a17843e4803d113a20844168c2118de304c0ef85b91936124c17d810e838f1c0c0e340098012047a128c89f11461a2a02fc05f04a1284e8c98fca8d53003c3544a119a263e4a22ac75f08a9279e37e863493c303c47e847bd90b21ef24c4c75f131114d63b3853482e71e748c1416f8f3a3582070d17702510226070808882bf057c044416582ca022206bc0d70111036e06d808881b30364044416b82d6022205ec0bd0111007600e816e8037006c0b949d5803605ba4d4ca81150a26cc548498f953e1aac54d4987982e2b82120c6a10481250e53f893193ea2a12490cb2515e63eb4588490d80422a32470c6ab19050fbe0ef83ee8c6318c463f92269113398453e8389152d1596382844115bd14be453841d8042107459244e797de2d4497e44a197ae3a9c99442a18c9a15920f3c19d1b461b4407082c509cd020657d802119ee2d0a010c02101ba2c94585808115f627d47be4021854214bc5928021166e1d7c68840218cc6079c55f802115d214bc5928889233a128448390a1119608f41db8aa68943198c2978b25109a0a8404081290da21282444c7c301863f8c5a288f309b5213607286d30c3d1e4e41c911e8a5f229c58c81e7157e0cc42f988a50ebe2cda289c8a7076a07841348f7710990a860f38abf0cc6186c34f8b37114e144c1508b448a272c642a68d7b16490a860f38abf004222220f3c66301ce188404082630542039c1d7866314b241040f382270112133c29380708543198c00d801d0a26439c2c78b5e84c7014c45381b08043098c5a28b370ebe020457d87a10cc6229c58c8c43045a20e411785130c36188401080e721462afa010c69f0be62c948d39353004234ac4a4422f9f5e08ba131cb370ebe020457d87a111ea229c76e8e17163108be729907b0fe102061508081164a037429783b5166e1e4c55f875f0bfe19ac280811514d628bc4f58331114a22cc55388e1096e1f2c45388f5165e2c645a28e110bea17dc808890d045e5124493422f809a2afc08a8a2f13d624f448980d503da0d6411781b5248628441318d62921b082c108872512260c7ca0e892691670cc43af837d0f463ce23c9c3b51746039c20d836281032cdc3af80810662) (q (ReplayFast.packedGroup 6 0x16cc2b048759d1e217a3bacd131545136e26d80dc89b31fec417883700d60b4c16482d506ce13641ed8c6509520f849548a19011e02f482b801c89b30214a278cf5060d04f633288a721c504de3e288fd0bc221d409b806f0b2233ea09bc875026e1dd433287c511fa232c4998c79027a3f8425684d8926721d409b86650f8a23f43ba92b70bc2003c45380dd1d421bbc0ee875b00d633ec26c903f1266007c74480931c66104c6b2493398aa1c8470f862a90eb367c47e85e10cca1f144658775207204f43ad85b50eba04dc95b88a701ba3154390808f038206ec8fc88610c5624cc41190c4826f1dd433287c511fa232c2f088750c4204dc81c487591fa1f1445387750cca232c2f084cd09a22c147f08137027a3d448f6875b10ea2d8e049808f0e4121d68fc8e670ac23234430887505861fda582d02b012616dc8fc47758bc223f43e28665009e229c3ba49338bc223f44998d6511392bb606e8b288e731b6c479863d27b61ce439d4ad58db623cc9ed8f531cae164481a4a8b812a0212477c3e101091f064868b25165e0b9c58c470d95c21a94576470b969222ba2f3c5e717ae1a5c34d85b10031179e0b48b9a89c32ba42f3890c845b3174116413181aa001c09844a19ee2037425094af15c61bf42708ad5284e469c53e80fd1d2e32fc38583ad0f96089c27d8361158a0b346f091408e172a5c444823d1c79128606e84b509421a7c30c86d115da2b9446a83e50f820d9c54b820b1d25138606e8adb149229f45ae8262894303744e58a4b1c4629f425080fd0de61bf4385870d15c64d445458adb09d21384649889f114617dc5d0837711de1e62545c30711fa50d2250cb0514fa03f45248adb09a2197c26680710c3e02242508225158a2a2c847914106c243344448233059a03ac13e4b0581d21b4c30f8f510cc6197c5718a7d149a2b6a250cb05219e2d8c0b184a107b92c162c88583160a434ca174b63a19e01c48219277053629f454b88891b6e03f4a054b0589a22b6c88f8ae495ab188c30d80e70cbe29f4563ce9709d22b6a545c379075e423c53e4a7b8d4a3bba1b6ca93157e1ea41b648458f4608f411d885a86db2abc361836c8ea71ac4493418d908a06322c4c07123121d4c2c4861a94db0f941f983db0109299e17d9348886f10dc6554a4183b200624d5cb3514da2cda4bccb0915de1e9c64f48c986fa0e2453c4649927625a211ac8fd0cb6232a07dc9791b7d022e46686490c0e232456a8a7b046a03ec520808b1356397c5338a8b0f5a2c1445389e094cf2334324860711922b5453d80fb1482039c1d783631cd60f9434f88d491932334324860715aa29ec11a880314ce03ec520866b1cbe1f147748bf5158e03746a085ed28722a2c1d788a71196291c47e8a1111912b5646686490c0e229c46686490c0e397c56a88fd1192022c4d58be7148d2b5646686490c0e397c07d8a41022a022c4d587fb114e1ee45238be711911ee63e285e10cca227446591450ee91d2e35580088ab30eac2ac464981162b52180c4f31c9903ee28088cd01f61d1430340fb81f61ee2129c0eb295d03ee04589ab1dd2233427482531a8240ec582847f11922f9c07d8a7b223e08d2129c4e91dd2094c81d8b0484a7352c46485f309d2397c0788c9314f5022e1298a41119a022c303874b16c61924523866300a229ec1808a8b1cbe135c6ff8b05046619ba5b1c8cd0116181c3dc88cd0116181c72f89c5160a094c5208ee92079094e1808a8b119a022c303874b1cbe464c32f88a714f627145238b0504a6161a180c74b119a022c3038e5f07520c045208b5f8cbe42525adc54f0f8e098a180ce5f119a022c303874b114e291c18087fb18fe2d7c2f98a7b1a82153c33180eb16b52d7e466808b0c0e229c52384e906023a5a3a5c8cd0116181c3a583a9158e03746a085ed0d563ba4814474b95162334045860701ba35045638ee90bda1aac46a88a5068e047a180c8cd0116181c18080dd1a821c143dc4301919a397c04586071dd22d7c46483010cb6271458288b30e952d7e466808b0c0e1bf43dc408b8e8a22b43cf90db119a022c4584b5789e613345e0408b811600fc9ae4b3d92060c942f0914e95f31ac47074ad99fe646223a5c74b15152b565ab89aa95a7114c0b483dc95a3037423f8522959f1c6c38c8018959b225471888608f73229c5234301919a08d453d8301158e03746a087b91516033c08f47b9860203741b4823514f6397c45383a9148e27646a28a408e97229c1d48a4713b240f45204301846a397c32d89c5009e2c1453d88ff0ff6229c52384d714821f142f08fe104e616dc44942359156045453189e3144e397c43188cd060203c41db8235158e037491c80091a810c0658288cd0c0e0c0411e83b5075e2a2c572874b21410c064668607046a03746a08ac71cbe0c048c98a4113ea3dca180d245160a233411e8607046a2b1c06e8d410d563ba41298a6313c6289c59a8ae50e96235420088a71b8a1ee452342359cbe198c11a88fd01e2529c4654235914e291c72f88cd0cc6045459a880b13c6289c464923f046a27144f08a4109d235244f38c0d1a82040c1228acd1dc6235211aca47119a3ba453189e3144e2cd472f8253160a0c5c11e9095181a2b943a584ed09d6328c11a8375067a243c081891316ca37141809072959b) (ReplayFast.packedGroup 6 0x1f0c570420d85520b9432d809d07e60ccc4e280cd071e2f441aa80c30f8611cc51a8b211cd2289c6d7844727a2196c4e280cd071e0d540568179041a3c6410989130d5e258446c88091fde0b841b7447387e60ccc1c7835517a23c6404e8a7714062a7c6d78447018a39a49e882b303e2168c5bf86af12a6236440b821c871f0d0c4648fb085530b9404b83f3071e0aa45718b2b0a0e33e41be8aa10f8e153c23945078416085c5ec8aa085530fcc46a8a550afa38441c78863013a0ccc04587d70552278c8548447129d0aa652a808b0fae0fcc46a857d1c222f841c782e5012e027480882a913b62b84495891912ca24fc283820b042e2f6454f45078bfe0fcc1998cf906b20dfc09842a994aa022c1f988d50d3e1fec1c782e506660f04018870706b2030c3118d6f0c3e03ac32f84d51f5e1ef49b4806d00de1be48c289510b721efc15485068e0f29541f988d520221f5c2be8e1117c20274199802904221ddc495891912ca25349d48447195a4f4405c87068f130dfc779438f813a0fcc52a88d50afa0e3c9b69011194e2cbc48689eb17c21aec495891912ca25346d7844706fe4f445e890050e0f3fbc264c07b02b10e3e59583f311aa1aec5f0809d13c62cdc6e7825b0992251c49483f31b5e111c7dc93d12282090c122829285cb03741728b2105ca3f1458342e586661d7c3c488a4812f0ccc21d8c7b25260e3c38382e5012e03743af8b911605025e21d8b6b0e0e022c46283331efe31ec34f87fb27a20a1c1c7845d07e60ccc1a188a70fe620e42368713012e20f430f40978782197c3318097223e044a462c33318f62dac3fd843b27a20a1c1c7808b0d3e0fcc3f987f710ae2884311883d81863bc2172c45d07e60ccc2ff82e51fce26cc06e83f3119a231458f80f113511c1e1c7886318f610ec949817d16d615f4199894f013a0fcc1bd8f1906aa24ac4d2881b0e0e180c6cc470796d60e3c43183330876253c63d857d013a4a4c0be837b1e3224ac4d2881b17a24f443ef895903e208741278061133e1b0663d843b252605f45b5857d0666048c45287230cf61b021c7cc7b08764a4c0be8b6b0afa4f44199894f013a0fcc1c78027015a24ac4938c8912b2259449e89470e0e258c5b6883d19f20e4406a91570c06056403d81ff114920f60f8883d0439258e5858fe7121920f621d83430782093c77e93c48e0f2dac63d857d08764a4c0be8333129e02741f993d1071e009c493893d1256256464480ad01861a7c2ff8d6f01aa0e445e881f11df208740fa880d145e20f458c438f86aa0d641c78391005207c4486892b16da1c1a04ec9631496027404d83f30876119a4b1c96314a633a45378bc717562f441058bd9147e085c5314bd9938a1f1c1d983250cc6197c7a44bc794d629544068a62978329ac6898a6297572f0409189c50cc62eaa5e0c0cd17570dfc51d4b918cf622924b1cd3b0bfe1aac52d896301ba29ba4b1c3f30666258c301938a92c7258c19983f30d5629544528b9101920d643bb8a6297230ccc4528a5500ea01cc02a8b91129625840ac81ff1b952e4619988a500ae0fcc4ab81f5070233e20fac77703e9258e3558a5500ea01cc02a83f306660e5c223835527a24a4c064860302b222944a6896303fd127e24f8f5895db23ec76e4a37863a240c0f08b4d092a26e48fd49fd80de01ac37744798f960134052809308f11ece3e3851f00a21eca4c9c2110f09257e1f893a890231954005853a901f1bec01947a988a24e5c2ab94768df3254438f869284831be412045a18b3e1684340470792b20872252c4a511c5172e3638e3e883b007c2d942ef85a2066c038429990b21fcc14c9224820f229c06e82ef0b3a1aa41838c3d18e2107492a810717ce2354061826b07ca0ebc1b14369984e2a247258b14861b2a4458e80fd0e622bb2177c7230d52140406e830727321c1c20e884105de27cc51b8a7315562cec5948e2717560c34670823b10d6203c408859b0b96264c4ca892f124a1ab40a78ff485df35fc6e18d1314c62c8455189e313fa0da435587a905de21ac4af8680883b229c06e841c8e0f4e64354830701ba2e4451789eb14d62a9c59b8b25168a1e8c504875f0e121c1c3559445047624bca2e8c88972303744538c71184e1c146898b288d530ea45e088a712022ee406e86a918aa18bc9cc8c71010a2e4405dcc270e0a02ec5944b91867231c45c88bc71aee2cea5e3c3390f3632b46238c1b1a26298c59084a70d561a0c4208dd91cd205545bf4b9180422e425e0cbc1114e2f1a5e6c43f1e452f1e5e6879b01ba167462a8bc7121a041c06192ef07ca23547144bcd87522f0445380dd18e231547548bc704d6243433588cb020e030c97784871862050a5e3cea9197e31c2083c59d18aa182c62d8b0f1606041c5834bc1875223d43544bb98cca27325d1c7051c952e6e4868b0b164a238458c4a8d951a2ba44918b188acb1594650464f99be12d4394864f1fad2e5e66f8bff213e2f1c69e91211d912e465468cbf16312e3607390410c4213448674b8b875e03745d180e7189241025b9c61f0c3603945b891ba960b432c42f493383b234c2317c665075239047e684090c5e511c97783e11b2e07849b290a700321b1c2ea419f9df60ed40f084950922486c1668071033e066c3ae90870a5a014a2d9c7f30fee))) (q (q (ReplayFast.packedGroup 6 0xfcc04b800311aa093c0028cb304ad00160018a5507e623542be80b1057e00a404e8333123208344a688a50172112c21d8a0f05ca00140038d6681730fcc46a80b127a24a4c0f8867b000901e604b800314aa0fcc46a857d01620afc0148119013a0ccc5198aeb08764f4494981f102fa24ac48c8c89134a267403c88a50cf63d2c002824f0d8101e615f87770fbe206a001c0970232000c51980cb016200a404e83f314aa235415f857d00f2111c9e881f10172093c10b90a90fbe02c40148a5507e623542be82bf013a322419983430426229408b8f4b0f8502e652a83f311aa15f405882bf00520274493809714660ccc10682a9000a229203cc09702322d0c1f988cd06660d0c1e081750d7605f412b8b3107960de448181e1086a1cfa001c3f311aa000c1c08256800729541f988d50afa02c415f8029013a0ccc48c8927125625344ab8965018a048c127820d114a000c1728005000e07c41e483cf08960562002c0b114aa0afc1f988d50afa0274014892b12ca249c4ab8919129a0ccc10e8ca7275202e40ac807b03561efa001c00300f20014511821d17c2329c6ea40c5816200a452a83f311aa15f415f809d12322534644811101960ccc1a1872312060784062820d116222947578a01086a4f4494981f1017219ec7cf815900f23d2a088c3f301620464199834311620d3c9c640cb8232025c06591c91685032e0fa83f3019623540988dc10d6a0442098ca5501161f5c0fa83f311aa15f405882bf0052027419985ff07020d5412b8919125624fc4b28c3f026107d604b80cb07e623545478ea3166219d470880b1005229541f988d50afa0afc04e8919129a36bc7dc8788819733a415a809719d22a3c1bf8ce9012e2a3c1f9833306aa033c80280cb14660b8c0ff8723016200a404e8daf088e4f440f882b303ea236413f89271f3e255c489867b043a1d8c452427f87e60ccc04e8097016207fc1718ce9151e032c8028355019e2c346d7844727a207c415981f511b21a7c06185690d5e09fc4a5905102b109fe5198029122612648c541f595520c94519890304161fec86e8b3d00a209fc76781a303ea205c59c41f580522464493820d129a244c45285f902b103160588a55057e0fcc46a857d0052046404e8333221a111c1cb929306aa095c85480c50c0607d2171c79b05c631a404b8e0513fe0b940058a8485cb02c452a82bf07e623542be8029013a0aa43a942e38f3602c40148097013a0fcc1998a3300162c9c15a8aa90f922ce457e8219042239a43af88a513f23d042d18961124e4ea435889b4856b025c7a680b083ff240c2ec81ff056a025c5198597012202c40148119013a0fcc52a88d50ff615f415f800b164e1ac452e82e5167e42a4236821711320c9455442b5816200a408c8097013a0fcc52a88d50afa0afc0058e0513fe2a1410986b12152249c10b82a883ff17644818a550ff6224c42b808a83eb19ec7cf40c594aa0ccc45284470fbe4f42058c33307e60d6446a8187004e33e40628603016207d41bf80d483eb0fcc46a8a550afa02741998939127e251c48c82b5129e0f3c225867b02b1031619983f306b223540c38a550afa009c67c8097013a22940fa8399018a28cc59c905b286d07d61998a5501161f5c1f9835919f2025c1a181f526ba2ce20fac3f311aa061c52a857d004e02741999011201e2464495894d127e259409893a90d56132208cc097013a0fcc1998a5511aa373c12d857d03fe17fc22486750d6207d467c8359004e030c48c892b127e2594098839902323a8c3b78731163507d622483f31b9e096c46a8a550afa0274358802912562594171867b12b20ccc4528ef903e911260ff85ff07e6235452a857d04b602741a184a7089200a43de824f072e045c12b87c38e463e7a3dec4a70892295440683f311aa096c6e78808894f025c52a880d167107fe04e8097101627bc58684a71252251c69a87bd07e6235452a83331df21f0c0ff835890171ef452a880d04b60fcc6e788d508923be4404c7c302fa372c17181f119c625823e1c02914aa20341f988d50afa096c6e7809d06662464495820d129a25644b288a5043a0b8c05c81f1275d132669a83f311aa29541998603019222940ac81ab099111261f988d514aa15f412d8dcf013a0ccc67c83590732009c0c389191256253449f8965026207fe30180c9114a1324224844b03fe3462264d3d1252613240ff47bd87e6025c46a8a550afa096c6e7809d066619d44d986b11a9a274c50b89191256249c49f89651df20aa467c8359073204c2154c3f311aa1ac452a857d013a0ccc15487bc8f7f3fbc9e842e387e60ccc1e58dcb05c63fba3dec20d11491dbe34f90451a99084e04e83f314aa23543588dc50afa02741f9833304260aa445242138ede202c1094707960e1aac59044c78ebe2c52239ca3313de2d9a172c09713de28cc04e93d125260a340a884c684273cdc3ef8212855319ec7a081f11b95084e2d183ce841b0afc8fb81f4812f0fcc19982e50552196c7ee82a9012e2404172820d0cb60fcc1a183791196111c1bf93d1121a0a1c7288a55259e1a7c3fd87f70fe64f6c1298884812f083404b8ae914aa2034572420d812e083457282a905ca025c10683f306661d7c4528213152e0df451a42138cb60d0c07888a703d62b7c1aa85f30186) (ReplayFast.packedGroup 6 0x45c25380b127ae143a104c8a7010e0224112820904960eb43d941ed917222f4460889d06420b2c1668361022d016611680a1015211b441c809d114e021c8d389510aae3ebc3f7846b00e22edc4f480e524561bcc02c8ab50a222ac2054c0a1045a229c043811103da469c14186f90d261fc4054844b1d110a0e050822d03da48944538087234e0444042809d1f923ebc2358e5b13d2039445c88bd022e224c25387fb16ea143a0f6c82514321fcc7e482c3113222dc44b4111914e021c4368237146248940b1869b0bce066c23540a18222028457a8b2b1f0e447a088c8a7162a2bc43d0809d163a291ca318b171dd208b40438327047a2a7488282830222329c13b8e7107ca4f5414384a8814302740508b3b15fe4bac5a087a11a4d028602a80351dd208b44538087011602843cd9411049e0a0c26d840b16ba0edc5ba88d111a6021434f86bb0d720f94965861b096a12743c386f9041600a415e8093191212a46a1827d06420aac0f6902111ae50e228fcadb17ce29fa288ca49223e2a2226dc6630817102c53f87a11511102e37e8be7158d02860458ee9045a229c043927b01420a0c9278111096a2344469869f07ca188c30d866300f24f52141c7c7138a2b441d983250a9e0a0c0288c4a8143229c93d808b081602149ec808b1dd2229c04388d3249e0f943a084b50bce188c30d88c10cc60284424440b914e49ec0458ee9022e33d420583a901421d02116c09d114e31c426d812b0459136e04e8c3d114e31c40f480870a22136c3318a4d04d5145645380870a2a01bc2ab918523b24f9c37c8e730b6a16445da862316d202f228ac8a728ee1144229801926aa15749d945118dfa1a7c67f8a491219136e04e88a7010e186c1178faf276502764538087001e04a4368809d117215347d793e70d3620a44484015802a197c21290351b46302200ac65f0029132620c888b023108e6418807083731fdc3fc8e1b037208e423644a78a4627141d9832510b2197c141446b8c46187c32f8fae8897007c83d4141828211b21e7cfa1046e46249ed439989524aa41ed439581e2464c09b41d78b721c820a0c66900a6144c453800f1072075c1cc839506f205041e744498d8e021a1e7c00f11fa1d5c34f81bf114e10ac3c983ce88572ad489e8ade879f2ac457f8c7b15b506fe55d8ae518f62cea0ddcaaf17962a5a0a0c8a90cd2014c28981d7038206fc0dd8141135a021484c93f5223e4f821cac1d711fa19a40a3839511950e660eb88fd0cd20ebc95b8147072b21e40df875a87170ce456b435d8f9214c21a7cad71ef62ce2174cb4b16862ce455488411a050b960ea810b02850b8e8f1807085530ba4643419587920f440bd8fb8806f22c41c5803682b714b43ad403b892e0b3c17640398e2a1c5c00c4037825a32bc551403580723dac01a8a1f0be600dc01d87050c6d031602a86a51bce23543408683058215c40bd90a8806b00d401cca33195e289a01ac0c5007200ec0ad8035145e21040ca879681bb037432d88f309b506563ce8a26806b0374363823506f200d49e58a05140d00d606e823506f23d440618035006e04844ff416591fa03743638f510cb6178463c85d5032a09cc80b415b94461bf401b803b0c69031601c803b0f363064513409f86760d7204dc84b197a128c3f14099854e0a7c0b2815b0aaa01c203bc08f095101ce039800f167101ce41088f911ca003c2078ad710c6318c03988f91dba2c342f6882117aa3ae456040758f924372039cb25001e2c9a02cc085012e4e3a02bcd371639012e4c8854a804b0154012891f0095015602b805500b201cc03a8077013628fc1548a6f072a29cc0628a5b01ba0e6432d8099149e1f2c1a782e28133031452d82a914de03741cc94af096a0b9452b8099013e13a4288439985ca295c52f86fd27290d3e1548a6f013628fc4e2823514960eb41cc40c5818a0b946ab8a56818b0e5453982a914de026c51f8a3b018a297c0788bc0818b0b9452b82a914de28ec06280dd14b6294c04f86f4818b0aa45378663013628fc1ca83cf069e29ac4e288fd149603141ccc39914850f3e1548a6f0cc6026c51f83b711962ff43cd8eb714d50e767ed88d487330e5453983fd06f611aa1cac2a914de003c535834f9d6e1e7453142e585524032171cd691a2629aa15fc6d91fed0ad619282b4821f2cf4087882b17c50ad61d891588567103c6128a2b11c9057e0af8070855322c4154838714950aa6154838114850aa604d8a3f071a28ec0968a4f115a1edc531425781ce296411391ec8137095c04d8fe914d5026e1548a4b0136290c1599193114e28ec1be858714ad026e1548a4b01360ace52787af0565026e04d809f0f8a2ee44538a5f072a295a159c8a70a290aa61c1844127fd09fe266861a84af3c545374221883e4be210ecbe31c71084e47988c6841b4cc49dd8b608027004c39541ff83b21d3423692a683eb2d2445641ab99ba470a0bec3a5186905660ac86b10d5e24aa0acc8d511a2100440b892a82631964605412380e24624604411982c6179a088c78311a6082c1f2926e81971f2c1db884d009a036c1108070818b0edc073904121ce147c05cc6210a4e3d92058c9c5001e147c42680db0856386c0388321266102763a88d1480f321242f340058cb242b2001c00500f2000c1a1839c800b)) (q (ReplayFast.packedGroup 6 0x21c02c94af089200c490a84b50cb63d4406e82531e0e11fc03c813728224c1c045924e80f300c413388a700b2112406e8c7108fe069c2948129216e344c88f809d15f500c6453808700b23d4406194af0892037403c80a3006242dc19880b127ce025c7d78085096e0c1c1bd8f308163016403c88a708924ec4043865b295e03742c8883705aa02c442f87e905f651949f140b180b201e406e88a7010e52bc2c88837059e0b543fd80a3006242dc7a8865b089208bc72984b7019621242f384e68063229c043865b295e38841d680310b2243dc8664031875a229c043865b1c4201e422493b11ea20374129803127ce27340448557044649dc8688875085d028e02c8079114e11249d880870cb652bc7a880dd01463884054803127ce02242ab8071044a21d44a440a98b2201c416a82d306c20ea426c40a380b201e445384492762021ca578f5101ba42dc07b80850b960064152922b012e164403882d50356519482b82fb1bdd025e45384492762021c2e58019054a01e47a880dd00624f9c95690cb0f521fcc2ab89ad05de21d405e4079914e021c32d807901e21f1c11a8165075a289203cc8a7010e196ca578079109a0e540a08fa080f3229c04394af08924ec4815865b009e3f845128faf1c4225442368e8a80b3229c04380590cbe01e4058809701462e2c05480eb01c2044434f861b0c3e1334074808900e2386c14e82250532492a088c8a700b2025c05184a1010e2e2c32f8079016202a407080eb1dea044c58a81111539044e4538059012e028c25080871716197c03c80b1015203840758ef502262a2453b811194e22fec41c81110109044e07e8059012e028c5c580eb111211045f3928706e9038661e830701c231c2075c8a7010e016432f80790162028c05480970f960eb4465890701d63b948d391871c3613ec9a18227085e0b1c1b2887d16fa18645d440eb914e021c02c865f0f96028c1d688cb012e01e405880a9120e2e2c30d861f099a03a404480711c360a74086894926fe02145f7883904660ce41b7837709420e145418a890ebe1e643168cac81531b44a3682f102ed028e02a8097114e021c02c865f016201e405480a3001e1b440bb80eb018644645f7937b0c2615740f588490d2e1c7c1b8836f022618940d193a10861028e0548097114e01640518c3d120e0c1c6388df301c32f9c13540a380aa229c0438059012e02a407083310f9601e45098ef503d604fc5728ae313962b7c53e875f01fa1e245e78085022211b40d188a506e6028c7af413f87fa197c1ce8fe281c31f2c55a8ab9216e2abc5098be714f102a604b88a7010e02a434f86d1037e038492a90b70253344c27040e1914e021c05491a700f21b4408b8085053e3b9434f80971c3608dc0dc906916fa11b4632868f049648841f283931bb600cc06d88d51de902a604b88a7010e016432f80b100f2187c06180a901c203ac1b6808527c222cc09f40eb914e021c264823881c342dc92a8fe3060d02a6453808700b2197c30f809700f2003c08b8085022211b40b491631359025e453808700b2197c058807901c202a404b8117010a46fc075861f0a2a179c42487c50a9d03ae03c88a7010e016432f80b10152038404b8117010a46fc569946508a200642ae869f1dca469c8c3935b216e1fec46882491675025e05480e1114e021c02c865f016201e4253917318e2025c8d3831f08f209ac07e8789010a46fc1569464812f0384453808700b201e4253865f015245cc3e5861b0c3e14549bd80850aba111c2d78097009a4bf2054c8a7010e016432f80b1011a02a2058c6cf181102a607088a7010e016432f83a9212a31c45c5826b00f202a40429255211e0e245518d13154d02a645380870cbe0ea484a80e10812390428a92ef288e469c30c83e105a608949fb816a80f3229c04380590cbe02a403c80b100b201e4075809d0d3e04aa04ec8a7010e197c2d4806f0c36187c90a84cd1f3602f4867829b044a0e6203cc8a7010e016407580a90f8a197c2d480791426464c08b8a45025204ac34f809d0c3504ae04588d082531f1445380870cbe024c2eb84130496359481181290a6213340b5829b225e376a094c5d709e216dc0b5889705a6376a03cc05901521f1445380870cbe16a4035806f00f20c8c47f89c5009e045c04291bf15a6079418a80190bae15ec44d4079914e021c02c80eb0116197c46888d30d3e0f949ea80790c3d03ae02c80a90f8a04a445380870cbe2cec0758ac311662aac50989c51de903ae5c58ef501630ea484a40a9914e021c23a88a70252021c02c8c3d105e48c4095865f0b5201bc77480a9216e4a8407788d111a60cc48df869f0c36187c2f384b501d613340618849017a0ed414d88cb14da11ec16b820b06ae1e1c1be8aa28153229c094808718e248c432f85a900de2e2c1358be7060e0ea48ed88d106c60d8434f82250c36133404440a1812e021204ecd1b0df101664538087045a0284054885709fa016403788250bc6027437c935b0fee4e140428d871a860b1c16180b100a6045c0d8836709a6287404440b18f8e227445d827c813b08b405080a908da20e404e88a70fde02c40b483e307c207041f286970d3e235481240b1814202a43f78faf0abe08b442b805900de178c4128859013a229c043808503da186c310869f0412) (ReplayFast.packedGroup 6 0x27343e2879b11fa268445381eb150601141c4825c846b196c710809f11fa00c445391db08360afc2c4825b03b2120c516872083d700c41758d45192e2a120acc09f019a196c0eb81a7139a1f1401888a702b1075e3e383ad0469069e04f88fd019a268401888a7034e2a7454f8d5714ed069e04f813711fa03344d088a7034e2c540f58a88834f08f404f8137282223f406689a1111200c40eb90b115b62bcc4e781a683af027c09b88fd019a2684444865b1c42229c56f8a7127f620e41e784370109069e220823b080d0336018809f001e196c45381a70d3e075c07880cd072a06fc215941104d62adc4e183d9155e2a4c361823b047a101a135c75f006222cc0548a9e83af069c8c4869f013e196c0dd81d708ba2714191826b009e17cc09e8f0104c7098c53f8a89216229da131c3311aee2a8c0f5c4d715ed04f63e285e11fc236d42db813c83af196c04f81a70d3e06ec0eb875f22e22b948878a8883af069c34f809f0062229c0eb826b01522aba0ebc00f03ae2adc6ab8a7883af0cc40eb90f119b5075e2208c7b04c506ee00788a7162a2c7455a91b5114e27144598a9c834f027c018865b114e186c30f84b50186075c0d38b1515be2ad44e28cef1539069e4538031013e196c30d84b50c3e030c0eb81a701e203340dd8ae4834f229c018809f0cb6186c25a861f0186075c42481a7155e07ac53e80fd0765069e32d861f1092229c018809f0c3612d406181d704d617cc4e2838f138629e454980fd071208f41b9837506760cf4227844d034e18ca1c7c38f06620ecc07e8a7719e22a221d9c33106aa0dc477983e5086a0f74042426b813e196c01888a715c22adc06689c5071e336c9b58a9e83af003c13581d700ae1c147f18ab684d72c747f18ab483af110422e800f03ae098c3208ab7138645c455d85f328c218dc02a84e912b22ac4135839503d60dd2135c78b22aa1e12131c4331585075e07e800f01de3f8c55b917114f243c40788395210903be59d8b291af62b0a054c5f32871027e32d8031114e027c0eb8c71060e02a485b83b306620dec34f861f01860fa407740a9813e075c453803101760c1c63880a91c46371c13540a9893602a404f81d7114e0c1c638869f23121864131826b1246021424e84fb24a9098e36c865b04ae0ebc1318b8d177d1276018911311a21ffc045841314424d6a24dc0a9013e075c4538031060e31c432d93db0c421a7c8c483b301ce09ac491808509f6104492a88d1011611fe14f8455a19612a21d9d0b7066231ec077cb3b1af22ca2054c09f03ae229c183844118e2196c3fd8e2504b60b4c16a80a90d3e11fc85b83b30662019c077802b093e243459d8455050511fe93788d124a902a632d81d71c4a096c16a82d30ff6229c638809f0c3612d41d9926f01510ece1838441216e019c077890d1b0a2cea12dd189118601c20ebc65b04aa23cc56a86db11c6239c5a8873882b711049794131963a2bfc26b8a90813f027c1d9863d04b6027c31e83a9216e0de44538c71076a161c135409f8c7a04c477482670cb62404465879b013e12dc98392691a021dd204fc63d0cb624044658031114e02ec3e8824f013d056654c8a9d1a922a7a098c159049e196c48088cb0c7a00c445387d10262056c6f781d708f7042459441d78a7a229c31e824f0fa231c4480865b0be6075c8ca875f195a0214459862f216d075e31e88a718e217cc11e80310176093c3e8879b1202196c66987910f2e1a0459d847b0d3e3b6c30d85211435056e11e824f0fa231c43cd89011072059c0eb8cd30f221e5c59d847b1db607840ad826888f703f41c4878c88f31c148db8c93150909e611e87911bb21e5c44f88a10c62275c5788a8307120dbc828878d089a03d41c941598c7a056412dcaa70eea2aaa0acc0310c7a229c04f80bb817631c204fc63d114e31c4018809f10822c946ab890c813f196c48085e50c7a232c0f488a718e213a43cd8e030a22310c3cb825700420784289889f22e209e431b825b092e04041b583e5012e406201ac035013d015602a815888e70154239447580aa42a2235c0551d7d112e01a8b96889300d402a874a886300d402a8a0a885f0154422418d806a01540c6440b806a01542e6419980aa00d40cc4009806a0154004440780aa216a02fc05500bd07ee01a805503f50e7602a85ce873301545c34393806a015424d4315806a015482742f780aa00d473642f180aa4082166c055006a1392165c05521150b2601a88d6858700d439342ab806a3b4a14cc05512210a0e02a911684a700d4292401180aa0042125c03500aa33ca124c055080d08e601a905c845f015401a945e845b00d402a85a2842b0154508420980aa46aa0f6c0351e81079601a8fa4837300d477141b1806a015410a41ab806a01546c841a780aa3bb20bbc0351f05059601a8f4a828301547aa413f80aa3e7a006c035001904a601a8914822700d44874111806a244a07bc03516fd03ae01a805516c9038602a8035125d037601a80551235032e02a8918817b0154495406180aa0182058c055124d028e02a8924813b01546444097806a242a043c03500aa31d203cc0551741016603789a28063229c043805908923d44a57865b006248547cd80790ff6224416a82d305920f6ca5784b508fe0bdc6ed816b099a50449274079914e))))) (q (q (q (ReplayFast.packedGroup 6 0x11677491cf1bf900ee007890d11ea229c01880211d523ba4763869f098e00ec1d48bd51eea2dc201dd1710ebe339c2258b2a804300c4453804518aa008402b81831dd2229402b800f008a008401d84b70d52060c133833103022a4c55f879d1a0500ee010805703063ba40078901114e00c40228c55013e1a7c6d0842111ca1fec16982cf212e08846e8833112f200ec1b48265065a033c307403b92020ed40f093590075027e0108057030624044538031008a31540e88c05032d015e4538031008a315402b80a1049e033405d805302b2027c084813101e21aac0df8b1082632bc457988e114fd04267808ab481e3229c01880a10176093c0298159008a033462a80f104c62a0a078c8a70062315464040bb814208f412780570062008448088a7008a315433280bb022a0ed477d81e1232624343cd90b710820cc46cc80f10a5a286c3ad89fd16c60bb4194908d1d42125490d858507a6334c3fb8b3481e3008405d919303c20ed433280a1049e015c4808045114e09a4843932f1be2067c24a82a907c502ee06680a1049e008401888a7009e03c405d826c81e3199448087c50bc227647f0813d04e616d4244875a819b028412780570042229c0228b0115660424198837d1916464c9cc40a180ae008402280cd161e2acc54d897d0141033602b8021114e00c402280cd16522a7c25b8ab7164208c46898b9a819b015c01080450062229c06684b715262a74555898f190629dc8c987751735033602b88a7019a2ad44fa8ab0819b015c01088a7019a2a741188c70819b27d457f8a990d56320c53f80f103d1015e0228021019a04dc02981590262229c0188c5500ae18c2098c045004203340988031114e2c445788b1d0d56069a02bc0450042033409b805302b204c401888a718aa015c23c815a837f351454241a7914e00c40228c55034d056e01083a9114e00c458886ab15e223541f2852b162905665658020826f04c40228021019a00c44538137138a31c40f480bb19cd04de0228021019a00c44538c55117a19a4028813718e202ec318413787522404192866f050a080c921824d0ce60be47054131808a00840668031114e3154084897d160e3dec0424109808a0084453803118aa014c5658130819b0ea425b89d9020d00864538031008a315401080cd13a62b740848b0f00222acc09b9398821301140668add114e00844798159156632e43208a9b1be6378a066c0210062229c0ad8ae11622042447980cd156e0cc465c8a9f1be6353c54240cd8062042447988a7019904260188ae113b60084453804518aa2ca40088ab7026e04220adc8a70062011462a815b037e05645578331114a075e3af8ae4837f229c0ad8adf004200c40228987037e2abc6418a7d072a0c1a0dfc021026e0c1a0adc0210cca011401888a702b606fc09b810703ae14bc3558d132226234446a87fb24620f941b492772196013447841d783ae2cea09bc66511fa1f1409b83ad1195075e3af89f300ae2c7462a8b45238a041c9298db31ae243c418687cb009a137427584ed067a14dc0f281fb0d0212d44c58312837f056c01888a7037e03bc58e41bf82b6008445386ab11a223543fd83fd216e23f41ca87b8836303dc04e415b914e00c40228c55001e056c58c8d551219056e0ac88f3001e00844538031008a31540ad80170426446431583e5114a37cc3af831a82b7210462a8ee9114a008c1988181156a270c34c82f31b661e746c2870503f610fa0acc8f3114e00c4066c04518aa025443880851dd232b2010c021114e0114066815b047a05645788adb14fe1104935415b914e00c40df4159914e01140188c550042033409887af02b22c4456f844102b62c640078b1d0d56069e5ca8b1482b33514498413195022c046a28aee819b00844538031008a03343dd803112860114453803118aa355c6a28af2819b093c4538031008a2bc458a8b111602315426080cd001e195c58e40cd8ebe2c4458089d718aa2c6442088a5004648440fd8db28043229c018804518aa0334078802102622c045788c71162a23cc73c875f162e229400b8c02826303340788021108200c4022815916062bbc3d384e91b4e04c20acc0cd01e2229c018804518aa05640f48af70ebe50e46568a8b1561056606684e901e2008442080311b72446c59040cd8cd2011401888a702b20ebc0d388fd119600c445380cd0882159456f8adb19ce2b72066c8a70062003c06681b115be2b8456d89f515b906c64538031037e08f43cd81d716022bc458a875f288a30642718023178a35fc0d841d7914e00c40df838303ae2c848588af283d7038404e41d7988e2e4c21788a1062d069e0108c5d1082069c220815a834f2b7c54b8d8115b5056e42081a702b62a720d3c977034d05660228031114e05641b6833103d6075c77b8a9683d711046508adf1a922b6a0ebccb9037f2a740d3ca9f153227d454d4159914e00c40228c55001e03340d3875f02b250e4558415982b22ad455b89f51565069e38381be82b30cc462a8d76826343c44fa8dfc819b2c745948aff13ea2c3a04fc1311555011604f80cd03ae23f44d080310cb6069c4e683a90f361f140ac823d046a4bbc1b0820b288e011453f838904b20bfc2478497086a06cc75290a711dd011604f80cd03ae069c1d4823506c2082c0ac823d0cb6) (q (ReplayFast.packedGroup 6 0x2e4711403b914e003c58e803100122b7c0108f251d5231ec55a83af162231545fd88d50d0602141f2814b07ba2f5c1f0836306c2116406181bd03663a346f494468013003c453803b18e200fc08a88a7001e00ec58e802100623c945888863232600245ad804b156900264eb80091601012e01f8115114e00ec7d189c5153a22cc58a403f807600fc453800f18e100fe453803b007e2ad41d4800f163a00840188f250096025c32f8c551602131c81440978096229c01d803f156a0ea40078b1d004200c47928ea915e219b458a88d111aa1e843fd8a4707ca129c1b08a9d288e347c13c404b91fe229c01d803f156a0ea40078b1d004200c47928ea9138a42544658a9d0f3608f413c83271072234446a87fb07ca097c3f9403f8076229c541800f00422c4c0188f2516220d0c01f8f091602197c0dd8c70807f229c018803b16220084589800f163a2a0c79289d71d522bc41bf833120a229ec46a81b9089a09141b7403b801e00ec01f8343006203ba01dc04b007e117401888a700423aa401d8097013e197c3318a7f150e26ec04a409f8062012c2f9803f0662229c0108ea91156027c0508bc902022294734876b11a223543408111080a100c2b880b0814300fc0108331009617cc6cc809f0076003c050837d019a2cb455084a7187903362f983311f76021405dc8a50be600c445380211d52235434183e502960f7421a80ba814300fc453803100423aa4198804b0be6027c1a180a11f7602144528e111bce235453d93a10d061a042b883e5013a052c1ee84350199028601f8331009617cc6bb80211655027e01d803f0096003c010869f0d4a186c25a8b2b187a27142838e931541025e0258031114e008475480ec812b1a942f986ff1c2229ec7958f6e807700fc0258031001e229c010859d00763aa42f9939f18fa015e19890f1186e027a01dc0210062003c2ce803f00960cc401d919321e21d7c5448c83160d00ee018803f114e2e6c689803f0062229c5cd8021009617cc19888a51cd21dac01d404b807e00c400788a700423aa458f8b29009616745818c83150a3c2c2809193164a344c225404b80622c84018804b15e6008458f88a7124200fc3af87a12146310c41c852305d5012e01f800f00622ca432f8b211a262c944e288b3153d00fe453803100423aa401f8ab70752012c02b8b5f15e62d6c2748e971509015e018803f0042229c7548c55012e0084018803f1606229c0258ea92326392c542404b801e00c423d403f80ae00840078095075217cc01888a71d52012c5998c7f05ce2bfc548803f0cd6041c87392d101ce15ac5df404b8062003c0108095114e3aa42f988ab0e6232fc7008bc9121a0284025904301ce198c4d38e228097167469f88d111aa1a0c3408815102605ec251859f00c2012a050c8a700620084754896c812b0ea445388ab10c602548c990950cbe02843988bc901fa11246f140a18042003c04a919316660b9c54840958062229c0108ea9012a2bd45248c7d16b62a1a04ac8630be600c400788a700423aa463f82e715fe273c53f8b5b08922bba02bc5f30062229c0108ea915720054050919305ce29e200ad0b7001f229c01880211d52003c00a88a111460cc419c8085012a2ad455c8f95156e31fc1738ab114f219ac02b88f5076a45cc465879b27d9015e00a8339010a025419888a7156a008455c8031156e003c75482e714f2228c63f8ab10cd60db43e5805715661a843274057802a0ce404280950662229c01880211d522ae455a88a3001e2afc63f8ab106da1f2c55b82e714f201341db866b0b762aec0478db304660caa00ac8a70062005462a80571149027e3af8f78812f31fc5794057914e131c0078021006214bc3b587690ebe00ee59585ab160e278c590888d1e0a427c66f81010555005601d88a70042015c04a809f002a3ca45894015812e003c04a8085114e027c546802100623aa400a884101e21e9c64c80fb1e2e1fec54188eb070a04261f28e4681f71a7c2888c91150503c628f8af0813f198c1d78e232086237c1404015801e00844538014812f00c44538adf15c2352c1738adb14fa197c13883af0501015e007803b114e00c40108ea900ae22942638067914e00c40108ea900ae2294033844103ad019e453803100423aa402b88a50bfe027c4ef8ab915c61db4066806706f632e408089391e66025c660835707f6035204fc8a5115645c404f8bc90c82272a04fc8a50042229c0188ea9013e03363b5876901ee040405dd3bd0c6d028663f8ab0813f027c1bd81d6813f019c2ff83710202075c49c8f33008a03541ab8b93012d015e05080570be617dc2fa8b1f13b62b846508b2514a210cc1bd82831082090c3168f33008a170c07b809d199e15bc2d3405793ae2c4c5888adf163239a42fd844114a210cc1bd82431e6603dc0948945008a02742e386a30e5a39fc0e48104808b0fec302403b801e229c018802111ea011401d8e8518aa473c04f82670f82015c4eb8b1316222c546338b171cd217ec6ec8f230ffa4efc07b8c9901f5015e3e0826718aa3a1444f80570be62c8c39b879d0ffa39d451c8fe50af1028655a85f3156d027e47a91cf001e4c8202bc32f166a26ac33183b51b522bdc46587cb1545011647a8435088e0acc042403b914e00c40108ea9114a011401d8e4b098d) (ReplayFast.packedGroup 6 0x17c4069893f01960af4160878680933ad4009804908c20982159c1a70a910aae108811085530cdc088428188120d9c1b183a50455003e20f800e84ff107c71c42038dca080a023c0470226247213cc06d0cba039430e8b7309a9037e13f80de833308dc8c440ef84fe03ba0afc9031c3a066204cc7f1054a0a7c04c80190aa22e9c0af427388a23572138c325074a123a132c817014506ee0dd826484b71b64037825b1f56186a136cbf701dd09ae1af861e80cb078432e82bf00c906ee0048b2703762a7c3be8b2083772c841358009164e06ec3db8af300122c9c1c3838d15c204b454241d1825a19840e88e6a84d700245938381156d09a63c1834b11a509261928b4c8107020c19d836e830b0614124426580123efa06fc61b0c3e134406f8070837f39f429a8547037d098e7c88b0c84bf091421e836e84bb04345cc4259876238da126ce871b41092e1929358846b0cdc0ab4221888a1192103cfa91fc5069e088898a82e302ac1b841458d6a30dc0a240ad815a05e40ab41458e56073c224414386662ddc45285ed0cfe074c58441338d5a182c0bc86828193032406881b082330dac60c40819dba020408c88db16e2209c074881d0c46135400f808d1bd50466040841f02862bb48e78bf3188223ac789869f115a04cc5a14081a39e050c5768bf30102103c08c814516622d0c57e8b2710821bdc67f869f238e49020a2c143115904663688119054502065f991cf1dba2bb40a18081028a22b40288b3116862bf459386f70b92210467f869f193221ac3fd82ff11d6108424087cd137e4aaa0a2d1cf02862bb45f986d1028a23ac3fd88ad16622d0c7ea8afc828b3b7446f806317c62fcc95c408197e602045f98127028a473c5aa8b38828b050c8e7887b239e1cdc91a4143a39e2fcc346413395fa210c59341279dba2bb48e7864b01da04cc0b88da30dc61b4446f8143024e343a0a1c29f26b63c0c2d9855b160904ce76e864b01da2bb48e781452482103c6d186e30da207a414f813301b61bec1ed847d08ee050a099c64b099a13cc1258d6d252a04cc7068532828b192c0a291cf04422b5c4db88ae82e33b740768aed239e49041108127022e271a093c3b11dba473c09388eb0c36187c2428be3099e160c06d87f71b0e081c3e6827c824f0ec411a8aed1dba473c3728da30dc607a446f831f02e2186406d824b034e006438e92ad272e4c3c8b781270c85069e08586290382069c321424b89ee36ea0b8c31f076235b41728171101e12bc3fb8d870f9a350c13e4145878208d4576824b076201340f28b71028a0a8c8008be2828b1b8c0f49295049a35b40a284cd0df5093606d84f30c29092e576811683cb03940f242358da221349f182a30aae2f8a118c2c51b4508868e78b4a84271b9461042038dc6368c36891bd20ea08a20f4c6e31b461b4414e841c83cb0ec474f41d7849a350c4cd41d1809a0eac4378558836f06bc0db8146837f20ec73e82771eb621a42058dbe8377002478841b9a54e17642ef89330031069e25884f70a3106760ce8616833f42cc7278e1883332f8c4c6419797c6491a0c0c28d051206620adc6f30d2a3aa2048c091011e13e400f824c82b30704898413f8d761caa09ec0bd134a207a09bc7fd15c904ce830871c82633084475412981ce368c46f80f0820f172433b40fb8db60252078c3ab240903be044861e81db236c72e8b70819b23ac16b8da281771b8c41584d128dd02e607392d8814300245a3409f81ca068204bc1c90495025647d8c0480cf1d9c420878f0b3e39f202bc22302f9012e8678bd6807f062409f403b967e0e0455e4031968e329c59c40218d121a140f686a70161005675794331551003e47c8c0f17d50026453803100423aa4007803b009600245998b290be6424457f866b002a16745878d250266333432780f3038a030c45f8142802b003c004803b006200fc0774009807600240108031002a277c58f8ae30be6015c01f80111571015e453803100423aa40078009002a2b8c01d8b1f0be6277c025859d0dce31f446880112476235434186810cd61fec55c83e5029614f41d787eb07ba2f5c1f0836306c21164162820501b24cbc03884cb0a3612ca00ac04b0076008400780090062229c754801515c21c340338add00ae047c55780c3075e33ac1b140678062002400a8ae11396012c08a803b0042229c7548663007e2abc198809500ce2b6c4f08ae511662a5a00ac04b007600244538441012e00fc04f86a518f600544e18d4b1562278455d8a930d8610ba04fc03f0096198c0188ab718f63f6c7f1403f8096198c0078021006200fa04bc03b0096008400780310b3a2fec46888d518f60f941ff8401012e2adc58183af19da0d8a04bc021001e0024018859d11aa0f9404288a718aa012c08a8ea90d061a040a5857107ba2f5c22c81a3012e055c4a5894d127a032c069802b1821025e0108031001e16744538c5500760cf408080ba8097012c0108009114e003c77a803b00623aa45428a7d150e26ec2f986a50d061a0476d8a890a7a1d7ca308d8d1bce43c45fd88d50a721fec40b833d08021fc404e846d128e068c0ab404b8076008400480311aae2c7c5f38ae08077008400780090062229c7548f25185a229c0078b1d0062002456f80211e4a31ec55a811500763e8c01fd04301ce))) (q (q (ReplayFast.packedGroup 6 0x1f60f680b080f70e5468483ac80431bdc042838d07521a7c3538c29019602c4117894d0d4e1d840108679201e0cac452402180f61f9c14581ed004208d44524007801210ac12e8087010a0eb41ca838d100e20143b083a90ff602ec2a287e700fa1a7c35388eb1852032c05e83e5045e24fc4b28291000e0cd40f8835306b20e4406a407d871a1bdc2a2807d010a0ea43408685062e17ec0e682f2862f0e342a286f70e5a16fc19486810d0a1f9c2f9814b050e098425391bd07c102ee05d825c83d707340e481ea817710ac0438085075a0e3440388050ff602ec1ca83ad0dee0ea421840bb872a0ea434f86a711d630a405183e501d611140e4846507d208ba043c39508760f041d686f708560e3440387610ff6021c3f0852b01761a0c19388a481771a7c33e88eb07ca0f32043c39508760eb437b83a9071a20144038527078210ac29187610ff61f9c294828d051e1a7c3538317004223ac051849902a60f141e180eb010e0cfc2cb9035065213e405d45278dee213c42887db0fb2149c35380a301d6054c34488a307a114ae451867f07a114a63f38681051e17e418b4527909e21443ec868502a605440f544df88ce0a3418844ab992a05443fa433f900a201c05880a30ec20f241e587e1051a0a3c0a9822d03da03ac25c84df0955021e1ca80850876201c4028761075208bc199808717221f52043c43b06660f243ea8087051e17e41164327810a0cfc19345258a4a151c3404525914a3fd419f822c826f2ba409b8ae68a470e341c287fd00d107be2778983130a044c0f780dc8a430734009451f8d5617b46624383870e0e0c1d7451b9b320e321ccc65d031d017616d839880b7017402d4001866a00020d6c8a303590e0635d838081331d9404c451584ae0742289c6750dd9143e33a86ee8a0f19d4374401b8cea006a27ec67513a9007633a801c89f719d42b044f98cea159a0ddc69b037513de34b81ba82d705ac0dd44f38d9e06ea278c6d3037513b636b81ba89cf1a3c0dd415d82ba06ea0b1c163037505a60b481ba89cb1b440dd44e18aa606ea26dc6d50375136638d81ba89af1c4c0dd44d38e2206ea265c70f0375132636681ba898f1b2c0dd44c18d9206ea25bc6c7037512ce2ae81ba89631c640dd443f8abe06ea205c55703750fbe431804087330ac4205405f8f3a10fa02dc05b00bd00060008398862b1a945fd41338bda04ca0cbc06d07dd063e47b818e8247196409140c980de065a013c027019101de6cb807685e31bdc3ee402b80560c52014c02905e112be03785fc83cb19840f243018c8e0c02087c8fb021d12a61d2863a894f1b8c80044a1984220d224fd423065112769ae80688937508412e44899d5e0eba242c6930375120e34e81ba8903099c1c2838d176601a216ec06910820ea412e834f05ba17bc0bb8969130613bc2cd85428167446423d8085075a08bc1ca83e70c82328c1ec83c9008a118c05982b103ee06921bdc0e906f511f61f383c88013002492842638012098a01dc009007511ee0048b84802b002400a447980121baa23ac009249100c6004803088e700249ce42e980120ba21c5c009071511860048472869f00241a7445f80123db2227c0091c5511360048cd888970024346443d80123a4221bc0091c0d10be0048cc288570024303441d8012505a20dc00924f1101e00492c087d3002465943e380124b321ecc00925ed0f3e00492e6877f002498d43bd80124d021ddc00907750ee60049240876f002491643b5801227721d9c009077d0ebe0048aa8875b002459843a9801227ba1cac00915d50e3e0048908871b002459f438980120ef21c2c00916850ca60048afc84eb0024338426180122c6a12ec009161908be0048ac0837b00245474145801222a2086c0090f9901a60048b38809300243e9404180122d2a005c00908ba24145988b470082002c0048b310dee06ec3798041168e2c3435a89ef18f62fec46a8ac1010a0ffc12e810d16f62ce4a24822f05b20ca400c8e2f02d233240de400b80122c3435a8bfb010a0e044f787d710c605140dd8c7b11a22354684872b0e522b043fd83ff151e071422f85bd0aee0434051847504c224744ca877f096a1de47038049001651ec32a88111552227406c82751ab501060048b31168e2c3435a8863163649241c0917900121ad44f783ff008201a42b987290a06166c0b841ad8d021a1c0d6913687030734395437d902e379a179c2f302ad0dee30f86230c8e41ea1b9c53d0d0902e605c920886db32bc55d43698f92013433390e286bf00248ea8df915d50d2e0048cad15ad0cbe0048b1b158235ec59c432d862204444b5432b866e06c204cc0990fe506f60e081bd0d3a45840194329959e4132193c00913de2b5c59f815502a206c205cd2030b1e02e452c9129219e4662190c009197e2c6a18dc3b911d90c5e1168020812f073404b402180421a8c34241818fca06043f14205840a200209ac1351d5906fe6ec81be85870cc41614313925a0412186c5b90b5a1d52183c59311850c162bc878685e7251c04e42ed9c2a01c2110c1c9044102160428ad68363151c2a081b081bf368c06f42eb96ae036c37d8bf1006606bc2ca42e786420b5a167c83f06090b067ad809c830f15d4395809d030e0fec1aa4171814643ea057c0af02e109863048611113e) (ReplayFast.packedGroup 6 0x1e0a04fc47b032e1274031801504b208bc1bc832503420ca405083ad066211d41348261097212fc1d487fb022a11744698e0113ce100c202809f02060404058809d1c3611ac088803b19fa080407042698ff614142818c850e5e071404f8e1b08be09a21bfce1b08be0b4e3d0826884b30c9461088f904b1068602687c9137e0b4c142419796f20dfa031c39f00c6150c1948385093a1fec00a847b0aae065c1d688411eb9065e0f08651032e06822abc54307c5065e414819688c3040c0808460873f150c1308385108212742a18063223e0ca20dfc5c1108e219a0d3c30717c5018e00a854308f6018c33381a103060f8a0d0c1e1034220ba031c5010a860e1411783a9093a1fec1d683e30aae018c01d826708be50e40d385ed1e4644ac240839f056206fa0d3c7fb017e097433084e50c36052625a8e74817f0ea42f885ef00ce36143c181d30422069c51e406388f6005424e854307c608bc1bc8b7100c6079424d80d709da02fa06bc3311d8502fe0f281db009a035c2ad86550aa6052405f863f09ed156e13085598bd60d3a2abc54307de0e120d0c8fb0aa220cc2c6853881af058c75381a101ae10fc0dd41979b4223ec29c81970b1a01c22aac0030109154e32a8a688aa30c7c16a935884b3108c12c43f38966121204fc26111a60f941a683f319760214468825d02c61a7c04f454f82c613da2a6c4b309a612122a4c40b0909057e4818be30846103c61082970bbe4a5c8fd856d02bd127e66b849e873b03dc1ce41b78216075499781b709b2070a2a1cb551a59052632a81491be206ec21690df0a650be615a87c9064a0be4052453991f636843ae45378c2212d46ba448982c606ea1cbc343072e122229ac38f11cd0dfe1bf822e8a63131c242452f82d613da296c3db010914962f683a90a4a3fd4042814b07c1143e037806b0a1d132626084c900e114ae0b484d709ed14a62ec84d30eb100d601a8d988a47131c614442b8a4610ac04580a12172001a23ed1db0bbe454a222c9ed03790dfe1bf81bc8857148c215822f010a111400180a0888b001c3fd88f7088a131c4714445871611f42224527872a28541d7442b800e10ac622852289f3052c27b44df814212661f8808488fb001c3fd842b17b6148a233d0f104c11116131838c87fb0ebc20d823d07f9110e787826087fb0e541c1836e87e3000c11743eb86520eb41d482611b4a3cac11643e987ca0ff447580a087ab13b41a84359882a0d8c1b093650409001e003806885170cc4117414d8a7a121206ec8a30dee1a0a003c7fb0856148c0a68085000e23e46fa400781ba0cc43fd838d100a201c2158007029a037445180850ffa08bc614869f05162e7c647428b810a08bc20a838d0ec2051c10283590326052c34f83ad051601c426d86f71fe90a2e1ca822705150d660c984fd044a0d4626d807085170ebc0c9820b0d3e17fc1d683a9045601bc283816b093200d44cb80b1039a3d1c009420587c22f5c1024147811e081403b40dd8856001c1c685230ff63e4406e83590835037600383d50bd60984004814d010a0e34291842b100e20143fd80dd06a2334c1bb836f181a1e6c3d087a301e60de426e8329075e0a2c1af847b0caa01340a38c2910de411c3214351875a1c042f785f1001202141c683a9047a090c1d78165022202744b086b7203e2eb42cf8599197a1e6c1458395039a1cb2145c8f9064a3cfc56640dd8bd609842f785f10ff61d847c8880707520374145824302220d42145c1a319a60ddc1b787a10f4603cc07c837906520ebc0de8655009a0d647ec40dd9f220ea410485eb0bde20146068b530f4213bc4c1898512aa05dc06e854905162eb21eacedf071908fe47c944084031d841458211047e08021e6c3a901d61184051821117010f1626c84b100310d6647c832791ca238c26d8be2851b111c23e8394829b1fec1c687fd100a201c2158523000e0c9c3b083ad0752002422388a5029a0d0c65b839514e20a341ac817702ca25a404e83eb039a137c1e44359851e0d62146c77b1bb208e20a6c76100463da422388a5100e20141d4822f224e0ebc1e28165004e02741f88b811b5e29841e4877b029a06f41468cd3183a08cc1c98329056a08d21e2c761051e0f0e108835984860802193c3c10715001e291842b04ba2fcc215825d071a148c40388050ff6001c27288eb07ca008404283590c46187c193831686b30e5404283e5067e0cac30d835909ee16c431c86f308760eb41308e71046221841948661037a073c72384670e5e0e6c17f85bd075e1f2444b4359810a0f949e9433f890a4dbc0dd432b9b56346c9f484f6864f36ac2c18faf1d2a13dca368e9b0322360a18bc4e505e74f4c0dd402189ca23ac1f2838d185246f401081bd017609840f582c584620ca2148c0c3046b08bc23d8cd08463002488f41eb8cc2302205dc4e5072a1d841d683a90c96129c30d83291f5e121425884d900320b643d08bdf083611ec0f5846480430e5420d8020810f0f5473884f6804308bc71d83ac800f0e54215825d071a201c40283ad0ff61bdc0438009000e008405d8d0905b200641ca844304ba02141c68761037a00046148415018e368c162807681770eb437b8395088602143b0807b037a0974209800118521054063823121b100061ca83a9045e11eca1c8001008a)) (q (ReplayFast.packedGroup 6 0xc941178063032e0de4085804d0f920be405281db112e23e42de85dd0142000c04291bf0e5e0714741410b824e09a404880c508ea098419481191072042a08cc2690652049c04880c508ea098408c8009021713a4085863482330314134847b008e0ca4048847504c2018c0cb801509d205bc3cd849d023218d2093c269008e08bc1988063032e005423d8127113e0be415a8d431b321fcc1c64127818a09a4194889f012211d463f8260818b09a423d804706f200540cb824903c200ec4e0815f014208bc06291bf0aa9042e1b58798818b240c260921b0a5209ca01dc269012211ec02380c5014201cc01d8767045e0cc423340c5812211ec023886304d208bc0cb811508ba042c042812702a60eb435282610e0a17cc1d486ff05e2379c7088a7b018a205c7b74153808e09a40318197002a11ec1bc824913820f4c139865308bd049e134822f06620244233410b84d20fc2048c127002a11ec023832504d2018c0cb837902a601cc050810b0492024495385df237e1262048c65113820924192846d10ae299c38b845305ca190c8a9921b05de024443c827c821709a41bc847b002a065c0318047024e054c03987d706520c9411783ad021605bc3cd849d00fa018c0ea826908f6011c03980a1024e08bc0cb8003010a1d9437d816b0066030c06d849b086e30aa0eac43f0fe101f605083a915f21d7ca24807d103208643c1407d86621d7c4528fbb017a02c403e896503da21540e1c295078501f603e8de682df0c940b7889680fb1d7c3d08817114a376403e410b80e60eb4050846d10ae000c0ea810b010a09cc24683e50576070c122816885770eb405084d9048b1a94226416f80e60284192822f1f9205bc03685d30aaa0c941398e8b08da21f45fc416f9f92525c43e87f082a709a4093822f02de0214001804704d2018c0cb801508f602840a981e106fe06360af89c082a7011c23d8269014223e40428015064a018c0cb837902a6125c24781d502f5054e13483ad008e11ec05088f90076002421583a900c60f9419384470ece1bdc2558daf02a606020bdc8f908de4a5c22d88ed0b1647ea0b7c269008e11ec00a832506f205bc6fb80a082df09a4215803b024e0ca411780690ece0b4a093c01508f6011c1928269045e018c0cb87c905f20ad403a80a50e4a350c123924311f202848d280030a59011e13483e300c611ec0bd8be311d6065c00a8047009a11ec1bc816f1b460c7c14c847b002a018c0b78da3093a0324105875f04d211ec0cb816f09ca1274117833108ce0e1409383ef08561e0a0b7c49b093a11ec1348015032e018c023816f075a0e14117833107520de476184ed063209140e2875f031a1c0c38088a5041236ca0c6c01502f613b4038806308f60de40cb8047009a0c7c18c82990192082c24e8269070a0fbc32a81b70d3e05bc1d6818d0e5a16f47a78536831b018c23d8269031a0d3c15d865300310c6623d801502f613b4038831f032e018c023804d04d20de413085eb031a0d3c14c81518ca6054215dc4ed00e2024c0a8418d84d208bc198851a82f709a40c6847b02f6065c00a804700c60de40b782bb04c20c641dc834e863317ac0f5825c857701b42538245090e23aa14ccd431f2d091632a804d0a3a154a0c6c269045e0cc437184db093617b46bb806882f705ec371849b09b617b4036818d048a09a41a7424588f6103c70c418d84d21b8c24d84db045e0cc47c8803a82f7018c471416f91f60dfc14b8a1b0bb62f8a0a8c29f26b609cc27383de808f155c1348329070a018c23d815111f60eb40b78085031a126c02383b8827b12cc1394047919a09a411783a9032e045400a824f08f6117434f824510821e9c2e482bb1eae0a640bd8d3d1bb2034409e8f990976011c28b4299908243d2122c8410f4e1f5c2158c98831b09a419487a708f6020401d842b1e7505ee42087a71a7a182c44f8cff0e0606320b7c2690652172442087a7119a08bc19883a9002a093c23d845d088e219c21587d7010237647ab82bb0726126c1e883c902f60d3409e86b31f32184209ec29902de04f20a8c2690aae0ca4117833100c6065c00a847b06f209141f28be30842103c042815103c20a5c18c825d0cba3eca18cc38506521e9c1cf85810ba20c6413084e91a5214641c6431983c219448cd803909960c642f684952622146a1cfc1e10eb214e4379865119ce09821c9c86710d60aec21582db061e1f5c324829282a315a41c288410f4e0ea41d685c91b5e0aec0a88326848b018c4728556831b37643c8878f048a0e4a0a8c7a702a605440aa80a3016206346ec81110ed2138c3c742ab85561fc21bfc8fb26b223b418f8da08557102c0384269995e1272100c16908da02620edc2f900e9027e27c8dae80c7027c00a847b032e018c24e8379064a068424f413f8f4239d204fc19706f211ec00a849d00c6027c19281a106521fec3af81038f421e0204fc379002a065c031847b064a068425a8437013e240c0f08b4d0cba154415f89b91dd601c204fc37908f600540cb8063045e0c940d08437075a0ca424e84b504b202843fd809f0c960dfc072861d1bce13c204fc47504c20de423d8015032e018c1178331064a06841d68329093a12e425f825901420ea43fd809f038a076c09f872f1c36142401d845f10ba229405885f70556) (ReplayFast.packedGroup 6 0xeb423a8cfe80d70ca41c28069071a3cf41d640338336064400fc6231f5e06ea00dc6db003e1974019801b11ee17843ae81dd18422f6a00dc033003e1b6c0418a0d096a01ac00d8041034901ae36d853f141a133406d80e5094e01c432e806b16e20a743fb87f30ca613ec26584f702ce4a6200dc01f0db6020c29f8033141a133406d80e50186129c32e80df018e006c07f40df80e246f414d807707b6132c20985630909020e0418161005a08bc1ca8033003e197436d8bd300d6030c04283e70469020e0168161045e0cc4130838508360e54219806908be22943168d7080d71d440f580ed245d00ce0198399003d00ce0168033045e0e5400f841b0db60054041806b045e02141f383311b9a2f4a035c65d0db62dcc03582610a7e3cb407280db01be1352035c395005a00543a8865d0db62dcc1178331075204542ff806904f20a8c5b883e5237a01ac87886410ec60404161835502fe1192041c331071a10ac0418f2d096a112c73a806881070e341b8842b04c237941c28329089601a40df82cf010611820dacfaf0fed063e26581819f6a121206fc2a704b501ae20581d521a6036a019c02d002a00ca00fc6db003e196403588f70bc23e2c80b406b803e196401686db0de20e5420d81bd045e06041308dd71092037c0358ee10109037e01684a7002a037c77083ce830308bc1988d4f037903fe01684a7002a0edc06f9119079e0d541f383a12705037e8de81c5204e23aa035c84900d6066c20b8a6501bd01ae1518ea700d6037a028c8490211007e016801f00a205841ca81bd045e443c13040518c8a063a00fc6db02c2106c0c086450c3600b411781bd072a0e2400f88eb07ca2eea00fc22f00a2005483d801f1cf6043407f81b5075d069603483851e460e320c0c02d077d0586016813f802a22c2098c84928a904a637180c70252187a063c0c70c3d04260dd8dab09ed01de14d822900ee13f2078c1310a6903361268c28818f0cfc195861a811f0d9c1128367044e11ca00ec01f203a00740478e1300ed00ce22588b4805b00b401988b080bb09b4038402d819a2f9402e80cd0db600b432c80ef018e10942138122818f0a8c074836706c6088c1d9402d837a017401680cd0db6031c07880e905462dc420a903502c2042413080fd0e6204a6205833e8213191430d826d1f5e1fc443a816703c60c32078c6db1bae098407e873104aa188c39e8faf09090336063805d071e00b2063c05d005a1f5c1ca803313ca20841d6841b018e039c066869f09ca368c46f81290dee0ebc0788107942a0212078c29f095e31940a583732351033607383ad185251b4475853f0716021412283e504c211d4779810106de36bc1e4846508c607dc0e682b107d60692063c41b00ba27941d6882110c60e541d48033037a073c06384e51b460abc23480cd07160d3c6518e6905be2fa42fd82430659033641081e9005a237c6d188cf0776079c23940c7985223ac084808480bb0e340348395018e0e140e9805d17ca1b6c29e81bd019a09846a788a306421bcc3828484819b0e1421580690c8a186c25a8d8480bb031c1338069070a0e341ca84411766029c1d781d30a7a10ac22f83a9006617fc1d6838f019a239c34f84e51b461bdc02e81bd01ce03c202ec5470a8a15040e78e7f020e11a44328e750106017426240cd875a11041d483e5082a11941108085039a060418b40c7988a0e5422f83ad027e1a7c2728da30dee031c1308be70be643c40de86830716039c0a584ae818f04fc6d1842508be10ac03480cd240612d43c3820b018d03361ca83ad027e368c109844100d200cc0de81cf08d20bfc212838d0856002413b8a71050e0ebc11380cc827f0e541d6813f04c22f9c0de91cb04f620b461088dd1cd6039c873862320f6007c3e7822b273509ee1ca83ad027e09845f381bd01ce01a4a368245058904fe1ca8033075a11048e5842b071a01a490481bd039e11941f288eb11023084443837b01d20c043118329096a04fa134c46d235109364738c21071d091626889ae80670d7c073823f225214541268da30c463ebc122826104d200cc398921d037509a60798032849b1094078424586be08fc28a8387048900ce1bc835f04d208fc28a80e7049a0e1c042904107ca40d46d786e30296188c2678365044600ca134c415208109361ca824595ca335c56d423f870649641ca41d58c3e188c39e85830909035605780d4838b20cc0a4416f9a520e320a4c0711b46187c0cd88ea82171f5c215810b0652052436d825d1b2601a20a4c32900d21e8442587d708561d9c621878104c212d480584368217042c3eb842b029230842118ff08293043c1d789b1045e345c034410b82de043c02785e111ee1f5c21584c71b420a5c1268323105a00bc44e879b00d2042c3a4814910c20bd488582d6829301a43eb842b0b6e0524299410b8bc2124c8fd80191cce1934085416f91ee1d9c0b78be304960ebc8938068832f50e4117416f97e609740f0882b0dbe3fdc4d8823f0ca208bc04292e304c1057e13488ae82a71b14065899c824f238c47382d5090a13dc5d293b4823310241b38363074a0f5a085c2611aae06f2062c4c10992476c191882503fe125a04cc27b04fa1f240284089a39a0222031c09916dd011e4208384802b09a404880c508ea0eb400a847b008e)))) (q (q (ReplayFast.packedGroup 6 0x229422b8d710bda03cc26e84cb0c85021e0538069000209741c283a90066011400b80410c4e140404385ed10821d7c92991691ae236cc6ec88a5004607ec02d83310b4202ac38486811fea017c251814f073a1e02055c75f01c207bc4a984bd278d029e0198045002e1c2c05d8ae508f6000456e837906be49648ee8b7101ca01443af85ed195a2b12028c415185201441b0409b88d20ae42324051844e368200bcb59002e0984000855904b900ee1af91dd0705005e5ac83a9072a01a41308047002e08bc020875f18da3f941414017808e2d64034804504c201443828017082a0e141ca803b0ff6236c6d8809b075d011e5ac8046813745446e381bc80a310542638523054620a40b180ab17ae387c2698018808b0004022809b03ea0e541c6838500d2117c04280a7045e074c0a18050814f000401981f5072a117c034826704ba0e141c6842b0a021c8c1a1804103a6029c65287831766219c3d5859903e2256a04dc04500022d6412e845f04c201de2f5834a808b0104022842b171e04da022c03300ee099c0208ee9008a189c1e08501115a0e541c68067197a026c2778983087a1f943d5893b203d02ee0208b8e80ef01dc00080bb04ba117c1308e9d045d02ee4fd8d73189901de000804103ea0e54215838d070a09740348261014e0ebc03b8c290a461a7c3828bcc80ef36b4020910b082a323c1b083ab0059007620a8da1098e2ebc03b801d01b200b201dc415020100ce07687a500d2000412e842f08960e141948395075200cc084822f0176131c26584f702962ddc04280ff007502ee3af88410bda22945e28989066e0d2410b81fb0c1d00ee263803b0176132c27b83f3087e105c14f8169003205ac1ed82fb1ca904263d280690ebe0e14076800104ba10bc01981091b0a1fec07281178bda0d2a084c41501fe0406614847f1b4103fe3fd8d8481e322946178bc481db1e94194826100d21cdc1c240e5898e00ec205946c81bf135c00c40db803205a427b40c796e20aaa05dc4cb0157131c298840b087e46f4038852f02c63a9a043c4cb098e00ec27b840b02c646f4151406b84c639f4028c53d007501166cd83848077132c29840338002112c4568069071a0ca41c28e7904b900b61ad93652039008619a82a880370ccc0f6822d12c2257c05840018042006c01685ff02c20eb401d8627000200540554001800200ec323802d02c208bc1ca8021006500ee0168161045e0e54010808507ce10ec199801b075a01a41d480010bfe11d41308e3b037a0f6401d90f1095605543b182c280771984016822f072a00ce04283e709ca0a4430f4021800200b400d816100d200cc2538647237a00ec3a88021071e20840a488eb053e080c157875f10c60eb4323822f072a0ea400a841b06622944a1c825f1166036c12183af0f3607b4175896b0f6206f201dc0010066006c0b083ad005a117c01d838d085608bc1ca83a9002a106c022833114a250e479985fb0012090c0d887e28077191c01684e500760142019c01b02c201a4016822f04c200cc6bd802080670584000845f005a08bc13080a9003611d41d6802d045e0e541d485ff119a139401d81bd0722073c01984351c7601140354051941a014430f406b87f201aa01dc66103d6187c8de80e501e100ce01084e5005a00cc8de841909a207ac311884914ca021a019c4e501e2058c1ee402189ca1d441c7882111d6020c8de400180020084016803302c200ec2ff802d0c4e006c1d680ab8dee0e54042843b045e0f9c11a8e090c8212ac05580d508720c4a019c02d00421394000801522322fbc0b08395045e02141f38bbb037a373429f4001804200b401980c702c201a405d864b022a006c1d6822f06521d441c78821002a106c19880010ad246f40a4829f0ebe1e8406dcf391a3a0ebc10582e6800300541ca822f06623ccc2ff875f000102ee00d80ba818f00cc016801b0bfe0584194806908560e3422f83ad018e04541178395002a106c1988f33000212fc2a085c50d4615fa063c0330036058405dc3ad005a08bc19481bd072a073c1c886f70752106c198864101f22eec1fc8cfd030e11a416f80e08067006c010802d09ca00cc26c83c5018e1bcc466816107520e54194822f00d210ac1c6845f075a02ec06d81bc817700b411784e50a7e3cb407284b501e21e1c1f291bd043215a405d40db8bfe0e440e7872f01b604940618b9d0c4601ac25a82190f0d036e286850b1ce9031e2728751054a0e3c1348821081648ba035c72b0aea054a019c18109ee12143258130804300cc010802d02c208bc13080691dce0212019c0c709ca0084035801b005a1ccc41088eb006610a46c182c705a206d4311861b04ea04e409d8b8910ee0a1408b92bf0109031e0b0832904c208c40344021804213940168161065d0086035802d0042208447591bd01064afc1974083881608040dd4021805a0584117826108be02a40b0801b00d2117c016822f00d610ac1ca8083184203c41f491bd0ad2008410c82910c4612d43c3408382c60424311861b01ca09d2035c01b005a01ac34f92bf010501ae035844b00360e3c01680c70d22238c3fd8b7102ea00cc0cd81910c463ebc0ad92bf07520e54194838504c20eb42e48e010e521a8c16640c7805a1cea035c01b071e00b43a892bf089601aa041c329070a) (q (ReplayFast.packedGroup 6 0x8640d5802501ea048200dc327105a30841ea8c60801b006c056801d00b60e34006807b01750036056805b0002006c133842b00d200741d683a5070a189c127845d1eba0ca409683590082003202dc01b0002016c03d808080b702b403480010036107c00e83ad074a0e14313824f08ba0974020805b0a02019c048800d80d21d7c420825d07520e2c8b488a5004635c46d98dd90bde00342d282dc80cf3b0c350919680b702b4034838510820ca40868f5d0ff6000420f88eb074a220c1ea831f044e0832023c11d1a09007602d801b015a000447d8007800e01a4023838d003a09741c58e488037006c0008183015a019c00d838d085608bc1c2833100d5019e00d805b8c8a016a00dc0ad070a01a400d838d00ce097422f842b045e0cc40208ec3017e50e2033c0ad0036117c1c68627045e0e1402094390176140403384e50165019e215838d00ce0ea40b785fb0bf213bc5a989830486044a05dc0ad00d20eb41c2832908963cf200dc0ad00360ba205ad2530709006e056801b04ba08bc00a80ad070a210419883ad075201a4020875f1d860244042844706de090c45281731e8a0594160401b8fae02b41d6822f070a0ea400083b500d200541988081008221043af86470166139446d8da3055e35dc2fc8d1d1bb2082c7ad80c900360a7c04240b38002129c5f180ad00d20e1450688eb096a03fa037d44701b208ac03787f70a0e10fa057c12917c60a8a056c13f1aa6000401b87a4812f0f1404b40ab8002103c03b808f09da136c038829f23ae0f8423b82fc814f1394047409787e6036a04ac48509ee24dc6c44091811e000427684db16e201c414f8150811f000420788eb0546122425987ed04e641f2043c14500f70004253808c80b71b6c00088fb1ea6069c471401d800223ec00e8c24808f00042638094808b060c000401d8dc200040c188fb003a00ea019c0fb0001005e8e584150076308498e81930409001e0cf86e1216500060238017000200cc003804504ba01a42f68f7a808b22c49bc85ed070e2b8c57280c1115a1dc46564033827e097403480d7045d001e023801700020d0c00383ad04ba106c04286f70d4217b420a868300f6052c6008bd708b2068c305803301864b12019c5ed0266182c01980af1b29001e6588045000e208401d8c29082a011c00b800111620de411f835f169e0d8c0ce82230a0e036409781d710fe45643a2404792ea01a4000825d072a001c3eb841b008e08bc00a833100b602141f3828d0ebe33044e48f331b5e008c7f6405b808a001c4108087000e0114410820100b6245c9568c0680b7208410091bd19ba016a023c975008a001c4108047010a023c1bc823f0122136c20588eb07ca0bca048c821206a51b427690ec811f25d40228007008e0214034875f0716106c000825d002e0eb41ca83a90fae023c65685ef0be23414779825f213a090c088894b12c206547dc83c70525023e4ba8045000e011c04280690ebe0e2c000825d002e0eb41d487010e0622941048d04810f136c041405b812e13dc2768070808f2084100841518520f8427684db28ad00ce2f68046800f25d4003845f0002005c1d6825d00d21a842f686f7072a0ea465682530c16252c7fa82410159001e4ba838d002e001c22f8009006601a4000825d0be217ac4518017075a0e541d4804510c6106c1fe8a7104ee021c08a805b045e005421990a104be090c0bb894112d204140e4809a80b717c41d488630686016c0428289051e08e40bb8bc30f0e26543d084c30c021484015408791460e541d481bd06be073c1b7825f0136090c0bb8968806725d422f8197002e25d4003838d08be00240348045000229c41d788a5071609dc20a805b050e0f840b193650066023c1a8405f875a0ea413084750886339461c80b51d663f5c13b87e309d607f4159405b882a0eac96c91e106c2038c26d90f6808f182c0568ff4808b2d64023800104ba0e1400b83ad075201143eb80690082024404386a10bda35dc06e80b700be36cc6b8860f0d023d6c02d81f90b4205e425189f6810f2d6400b8395008a1f5c1c78077010e021421d80b2810f011400b838f010e02ac8de80a709da12243f488ec8157136c252409180822d640348047000209741c28017075a0e54022838f0de61bdc380870300ee08bc0488085012e029c276854e814f46f40228017071e386204bc4db0a9102463af843b06660f9c45285ef0be205cc6d983c91eb60b841e640879e06031c276841902c61224a0a88ec80ef42cc27684db206a3862022cb59071a1d9c00b82670856000412e8385075a0e541d48069008223a403380450c4e39d465287831a522e0c13b8e7d111e21a43d581f1056e025c4c189351276255405181410436407c51e80d107f6062a022c04100d20e343b3842b070a2d4c240912b1e4607dc185825d075a098423a85eb1e0a427445280b5005500ee20a88e48067005c20a80cc802f005c019803b188a08bc198800104ba01a43af8bbd008900ee019838d0002097400b845f00760e2c03b826104c623dc26384cb024d01463cf8aba808b23dc2638732806700cc09f403ba172005a019cc45002f021c1bc80a700d2000412e8395002e01140198091070600ec5b880e500a21d7c08b4087814e01a4000825d070a0e5401980170c9a021c042838b0ebe) (ReplayFast.packedGroup 6 0x1a7c03d407d8122205c40c880307821d7c1d48e11013a24a41989169052a22941e182c880d722c404a88b1003601a403e83ad045e1e84035842b071a002404183c10c4e02441d490112892384405e806112ca261413b8bb1203e30342cf84a309dd01ae117809100fe020c6f3806a814f000c048407f8fae1e840488003010a01ac04883a90006205c40c875f1c22029c03f833100ef01dc45240a78752218c0488171190901f6458801b00fa01a2000c0010a1d02960008512801700040054031800200c2050c001089d025600083e281230004050407d80020eb411780a1075201f4215838d0012000c047c85d0ebe5124708808b817a2594043cb53203e1f9203ec001075a08bc05085ff010601ac6f380010142205c40c83ad0d4a0f043eb83a91c22235403e80cb129a02c44bd875f010e39a445284c5132607b2043c1ad068e0d146df90e480d701d40178273096201aa041c00109bd020640c82648043022c57c812b02da1f8c35780b10a8e19e401088a480f700bc03a813d03750146481805080ef0cc43af80b1017a07b44b281c280eb00bc39a807389e6208c041406f805e0f745eb8273078a01ae259848280cf206446982bd0f05016e3228e1b0dba077c206802722cd00d6000801b0cb2178401e8b3d006a0d7430e85b7207e29d427f40518c8a12dc26587b5215e0252024c659007a45f4236401d8092240c2368893112a176400e4045801a462436c8825064601140ff8d3108d901162f08ad9001901061399412807708443b9834505922292013c90328d200e200ec31d0031006e000801b027e0f8a00dc015003a000409f839500360eb4050822f20e2097200ec001003604fc1d6825d003a0ca405086b5045e01a43d08d93172a17bc013803a803b04fc12e801b0002140405083ad045e01a402083af0f920c9400e81bd009a0ad41d880a50e4a0a641239243041646945e8852c803b01a41d680cf003a00ee00080a1075a1ad446a84031a6a01a44f8803a80831d7c35a8a09042e1e8c34588a3066a0cdc69a802b0c1100d60288b3c8037006c034825d045e00d41948437002a00043d0875f01420ea402085f10bde01145e282110222016c10c803b0d7a02c202dc6bf0c21011600080a1008217bc3d08d93004f206440b8251004d01063d0875f01e100d600a8041003601a412e80450069014619283b1034101163d183af04ba0114000825d045e0284028840711a61dec1a9405192062cf43fd916511a2132c34f943a808b1d7c20e404180360a2a01ac069051600d201dc5f10056184201ac001045e028401a800101421d7ca22822f1a6a0ea46bb85f10bde02c41288110806b2064019c4030432406a00dc01b0e8900be0b18e1b0401006e1b6801b17b90096265864d0bc250ec3aa84f7120650f200dc8b108f60e5ca218043056a05644e0400d8c9a1784a1d875d0e8600e2003c00101421eb41ca4001801a0094019801b0002003447d80070049006e0068025188a02b200bc27300320764248400d802e00045f980ad001a0ba200bc02f00d2005c00d838b1aee0004039800d08f20e141d7889f290d006e00b8025001a000400d8077011e02ac46d83d509da0e9c804822500de314200dc025005e09741d686a10bda2e7c00086f704ba1a8408c814b1fe9005e017845f071a10ac034825d075a00341d783a9004a005c1c2847904ce006c01a838b1ad6074c2e185c70f063da4011820f056500d600684790002107c3c1820b20120d841b39365180211dc439802d0075006e0178017070a09741d6800d075e0004012841f0d421bdc8958f230612130c8998524802f00bc12e80250036005c08b402f80020094056801704fe006c0068f1515462a9454d8a950ec217b46564017800209fc47c8016804b04fc034800d075e000401280730169009609f8069071a0034007d127075d0036012802f0002043c6228015001a003c01a8b151ab22bc201ac0410e0a17cc0128001005e043c318800111f200d2017c025008a000419288f9083e0e945f582711a4237dc0d98c21005e05ea022c13f001d010600d8024805f000419288f90f92308c0ed8be30635006e00088f90035003e000802500e6117c017800e806b07840c6824a801f0034130825d0bd60094000807311f20d2c00b800e805f00945f98000804b02b41c28025071a20ec215804100d2003413083a9049e000422e8b5322d244ac240824305620c3c636896712d60b2401a400f801e08ba012c00d015a01a40128261000200bc022812d0cc2079411783311af2139405380ae808b003413081bd01fa1cc40538087010a1e24117402f815a01a40068261070a09742f58045075a072c048834e804b02b413080010652020412e804508ea339a007c26106623d8412e400d801a00940078000804b00340008bf30002003447c802504b2076c0334025801a016c033806b005e20b400083250f9223e46118be3004a0f54473402f80020c943e488f918462f8c03a8acd11da00bc17d8c1e804b00943a3805b02be01443cf8b2b1e122a22012c05b004901ae00083250f9223e4611821c80cf01ac0338ee900d20ca412e842b0f4231da035c00d0002019c039405b801a0004087804500b6019e3a7815e80b70004085838c804b08bc12e83ad1e1206f200ec0cf19021acc35b860d1a0e))) (q (q (ReplayFast.packedGroup 6 0x12406b86f304e61f8c2cb84b104c214441824013806e016c03183ad00d21d7c43180850716007c12e80470a02004c1d787a3047a08544528d010f2a17bc02988531301011e01b805b00c6097435a80690ebe0ca421b87a11b262f7ca248b9522f245a440c85f107ee028c05880eb127a18440e380c2802700dc02d8063075a097435a80690ebe140407a81bd00ea22940418cd528920fd402980610ef205944cc86110486011c0094053806e016c034944900a501d601b805b00c61ad4034875f22d251144528053038e05947e980e080a700dc02d806300d2020c1fa809c803f00dc1c5808500d2007c1d787a3047a4fc40de805304c20d3c8a0862d1831014e02d80b501da014a00fc05b00c600dc1c58085075a1174034824f003e09845e7834f0bee51241fa8303013a02f407b8973048634148a080fd0199007e01b805b00c6093c2ff80690ebe189c03a83290f4201fc215801f11a101fe05c807e80eb01d40494063806e0ea202dc0370121012627984e10909005600a80c1009100d64818029017e02e401a404580ae024c36c8110808308dc01d810b01a6386a01dc23700c61d94139810b01a600ea012c025031d001e039802f01b62f5c1f08097053e001a00ec05b00820074481804480cf04440778071053e06d201ac0d5064a005c0ef8e1b006900a622882a50211007e46981890f06019c9d6802901963cbc0f988a4800b03c4002801e80070314001406380c6000a044c0890005045e9048002822704d4001411184da000a087c271000504360e8800281df03bc001410b8502000a032c0650005015e02b800282132574001410585c6000a080c17d000503fe710800281f7122c00140f5825a000a035c4a90005016602c8002805301ac01440f3975e000a078c4af000503b6817800281d3233c00140e7a832000a072d2d10005038e238800281bf476c00140dda406000a06dd0cf00050366880800281af30cc00140d597d6000a069c0e9000503460738002819f2dbc00140cd80d60e8a064c06b0435031e1b18002818701ac06940c18822000a05fc409000502ee111800281730e9400140b5874e000a00ac4c9002a000a024c02f17ae01241f04015805e0052025c00301ce1984735862109e213cc266807108e208940b584ae802b06ec00a840b009501be001840900dd00de01b8974813302e4001408d89a6037a01bc8b1011a00dc001408d995e4c4a03bc00323b619cca0c929705f6290202ec00301660c9448186451c42017403b8099252e30540ec82bf011902ce001865103c2270412480b30382116c8ed85df146e3fda059c00308fa0922029c00300a6192c8739203229206dc34f84f31f5e01c4095846d143100de01b874480ff000c74c808d1c3601fa057c0cb23e9024e046800280a31ac4357809d01260142056d149000502ae00184f7090a4d940ae840b095102a69e5800280f30ce4752837101f201e2053c2570005024e1a080f6811f000c32c80ee807f00fc469407f800613cc03f40838d7e087a03fc40b067e09ba03ec06b1366061408f407b8006132c48181e1074e1944062875680bb000c11382232312017203bc003064a01941d286450ce609c461d85df0db20c1c13581d9189e4a9c767809880eb13cc800406b8686000a028c6af0d62027411689292751000e09f80030129012600a829f09910056295854d0031000e00a800280831c5c0ec89030c8a0afc3ab8ac91a6100e6481944303c232a401c403383b2240c2f087170c9a1d6a018c8d10fc61a7c0a640218bc20da200dc051028900462158cd4800f13c4038400589e213cc03840039162001c117806901220cc400183950bd21dec5b5400391620244117800700060214018801b00d21e8419487a3075e1d7c1d48903007a20e4008838d00420012008cb3d0ff602449ec8048800f22c41178069012200cc1ca800716da0e12003c8b100660e54117806901220ea43af800704c2106c19880110bea3f94165403b846e0bb2003c8b100d208bc01988630062006c1ca80910752106c003833122d2294400885e90486086401d81ed12d60c444e8403b8c8a12dc10340358126215c0dc40058076006c25b8005215e2cf401a81df09a6134402080708077014400d4033916200c4391822f00d202441d4801b0bfe00ec4588033012a22c4034875f04c208bc05488b1012200c4117801b096e01ec2aa40338066006c458803100d217fc11783a90e46024401dc2f7071900ce45880950076006c01888b1045e014403480a7012200cc46887d701220ea435786b100e900ee00d803111620244034880d070a014440b8819045e00ec03583c10fae01a404883a915f201d68b483310ebe01da035c3bd012100ee034875f0122205c40c87d707521ac4001833122d201da018c8b1075a00c44588069003602442038395045e0ea42ff901128923844065893f083608d471d80d4806322c404a807d116201ac117801b04c20eb40348091075217fc3af87a100ea10ac1c680091b1a1ae435d803120222ec404e8061007625fc5144075814e02143af8261075a02441d485ff00fe206440b877b1c22032c49f8331114a0d5c2f98f1b055a01d203ec8b100d201f40488d13070901f6458806b04c20eb4034801b045e02441d48083078201f403f838d0012023a03fc8d11bce) (ReplayFast.packedGroup 6 0xe54001800d071a10ac004801104c209742f5875f002606f46be8c39003200540754019806e016c12e80190256016c03186bd0d7e028a00cc05b006e0e54a308068802b016c16c808d0061004e01b8001072a000c002800d0856001c13080690012447c194838d0022008433384d30025004601b826104ba17ac3af805e801b00dc00a800a800b00dc02d80630bfe000c000839500d21d7c0028723002a0e34215800911a21f8c2b79461007d001601b80010006001c1308005037a0e545f383ac800b00dc03480d100960014194802f0461001e01b805b00c600041ca80690ebe00340de801100320ebc3d18a0904760e6c003825d0bda1aaca228017088208f400d80a301d603e41ba401790a616843c74007806e01a400c83af000e000c5388839001208dc00b4019806e016c0318011000e000c000839500d21d7c00c801d071a10ac00488d10fc61ac433c88a5155a0cf4a3081b0803b03a400b4019806e0e54034875f0032097200dd45d00b5006602d86ab0bda234440c88a500460cec6bf802b1d61005e322918901fe186c70d80710b06434c0334011806e0044003c03700b600340de8001072a0eb400386a51da1001e02d803700020e5400b83af00d228243d183ad00060f04003803700b60024215838d00d21d7c095805b00c61aec35c808a802f00dc02d8001072a00340de83ad039e005c3528eba802f00dc1278001072a00340de83ad039e000c034875f10c60d7c20d8017000f001c0054017806e016c031838d0856002423288d103120ffc35c80bd12de1f9423482db0135003601b805b000600041ca8069001a005c1d787a3141208ec00c825d003629c441c800910a6016c031875f288a007438480eb1afe028a00ec51f00b5006e01b800d0023000c034875f0021006601b83af00d2034408b91ed0db2030407980e314e2511c22a8008802f00dc006800300d21d7c053801100c6016c01b825d022a218c2244011806e016c2658015071a10ac0048030801b016c01b800300020e5403483ad001a1a94007800b01a2045c06e80990b1e036c0528ded01c5003601b800300020e54034800d075e005c0058010802f00dc1d7800700230024538400d806e016c1d68001072a026412e800b0021000e01b8003010a000401b8526800700dc006825d0ab600dc02d800d04ba000c0008395010a0fb44d984cb006e016c1ca808507da2fec34f809e802717843e48043009a14ec256842d18d61212006c037002600b401b801300020e54042800d0006029c0de87d70c8a03fc1af8017065200dc03180690f420e54042843b0ebe0d3c5ef85fb0bf201e200bc03700c6016c1c58395010a10ec1f68123055e02841b782431cd20142009c003014e051425b86450049000e01b8001072a0214006800b000600dc08383ae801b00dc02d842b19e9000e01b83ad000600dc02d81bd072a3ef40424003806e016c0318085072a0eb418a843b07da01a4086832928920264130847509d2424467a838113ce228c40c80af0795000601b80690006004c00d801f075e1e8c00e800d009200dc130870504ba339c19480011c9606f2000c0290bc202fc48180b51436510c00b80010b7216c4745806d0209003601b8003003a01a4009801b003e003401b805b04ba17b4355803d00d1003601b8069075e1e8c05f8039009e012432680330bc202fc4818029004e003400c875b000213d40ef80710b1e3d9a00ec03700d2000c009801b003e051401b8069075e1e8c00e8048803f00dc05f8903006a039c125810f0856077c0de8273003e097401d80411746098201dc03700760972020c7150172240c59e82a12876128406c401f806e03ec02281230c8a0ca46a48260803700dc001801f003500f601b825d172a0ca201dcd930651007e01b8003003e00b613085f3069d007e01b801300ca06f4042838b088e007c4f683ae803f02e402e401380b6018c01b800308ba01a41d686a5001e004c1e0801f04ba3354a24881900f9007e01b83ad00d21d7c00f83af0f46340441c803b00b61fec6f3401f817e015c020846d08a6033c0d780d6802700dc0018013003709742f6834e802700dc042800300260ebc1c5834f27e217cc0de826101ba045c056858f0149004e02d8063006e02140348003075a1a9422e824f07160d3c22385fb0bf2379ca24830307ea020404e897101ee090c7528377019a046c75d400f806e016c6c6838c800700dc03480130036000c00a838d001e00dc00a8009071a02fc481806901720c94073824b021e39bc0ef8273011a007c130911f06521f2459e8c57005a1214260806a803f00dc02d8069003e0ca421b87a11ced007e05c8903167a007ca1d4003806e006c12e801300d21d7c042838b00060ebc20e803700d21e8c0248037088e01ec2224003806e0e2c00d825d00d21d7c20e8037000610ac00d801300d21d7c01e8329086e040a01ec4cb120600f4a1d84c100ed000e01b838b0036097400980690ebe107448180b9000602cc26584f70a9202ac94c80df018d007e02c84c88037006c009c063006e016c03483ad0026007c12e86b5042a0984037812a803f00dc0098069003e0ebc3d18047009334cc1c64047800e051200fc037002603942ff80bf00d21d7c05c80570202024c063820b09e601cc0888089071a10ac00481470226)) (q (ReplayFast.packedGroup 4 0xdc04a4001806e016c03180690ebe00041ca800704c200142f9870500120974355800f0fae000c1d787a3141208eca22801722ca35fc7fa86810102018407589910352152c27586368007016c031803700020e540048069000e0984002870504ba1aac007800b19ce0ca42f0800307821d7c3e489b322ca0f941ff84010ff6205c065841d23d225347fa814b016e0f740ab81a308b1002601b805b00c6001c13080050be6000c1e08001072a01a43af85ff001a0e342158009001e366435886af0462518402a87e50fc601844ac896503fa151c4bf8087098a1e8c0648786801b00dc0348011075e29c401b8069002200341ca883900260664054400d806e01a41ca83af0476098400683ac802300dc130839510c603a400880a7231206f4009911f0652023c05d8f8906be106c11989bc802700dc02d946104c217cc42988550026234446a84010029004e02d80630d621abc0518037037a09842f98012802b00dc02d8063037a098404080139afa03aa008c03700b6018c13087050be60eb41be86a518720e0446a909107fe05c4667400d80b617cc61c86a50e0a379c02d8063103210c2002c03700b6000c1e08001072a01a43af800504ba00341c6842b001200441d787a314125114007805b00c61afc0454011806e01a40008007000a) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2460513 : (runProg 6 (evenMask 217) (s2460513,get4 s2460513 0) p2460513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h44 h51 h58 h61 h63 h64 h114 h123 h188 h191
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u191 := posOk (f:=f) (i:=191) ((endpointIff z 62 (by decide)).mpr h191)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u91 := (R u27 Z1322 27)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u63 Z3211 63)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u5 := Z3893
  have u69 := Z3894
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u145 := (R Z3479 u207 207)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u161 := (R Z3623 u207 207)
  have u164 := (R Z3652 u206 206)
  have u166 := (R Z3671 u206 206)
  have u167 := (R Z3684 u211 211)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2460513 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2757,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z814 u145 145),Z3944,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1497,Z2122⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2896,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1001,Z4021,Z1001,Z1001⟩,Z1626,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u27 Z490 27),Z3309,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨Z1168,Z4113,Z1168,Z1168⟩,Z1799,(R u63 Z2390 63)⟩,⟨⟨(R u6 Z647 6),Z3642,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u27 Z1379 27),(R u70 Z1935 70),(R (R Z2562 u58 58) u178 178)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2781,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z872,Z3962,Z872,Z872⟩,Z1522,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u57 Z2927 57),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1041,Z4040,Z1041,Z1041⟩,(R u1 Z1650 1),Z2330⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3359,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,⟨Z1202,(R Z4133 u114 114),Z1202,Z1202⟩,Z1837,(R Z2434 u127 127)⟩,⟨⟨Z682,Z3756,Z682,Z682⟩,Z1395,(R u7 Z1976 7),(R u51 Z2650 51)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u63 (R u51 Z2811 51) 63),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u51 Z911 51),Z3982,(R u51 Z911 51),(R u51 Z911 51)⟩,(R u63 (R u27 Z1541 27) 63),(R u123 Z2216 123)⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u123 Z3088 123),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1077 6),Z4060,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1707,Z2351⟩,⟨⟨Z575,Z3424,Z575,Z575⟩,⟨(R u57 Z1235 57),Z4160,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1860,Z2470⟩,⟨⟨(R u71 Z732 71),Z3906,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1428,Z2017,Z2666⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z2858 u115 115) u127 127),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z977 u148 148),Z4000,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1601,Z2264⟩,⟨⟨Z457,Z3204,Z457,Z457⟩,⟨(R u7 Z1122 7),Z4093,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1748,Z2371⟩,⟨⟨Z613,Z3521,Z613,Z613⟩,(R (R Z1317 u89 89) u122 122),(R Z1900 u69 69),(R u57 Z2493 57)⟩,⟨⟨Z784,Z3924,Z784,Z784⟩,(R (R Z1479 u89 89) u125 125),Z2054,Z2710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2761,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z3948,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1508,(R (R (R Z2138 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z308 71),Z2901,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1013,(R Z4025 u114 114),Z1013,Z1013⟩,Z1630,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z504,(R Z3315 u127 127),Z504,Z504⟩,⟨Z1176,Z4118,Z1176,Z1176⟩,Z1811,(R u63 Z2398 63)⟩,⟨⟨(R u6 Z653 6),Z3663,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u27 Z1383 27),(R u70 Z1944 70),(R (R Z2567 u58 58) u178 178)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2788,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z892,(R Z3966 u114 114),Z892,Z892⟩,Z1528,Z2181⟩,⟨⟨Z368,(R (R u123 (R (R Z3050 u91 91) u115 115) 123) u127 127),Z368,Z368⟩,⟨(R Z1051 u69 69),Z4045,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1659 1),Z2334⟩,⟨⟨Z555,Z3376,Z555,Z555⟩,⟨Z1212,Z4138,Z1212,Z1212⟩,Z1842,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R u7 Z697 7),Z3823,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1414,(R u71 Z1988 71),(R u51 Z2654 51)⟩⟩,⟨⟨⟨Z163,(R u63 Z2815 63),Z163,Z163⟩,⟨(R (R Z948 u91 91) u115 115),Z3988,(R (R Z948 u91 91) u115 115),(R (R Z948 u91 91) u115 115)⟩,(R u63 Z1549 63),Z2252⟩,⟨⟨Z431,Z3098,Z431,Z431⟩,⟨(R u70 Z1093 70),Z4079,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1718,Z2357⟩,⟨⟨Z579,Z3443,Z579,Z579⟩,Z1277,(R Z1874 u5 5),Z2474⟩,⟨⟨Z749,Z3912,Z749,Z749⟩,(R (R Z1450 u61 61) u157 157),Z2028,Z2692⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R Z2881 u64 64) u184 184),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z985,Z4006,Z985,Z985⟩,(R (R Z1612 u64 64) u160 160),Z2268⟩,⟨⟨Z466,(R Z3208 u125 125),Z466,Z466⟩,⟨(R u71 Z1139 71),Z4098,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u51 Z1754 51),Z2377⟩,⟨⟨Z622,Z3546,Z622,Z622⟩,(R Z1321 u122 122),Z1905,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z790,Z3930,Z790,Z790⟩,Z1483,Z2062,Z2729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2766,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z854,Z3954,Z854,Z854⟩,Z1512,(R (R (R Z2143 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z312 71),Z2905,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1025 u5 5),Z4030,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1636,Z2317⟩,⟨⟨(R Z525 u91 91),Z3320,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨Z1186,Z4123,Z1186,Z1186⟩,(R (R Z1821 u44 44) u164 164),Z2410⟩,⟨⟨(R u70 Z667 70),Z3670,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1387,(R u70 Z1950 70),(R (R (R u51 Z2616 51) u59 59) u179 179)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z2801 u114 114),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z897 u114 114),Z3972,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1532,(R (R (R Z2193 u44 44) u59 59) u171 171)⟩,⟨⟨(R u1 Z377 1),(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1060 6),Z4051,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1679 65),Z2339⟩,⟨⟨Z561,Z3384,Z561,Z561⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4144,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,Z1846,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z717 71),Z3896,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1418,(R u71 Z1999 71),Z2658⟩⟩,⟨⟨⟨Z189,(R u63 Z2821 63),Z189,Z189⟩,⟨Z952,Z3992,Z952,Z952⟩,Z1562,Z2256⟩,⟨⟨Z440,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z440,Z440⟩,⟨(R u70 Z1100 70),(R Z4083 u114 114),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1730,Z2361⟩,⟨⟨Z590,Z3472,Z590,Z590⟩,Z1286,Z1881,Z2481⟩,⟨⟨Z760,Z3916,Z760,Z760⟩,(R (R Z1454 u61 61) u157 157),Z2039,(R (R Z2696 u114 114) u115 115)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2887,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z990,Z4010,Z990,Z990⟩,Z1617,Z2274⟩,⟨⟨Z473,Z3301,Z473,Z473⟩,⟨(R u71 Z1148 71),Z4103,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1773,Z2381⟩,⟨⟨(R Z630 u69 69),Z3582,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R (R u27 Z1345 27) u59 59) u155 155),(R u6 Z1915 6),Z2544⟩,⟨⟨(R u1 Z798 1),Z3934,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1487,(R u57 Z2074 57),(R (R Z2747 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2771,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z863,Z3958,Z863,Z863⟩,Z1517,Z2161⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2909,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1034,Z4036,Z1034,Z1034⟩,Z1640,(R Z2326 u125 125)⟩,⟨⟨Z530,Z3327,Z530,Z530⟩,⟨Z1194,Z4128,Z1194,Z1194⟩,Z1828,Z2419⟩,⟨⟨(R u70 Z674 70),Z3696,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1391,(R u7 Z1962 7),(R (R (R u51 Z2620 51) u59 59) u179 179)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2806,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u27 Z903 27),Z3976,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1537,(R u123 Z2202 123)⟩,⟨⟨(R u1 Z386 1),(R u123 Z3084 123),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1071 6),Z4055,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1696,Z2343⟩,⟨⟨Z568,Z3412,Z568,Z568⟩,⟨(R u57 (R u27 Z1229 27) 57),(R Z4150 u114 114),(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,Z1850,Z2465⟩,⟨⟨(R u71 Z726 71),Z3902,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1422 u91 91),(R u71 Z2004 71),Z2662⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2836,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z973 u148 148),Z3996,(R Z973 u148 148),(R Z973 u148 148)⟩,(R (R Z1585 u91 91) u127 127),Z2260⟩,⟨⟨Z450,(R (R (R Z3183 u58 58) u61 61) u190 190),Z450,Z450⟩,⟨Z1110,Z4088,Z1110,Z1110⟩,(R Z1744 u114 114),Z2366⟩,⟨⟨(R Z602 u5 5),Z3495,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1294 u58 58) u154 154),Z1889,Z2485⟩,⟨⟨Z775,Z3920,Z775,Z775⟩,Z1468,Z2045,Z2703⟩⟩,⟨⟨⟨(R u7 Z292 7),Z2891,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z996,Z4016,Z996,Z996⟩,Z1621,Z2281⟩,⟨⟨(R u27 Z480 27),Z3305,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1155 71),Z4108,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1795 u115 115),Z2386⟩,⟨⟨(R u6 Z638 6),Z3632,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1375,(R u6 Z1923 6),Z2553⟩,⟨⟨(R u1 Z806 1),Z3940,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1492,(R u57 Z2081 57),(R (R Z2752 u113 113) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2758,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z821 65),Z3945,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1499,Z2124⟩,⟨⟨(R u71 Z301 71),Z2897,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1002,Z4022,Z1002,Z1002⟩,Z1627,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u27 Z493 27),Z3310,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨Z1170,Z4114,Z1170,Z1170⟩,Z1800,(R u63 Z2392 63)⟩,⟨⟨(R u6 Z648 6),Z3644,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u27 Z1380 27),(R u70 Z1938 70),(R (R Z2563 u58 58) u178 178)⟩⟩,⟨⟨⟨Z35,Z2782,Z35,Z35⟩,⟨Z873,Z3963,Z873,Z873⟩,Z1523,(R (R Z2168 u105 105) u122 122)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u57 Z2928 57),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1043,(R Z4041 u114 114),Z1043,Z1043⟩,(R u1 Z1653 1),Z2331⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3372,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,⟨Z1204,Z4135,Z1204,Z1204⟩,Z1838,Z2435⟩,⟨⟨Z686,Z3810,Z686,Z686⟩,Z1401,(R u7 Z1977 7),(R u51 Z2651 51)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u51 Z2812 51),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u51 (R u27 Z913 27) 51),Z3983,(R u51 (R u27 Z913 27) 51),(R u51 (R u27 Z913 27) 51)⟩,(R u63 Z1543 63),(R Z2218 u105 105)⟩,⟨⟨Z421,Z3095,Z421,Z421⟩,⟨(R u70 Z1086 70),Z4061,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1710,Z2353⟩,⟨⟨Z576,Z3425,Z576,Z576⟩,⟨Z1269,Z4162,Z1269,Z1269⟩,Z1864,Z2471⟩,⟨⟨Z735,Z3907,Z735,Z735⟩,Z1436,Z2019,Z2667⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2859,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z978,(R Z4001 u114 114),Z978,Z978⟩,(R (R Z1609 u64 64) u160 160),Z2265⟩,⟨⟨Z459,(R (R Z3205 u122 122) u125 125),Z459,Z459⟩,⟨(R u7 Z1124 7),Z4094,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u51 Z1749 51),Z2372⟩,⟨⟨Z616,Z3522,Z616,Z616⟩,(R (R Z1318 u89 89) u122 122),(R Z1901 u69 69),(R u57 Z2496 57)⟩,⟨⟨Z786,(R Z3925 u114 114),Z786,Z786⟩,(R (R Z1480 u89 89) u125 125),Z2059,(R (R Z2721 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2762,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z845,Z3951,Z845,Z845⟩,Z1509,(R (R (R Z2140 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z309 71),Z2902,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1017,Z4027,Z1017,Z1017⟩,Z1633,Z2304⟩,⟨⟨Z507,Z3317,Z507,Z507⟩,⟨Z1178,Z4119,Z1178,Z1178⟩,Z1812,(R u63 Z2399 63)⟩,⟨⟨(R Z656 u142 142),Z3665,(R Z656 u142 142),(R Z656 u142 142)⟩,(R u27 Z1384 27),(R u70 Z1946 70),(R u51 Z2604 51)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2793,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z894 u114 114),Z3969,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1529,Z2183⟩,⟨⟨(R u1 Z370 1),Z3052,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1053 u69 69),Z4046,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1661 u161 161),Z2335⟩,⟨⟨Z556,Z3378,Z556,Z556⟩,⟨Z1213,(R Z4140 u114 114),Z1213,Z1213⟩,Z1843,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u7 Z700 7),Z3854,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1415,(R u71 Z1993 71),(R u51 Z2655 51)⟩⟩,⟨⟨⟨Z164,(R u63 (R u51 Z2817 51) 63),Z164,Z164⟩,⟨(R (R Z949 u91 91) u115 115),Z3989,(R (R Z949 u91 91) u115 115),(R (R Z949 u91 91) u115 115)⟩,(R u63 Z1550 63),Z2253⟩,⟨⟨Z433,(R Z3104 u122 122),Z433,Z433⟩,⟨(R u70 Z1095 70),Z4080,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1720,Z2358⟩,⟨⟨Z580,Z3445,Z580,Z580⟩,Z1280,(R Z1875 u5 5),Z2475⟩,⟨⟨Z752,Z3913,Z752,Z752⟩,(R (R Z1451 u61 61) u157 157),Z2033,Z2693⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z2884 u64 64) u184 184),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z986,Z4007,Z986,Z986⟩,(R (R Z1613 u64 64) u160 160),Z2269⟩,⟨⟨Z468,(R (R Z3209 u122 122) u125 125),Z468,Z468⟩,⟨(R u71 Z1142 71),Z4099,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u51 Z1760 51),Z2378⟩,⟨⟨Z625,Z3547,Z625,Z625⟩,(R u27 Z1330 27),(R u6 Z1909 6),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z791,Z3931,Z791,Z791⟩,Z1484,(R u57 Z2067 57),Z2730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2767,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z856,Z3955,Z856,Z856⟩,Z1513,Z2154⟩,⟨⟨(R u71 Z313 71),Z2906,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1027 u5 5),Z4032,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1637,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R Z526 u91 91),Z3321,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨Z1190,Z4124,Z1190,Z1190⟩,(R (R Z1823 u44 44) u164 164),Z2412⟩,⟨⟨(R u70 Z668 70),Z3689,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1388,(R u70 Z1951 70),(R (R u51 Z2617 51) u179 179)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z2802 u114 114),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z898,Z3973,Z898,Z898⟩,Z1533,(R (R (R Z2194 u44 44) u59 59) u171 171)⟩,⟨⟨(R u1 Z379 1),(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1063 6),Z4052,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R Z1687 u105 105) u113 113),Z2340⟩,⟨⟨Z565,Z3385,Z565,Z565⟩,⟨(R u57 Z1223 57),Z4145,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1847,Z2462⟩,⟨⟨(R u71 Z720 71),Z3897,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1419,(R u71 Z2000 71),Z2659⟩⟩,⟨⟨⟨Z190,(R u63 (R u51 Z2823 51) 63),Z190,Z190⟩,⟨Z953,Z3993,Z953,Z953⟩,Z1563,Z2257⟩,⟨⟨Z442,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z442,Z442⟩,⟨(R u70 Z1102 70),Z4085,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1741,Z2362⟩,⟨⟨Z596,Z3488,Z596,Z596⟩,(R (R Z1291 u58 58) u154 154),Z1883,Z2482⟩,⟨⟨Z769,Z3917,Z769,Z769⟩,Z1456,Z2040,(R (R Z2697 u114 114) u115 115)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2888,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z992,Z4011,Z992,Z992⟩,Z1618,Z2275⟩,⟨⟨Z474,Z3302,Z474,Z474⟩,⟨(R u71 Z1150 71),Z4104,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1774,Z2382⟩,⟨⟨(R Z631 u69 69),Z3586,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R (R u27 Z1346 27) u59 59) u155 155),(R u6 Z1918 6),Z2545⟩,⟨⟨(R u1 Z800 1),Z3935,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1488,(R u57 Z2076 57),(R (R Z2748 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2776,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z866,Z3959,Z866,Z866⟩,Z1518,(R (R Z2164 u105 105) u122 122)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2910,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1035,Z4037,Z1035,Z1035⟩,(R u1 Z1644 1),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z533,Z3328,Z533,Z533⟩,⟨Z1196,Z4129,Z1196,Z1196⟩,Z1829,Z2421⟩,⟨⟨(R u70 Z676 70),Z3703,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1392,(R u7 Z1965 7),Z2647⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u51 Z2807 51),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u51 Z905 51),Z3979,(R u51 Z905 51),(R u51 Z905 51)⟩,(R u63 Z1538 63),(R u123 Z2206 123)⟩,⟨⟨(R u65 Z396 65),(R u123 Z3085 123),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1073 6),(R Z4056 u114 114),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1698,Z2345⟩,⟨⟨Z569,Z3413,Z569,Z569⟩,⟨(R u57 (R u27 Z1231 27) 57),(R Z4151 u114 114),(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,Z1851,Z2466⟩,⟨⟨(R u71 Z727 71),Z3903,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1423 u91 91),Z2005,Z2663⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R Z2853 u115 115) u127 127),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z974 u148 148),Z3997,(R Z974 u148 148),(R Z974 u148 148)⟩,(R (R Z1586 u91 91) u127 127),Z2261⟩,⟨⟨Z451,Z3198,Z451,Z451⟩,⟨(R u7 Z1113 7),Z4090,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1745 u114 114),Z2367⟩,⟨⟨Z609,Z3496,Z609,Z609⟩,(R (R Z1295 u58 58) u154 154),Z1890,Z2486⟩,⟨⟨Z777,Z3921,Z777,Z777⟩,(R (R Z1476 u89 89) u125 125),Z2048,Z2704⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2892,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z998,Z4018,Z998,Z998⟩,Z1622,Z2283⟩,⟨⟨Z481,Z3306,Z481,Z481⟩,⟨(R u71 Z1156 71),Z4109,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1796 u115 115),Z2387⟩,⟨⟨(R u6 Z641 6),Z3635,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u27 Z1376 27),(R u6 Z1924 6),Z2554⟩,⟨⟨(R u1 Z808 1),Z3941,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1493,(R u57 Z2083 57),Z2753⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2759,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z824 65),Z3946,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1500,Z2126⟩,⟨⟨(R u71 Z302 71),Z2898,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1003,Z4023,Z1003,Z1003⟩,Z1628,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z496,(R Z3313 u127 127),Z496,Z496⟩,⟨Z1172,Z4115,Z1172,Z1172⟩,Z1802,(R u63 Z2394 63)⟩,⟨⟨(R u6 Z650 6),Z3651,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u27 Z1381 27),(R u70 Z1940 70),(R (R Z2565 u58 58) u178 178)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2783,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z876,Z3964,Z876,Z876⟩,Z1525,(R Z2169 u122 122)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1045,Z4043,Z1045,Z1045⟩,(R u1 Z1655 1),Z2332⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3373,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,⟨Z1207,Z4136,Z1207,Z1207⟩,Z1839,Z2444⟩,⟨⟨(R u7 Z688 7),Z3816,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1412,(R u7 Z1978 7),(R u51 Z2652 51)⟩⟩,⟨⟨⟨Z161,(R u51 Z2813 51),Z161,Z161⟩,⟨(R u51 (R u27 Z916 27) 51),Z3984,(R u51 (R u27 Z916 27) 51),(R u51 (R u27 Z916 27) 51)⟩,(R u63 Z1544 63),Z2250⟩,⟨⟨Z424,Z3096,Z424,Z424⟩,⟨(R u70 Z1089 70),Z4077,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1715,Z2354⟩,⟨⟨Z577,Z3427,Z577,Z577⟩,⟨Z1274,Z4163,Z1274,Z1274⟩,Z1866,Z2472⟩,⟨⟨Z739,Z3908,Z739,Z739⟩,Z1445,Z2022,Z2690⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2878,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z981,(R Z4002 u114 114),Z981,Z981⟩,(R (R Z1610 u64 64) u160 160),Z2266⟩,⟨⟨Z460,(R (R Z3206 u122 122) u125 125),Z460,Z460⟩,⟨(R u7 Z1126 7),(R Z4095 u114 114),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1751,Z2374⟩,⟨⟨Z618,Z3524,Z618,Z618⟩,(R (R Z1319 u89 89) u122 122),(R Z1902 u69 69),(R u57 Z2497 57)⟩,⟨⟨Z787,(R Z3926 u114 114),Z787,Z787⟩,Z1481,Z2060,(R (R Z2722 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2764,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z847,Z3952,Z847,Z847⟩,Z1510,(R (R (R Z2141 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z310 71),Z2903,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1019,Z4028,Z1019,Z1019⟩,Z1634,Z2306⟩,⟨⟨(R Z521 u91 91),Z3318,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1181,Z4120,Z1181,Z1181⟩,Z1818,(R u63 Z2401 63)⟩,⟨⟨(R u70 Z661 70),Z3666,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u27 Z1385 27),(R u70 Z1947 70),(R u51 Z2610 51)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2794,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z895 u114 114),Z3970,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1530,Z2185⟩,⟨⟨(R u1 Z373 1),(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1055 u69 69),Z4049,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u65 Z1670 65),Z2336⟩,⟨⟨Z557,Z3380,Z557,Z557⟩,⟨Z1214,Z4142,Z1214,Z1214⟩,Z1844,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u7 Z701 7),Z3866,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1416,(R u71 Z1994 71),(R u51 Z2656 51)⟩⟩,⟨⟨⟨Z187,(R u51 Z2818 51),Z187,Z187⟩,⟨(R (R Z950 u91 91) u115 115),Z3990,(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,(R u63 (R u27 Z1552 27) 63),Z2254⟩,⟨⟨Z434,Z3158,Z434,Z434⟩,⟨(R u70 Z1097 70),Z4081,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1721,Z2359⟩,⟨⟨Z583,Z3446,Z583,Z583⟩,Z1281,(R Z1876 u5 5),Z2476⟩,⟨⟨Z755,Z3914,Z755,Z755⟩,(R (R Z1452 u61 61) u157 157),Z2034,(R (R Z2694 u114 114) u115 115)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z2885 u64 64) u184 184),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z987,Z4008,Z987,Z987⟩,Z1614,Z2271⟩,⟨⟨Z469,(R Z3210 u122 122),Z469,Z469⟩,⟨(R u71 Z1144 71),Z4100,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u51 Z1763 51),Z2379⟩,⟨⟨(R Z627 u69 69),Z3548,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u27 Z1336 27),(R u6 Z1912 6),(R u57 Z2505 57)⟩,⟨⟨Z792,Z3932,Z792,Z792⟩,Z1485,(R u57 Z2070 57),Z2736⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2768,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z858,Z3956,Z858,Z858⟩,Z1514,Z2156⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2907,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1028 u5 5),Z4034,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1638,(R Z2324 u105 105)⟩,⟨⟨Z527,Z3323,Z527,Z527⟩,⟨Z1191,(R Z4125 u114 114),Z1191,Z1191⟩,(R (R Z1824 u44 44) u164 164),Z2413⟩,⟨⟨(R u70 Z670 70),Z3690,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1389,Z1952,(R (R (R u51 Z2618 51) u59 59) u179 179)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z2804 u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u27 Z900 27),Z3974,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1534,(R (R (R Z2195 u44 44) u59 59) u171 171)⟩,⟨⟨(R u1 Z382 1),(R (R (R (R Z3077 u44 44) u59 59) u64 64) u188 188),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1067 6),Z4053,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1693,Z2341⟩,⟨⟨Z566,Z3386,Z566,Z566⟩,⟨(R u57 Z1225 57),(R Z4148 u114 114),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1848,Z2463⟩,⟨⟨(R u71 Z721 71),Z3900,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1420,(R u71 Z2002 71),Z2660⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u63 (R u51 Z2824 51) 63),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z962,Z3994,Z962,Z962⟩,(R (R Z1582 u91 91) u127 127),Z2258⟩,⟨⟨Z443,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z443,Z443⟩,⟨(R u70 Z1103 70),Z4086,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1742 u114 114),Z2363⟩,⟨⟨Z599,Z3489,Z599,Z599⟩,(R (R Z1292 u58 58) u154 154),Z1884,Z2483⟩,⟨⟨Z771,Z3918,Z771,Z771⟩,Z1457,Z2042,(R Z2699 u114 114)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2889,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z994,Z4012,Z994,Z994⟩,Z1619,Z2276⟩,⟨⟨(R u27 Z477 27),Z3303,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1152 71),Z4105,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1777,Z2383⟩,⟨⟨Z633,Z3602,Z633,Z633⟩,(R (R (R u27 Z1347 27) u59 59) u155 155),(R u6 Z1920 6),Z2547⟩,⟨⟨(R u1 Z802 1),Z3936,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1490,(R u57 Z2078 57),(R Z2750 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2777,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z868,Z3960,Z868,Z868⟩,Z1519,(R Z2165 u105 105)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2911,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1037,Z4038,Z1037,Z1037⟩,(R u1 Z1647 1),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z539,Z3352,Z539,Z539⟩,⟨Z1198,Z4130,Z1198,Z1198⟩,Z1832,(R Z2432 u127 127)⟩,⟨⟨(R u70 Z677 70),Z3746,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1393,(R u7 Z1967 7),(R u51 Z2648 51)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u63 Z2808 63),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u51 (R u27 Z907 27) 51),Z3980,(R u51 (R u27 Z907 27) 51),(R u51 (R u27 Z907 27) 51)⟩,(R u27 Z1539 27),(R u123 Z2213 123)⟩,⟨⟨(R u65 Z399 65),(R u123 Z3086 123),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1074 6),Z4058,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1701,Z2346⟩,⟨⟨Z570,Z3415,Z570,Z570⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4158,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,Z1852,Z2467⟩,⟨⟨(R u71 Z729 71),Z3904,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1424 u91 91),Z2011,Z2664⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z2854 u115 115) u127 127),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z975 u148 148),Z3998,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1587,Z2262⟩,⟨⟨Z453,Z3199,Z453,Z453⟩,⟨(R u7 Z1116 7),Z4091,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1746,Z2368⟩,⟨⟨Z610,Z3517,Z610,Z610⟩,Z1307,Z1892,Z2487⟩,⟨⟨Z778,Z3922,Z778,Z778⟩,(R (R Z1477 u89 89) u125 125),Z2049,Z2706⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2893,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z999,Z4019,Z999,Z999⟩,Z1623,Z2285⟩,⟨⟨(R u27 Z484 27),Z3307,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨Z1158,Z4110,Z1158,Z1158⟩,(R Z1797 u115 115),(R u63 Z2388 63)⟩,⟨⟨(R u6 Z642 6),Z3639,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u27 Z1377 27),(R u6 Z1925 6),Z2557⟩,⟨⟨(R u1 Z809 1),Z3942,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1494,Z2086,Z2754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2760,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z830 65),Z3947,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1502,Z2135⟩,⟨⟨(R u71 Z303 71),Z2899,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1004,Z4024,Z1004,Z1004⟩,Z1629,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z501,(R Z3314 u127 127),Z501,Z501⟩,⟨Z1174,(R Z4116 u114 114),Z1174,Z1174⟩,Z1805,(R u63 Z2396 63)⟩,⟨⟨(R u6 Z651 6),Z3661,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u27 Z1382 27),(R u70 Z1941 70),(R (R Z2566 u58 58) u178 178)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2787,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z882,(R Z3965 u114 114),Z882,Z882⟩,Z1526,Z2170⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u123 (R u121 Z3028 121) 123),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1048,Z4044,Z1048,Z1048⟩,(R u1 Z1656 1),Z2333⟩,⟨⟨Z554,Z3375,Z554,Z554⟩,⟨Z1210,Z4137,Z1210,Z1210⟩,Z1841,Z2450⟩,⟨⟨(R u7 Z691 7),Z3817,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1413,(R Z1979 u167 167),(R u51 Z2653 51)⟩⟩,⟨⟨⟨Z162,(R u63 Z2814 63),Z162,Z162⟩,⟨Z925,Z3987,Z925,Z925⟩,(R u63 (R u27 Z1547 27) 63),Z2251⟩,⟨⟨Z425,Z3097,Z425,Z425⟩,⟨(R u70 Z1091 70),Z4078,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1716,Z2356⟩,⟨⟨Z578,Z3441,Z578,Z578⟩,⟨Z1275,Z4165,Z1275,Z1275⟩,Z1869,Z2473⟩,⟨⟨Z746,Z3911,Z746,Z746⟩,(R Z1449 u157 157),Z2025,Z2691⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z2880 u64 64) u184 184),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z984,Z4005,Z984,Z984⟩,(R (R Z1611 u64 64) u160 160),Z2267⟩,⟨⟨Z463,(R (R Z3207 u122 122) u125 125),Z463,Z463⟩,⟨(R u7 Z1127 7),Z4097,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u51 Z1752 51),Z2376⟩,⟨⟨Z619,Z3545,Z619,Z619⟩,(R (R Z1320 u89 89) u122 122),(R Z1904 u69 69),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z789,Z3929,Z789,Z789⟩,Z1482,Z2061,(R (R Z2726 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2765,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z849,Z3953,Z849,Z849⟩,Z1511,(R (R Z2142 u58 58) u170 170)⟩,⟨⟨(R u71 Z311 71),Z2904,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1022,Z4029,Z1022,Z1022⟩,Z1635,Z2311⟩,⟨⟨(R Z524 u91 91),Z3319,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨Z1184,Z4121,Z1184,Z1184⟩,(R (R Z1820 u44 44) u164 164),Z2409⟩,⟨⟨(R u70 Z664 70),Z3668,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1386,(R u70 Z1949 70),(R (R (R u51 Z2615 51) u59 59) u179 179)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z2800 u114 114),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z896 u114 114),Z3971,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1531,(R (R (R Z2191 u44 44) u59 59) u171 171)⟩,⟨⟨(R u1 Z376 1),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1057,Z4050,Z1057,Z1057⟩,(R u65 Z1673 65),Z2337⟩,⟨⟨Z560,Z3382,Z560,Z560⟩,⟨Z1215,Z4143,Z1215,Z1215⟩,Z1845,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z714 71),Z3868,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1417,(R u71 Z1997 71),(R u51 Z2657 51)⟩⟩,⟨⟨⟨Z188,(R u63 Z2820 63),Z188,Z188⟩,⟨Z951,Z3991,Z951,Z951⟩,(R u63 (R u27 Z1553 27) 63),Z2255⟩,⟨⟨Z437,Z3178,Z437,Z437⟩,⟨(R u70 Z1099 70),Z4082,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1724,Z2360⟩,⟨⟨Z584,Z3470,Z584,Z584⟩,Z1283,Z1880,Z2479⟩,⟨⟨Z758,Z3915,Z758,Z758⟩,(R (R Z1453 u61 61) u157 157),Z2038,(R (R Z2695 u114 114) u115 115)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2886,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z989,Z4009,Z989,Z989⟩,Z1616,Z2272⟩,⟨⟨Z472,(R u63 Z3231 63),Z472,Z472⟩,⟨(R u71 Z1146 71),Z4102,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1768,Z2380⟩,⟨⟨(R Z628 u69 69),Z3550,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R (R u27 Z1344 27) u59 59) u155 155),(R u6 Z1914 6),(R u57 Z2506 57)⟩,⟨⟨(R u1 Z795 1),Z3933,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1486,(R u57 Z2072 57),Z2742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2770,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z860,Z3957,Z860,Z860⟩,Z1516,Z2158⟩,⟨⟨Z315,Z2908,Z315,Z315⟩,⟨Z1032,Z4035,Z1032,Z1032⟩,Z1639,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z528,Z3325,Z528,Z528⟩,⟨Z1193,Z4127,Z1193,Z1193⟩,(R (R Z1825 u44 44) u164 164),Z2415⟩,⟨⟨(R u70 Z673 70),Z3691,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1390,Z1958,(R (R (R u51 Z2619 51) u59 59) u179 179)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z2805 u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u51 Z902 51),Z3975,(R u51 Z902 51),(R u51 Z902 51)⟩,(R u27 Z1535 27),(R (R Z2196 u59 59) u171 171)⟩,⟨⟨(R u1 Z385 1),(R u123 Z3083 123),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1069 6),Z4054,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1695,Z2342⟩,⟨⟨Z567,Z3390,Z567,Z567⟩,⟨(R u57 Z1226 57),(R Z4149 u114 114),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1849,Z2464⟩,⟨⟨(R u71 Z723 71),Z3901,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1421,(R u71 Z2003 71),Z2661⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2835,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z964,Z3995,Z964,Z964⟩,(R (R Z1583 u91 91) u127 127),Z2259⟩,⟨⟨Z448,(R (R (R Z3182 u61 61) u64 64) u190 190),Z448,Z448⟩,⟨Z1105,Z4087,Z1105,Z1105⟩,(R Z1743 u114 114),Z2365⟩,⟨⟨(R Z601 u5 5),Z3491,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1293 u58 58) u154 154),Z1886,Z2484⟩,⟨⟨Z772,Z3919,Z772,Z772⟩,Z1462,Z2043,Z2700⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2890,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z995,Z4015,Z995,Z995⟩,Z1620,Z2278⟩,⟨⟨Z478,Z3304,Z478,Z478⟩,⟨(R u71 Z1153 71),(R Z4106 u114 114),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1783,(R u63 Z2385 63)⟩,⟨⟨(R u6 Z635 6),Z3613,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R (R u27 Z1348 27) u59 59) u155 155),(R u6 Z1921 6),Z2548⟩,⟨⟨(R u1 Z804 1),Z3939,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1491,(R u57 Z2080 57),(R (R Z2751 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2778,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z870,Z3961,Z870,Z870⟩,Z1520,(R (R Z2166 u105 105) u122 122)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u57 Z2926 57),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1039,Z4039,Z1039,Z1039⟩,(R u1 Z1649 1),Z2329⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3353,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,⟨Z1200,Z4132,Z1200,Z1200⟩,Z1836,(R Z2433 u127 127)⟩,⟨⟨(R u70 Z679 70),Z3749,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1394,(R u7 Z1971 7),(R u51 Z2649 51)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2810,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u27 Z909 27),Z3981,(R u27 Z909 27),(R u27 Z909 27)⟩,(R u27 Z1540 27),Z2214⟩,⟨⟨(R u65 Z405 65),(R u123 Z3087 123),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1076 6),Z4059,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1705,Z2348⟩,⟨⟨Z574,Z3417,Z574,Z574⟩,⟨(R u57 Z1234 57),Z4159,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1853,Z2468⟩,⟨⟨(R u71 Z730 71),Z3905,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1426 u91 91),Z2016,Z2665⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z2857 u115 115) u127 127),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z976 u148 148),Z3999,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1599,Z2263⟩,⟨⟨Z454,Z3200,Z454,Z454⟩,⟨(R u7 Z1118 7),Z4092,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1747,Z2369⟩,⟨⟨Z612,Z3519,Z612,Z612⟩,Z1312,Z1895,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z781,Z3923,Z781,Z781⟩,(R Z1478 u125 125),Z2051,Z2707⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2894,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1000,Z4020,Z1000,Z1000⟩,Z1625,Z2294⟩,⟨⟨Z487,Z3308,Z487,Z487⟩,⟨Z1163,Z4111,Z1163,Z1163⟩,(R Z1798 u115 115),Z2389⟩,⟨⟨(R u6 Z644 6),Z3641,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u27 Z1378 27),(R Z1926 u166 166),Z2560⟩,⟨⟨(R u1 Z811 1),Z3943,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1496,Z2117,Z2755⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2460513 ok2460513)
